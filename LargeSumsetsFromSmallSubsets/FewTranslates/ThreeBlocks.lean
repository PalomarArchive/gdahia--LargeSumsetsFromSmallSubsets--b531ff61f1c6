/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
import LargeSumsetsFromSmallSubsets.FewTranslates.ResidueClass
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# Sums with sets of integers close to intervals

Let `A ⊆ [0, i - 1]` and `B` be sets of integers that miss few points of `[0, i - 1]` and
`[0, j - 1]`, with `0, j - 1 ∈ B`. Then a bounded number of points `F ⊆ B` give
`#(A + F) ≥ #A + j - 1`.

The interval `[0, j - 1]` is cut into three consecutive blocks `[0, q]`, `[q, q + k * d]` and
`[q + k * d, j - 1]`, and `[0, i - 1]` into three consecutive blocks of lengths `6 * d`,
`i - 12 * d` and `6 * d`. The cut point `q ∈ [d, 2 * d)` is chosen in a residue class modulo `d`
without holes of `B`, so that `B` contains the grid `q, q + d, …, q + k * d`. In each block the
lemma on residue classes applies, with steps `q`, `d` and `j - 1 - q - k * d`, and the three
sumsets lie in consecutive disjoint intervals.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_add_le_card_add`: sets close to
  intervals.
* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_add_le_card_add_of_Icc`: the
  case of intervals.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.FewTranslates

/-- Translating a set and an interval preserves the number of holes. -/
private lemma card_Icc_sdiff_image_add (S : Finset ℤ) (a b c : ℤ) :
    #(Icc (a + c) (b + c) \ S.image (· + c)) = #(Icc a b \ S) := by
  rw [← image_add_right_Icc, ← image_sdiff _ _ (add_left_injective c),
    card_image_of_injective _ (add_left_injective c)]

/-- One block. Let `I = [x, y]` have length at least `2 * D`, and let `B` contain the grid
`e, e + D, …, e + k * D`. If `2 * (#(I \ A) + #([e, e + k * D] \ B)) ≤ D`, then some
`F ⊆ B ∩ [e, e + k * D]` with `#F ≤ (k + 1) ^ 2` has `#(A ∩ I) + k * D ≤ #(A ∩ I + F)`. -/
private lemma exists_subset_inter_Icc_card_le_add_mul_le_card_add (A B : Finset ℤ) {x y e : ℤ}
    {D k : ℕ} (hD : D ≠ 0) (hxy : x + 2 * D ≤ y + 1) (hgrid : ∀ t ≤ k, e + t * D ∈ B)
    (hh : 2 * (#(Icc x y \ A) + #(Icc e (e + k * D) \ B)) ≤ D) :
    ∃ F ⊆ B ∩ Icc e (e + k * D), #F ≤ (k + 1) ^ 2 ∧
      #(A ∩ Icc x y) + k * D ≤ #(A ∩ Icc x y + F) := by
  have hB' : (B ∩ Icc e (e + k * D)).image (· + -e) ⊆ Icc 0 (k * D : ℤ) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    obtain ⟨-, hu⟩ := mem_inter.1 hu
    grind
  have hholes : #(Icc 0 (k * D : ℤ) \ (B ∩ Icc e (e + k * D)).image (· + -e)) =
      #(Icc e (e + k * D) \ B) := by
    have := card_Icc_sdiff_image_add (B ∩ Icc e (e + k * D)) e (e + k * D) (-e)
    rwa [add_neg_cancel, (by ring : e + k * D + -e = k * D), sdiff_inter_self_right] at this
  obtain ⟨F, hF, hFc, hFA⟩ := exists_subset_card_le_add_mul_le_card_add (A := A ∩ Icc x y) hD hxy
    hB' (by
      intro t ht
      exact mem_image.2 ⟨e + t * D, mem_inter.2 ⟨hgrid t ht, mem_Icc.2 ⟨by nlinarith,
        by nlinarith⟩⟩, by ring⟩)
    (by rwa [hholes, sdiff_inter_self_right])
  refine ⟨F + {e}, ?_, by rwa [card_add_singleton], by rwa [← add_assoc, card_add_singleton]⟩
  intro u hu
  obtain ⟨w, hw, e', he', rfl⟩ := mem_add.1 hu
  obtain ⟨v, hv, rfl⟩ := mem_image.1 (hF hw)
  rwa [mem_singleton.1 he', neg_add_cancel_right]

/-- Concatenation: if `X₁ + Y₁` lies to the left of `X₂ + Y₂`, then the sumset of the unions
has at least `#(X₁ + Y₁) + #(X₂ + Y₂)` points. -/
private lemma card_add_add_card_add_le {X₁ X₂ Y₁ Y₂ : Finset ℤ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (hX₁ : X₁ ⊆ Icc a₁ b₁) (hY₁ : Y₁ ⊆ Icc c₁ d₁) (hX₂ : X₂ ⊆ Icc a₂ b₂) (hY₂ : Y₂ ⊆ Icc c₂ d₂)
    (h : b₁ + d₁ < a₂ + c₂) : #(X₁ + Y₁) + #(X₂ + Y₂) ≤ #((X₁ ∪ X₂) + (Y₁ ∪ Y₂)) := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (add_subset_add subset_union_left subset_union_left)
      (add_subset_add subset_union_right subset_union_right))
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
  obtain ⟨u', hu', v', hv', huv⟩ := mem_add.1 hs'
  grind [mem_Icc.1 (hX₁ hu), mem_Icc.1 (hY₁ hv), mem_Icc.1 (hX₂ hu'), mem_Icc.1 (hY₂ hv')]

private lemma union_subset_Icc {X Y : Finset ℤ} {a b c d : ℤ} (hX : X ⊆ Icc a b) (hY : Y ⊆ Icc c d)
    (hac : a ≤ c) (hbd : b ≤ d) : X ∪ Y ⊆ Icc a d :=
  union_subset (hX.trans (Icc_subset_Icc le_rfl (by grind))) (hY.trans (Icc_subset_Icc hac le_rfl))

/-- Concatenation of three blocks: if `F₁`, `F₂` and `F₃` lie in consecutive intervals, then the
sums of three consecutive blocks of `A` with them are disjoint parts of `A + (F₁ ∪ F₂ ∪ F₃)`. -/
private lemma card_inter_Icc_add_le_card_add (A : Finset ℤ) {F₁ F₂ F₃ : Finset ℤ}
    {x₀ x₁ x₂ x₃ c₁ d₁ c₂ d₂ c₃ d₃ : ℤ} (hF₁ : F₁ ⊆ Icc c₁ d₁) (hF₂ : F₂ ⊆ Icc c₂ d₂)
    (hF₃ : F₃ ⊆ Icc c₃ d₃) (hx₀ : x₀ ≤ x₁) (hx₁ : x₁ ≤ x₂) (hc₁ : c₁ ≤ c₂) (h₁₂ : d₁ ≤ c₂)
    (hc₂ : c₂ ≤ d₂) (h₂₃ : d₂ ≤ c₃) :
    #(A ∩ Icc x₀ (x₁ - 1) + F₁) + #(A ∩ Icc x₁ (x₂ - 1) + F₂) + #(A ∩ Icc x₂ x₃ + F₃) ≤
      #(A + (F₁ ∪ F₂ ∪ F₃)) := by
  have h₁ : A ∩ Icc x₀ (x₁ - 1) ⊆ Icc x₀ (x₁ - 1) := inter_subset_right
  have h₂ : A ∩ Icc x₁ (x₂ - 1) ⊆ Icc x₁ (x₂ - 1) := inter_subset_right
  grw [card_add_add_card_add_le h₁ hF₁ h₂ hF₂ (by grind), card_add_add_card_add_le
    (union_subset_Icc h₁ h₂ hx₀ (by grind)) (union_subset_Icc hF₁ hF₂ hc₁ (by grind))
    (inter_subset_right : A ∩ Icc x₂ x₃ ⊆ Icc x₂ x₃) hF₃ (by grind)]
  exact card_le_card (add_subset_add
    (union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left) le_rfl)

/-- A set in `[x₀, x₃]` is covered by its blocks in `[x₀, x₁ - 1]`, `[x₁, x₂ - 1]` and
`[x₂, x₃]`. -/
private lemma card_le_card_inter_Icc_add (A : Finset ℤ) {x₀ x₁ x₂ x₃ : ℤ} (hA : A ⊆ Icc x₀ x₃) :
    #A ≤ #(A ∩ Icc x₀ (x₁ - 1)) + #(A ∩ Icc x₁ (x₂ - 1)) + #(A ∩ Icc x₂ x₃) := by
  grw [← card_union_le, ← card_union_le]
  refine card_le_card ?_
  intro u hu
  have := mem_Icc.1 (hA hu)
  simp only [mem_union, mem_inter, mem_Icc, hu, true_and]
  grind

/-- Some residue class modulo `d` contains no hole of `B` when `B` has fewer than `d` holes. -/
private lemma exists_forall_mem_of_card_sdiff_lt {B : Finset ℤ} {m : ℤ} {d : ℕ} [NeZero d]
    (h : #(Icc 0 m \ B) < d) : ∃ r : ZMod d, ∀ v ∈ Icc 0 m, (v : ZMod d) = r → v ∈ B := by
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
    (s := (Icc 0 m \ B).image fun v : ℤ ↦ (v : ZMod d)) (by
      rw [card_univ, ZMod.card]
      exact card_image_le.trans_lt h)
  refine ⟨r, ?_⟩
  intro v hv hvr
  by_contra hvB
  exact hr (mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, hvB⟩, hvr⟩)

/-- Choosing the grid. If `4 * d < j` and `B` has fewer than `d` holes in `[0, j - 1]`, then for
some `q ∈ [d, 2 * d)` and `k` with `k + 1 ≤ j / d`, `B` contains `q, q + d, …, q + k * d`, and
the remaining length `D = j - 1 - q - k * d` lies in `[d, 3 * d)`. -/
private lemma exists_forall_add_mul_mem {B : Finset ℤ} {j d : ℕ} (hd : d ≠ 0) (hj : 4 * d < j)
    (h : #(Icc 0 (j - 1 : ℤ) \ B) < d) :
    ∃ q k D : ℕ, d ≤ q ∧ q < 2 * d ∧ d ≤ D ∧ D < 3 * d ∧ q + k * d + D + 1 = j ∧
      k + 1 ≤ j / d ∧ ∀ t ≤ k, (q + t * d : ℤ) ∈ B := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨r, hr⟩ := exists_forall_mem_of_card_sdiff_lt h
  have hrd := ZMod.val_lt r
  have h4 : 4 ≤ (j - 1) / d := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).2 (by grind)
  have hs₂ := Nat.lt_mul_div_succ (j - 1) (Nat.pos_of_ne_zero hd)
  obtain ⟨k, hk⟩ : ∃ k, k = (j - 1) / d - 3 := ⟨_, rfl⟩
  obtain ⟨hkd₀, hkd₁⟩ : k * d + 3 * d + 1 ≤ j ∧ j ≤ k * d + 4 * d := by
    have : k * d = (j - 1) / d * d - 3 * d := hk ▸ Nat.sub_mul _ _ _
    rw [mul_add, mul_one, mul_comm] at hs₂
    grind [Nat.div_mul_le_self (j - 1) d]
  refine ⟨d + r.val, k, j - 1 - (d + r.val) - k * d, by grind, by grind, by grind, by grind,
    by grind, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le (by grind), add_mul, one_mul]
    grind
  · intro t ht
    have hkd : (k : ℤ) * d + 3 * d + 1 ≤ j := by exact_mod_cast hkd₀
    have : (t : ℤ) * d ≤ k * d := by gcongr
    exact hr _ (mem_Icc.2 ⟨by positivity, by push_cast; linarith⟩) (by simp)

/-- Sets close to intervals. Let `A ⊆ [0, i - 1]`, let `B` contain `0` and `j - 1`, and let
`14 * d ≤ i`, `4 * d < j` and `2 * (#([0, i - 1] \ A) + #([0, j - 1] \ B)) ≤ d`. Then some
`F ⊆ B` with `#F ≤ (j / d) ^ 2 + 8` has `#A + j ≤ #(A + F) + 1`. -/
lemma exists_subset_card_le_add_le_card_add {A B : Finset ℤ} {i j d : ℕ} (hd : d ≠ 0)
    (hi : 14 * d ≤ i) (hj : 4 * d < j) (hA : A ⊆ Icc 0 (i - 1 : ℤ)) (h0 : 0 ∈ B)
    (hj1 : (j - 1 : ℤ) ∈ B)
    (hh : 2 * (#(Icc 0 (i - 1 : ℤ) \ A) + #(Icc 0 (j - 1 : ℤ) \ B)) ≤ d) :
    ∃ F ⊆ B, #F ≤ (j / d) ^ 2 + 8 ∧ #A + j ≤ #(A + F) + 1 := by
  obtain ⟨q, k, D, hdq, hq, hdD, hD, hj', hkj, hgrid⟩ :=
    exists_forall_add_mul_mem hd hj (B := B) (by grind)
  have hIA (x y : ℤ) (hx : 0 ≤ x) (hy : y ≤ i - 1) :
      #(Icc x y \ A) ≤ #(Icc 0 (i - 1 : ℤ) \ A) :=
    card_le_card (sdiff_subset_sdiff (Icc_subset_Icc hx hy) le_rfl)
  have hJB (x y : ℤ) (hx : 0 ≤ x) (hy : y ≤ j - 1) :
      #(Icc x y \ B) ≤ #(Icc 0 (j - 1 : ℤ) \ B) :=
    card_le_card (sdiff_subset_sdiff (Icc_subset_Icc hx hy) le_rfl)
  obtain ⟨F₁, hF₁, hF₁c, hF₁A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := 0) (y := 6 * d - 1) (e := 0) (D := q) (k := 1) (by grind) (by grind) (by
      intro t ht
      interval_cases t
      · simpa using h0
      · simpa using hgrid 0 (Nat.zero_le _))
    (by
      grw [hIA 0 (6 * d - 1) le_rfl (by grind), hJB 0 (0 + (1 : ℕ) * q) le_rfl (by grind)]
      grind)
  obtain ⟨F₂, hF₂, hF₂c, hF₂A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := 6 * d) (y := i - 6 * d - 1) (e := q) (D := d) (k := k) hd (by grind) hgrid
    (by
      grw [hIA _ _ (by positivity) (by grind), hJB _ _ (by positivity) (by grind)]
      exact hh)
  obtain ⟨F₃, hF₃, hF₃c, hF₃A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := i - 6 * d) (y := i - 1) (e := q + k * d) (D := D) (k := 1) (by grind) (by grind) (by
      intro t ht
      interval_cases t
      · simpa using hgrid k le_rfl
      · convert hj1 using 1
        push_cast
        grind)
    (by
      grw [hIA _ _ (by grind) le_rfl, hJB _ _ (by positivity) (by grind)]
      grind)
  refine ⟨F₁ ∪ F₂ ∪ F₃, union_subset (union_subset (hF₁.trans inter_subset_left)
    (hF₂.trans inter_subset_left)) (hF₃.trans inter_subset_left), ?_, ?_⟩
  · grw [card_union_le, card_union_le, hF₁c, hF₂c, hF₃c]
    grind [Nat.pow_le_pow_left hkj 2]
  grind [card_le_card_inter_Icc_add A (x₁ := 6 * d) (x₂ := i - 6 * d) hA,
    card_inter_Icc_add_le_card_add A (hF₁.trans inter_subset_right) (hF₂.trans inter_subset_right)
      (hF₃.trans inter_subset_right) (x₀ := 0) (x₁ := 6 * d) (x₂ := i - 6 * d) (x₃ := i - 1)
      (by positivity) (by grind) (by positivity) (by simp) (le_add_of_nonneg_right (by positivity))
      le_rfl]

/-- Intervals: if `A = [0, i - 1]` and `B = [0, j - 1]` with `i, j > 0`, then some `F ⊆ B`
with `#F ≤ j / i + 2` has `#A + j ≤ #(A + F) + 1`. -/
lemma exists_subset_card_le_add_le_card_add_of_Icc {A B : Finset ℤ} {i j : ℕ} (hi : 0 < i)
    (hj : 0 < j) (hA : A = Icc 0 (i - 1 : ℤ)) (hB : B = Icc 0 (j - 1 : ℤ)) :
    ∃ F ⊆ B, #F ≤ j / i + 2 ∧ #A + j ≤ #(A + F) + 1 := by
  subst hA hB
  refine ⟨(range ((j - 1) / i + 1)).image (fun t : ℕ ↦ (t * i : ℤ)) ∪ {(j - 1 : ℤ)}, ?_, ?_, ?_⟩
  · refine union_subset ?_ (singleton_subset_iff.2 (mem_Icc.2 ⟨by grind, le_rfl⟩))
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have : t * i ≤ j - 1 := (Nat.le_div_iff_mul_le hi).1 (Nat.lt_succ_iff.1 (mem_range.1 ht))
    have h : ((t * i : ℕ) : ℤ) + 1 ≤ j := by exact_mod_cast (by grind : t * i + 1 ≤ j)
    push_cast at h
    exact mem_Icc.2 ⟨by positivity, by linarith⟩
  · grw [card_union_le, card_image_le, card_range, card_singleton,
      Nat.div_le_div_right (Nat.sub_le j 1)]
  have hcov : Icc 0 (i + j - 2 : ℤ) ⊆ Icc 0 (i - 1 : ℤ) +
      ((range ((j - 1) / i + 1)).image (fun t : ℕ ↦ (t * i : ℤ)) ∪ {(j - 1 : ℤ)}) := by
    intro w hw
    rw [mem_Icc] at hw
    by_cases hwj : (j - 1 : ℤ) ≤ w
    · exact mem_add.2 ⟨w - (j - 1), mem_Icc.2 ⟨by grind, by grind⟩, j - 1,
        mem_union_right _ (mem_singleton_self _), by ring⟩
    obtain ⟨hw₀, hw⟩ := hw
    lift w to ℕ using hw₀
    refine mem_add.2 ⟨(w % i : ℕ), mem_Icc.2 ⟨by positivity, ?_⟩, ((w / i * i : ℕ) : ℤ),
      mem_union_left _ (mem_image.2 ⟨w / i, mem_range.2 (Nat.lt_succ_iff.2
        (Nat.div_le_div_right (by grind))), by push_cast; rfl⟩), by
          exact_mod_cast Nat.mod_add_div' w i⟩
    have := Nat.mod_lt w hi
    grind
  grw [← card_le_card hcov, Int.card_Icc, Int.card_Icc]
  grind

end LargeSumsetsFromSmallSubsets.FewTranslates
