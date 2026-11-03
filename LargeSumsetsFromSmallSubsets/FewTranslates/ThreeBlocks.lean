/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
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
lemma card_Icc_sdiff_image_add (S : Finset ℤ) (a b c : ℤ) :
    #(Icc (a + c) (b + c) \ S.image (· + c)) = #(Icc a b \ S) := by
  rw [← image_add_right_Icc, ← image_sdiff _ _ (add_left_injective c),
    card_image_of_injective _ (add_left_injective c)]

/-- **One block.** Let `I = [x, y]` have length at least `2 * D`, and let `B` contain the grid
`e, e + D, …, e + k * D`. If `2 * (#(I \ A) + #([e, e + k * D] \ B)) ≤ D`, then some
`F ⊆ B ∩ [e, e + k * D]` with `#F ≤ (k + 1) ^ 2` has `#(A ∩ I) + k * D ≤ #(A ∩ I + F)`. -/
lemma exists_subset_inter_Icc_card_le_add_mul_le_card_add (A B : Finset ℤ) {x y e : ℤ}
    {D k : ℕ} (hD : D ≠ 0) (hxy : x + 2 * D ≤ y + 1) (hgrid : ∀ t ≤ k, e + t * D ∈ B)
    (hh : 2 * (#(Icc x y \ A) + #(Icc e (e + k * D) \ B)) ≤ D) :
    ∃ F ⊆ B ∩ Icc e (e + k * D), #F ≤ (k + 1) ^ 2 ∧
      #(A ∩ Icc x y) + k * D ≤ #(A ∩ Icc x y + F) := by
  have hB' : (B ∩ Icc e (e + k * D)).image (· + -e) ⊆ Icc 0 (k * D : ℤ) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    have := mem_Icc.1 (mem_inter.1 hu).2
    exact mem_Icc.2 ⟨by linarith, by linarith⟩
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

/-- **Concatenation.** If `X₁ + Y₁` lies to the left of `X₂ + Y₂`, then the sumset of the unions
has at least `#(X₁ + Y₁) + #(X₂ + Y₂)` points. -/
lemma card_add_add_card_add_le {X₁ X₂ Y₁ Y₂ : Finset ℤ} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ}
    (hX₁ : X₁ ⊆ Icc a₁ b₁) (hY₁ : Y₁ ⊆ Icc c₁ d₁) (hX₂ : X₂ ⊆ Icc a₂ b₂) (hY₂ : Y₂ ⊆ Icc c₂ d₂)
    (h : b₁ + d₁ < a₂ + c₂) : #(X₁ + Y₁) + #(X₂ + Y₂) ≤ #((X₁ ∪ X₂) + (Y₁ ∪ Y₂)) := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (add_subset_add subset_union_left subset_union_left)
      (add_subset_add subset_union_right subset_union_right))
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
  obtain ⟨u', hu', v', hv', huv⟩ := mem_add.1 hs'
  have := mem_Icc.1 (hX₁ hu)
  have := mem_Icc.1 (hY₁ hv)
  have := mem_Icc.1 (hX₂ hu')
  have := mem_Icc.1 (hY₂ hv')
  omega

lemma union_subset_Icc {X Y : Finset ℤ} {a b c d : ℤ} (hX : X ⊆ Icc a b) (hY : Y ⊆ Icc c d)
    (hac : a ≤ c) (hbd : b ≤ d) : X ∪ Y ⊆ Icc a d :=
  union_subset (hX.trans (Icc_subset_Icc le_rfl (by omega))) (hY.trans (Icc_subset_Icc hac le_rfl))

/-- Some residue class modulo `d` contains no hole of `B` when `B` has fewer than `d` holes. -/
lemma exists_forall_mem_of_card_sdiff_lt {B : Finset ℤ} {m : ℤ} {d : ℕ} [NeZero d]
    (h : #(Icc 0 m \ B) < d) : ∃ r : ZMod d, ∀ v ∈ Icc 0 m, (v : ZMod d) = r → v ∈ B := by
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card (t := univ)
    (s := (Icc 0 m \ B).image fun v : ℤ ↦ (v : ZMod d)) (by
      rw [card_univ, ZMod.card]
      exact card_image_le.trans_lt h)
  refine ⟨r, ?_⟩
  intro v hv hvr
  by_contra hvB
  exact hr (mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, hvB⟩, hvr⟩)

/-- **Sets close to intervals.** Let `A ⊆ [0, i - 1]`, let `B` contain `0` and `j - 1`, and let
`14 * d ≤ i`, `4 * d < j` and `2 * (#([0, i - 1] \ A) + #([0, j - 1] \ B)) ≤ d`. Then some
`F ⊆ B` with `#F ≤ (j / d) ^ 2 + 8` has `#A + j ≤ #(A + F) + 1`. -/
theorem exists_subset_card_le_add_le_card_add {A B : Finset ℤ} {i j d : ℕ} (hd : d ≠ 0)
    (hi : 14 * d ≤ i) (hj : 4 * d < j) (hA : A ⊆ Icc 0 (i - 1 : ℤ)) (h0 : 0 ∈ B)
    (hj1 : (j - 1 : ℤ) ∈ B)
    (hh : 2 * (#(Icc 0 (i - 1 : ℤ) \ A) + #(Icc 0 (j - 1 : ℤ) \ B)) ≤ d) :
    ∃ F ⊆ B, #F ≤ (j / d) ^ 2 + 8 ∧ #A + j ≤ #(A + F) + 1 := by
  have : NeZero d := ⟨hd⟩
  obtain ⟨r, hr⟩ := exists_forall_mem_of_card_sdiff_lt (B := B)
    (by omega : #(Icc 0 (j - 1 : ℤ) \ B) < d)
  have hrd := ZMod.val_lt r
  have h4 : 4 ≤ (j - 1) / d := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).2 (by omega)
  have hs₁ := Nat.div_mul_le_self (j - 1) d
  have hs₂ := Nat.lt_mul_div_succ (j - 1) (Nat.pos_of_ne_zero hd)
  set k := (j - 1) / d - 3 with hk
  have hkd₀ : k * d + 3 * d + 1 ≤ j ∧ j ≤ k * d + 4 * d := by
    have : k * d = (j - 1) / d * d - 3 * d := Nat.sub_mul _ _ _
    rw [mul_add, mul_one, mul_comm] at hs₂
    omega
  have hkd : (k : ℤ) * d + 3 * d + 1 ≤ j := by exact_mod_cast hkd₀.1
  set q := d + r.val with hq
  have hq₂ : (q : ℤ) + 1 ≤ 2 * d := by omega
  have hgrid : ∀ t ≤ k, (q + t * d : ℤ) ∈ B := by
    intro t ht
    have : (t : ℤ) * d ≤ k * d := by gcongr
    exact hr _ (mem_Icc.2 ⟨by positivity, by linarith⟩) (by simp [hq])
  set D₃ := j - 1 - q - k * d with hD₃
  have hD₃' : (D₃ : ℤ) = j - 1 - q - k * d := by
    have h : q + k * d + D₃ + 1 = j := by omega
    have := congrArg ((↑) : ℕ → ℤ) h
    push_cast at this
    linarith
  have hIA (x y : ℤ) (hx : 0 ≤ x) (hy : y ≤ i - 1) :
      #(Icc x y \ A) ≤ #(Icc 0 (i - 1 : ℤ) \ A) :=
    card_le_card (sdiff_subset_sdiff (Icc_subset_Icc hx hy) le_rfl)
  have hJB (x y : ℤ) (hx : 0 ≤ x) (hy : y ≤ j - 1) :
      #(Icc x y \ B) ≤ #(Icc 0 (j - 1 : ℤ) \ B) :=
    card_le_card (sdiff_subset_sdiff (Icc_subset_Icc hx hy) le_rfl)
  obtain ⟨F₁, hF₁, hF₁c, hF₁A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := 0) (y := 6 * d - 1) (e := 0) (D := q) (k := 1) (by omega) (by omega) (by
      intro t ht
      interval_cases t
      · simpa using h0
      · simpa using hgrid 0 (Nat.zero_le _))
    (by
      grw [hIA 0 (6 * d - 1) le_rfl (by omega), hJB 0 (0 + (1 : ℕ) * q) le_rfl
        (by push_cast; nlinarith)]
      omega)
  obtain ⟨F₂, hF₂, hF₂c, hF₂A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := 6 * d) (y := i - 6 * d - 1) (e := q) (D := d) (k := k) hd (by omega) hgrid
    (by
      grw [hIA _ _ (by positivity) (by omega), hJB _ _ (by positivity) (by nlinarith)]
      exact hh)
  obtain ⟨F₃, hF₃, hF₃c, hF₃A⟩ := exists_subset_inter_Icc_card_le_add_mul_le_card_add A B
    (x := i - 6 * d) (y := i - 1) (e := q + k * d) (D := D₃) (k := 1) (by omega)
    (by rw [hD₃']; nlinarith) (by
      intro t ht
      interval_cases t
      · simpa using hgrid k le_rfl
      · convert hj1 using 1
        push_cast
        rw [hD₃']
        ring)
    (by
      grw [hIA _ _ (by omega) le_rfl, hJB _ _ (by positivity) (by push_cast; rw [hD₃']; linarith)]
      omega)
  refine ⟨F₁ ∪ F₂ ∪ F₃, union_subset (union_subset (hF₁.trans inter_subset_left)
    (hF₂.trans inter_subset_left)) (hF₃.trans inter_subset_left), ?_, ?_⟩
  · grw [card_union_le, card_union_le, hF₁c, hF₂c, hF₃c]
    have : k + 1 ≤ j / d := by
      rw [Nat.le_div_iff_mul_le (by omega), add_mul, one_mul]
      omega
    have := Nat.pow_le_pow_left this 2
    omega
  have hA₁ : A ∩ Icc 0 (6 * d - 1) ⊆ Icc 0 (6 * d - 1) := inter_subset_right
  have hA₂ : A ∩ Icc (6 * d) (i - 6 * d - 1) ⊆ Icc (6 * d) (i - 6 * d - 1) := inter_subset_right
  have hA₃ : A ∩ Icc (i - 6 * d) (i - 1) ⊆ Icc (i - 6 * d) (i - 1) := inter_subset_right
  have h₁₂ := card_add_add_card_add_le hA₁ (hF₁.trans inter_subset_right) hA₂
    (hF₂.trans inter_subset_right) (by push_cast; omega)
  have h₁₂₃ := card_add_add_card_add_le
    (union_subset_Icc hA₁ hA₂ (by positivity) (by omega))
    (union_subset_Icc (hF₁.trans inter_subset_right) (hF₂.trans inter_subset_right) (by omega)
      (by push_cast; nlinarith))
    hA₃ (hF₃.trans inter_subset_right) (by omega)
  have hAcover : #A ≤ #(A ∩ Icc 0 (6 * d - 1)) + #(A ∩ Icc (6 * d) (i - 6 * d - 1)) +
      #(A ∩ Icc (i - 6 * d) (i - 1)) := by
    grw [← card_union_le, ← card_union_le]
    refine card_le_card ?_
    intro u hu
    have := mem_Icc.1 (hA hu)
    simp only [mem_union, mem_inter, mem_Icc, hu, true_and]
    omega
  have hsub : (A ∩ Icc 0 (6 * d - 1) ∪ A ∩ Icc (6 * d) (i - 6 * d - 1) ∪
      A ∩ Icc (i - 6 * d) (i - 1)) + (F₁ ∪ F₂ ∪ F₃) ⊆ A + (F₁ ∪ F₂ ∪ F₃) :=
    add_subset_add (union_subset (union_subset inter_subset_left inter_subset_left)
      inter_subset_left) le_rfl
  have := card_le_card hsub
  have : (q : ℤ) + k * d + D₃ + 1 = j := by rw [hD₃']; ring
  omega

/-- **Intervals.** If `A = [0, i - 1]` and `B = [0, j - 1]` with `i, j > 0`, then some `F ⊆ B`
with `#F ≤ j / i + 2` has `#A + j ≤ #(A + F) + 1`. -/
theorem exists_subset_card_le_add_le_card_add_of_Icc {A B : Finset ℤ} {i j : ℕ} (hi : 0 < i)
    (hj : 0 < j) (hA : A = Icc 0 (i - 1 : ℤ)) (hB : B = Icc 0 (j - 1 : ℤ)) :
    ∃ F ⊆ B, #F ≤ j / i + 2 ∧ #A + j ≤ #(A + F) + 1 := by
  subst hA hB
  refine ⟨(range ((j - 1) / i + 1)).image (fun t : ℕ ↦ (t * i : ℤ)) ∪ {(j - 1 : ℤ)}, ?_, ?_, ?_⟩
  · refine union_subset ?_ (singleton_subset_iff.2 (mem_Icc.2 ⟨by omega, le_rfl⟩))
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have : t * i ≤ j - 1 := (Nat.le_div_iff_mul_le hi).1 (Nat.lt_succ_iff.1 (mem_range.1 ht))
    have h : ((t * i : ℕ) : ℤ) + 1 ≤ j := by exact_mod_cast (by omega : t * i + 1 ≤ j)
    push_cast at h
    exact mem_Icc.2 ⟨by positivity, by linarith⟩
  · grw [card_union_le, card_image_le, card_range, card_singleton,
      Nat.div_le_div_right (Nat.sub_le j 1)]
  have hcov : Icc 0 (i + j - 2 : ℤ) ⊆ Icc 0 (i - 1 : ℤ) +
      ((range ((j - 1) / i + 1)).image (fun t : ℕ ↦ (t * i : ℤ)) ∪ {(j - 1 : ℤ)}) := by
    intro w hw
    rw [mem_Icc] at hw
    by_cases hwj : (j - 1 : ℤ) ≤ w
    · exact mem_add.2 ⟨w - (j - 1), mem_Icc.2 ⟨by omega, by omega⟩, j - 1,
        mem_union_right _ (mem_singleton_self _), by ring⟩
    lift w to ℕ using hw.1
    refine mem_add.2 ⟨(w % i : ℕ), mem_Icc.2 ⟨by positivity, ?_⟩, ((w / i * i : ℕ) : ℤ),
      mem_union_left _ (mem_image.2 ⟨w / i, mem_range.2 (Nat.lt_succ_iff.2
        (Nat.div_le_div_right (by omega))), by push_cast; rfl⟩), by
          exact_mod_cast Nat.mod_add_div' w i⟩
    have := Nat.mod_lt w hi
    omega
  grw [← card_le_card hcov, Int.card_Icc, Int.card_Icc]
  omega

end LargeSumsetsFromSmallSubsets.FewTranslates
