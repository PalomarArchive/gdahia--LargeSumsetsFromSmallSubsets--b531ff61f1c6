/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Basic.Real.Basic
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport
import LargeSumsetsFromSmallSubsets.ThreeTranslates.DifferenceSet
import LargeSumsetsFromSmallSubsets.ThreeTranslates.SparseInterval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# The structure of `B` in Theorem 5

The reduction in the proof of Theorem 5 of Bollobás, Leader and Tiba to the cutting lemma. Let
`A, B ⊆ ZMod p` be nonempty with `2 * 10 ^ 7 * #B ≤ β * #A` and `#A + #B ≤ (1 - β) * p`. Either
three points `b₁, b₂, b₃ ∈ B` satisfy `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`, or an affine map
`x ↦ u * x + v` with `u ≠ 0` takes `B` into `[0, m]` with `0` and `m` in the image, where
`1 ≤ m` and `6 * m ≤ p`, and some window `μ + [-m, 5 * m - 1]` meets the image of `A` in at
most `(#B - 1) / 12` points.

If `#B ≤ 2`, the Cauchy-Davenport theorem gives the three points. If some `b, b' ∈ B` satisfy
`#B - 1 ≤ #((A + {b - b'}) \ A)`, the points `b', b, b` work. Otherwise the difference set lemma
shows that `#(B - B)` is close to `2 * #B`, Corollary 24 puts `B` in an arithmetic progression with
at most `#B / 20` holes, and an affine map carries this progression to an interval `[0, m]`. The
sparse interval lemma then gives the window.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_affine_image_subset_image_range`: a set in
  a short progression is the affine image of a set in `[0, m]` containing `0` and `m`.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_le_card_add_three_or_exists_affine`: the
  reduction.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.ThreeTranslates

open NearCauchyDavenport

private lemma image_add_singleton {R : Type*} [CommRing R] [DecidableEq R] (u v : R) (A : Finset R)
    (c : R) : (A + {c}).image (fun x ↦ u * x + v) = A.image (fun x ↦ u * x + v) + {u * c} := by
  ext y
  simp only [mem_image, mem_add_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x - c, hx, by ring⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x + c, by simpa using hx, by linear_combination hxy⟩

/-- An affine map `x ↦ u * x + v` with `u ≠ 0` takes the points of `A` outside its translate by
`c` to the points of the image outside its translate by `u * c`. -/
private lemma card_image_add_singleton_sdiff {K : Type*} [Field K] [DecidableEq K] {u : K}
    (hu : u ≠ 0) (v : K) (A : Finset K) (c : K) :
    #((A.image (fun x ↦ u * x + v) + {u * c}) \ A.image (fun x ↦ u * x + v)) =
      #((A + {c}) \ A) := by
  have hinj : Function.Injective fun x ↦ u * x + v := by
    intro x y h
    simpa [hu] using h
  rw [← image_add_singleton, ← image_sdiff _ _ hinj, card_image_of_injective _ hinj]

variable {p : ℕ} [Fact p.Prime]

/-- Two points: if `#B ≤ 2`, the Cauchy-Davenport theorem gives three points of `B`. -/
private lemma exists_le_card_add_of_card_le_two {A B : Finset (ZMod p)} (hA : A.Nonempty)
    (hB : B.Nonempty) (hB₂ : #B ≤ 2) (hAp : #A + 1 ≤ p) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  have := ZMod.cauchy_davenport (Fact.out : p.Prime) hA hB
  rcases (by have := hB.card_pos; grind : #B = 1 ∨ #B = 2) with h | h
  · obtain ⟨x, rfl⟩ := card_eq_one.1 h
    exact ⟨x, mem_singleton_self x, x, mem_singleton_self x, x, mem_singleton_self x, by simp⟩
  · obtain ⟨x, y, -, rfl⟩ := card_eq_two.1 h
    refine ⟨x, by simp, y, by simp, y, by simp, ?_⟩
    rw [insert_eq_of_mem (mem_singleton_self y)]
    grind

/-- Normalization: if `B` is nonempty and lies in a progression `P` of difference `d ≠ 0`
with `#P < p`, then an affine map `x ↦ u * x + v` with `u ≠ 0` takes `B` into `[0, m]`, with `0`
and `m` in the image, where `m + 1 ≤ #P`. -/
lemma exists_affine_image_subset_image_range {B : Finset (ZMod p)} {a d : ZMod p} {L : ℕ}
    (hd : d ≠ 0) (hB : B.Nonempty) (hBP : B ⊆ arithProg a d L) (hP : #(arithProg a d L) < p) :
    ∃ u v : ZMod p, ∃ m : ℕ, u ≠ 0 ∧
      B.image (fun x ↦ u * x + v) ⊆ (range (m + 1)).image (fun i : ℕ ↦ (i : ZMod p)) ∧
      0 ∈ B.image (fun x ↦ u * x + v) ∧ (m : ZMod p) ∈ B.image (fun x ↦ u * x + v) ∧
      m + 1 ≤ #(arithProg a d L) := by
  set I := {i ∈ range L | a + ((i : ℕ) : ZMod p) * d ∈ B}
  have hI : I.Nonempty := by
    obtain ⟨x, hx⟩ := hB
    obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 (hBP hx)
    exact ⟨i, mem_filter.2 ⟨mem_range.2 hi, hx⟩⟩
  obtain ⟨-, hi₀B⟩ := mem_filter.1 (I.min'_mem hI)
  obtain ⟨hi₁L, hi₁B⟩ := mem_filter.1 (I.max'_mem hI)
  have hφ (i : ℕ) : d⁻¹ * (a + i * d) + (-(d⁻¹ * a) - I.min' hI) = i - I.min' hI := by
    field_simp
    ring
  have hle := I.min'_le _ (I.max'_mem hI)
  refine ⟨d⁻¹, -(d⁻¹ * a) - I.min' hI, I.max' hI - I.min' hI, inv_ne_zero hd, ?_,
    mem_image.2 ⟨_, hi₀B, by rw [hφ, sub_self]⟩,
    mem_image.2 ⟨_, hi₁B, by rw [hφ, Nat.cast_sub hle]⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 (hBP hx)
    have hiI : i ∈ I := mem_filter.2 ⟨mem_range.2 hi, hx⟩
    have := I.le_max' i hiI
    refine mem_image.2 ⟨i - I.min' hI, mem_range.2 (by grind), ?_⟩
    rw [hφ, Nat.cast_sub (I.min'_le i hiI)]
  · have hQ : arithProg (a + I.min' hI * d) d (min (I.max' hI - I.min' hI + 1) p) ⊆
        arithProg a d L := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_arithProg.1 hy
      have := mem_range.1 hi₁L
      exact mem_arithProg.2 ⟨I.min' hI + j, by grind, by push_cast; ring⟩
    have := card_le_card hQ
    rw [card_arithProg hd (min_le_right _ _)] at this
    grind

/-- The structure of `B`: if `#B ≥ 3`, `4 * #B ≤ p` and
`#(B - B) < (2 + 1 / 10 ^ 6) * (#B - 2) + 1`, then an affine map `x ↦ u * x + v` with `u ≠ 0`
takes `B` into `[0, m]`, with `0` and `m` in the image, where `20 * (m + 1) ≤ 21 * #B`. -/
private lemma exists_affine_image_subset_image_range_of_card_sub_lt {B : Finset (ZMod p)}
    (hB : 3 ≤ #B) (hBp : 4 * #B ≤ p) (h : #(B - B) < (2 + 1 / 10 ^ 6 : ℝ) * (#B - 2) + 1) :
    ∃ u v : ZMod p, ∃ m : ℕ, u ≠ 0 ∧
      B.image (fun x ↦ u * x + v) ⊆ (range (m + 1)).image (fun i : ℕ ↦ (i : ZMod p)) ∧
      0 ∈ B.image (fun x ↦ u * x + v) ∧ (m : ZMod p) ∈ B.image (fun x ↦ u * x + v) ∧
      20 * (m + 1) ≤ 21 * #B := by
  have hε : epsilon (1 / 2) (1 / 20) = 1 / 10 ^ 6 := by norm_num [epsilon]
  have hBp' : (4 * #B : ℝ) ≤ p := by exact_mod_cast hBp
  obtain ⟨a, -, d, L, -, hd, hBP, -, hholes, -⟩ :=
    exists_subset_arithProg_of_card_add_le (β := 1 / 2) (γ := 1 / 20) (by norm_num) (by norm_num)
      (A := B) (B := -B) (by grind) (by grind [card_neg]) (by rw [card_neg]; linarith)
      (by rw [sub_eq_add_neg] at h; rw [card_neg, min_self, hε]; linarith)
  rw [card_neg, min_self] at hholes
  have hB' : (3 : ℝ) ≤ #B := by exact_mod_cast hB
  have hP : (#(arithProg a d L) : ℝ) ≤ 21 / 20 * #B := by
    rw [← card_sdiff_add_card_eq_card hBP]
    push_cast
    linarith
  obtain ⟨u, v, m, hu, hsub, h0, hm, hmP⟩ := exists_affine_image_subset_image_range hd
    (card_pos.1 (by grind)) hBP (by exact_mod_cast (by linarith : (#(arithProg a d L) : ℝ) < p))
  refine ⟨u, v, m, hu, hsub, h0, hm, ?_⟩
  have : (20 * (m + 1) : ℝ) ≤ 21 * #B := by
    have : ((m + 1 : ℕ) : ℝ) ≤ #(arithProg a d L) := by exact_mod_cast hmP
    push_cast at this
    linarith
  exact_mod_cast this

/-- The final count: a window meeting the image of `A` in `s` points with
`s * q ≤ 42 * (b - 2) * m`, where `2 * 10 ^ 7 * b ≤ q` and `20 * (m + 1) ≤ 21 * b`, has
`12 * s ≤ b - 1`. -/
private lemma twelve_mul_le_of_mul_le {s b m q : ℕ} (hb : 3 ≤ b) (hq : 2 * 10 ^ 7 * b ≤ q)
    (hm : 20 * (m + 1) ≤ 21 * b) (h : s * q ≤ 42 * (b - 2) * m) : 12 * s ≤ b - 1 := by
  have h₁ : s * (2 * 10 ^ 7) * b ≤ 42 * m * b := by
    grw [mul_assoc, hq, h, Nat.sub_le b 2, mul_right_comm]
  have := Nat.le_of_mul_le_mul_right h₁ (by grind)
  grind

/-- The size conditions of Theorem 5: if `B` is nonempty, `2 * 10 ^ 7 * #B ≤ β * #A` and
`#A + #B ≤ (1 - β) * p` with `β > 0`, then `2 * 10 ^ 7 * #B` is at most `#A` and at most
`p - #A`, the latter both in `ℝ` and in `ℕ`. -/
private lemma mul_card_le_card_and_le_sub {β : ℝ} (hβ : 0 < β) {A B : Finset (ZMod p)}
    (hB : B.Nonempty) (hBA : 2 * 10 ^ 7 * #B ≤ β * #A) (hp : #A + #B ≤ (1 - β) * p) :
    2 * 10 ^ 7 * #B ≤ #A ∧ 2 * 10 ^ 7 * #B ≤ (p - #A : ℝ) ∧ 2 * 10 ^ 7 * #B ≤ p - #A := by
  have hAp : #A ≤ p := by simpa using card_le_univ A
  have hB₁ : (1 : ℝ) ≤ #B := by exact_mod_cast hB.card_pos
  have hβ₁ : β ≤ 1 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.2 h.le) (p.cast_nonneg : (0 : ℝ) ≤ p)]
  have hA' : (2 * 10 ^ 7 * #B : ℝ) ≤ #A := by nlinarith [(#A).cast_nonneg (α := ℝ)]
  have hAc' : (2 * 10 ^ 7 * #B : ℝ) ≤ p - #A := by
    nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hAp : (#A : ℝ) ≤ p) hβ.le]
  refine ⟨by exact_mod_cast hA', hAc', ?_⟩
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sub hAp]
  exact_mod_cast hAc'

/-- The reduction in Theorem 5. Let `A, B ⊆ ZMod p` with `B` nonempty,
`2 * 10 ^ 7 * #B ≤ β * #A` and `#A + #B ≤ (1 - β) * p`, where `β > 0`. Either some
`b₁, b₂, b₃ ∈ B` satisfy `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`, or an affine map
`x ↦ u * x + v` with `u ≠ 0` takes `B` into `[0, m]`, with `0` and `m` in the image, where
`1 ≤ m` and `6 * m ≤ p`, and some window `μ + [-m, 5 * m - 1]` meets the image of `A` in at most
`(#B - 1) / 12` points. -/
lemma exists_le_card_add_three_or_exists_affine {β : ℝ} (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hB : B.Nonempty) (hBA : 2 * 10 ^ 7 * #B ≤ β * #A)
    (hp : #A + #B ≤ (1 - β) * p) :
    (∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃})) ∨
      ∃ u v μ : ZMod p, ∃ m : ℕ, u ≠ 0 ∧ 1 ≤ m ∧ 6 * m ≤ p ∧
        B.image (fun x ↦ u * x + v) ⊆ (range (m + 1)).image (fun i : ℕ ↦ (i : ZMod p)) ∧
        0 ∈ B.image (fun x ↦ u * x + v) ∧ (m : ZMod p) ∈ B.image (fun x ↦ u * x + v) ∧
        12 * #(A.image (fun x ↦ u * x + v) ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) ≤
          #B - 1 := by
  have hB₀ := hB.card_pos
  obtain ⟨hA, hAc', hAc⟩ := mul_card_le_card_and_le_sub hβ hB hBA hp
  have hA' : (2 * 10 ^ 7 * #B : ℝ) ≤ #A := by exact_mod_cast hA
  rcases le_or_gt #B 2 with hB₂ | hB₃
  · exact Or.inl (exists_le_card_add_of_card_le_two (card_pos.1 (by grind)) hB hB₂ (by grind))
  by_cases hf : ∃ b ∈ B, ∃ b' ∈ B, #B - 1 ≤ #((A + {b - b'}) \ A)
  · obtain ⟨b, hb, b', hb', h⟩ := hf
    refine Or.inl ⟨b', hb', b, hb, b, hb, ?_⟩
    rw [insert_eq_of_mem (mem_singleton_self b), card_add_pair]
    grind
  push Not at hf
  have hfB : ∀ c ∈ B - B, #((A + {c}) \ A) ≤ #B - 2 := by
    intro c hc
    obtain ⟨b, hb, b', hb', rfl⟩ := mem_sub.1 hc
    have := hf b hb b' hb'
    grind
  obtain ⟨u, v, m, hu, hsub, h0, hm, hmB⟩ :=
    exists_affine_image_subset_image_range_of_card_sub_lt (B := B) (by grind) (by grind)
      (card_sub_lt_of_card_add_singleton_sdiff_le (η := 1 / 10 ^ 6) (by grind) (by norm_num)
        (by norm_num) hfB (by linarith) (by linarith))
  have hinj : Function.Injective fun x ↦ u * x + v := by
    intro x y h
    simpa [hu] using h
  have hBm := (card_le_card hsub).trans card_image_le
  rw [card_range, card_image_of_injective _ hinj] at hBm
  obtain ⟨μ, hμ⟩ := exists_card_inter_mul_le (l := #B - 2) (A := A.image fun x ↦ u * x + v)
    (by grind [card_image_of_injective _ hinj]) hsub
    (by rwa [card_image_of_injective _ hinj]) (by
      intro c hc
      obtain ⟨_, hx, _, hy, rfl⟩ := mem_sub.1 hc
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hy
      rw [(by ring : u * b + v - (u * b' + v) = u * (b - b')), card_image_add_singleton_sdiff hu]
      exact hfB _ (sub_mem_sub hb hb'))
  rw [card_image_of_injective _ hinj] at hμ
  exact Or.inr ⟨u, v, μ, m, hu, by grind, by grind, hsub, h0, hm,
    twelve_mul_le_of_mul_le (by grind) hAc hmB hμ⟩

/-- An injective affine map `x ↦ u * x + v` preserves the size of sumsets. -/
lemma card_image_add_image_mul_add {K : Type*} [Field K] [DecidableEq K] {u : K} (hu : u ≠ 0)
    (v : K) (s t : Finset K) :
    #(s.image (fun x ↦ u * x + v) + t.image (fun x ↦ u * x + v)) = #(s + t) := by
  have : (s + t).image (fun x ↦ u * x + (v + v)) =
      s.image (fun x ↦ u * x + v) + t.image (fun x ↦ u * x + v) :=
    image_image₂_distrib fun a b ↦ by ring
  rw [← this]
  exact card_image_of_injective _ fun x y h ↦ mul_left_cancel₀ hu (add_right_cancel h)

end LargeSumsetsFromSmallSubsets.ThreeTranslates
