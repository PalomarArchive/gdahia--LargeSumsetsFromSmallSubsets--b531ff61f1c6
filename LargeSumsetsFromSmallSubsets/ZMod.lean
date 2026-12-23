/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import LargeSumsetsFromSmallSubsets.PopularSums
import LargeSumsetsFromSmallSubsets.FewTranslates.Approximation
import LargeSumsetsFromSmallSubsets.FewTranslates.NearInterval
import LargeSumsetsFromSmallSubsets.FewTranslates.RestrictedSum
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Cutting
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Residues
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Structure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Few translates in `ZMod p`

Theorems 27, 3, 4, 5, 6, 7 and 9 of Bollobás, Leader and Tiba, *Large sumsets from small
subsets*.
Let `A, B ⊆ ZMod p` with `α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. If every set
`D ⊆ B` of at most `c α β` points has `#(A + D) ≤ #A + #B - 1 + r`, where
`r ≤ ε₀ β * min #A #B`, then `B` lies in a progression of `#B + r` terms. In particular some
`D ⊆ B` of at most `c α β` points has `#(A + D) ≥ #A + #B - 1`. If `A` is large and at most `d`
partners are forbidden for each `a ∈ A`, then the restricted sumset of `A` has at least
`2 * #A - 1 - 2 * d` points. Three points of `B` suffice when `B` is much smaller than `A`
(Theorem 5, from the reduction of `ThreeTranslates.Structure` and the cutting lemma) or when `B`
is an interval and `A` is small (Theorem 6, from the cutting lemma and averaging).

## Main definitions

* `LargeSumsetsFromSmallSubsets.FewTranslates.ε₀`: the constant `ε = β / 10 ^ 7`.
* `LargeSumsetsFromSmallSubsets.FewTranslates.c`: the number of points `c(α, β)`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_arithProg_of_forall_card_add_le`: Theorem 27.
* `LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add`: Theorem 4.
* `LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_card_eq`: Theorem 3.
* `LargeSumsetsFromSmallSubsets.exists_subset_arithProg_of_forall_card_add_le_mul_card`:
  Theorem 7.
* `LargeSumsetsFromSmallSubsets.two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset`:
  Theorem 9.
* `LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_mul_card_le`: Theorem 5.
* `LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_mul_card_le`: Theorem 4
  without the hypothesis `α * #A ≤ #B`.
* `LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_eq_image_range`: Theorem 6.
-/

@[expose] public section

open Finset
open scoped Pointwise
open LargeSumsetsFromSmallSubsets.NearCauchyDavenport

namespace LargeSumsetsFromSmallSubsets

namespace FewTranslates

/-- The constant `ε = β / 10 ^ 7` of Theorem 27 of Bollobás, Leader and Tiba. It depends only on
`β`. The numerals are natural numbers, so that the definition contains no proofs. -/
noncomputable def ε₀ (β : ℝ) : ℝ := β / (10 : ℕ) ^ 7

private lemma ε₀_eq (β : ℝ) : ε₀ β = β / 10 ^ 7 := by
  simp [ε₀]

lemma ε₀_pos {β : ℝ} (hβ : 0 < β) : 0 < ε₀ β := by
  rw [ε₀_eq]
  positivity

/-- The number `c(α, β)` of points of Theorem 27 of Bollobás, Leader and Tiba: twice the number of
translates of Theorem 8' for `K = 4 / α` and `μ = α * β / 10 ^ 9`. -/
noncomputable def c (α β : ℝ) : ℕ := 2 * C ((4 : ℕ) / α) (α * β / (10 : ℕ) ^ 9)

/-- `c(α, β)` points are enough for the translates of Theorem 8' with `K = 4 / α` and
`μ = α * ε₀ β / 100`, together with the points used for sets close to progressions. -/
lemma le_c {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    C (4 / α) (α * ε₀ β / 100) + ⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 11 ≤ c α β := by
  rw [c, (by rw [ε₀_eq]; ring : α * ε₀ β / 100 = α * β / 10 ^ 9)]
  push_cast
  set t := max (4 / α) 1 / min (α * β / 10 ^ 9) (1 / 2) with ht
  have hm : 0 < min (α * β / 10 ^ 9) (1 / 2) := lt_min (by positivity) (by norm_num)
  have h64 : 4 / α / (1 / 2) ≤ t :=
    div_le_div₀ (by positivity) (le_max_left _ _) hm (min_le_right _ _)
  have h32 : 1 / (α * β / 10 ^ 9) ≤ t :=
    div_le_div₀ (by positivity) (le_max_right _ _) hm (min_le_left _ _)
  have ht2 : 2 ≤ t := by
    rw [ht, le_div_iff₀ hm]
    linarith [le_max_right (4 / α) 1, min_le_right (α * β / 10 ^ 9) (1 / 2)]
  have hn : (⌈64 / α⌉₊ : ℝ) ≤ 8 * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith [(by ring : 64 / α = 8 * (4 / α / (1 / 2)))])
  have hk : (⌈32 / (α * β)⌉₊ : ℝ) ≤ t + 1 := by
    grw [(Nat.ceil_lt_add_one (by positivity)).le, ← h32, one_div_div]
    gcongr
    norm_num
  have hsum : (⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 11 : ℝ) ≤ C (4 / α) (α * β / 10 ^ 9) := by
    refine le_trans ?_ (pow_le_C (4 / α) (by positivity))
    rw [← ht, pow_add t 98 2]
    grw [hn, hk, ← ht2]
    nlinarith
  have : ⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 11 ≤ C (4 / α) (α * β / 10 ^ 9) := by
    exact_mod_cast hsum
  grind

end FewTranslates

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- If `α * #B ≤ #A` and `α * #A ≤ #B` with `A` nonempty, then `α ≤ 1`, `α * #B ≤ min #A #B` and
`α * (#A + #B) ≤ 2 * min #A #B`. -/
private lemma mul_card_le_min {α : ℝ} {A B : Finset (ZMod p)} (hA : 0 < #A)
    (hAB : α * #B ≤ #A) (hBA : α * #A ≤ #B) :
    α ≤ 1 ∧ α * #B ≤ min #A #B ∧ α * (#A + #B) ≤ 2 * min #A #B := by
  have hA' : (0 : ℝ) < #A := by exact_mod_cast hA
  have hα₁ : α ≤ 1 := by
    by_contra! hα₁
    linarith [mul_lt_mul_of_pos_right hα₁ (by positivity : (0 : ℝ) < #A + #B)]
  refine ⟨hα₁, ?_⟩
  rcases min_choice #A #B with hm | hm <;> rw [hm] <;> constructor <;>
    linarith [mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg (α := ℝ) #A),
      mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg (α := ℝ) #B)]

/-- The approximation step of Theorem 27: under its hypotheses, Theorem 8' with `K = 4 / α` and
`μ = α * ε₀ β / 100` places `A` and `B` close to progressions `P` and `J` of a common difference, up
to `β / 400 * min #A #B` and `5 * (β / 400) * min #A #B` points. -/
private lemma exists_arithProg_card_sdiff_le_of_forall_card_add_le {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : α * #B ≤ #A)
    (hBA : α * #A ≤ #B) (hp : #A + #B ≤ (1 - β) * p) {r : ℤ}
    (hr : r ≤ FewTranslates.ε₀ β * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ FewTranslates.c α β → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ a b d : ZMod p, ∃ i j : ℕ, d ≠ 0 ∧ b ∈ B ∧ b + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b d j ∧
      #(arithProg a d i \ A) ≤ β / 400 * min #A #B ∧
      #(A \ arithProg a d i) ≤ β / 400 * min #A #B ∧
      #(arithProg b d j \ B) ≤ 5 * (β / 400) * min #A #B ∧ i ≤ #A + β / 400 * min #A #B ∧
      j ≤ #B + 5 * (β / 400) * min #A #B := by
  have hε := FewTranslates.ε₀_eq β
  have hm2 : (2 : ℝ) ≤ min #A #B := by exact_mod_cast le_min hA hB
  obtain ⟨hα₁, -, hαm₂⟩ := mul_card_le_min (by grind) hAB hBA
  have hβ₁ : β < 1 := by
    by_contra! hb
    have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
    linarith [mul_nonneg (sub_nonneg.2 hb) (Nat.cast_nonneg (α := ℝ) p),
      (Nat.cast_nonneg (α := ℝ) #B)]
  have hεm : 0 ≤ FewTranslates.ε₀ β * min #A #B := by
    rw [hε]
    positivity
  exact FewTranslates.exists_arithProg_card_sdiff_le (δ := β / 400)
    (μ := α * FewTranslates.ε₀ β / 100) (K := 4 / α) hβ (by positivity) (by linarith)
    (by
      rw [hε, ε₀, le_div_iff₀ (by norm_num)]
      refine le_min ?_ (le_min ?_ ?_) <;> linarith)
    (by rw [hε]; positivity) (by rw [hε]; nlinarith) (by rw [le_div_iff₀ hα]; linarith)
    hA hB hp (by linarith [mul_le_mul_of_nonneg_left hαm₂ (FewTranslates.ε₀_pos hβ).le])
    (by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hα]
      nlinarith [mul_le_mul_of_nonneg_left hα₁ hεm])
    hr (fun D hD hDc ↦ h D hD (by grind [FewTranslates.le_c hα hβ]))

/-- **Theorem 27** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`2 ≤ #A`, `2 ≤ #B`, `α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. If every
`D ⊆ B` of at most `c α β` points has `#(A + D) ≤ #A + #B - 1 + r`, where
`r ≤ ε₀ β * min #A #B`, then `B` lies in a progression of `#B + r` terms. -/
lemma exists_subset_arithProg_of_forall_card_add_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : α * #B ≤ #A)
    (hBA : α * #A ≤ #B) (hp : #A + #B ≤ (1 - β) * p) {r : ℤ}
    (hr : r ≤ FewTranslates.ε₀ β * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ FewTranslates.c α β → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ b d : ZMod p, B ⊆ arithProg b d (#B + r).toNat := by
  obtain ⟨a₀, b₀, d, i, j, hd, hb, hb', hBJ, hPA, hAP, hJB, hi, hj⟩ :=
    exists_arithProg_card_sdiff_le_of_forall_card_add_le hα hβ hA hB hAB hBA hp hr h
  obtain ⟨F, hF, hFc, hFA⟩ := FewTranslates.exists_subset_card_le_add_le_card_add_of_card_sdiff_le
    hα hβ le_rfl hd hA hB (mul_card_le_min (by grind) hAB hBA).2.1 hp hb hb' hBJ hPA hAP hJB hi hj
  have := h F hF (by grind [FewTranslates.le_c hα hβ])
  exact ⟨b₀, d, hBJ.trans (arithProg_mono (by grind))⟩

/-- **Theorem 4** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. Then some `D ⊆ B` of at most
`c α β` points has `#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hAB : α * #B ≤ #A) (hBA : α * #A ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α β ∧ #A + #B - 1 ≤ #(A + D) := by
  by_cases hBc : #B ≤ FewTranslates.c α β
  · refine ⟨B, subset_rfl, hBc, ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [card_empty, Nat.cast_zero] at hAB
      have : #B = 0 := by exact_mod_cast (by nlinarith : (#B : ℝ) ≤ 0).antisymm (Nat.cast_nonneg _)
      simp [this]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [card_empty, Nat.cast_zero] at hBA
      have : #A = 0 := by exact_mod_cast (by nlinarith : (#A : ℝ) ≤ 0).antisymm (Nat.cast_nonneg _)
      simp [this]
    have := ZMod.cauchy_davenport (Fact.out : p.Prime) hA hB
    have : #A + #B ≤ p := by
      exact_mod_cast (by linarith [mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) p)] :
        (#A + #B : ℝ) ≤ p)
    grind
  have hn : ⌈64 / α⌉₊ ≤ #B := by
    linarith [Nat.le_self_pow two_ne_zero ⌈64 / α⌉₊, FewTranslates.le_c hα hβ]
  have hA : (64 : ℝ) ≤ #A := by
    linarith [(div_le_iff₀' hα).1 (Nat.le_ceil (64 / α)),
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 hn : (⌈64 / α⌉₊ : ℝ) ≤ #B) hα.le]
  have hεm := mul_nonneg (FewTranslates.ε₀_pos hβ).le (Nat.cast_nonneg (α := ℝ) (min #A #B))
  by_contra! hcon
  obtain ⟨b, d, hBd⟩ := exists_subset_arithProg_of_forall_card_add_le hα hβ (r := -1)
    (by exact_mod_cast (by linarith : (2 : ℝ) ≤ #A)) (by grind [FewTranslates.le_c hα hβ])
    hAB hBA hp (by rw [Int.cast_neg, Int.cast_one]; linarith) (fun D hD hDc ↦ by grind)
  have := (card_le_card hBd).trans (card_arithProg_le _ _ _)
  grind

/-- **Theorem 3** of Bollobás, Leader and Tiba. If `A, B ⊆ ZMod p` have `#A = #B` and
`3 * #B ≤ p`, then some `D ⊆ B` of at most `c 1 (1 / 3)` points has
`#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add_of_card_eq {A B : Finset (ZMod p)}
    (hAB : #A = #B) (hp : 3 * #B ≤ p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c 1 (1 / 3) ∧ #A + #B - 1 ≤ #(A + D) := by
  have : (3 * #B : ℝ) ≤ p := by exact_mod_cast hp
  exact exists_subset_card_le_add_le_card_add one_pos (by norm_num) (by simp [hAB])
    (by simp [hAB]) (by rw [hAB]; linarith)

/-- **Theorem 7** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`2 ≤ #A`, `2 ≤ #B`, `α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. If every `D ⊆ B` of at
most `c α β` points has `#(A + D) ≤ #A + #B - 1 + r`, where `r ≤ α * ε₀ β * #B`, then `B` lies in an
arithmetic progression of `#B + r` terms. The progression is written out, so that the statement uses
only Mathlib definitions. -/
theorem exists_subset_arithProg_of_forall_card_add_le_mul_card {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : α * #B ≤ #A)
    (hBA : α * #A ≤ #B) (hp : #A + #B ≤ (1 - β) * p) {r : ℤ}
    (hr : r ≤ α * FewTranslates.ε₀ β * #B)
    (h : ∀ D ⊆ B, #D ≤ FewTranslates.c α β → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ b d : ZMod p, B ⊆ (range (#B + r).toNat).image fun i : ℕ ↦ b + i * d := by
  refine exists_subset_arithProg_of_forall_card_add_le hα hβ hA hB hAB hBA hp ?_ h
  have hα₁ : α ≤ 1 := by
    by_contra! hα₁
    linarith [mul_lt_mul_of_pos_right hα₁ (by positivity : (0 : ℝ) < #A + #B)]
  have : α * #B ≤ min #A #B := by
    rcases min_choice #A #B with hm | hm <;> rw [hm]
    · exact hAB
    · linarith [mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg (α := ℝ) #B)]
  linarith [mul_le_mul_of_nonneg_left this (FewTranslates.ε₀_pos hβ).le]

/-- **Theorem 9** of Bollobás, Leader and Tiba. Let `β > 0` and let `A ⊆ ZMod p` with
`2 * #A ≤ (1 - β) * p` and `c 1 β * d + 1 ≤ ε₀ β * #A`. If at most `d` partners `b ∈ F a` are
forbidden for each `a ∈ A`, then the restricted sumset of the sums `a + b` with `a, b ∈ A` and
`b ∉ F a` has at least `2 * #A - 1 - 2 * d` points. -/
theorem two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset {β : ℝ} (hβ : 0 < β)
    {A : Finset (ZMod p)} {F : ZMod p → Finset (ZMod p)} {d : ℕ} (hF : ∀ a ∈ A, #(F a) ≤ d)
    (hA : FewTranslates.c 1 β * d + 1 ≤ FewTranslates.ε₀ β * #A)
    (hp : 2 * #A ≤ (1 - β) * p) :
    2 * #A - 1 - 2 * d ≤ #(((A ×ˢ A).filter fun (a, b) ↦ b ∉ F a).image fun (a, b) ↦ a + b) := by
  have hε := FewTranslates.ε₀_eq β
  have hcd := mul_nonneg (Nat.cast_nonneg (α := ℝ) (FewTranslates.c 1 β)) (Nat.cast_nonneg d)
  have hβ₁ : β < 1 := by
    by_contra! hb
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (Nat.cast_nonneg (α := ℝ) p)]
  have hA2 : 2 ≤ #A := by exact_mod_cast (by nlinarith : (2 : ℝ) ≤ #A)
  by_cases h : ∀ D ⊆ A, #D ≤ FewTranslates.c 1 β →
      #(A + D) ≤ #A + #A - 1 + ((FewTranslates.c 1 β * d : ℕ) : ℤ)
  · obtain ⟨b, e, hAP⟩ := exists_subset_arithProg_of_forall_card_add_le one_pos hβ hA2 hA2
      (by simp) (by simp) (by linarith) (by rw [min_self]; push_cast; linarith) h
    rw [← Nat.cast_add, Int.toNat_natCast] at hAP
    have : 2 * (#A + FewTranslates.c 1 β * d) < p := by
      exact_mod_cast (by nlinarith : 2 * (#A + FewTranslates.c 1 β * d) < (p : ℝ))
    obtain ⟨D, hDA, hD, hAD⟩ :=
      FewTranslates.exists_subset_two_mul_card_sub_one_le_card_add hA2 hAP (by grind)
    grw [← FewTranslates.card_add_sub_card_mul_le_card_restricted_sumset hDA hF]
    grind [Nat.mul_le_mul_right d hD]
  · push Not at h
    obtain ⟨D, hDA, hD, hAD⟩ := h
    grw [← FewTranslates.card_add_sub_card_mul_le_card_restricted_sumset hDA hF]
    grind [Nat.mul_le_mul_right d hD]

/-- **Theorem 5** of Bollobás, Leader and Tiba, with `α = β / (2 * 10 ^ 7)`. Let `β > 0` and let
`A, B ⊆ ZMod p` with `B` nonempty, `2 * 10 ^ 7 * #B ≤ β * #A` and `#A + #B ≤ (1 - β) * p`. Then
some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_mul_card_le {β : ℝ} (hβ : 0 < β) {A B : Finset (ZMod p)}
    (hB : B.Nonempty) (hBA : 2 * 10 ^ 7 * #B ≤ β * #A) (hp : #A + #B ≤ (1 - β) * p) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  obtain h | ⟨u, v, μ, m, hu, hm, hmp, hBm, hB0, hBm', hs⟩ :=
    ThreeTranslates.exists_le_card_add_three_or_exists_affine hβ hB hBA hp
  · exact h
  have hψ : Function.Injective fun x : ZMod p ↦ u * x + v :=
    fun x y h ↦ mul_left_cancel₀ hu (add_right_cancel h)
  have hβ₁ : β ≤ 1 := by
    by_contra! h
    have : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) #A]
  have : (#B : ℝ) ≤ #A := by nlinarith [Nat.cast_nonneg (α := ℝ) #A, Nat.cast_nonneg (α := ℝ) #B]
  rw [← card_image_of_injective B hψ] at hs
  obtain ⟨_, hc₁, _, hc₂, _, hc₃, h⟩ := ThreeTranslates.exists_le_card_add_three_of_card_inter_le
    hm hmp hBm hB0 hBm'
    (by rw [card_image_of_injective _ hψ, card_image_of_injective _ hψ]; exact_mod_cast this) μ hs
  obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hc₁
  obtain ⟨b₂, hb₂, rfl⟩ := mem_image.1 hc₂
  obtain ⟨b₃, hb₃, rfl⟩ := mem_image.1 hc₃
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, ?_⟩
  have himage : ({b₁, b₂, b₃} : Finset (ZMod p)).image (fun x ↦ u * x + v) =
      {u * b₁ + v, u * b₂ + v, u * b₃ + v} := by simp
  rwa [card_image_of_injective _ hψ, card_image_of_injective _ hψ, ← himage,
    ThreeTranslates.card_image_add_image_mul_add hu] at h

/-- Theorem 4 of Bollobás, Leader and Tiba without the hypothesis `α * #A ≤ #B`, as remarked after
Theorem 5 of the paper. If `α * #B ≤ #A` and `#A + #B ≤ (1 - β) * p`, then some `D ⊆ B` of at
most `c (min α (β / (2 * 10 ^ 7))) β` points has `#A + #B - 1 ≤ #(A + D)`. -/
lemma exists_subset_card_le_add_le_card_add_of_mul_card_le {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {A B : Finset (ZMod p)} (hB : B.Nonempty) (hAB : α * #B ≤ #A)
    (hp : #A + #B ≤ (1 - β) * p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c (min α (β / (2 * 10 ^ 7))) β ∧ #A + #B - 1 ≤ #(A + D) := by
  by_cases h5 : 2 * 10 ^ 7 * #B ≤ β * #A
  · obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h⟩ := exists_le_card_add_three_of_mul_card_le hβ hB h5 hp
    refine ⟨{b₁, b₂, b₃}, by grind [insert_subset_iff], ?_, h⟩
    grw [card_le_three]
    grind [FewTranslates.le_c (by positivity : 0 < min α (β / (2 * 10 ^ 7))) hβ]
  refine exists_subset_card_le_add_le_card_add (by positivity) hβ
    (hAB.trans' (by grw [min_le_left])) ?_ hp
  grw [min_le_right]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Theorem 6 for the interval `[0, n - 1]`: if `1 ≤ n ≤ #A` and `72 * #A ≤ p`, then three of its
residues `b₁, b₂, b₃` have `#A + n - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
private lemma exists_le_card_add_three_of_image_range {A : Finset (ZMod p)} {n : ℕ} (hn : n ≠ 0)
    (hnA : n ≤ #A) (hAp : 72 * #A ≤ p) :
    ∃ b₁ ∈ (range n).image fun i : ℕ ↦ (i : ZMod p),
      ∃ b₂ ∈ (range n).image fun i : ℕ ↦ (i : ZMod p),
      ∃ b₃ ∈ (range n).image fun i : ℕ ↦ (i : ZMod p), #A + n - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  have hp := (Fact.out : p.Prime).pos
  have hnp : n ≤ p := by grind
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by grind⟩
  have h0 : (0 : ZMod p) ∈ (range (m + 1)).image fun i : ℕ ↦ (i : ZMod p) :=
    mem_image.2 ⟨0, by simp, by simp⟩
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨0, h0, 0, h0, 0, h0, by simp⟩
  have hmp : 6 * m ≤ p := by grind
  obtain ⟨μ, hμ⟩ := ThreeTranslates.exists_mul_card_inter_le A hmp
  have := ThreeTranslates.exists_le_card_add_three_of_card_inter_le (A := A) (by grind) hmp
    subset_rfl h0 (mem_image.2 ⟨m, by simp, rfl⟩)
    (by grind [ThreeTranslates.card_image_range_natCast hnp]) μ (by
      rw [ThreeTranslates.card_image_range_natCast hnp, Nat.add_sub_cancel]
      refine Nat.le_of_mul_le_mul_left ?_ hp
      nlinarith [Nat.mul_le_mul_left m hAp])
  rwa [ThreeTranslates.card_image_range_natCast hnp] at this

/-- **Theorem 6** of Bollobás, Leader and Tiba, with `72 * #A ≤ p` in place of
`#A ≤ 2⁻²⁰ * p`. If `B ⊆ ZMod p` is an interval of `n ≥ 1` residues and `#B ≤ #A ≤ p / 72`, then
some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_eq_image_range {A B : Finset (ZMod p)} {x : ZMod p} {n : ℕ}
    (hn : n ≠ 0) (hB : B = (range n).image fun i : ℕ ↦ x + i) (hBA : #B ≤ #A)
    (hAp : 72 * #A ≤ p) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  have hnp : n ≤ p := by
    by_contra h
    have := card_le_card (image_subset_image (f := fun i : ℕ ↦ x + i)
      (range_subset_range.2 (le_of_not_ge h)))
    rw [ThreeTranslates.card_image_range_add_natCast x le_rfl, ← hB] at this
    grind [(Fact.out : p.Prime).pos]
  have hcard : #B = n := hB ▸ ThreeTranslates.card_image_range_add_natCast x hnp
  refine ThreeTranslates.exists_le_card_add_three_of_add_singleton (-x) ?_
  have hB' : B + {-x} = (range n).image fun i : ℕ ↦ (i : ZMod p) := by
    rw [hB, ThreeTranslates.add_singleton_eq_image, image_image]
    congr 1
    ext i
    simp
  rw [hcard, hB']
  exact exists_le_card_add_three_of_image_range hn (hcard ▸ hBA) hAp

end LargeSumsetsFromSmallSubsets
