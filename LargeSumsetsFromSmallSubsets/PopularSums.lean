/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
public import LargeSumsetsFromSmallSubsets.Sampling

/-!
# One application of the almost-all Balog–Szemerédi–Gowers theorem

Let `X` and `Y` be finite nonempty subsets of an abelian group, let `c = C K ε η` and suppose that
`expectCardAdd X Y c < K * min #X #Y`. The sums with at least `t * #Y` representations, where
`t = delta (2 * K) η / (4 * K)`, are then fewer than `2 * K * min #X #Y`, and all but a
`delta (2 * K) η` proportion of the pairs of `X ×ˢ Y` have their sum among them. One application
of the almost-all Balog–Szemerédi–Gowers theorem gives subsets `X' ⊆ X` and `Y' ⊆ Y`, each missing
an `η` proportion at most, whose sumset is at most
`expectCardAdd X Y c / (1 - ε / 4) + η * min #X #Y`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.C K ε η`: the number of translates
  `⌈4 * K / delta (2 * K) η * log (4 / ε)⌉`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_card_add_le_of_expectCardAdd_lt`: the subsets
  `X'` and `Y'` above.
-/

@[expose] public section

open Finset Real
open scoped Pointwise
open AlmostAllBSG (delta delta_le delta_pos exists_subset_card_sdiff_le_card_add_le_of_card_le)

namespace LargeSumsetsFromSmallSubsets

/-- The number of translates `𝒞(K, ε; η) = ⌈4 * K / Δ(2 * K, η) * log (4 / ε)⌉`, where `Δ` is the
almost-all Balog–Szemerédi–Gowers modulus `delta`. The numerals are natural numbers, so that the
definition contains no proofs. -/
noncomputable def C (K ε η : ℝ) : ℕ :=
  ⌈(4 : ℕ) * K / delta ((2 : ℕ) * K) η * log ((4 : ℕ) / ε)⌉₊

variable {K ε η : ℝ}

/-- At least one translate is used. -/
lemma one_le_C (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) : 1 ≤ C K ε η := by
  have := delta_pos (by linarith : 1 ≤ 2 * K) hη
  have : 0 < log (4 / ε) := log_pos (by rw [lt_div_iff₀ hε]; linarith)
  rw [C, Nat.one_le_ceil_iff]
  push_cast
  positivity

/-- With `c = C K ε η` translates, a sum with at least `t * #Y` representations, where
`t = delta (2 * K) η / (4 * K)`, is missed with probability at most `(1 - t) ^ c ≤ ε / 4`. -/
lemma one_sub_pow_C_le (hK : 1 ≤ K) (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1) :
    (1 - delta (2 * K) η / (4 * K)) ^ C K ε η ≤ ε / 4 := by
  have hδ := delta_pos (by linarith : 1 ≤ 2 * K) hη
  have ht : delta (2 * K) η / (4 * K) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith [delta_le (2 * K) η]
  have hc : log (4 / ε) ≤ delta (2 * K) η / (4 * K) * C K ε η := by
    have := Nat.le_ceil ((4 : ℕ) * K / delta ((2 : ℕ) * K) η * log ((4 : ℕ) / ε))
    push_cast at this
    rw [C]
    push_cast
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    field_simp
  calc (1 - delta (2 * K) η / (4 * K)) ^ C K ε η
      ≤ exp (-(delta (2 * K) η / (4 * K))) ^ C K ε η :=
        pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) _
    _ = exp (-(delta (2 * K) η / (4 * K) * C K ε η)) := by rw [← exp_nat_mul]; ring_nf
    _ ≤ exp (-log (4 / ε)) := exp_le_exp.2 (by linarith)
    _ = ε / 4 := by rw [exp_neg, exp_log (by positivity), inv_div]

/-- The popularity threshold `t = delta (2 * K) η / (4 * K)` is at most `1`. -/
lemma delta_div_le_one (hK : 1 ≤ K) (hη₁ : η ≤ 1) : delta (2 * K) η / (4 * K) ≤ 1 := by
  rw [div_le_one (by linarith)]
  linarith [delta_le (2 * K) η]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The popular sums: the elements of `X + Y` with at least `t * #Y` representations, where
`t = delta (2 * K) η / (4 * K)`. -/
noncomputable def popularSums (K η : ℝ) (X Y : Finset G) : Finset G :=
  {z ∈ X + Y | delta (2 * K) η / (4 * K) * #Y ≤ reprCount X Y z}

variable {X Y : Finset G}

/-- Each popular sum is seen with probability at least `1 - ε / 4`, so the popular sums number at
most `expectCardAdd X Y (C K ε η) / (1 - ε / 4)`. -/
lemma mul_card_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hY : Y.Nonempty) :
    (1 - ε / 4) * #(popularSums K η X Y) ≤ expectCardAdd X Y (C K ε η) :=
  (mul_le_mul_of_nonneg_right (by linarith [one_sub_pow_C_le hK hε hη hη₁]) (by positivity)).trans
    (mul_card_filter_le_expectCardAdd X hY _ _)

/-- If `expectCardAdd X Y (C K ε η) < K * min #X #Y`, then there are at most
`2 * K * min #X #Y` popular sums. -/
lemma card_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hY : Y.Nonempty) (hE : expectCardAdd X Y (C K ε η) < K * min (#X : ℝ) #Y) :
    #(popularSums K η X Y) ≤ 2 * K * min (#X : ℝ) #Y := by
  nlinarith [mul_card_popularSums_le (X := X) hK hε hη hη₁ hY,
    Nat.cast_nonneg (α := ℝ) #(popularSums K η X Y)]

/-- If `expectCardAdd X Y (C K ε η) < K * min #X #Y`, then all but a `delta (2 * K) η`
proportion of the pairs of `X ×ˢ Y` have a popular sum. -/
lemma card_filter_not_mem_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η)
    (hη₁ : η ≤ 1) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hE : expectCardAdd X Y (C K ε η) < K * min (#X : ℝ) #Y) :
    #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ popularSums K η X Y} ≤ delta (2 * K) η * (#X * #Y) := by
  have hδ := delta_pos (by linarith : 1 ≤ 2 * K) hη
  have ht : 0 ≤ delta (2 * K) η / (4 * K) := div_nonneg hδ.le (by linarith)
  have hbad := mul_sum_reprCount_le X hY (C K ε η) ht (delta_div_le_one hK hη₁)
  rw [card_filter_not_mem_eq_sum_reprCount, popularSums, ← filter_not]
  simp only [not_le]
  push_cast
  have hS : 0 ≤ ∑ z ∈ X + Y with reprCount X Y z < delta (2 * K) η / (4 * K) * #Y,
      (reprCount X Y z : ℝ) := by positivity
  have hKm : delta (2 * K) η / (4 * K) * #Y * (K * min (#X : ℝ) #Y) =
      delta (2 * K) η * #Y * min (#X : ℝ) #Y / 4 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hE.le (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) #Y)),
    mul_le_mul_of_nonneg_left (min_le_left (#X : ℝ) #Y)
      (mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) #Y)),
    mul_le_mul_of_nonneg_left (by linarith [one_sub_pow_C_le hK hε hη hη₁] :
      3 / 4 ≤ 1 - (1 - delta (2 * K) η / (4 * K)) ^ C K ε η) hS]

/-- **One application of the almost-all Balog–Szemerédi–Gowers theorem.** Let `K ≥ 1`,
`0 < ε ≤ 1` and `0 < η ≤ 1`, and let `X` and `Y` be finite nonempty subsets of an abelian group
with `expectCardAdd X Y (C K ε η) < K * min #X #Y`. Then one can remove at most `η * #X` elements
from `X` and at most `η * #Y` elements from `Y` so that the remaining sets `X'` and `Y'` satisfy
`(1 - ε / 4) * (#(X' + Y') - η * min #X #Y) ≤ expectCardAdd X Y (C K ε η)`. -/
theorem exists_subset_card_add_le_of_expectCardAdd_lt (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hE : expectCardAdd X Y (C K ε η) < K * min (#X : ℝ) #Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      (1 - ε / 4) * (#(X' + Y') - η * min (#X : ℝ) #Y) ≤ expectCardAdd X Y (C K ε η) := by
  obtain ⟨X', hX', Y', hY', hXd, hYd, hS⟩ := exists_subset_card_sdiff_le_card_add_le_of_card_le
    hX hY (by linarith) hη hη₁ (card_popularSums_le hK hε hε₁ hη hη₁ hY hE)
    (card_filter_not_mem_popularSums_le hK hε hε₁ hη hη₁ hX hY hE)
  refine ⟨X', hX', Y', hY', hXd, hYd, ?_⟩
  nlinarith [mul_card_popularSums_le (X := X) hK hε hη hη₁ hY]

end LargeSumsetsFromSmallSubsets
