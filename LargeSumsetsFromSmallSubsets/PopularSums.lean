/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import LargeSumsetsFromSmallSubsets.Sampling
import AlmostAllBSG.AbelianGroup
import LargeSumsetsFromSmallSubsets.TriangleRemovalBound

/-!
# One application of the almost-all Balog–Szemerédi–Gowers theorem

Let `X` and `Y` be finite nonempty subsets of an abelian group, let `c = C K ε` and suppose that
`expectCardAdd X Y c < K * min #X #Y`. Let `ε ^ 2 / (100 * K) ≤ η`. The sums with at least `t * #Y`
representations, where `t = delta (2 * K) η / (4 * K)`, are then fewer than `2 * K * min #X #Y`, and
all but a `delta (2 * K) η` proportion of the pairs of `X ×ˢ Y` have their sum among them. One
application of the almost-all Balog–Szemerédi–Gowers theorem gives subsets `X' ⊆ X` and `Y' ⊆ Y`,
each missing an `η` proportion at most, whose sumset is at most
`expectCardAdd X Y c / (1 - ε / 4) + η * min #X #Y`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.C K ε`: the number of translates
  `⌈(triangleRemovalBound ((ε / K) ^ 100))⁻¹ ^ 2⌉`, for `1 ≤ K` and `ε ≤ 1 / 2`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_card_add_le_of_expectCardAdd_lt`: the subsets
  `X'` and `Y'` above.
-/

@[expose] public section

open Finset Real SimpleGraph
open scoped Pointwise
open AlmostAllBSG (delta delta_le delta_pos exists_subset_card_sdiff_le_card_add_le_of_card_le)
open AlmostAllBSG.ArithmeticRemoval (removalConst)

namespace LargeSumsetsFromSmallSubsets

/-- The number of translates `⌈(triangleRemovalBound ((ε / K) ^ 100))⁻¹ ^ 2⌉`, after `K` is raised
to at least `1` and `ε` is lowered to at most `1 / 2`. The numerals in the minimum are natural
numbers, so that the definition contains no proofs. -/
noncomputable def C (K ε : ℝ) : ℕ :=
  ⌈(triangleRemovalBound ((min ε ((1 : ℕ) / (2 : ℕ)) / max K 1) ^ 100))⁻¹ ^ 2⌉₊

variable {K ε η : ℝ}

/-- At least one translate is used. -/
lemma one_le_C (K : ℝ) (hε : 0 < ε) : 1 ≤ C K ε := by
  have := le_max_right K 1
  have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have := triangleRemovalBound_pos
    (by positivity : 0 < (min ε (1 / 2) / max K 1) ^ 100)
  rw [C, Nat.one_le_ceil_iff]
  push_cast
  positivity

/-- `C K ε` is at least `(K / ε) ^ 100`, after `K` and `ε` are truncated. -/
lemma pow_le_C (K : ℝ) (hε : 0 < ε) : (max K 1 / min ε (1 / 2)) ^ 100 ≤ C K ε := by
  have hK := le_max_right K 1
  have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  rw [C]
  push_cast
  set x := (min ε (1 / 2) / max K 1) ^ 100 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (by linarith)).2 (by linarith [min_le_right ε (1 / 2)]))
  have hR := triangleRemovalBound_pos hx0
  have hRx : triangleRemovalBound x ≤ x := (triangleRemovalBound_le_pow_three_div hx0).trans
    (by linarith [pow_le_of_le_one hx0.le hx1 three_ne_zero])
  rw [(by rw [hx, ← inv_pow, inv_div] : (max K 1 / min ε (1 / 2)) ^ 100 = x⁻¹)]
  grw [← Nat.le_ceil, ← le_self_pow₀ ((one_le_inv₀ hR).2 (hRx.trans hx1)) two_ne_zero]
  exact inv_anti₀ hR hRx

/-- For `1 ≤ K` and `ε ≤ 1 / 2` the parameters of `C` are used as they are. -/
private lemma C_eq (hK : 1 ≤ K) (hε₁ : ε ≤ 1 / 2) :
    C K ε = ⌈(triangleRemovalBound ((ε / K) ^ 100))⁻¹ ^ 2⌉₊ := by
  simp [C, max_eq_left hK, min_eq_left (one_div (2 : ℝ) ▸ hε₁)]

/-- The argument `(ε / K) ^ 100` of the triangle removal bound in `C` is at most the argument of the
one in `delta (2 * K) η`. -/
private lemma div_pow_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hηε : ε ^ 2 / (100 * K) ≤ η) :
    (ε / K) ^ 100 ≤ η / (8 * (2 * K) ^ 3) / (36 * (1 + 16 * (4 * (2 * K) ^ 3) ^ 7) ^ 2) := by
  have hK0 : 0 < K := by linarith
  have h : (ε / K) ^ 100 ≤
      ε ^ 2 / (100 * K) / (8 * (2 * K) ^ 3) / (36 * (2 ^ 40 * K ^ 21) ^ 2) := by
    rw [(by field_simp; ring : ε ^ 2 / (100 * K) / (8 * (2 * K) ^ 3) / (36 * (2 ^ 40 * K ^ 21) ^ 2)
      = ε ^ 2 * (1 / (230400 * 2 ^ 80)) / K ^ 46), div_pow, pow_add ε 2 98]
    gcongr
    · exact (pow_le_pow_left₀ hε.le hε₁ 98).trans (by norm_num)
    · norm_num
  refine h.trans ?_
  have : 0 ≤ η := le_trans (by positivity) hηε
  gcongr
  ring_nf
  nlinarith [one_le_pow₀ hK (n := 21)]

/-- The triangle removal bound in `C` is small compared with `ε / K` and with `delta (2 * K) η`. -/
private lemma triangleRemovalBound_le_and_le_delta (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) :
    128 * K * triangleRemovalBound ((ε / K) ^ 100) ≤ ε ∧
      triangleRemovalBound ((ε / K) ^ 100) / 8 ≤ delta (2 * K) η := by
  have hK0 : 0 < K := by linarith
  have hη : 0 ≤ η := le_trans (by positivity) hηε
  set y := (ε / K) ^ 100
  have hy : 0 < y := by positivity
  have hεK : ε / K ≤ 1 := (div_le_self hε.le hK).trans (by linarith)
  have hyε : y ≤ ε / K := pow_le_of_le_one (by positivity) hεK (by norm_num)
  have hR : triangleRemovalBound y ≤ y / 128 := (triangleRemovalBound_le_pow_three_div hy).trans
    (by gcongr; exact pow_le_of_le_one hy.le (hyε.trans hεK) (by norm_num))
  set x := η / (8 * (2 * K) ^ 3) / (36 * (1 + 16 * (4 * (2 * K) ^ 3) ^ 7) ^ 2) with hx
  have hyx : y ≤ x := div_pow_le hK hε hε₁ hηε
  have hxη : x ≤ η := (div_le_self (by positivity) (by
    nlinarith [one_le_pow₀ (n := 2) (by
      linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 4 * (2 * K) ^ 3) 7] :
      (1 : ℝ) ≤ 1 + 16 * (4 * (2 * K) ^ 3) ^ 7)])).trans
    (div_le_self hη (by nlinarith [one_le_pow₀ (n := 3) (by linarith : 1 ≤ 2 * K)]))
  refine ⟨?_, ?_⟩
  · grw [hR, hyε]
    exact le_of_eq (by field_simp)
  · have := triangleRemovalBound_le_triangleRemovalBound hy hyx (by linarith)
    rw [delta, removalConst, ← hx]
    exact le_min (by linarith) (by linarith)

/-- `C K ε` translates are as many as the sampling step needs. -/
private lemma four_mul_div_delta_mul_log_le_C (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) :
    4 * K / delta (2 * K) η * log (4 / ε) ≤ C K ε := by
  have hK0 : 0 < K := by linarith
  have hR := triangleRemovalBound_pos (by positivity : 0 < (ε / K) ^ 100)
  obtain ⟨hRε, hRδ⟩ := triangleRemovalBound_le_and_le_delta hK hε hε₁ hηε hη₁
  rw [C_eq hK hε₁]
  refine le_trans ?_ (Nat.le_ceil _)
  grw [← hRδ, log_le_self (by positivity : 0 ≤ 4 / ε)]
  · set R := triangleRemovalBound ((ε / K) ^ 100)
    rw [(by field_simp; ring : 4 * K / (R / 8) * (4 / ε) = R⁻¹ ^ 2 * (128 * K * R / ε))]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hε).2 hRε)
  · exact log_nonneg (by rw [le_div_iff₀ hε]; linarith)

/-- The popularity threshold `t = delta (2 * K) η / (4 * K)` is at most `1`. -/
private lemma delta_div_le_one (hK : 1 ≤ K) (hη₁ : η ≤ 1) : delta (2 * K) η / (4 * K) ≤ 1 := by
  rw [div_le_one (by linarith)]
  linarith [delta_le (2 * K) η]

/-- With `c = C K ε` translates, a sum with at least `t * #Y` representations, where
`t = delta (2 * K) η / (4 * K)`, is missed with probability at most `(1 - t) ^ c ≤ ε / 4`. -/
private lemma one_sub_pow_C_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hη : 0 < η)
    (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) :
    (1 - delta (2 * K) η / (4 * K)) ^ C K ε ≤ ε / 4 := by
  have hδ := delta_pos (by linarith : 1 ≤ 2 * K) hη
  have hc : log (4 / ε) ≤ delta (2 * K) η / (4 * K) * C K ε := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
      (four_mul_div_delta_mul_log_le_C hK hε hε₁ hηε hη₁) (by positivity))
    field_simp
  calc (1 - delta (2 * K) η / (4 * K)) ^ C K ε
      ≤ exp (-(delta (2 * K) η / (4 * K))) ^ C K ε :=
        pow_le_pow_left₀ (by linarith [delta_div_le_one hK (by linarith : η ≤ 1)])
          (one_sub_le_exp_neg _) _
    _ = exp (-(delta (2 * K) η / (4 * K) * C K ε)) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (-log (4 / ε)) := exp_le_exp.2 (by linarith)
    _ = ε / 4 := by rw [exp_neg, exp_log (by positivity), inv_div]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The popular sums: the elements of `X + Y` with at least `t * #Y` representations, where
`t = delta (2 * K) η / (4 * K)`. -/
private noncomputable def popularSums (K η : ℝ) (X Y : Finset G) : Finset G :=
  {z ∈ X + Y | delta (2 * K) η / (4 * K) * #Y ≤ reprCount X Y z}

variable {X Y : Finset G}

/-- Each popular sum is seen with probability at least `1 - ε / 4`, so the popular sums number at
most `expectCardAdd X Y (C K ε) / (1 - ε / 4)`. -/
private lemma mul_card_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hη : 0 < η)
    (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) (hY : Y.Nonempty) :
    (1 - ε / 4) * #(popularSums K η X Y) ≤ expectCardAdd X Y (C K ε) := by
  grw [← mul_card_filter_le_expectCardAdd X hY _ (delta (2 * K) η / (4 * K)),
    one_sub_pow_C_le hK hε hε₁ hη hηε hη₁]
  rfl

/-- If `expectCardAdd X Y (C K ε) < K * min #X #Y`, then there are at most `2 * K * min #X #Y`
popular sums. -/
private lemma card_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hη : 0 < η)
    (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) (hY : Y.Nonempty)
    (hE : expectCardAdd X Y (C K ε) < K * min (#X : ℝ) #Y) :
    #(popularSums K η X Y) ≤ 2 * K * min (#X : ℝ) #Y := by
  nlinarith [mul_card_popularSums_le (X := X) hK hε hε₁ hη hηε hη₁ hY,
    Nat.cast_nonneg (α := ℝ) #(popularSums K η X Y)]

/-- If `expectCardAdd X Y (C K ε) < K * min #X #Y`, then all but a `delta (2 * K) η` proportion of
the pairs of `X ×ˢ Y` have a popular sum. -/
private lemma card_filter_not_mem_popularSums_le (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hη : 0 < η) (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hE : expectCardAdd X Y (C K ε) < K * min (#X : ℝ) #Y) :
    #((X ×ˢ Y).filter fun (x, y) ↦ x + y ∉ popularSums K η X Y) ≤
      delta (2 * K) η * (#X * #Y) := by
  have hδ := delta_pos (by linarith : 1 ≤ 2 * K) hη
  have ht : 0 ≤ delta (2 * K) η / (4 * K) := div_nonneg hδ.le (by linarith)
  have hbad := mul_sum_reprCount_le X hY (C K ε) ht (delta_div_le_one hK (by linarith : η ≤ 1))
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
    mul_le_mul_of_nonneg_left (by linarith [one_sub_pow_C_le hK hε hε₁ hη hηε hη₁] :
      3 / 4 ≤ 1 - (1 - delta (2 * K) η / (4 * K)) ^ C K ε) hS]

/-- One application of the almost-all Balog–Szemerédi–Gowers theorem. Let `K ≥ 1`, `0 < ε ≤ 1 / 2`,
`0 < η ≤ 1 / 8` and `ε ^ 2 / (100 * K) ≤ η`, and let `X` and `Y` be finite nonempty subsets of an
abelian group with `expectCardAdd X Y (C K ε) < K * min #X #Y`. Then one can remove at most
`η * #X` elements from `X` and at most `η * #Y` elements from `Y` so that the remaining sets `X'`
and `Y'` satisfy `(1 - ε / 4) * (#(X' + Y') - η * min #X #Y) ≤ expectCardAdd X Y (C K ε)`. -/
lemma exists_subset_card_add_le_of_expectCardAdd_lt (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hη : 0 < η) (hηε : ε ^ 2 / (100 * K) ≤ η) (hη₁ : η ≤ 1 / 8) (hX : X.Nonempty)
    (hY : Y.Nonempty) (hE : expectCardAdd X Y (C K ε) < K * min (#X : ℝ) #Y) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      (1 - ε / 4) * (#(X' + Y') - η * min (#X : ℝ) #Y) ≤ expectCardAdd X Y (C K ε) := by
  obtain ⟨X', hX', Y', hY', hXd, hYd, hS⟩ := exists_subset_card_sdiff_le_card_add_le_of_card_le
    hX hY (by linarith) hη (by linarith) (card_popularSums_le hK hε hε₁ hη hηε hη₁ hY hE)
    (card_filter_not_mem_popularSums_le hK hε hε₁ hη hηε hη₁ hX hY hE)
  refine ⟨X', hX', Y', hY', hXd, hYd, ?_⟩
  nlinarith [mul_card_popularSums_le (X := X) hK hε hε₁ hη hηε hη₁ hY]

end LargeSumsetsFromSmallSubsets
