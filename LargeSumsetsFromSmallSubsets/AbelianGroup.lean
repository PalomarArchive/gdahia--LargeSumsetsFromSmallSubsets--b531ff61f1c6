/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.PopularSums
import AlmostAllBSG.AbelianGroup
import LargeSumsetsFromSmallSubsets.Potential

/-!
# Large sumsets from few translates in abelian groups

Theorems 8 and 8' of Bollobás, Leader and Tiba, *Large sumsets from small subsets*. Let `A` and `B`
be finite nonempty subsets of an abelian group and `ε > 0`. There are `A' ⊆ A` and `B' ⊆ B` with at
least `(1 - ε) * #A` and `(1 - ε) * #B` elements such that, for `b₁, …, b_c` chosen independently
and uniformly at random from `B`,
`𝔼 #(A + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. If `K ≥ 1` and `ε ≤ 1 / 2`,
there are such `A'` and `B'` for which the same holds with `A'` and `B'` in place of `A` and `B` on
both sides. The number of translates is the explicit `C K ε`.

The proofs apply the almost-all Balog–Szemerédi–Gowers theorem once, through
`exists_subset_card_add_le_of_expectCardAdd_lt`. For Theorem 8' the sets `A'` and `B'` are a pair
minimizing the capped sumset size with a deletion penalty of
`LargeSumsetsFromSmallSubsets.Potential`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd`: Theorem 8.
* `LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd_subset`: Theorem 8'.
-/

@[expose] public section

open Finset
open scoped Pointwise
open AlmostAllBSG (sub_mul_le_card_of_card_sdiff_le)

namespace LargeSumsetsFromSmallSubsets

/-- If `(1 - ε / 4) * (a - x) ≤ E` with `0 ≤ E`, `x ≤ ε / 4 * E` and `0 < ε ≤ 1`, then
`(1 - ε / 2) * a ≤ E`. This is the inequality `1 / (1 - ε / 4) + ε / 4 ≤ 1 / (1 - ε / 2)` in
disguise. -/
private lemma one_sub_half_mul_le {ε a x E : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hE : 0 ≤ E)
    (hx : x ≤ ε / 4 * E) (h : (1 - ε / 4) * (a - x) ≤ E) : (1 - ε / 2) * a ≤ E := by
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 - ε / 4)
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - ε / 2),
    mul_le_mul_of_nonneg_left hx (by nlinarith : 0 ≤ (1 - ε / 2) * (1 - ε / 4)),
    mul_nonneg (mul_nonneg hε.le hE) (by nlinarith : 0 ≤ 1 - (1 - ε / 2) * (1 - ε / 4))]

/-- `min (min a (K * x)) (K * y) ≤ K * min x y`. -/
private lemma min_min_le_mul_min {a K x y : ℝ} (hK : 0 ≤ K) :
    min (min a (K * x)) (K * y) ≤ K * min x y := by
  rw [mul_min_of_nonneg _ _ hK]
  exact min_le_min_right _ (min_le_right _ _)

/-- The numerical step of Theorem 8'. Here `N = min #A #B`, `m = min #X #Y`, `s = #(X + Y)`,
`E` is the expected sumset size, `b = #(X' + Y')` and `η = ε ^ 2 / (100 * K)`. If
`min s (2 * K * N) ≤ b + 8 * K * η * N / ε` and `(1 - ε / 4) * (b - η * m) ≤ E`, where
`(1 - ε / 2) * N ≤ m ≤ N` and `m ≤ E < K * m`, then `(1 - ε) * s ≤ E`. -/
private lemma one_sub_mul_le_of_min_le {K ε N m E s b : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) (hNm : (1 - ε / 2) * N ≤ m) (hmN : m ≤ N) (hmE : m ≤ E) (hE : E < K * m)
    (hs : 0 ≤ s) (hcap : min s (2 * K * N) ≤ b + 8 * K * (ε ^ 2 / (100 * K)) * N / ε)
    (hb : (1 - ε / 4) * (b - ε ^ 2 / (100 * K) * m) ≤ E) : (1 - ε) * s ≤ E := by
  have hm : 0 < m := by nlinarith
  have hηm : ε ^ 2 / (100 * K) * m ≤ ε / 200 * m := by
    refine mul_le_mul_of_nonneg_right ?_ hm.le
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpen : 8 * K * (ε ^ 2 / (100 * K)) * N / ε = 2 * ε * N / 25 := by
    field_simp
    ring
  have h := one_sub_half_mul_le (a := min s (2 * K * N))
    (x := ε ^ 2 / (100 * K) * m + 2 * ε * N / 25) hε (by linarith) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_left hmE hε.le])
    ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans hb)
  obtain ⟨hs', -⟩ | ⟨hs', -⟩ := min_cases s (2 * K * N)
  · rw [hs'] at h
    nlinarith
  · rw [hs'] at h
    nlinarith [mul_pos (by linarith : 0 < K) hm,
      mul_le_mul_of_nonneg_left hmN (by linarith : 0 ≤ K)]

/-- The number of translates of Theorem 8 does not change when `K` is raised to `max K 1` and `ε` is
lowered to `min ε (1 / 2)`. -/
private lemma C_max_min (K ε : ℝ) : C (max K 1) (min ε (1 / 2)) = C K ε := by
  norm_num [C, max_assoc, min_assoc]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K ε : ℝ}

/-- Theorem 8 for `K ≥ 1` and `ε ≤ 1 / 2`. -/
private lemma exists_subset_min_le_expectCardAdd_of_one_le (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤ expectCardAdd A B (C K ε) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hAE := card_le_expectCardAdd A hB (one_le_C K hε)
  by_cases hE : K * min (#A : ℝ) #B ≤ expectCardAdd A B (C K ε)
  · exact ⟨A, subset_rfl, B, subset_rfl, by nlinarith, by nlinarith,
      (min_min_le_mul_min (by linarith)).trans hE⟩
  have hηε : ε ^ 2 / (100 * K) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A', hA', B', hB', hAd, hBd, hS⟩ := exists_subset_card_add_le_of_expectCardAdd_lt hK hε
    hε₁ (by positivity) hηε (by linarith) hA hB (not_le.1 hE)
  refine ⟨A', hA', B', hB', ?_, ?_, ?_⟩
  · nlinarith [sub_mul_le_card_of_card_sdiff_le hA' hAd]
  · nlinarith [sub_mul_le_card_of_card_sdiff_le hB' hBd]
  · grw [min_le_left, min_le_left]
    have hm := min_le_left (#A : ℝ) #B
    have := one_sub_half_mul_le hε (by linarith) (by linarith) (by nlinarith) hS
    nlinarith [Nat.cast_nonneg (α := ℝ) #(A' + B')]

/-- **Large sumsets from few translates** (Bollobás, Leader and Tiba, Theorem 8). Let `A` and `B` be
finite nonempty subsets of an abelian group and `ε > 0`. There are `A' ⊆ A` and `B' ⊆ B` with
`#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` such that `c = C K ε` random translates satisfy
`expectCardAdd A B c ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_subset_min_le_expectCardAdd (K : ℝ) {ε : ℝ} (hε : 0 < ε) {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤ expectCardAdd A B (C K ε) := by
  obtain ⟨A', hA', B', hB', hA'c, hB'c, h⟩ := exists_subset_min_le_expectCardAdd_of_one_le
    (le_max_right K 1) (lt_min hε (by norm_num)) (min_le_right _ _) hA hB
  rw [C_max_min] at h
  grw [min_le_left ε (1 / 2)] at hA'c hB'c
  refine ⟨A', hA', B', hB', hA'c, hB'c, ?_⟩
  grw [← h, min_le_left ε (1 / 2), ← le_max_left K 1]

/-- **Large sumsets from few translates of the retained sets** (Bollobás, Leader and Tiba,
Theorem 8'). Let `A` and `B` be finite nonempty subsets of an abelian group, `K ≥ 1` and
`0 < ε ≤ 1 / 2`. There are `A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and
`#B' ≥ (1 - ε) * #B` such that `c = C K ε` random translates satisfy
`expectCardAdd A' B' c ≥ min ((1 - ε) * #(A' + B')) (K * #A') (K * #B')`. -/
lemma exists_subset_min_le_expectCardAdd_subset (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A')) (K * #B') ≤
        expectCardAdd A' B' (C K ε) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  obtain ⟨X, hXA, Y, hYB, hX, hY, hmin⟩ :=
    exists_subset_min_card_add_le_card_add_add hA hB (by linarith : 0 < K) hε
  have hYne : Y.Nonempty := card_pos.1 (by exact_mod_cast (by nlinarith : (0 : ℝ) < #Y))
  have hXE := card_le_expectCardAdd X hYne (one_le_C K hε)
  have hη : ε ^ 2 / (100 * K) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨X, hXA, Y, hYB, by nlinarith, by nlinarith, ?_⟩
  by_cases hE : K * min (#X : ℝ) #Y ≤ expectCardAdd X Y (C K ε)
  · exact (min_min_le_mul_min (by linarith)).trans hE
  obtain ⟨X', hX', Y', hY', hXd, hYd, hS⟩ := exists_subset_card_add_le_of_expectCardAdd_lt hK hε
    hε₁ (by positivity) le_rfl hη
    (card_pos.1 (by exact_mod_cast (by nlinarith : (0 : ℝ) < #X))) hYne (not_le.1 hE)
  have hNm : (1 - ε / 2) * min (#A : ℝ) #B ≤ min (#X : ℝ) #Y := by
    rw [mul_min_of_nonneg _ _ (by linarith)]
    exact min_le_min hX hY
  grw [min_le_left, min_le_left]
  exact one_sub_mul_le_of_min_le hK hε hε₁ hNm
    (min_le_min (by exact_mod_cast card_le_card hXA) (by exact_mod_cast card_le_card hYB))
    ((min_le_left _ _).trans hXE) (not_le.1 hE) (by positivity)
    (hmin X' hX' Y' hY' _ (by positivity) hXd hYd) hS

end LargeSumsetsFromSmallSubsets
