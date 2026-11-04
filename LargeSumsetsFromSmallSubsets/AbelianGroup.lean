/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.PopularSums
import LargeSumsetsFromSmallSubsets.Potential

/-!
# Large sumsets from few translates in abelian groups

Theorems 8 and 8' of Bollobás, Leader and Tiba, *Large sumsets from small subsets*. Let `A` and `B`
be finite nonempty subsets of an abelian group, let `K ≥ 1` and `0 < ε ≤ 1 / 2`. There are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * #A` and `(1 - ε) * #B` elements such that, for
`b₁, …, b_c` chosen independently and uniformly at random from `B`,
`𝔼 #(A + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`, and there are such `A'`
and `B'` for which the same holds with `A'` and `B'` in place of `A` and `B` on both sides. The
number of translates is the explicit `C K ε (ε / 4)` and `C K ε (ε ^ 2 / (100 * K))`.

The proofs apply the almost-all Balog–Szemerédi–Gowers theorem once, through
`exists_subset_card_add_le_of_expectCardAdd_lt`. For Theorem 8' the sets `A'` and `B'` are a pair
minimizing the capped sumset size with a deletion penalty of
`LargeSumsetsFromSmallSubsets.Potential`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd`: Theorem 8.
* `LargeSumsetsFromSmallSubsets.exists_subset_min_le_expectCardAdd_subset`: Theorem 8'.
* `LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd` and
  `LargeSumsetsFromSmallSubsets.exists_forall_exists_subset_min_le_expectCardAdd_subset`:
  Theorems 8 and 8' for all `K` and `ε > 0`, with a number of translates that exists.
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

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {K ε : ℝ}

/-- **Large sumsets from few translates** (Bollobás, Leader and Tiba, Theorem 8). Let `A` and `B`
be finite nonempty subsets of an abelian group, `K ≥ 1` and `0 < ε ≤ 1 / 2`. There are `A' ⊆ A`
and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` such that `c = C K ε (ε / 4)`
random translates satisfy
`expectCardAdd A B c ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_subset_min_le_expectCardAdd (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤ expectCardAdd A B (C K ε (ε / 4)) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hAE := card_le_expectCardAdd A hB
    (one_le_C (η := ε / 4) hK hε (by linarith) (by positivity))
  by_cases hE : K * min (#A : ℝ) #B ≤ expectCardAdd A B (C K ε (ε / 4))
  · exact ⟨A, subset_rfl, B, subset_rfl, by nlinarith, by nlinarith,
      (min_min_le_mul_min (by linarith)).trans hE⟩
  obtain ⟨A', hA', B', hB', hAd, hBd, hS⟩ := exists_subset_card_add_le_of_expectCardAdd_lt hK hε
    (by linarith) (by positivity) (by linarith) hA hB (not_le.1 hE)
  refine ⟨A', hA', B', hB', ?_, ?_, ?_⟩
  · nlinarith [sub_mul_le_card_of_card_sdiff_le hA' hAd]
  · nlinarith [sub_mul_le_card_of_card_sdiff_le hB' hBd]
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    have hm := min_le_left (#A : ℝ) #B
    have := one_sub_half_mul_le hε (by linarith) (by linarith) (by nlinarith) hS
    nlinarith [Nat.cast_nonneg (α := ℝ) #(A' + B')]

/-- **Large sumsets from few translates of the retained sets** (Bollobás, Leader and Tiba,
Theorem 8'). Let `A` and `B` be finite nonempty subsets of an abelian group, `K ≥ 1` and
`0 < ε ≤ 1 / 2`. There are `A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and
`#B' ≥ (1 - ε) * #B` such that `c = C K ε (ε ^ 2 / (100 * K))` random translates satisfy
`expectCardAdd A' B' c ≥ min ((1 - ε) * #(A' + B')) (K * #A') (K * #B')`. -/
theorem exists_subset_min_le_expectCardAdd_subset (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A')) (K * #B') ≤
        expectCardAdd A' B' (C K ε (ε ^ 2 / (100 * K))) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  obtain ⟨X, hXA, Y, hYB, hX, hY, hmin⟩ :=
    exists_subset_min_card_add_le_card_add_add hA hB (by linarith : 0 < K) hε
  have hYne : Y.Nonempty := card_pos.1 (by exact_mod_cast (by nlinarith : (0 : ℝ) < #Y))
  have hXE := card_le_expectCardAdd X hYne (one_le_C hK hε (by linarith)
    (by positivity : 0 < ε ^ 2 / (100 * K)))
  refine ⟨X, hXA, Y, hYB, by nlinarith, by nlinarith, ?_⟩
  by_cases hE : K * min (#X : ℝ) #Y ≤ expectCardAdd X Y (C K ε (ε ^ 2 / (100 * K)))
  · exact (min_min_le_mul_min (by linarith)).trans hE
  obtain ⟨X', hX', Y', hY', hXd, hYd, hS⟩ := exists_subset_card_add_le_of_expectCardAdd_lt hK hε
    (by linarith) (by positivity) (div_le_one_of_le₀ (by nlinarith) (by positivity))
    (card_pos.1 (by exact_mod_cast (by nlinarith : (0 : ℝ) < #X))) hYne (not_le.1 hE)
  have hNm : (1 - ε / 2) * min (#A : ℝ) #B ≤ min (#X : ℝ) #Y := by
    rw [mul_min_of_nonneg _ _ (by linarith)]
    exact min_le_min hX hY
  refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
  exact one_sub_mul_le_of_min_le hK hε hε₁ hNm
    (min_le_min (by exact_mod_cast card_le_card hXA) (by exact_mod_cast card_le_card hYB))
    ((min_le_left _ _).trans hXE) (not_le.1 hE) (by positivity)
    (hmin X' hX' Y' hY' _ (by positivity) hXd hYd) hS

omit [AddCommGroup G] [DecidableEq G] in
/-- Passing from `K` and `ε` to `max K 1` and `min ε (1 / 2)` strengthens the conclusions of
Theorems 8 and 8'. -/
private lemma min_le_of_max_min {a x y E : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : min (min ((1 - min ε (1 / 2)) * a) (max K 1 * x)) (max K 1 * y) ≤ E) :
    min (min ((1 - ε) * a) (K * x)) (K * y) ≤ E := by
  refine le_trans (min_le_min (min_le_min ?_ ?_) ?_) h
  · exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2)]) ha
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hy

/-- **Theorem 8** of Bollobás, Leader and Tiba. For all `K` and `ε > 0` there is `c` such that
for all finite nonempty subsets `A` and `B` of an abelian group there are `A' ⊆ A` and `B' ⊆ B`
with `#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` and
`expectCardAdd A B c ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_forall_exists_subset_min_le_expectCardAdd (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
      A.Nonempty → B.Nonempty → ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
        min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤ expectCardAdd A B c := by
  refine ⟨C (max K 1) (min ε (1 / 2)) (min ε (1 / 2) / 4), ?_⟩
  intro G _ _ A B hA hB
  obtain ⟨A', hA', B', hB', hA'c, hB'c, h⟩ := exists_subset_min_le_expectCardAdd (le_max_right K 1)
    (lt_min hε (by norm_num)) (min_le_right _ _) hA hB
  have hεε := min_le_left ε (1 / 2)
  exact ⟨A', hA', B', hB', by nlinarith [Nat.cast_nonneg (α := ℝ) #A],
    by nlinarith [Nat.cast_nonneg (α := ℝ) #B], min_le_of_max_min (by positivity) (by positivity)
    (by positivity) h⟩

/-- **Theorem 8'** of Bollobás, Leader and Tiba. For all `K` and `ε > 0` there is `c` such that
for all finite nonempty subsets `A` and `B` of an abelian group there are `A' ⊆ A` and `B' ⊆ B`
with `#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` and
`expectCardAdd A' B' c ≥ min ((1 - ε) * #(A' + B')) (K * #A') (K * #B')`. -/
theorem exists_forall_exists_subset_min_le_expectCardAdd_subset (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
      A.Nonempty → B.Nonempty → ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
        min (min ((1 - ε) * #(A' + B')) (K * #A')) (K * #B') ≤ expectCardAdd A' B' c := by
  refine ⟨C (max K 1) (min ε (1 / 2)) (min ε (1 / 2) ^ 2 / (100 * max K 1)), ?_⟩
  intro G _ _ A B hA hB
  obtain ⟨A', hA', B', hB', hA'c, hB'c, h⟩ := exists_subset_min_le_expectCardAdd_subset
    (le_max_right K 1) (lt_min hε (by norm_num)) (min_le_right _ _) hA hB
  have hεε := min_le_left ε (1 / 2)
  exact ⟨A', hA', B', hB', by nlinarith [Nat.cast_nonneg (α := ℝ) #A],
    by nlinarith [Nat.cast_nonneg (α := ℝ) #B], min_le_of_max_min (by positivity) (by positivity)
    (by positivity) h⟩

end LargeSumsetsFromSmallSubsets
