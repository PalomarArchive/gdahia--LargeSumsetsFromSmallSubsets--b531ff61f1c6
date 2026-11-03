/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# Sums seen by few random translates

Let `X` and `Y` be finite subsets of an abelian group and choose `y₁, …, y_c` independently and
uniformly at random from `Y`. This file computes the expected size `expectCardAdd X Y c` of
`X + {y₁, …, y_c}`: a sum `z` with `reprCount X Y z = r` representations is missed by all the
translates with probability `(1 - r / #Y) ^ c`. It follows that the sums with at least `t * #Y`
representations are few, and that the sums with fewer representations carry few pairs.

## Main definitions

* `LargeSumsetsFromSmallSubsets.reprCount X Y z`: the number of representations `z = x + y` with
  `x ∈ X` and `y ∈ Y`.
* `LargeSumsetsFromSmallSubsets.expectCardAdd X Y c`: the expected size of `X + {y₁, …, y_c}`.

## Main statements

* `LargeSumsetsFromSmallSubsets.expectCardAdd_eq_sum`: the expected size is the sum over
  `z ∈ X + Y` of `1 - (1 - reprCount X Y z / #Y) ^ c`.
* `LargeSumsetsFromSmallSubsets.card_le_expectCardAdd`: the expected size is at least `#X`.
* `LargeSumsetsFromSmallSubsets.mul_card_filter_le_expectCardAdd`: the sums with at least
  `t * #Y` representations number at most `expectCardAdd X Y c / (1 - (1 - t) ^ c)`.
* `LargeSumsetsFromSmallSubsets.mul_sum_reprCount_le`: the sums with fewer than `t * #Y`
  representations carry at most `t * #Y * expectCardAdd X Y c / (1 - (1 - t) ^ c)` pairs.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace LargeSumsetsFromSmallSubsets

/-- If `0 ≤ p ≤ t ≤ 1`, then `p * (1 - (1 - t) ^ c) ≤ t * (1 - (1 - p) ^ c)`: the concave function
`p ↦ 1 - (1 - p) ^ c` lies above its chord from `0` to `t`. -/
lemma mul_one_sub_pow_le {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1) (c : ℕ) :
    p * (1 - (1 - t) ^ c) ≤ t * (1 - (1 - p) ^ c) := by
  have key (x : ℝ) : 1 - (1 - x) ^ c = x * ∑ i ∈ range c, (1 - x) ^ i := by
    linear_combination geom_sum_mul (1 - x) c
  have hsum : ∑ i ∈ range c, (1 - t) ^ i ≤ ∑ i ∈ range c, (1 - p) ^ i := by
    gcongr
  rw [key, key]
  nlinarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg hp (hp.trans hpt))]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The number of representations `z = x + y` with `x ∈ X` and `y ∈ Y`. -/
def reprCount (X Y : Finset G) (z : G) : ℕ := #{p ∈ X ×ˢ Y | p.1 + p.2 = z}

/-- A representation of `z` is determined by its second entry `y`, which satisfies `z - y ∈ X`. -/
lemma reprCount_eq_card_filter (X Y : Finset G) (z : G) :
    reprCount X Y z = #{y ∈ Y | z - y ∈ X} := by
  refine card_nbij' Prod.snd (fun y ↦ (z - y, y)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    obtain ⟨⟨hx, hy⟩, rfl⟩ := h
    simpa [hy] using hx
  · intro y hy
    simp_all
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h
    obtain ⟨-, rfl⟩ := h
    simp
  · intro y _
    rfl

/-- There are at most `#Y` representations. -/
lemma reprCount_le_card (X Y : Finset G) (z : G) : reprCount X Y z ≤ #Y := by
  rw [reprCount_eq_card_filter]
  exact card_filter_le _ _

/-- Summing the representation counts over a set `T` counts the pairs with sum in `T`. -/
lemma sum_reprCount (X Y T : Finset G) :
    ∑ z ∈ T, reprCount X Y z = #{p ∈ X ×ˢ Y | p.1 + p.2 ∈ T} :=
  sum_card_fiberwise_eq_card_filter _ _ _

/-- The pairs whose sum lies outside `P` are counted by the representations of the sums of
`(X + Y) \ P`. -/
lemma card_filter_not_mem_eq_sum_reprCount (X Y P : Finset G) :
    #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} = ∑ z ∈ (X + Y) \ P, reprCount X Y z := by
  rw [sum_reprCount]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_product, mem_sdiff]
  exact ⟨fun ⟨⟨hx, hy⟩, hP⟩ ↦ ⟨⟨hx, hy⟩, add_mem_add hx hy, hP⟩, fun ⟨h, _, hP⟩ ↦ ⟨h, hP⟩⟩

/-- The expected size `F_c(X, Y)` of `X + {y₁, …, y_c}`, for `y₁, …, y_c` chosen independently and
uniformly at random from `Y`. The samples are the functions `Fin c → Y`. -/
noncomputable def expectCardAdd (X Y : Finset G) (c : ℕ) : ℝ :=
  𝔼 f : Fin c → Y, (#(X + univ.image fun i ↦ (f i : G)) : ℝ)

omit [AddCommGroup G] in
/-- The samples from `Y` avoiding a set `Z` are exactly the samples from `Y \ Z`. -/
lemma card_filter_forall_not_mem (Y Z : Finset G) (c : ℕ) :
    #{f : Fin c → Y | ∀ i, (f i : G) ∉ Z} = #(Y \ Z) ^ c := by
  rw [← (by rw [univ_eq_attach, filter_attach (· ∉ Z), card_map, card_attach, sdiff_eq_filter] :
    #{y : Y | (y : G) ∉ Z} = #(Y \ Z)), ← Fintype.card_piFinset_const]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

/-- The samples that miss the sum `z` are those avoiding the `reprCount X Y z` elements `y ∈ Y` with
`z - y ∈ X`. -/
lemma card_filter_not_mem_add (X Y : Finset G) (c : ℕ) (z : G) :
    #{f : Fin c → Y | z ∉ X + univ.image fun i ↦ (f i : G)} = (#Y - reprCount X Y z) ^ c := by
  rw [reprCount_eq_card_filter, ← card_sdiff_of_subset (filter_subset _ _),
    ← card_filter_forall_not_mem]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    apply h
    convert add_mem_add hi.2 (mem_image_of_mem (fun i ↦ (f i : G)) (mem_univ i)) using 1
    simp
  · intro h hz
    obtain ⟨x, hx, w, hw, rfl⟩ := mem_add.1 hz
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    exact h i ⟨(f i).2, by rwa [add_sub_cancel_right]⟩

/-- Double counting: summing `#(X + S)` over the samples `S` counts the pairs of a sum `z ∈ X + Y`
and a sample `S` with `z ∈ X + S`. -/
lemma sum_card_add_image (X Y : Finset G) (c : ℕ) :
    ∑ f : Fin c → Y, #(X + univ.image fun i ↦ (f i : G)) =
      ∑ z ∈ X + Y, #{f : Fin c → Y | z ∈ X + univ.image fun i ↦ (f i : G)} := by
  simp only [card_filter]
  rw [← sum_comm]
  congr with f
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2
    (add_subset_add_left (image_subset_iff.2 fun i _ ↦ (f i).2))]

/-- **The expected size of the sumset with few random translates.** A sum `z ∈ X + Y` is missed
by all `c` translates with probability `(1 - reprCount X Y z / #Y) ^ c`. -/
lemma expectCardAdd_eq_sum (X : Finset G) {Y : Finset G} (hY : Y.Nonempty) (c : ℕ) :
    expectCardAdd X Y c = ∑ z ∈ X + Y, (1 - (1 - (reprCount X Y z : ℝ) / #Y) ^ c) := by
  have hY₀ : (#Y : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
  rw [expectCardAdd, Fintype.expect_eq_sum_div_card, ← Nat.cast_sum, sum_card_add_image,
    Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro z _
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin c → Y)))
    (fun f ↦ z ∈ X + univ.image fun i ↦ (f i : G))
  rw [card_filter_not_mem_add, card_univ] at h
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at h ⊢
  rw [one_sub_div hY₀, div_pow, eq_sub_iff_add_eq, Nat.cast_pow, ← add_div, div_eq_one_iff_eq
    (pow_ne_zero _ hY₀), ← Nat.cast_sub (reprCount_le_card X Y z)]
  exact_mod_cast h

/-- Some translate of `X` lies in `X + {y₁, …, y_c}` when `c ≥ 1`, so the expected size is at
least `#X`. -/
lemma card_le_expectCardAdd (X : Finset G) {Y : Finset G} (hY : Y.Nonempty) {c : ℕ} (hc : 1 ≤ c) :
    #X ≤ expectCardAdd X Y c := by
  have : Nonempty Y := hY.to_subtype
  rw [← Fintype.expect_const (ι := Fin c → Y) (#X : ℝ), expectCardAdd]
  apply expect_le_expect
  intro f _
  exact_mod_cast card_le_card_add_right (((univ_nonempty_iff (α := Fin c)).2 ⟨⟨0, hc⟩⟩).image _)

/-- The probability that a sum is seen is nonnegative. -/
private lemma one_sub_pow_nonneg (X Y : Finset G) (c : ℕ) (z : G) :
    0 ≤ 1 - (1 - (reprCount X Y z : ℝ) / #Y) ^ c := by
  have h₀ : (0 : ℝ) ≤ reprCount X Y z / #Y := by positivity
  have h₁ : (reprCount X Y z / #Y : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast reprCount_le_card X Y z) (by positivity)
  rw [sub_nonneg]
  exact pow_le_one₀ (by linarith) (by linarith)

/-- **Popular sums are few.** If `q = 1 - (1 - t) ^ c`, then the sums with at least `t * #Y`
representations number at most `expectCardAdd X Y c / q`. -/
lemma mul_card_filter_le_expectCardAdd (X : Finset G) {Y : Finset G} (hY : Y.Nonempty) (c : ℕ)
    (t : ℝ) :
    (1 - (1 - t) ^ c) * #{z ∈ X + Y | t * #Y ≤ reprCount X Y z} ≤ expectCardAdd X Y c := by
  have hY₀ : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  rw [expectCardAdd_eq_sum X hY, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ ↦ one_sub_pow_nonneg X Y c z)
  intro z hz
  gcongr
  · rw [sub_nonneg, div_le_one hY₀]
    exact_mod_cast reprCount_le_card X Y z
  · rw [le_div_iff₀ hY₀]
    exact (mem_filter.1 hz).2

/-- **Unpopular sums carry few pairs.** If `q = 1 - (1 - t) ^ c` with `0 ≤ t ≤ 1`, then the sums
with fewer than `t * #Y` representations carry at most `t * #Y * expectCardAdd X Y c / q` pairs. -/
lemma mul_sum_reprCount_le (X : Finset G) {Y : Finset G} (hY : Y.Nonempty) (c : ℕ) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    (1 - (1 - t) ^ c) * ∑ z ∈ X + Y with reprCount X Y z < t * #Y, (reprCount X Y z : ℝ) ≤
      t * #Y * expectCardAdd X Y c := by
  have hY₀ : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  rw [expectCardAdd_eq_sum X hY, mul_sum, mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun z _ _ ↦ mul_nonneg (by positivity) (one_sub_pow_nonneg X Y c z))
  intro z hz
  have hpt : (reprCount X Y z / #Y : ℝ) ≤ t := by
    rw [div_le_iff₀ hY₀]
    exact (mem_filter.1 hz).2.le
  have := mul_one_sub_pow_le (by positivity) hpt ht c
  rw [div_mul_eq_mul_div, div_le_iff₀ hY₀] at this
  linarith

end LargeSumsetsFromSmallSubsets
