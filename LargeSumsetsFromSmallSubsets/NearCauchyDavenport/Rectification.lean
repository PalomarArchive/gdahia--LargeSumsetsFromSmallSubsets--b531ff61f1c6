/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Fourier
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IntegerInverse
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Lift
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Semicircle
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Rectification of a sparse set with doubling close to two

A set `X ⊆ ZMod p` with `100 ≤ #X`, `1000 * #X ≤ p` and `#(X + X) ≤ 2.03 * #X - 1` lies in an
arithmetic progression of length at most `#(X + X) - #X + 1`. A large Fourier coefficient puts
most of a dilate of `X` in a half of `ZMod p`. The weak integer inverse theorem rectifies that
part, which then controls all of `X`, and a second application of the weak inverse theorem gives
the length.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_arithProg_of_card_add_le`: rectification
  of a sparse set.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

variable {p : ℕ} [Fact p.Prime]

/-- A set in the image of a short integer interval under an affine map, with
`2 * #(U + U) < 5 * #U - 3`, lies in a progression of length at most `#(U + U) - #U + 1`. -/
lemma exists_arithProg_of_subset_image_Icc {U : Finset (ZMod p)} {a d : ZMod p} {c : ℤ} {N : ℕ}
    (hd : d ≠ 0) (hU : U ⊆ (Icc c (c + N)).image fun z : ℤ ↦ a + (z : ZMod p) * d)
    (hN : 2 * N < p) (h2 : 2 ≤ #U) (h : 2 * #(U + U) < 5 * #U - 3) :
    ∃ a' d' : ZMod p, d' ≠ 0 ∧ ∃ L : ℕ, U ⊆ arithProg a' d' L ∧ #U + L ≤ #(U + U) + 1 := by
  obtain ⟨V, hV, rfl⟩ := exists_subset_Icc_image_eq hU
  rw [card_image_add_image a a hd hV hV (by omega)] at h ⊢
  rw [card_image_affine a hd hV (by omega)] at h2 h ⊢
  obtain ⟨a₀, e, L, he, ha, hb, hVL, hL⟩ := exists_arithProg_of_two_mul_card_add_lt h2 h
  refine ⟨a + a₀ * d, e * d,
    mul_ne_zero (intCast_ne_zero_of_arithProg hV (by omega) h2 he ha hb hVL) hd, L, ?_, hL⟩
  rw [← image_affine_arithProg]
  exact image_subset_image hVL

/-- If `X₀ ⊆ X` and `#(X + X) + 2 ≤ 3 * #X₀`, then every `x ∈ X` has `x + X₀` meeting `X₀ + X₀`,
so `X ⊆ X₀ + X₀ - X₀`. -/
lemma subset_add_sub_of_card_add_le {X X₀ : Finset (ZMod p)} (hX₀ : X₀ ⊆ X) (hne : X₀.Nonempty)
    (h : #(X + X) + 2 ≤ 3 * #X₀) : X ⊆ X₀ + X₀ - X₀ := by
  intro x hx
  by_contra hx'
  have hdisj : Disjoint ({x} + X₀) (X₀ + X₀) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨x₀, hx₀, rfl⟩ : ∃ x₀ ∈ X₀, x + x₀ = u := by simpa [mem_add] using hu
    obtain ⟨x₁, hx₁, x₂, hx₂, h₁₂⟩ := mem_add.1 hu'
    exact hx' (mem_sub.2 ⟨x₁ + x₂, add_mem_add hx₁ hx₂, x₀, hx₀, by rw [h₁₂]; ring⟩)
  have hsub : {x} + X₀ ∪ (X₀ + X₀) ⊆ X + X :=
    union_subset (add_subset_add (singleton_subset_iff.2 hx) hX₀) (add_subset_add hX₀ hX₀)
  have := card_le_card hsub
  have := (card_le_univ (X + X)).trans_eq (ZMod.card p)
  have := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hne
  rw [card_union_of_disjoint hdisj, card_singleton_add] at *
  omega

/-- The sparse lemma for a set with a large Fourier coefficient at frequency `1`. -/
lemma exists_arithProg_of_card_add_le_of_le_norm {Y : Finset (ZMod p)} (hn : 100 ≤ #Y)
    (hp : 1000 * #Y ≤ p) (hY : 100 * #(Y + Y) + 100 ≤ 203 * #Y)
    (hW : 7 * #Y ≤ 10 * ‖∑ y ∈ Y, ZMod.stdAddChar y‖) :
    ∃ a d : ZMod p, d ≠ 0 ∧ ∃ L : ℕ, Y ⊆ arithProg a d L ∧ #Y + L ≤ #(Y + Y) + 1 := by
  obtain ⟨c, hc⟩ := exists_card_add_norm_le_card_filter (by omega) Y
  set Y₀ := Y.filter (· ∈ (Icc c (c + ((p - 1) / 2 : ℕ))).image (Int.cast : ℤ → ZMod p))
  have hm : 17 * #Y ≤ 20 * #Y₀ := by exact_mod_cast (by linarith : (17 * #Y : ℝ) ≤ 20 * #Y₀)
  have hs₀ : #(Y₀ + Y₀) ≤ #(Y + Y) :=
    card_le_card (add_subset_add (filter_subset _ _) (filter_subset _ _))
  have hY₀ : Y₀ ⊆ (Icc c (c + ((p - 1) / 2 : ℕ))).image fun z : ℤ ↦ 0 + (z : ZMod p) * 1 := by
    intro y hy
    simpa using (mem_filter.1 hy).2
  obtain ⟨a₁, d₁, hd₁, ℓ, hJ, hℓ⟩ :=
    exists_arithProg_of_subset_image_Icc one_ne_zero hY₀ (by omega) (by omega) (by omega)
  have hYJ : Y ⊆ Y₀ + Y₀ - Y₀ :=
    subset_add_sub_of_card_add_le (filter_subset _ _) (card_pos.1 (by omega)) (by omega)
  have hY₁ := hYJ.trans ((sub_subset_sub (add_subset_add hJ hJ) hJ).trans
    (arithProg_add_arithProg_sub_arithProg_subset.trans (arithProg_subset_image_Icc _ _ _)))
  refine exists_arithProg_of_subset_image_Icc hd₁ (a := a₁ - (ℓ - 1 : ℕ) * d₁) (c := 0)
    (N := 3 * ℓ - 2 - 1) ?_ (by omega) (by omega) (by omega)
  rwa [zero_add]

/-- **Rectification of a sparse set.** A set `X ⊆ ZMod p` with `100 ≤ #X`, `1000 * #X ≤ p` and
`100 * #(X + X) + 100 ≤ 203 * #X` lies in an arithmetic progression of length `L` with
`#X + L ≤ #(X + X) + 1`. -/
theorem exists_arithProg_of_card_add_le {X : Finset (ZMod p)} (hn : 100 ≤ #X) (hp : 1000 * #X ≤ p)
    (hX : 100 * #(X + X) + 100 ≤ 203 * #X) :
    ∃ a d : ZMod p, d ≠ 0 ∧ ∃ L : ℕ, X ⊆ arithProg a d L ∧ #X + L ≤ #(X + X) + 1 := by
  obtain ⟨ξ, hξ, hF⟩ := exists_ne_zero_mul_le_norm_sq X
  have hinj : Function.Injective (ξ * ·) := mul_right_injective₀ hξ
  have hadd : X.image (ξ * ·) + X.image (ξ * ·) = (X + X).image (ξ * ·) :=
    (image_add (AddMonoidHom.mulLeft ξ)).symm
  have hs : #X ≤ #(X + X) := card_le_card_add_left (card_pos.1 (by omega))
  have hW : 7 * #X ≤ 10 * ‖∑ x ∈ X, ZMod.stdAddChar (ξ * x)‖ := by
    have hn' : (100 : ℝ) ≤ #X := by exact_mod_cast hn
    have hp' : (1000 * #X : ℝ) ≤ p := by exact_mod_cast hp
    have hX' : (100 * #(X + X) + 100 : ℝ) ≤ 203 * #X := by exact_mod_cast hX
    have hs' : (#X : ℝ) ≤ #(X + X) := by exact_mod_cast hs
    have key : 49 * (#(X + X) : ℝ) * (p - #X) ≤ 100 * #X * (p - #(X + X)) := by
      nlinarith
    have h49 : 49 * (#X : ℝ) ^ 2 ≤ 100 * ‖∑ x ∈ X, ZMod.stdAddChar (ξ * x)‖ ^ 2 :=
      le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (#X : ℝ))])
        (by nlinarith : (0 : ℝ) < #(X + X) * (p - #X))
    nlinarith [norm_nonneg (∑ x ∈ X, ZMod.stdAddChar (ξ * x))]
  obtain ⟨a, d, hd, L, hYL, hL⟩ := exists_arithProg_of_card_add_le_of_le_norm (Y := X.image (ξ * ·))
    (by rwa [card_image_of_injective _ hinj]) (by rwa [card_image_of_injective _ hinj])
    (by rwa [hadd, card_image_of_injective _ hinj, card_image_of_injective _ hinj])
    (by rwa [sum_image (fun x _ y _ h ↦ hinj h), card_image_of_injective _ hinj])
  rw [hadd, card_image_of_injective _ hinj, card_image_of_injective _ hinj] at hL
  refine ⟨0 + ξ⁻¹ * a, ξ⁻¹ * d, by simp [hξ, hd], L, ?_, hL⟩
  rw [← image_add_mul_arithProg]
  intro x hx
  exact mem_image.2 ⟨ξ * x, hYL (mem_image_of_mem _ hx), by simp [hξ]⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
