/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Combinatorics.Additive.Energy

/-!
# A large Fourier coefficient of a set with small doubling in `ZMod p`

Parseval's identity for the standard additive character `e = ZMod.stdAddChar` of `ZMod p`, the
identity `∑ ξ, ‖∑ x ∈ X, e (ξ * x)‖ ^ 4 = p * E[X, X]` for the additive energy, and its
consequence: some nonzero frequency `ξ` has
`#X ^ 3 * (p - #(X + X)) ≤ #(X + X) * (p - #X) * ‖∑ x ∈ X, e (ξ * x)‖ ^ 2`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.sum_norm_sq_sum_mul_stdAddChar`: Parseval's
  identity.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_ne_zero_mul_le_norm_sq`: a large
  nonzero Fourier coefficient.
-/

@[expose] public section

open Finset ZMod
open scoped Pointwise ComplexConjugate

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

variable {p : ℕ} [Fact p.Prime]

private lemma sum_stdAddChar_mul (u : ZMod p) :
    ∑ ξ : ZMod p, stdAddChar (ξ * u) = if u = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift u (isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite, Nat.cast_zero]

private lemma sum_mul_stdAddChar_mul_conj (f : ZMod p → ℂ) (u v : ZMod p) :
    ∑ ξ : ZMod p, f u * stdAddChar (ξ * u) * (conj (f v) * stdAddChar (-(ξ * v))) =
      if u = v then p * (‖f u‖ : ℂ) ^ 2 else 0 := by
  have (ξ : ZMod p) : f u * stdAddChar (ξ * u) * (conj (f v) * stdAddChar (-(ξ * v))) =
      f u * conj (f v) * stdAddChar (ξ * (u - v)) := by
    rw [(by ring : ξ * (u - v) = ξ * u + -(ξ * v)), AddChar.map_add_eq_mul]
    ring
  simp_rw [this, ← mul_sum, sum_stdAddChar_mul, sub_eq_zero]
  split_ifs with huv
  · rw [huv, Complex.mul_conj']
    ring
  · simp

/-- **Parseval's identity** in `ZMod p`. -/
lemma sum_norm_sq_sum_mul_stdAddChar (f : ZMod p → ℂ) :
    ∑ ξ : ZMod p, ‖∑ u, f u * stdAddChar (ξ * u)‖ ^ 2 = p * ∑ u, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, ← AddChar.map_neg_eq_conj, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro u _
  rw [sum_comm]
  simp_rw [sum_mul_stdAddChar_mul_conj]
  simp [Complex.mul_conj']

lemma sum_norm_sq_sum_stdAddChar (X : Finset (ZMod p)) :
    ∑ ξ : ZMod p, ‖∑ x ∈ X, stdAddChar (ξ * x)‖ ^ 2 = p * #X := by
  have := sum_norm_sq_sum_mul_stdAddChar (fun u ↦ if u ∈ X then (1 : ℂ) else 0)
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at this
  rw [this]
  simp [apply_ite]

private lemma sq_sum_stdAddChar (X : Finset (ZMod p)) (ξ : ZMod p) :
    (∑ x ∈ X, stdAddChar (ξ * x)) ^ 2 =
      ∑ u, (#{xy ∈ X ×ˢ X | xy.1 + xy.2 = u} : ℂ) * stdAddChar (ξ * u) := by
  rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise (X ×ˢ X) (fun xy ↦ xy.1 + xy.2)]
  refine sum_congr rfl ?_
  intro u _
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro xy hxy
  rw [← (mem_filter.1 hxy).2, mul_add, AddChar.map_add_eq_mul]

lemma sum_norm_pow_four_sum_stdAddChar (X : Finset (ZMod p)) :
    ∑ ξ : ZMod p, ‖∑ x ∈ X, stdAddChar (ξ * x)‖ ^ 4 = p * addEnergy X X := by
  have := sum_norm_sq_sum_mul_stdAddChar
    (fun u ↦ (#{xy ∈ X ×ˢ X | xy.1 + xy.2 = u} : ℂ))
  simp_rw [← sq_sum_stdAddChar, norm_pow, ← pow_mul, Complex.norm_natCast] at this
  rw [this, addEnergy_eq_sum_sq]
  push_cast
  rfl

/-- Some nonzero frequency `ξ` has a large Fourier coefficient:
`#X ^ 3 * (p - #(X + X)) ≤ #(X + X) * (p - #X) * ‖∑ x ∈ X, e (ξ * x)‖ ^ 2`. -/
lemma exists_ne_zero_mul_le_norm_sq (X : Finset (ZMod p)) :
    ∃ ξ ≠ 0, (#X : ℝ) ^ 3 * (p - #(X + X)) ≤
      #(X + X) * (p - #X) * ‖∑ x ∈ X, stdAddChar (ξ * x)‖ ^ 2 := by
  set F : ZMod p → ℝ := fun ξ ↦ ‖∑ x ∈ X, stdAddChar (ξ * x)‖ ^ 2 with hF
  obtain ⟨ξ₀, hξ₀, hmax⟩ := exists_max_image (univ.erase 0) F
    ⟨1, mem_erase.2 ⟨one_ne_zero, mem_univ 1⟩⟩
  refine ⟨ξ₀, ne_of_mem_erase hξ₀, ?_⟩
  have hF0 : F 0 = (#X : ℝ) ^ 2 := by simp [hF]
  have h2 : ∑ ξ : ZMod p, F ξ = p * #X := sum_norm_sq_sum_stdAddChar X
  have h4' : ∑ ξ : ZMod p, F ξ ^ 2 = p * addEnergy X X := by
    simp_rw [hF, ← pow_mul]
    exact sum_norm_pow_four_sum_stdAddChar X
  rw [← add_sum_erase _ _ (mem_univ 0)] at h2 h4'
  have hle : ∑ ξ ∈ univ.erase 0, F ξ ^ 2 ≤ F ξ₀ * ∑ ξ ∈ univ.erase 0, F ξ := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro ξ hξ
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hmax ξ hξ) (by positivity)
  have hE : ((#X : ℝ) ^ 2 * #X ^ 2) ≤ #(X + X) * addEnergy X X := by
    exact_mod_cast le_card_add_mul_addEnergy X X
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hF₀ : 0 ≤ F ξ₀ := by positivity
  have hs : (0 : ℝ) ≤ #(X + X) := by positivity
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  have hn : (0 : ℝ) < #X := by exact_mod_cast hX.card_pos
  refine le_of_mul_le_mul_left ?_ hn
  rw [hF0] at h2 h4'
  have hξ : ‖∑ x ∈ X, stdAddChar (ξ₀ * x)‖ ^ 2 = F ξ₀ := rfl
  rw [hξ]
  linear_combination mul_le_mul_of_nonneg_left hle hs + mul_le_mul_of_nonneg_left hE hp.le +
    (#(X + X) : ℝ) * F ξ₀ * h2 - (#(X + X) : ℝ) * h4'

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
