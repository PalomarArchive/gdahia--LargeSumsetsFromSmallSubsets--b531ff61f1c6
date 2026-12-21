/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# A capped sumset size with a deletion penalty

Let `A` and `B` be finite nonempty subsets of an abelian group, let `N = min #A #B`, and let
`K > 0` and `ε > 0`. Among all pairs `X ⊆ A` and `Y ⊆ B` we minimize

`min #(X + Y) (2 * K * N) + 4 * K * N / ε * (#(A \ X) / #A + #(B \ Y) / #B)`.

The cap bounds the value at `(A, B)` by `2 * K * N`, so a minimizer deletes at most an `ε / 2`
proportion of `A` and `B` together. Minimality says that passing to subsets `X' ⊆ X` and `Y' ⊆ Y`
decreases the capped sumset size by at most the penalty of the deleted elements.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_min_card_add_le_card_add_add`: the minimizing pair
  and its two properties.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The potential `Φ(X, Y)`: the size of `X + Y` capped at `2 * K * min #A #B`, plus
`4 * K * min #A #B / ε` times the proportions of `A` and `B` deleted. -/
private noncomputable def potential (K ε : ℝ) (A B X Y : Finset G) : ℝ :=
  min (#(X + Y) : ℝ) (2 * K * min (#A : ℝ) #B) +
    4 * K * min (#A : ℝ) #B / ε * (#(A \ X) / #A + #(B \ Y) / #B)

/-- A minimizer of the potential deletes at most an `ε / 2` proportion of `A` and `B` together,
and passing to `X' ⊆ X` and `Y' ⊆ Y` decreases its capped sumset size by at most the penalty
`4 * K * min #A #B / ε * (#(X \ X') / #A + #(Y \ Y') / #B)`. -/
private lemma exists_subset_le_potential {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ X ⊆ A, ∃ Y ⊆ B, #(A \ X) / #A + #(B \ Y) / #B ≤ ε / 2 ∧
      ∀ X' ⊆ X, ∀ Y' ⊆ Y, min (#(X + Y) : ℝ) (2 * K * min (#A : ℝ) #B) ≤
        min (#(X' + Y') : ℝ) (2 * K * min (#A : ℝ) #B) +
          4 * K * min (#A : ℝ) #B / ε * (#(X \ X') / #A + #(Y \ Y') / #B) := by
  have hN : 0 < min (#A : ℝ) #B := lt_min (by exact_mod_cast hA.card_pos)
    (by exact_mod_cast hB.card_pos)
  obtain ⟨⟨X, Y⟩, hXY, hmin⟩ := exists_min_image (A.powerset ×ˢ B.powerset)
    (fun (X, Y) ↦ potential K ε A B X Y) ⟨(A, B), by simp⟩
  simp only [mem_product, mem_powerset] at hXY hmin
  obtain ⟨hXA, hYB⟩ := hXY
  refine ⟨X, hXA, Y, hYB, ?_, ?_⟩
  · have h := hmin (A, B) ⟨subset_rfl, subset_rfl⟩
    simp only [potential, sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero, zero_div,
      add_zero, mul_zero, div_mul_eq_mul_div] at h
    have hcap : 0 ≤ min (#(X + Y) : ℝ) (2 * K * min (#A : ℝ) #B) := by positivity
    have hΛ : 4 * K * min (#A : ℝ) #B * (#(A \ X) / #A + #(B \ Y) / #B) / ε ≤
        2 * K * min (#A : ℝ) #B := by
      linarith [min_le_right (#(A + B) : ℝ) (2 * K * min (#A : ℝ) #B)]
    rw [div_le_iff₀ hε] at hΛ
    nlinarith [mul_pos hK hN]
  · intro X' hX' Y' hY'
    have h := hmin (X', Y') ⟨hX'.trans hXA, hY'.trans hYB⟩
    simp only [potential] at h
    rw [cast_card_sdiff hXA, cast_card_sdiff hYB, cast_card_sdiff (hX'.trans hXA),
      cast_card_sdiff (hY'.trans hYB)] at h
    rw [cast_card_sdiff hX', cast_card_sdiff hY']
    have : (4 * K * min (#A : ℝ) #B / ε) * ((#X - #X') / #A + (#Y - #Y') / #B) =
        (4 * K * min (#A : ℝ) #B / ε) * ((#A - #X') / #A + (#B - #Y') / #B) -
          (4 * K * min (#A : ℝ) #B / ε) * ((#A - #X) / #A + (#B - #Y) / #B) := by ring
    linarith

/-- The minimizing pair. Let `A` and `B` be finite nonempty subsets of an abelian group and let
`K > 0` and `ε > 0`. There are `X ⊆ A` and `Y ⊆ B` with `#X ≥ (1 - ε / 2) * #A` and
`#Y ≥ (1 - ε / 2) * #B` such that, whenever `X' ⊆ X` and `Y' ⊆ Y` miss at most `η * #X` and
`η * #Y` elements, `min #(X + Y) (2 * K * min #A #B) ≤ #(X' + Y') + 8 * K * η * min #A #B / ε`. -/
lemma exists_subset_min_card_add_le_card_add_add {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ X ⊆ A, ∃ Y ⊆ B, (1 - ε / 2) * #A ≤ #X ∧ (1 - ε / 2) * #B ≤ #Y ∧
      ∀ X' ⊆ X, ∀ Y' ⊆ Y, ∀ η : ℝ, 0 ≤ η → #(X \ X') ≤ η * #X → #(Y \ Y') ≤ η * #Y →
        min (#(X + Y) : ℝ) (2 * K * min (#A : ℝ) #B) ≤
          #(X' + Y') + 8 * K * η * min (#A : ℝ) #B / ε := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  obtain ⟨X, hXA, Y, hYB, hd, hmin⟩ := exists_subset_le_potential hA hB hK hε
  refine ⟨X, hXA, Y, hYB, ?_, ?_, ?_⟩
  · have h := (div_le_iff₀ hApos).1
      (by linarith [(by positivity : 0 ≤ (#(B \ Y) : ℝ) / #B)] : (#(A \ X) : ℝ) / #A ≤ ε / 2)
    rw [cast_card_sdiff hXA] at h
    linarith
  · have h := (div_le_iff₀ hBpos).1
      (by linarith [(by positivity : 0 ≤ (#(A \ X) : ℝ) / #A)] : (#(B \ Y) : ℝ) / #B ≤ ε / 2)
    rw [cast_card_sdiff hYB] at h
    linarith
  intro X' hX' Y' hY' η hη hXd hYd
  have hXX' : (#(X \ X') : ℝ) / #A ≤ η := by
    rw [div_le_iff₀ hApos]
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hXA : (#X : ℝ) ≤ #A) hη]
  have hYY' : (#(Y \ Y') : ℝ) / #B ≤ η := by
    rw [div_le_iff₀ hBpos]
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hYB : (#Y : ℝ) ≤ #B) hη]
  grw [hmin X' hX' Y' hY', min_le_left, hXX', hYY']
  field_simp
  linarith

end LargeSumsetsFromSmallSubsets
