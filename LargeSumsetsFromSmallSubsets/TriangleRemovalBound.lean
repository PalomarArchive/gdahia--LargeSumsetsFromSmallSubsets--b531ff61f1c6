/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Monotonicity and size of the triangle removal bound

## Main statements

* `LargeSumsetsFromSmallSubsets.triangleRemovalBound_le_triangleRemovalBound`: Mathlib's
  `triangleRemovalBound` is monotone on `(0, 1]`.
* `LargeSumsetsFromSmallSubsets.triangleRemovalBound_le_pow_three_div`:
  `triangleRemovalBound ε ≤ ε ^ 3 / 128`.
-/

public section

open SimpleGraph SzemerediRegularity

namespace LargeSumsetsFromSmallSubsets

variable {ε ε' : ℝ}

/-- The bound of Szemerédi's regularity lemma grows when the error decreases and when the initial
number of parts increases. -/
private lemma bound_le_bound {l l' : ℕ} (hε : 0 < ε) (h : ε ≤ ε') (hl : l' ≤ l) :
    bound ε' l' ≤ bound ε l := by
  have hε' : 0 < ε' := hε.trans_le h
  have hi : initialBound ε' l' ≤ initialBound ε l := by
    unfold initialBound
    gcongr
  have : stepBound^[⌊4 / ε' ^ 5⌋₊] (initialBound ε' l') ≤
      stepBound^[⌊4 / ε ^ 5⌋₊] (initialBound ε l) := by
    refine (stepBound_mono.iterate _ hi).trans
      (Function.monotone_iterate_of_id_le le_stepBound ?_ _)
    gcongr
  unfold bound
  gcongr

/-- Mathlib's `triangleRemovalBound` is monotone on `(0, 1]`. -/
lemma triangleRemovalBound_le_triangleRemovalBound (hε : 0 < ε) (h : ε ≤ ε') (hε' : ε' ≤ 1) :
    triangleRemovalBound ε ≤ triangleRemovalBound ε' := by
  have hε'0 : 0 < ε' := hε.trans_le h
  have hb : bound (ε' / 8) ⌈4 / ε'⌉₊ ≤ bound (ε / 8) ⌈4 / ε⌉₊ :=
    bound_le_bound (by positivity) (by linarith) (by gcongr)
  have hb0 : 0 < bound (ε' / 8) ⌈4 / ε'⌉₊ := bound_pos _ _
  have hnum : (1 - ε / 4) * ε ^ 3 ≤ (1 - ε' / 4) * ε' ^ 3 := by
    have : (ε' + ε) * (ε' ^ 2 + ε ^ 2) ≤ 4 * (ε' ^ 2 + ε' * ε + ε ^ 2) := by
      nlinarith [mul_pos hε hε'0]
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h)]
  unfold triangleRemovalBound
  rw [min_eq_right (by linarith : ε ≤ 1), min_eq_right hε']
  refine min_le_min (by gcongr) ?_
  rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div₀ (mul_nonneg (by linarith) (by positivity)) hnum (by positivity) ?_
  gcongr

/-- `triangleRemovalBound ε ≤ ε ^ 3 / 128`. -/
lemma triangleRemovalBound_le_pow_three_div (hε : 0 < ε) :
    triangleRemovalBound ε ≤ ε ^ 3 / 128 := by
  refine (min_le_left _ _).trans ?_
  grw [← Nat.le_ceil (4 / ε)]
  exact le_of_eq (by field_simp; ring)

end LargeSumsetsFromSmallSubsets
