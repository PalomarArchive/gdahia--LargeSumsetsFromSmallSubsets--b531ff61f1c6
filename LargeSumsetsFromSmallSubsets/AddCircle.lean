/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.ZMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import LargeSumsetsFromSmallSubsets.Continuous.Discretization
import LargeSumsetsFromSmallSubsets.Continuous.Limit

/-!
# Few translates in the circle

Corollary 11 of Bollobás, Leader and Tiba transfers the theorem on sums in `ZMod p` to compact sets
in the circle `UnitAddCircle` with its Haar probability measure: if `A` and `B` are compact, `B` is
nonempty, `α * volume.real B ≤ volume.real A` and `volume.real A + volume.real B ≤ 1 - β`, then
`A` has at most `c` translates by points of `B` whose union has measure at least
`volume.real A + volume.real B`.

The sets are discretized at a large prime `p` by the arcs of length `1 / p` meeting them, the
theorem in `ZMod p` is applied to the discretizations, and the resulting points of `B` converge
along a subsequence as `p` grows.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_finset_le_volume_add_of_forall_zmod`: Corollary 11, with the
  theorem on sums in `ZMod p` as a hypothesis.
* `LargeSumsetsFromSmallSubsets.exists_finset_le_volume_add`: Corollary 11, with Theorems 4 and 5
  as the theorem on sums in `ZMod p`.
-/

@[expose] public section

namespace LargeSumsetsFromSmallSubsets

open Filter Finset Metric MeasureTheory Set
open scoped Pointwise

/-- **Corollary 11 of Bollobás, Leader and Tiba**, assuming its discrete counterpart. Suppose
that any sets `A` and `B` in `ZMod p` with `B` nonempty, `α / 2 * #B ≤ #A` and
`#A + #B ≤ (1 - β / 2) * p` have a set `D ⊆ B` of at most `c` elements with
`#A + #B - 1 ≤ #(A + D)`. Then compact sets `A` and `B` in the circle with `B` nonempty,
`α * volume.real B ≤ volume.real A` and `volume.real A + volume.real B ≤ 1 - β` have a set `D ⊆ B`
of at most `c` points with `volume.real A + volume.real B ≤ volume.real (A + D)`. -/
lemma exists_finset_le_volume_add_of_forall_zmod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {c : ℕ}
    (h : ∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), B.Nonempty → α / 2 * #B ≤ #A →
      #A + #B ≤ (1 - β / 2) * p → ∃ D ⊆ B, #D ≤ c ∧ #A + #B - 1 ≤ #(A + D))
    {A B : Set UnitAddCircle} (hA : IsCompact A) (hB : IsCompact B) (hBne : B.Nonempty)
    (hAB : α * volume.real B ≤ volume.real A)
    (hABp : volume.real A + volume.real B ≤ 1 - β) :
    ∃ D : Finset UnitAddCircle, ↑D ⊆ B ∧ #D ≤ c ∧
      volume.real A + volume.real B ≤ volume.real (A + (D : Set UnitAddCircle)) := by
  obtain hA0 | hA0 := (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp only [coe_empty, Set.add_empty, measureReal_empty]
    nlinarith [measureReal_nonneg (μ := volume) (s := B)]
  apply exists_finset_le_measureReal_add_of_forall_cthickening hA hB hBne
  intro ε hε
  have hlim {s : Set UnitAddCircle} (hs : IsCompact s) :=
    (tendsto_measureReal_cthickening_of_isCompact (μ := volume) hs).comp
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    ((((hlim hB).const_mul α).eventually_le_const (by linarith : α * volume.real B <
      2 * volume.real A)).and (((hlim hA).add (hlim hB)).eventually_le_const
      (by linarith : volume.real A + volume.real B < 1 - β / 2))).and
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos hε))
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨⟨hpA, hpB⟩, hpε⟩ := hN p hNp
  obtain ⟨E, hEB, hEc, hE⟩ :=
    exists_finset_le_measureReal_cthickening_add hα.le (h p hp) hBne hpA hpB
  refine ⟨E, hEB, hEc, ?_⟩
  grw [← measureReal_mono (cthickening_mono (by linarith : 2 * (p : ℝ)⁻¹ ≤ ε) _)
    (measure_ne_top _ _)]
  linarith

/-- **Corollary 11** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A` and `B` be compact
sets in the circle with `B` nonempty, `α * volume.real B ≤ volume.real A` and
`volume.real A + volume.real B ≤ 1 - β`. Then some `D ⊆ B` of at most
`c (min (α / 2) (β / (4 * 10 ^ 7))) (β / 2)` points has
`volume.real A + volume.real B ≤ volume.real (A + D)`. -/
theorem exists_finset_le_volume_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Set UnitAddCircle} (hA : IsCompact A) (hB : IsCompact B) (hBne : B.Nonempty)
    (hAB : α * volume.real B ≤ volume.real A) (hABp : volume.real A + volume.real B ≤ 1 - β) :
    ∃ D : Finset UnitAddCircle, ↑D ⊆ B ∧
      #D ≤ FewTranslates.c (min (α / 2) (β / (4 * 10 ^ 7))) (β / 2) ∧
      volume.real A + volume.real B ≤ volume.real (A + (D : Set UnitAddCircle)) := by
  refine exists_finset_le_volume_add_of_forall_zmod hα hβ ?_ hA hB hBne hAB hABp
  intro p hp A B hB hAB hp'
  have : Fact p.Prime := ⟨hp⟩
  have hβ' : β / (4 * 10 ^ 7) = β / 2 / (2 * 10 ^ 7) := by ring
  rw [hβ']
  exact exists_subset_card_le_add_le_card_add_of_mul_card_le (half_pos hα) (half_pos hβ) hB hAB hp'

end LargeSumsetsFromSmallSubsets
