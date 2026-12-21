/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Real

/-!
# Limits of thickened translates

Let `A` and `B` be compact sets in a proper normed group with a finite measure `μ`. If for every
`ε > 0` some set `E ⊆ B` of at most `c` points satisfies `t - ε ≤ μ.real (cthickening ε (A + E))`,
then some set `D ⊆ B` of at most `c` points satisfies `t ≤ μ.real (A + D)`.

The sets `E` are listed as tuples in `B` indexed by `Fin c`, a subsequence of the tuples converges
in the compact set of such tuples, and the thickenings of the translates of `A` shrink to the
translates of `A` by the limit tuple, whose measure is the limit of their measures.

## Main statements

* `LargeSumsetsFromSmallSubsets.tendsto_measureReal_cthickening_of_isCompact`: the measure of the
  closed `r`-thickening of a compact set tends to its measure as `r` tends to `0`.
* `LargeSumsetsFromSmallSubsets.exists_finset_le_measureReal_add_of_forall_cthickening`: the limit
  argument above.
-/

@[expose] public section

namespace LargeSumsetsFromSmallSubsets

open Filter Finset Metric MeasureTheory Set Topology
open scoped Pointwise

/-- The measure of the closed `r`-thickening of a compact set tends to its measure as `r` tends
to `0`. -/
lemma tendsto_measureReal_cthickening_of_isCompact {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [ProperSpace X] {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    (hs : IsCompact s) :
    Tendsto (fun r ↦ μ.real (cthickening r s)) (𝓝 0) (𝓝 (μ.real s)) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ s)).comp (tendsto_measure_cthickening_of_isCompact hs)

/-- A finite set of at most `c` points is contained in the range of a tuple indexed by `Fin c`
whose other values equal a given point. -/
private lemma exists_fin_subset_range_subset_insert {X : Type*} (E : Finset X) {c : ℕ}
    (hE : #E ≤ c) (b : X) : ∃ x : Fin c → X, ↑E ⊆ range x ∧ range x ⊆ insert b ↑E := by
  refine ⟨Function.extend (Fin.castLE hE) (fun j ↦ (E.equivFin.symm j : X)) fun _ ↦ b, ?_, ?_⟩
  · intro e he
    exact ⟨Fin.castLE hE (E.equivFin ⟨e, he⟩), by simp [(Fin.castLE_injective hE).extend_apply]⟩
  · grw [range_extend_subset]
    rintro _ (⟨j, rfl⟩ | ⟨_, -, rfl⟩) <;> simp

variable {G : Type*} [NormedAddCommGroup G]

/-- Moving each point of a tuple `x` to the corresponding point of `y` moves `A + range x` by at
most `dist x y`. -/
private lemma add_range_subset_cthickening_add_range {ι : Type*} [Fintype ι] (A : Set G)
    (x y : ι → G) :
    A + range x ⊆ cthickening (dist x y) (A + range y) := by
  rintro _ ⟨a, ha, _, ⟨i, rfl⟩, rfl⟩
  apply mem_cthickening_of_dist_le _ (a + y i) _ _ (add_mem_add ha (mem_range_self i))
  rw [dist_add_left]
  exact dist_le_pi_dist x y i

variable [MeasurableSpace G] [OpensMeasurableSpace G] [ProperSpace G] {μ : Measure G}
  [IsFiniteMeasure μ]

/-- If for every `ε > 0` some set `E ⊆ B` of at most `c` points satisfies
`t - ε ≤ μ.real (cthickening ε (A + E))`, then some set `D ⊆ B` of at most `c` points satisfies
`t ≤ μ.real (A + D)`. -/
lemma exists_finset_le_measureReal_add_of_forall_cthickening {A B : Set G} {c : ℕ} {t : ℝ}
    (hA : IsCompact A) (hB : IsCompact B) (hBne : B.Nonempty)
    (h : ∀ ε > 0, ∃ E : Finset G, ↑E ⊆ B ∧ #E ≤ c ∧ t - ε ≤ μ.real (cthickening ε (A + E))) :
    ∃ D : Finset G, ↑D ⊆ B ∧ #D ≤ c ∧ t ≤ μ.real (A + D) := by
  classical
  obtain ⟨b, hb⟩ := hBne
  have hx (n : ℕ) : ∃ x : Fin c → G, (∀ i, x i ∈ B) ∧
      t - 1 / (n + 1) ≤ μ.real (cthickening (1 / (n + 1)) (A + range x)) := by
    obtain ⟨E, hEB, hEc, hE⟩ := h (1 / (n + 1)) Nat.one_div_pos_of_nat
    obtain ⟨x, hEx, hxB⟩ := exists_fin_subset_range_subset_insert E hEc b
    refine ⟨x, fun i ↦ insert_subset hb hEB (hxB (mem_range_self i)), ?_⟩
    grw [hE]
    exact measureReal_mono (cthickening_subset_of_subset _ (add_subset_add_left hEx))
  choose x hxB hx using hx
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ ↦ hB).tendsto_subseq fun n ↦ mem_univ_pi.2 (hxB n)
  refine ⟨univ.image a, by simpa [range_subset_iff] using ha, card_image_le.trans (by simp), ?_⟩
  rw [coe_image, coe_univ, image_univ]
  have hε : Tendsto (fun n ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hr : Tendsto (fun n ↦ 1 / ((φ n : ℝ) + 1) + dist (x (φ n)) a) atTop (𝓝 0) := by
    simpa using hε.add (tendsto_iff_dist_tendsto_zero.1 hlim)
  refine le_of_tendsto_of_tendsto' (f := fun n ↦ t - 1 / ((φ n : ℝ) + 1))
    (by simpa using hε.const_sub t)
    ((tendsto_measureReal_cthickening_of_isCompact
      (hA.add (finite_range a).isCompact)).comp hr) ?_
  intro n
  exact (hx (φ n)).trans (measureReal_mono ((cthickening_subset_of_subset _
    (add_range_subset_cthickening_add_range A _ a)).trans
    (cthickening_cthickening_subset (by positivity) dist_nonneg _)))

end LargeSumsetsFromSmallSubsets
