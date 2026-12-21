/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Discretization of sets in the circle

For `k : ZMod p`, the arc `gridArc p k` is the closed arc of length `1 / p` centered at `k / p` in
`UnitAddCircle`. The arcs cover the circle and any `m` of them cover a set of measure `m / p`. A
set `A` in the circle is discretized as the set `discretization p A` of residues whose arcs meet
`A`. Its arcs cover `A` and lie in the closed `p⁻¹`-thickening of `A`, so
`p * volume.real A ≤ #(discretization p A) ≤ p * volume.real (cthickening p⁻¹ A)`.

A sumset `discretization p A + D` with `D ⊆ discretization p B` is compared with the translates of
`A` by points `g k ∈ B` of the arcs of `D`: its arcs lie in the closed `2 * p⁻¹`-thickening of
`A + D.image g`. So a lower bound for `#(discretization p A + D)` gives one for the measure of the
thickened translates. This transfers the theorem on sums in `ZMod p` to the circle up to an error
that vanishes as `p` grows.

## Main definitions

* `LargeSumsetsFromSmallSubsets.gridArc`: the closed arc of length `1 / p` centered at `k / p`.
* `LargeSumsetsFromSmallSubsets.discretization`: the residues whose arcs meet a set.

## Main statements

* `LargeSumsetsFromSmallSubsets.measureReal_biUnion_gridArc`: `m` arcs cover a set of measure
  `m / p`.
* `LargeSumsetsFromSmallSubsets.exists_finset_le_measureReal_cthickening_add`: the transfer of
  the theorem on sums in `ZMod p` to compact sets in the circle.
-/

@[expose] public section

namespace LargeSumsetsFromSmallSubsets

open Finset Metric MeasureTheory Set
open scoped Pointwise

variable {p : ℕ} [NeZero p]

/-- The closed arc of length `1 / p` centered at `k / p` in the circle. -/
noncomputable def gridArc (p : ℕ) [NeZero p] (k : ZMod p) : Set UnitAddCircle :=
  closedBall (ZMod.toAddCircle k) (2 * p)⁻¹

/-- The residues `k` modulo `p` whose arc `gridArc p k` meets `A`. -/
noncomputable def discretization (p : ℕ) [NeZero p] (A : Set UnitAddCircle) : Finset (ZMod p) :=
  (toFinite {k | (gridArc p k ∩ A).Nonempty}).toFinset

private lemma mem_discretization {A : Set UnitAddCircle} {k : ZMod p} :
    k ∈ discretization p A ↔ (gridArc p k ∩ A).Nonempty := by
  simp [discretization]

/-- The arcs `gridArc p k` cover the circle. -/
private lemma exists_mem_gridArc (x : UnitAddCircle) : ∃ k : ZMod p, x ∈ gridArc p k := by
  induction x using QuotientAddGroup.induction_on with | H t => ?_
  have hp : (0 : ℝ) < p := by simpa using NeZero.pos p
  refine ⟨(round (t * p) : ℤ), ?_⟩
  rw [gridArc, mem_closedBall, ZMod.toAddCircle_intCast, dist_eq_norm, ← AddCircle.coe_sub]
  grw [QuotientAddGroup.norm_mk_le_norm]
  rw [Real.norm_eq_abs, (by field_simp : t - round (t * p) / p = (t * p - round (t * p)) / p),
    abs_div, Nat.abs_cast, div_le_iff₀ hp, mul_inv, mul_assoc, inv_mul_cancel₀ hp.ne']
  simpa using abs_sub_round (t * p)

private lemma measureReal_gridArc_le (k : ZMod p) : volume.real (gridArc p k) ≤ (p : ℝ)⁻¹ := by
  rw [gridArc, measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity),
    mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
  exact min_le_right _ _

private lemma measureReal_biUnion_gridArc_le (S : Finset (ZMod p)) :
    volume.real (⋃ k ∈ S, gridArc p k) ≤ #S / p := by
  grw [measureReal_biUnion_finset_le, sum_le_card_nsmul _ _ _ fun k _ ↦ measureReal_gridArc_le k]
  simp [div_eq_mul_inv]

/-- Any `#S` of the arcs `gridArc p k` cover a set of measure `#S / p`. -/
lemma measureReal_biUnion_gridArc (S : Finset (ZMod p)) :
    volume.real (⋃ k ∈ S, gridArc p k) = #S / p := by
  classical
  refine (measureReal_biUnion_gridArc_le S).antisymm ?_
  have hcover : univ ⊆ (⋃ k ∈ S, gridArc p k) ∪ ⋃ k ∈ Sᶜ, gridArc p k := by
    intro x _
    obtain ⟨k, hk⟩ := exists_mem_gridArc (p := p) x
    by_cases hS : k ∈ S
    · exact Or.inl (mem_biUnion hS hk)
    · exact Or.inr (mem_biUnion (by simpa using hS) hk)
  have h := (measureReal_mono (μ := volume) hcover).trans (measureReal_union_le _ _)
  grw [measureReal_biUnion_gridArc_le Sᶜ] at h
  rw [card_compl, ZMod.card, Nat.cast_sub (by simpa using card_le_univ S)] at h
  have hp : (0 : ℝ) < p := by simpa using NeZero.pos p
  rw [sub_div, div_self hp.ne'] at h
  linarith [(by simp [Measure.real] : volume.real (univ : Set UnitAddCircle) = 1)]

/-- The arcs of the discretization of `A` cover `A`. -/
private lemma subset_biUnion_gridArc_discretization (A : Set UnitAddCircle) :
    A ⊆ ⋃ k ∈ discretization p A, gridArc p k := by
  intro x hx
  obtain ⟨k, hk⟩ := exists_mem_gridArc (p := p) x
  exact mem_biUnion (mem_discretization.2 ⟨x, hk, hx⟩) hk

/-- The arcs of the discretization of `A` lie in the closed `p⁻¹`-thickening of `A`. -/
private lemma biUnion_gridArc_discretization_subset (A : Set UnitAddCircle) :
    ⋃ k ∈ discretization p A, gridArc p k ⊆ cthickening (p : ℝ)⁻¹ A := by
  simp only [iUnion_subset_iff]
  intro k hk y hy
  obtain ⟨a, hak, ha⟩ := mem_discretization.1 hk
  rw [gridArc, mem_closedBall] at hy hak
  apply mem_cthickening_of_dist_le y a _ A ha
  linarith [dist_triangle_right y a (ZMod.toAddCircle k),
    (by ring : (2 * (p : ℝ))⁻¹ + (2 * (p : ℝ))⁻¹ = (p : ℝ)⁻¹)]

private lemma measureReal_le_card_discretization_div (A : Set UnitAddCircle) :
    volume.real A ≤ #(discretization p A) / p :=
  measureReal_biUnion_gridArc (discretization p A) ▸
    measureReal_mono (subset_biUnion_gridArc_discretization A) (measure_ne_top _ _)

private lemma card_discretization_div_le_measureReal_cthickening (A : Set UnitAddCircle) :
    #(discretization p A) / p ≤ volume.real (cthickening (p : ℝ)⁻¹ A) :=
  measureReal_biUnion_gridArc (discretization p A) ▸
    measureReal_mono (biUnion_gridArc_discretization_subset A)

/-- The arcs of `discretization p A + D` lie in the closed `2 * p⁻¹`-thickening of the translates
of `A` by points `g k` of the arcs of `D`. -/
private lemma biUnion_gridArc_discretization_add_subset (A : Set UnitAddCircle)
    (D : Finset (ZMod p)) {g : ZMod p → UnitAddCircle} (hg : ∀ k ∈ D, g k ∈ gridArc p k) :
    ⋃ m ∈ discretization p A + D, gridArc p m ⊆ cthickening (2 * (p : ℝ)⁻¹) (A + ↑(D.image g)) := by
  classical
  simp only [iUnion_subset_iff, Finset.mem_add]
  rintro _ ⟨k, hk, d, hd, rfl⟩ y hy
  obtain ⟨a, hak, ha⟩ := mem_discretization.1 hk
  have hgd := hg d hd
  rw [gridArc, mem_closedBall] at hy hak hgd
  rw [map_add] at hy
  apply mem_cthickening_of_dist_le y (a + g d) _ _ (add_mem_add ha (by simpa using ⟨d, hd, rfl⟩))
  have hp : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  linarith [dist_triangle y (ZMod.toAddCircle k + ZMod.toAddCircle d) (a + g d),
    dist_add_add_le (ZMod.toAddCircle k) (ZMod.toAddCircle d) a (g d),
    dist_comm (ZMod.toAddCircle k) a, dist_comm (ZMod.toAddCircle d) (g d),
    (by ring : (2 * (p : ℝ))⁻¹ = (p : ℝ)⁻¹ / 2)]

/-- Transfer from `ZMod p` to the circle. Suppose that every pair of sets in `ZMod p` in the
range of the theorem on sums in `ZMod p` has a set `D` of at most `c` translates with
`#A + #B - 1 ≤ #(A + D)`. If the closed `p⁻¹`-thickenings of nonempty sets `A` and `B` in the
circle satisfy `α * volume.real (cthickening p⁻¹ B) ≤ 2 * volume.real A` and have total measure at
most `1 - β / 2`, then some set `E ⊆ B` of at most `c` points satisfies
`volume.real A + volume.real B - p⁻¹ ≤ volume.real (cthickening (2 * p⁻¹) (A + E))`. -/
lemma exists_finset_le_measureReal_cthickening_add {α β : ℝ} (hα : 0 ≤ α) {c : ℕ}
    (h : ∀ A B : Finset (ZMod p), B.Nonempty → α / 2 * #B ≤ #A →
      #A + #B ≤ (1 - β / 2) * p → ∃ D ⊆ B, #D ≤ c ∧ #A + #B - 1 ≤ #(A + D))
    {A B : Set UnitAddCircle} (hBne : B.Nonempty)
    (hAB : α * volume.real (cthickening (p : ℝ)⁻¹ B) ≤ 2 * volume.real A)
    (hABp : volume.real (cthickening (p : ℝ)⁻¹ A) + volume.real (cthickening (p : ℝ)⁻¹ B) ≤
      1 - β / 2) :
    ∃ E : Finset UnitAddCircle, ↑E ⊆ B ∧ #E ≤ c ∧
      volume.real A + volume.real B - (p : ℝ)⁻¹ ≤
        volume.real (cthickening (2 * (p : ℝ)⁻¹) (A + (E : Set UnitAddCircle))) := by
  classical
  have hp : (0 : ℝ) < p := by simpa using NeZero.pos p
  have hA₁ := (div_le_iff₀ hp).1 (card_discretization_div_le_measureReal_cthickening (p := p) A)
  have hB₁ := (div_le_iff₀ hp).1 (card_discretization_div_le_measureReal_cthickening (p := p) B)
  have hA₂ := (le_div_iff₀ hp).1 (measureReal_le_card_discretization_div (p := p) A)
  have hB₂ := (le_div_iff₀ hp).1 (measureReal_le_card_discretization_div (p := p) B)
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨k, hk⟩ := exists_mem_gridArc (p := p) b
  obtain ⟨D, hDB, hDc, hD⟩ := h (discretization p A) (discretization p B)
    ⟨k, mem_discretization.2 ⟨b, hk, hb⟩⟩
    (by nlinarith [mul_le_mul_of_nonneg_left hB₁ (half_pos hp).le])
    (by nlinarith [mul_le_mul_of_nonneg_right hABp hp.le])
  choose! g hg hgB using fun k (hk : k ∈ discretization p B) ↦ mem_discretization.1 hk
  refine ⟨D.image g, by simpa [Set.subset_def] using fun k hk ↦ hgB k (hDB hk),
    card_image_le.trans hDc, ?_⟩
  grw [← measureReal_mono (biUnion_gridArc_discretization_add_subset A D
    fun k hk ↦ hg k (hDB hk)) (measure_ne_top _ _)]
  rw [measureReal_biUnion_gridArc, le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
  have hD' : (#(discretization p A) + #(discretization p B) : ℝ) ≤
      #(discretization p A + D) + 1 := by
    exact_mod_cast (by grind : #(discretization p A) + #(discretization p B) ≤
      #(discretization p A + D) + 1)
  linarith

end LargeSumsetsFromSmallSubsets
