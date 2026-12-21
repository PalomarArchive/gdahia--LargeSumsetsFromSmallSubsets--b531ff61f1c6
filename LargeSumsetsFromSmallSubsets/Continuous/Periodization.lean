/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodization of a set of reals

For `A ⊆ ℝ` and `m > 0`, the periodization of `A` is the set of `x` with `x + k * m ∈ A` for some
integer `k`. These are the three steps of the proof of Corollary 10 of Bollobás, Leader and Tiba
that use it. Write `t` for the measure of the periodization of `A` in `Ioc 0 m`.

1. If `A` is bounded, then every point of the periodization is a translate by a multiple of `m`
  of a point of `(A + {m}) \ A`: the largest point of `A` in its residue class modulo `m`, shifted
  by `m`. Hence `t ≤ volume ((A + {m}) \ A)`.
2. If `B ⊆ Icc 0 m`, then for each `a` at most `t` of `B` is sent into the periodization by
  `b ↦ a + b`, by periodicity. By Tonelli, `(volume B - t) * volume A` is at most the integral
  over `B` of `volume ((A + {b}) \ periodization A m)`.
3. `A + {0, b, m}` contains the disjoint union of `A`, `(A + {m}) \ A` and
  `(A + {b}) \ periodization A m`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.periodization`: the periodization of a set of reals.

## Main statements

* `LargeSumsetsFromSmallSubsets.volume_periodization_inter_Ioc_le`: step 1.
* `LargeSumsetsFromSmallSubsets.volume_sub_mul_le_setLIntegral_volume_sdiff_periodization`:
  step 2.
* `LargeSumsetsFromSmallSubsets.volume_add_volume_sdiff_add_volume_sdiff_periodization_le`:
  step 3.
-/

@[expose] public section

open MeasureTheory Set Bornology
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets

/-- The periodization of `A` with period `m`: the points `x` with `x + k * m ∈ A` for some integer
`k`. -/
def periodization (A : Set ℝ) (m : ℝ) : Set ℝ := ⋃ k : ℤ, (· + k * m) ⁻¹' A

private lemma mem_periodization {A : Set ℝ} {m x : ℝ} :
    x ∈ periodization A m ↔ ∃ k : ℤ, x + k * m ∈ A := by
  simp [periodization]

lemma _root_.MeasurableSet.periodization {A : Set ℝ} (hA : MeasurableSet A) (m : ℝ) :
    MeasurableSet (periodization A m) :=
  .iUnion fun _ ↦ measurable_add_const _ hA

private lemma subset_periodization (A : Set ℝ) (m : ℝ) : A ⊆ periodization A m :=
  fun _ hx ↦ mem_periodization.2 ⟨0, by simpa⟩

private lemma add_singleton_subset_periodization (A : Set ℝ) (m : ℝ) :
    A + {m} ⊆ periodization A m := by
  rintro _ ⟨a, ha, _, rfl, rfl⟩
  exact mem_periodization.2 ⟨-1, by simpa⟩

/-- The periodization with period `m` is invariant under translation by multiples of `m`. -/
private lemma preimage_vadd_periodization (A : Set ℝ) (m : ℝ) (g : AddSubgroup.zmultiples m) :
    (g +ᵥ ·) ⁻¹' periodization A m = periodization A m := by
  obtain ⟨_, j, rfl⟩ := g
  ext x
  simp only [mem_preimage, mem_periodization, AddSubgroup.vadd_def, vadd_eq_add, zsmul_eq_mul]
  constructor <;> rintro ⟨k, hk⟩
  exacts [⟨j + k, by push_cast; grind⟩, ⟨k - j, by push_cast; grind⟩]

/-- If `A` is bounded and `m > 0`, then every residue class modulo `m` met by `A` has a largest
point in `A`. -/
private lemma exists_add_mul_mem_add_one_mul_notMem {A : Set ℝ} (hA : IsBounded A) {m x : ℝ}
    (hm : 0 < m) (hx : x ∈ periodization A m) :
    ∃ k : ℤ, x + k * m ∈ A ∧ x + (k + 1) * m ∉ A := by
  obtain ⟨R, hR⟩ := hA.bddAbove
  have hbdd : ∃ K : ℤ, ∀ k : ℤ, x + k * m ∈ A → k ≤ K := by
    refine ⟨⌈(R - x) / m⌉, ?_⟩
    intro k hk
    exact_mod_cast ((le_div_iff₀ hm).2 (by linarith [hR hk] : k * m ≤ R - x)).trans
      (Int.le_ceil _)
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hbdd (mem_periodization.1 hx)
  refine ⟨k, hk, ?_⟩
  intro h
  grind [hmax (k + 1) (by exact_mod_cast h)]

/-- If `A` is bounded and `m > 0`, then every point of the periodization of `A` is a translate by
a multiple of `m` of a point of `(A + {m}) \ A`. -/
private lemma periodization_subset_iUnion_vadd {A : Set ℝ} (hA : IsBounded A) {m : ℝ}
    (hm : 0 < m) :
    periodization A m ⊆ ⋃ g : AddSubgroup.zmultiples m, g +ᵥ ((A + {m}) \ A) := by
  intro x hx
  obtain ⟨k, hk, hk'⟩ := exists_add_mul_mem_add_one_mul_notMem hA hm hx
  refine mem_iUnion.2 ⟨⟨(-(k + 1)) • m, -(k + 1), rfl⟩, x + (k + 1) * m, ⟨?_, hk'⟩, ?_⟩
  · exact ⟨x + k * m, hk, m, rfl, by ring⟩
  · simp [vadd_eq_add]
    ring

/-- Step 1: if `A` is bounded and `m > 0`, then the periodization of `A` has measure at most
`volume ((A + {m}) \ A)` in `Ioc 0 m`. -/
lemma volume_periodization_inter_Ioc_le {A : Set ℝ} (hA : IsBounded A) {m : ℝ} (hm : 0 < m) :
    volume (periodization A m ∩ Ioc 0 m) ≤ volume ((A + {m}) \ A) := by
  have hF := isAddFundamentalDomain_Ioc hm 0
  rw [zero_add] at hF
  rw [hF.measure_eq_tsum ((A + {m}) \ A)]
  grw [periodization_subset_iUnion_vadd hA hm, iUnion_inter]
  exact measure_iUnion_le _

/-- The periodization with period `m` has the same measure in every interval of length `m`. -/
private lemma volume_Icc_inter_preimage_periodization {A : Set ℝ} (hA : MeasurableSet A) {m : ℝ}
    (hm : 0 < m) (a : ℝ) :
    volume (Icc 0 m ∩ (a + ·) ⁻¹' periodization A m) = volume (periodization A m ∩ Ioc 0 m) := by
  rw [← measure_congr (Ioc_ae_eq_Icc.inter .rfl),
    (by simp [preimage_const_add_Ioc] :
      Ioc 0 m ∩ (a + ·) ⁻¹' periodization A m = (a + ·) ⁻¹' (Ioc a (a + m) ∩ periodization A m)),
    measure_preimage_add, inter_comm,
    (isAddFundamentalDomain_Ioc hm a volume).measure_set_eq (isAddFundamentalDomain_Ioc hm 0)
      (hA.periodization m) (preimage_vadd_periodization A m), zero_add]

/-- If `B ⊆ Icc 0 m`, then all but at most `volume (periodization A m ∩ Ioc 0 m)` of `B` is sent
outside the periodization of `A` by `b ↦ a + b`. -/
private lemma volume_sub_le_volume_sdiff_preimage_periodization {A B : Set ℝ}
    (hA : MeasurableSet A) {m : ℝ} (hm : 0 < m) (hBm : B ⊆ Icc 0 m) (a : ℝ) :
    volume B - volume (periodization A m ∩ Ioc 0 m) ≤
      volume (B \ (a + ·) ⁻¹' periodization A m) := by
  rw [tsub_le_iff_right, ← volume_Icc_inter_preimage_periodization hA hm a, add_comm]
  grw [← hBm]
  exact measure_le_inter_add_sdiff _ _ _

private lemma volume_add_singleton_sdiff (A C : Set ℝ) (b : ℝ) :
    volume ((A + {b}) \ C) = volume (A \ (· + b) ⁻¹' C) := by
  rw [← measure_preimage_add_right volume (-b) (A \ _), add_singleton, image_add_right,
    preimage_sdiff]
  congr
  ext
  simp

/-- Step 2: if `B ⊆ Icc 0 m`, then on average over `b ∈ B` the translate `A + {b}` has
measure at least `(volume B - volume (periodization A m ∩ Ioc 0 m)) * volume A / volume B`
outside the periodization of `A`. -/
lemma volume_sub_mul_le_setLIntegral_volume_sdiff_periodization {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {m : ℝ} (hm : 0 < m) (hBm : B ⊆ Icc 0 m) :
    (volume B - volume (periodization A m ∩ Ioc 0 m)) * volume A ≤
      ∫⁻ b in B, volume ((A + {b}) \ periodization A m) := by
  have hE : MeasurableSet {(a, b) : ℝ × ℝ | a + b ∉ periodization A m} :=
    ((hA.periodization m).preimage measurable_add).compl
  calc (volume B - volume (periodization A m ∩ Ioc 0 m)) * volume A
      = ∫⁻ _ in A, (volume B - volume (periodization A m ∩ Ioc 0 m)) :=
        (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ a in A, volume.restrict B {b | a + b ∉ periodization A m} := by
        gcongr with a
        rw [Measure.restrict_apply' hB, inter_comm _ B]
        exact volume_sub_le_volume_sdiff_preimage_periodization hA hm hBm a
    _ = ((volume.restrict A).prod (volume.restrict B)) {(a, b) | a + b ∉ periodization A m} :=
        (Measure.prod_apply hE).symm
    _ = ∫⁻ b in B, volume.restrict A {a | a + b ∉ periodization A m} := Measure.prod_apply_symm hE
    _ = ∫⁻ b in B, volume ((A + {b}) \ periodization A m) := by
        congr with b
        rw [Measure.restrict_apply' hA, inter_comm, volume_add_singleton_sdiff]
        rfl

/-- Step 3: the sets `A`, `(A + {m}) \ A` and `(A + {b}) \ periodization A m` are disjoint
parts of `A + {0, b, m}`. -/
lemma volume_add_volume_sdiff_add_volume_sdiff_periodization_le {A : Set ℝ}
    (hA : MeasurableSet A) (m b : ℝ) :
    volume A + volume ((A + {m}) \ A) + volume ((A + {b}) \ periodization A m) ≤
      volume (A + {0, b, m}) := by
  have hAc (c : ℝ) : MeasurableSet (A + {c}) := by
    rw [add_singleton, image_add_right]
    exact measurable_add_const _ hA
  rw [← measure_union disjoint_sdiff_right ((hAc m).diff hA), union_sdiff_self,
    ← measure_union (disjoint_sdiff_right.mono_left (union_subset (subset_periodization A m)
      (add_singleton_subset_periodization A m))) ((hAc b).diff (hA.periodization m))]
  apply measure_mono
  intro x hx
  simp only [mem_union, mem_sdiff, mem_add, mem_insert_iff, mem_singleton_iff] at hx ⊢
  grind

end LargeSumsetsFromSmallSubsets
