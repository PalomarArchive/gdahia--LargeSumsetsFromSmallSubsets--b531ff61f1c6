/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import LargeSumsetsFromSmallSubsets.Continuous.Periodization
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Three translates in `ℝ`

Corollary 10 of Bollobás, Leader and Tiba, *Large sumsets from small subsets*. Let `A, B ⊆ ℝ` be
compact and nonempty with `volume B ≤ volume A`. Then
`volume A + volume B ≤ volume (A + {b₁, b₂, b₃})` for some `b₁, b₂, b₃ ∈ B`. This holds more
generally for `A` bounded and measurable.

After a translation, `B ⊆ Icc 0 m` with `0, m ∈ B`. The translates `A`, `A + {m}` and `A + {b}`
cover the periodization of `A` in `Ioc 0 m` and, on average over `b ∈ B`, enough outside it
(see `LargeSumsetsFromSmallSubsets.Continuous.Periodization`). So some `b ∈ B` is at least the
average.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_le_volume_add_three_of_volume_le`: Corollary 10.
* `LargeSumsetsFromSmallSubsets.exists_le_volume_add_three_of_isBounded`: the same for `A` bounded
  and measurable.
-/

@[expose] public section

open MeasureTheory Set Bornology
open scoped ENNReal Pointwise

namespace LargeSumsetsFromSmallSubsets

/-- If `B ⊆ Icc 0 m` has positive measure at most `volume A`, then
`volume A + volume B ≤ volume (A + {0, b, m})` for some `b ∈ B`. -/
private lemma exists_le_volume_add_zero_insert_of_subset_Icc {A B : Set ℝ} {m : ℝ}
    (hA : MeasurableSet A) (hAb : IsBounded A) (hB : MeasurableSet B) (hBm : B ⊆ Icc 0 m)
    (hB0 : volume B ≠ 0) (hBA : volume B ≤ volume A) :
    ∃ b ∈ B, volume A + volume B ≤ volume (A + {0, b, m}) := by
  have hm : 0 < m := by
    by_contra! h
    exact hB0 (measure_mono_null hBm (by simp [Real.volume_Icc, h]))
  have hBt : volume B ≠ ∞ := ((measure_mono hBm).trans_lt measure_Icc_lt_top).ne
  have hint : ∫⁻ b in B, volume ((A + {b}) \ periodization A m) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun b ↦ measure_mono sdiff_subset)
    simpa [add_singleton, image_add_right] using ENNReal.mul_ne_top hAb.measure_lt_top.ne hBt
  obtain ⟨b, hbB, hb⟩ := exists_setLAverage_le hB0 hB.nullMeasurableSet hint
  refine ⟨b, hbB, ?_⟩
  grw [← volume_add_volume_sdiff_add_volume_sdiff_periodization_le hA m b, ← hb, setLAverage_eq,
    ← volume_periodization_inter_Ioc_le hAb hm,
    ← volume_sub_mul_le_setLIntegral_volume_sdiff_periodization hA hB hm hBm, add_assoc]
  gcongr
  grw [← hBA, ENNReal.mul_div_cancel_right hB0 hBt]
  exact le_add_tsub

private lemma volume_add_add_singleton (A C : Set ℝ) (c : ℝ) :
    volume (A + (C + {c})) = volume (A + C) := by
  rw [← add_assoc, add_singleton, image_add_right, measure_preimage_add_right]

/-- Corollary 10 of Bollobás, Leader and Tiba for a set `A` which is only bounded and measurable,
and possibly empty. If `B ⊆ ℝ` is compact and nonempty and `volume B ≤ volume A`, then
`volume A + volume B ≤ volume (A + {b₁, b₂, b₃})` for some `b₁, b₂, b₃ ∈ B`. -/
lemma exists_le_volume_add_three_of_isBounded {A B : Set ℝ} (hA : MeasurableSet A)
    (hAb : IsBounded A) (hB : IsCompact B) (hBne : B.Nonempty) (hBA : volume B ≤ volume A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, volume A + volume B ≤ volume (A + {b₁, b₂, b₃}) := by
  have hlo := hB.sInf_mem hBne
  rcases eq_or_ne (volume B) 0 with h0 | h0
  · refine ⟨_, hlo, _, hlo, _, hlo, ?_⟩
    simp [h0, add_singleton, image_add_right]
  have hBm : (· + sInf B) ⁻¹' B ⊆ Icc 0 (sSup B - sInf B) := by
    intro x hx
    exact ⟨by linarith [csInf_le hB.bddBelow hx], by linarith [le_csSup hB.bddAbove hx]⟩
  obtain ⟨b, hb, hle⟩ := exists_le_volume_add_zero_insert_of_subset_Icc hA hAb
    (hB.measurableSet.preimage (measurable_add_const _)) hBm
    (by rwa [measure_preimage_add_right]) (by rwa [measure_preimage_add_right])
  refine ⟨_, hlo, _, hb, _, hB.sSup_mem hBne, ?_⟩
  rwa [measure_preimage_add_right, ← volume_add_add_singleton A _ (sInf B),
    (by simp [add_singleton, image_insert_eq] :
      ({0, b, sSup B - sInf B} + {sInf B} : Set ℝ) = {sInf B, b + sInf B, sSup B})] at hle

/-- **Corollary 10** of Bollobás, Leader and Tiba. If `A, B ⊆ ℝ` are compact and nonempty and
`volume B ≤ volume A`, then `volume A + volume B ≤ volume (A + {b₁, b₂, b₃})` for some
`b₁, b₂, b₃ ∈ B`. -/
theorem exists_le_volume_add_three_of_volume_le {A B : Set ℝ} (hA : IsCompact A)
    (_hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) (hBA : volume B ≤ volume A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, volume A + volume B ≤ volume (A + {b₁, b₂, b₃}) :=
  exists_le_volume_add_three_of_isBounded hA.measurableSet hA.isBounded hB hBne hBA

end LargeSumsetsFromSmallSubsets
