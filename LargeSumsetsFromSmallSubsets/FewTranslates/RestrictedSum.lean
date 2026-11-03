/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Lift
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Restricted sums from few summands

The counting steps of the proof of Theorem 9 of Bollobás, Leader and Tiba. If at most `d` partners
`b ∈ F a` are forbidden for each `a ∈ A`, then the sums `a + b` with `a ∈ D ⊆ A`, `b ∈ A` and
`b ∉ F a` miss at most `#D * d` points of `A + D`. A nonempty set of integers `V` has
`2 * #V - 1` sums with its least and greatest elements. If `A ⊆ ZMod p` has two points and lies
in a progression of `L` terms with `2 * L ≤ p + 1`, then there is no wraparound, and the two ends
of `A` give `2 * #A - 1` sums.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.card_add_sub_card_mul_le_card_restricted_sumset`:
  the count of lost sums.
* `LargeSumsetsFromSmallSubsets.FewTranslates.two_mul_card_sub_one_le_card_add_min'_max'`: the
  sums with the two ends of a set of integers.
* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_two_mul_card_sub_one_le_card_add`:
  two points of a set in a short progression give `2 * #A - 1` sums.
-/

@[expose] public section

open Finset
open scoped Pointwise
open LargeSumsetsFromSmallSubsets.NearCauchyDavenport

namespace LargeSumsetsFromSmallSubsets.FewTranslates

/-- If at most `d` partners are forbidden for each `a ∈ A`, then for `D ⊆ A` the restricted sumset
of `A` misses at most `#D * d` points of `A + D`. -/
lemma card_add_sub_card_mul_le_card_restricted_sumset {G : Type*} [AddCommMonoid G]
    [DecidableEq G] {A D : Finset G} (hD : D ⊆ A) {F : G → Finset G} {d : ℕ}
    (hF : ∀ a ∈ A, #(F a) ≤ d) :
    #(A + D) - #D * d ≤ #(((A ×ˢ A).filter fun (a, b) ↦ b ∉ F a).image fun (a, b) ↦ a + b) := by
  rw [tsub_le_iff_right]
  have : A + D ⊆ (((A ×ˢ A).filter fun (a, b) ↦ b ∉ F a).image fun (a, b) ↦ a + b) ∪
      D.biUnion fun a ↦ (F a).image (a + ·) := by
    intro x hx
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_add.1 hx
    by_cases hab : b ∈ F a
    · exact mem_union_right _ (mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨b, hab, add_comm a b⟩⟩)
    · exact mem_union_left _ (mem_image.2 ⟨(a, b), by simp [hD ha, hb, hab], add_comm a b⟩)
  grw [card_le_card this, card_union_le, card_biUnion_le_card_mul D _ d]
  intro a ha
  exact card_image_le.trans (hF a (hD ha))

/-- A nonempty set of integers `V` and its least and greatest elements give `2 * #V - 1` sums. -/
lemma two_mul_card_sub_one_le_card_add_min'_max' {V : Finset ℤ} (hV : V.Nonempty) :
    2 * #V - 1 ≤ #(V + {V.min' hV, V.max' hV}) := by
  have hI : (V + {V.min' hV}) ∩ (V + {V.max' hV}) ⊆ {V.max' hV + V.min' hV} := by
    intro x hx
    obtain ⟨⟨a, ha, rfl⟩, b, hb, h⟩ := by simpa [mem_add] using hx
    grind [V.min'_le b hb, V.le_max' a ha]
  have := card_union_add_card_inter (V + {V.min' hV}) (V + {V.max' hV})
  rw [insert_eq, add_union]
  grind [card_add_singleton, card_le_card hI, card_singleton]

variable {p : ℕ} [Fact p.Prime]

/-- If `A ⊆ ZMod p` has two points and lies in a progression of `L` terms with `2 * L ≤ p + 1`,
then two points `D ⊆ A` have `2 * #A - 1 ≤ #(A + D)`. -/
lemma exists_subset_two_mul_card_sub_one_le_card_add {A : Finset (ZMod p)} {b e : ZMod p}
    {L : ℕ} (hA : 2 ≤ #A) (hAL : A ⊆ arithProg b e L) (hL : 2 * L ≤ p + 1) :
    ∃ D ⊆ A, #D ≤ 2 ∧ 2 * #A - 1 ≤ #(A + D) := by
  have he : e ≠ 0 := by
    rintro rfl
    have : A ⊆ {b} := hAL.trans (by intro u; simp [mem_arithProg, eq_comm])
    grind [card_le_card this, card_singleton]
  have := (Fact.out : p.Prime).two_le
  obtain ⟨V, hV, rfl⟩ := exists_subset_Icc_image_eq (c := 0)
    (hAL.trans (by simpa using arithProg_subset_image_Icc b e L))
  rw [card_image_affine b he hV (by omega)] at hA ⊢
  have hV₀ : V.Nonempty := card_pos.1 (by omega)
  have hDV : {V.min' hV₀, V.max' hV₀} ⊆ V := by simp [insert_subset_iff, min'_mem, max'_mem]
  refine ⟨({V.min' hV₀, V.max' hV₀} : Finset ℤ).image fun z : ℤ ↦ b + (z : ZMod p) * e,
    image_subset_image hDV, card_image_le.trans card_le_two, ?_⟩
  rw [card_image_add_image b b he hV (hDV.trans hV) (by omega)]
  exact two_mul_card_sub_one_le_card_add_min'_max' hV₀

end LargeSumsetsFromSmallSubsets.FewTranslates
