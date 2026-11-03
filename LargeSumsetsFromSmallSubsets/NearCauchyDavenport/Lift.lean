/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Data.Int.Interval
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IntegerInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Lifting subsets of `ZMod p` to the integers

A set of residues contained in the image of an integer interval `[c, c + N]`, `N < p`, under an
affine map `z ↦ a + z * d` with `d ≠ 0`, is the image of a set of integers in that interval. Sums of
two such sets keep their size when the two interval lengths add up to less than `p`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_subset_Icc_image_eq`: lifting.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.card_image_add_image`: lifting preserves the
  size of sumsets.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

variable {p : ℕ} [Fact p.Prime] {a b d : ZMod p}

omit [Fact p.Prime] in
/-- An integer `e` with `0 < e < p` is nonzero modulo `p`. -/
lemma intCast_ne_zero_of_pos_of_lt {e : ℤ} (h₀ : 0 < e) (h : e < p) : (e : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h₀ hdvd
  omega

lemma affine_injOn (a : ZMod p) (hd : d ≠ 0) (c : ℤ) :
    Set.InjOn (fun z : ℤ ↦ a + (z : ZMod p) * d) (Set.Ico c (c + p)) := by
  intro z hz w hw h
  exact intCast_injOn_Ico p c hz hw (mul_right_cancel₀ hd (add_left_cancel h))

lemma card_image_affine (a : ZMod p) (hd : d ≠ 0) {A : Finset ℤ} {c : ℤ} {N : ℕ}
    (hA : A ⊆ Icc c (c + N)) (hN : N < p) :
    #(A.image fun z : ℤ ↦ a + (z : ZMod p) * d) = #A := by
  refine card_image_of_injOn ((affine_injOn a hd c).mono ?_)
  intro z hz
  have := mem_Icc.1 (hA hz)
  exact ⟨by omega, by omega⟩

lemma image_affine_add (A B : Finset ℤ) (a b d : ZMod p) :
    (A + B).image (fun z : ℤ ↦ a + b + (z : ZMod p) * d) =
      A.image (fun z : ℤ ↦ a + z * d) + B.image (fun z : ℤ ↦ b + z * d) := by
  ext u
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by push_cast; ring⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, by push_cast; ring⟩

/-- Lifting preserves the size of sumsets when the two interval lengths add up to less than `p`. -/
lemma card_image_add_image (a b : ZMod p) (hd : d ≠ 0) {A B : Finset ℤ} {c₁ c₂ : ℤ}
    {N₁ N₂ : ℕ} (hA : A ⊆ Icc c₁ (c₁ + N₁)) (hB : B ⊆ Icc c₂ (c₂ + N₂)) (h : N₁ + N₂ < p) :
    #(A.image (fun z : ℤ ↦ a + (z : ZMod p) * d) + B.image (fun z : ℤ ↦ b + (z : ZMod p) * d)) =
      #(A + B) := by
  rw [← image_affine_add]
  refine card_image_affine (a + b) hd (c := c₁ + c₂) (N := N₁ + N₂) ?_ h
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
  have := mem_Icc.1 (hA hx)
  have := mem_Icc.1 (hB hy)
  exact mem_Icc.2 ⟨by omega, by push_cast; omega⟩

omit [Fact p.Prime] in
/-- **Lifting.** A set of residues in the image of `[c, c + N]` under `z ↦ a + z * d` is the image
of a set of integers in `[c, c + N]`. -/
lemma exists_subset_Icc_image_eq {U : Finset (ZMod p)} {c : ℤ} {N : ℕ}
    (hU : U ⊆ (Icc c (c + N)).image fun z : ℤ ↦ a + (z : ZMod p) * d) :
    ∃ V ⊆ Icc c (c + N), V.image (fun z : ℤ ↦ a + (z : ZMod p) * d) = U := by
  refine ⟨(Icc c (c + N)).filter fun z ↦ a + (z : ZMod p) * d ∈ U, filter_subset _ _, ?_⟩
  ext u
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    exact hz
  · intro hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hU hu)
    exact ⟨z, ⟨hz, hu⟩, rfl⟩

lemma image_affine_arithProg (a d : ZMod p) (a₀ e : ℤ) (L : ℕ) :
    (arithProg a₀ e L).image (fun z : ℤ ↦ a + (z : ZMod p) * d) =
      arithProg (a + a₀ * d) (e * d) L := by
  simp only [arithProg, image_image, Function.comp_def]
  congr with i
  push_cast
  ring

/-- Every residue is the image of an integer in any interval of `p` consecutive integers. -/
lemma image_affine_Icc_eq_univ (a : ZMod p) (hd : d ≠ 0) (c : ℤ) :
    (Icc c (c + (p - 1 : ℕ))).image (fun z : ℤ ↦ a + (z : ZMod p) * d) = univ := by
  have := (Fact.out : p.Prime).pos
  refine eq_univ_of_card _ ?_
  rw [card_image_affine a hd subset_rfl (by omega), Int.card_Icc, ZMod.card]
  omega

omit [Fact p.Prime] in
lemma add_mul_mem_arithProg_of_le_of_lt (a d : ZMod p) {e z : ℤ} {L : ℕ} (he : e ≤ z)
    (hz : z < e + L) : a + (z : ZMod p) * d ∈ arithProg (a + e * d) d L := by
  refine mem_arithProg.2 ⟨(z - e).toNat, by omega, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
/-- The image of an integer interval of length `L` is a progression of length `L`. -/
lemma image_Icc_eq_arithProg (a d : ZMod p) (t : ℤ) (L : ℕ) :
    (Icc t (t + L - 1)).image (fun z : ℤ ↦ a + (z : ZMod p) * d) = arithProg (a + t * d) d L := by
  ext u
  constructor
  · intro hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    rw [mem_Icc] at hz
    exact add_mul_mem_arithProg_of_le_of_lt a d (by omega) (by omega)
  · intro hu
    obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hu
    exact mem_image.2 ⟨t + i, mem_Icc.2 ⟨by omega, by omega⟩, by push_cast; ring⟩

omit [Fact p.Prime] in
lemma image_Icc_zero_eq_arithProg (a d : ZMod p) (L : ℕ) :
    (Icc 0 (L - 1 : ℤ)).image (fun z : ℤ ↦ a + (z : ZMod p) * d) = arithProg a d L := by
  simpa using image_Icc_eq_arithProg a d 0 L

omit [Fact p.Prime] in
lemma arithProg_subset_image_Icc (a d : ZMod p) (L : ℕ) :
    arithProg a d L ⊆ (Icc 0 ((L - 1 : ℕ) : ℤ)).image fun z : ℤ ↦ a + (z : ZMod p) * d := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hu
  exact mem_image.2 ⟨i, mem_Icc.2 ⟨by positivity, by omega⟩, by simp⟩

omit [Fact p.Prime] in
/-- If `X` lies in an integer progression of difference `e > 0` whose endpoints are in `X`, and
`X ⊆ [c, c + N]` with `N < p`, then `e` is nonzero modulo `p`, provided `X` has two elements. -/
lemma intCast_ne_zero_of_arithProg {X : Finset ℤ} {a₀ e : ℤ} {L : ℕ} {c : ℤ} {N : ℕ}
    (hX : X ⊆ Icc c (c + N)) (hN : N < p) (h2 : 2 ≤ #X) (he : 0 < e) (ha : a₀ ∈ X)
    (hb : a₀ + (L - 1 : ℕ) * e ∈ X) (hXL : X ⊆ arithProg a₀ e L) : (e : ZMod p) ≠ 0 := by
  have hL : 2 ≤ L := (h2.trans (card_le_card hXL)).trans (card_arithProg_le _ _ _)
  have h₁ := mem_Icc.1 (hX ha)
  have h₂ := mem_Icc.1 (hX hb)
  refine intCast_ne_zero_of_pos_of_lt he ?_
  have : e ≤ ((L - 1 : ℕ) : ℤ) * e :=
    le_mul_of_one_le_left he.le (by exact_mod_cast (by omega : 1 ≤ L - 1))
  omega

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
