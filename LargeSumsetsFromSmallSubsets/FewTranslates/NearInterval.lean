/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
import LargeSumsetsFromSmallSubsets.FewTranslates.Exterior
import LargeSumsetsFromSmallSubsets.FewTranslates.ThreeBlocks
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Lift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Rify

/-!
# Sums with sets of residues close to progressions

Let `I` and `J` be progressions of a common difference `d ≠ 0` in `ZMod p`, of lengths `i` and `j`
with `i + j ≤ p`, let `A ⊆ ZMod p`, and let `B` contain both ends of `J`. If `A` is close to `I`
and `B` is close to `J`, then a bounded number of points `F ⊆ B` give `#(A + F) ≥ #A + j - 1`.
This is the version of Theorem 31 of Bollobás, Leader and Tiba used for their Theorem 27.

The proof lifts `A ∩ I`, `A \ I` and `B` to the integers. The sums of `A ∩ I` lie in `I + J`, where
the lemma on sets of integers close to intervals applies, and the sums of `A \ I` counted by the
lemma on exterior sums lie outside `I + J`.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_add_le_card_add_of_affine`:
  sets close to progressions.
* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_add_le_card_add_of_eq_affine`:
  progressions.
-/

@[expose] public section

open Finset
open scoped Pointwise
open LargeSumsetsFromSmallSubsets.NearCauchyDavenport

namespace LargeSumsetsFromSmallSubsets.FewTranslates

variable {p : ℕ} [Fact p.Prime] {d : ZMod p}

private lemma affine_injOn_of_subset_Icc (a : ZMod p) (hd : d ≠ 0) {X : Finset ℤ}
    (hX : X ⊆ Icc 0 (p - 1 : ℤ)) : Set.InjOn (fun z : ℤ ↦ a + z * d) X := by
  refine (affine_injOn a hd 0).mono ?_
  intro z hz
  grind [mem_Icc.1 (hX hz)]

/-- The integers of an interval whose images lie outside `U` correspond to the points of the image
of the interval outside `U`. -/
private lemma card_Icc_sdiff_filter (a : ZMod p) (hd : d ≠ 0) (U : Finset (ZMod p)) {x y : ℤ}
    (hx : 0 ≤ x) (hy : y ≤ p - 1) :
    #(Icc x y \ (Icc x y).filter fun z : ℤ ↦ a + z * d ∈ U) =
      #((Icc x y).image (fun z : ℤ ↦ a + z * d) \ U) := by
  rw [sdiff_eq_filter ((Icc x y).image _), filter_image, card_image_of_injOn
    (affine_injOn_of_subset_Icc a hd ((filter_subset _ _).trans (Icc_subset_Icc hx hy))),
    filter_not]

/-- The integers of `[0, i - 1]` whose images lie in `A` correspond to `A ∩ I`. -/
private lemma card_filter_Icc_mem (a : ZMod p) (hd : d ≠ 0) (A : Finset (ZMod p)) {i : ℕ}
    (hi : i ≤ p) : #((Icc 0 (i - 1 : ℤ)).filter fun z : ℤ ↦ a + z * d ∈ A) =
      #(A ∩ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) := by
  rw [← card_image_of_injOn (affine_injOn_of_subset_Icc a hd ((filter_subset _ _).trans
    (Icc_subset_Icc le_rfl (by grind))))]
  congr 1
  ext u
  simp only [mem_image, mem_filter, mem_inter]
  constructor
  · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
    exact ⟨hzA, z, hz, rfl⟩
  · rintro ⟨huA, z, hz, rfl⟩
    exact ⟨z, ⟨hz, huA⟩, rfl⟩

/-- The integers of `[i, p - 1]` whose images lie in `A` correspond to `A \ I`. -/
private lemma card_filter_Icc_mem_eq_card_sdiff (a : ZMod p) (hd : d ≠ 0) (A : Finset (ZMod p))
    (i : ℕ) :
    #((Icc (i : ℤ) (p - 1)).filter fun z : ℤ ↦ a + z * d ∈ A) =
      #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← card_image_of_injOn (affine_injOn_of_subset_Icc a hd ((filter_subset _ _).trans
    (Icc_subset_Icc (by positivity) le_rfl)))]
  congr 1
  ext u
  simp only [mem_image, mem_filter, mem_sdiff, mem_Icc, not_exists, not_and]
  constructor
  · rintro ⟨z, ⟨⟨hzi, hzp⟩, hzA⟩, rfl⟩
    refine ⟨hzA, ?_⟩
    rintro w ⟨hw₀, hwi⟩ h
    have := affine_injOn_of_subset_Icc a hd (X := {z, w}) (by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact mem_Icc.2 ⟨by grind, hzp⟩
      · rw [mem_singleton.1 hv]
        exact mem_Icc.2 ⟨hw₀, by grind⟩) (by simp) (by simp) h.symm
    grind
  · rintro ⟨huA, hu⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 ((image_affine_Icc_eq_univ a hd 0).symm ▸ mem_univ u :
      u ∈ (Icc 0 (0 + (p - 1 : ℕ) : ℤ)).image fun z : ℤ ↦ a + z * d)
    obtain ⟨hz₀, hzp⟩ := mem_Icc.1 hz
    refine ⟨z, ⟨⟨?_, by grind⟩, huA⟩, rfl⟩
    by_contra! hzi
    exact hu z ⟨hz₀, by grind⟩ rfl

/-- Gluing: the sums of the lift of `A ∩ I` lie in the lift of `I + J`, and the counted sums of
the lift of `A \ I` lie beyond it, so their images are disjoint subsets of `A + F`. -/
private lemma card_add_add_card_inter_le (a b : ZMod p) (hd : d ≠ 0) (A : Finset (ZMod p)) {i j : ℕ}
    (hj : 0 < j) (hij : i + j ≤ p) {F₁ F₂ : Finset ℤ} (hF₁ : F₁ ⊆ Icc 0 (j - 1 : ℤ)) :
    #((Icc 0 (i - 1 : ℤ)).filter (fun z : ℤ ↦ a + z * d ∈ A) + F₁) +
      #(((Icc (i : ℤ) (p - 1)).filter (fun z : ℤ ↦ a + z * d ∈ A) + F₂) ∩
        Icc (i + j - 1 : ℤ) (p - 1)) ≤ #(A + (F₁ ∪ F₂).image fun z : ℤ ↦ b + z * d) := by
  set X := (Icc 0 (i - 1 : ℤ)).filter (fun z : ℤ ↦ a + z * d ∈ A) + F₁
  set Y := ((Icc (i : ℤ) (p - 1)).filter (fun z : ℤ ↦ a + z * d ∈ A) + F₂) ∩
    Icc (i + j - 1 : ℤ) (p - 1)
  have hXI : X ⊆ Icc 0 (i + j - 2 : ℤ) := by
    intro s hs
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.1 hs
    obtain ⟨hz, -⟩ := mem_filter.1 hz
    grind [mem_Icc.1 hz, mem_Icc.1 (hF₁ hw)]
  have hXY : X ∪ Y ⊆ Icc 0 (p - 1 : ℤ) :=
    union_subset (hXI.trans (Icc_subset_Icc le_rfl (by grind)))
      (inter_subset_right.trans (Icc_subset_Icc (by grind) le_rfl))
  have hdisj : Disjoint X Y := by
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨-, hs'⟩ := mem_inter.1 hs'
    grind [mem_Icc.1 (hXI hs)]
  rw [← card_union_of_disjoint hdisj,
    ← card_image_of_injOn (affine_injOn_of_subset_Icc (a + b) hd hXY)]
  refine card_le_card ?_
  intro u hu
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hu
  rcases mem_union.1 hs with hs | hs
  · obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.1 hs
    obtain ⟨-, hz⟩ := mem_filter.1 hz
    exact mem_add.2 ⟨_, hz, _, mem_image_of_mem _ (mem_union_left _ hw), by push_cast; ring⟩
  · obtain ⟨hs, -⟩ := mem_inter.1 hs
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.1 hs
    obtain ⟨-, hz⟩ := mem_filter.1 hz
    exact mem_add.2 ⟨_, hz, _, mem_image_of_mem _ (mem_union_right _ hw), by push_cast; ring⟩

/-- The size of `A` is the size of the lift of `A ∩ I` plus the size of the lift of `A \ I`. -/
private lemma card_eq_card_filter_add_card_filter (a : ZMod p) (hd : d ≠ 0) (A : Finset (ZMod p))
    {i : ℕ} (hi : i ≤ p) : #A = #((Icc 0 (i - 1 : ℤ)).filter fun z : ℤ ↦ a + z * d ∈ A) +
      #((Icc (i : ℤ) (p - 1)).filter fun z : ℤ ↦ a + z * d ∈ A) := by
  rw [card_filter_Icc_mem a hd A hi, card_filter_Icc_mem_eq_card_sdiff a hd A i,
    card_inter_add_card_sdiff]

/-- Sets close to progressions. Let `I` and `J` be the progressions `a + z * d`, `0 ≤ z < i`,
and `b + z * d`, `0 ≤ z < j`, with `d ≠ 0`. Let `B` contain `b` and `b + (j - 1) * d`. Suppose that
`14 * d₁ ≤ i`, `4 * d₁ < j`, `2 * (#(I \ A) + #(J \ B)) ≤ d₁`, `2 * d₂ ≤ j`, `i + j + 4 * d₂ ≤ p`
and `5 * #(A \ I) + #(J \ B) ≤ d₂`. Then some `F ⊆ B` with
`#F ≤ (j / d₁) ^ 2 + 2 * (j / d₂) + 10` has `#A + j ≤ #(A + F) + 1`. -/
lemma exists_subset_card_le_add_le_card_add_of_affine {A B : Finset (ZMod p)} {a b : ZMod p}
    (hd : d ≠ 0) {i j d₁ d₂ : ℕ} (hb : b ∈ B) (hb' : b + (j - 1 : ℤ) * d ∈ B) (hd₁ : d₁ ≠ 0)
    (hi₁ : 14 * d₁ ≤ i) (hj₁ : 4 * d₁ < j)
    (hh₁ : 2 * (#((Icc 0 (i - 1 : ℤ)).image (fun z : ℤ ↦ a + z * d) \ A) +
      #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B)) ≤ d₁)
    (hd₂ : d₂ ≠ 0) (hj₂ : 2 * d₂ ≤ j) (hp : i + j + 4 * d₂ ≤ p)
    (hh₂ : 5 * #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) +
      #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B) ≤ d₂) :
    ∃ F ⊆ B, #F ≤ (j / d₁) ^ 2 + 2 * (j / d₂) + 10 ∧ #A + j ≤ #(A + F) + 1 := by
  set B' := (Icc 0 (j - 1 : ℤ)).filter fun z : ℤ ↦ b + z * d ∈ B
  have h0 : 0 ∈ B' := mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl, by grind⟩, by simpa using hb⟩
  have hj1 : (j - 1 : ℤ) ∈ B' := mem_filter.2 ⟨mem_Icc.2 ⟨by grind, le_rfl⟩, hb'⟩
  have hJ := card_Icc_sdiff_filter b hd B (x := 0) (y := j - 1) le_rfl (by grind)
  obtain ⟨F₁, hF₁, hF₁c, hF₁A⟩ := exists_subset_card_le_add_le_card_add
    (A := (Icc 0 (i - 1 : ℤ)).filter fun z : ℤ ↦ a + z * d ∈ A) (B := B') hd₁ hi₁ hj₁
    (filter_subset _ _) h0 hj1 (by
      rwa [card_Icc_sdiff_filter a hd A le_rfl (by grind), hJ])
  obtain ⟨F₂, hF₂, hF₂c, hF₂A⟩ := exists_subset_card_le_card_inter_Icc
    (E := (Icc (i : ℤ) (p - 1)).filter fun z : ℤ ↦ a + z * d ∈ A) (B := B') hd₂ (filter_subset _ _)
    h0 hj1 hj₂ hp (by rwa [card_filter_Icc_mem_eq_card_sdiff a hd A i, hJ])
  refine ⟨(F₁ ∪ F₂).image fun z : ℤ ↦ b + z * d, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    obtain ⟨-, hz⟩ := mem_filter.1 (union_subset hF₁ hF₂ hz)
    exact hz
  · grw [card_image_le, card_union_le, hF₁c, hF₂c]
    grind
  · have := card_add_add_card_inter_le a b hd A (by grind) (by grind : i + j ≤ p) (F₂ := F₂)
      (hF₁.trans (filter_subset _ _))
    rw [card_eq_card_filter_add_card_filter a hd A (by grind : i ≤ p)]
    grind

/-- Progressions: if `A` and `B` are the progressions `a + z * d`, `0 ≤ z < i`, and
`b + z * d`, `0 ≤ z < j`, with `d ≠ 0`, `i, j > 0` and `i + j ≤ p`, then some `F ⊆ B` with
`#F ≤ j / i + 2` has `#A + j ≤ #(A + F) + 1`. -/
lemma exists_subset_card_le_add_le_card_add_of_eq_affine {A B : Finset (ZMod p)} {a b : ZMod p}
    (hd : d ≠ 0) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hij : i + j ≤ p)
    (hA : A = (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d)
    (hB : B = (Icc 0 (j - 1 : ℤ)).image fun z : ℤ ↦ b + z * d) :
    ∃ F ⊆ B, #F ≤ j / i + 2 ∧ #A + j ≤ #(A + F) + 1 := by
  have hA' : (Icc 0 (i - 1 : ℤ)).filter (fun z : ℤ ↦ a + z * d ∈ A) = Icc 0 (i - 1 : ℤ) :=
    filter_true_of_mem fun z hz ↦ hA ▸ mem_image_of_mem _ hz
  have hB' : (Icc 0 (j - 1 : ℤ)).filter (fun z : ℤ ↦ b + z * d ∈ B) = Icc 0 (j - 1 : ℤ) :=
    filter_true_of_mem fun z hz ↦ hB ▸ mem_image_of_mem _ hz
  obtain ⟨F₁, hF₁, hF₁c, hF₁A⟩ := exists_subset_card_le_add_le_card_add_of_Icc hi hj hA' hB'
  refine ⟨F₁.image fun z : ℤ ↦ b + z * d, ?_, card_image_le.trans hF₁c, ?_⟩
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
    obtain ⟨-, hz⟩ := mem_filter.1 (hF₁ hz)
    exact hz
  · have hE : #((Icc (i : ℤ) (p - 1)).filter fun z : ℤ ↦ a + z * d ∈ A) = 0 := by
      rw [card_filter_Icc_mem_eq_card_sdiff a hd A i, hA]
      simp
    have := card_add_add_card_inter_le a b hd A hj hij (F₂ := ∅)
      (hF₁.trans (by rw [hB']))
    rw [union_empty] at this
    rw [card_eq_card_filter_add_card_filter a hd A (by grind : i ≤ p)]
    grind

/-- Counting blocks: if `a * j ≤ C * d` with `a > 0`, then at most `⌈C / a⌉₊` blocks of length
`d` fit in `j`. -/
private lemma div_le_ceil_div_of_mul_le {a C : ℝ} (ha : 0 < a) {j d : ℕ} (h : a * j ≤ C * d) :
    j / d ≤ ⌈C / a⌉₊ := by
  have hC : C ≤ a * ⌈C / a⌉₊ := (div_le_iff₀' ha).1 (Nat.le_ceil _)
  have : a * j ≤ a * (d * ⌈C / a⌉₊) := by
    linarith [mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) d)]
  exact Nat.div_le_of_le_mul (by exact_mod_cast le_of_mul_le_mul_left this ha)

/-- The case of `exists_subset_card_le_add_le_card_add_of_card_sdiff_le` with at least one hole.
Then `1 ≤ 7 * δ * m`, so `m` is large. -/
private lemma exists_subset_card_le_add_le_card_add_of_ne_zero {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ₁ : β < 1) (hδβ : δ ≤ β / 400) {A B : Finset (ZMod p)} {a b : ZMod p} (hd : d ≠ 0)
    {i j m : ℕ} (hmA : m ≤ #A) (hmB : m ≤ #B) (hαj : α * j ≤ 2 * m) (h2mp : 2 * m ≤ p)
    (hp : #A + #B ≤ (1 - β) * p) (hb : b ∈ B) (hb' : b + (j - 1 : ℤ) * d ∈ B) (hBj : #B ≤ j)
    (hIA : #((Icc 0 (i - 1 : ℤ)).image (fun z : ℤ ↦ a + z * d) \ A) ≤ δ * m)
    (hAI : #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) ≤ δ * m)
    (hJB : #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B) ≤ 5 * δ * m)
    (hAi : #A ≤ #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) + i)
    (hi : i ≤ #A + δ * m) (hj : j ≤ #B + 5 * δ * m)
    (h0 : #((Icc 0 (i - 1 : ℤ)).image (fun z : ℤ ↦ a + z * d) \ A) +
      #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) +
      #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B) ≠ 0) :
    ∃ F ⊆ B, #F ≤ ⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 10 ∧ #A + j ≤ #(A + F) + 1 := by
  set I := (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d
  set J := (Icc 0 (j - 1 : ℤ)).image fun z : ℤ ↦ b + z * d
  have h1 : 1 ≤ #(I \ A) + #(A \ I) + #(J \ B) := Nat.one_le_iff_ne_zero.2 h0
  rify at hmA hmB hBj hAi h2mp h1
  have hδm := mul_le_mul_of_nonneg_right hδβ (Nat.cast_nonneg (α := ℝ) m)
  have hβm := mul_le_mul_of_nonneg_right hβ₁.le (Nat.cast_nonneg (α := ℝ) m)
  have hm : 16 ≤ m := by exact_mod_cast (by linarith : (16 : ℝ) ≤ m)
  have hd₁ : (m : ℝ) < 16 * (m / 16 : ℕ) + 16 := by
    exact_mod_cast (by grind : m < 16 * (m / 16) + 16)
  have hd₁' : 16 * ((m / 16 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by grind : 16 * (m / 16) ≤ m)
  have hm16 : (1 : ℝ) ≤ (m / 16 : ℕ) := by exact_mod_cast (by grind : 1 ≤ m / 16)
  have hd₂ : (⌊β * m / 8⌋₊ : ℝ) ≤ β * m / 8 := Nat.floor_le (by positivity)
  have hd₂' := Nat.lt_floor_add_one (β * m / 8)
  obtain ⟨F, hF, hFc, hFA⟩ := exists_subset_card_le_add_le_card_add_of_affine hd hb hb'
    (d₁ := m / 16) (d₂ := ⌊β * m / 8⌋₊)
    (by grind) (by exact_mod_cast (by linarith : (14 * (m / 16 : ℕ) : ℝ) ≤ i))
    (by exact_mod_cast (by linarith : (4 * (m / 16 : ℕ) : ℝ) < j))
    (by exact_mod_cast (by linarith : (2 * (#(I \ A) + #(J \ B)) : ℝ) ≤ (m / 16 : ℕ)))
    (Nat.pos_iff_ne_zero.1 (by exact_mod_cast (by linarith : (0 : ℝ) < ⌊β * m / 8⌋₊)))
    (by exact_mod_cast (by linarith : (2 * ⌊β * m / 8⌋₊ : ℝ) ≤ j))
    (by exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left h2mp hβ.le] :
      (i + j + 4 * ⌊β * m / 8⌋₊ : ℝ) ≤ p))
    (by exact_mod_cast (by linarith : (5 * #(A \ I) + #(J \ B) : ℝ) ≤ ⌊β * m / 8⌋₊))
  refine ⟨F, hF, ?_, hFA⟩
  have h₁ := div_le_ceil_div_of_mul_le hα (C := 64) (j := j) (d := m / 16) (by linarith)
  have h₂ := div_le_ceil_div_of_mul_le (mul_pos hα hβ) (C := 32) (j := j) (d := ⌊β * m / 8⌋₊)
    (by linarith [mul_le_mul_of_nonneg_left hαj hβ.le])
  linarith [Nat.pow_le_pow_left h₁ 2]

/-- The case of `exists_subset_card_le_add_le_card_add_of_card_sdiff_le` without holes: `A` and
`B` are the progressions, and `exists_subset_card_le_add_le_card_add_of_eq_affine` applies. -/
private lemma exists_subset_card_le_add_le_card_add_of_eq_zero {α β : ℝ} (hα : 0 < α)
    {A B : Finset (ZMod p)} {a b : ZMod p} (hd : d ≠ 0) {i j m : ℕ} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hmA : m ≤ #A) (hαj : α * j ≤ 2 * m) (hij : i + j ≤ p)
    (hBJ : B ⊆ (Icc 0 (j - 1 : ℤ)).image fun z : ℤ ↦ b + z * d) (hBj : #B ≤ j)
    (hAi : #A ≤ #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) + i)
    (h0 : #((Icc 0 (i - 1 : ℤ)).image (fun z : ℤ ↦ a + z * d) \ A) +
      #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) +
      #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B) = 0) :
    ∃ F ⊆ B, #F ≤ ⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 10 ∧ #A + j ≤ #(A + F) + 1 := by
  obtain ⟨F, hF, hFc, hFA⟩ := exists_subset_card_le_add_le_card_add_of_eq_affine hd
    (A := A) (B := B) (a := a) (b := b) (i := i) (j := j) (by grind) (by grind) hij
    (Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by grind)))
      (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by grind))))
    (Subset.antisymm hBJ (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by grind))))
  refine ⟨F, hF, hFc.trans ?_, hFA⟩
  have hmi : (m : ℝ) ≤ i := by exact_mod_cast (by grind : m ≤ i)
  linarith [div_le_ceil_div_of_mul_le hα (C := 64) (j := j) (d := i) (by linarith),
    Nat.le_self_pow two_ne_zero ⌈64 / α⌉₊]

omit [Fact p.Prime] in
/-- The progressions fit. Let `#A + #B ≤ (1 - β) * p` with `β > 0`, `α * #B ≤ m` with `α > 0`,
where `m = min #A #B`, and let `0 ≤ δ * m` with `δ ≤ β / 400`. If `i ≤ #A + δ * m` and
`j ≤ #B + 5 * δ * m`, then `β < 1`, `α * j ≤ 2 * m`, `2 * m ≤ p` and `i + j ≤ p`. -/
private lemma lt_one_and_mul_le_and_add_le {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hδβ : δ ≤ β / 400) {A B : Finset (ZMod p)} {i j : ℕ} (hB : 2 ≤ #B)
    (hαB : α * #B ≤ min #A #B) (hp : #A + #B ≤ (1 - β) * p) (hδm0 : 0 ≤ δ * min #A #B)
    (hi : i ≤ #A + δ * min #A #B) (hj : j ≤ #B + 5 * δ * min #A #B) :
    β < 1 ∧ α * j ≤ 2 * min #A #B ∧ 2 * min #A #B ≤ p ∧ i + j ≤ p := by
  set m := min #A #B
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hβ₁ : β < 1 := by
    by_contra! hb
    linarith [mul_nonneg (sub_nonneg.2 hb) (Nat.cast_nonneg (α := ℝ) p)]
  have hα₁ : α ≤ 1 := by
    by_contra! hα₁
    linarith [mul_lt_mul_of_pos_right hα₁ (by linarith : (0 : ℝ) < #B)]
  have hδm := mul_le_mul_of_nonneg_right hδβ (Nat.cast_nonneg (α := ℝ) m)
  have hβm := mul_le_mul_of_nonneg_right hβ₁.le (Nat.cast_nonneg (α := ℝ) m)
  have h2mp : (2 * m : ℝ) ≤ p := by linarith [mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) p)]
  refine ⟨hβ₁, by linarith [mul_le_mul_of_nonneg_left hj hα.le,
    mul_le_mul_of_nonneg_right hα₁ hδm0], by exact_mod_cast h2mp, ?_⟩
  exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left h2mp hβ.le] : (i + j : ℝ) ≤ p)

/-- Sharp sampling for sets close to progressions. Let `A, B ⊆ ZMod p` with `2 ≤ #A`, `2 ≤ #B`,
`α * #B ≤ m` and `#A + #B ≤ (1 - β) * p`, where `m = min #A #B`, and let `0 < δ ≤ β / 400`. Let
`P` and `J` be progressions of difference `d ≠ 0` and lengths `i ≤ #A + δ * m` and
`j ≤ #B + 5 * δ * m` such that `B ⊆ J` contains both ends of `J`, `#(P \ A)` and `#(A \ P)` are at
most `δ * m` and `#(J \ B) ≤ 5 * δ * m`. Then some `F ⊆ B` of at most
`⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 10` points has `#A + j ≤ #(A + F) + 1`. -/
lemma exists_subset_card_le_add_le_card_add_of_card_sdiff_le {α β δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hδβ : δ ≤ β / 400) {A B : Finset (ZMod p)} {a b : ZMod p} (hd : d ≠ 0)
    {i j : ℕ} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hαB : α * #B ≤ min #A #B)
    (hp : #A + #B ≤ (1 - β) * p) (hb : b ∈ B) (hb' : b + (j - 1 : ℤ) * d ∈ B)
    (hBJ : B ⊆ arithProg b d j) (hPA : #(arithProg a d i \ A) ≤ δ * min #A #B)
    (hAP : #(A \ arithProg a d i) ≤ δ * min #A #B)
    (hJB : #(arithProg b d j \ B) ≤ 5 * δ * min #A #B) (hi : i ≤ #A + δ * min #A #B)
    (hj : j ≤ #B + 5 * δ * min #A #B) :
    ∃ F ⊆ B, #F ≤ ⌈64 / α⌉₊ ^ 2 + 2 * ⌈32 / (α * β)⌉₊ + 10 ∧ #A + j ≤ #(A + F) + 1 := by
  obtain ⟨hβ₁, hαj, h2mp, hij⟩ :=
    lt_one_and_mul_le_and_add_le hα hβ hδβ hB hαB hp ((Nat.cast_nonneg _).trans hPA) hi hj
  have hBj := (card_le_card hBJ).trans (card_arithProg_le _ _ _)
  have hAi := card_le_card_sdiff_add_card (s := A) (t := arithProg a d i)
  grw [card_arithProg_le] at hAi
  rw [← image_Icc_zero_eq_arithProg a d i] at hPA hAP hAi
  rw [← image_Icc_zero_eq_arithProg b d j] at hBJ hJB
  by_cases h0 : #((Icc 0 (i - 1 : ℤ)).image (fun z : ℤ ↦ a + z * d) \ A) +
      #(A \ (Icc 0 (i - 1 : ℤ)).image fun z : ℤ ↦ a + z * d) +
      #((Icc 0 (j - 1 : ℤ)).image (fun z : ℤ ↦ b + z * d) \ B) = 0
  · exact exists_subset_card_le_add_le_card_add_of_eq_zero (β := β) hα hd hA hB
      (min_le_left _ _) hαj hij hBJ hBj hAi h0
  · exact exists_subset_card_le_add_le_card_add_of_ne_zero hα hβ hβ₁ hδβ hd (min_le_left _ _)
      (min_le_right _ _) hαj h2mp hp hb hb' hBj hPA hAP hJB hAi hi hj h0

end LargeSumsetsFromSmallSubsets.FewTranslates
