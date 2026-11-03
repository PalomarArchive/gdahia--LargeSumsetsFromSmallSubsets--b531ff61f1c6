/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Sums with residue classes

Let `A` be a set of integers, let `I` be an interval of length at least `2 * d`, and let
`B ⊆ [0, k * d]` contain the grid `{0, d, …, k * d}`. If `I \ A` and `[0, k * d] \ B` have at most
`d / 2` points together, then the grid and the points of `B` in `k` residue classes modulo `d`
form a set `F ⊆ B` with `#F ≤ (k + 1) ^ 2` and `#A + k * d ≤ #(A + F)`.

In a residue class modulo `d` met by `A`, the grid alone gives `k` new sums. A residue class `z`
missed by `A` receives at least `k + 1` sums from any class `w` such that `A` has two points in the
class `z - w` and `B` has `k` points in the class `w`. All but `d / 2` classes `w` have this
property, so `k` classes chosen greedily, each serving half of the residues not yet served, serve
all but a `2⁻ᵏ` proportion of the residues missed by `A`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.FewTranslates.residueFiber`: the points of a set of integers in a
  residue class.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_add_mul_le_card_add`: the
  lemma on residue classes.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.FewTranslates

/-- If, for every `z ∈ Z`, at most half of the `w` are related to `z`, then some `w` is related to
at most half of `Z`. -/
lemma exists_two_mul_card_filter_le {ι κ : Type*} [Fintype κ] [Nonempty κ] (Z : Finset ι)
    (r : ι → κ → Prop) [∀ z w, Decidable (r z w)]
    (h : ∀ z ∈ Z, 2 * #{w | r z w} ≤ Fintype.card κ) : ∃ w, 2 * #{z ∈ Z | r z w} ≤ #Z := by
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Z) (t := univ) r
  simp only [bipartiteAbove, bipartiteBelow] at hsum
  obtain ⟨w, -, hw⟩ := exists_le_of_sum_le (univ_nonempty (α := κ))
    (f := fun w ↦ 2 * #{z ∈ Z | r z w}) (g := fun _ ↦ #Z) (by
      rw [← mul_sum, ← hsum, mul_sum, sum_const, card_univ, smul_eq_mul, mul_comm]
      exact (sum_le_sum h).trans (by simp))
  exact ⟨w, hw⟩

/-- **Greedy halving.** If, for every `z ∈ Z`, at most half of the `w` are related to `z`, then
there are `n` elements `w` such that at most `#Z / 2 ^ n` elements of `Z` are related to all of
them. -/
lemma exists_card_le_two_pow_mul_card_filter_le {ι κ : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq κ] (Z : Finset ι) (r : ι → κ → Prop) [∀ z w, Decidable (r z w)]
    (h : ∀ z ∈ Z, 2 * #{w | r z w} ≤ Fintype.card κ) (n : ℕ) :
    ∃ W : Finset κ, #W ≤ n ∧ 2 ^ n * #{z ∈ Z | ∀ w ∈ W, r z w} ≤ #Z := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW, hWZ⟩ := ih
    obtain ⟨w, hw⟩ := exists_two_mul_card_filter_le {z ∈ Z | ∀ w ∈ W, r z w} r (by
      intro z hz
      exact h z (mem_filter.1 hz).1)
    refine ⟨insert w W, (card_insert_le _ _).trans (by omega), ?_⟩
    rw [filter_filter] at hw
    rw [pow_succ, mul_assoc, (by ext; simp [and_comm] :
      {z ∈ Z | ∀ w' ∈ insert w W, r z w'} = {z ∈ Z | (∀ w ∈ W, r z w) ∧ r z w})]
    grw [hw]
    exact hWZ

variable {d : ℕ}

/-- The points of `S` in the residue class `z` modulo `d`. -/
def residueFiber (S : Finset ℤ) (z : ZMod d) : Finset ℤ := S.filter fun v : ℤ ↦ (v : ZMod d) = z

@[simp]
lemma mem_residueFiber {S : Finset ℤ} {z : ZMod d} {v : ℤ} :
    v ∈ residueFiber S z ↔ v ∈ S ∧ (v : ZMod d) = z :=
  mem_filter

lemma residueFiber_subset (S : Finset ℤ) (z : ZMod d) : residueFiber S z ⊆ S :=
  filter_subset _ _

lemma sum_card_residueFiber [NeZero d] (S : Finset ℤ) :
    ∑ z : ZMod d, #(residueFiber S z) = #S :=
  (card_eq_sum_card_fiberwise (f := fun v : ℤ ↦ (v : ZMod d)) (t := univ) fun _ _ ↦
    mem_univ _).symm

/-- A set containing `c, c + d, …, c + (n - 1) * d` has at least `n` points in the residue class
of `c` modulo `d`. -/
lemma le_card_residueFiber (hd : d ≠ 0) {S : Finset ℤ} {c : ℤ} {n : ℕ}
    (hS : ∀ t < n, c + t * d ∈ S) : n ≤ #(residueFiber S (c : ZMod d)) := by
  have hinj : Function.Injective fun t : ℕ ↦ c + t * d := by
    intro s t h
    simpa [hd] using h
  calc n = #((range n).image fun t : ℕ ↦ c + t * d) := by rw [card_image_of_injective _ hinj,
        card_range]
    _ ≤ _ := by
      refine card_le_card ?_
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
      exact mem_residueFiber.2 ⟨hS t (mem_range.1 ht), by simp⟩

/-- An interval of length at least `2 * d` has at least two points in every residue class modulo
`d`. -/
lemma two_le_card_residueFiber_Icc (hd : d ≠ 0) {x y : ℤ} (hxy : x + 2 * d ≤ y + 1)
    (z : ZMod d) : 2 ≤ #(residueFiber (Icc x y) z) := by
  have : NeZero d := ⟨hd⟩
  have h₀ := Int.emod_nonneg ((z.val : ℤ) - x) (by omega : (d : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos ((z.val : ℤ) - x) (by omega : (0 : ℤ) < d)
  have hc : ((x + ((z.val : ℤ) - x) % d : ℤ) : ZMod d) = z := by simp
  rw [← hc]
  refine le_card_residueFiber hd ?_
  intro t ht
  interval_cases t <;> exact mem_Icc.2 ⟨by push_cast; omega, by push_cast; omega⟩

/-- The interval `[0, k * d]` has at least `k` points in every residue class modulo `d`. -/
lemma le_card_residueFiber_Icc (hd : d ≠ 0) (k : ℕ) (w : ZMod d) :
    k ≤ #(residueFiber (Icc 0 (k * d : ℤ)) w) := by
  have : NeZero d := ⟨hd⟩
  have hw := ZMod.val_lt w
  have h := le_card_residueFiber hd (S := Icc 0 (k * d : ℤ)) (c := (w.val : ℤ)) (n := k) (by
    intro t ht
    exact mem_Icc.2 ⟨by positivity, by nlinarith⟩)
  simpa using h

/-- A subset of `[0, k * d]` has at most `k + 1` points in every residue class modulo `d`. -/
lemma card_residueFiber_le (hd : d ≠ 0) {k : ℕ} {B : Finset ℤ}
    (hB : B ⊆ Icc 0 (k * d : ℤ)) (w : ZMod d) : #(residueFiber B w) ≤ k + 1 := by
  have : NeZero d := ⟨hd⟩
  have hdiv : ∀ v ∈ residueFiber B w, v = w.val + v / d * d := by
    intro v hv
    obtain ⟨hvB, rfl⟩ := mem_residueFiber.1 hv
    rw [ZMod.val_intCast]
    exact (Int.emod_add_ediv_mul v d).symm
  calc #(residueFiber B w) ≤ #(range (k + 1)) := by
        refine card_le_card_of_injOn (fun v ↦ (v / d).toNat) ?_ ?_
        · intro v hv
          have := Int.ediv_le_of_le_mul (by omega : (0 : ℤ) < d)
            (by simpa using (mem_Icc.1 (hB (mem_residueFiber.1 hv).1)).2)
          exact mem_coe.2 (mem_range.2 (by dsimp only; omega))
        · intro v hv v' hv' h
          have := Int.ediv_nonneg (mem_Icc.1 (hB (mem_residueFiber.1 hv).1)).1
            (by omega : (0 : ℤ) ≤ d)
          have := Int.ediv_nonneg (mem_Icc.1 (hB (mem_residueFiber.1 hv').1)).1
            (by omega : (0 : ℤ) ≤ d)
          rw [hdiv v hv, hdiv v' hv', (by simp only at h; omega : v / d = v' / d)]
    _ = k + 1 := card_range _

/-- The sums of `X ⊆ A` and `Y ⊆ F` lie in the residue class `z` of `A + F` when they are all
congruent to `z`. -/
lemma add_subset_residueFiber_add {A F X Y : Finset ℤ} {z : ZMod d} (hX : X ⊆ A) (hY : Y ⊆ F)
    (h : ∀ u ∈ X, ∀ v ∈ Y, ((u + v : ℤ) : ZMod d) = z) : X + Y ⊆ residueFiber (A + F) z := by
  intro s hs
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hs
  exact mem_residueFiber.2 ⟨add_mem_add (hX hu) (hY hv), h u hu v hv⟩

/-- For a residue `z`, at most `#(I \ A) + #([0, k * d] \ B)` residues `w` fail to have two
points of `A` in the class `z - w` or `k` points of `B` in the class `w`. -/
lemma card_filter_not_le [NeZero d] {A B : Finset ℤ} {x y : ℤ} {k : ℕ}
    (hxy : x + 2 * d ≤ y + 1) (z : ZMod d) :
    #{w : ZMod d | ¬(2 ≤ #(residueFiber A (z - w)) ∧ k ≤ #(residueFiber B w))} ≤
      #(Icc x y \ A) + #(Icc 0 (k * d : ℤ) \ B) := by
  have hd := NeZero.ne d
  have hA : ({w | #(residueFiber A (z - w)) < 2} : Finset (ZMod d)) ⊆
      ((Icc x y \ A).image fun v : ℤ ↦ (v : ZMod d)).image (z - ·) := by
    intro w hw
    obtain ⟨v, hv, hvA⟩ := exists_mem_notMem_of_card_lt_card
      ((mem_filter.1 hw).2.trans_le (two_le_card_residueFiber_Icc hd hxy (z - w)))
    obtain ⟨hv, hvw⟩ := mem_residueFiber.1 hv
    refine mem_image.2 ⟨v, mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, ?_⟩, rfl⟩, by rw [hvw]; ring⟩
    intro hvA'
    exact hvA (mem_residueFiber.2 ⟨hvA', hvw⟩)
  have hB : ({w | #(residueFiber B w) < k} : Finset (ZMod d)) ⊆
      (Icc 0 (k * d : ℤ) \ B).image fun v : ℤ ↦ (v : ZMod d) := by
    intro w hw
    obtain ⟨v, hv, hvB⟩ := exists_mem_notMem_of_card_lt_card
      ((mem_filter.1 hw).2.trans_le (le_card_residueFiber_Icc hd k w))
    obtain ⟨hv, hvw⟩ := mem_residueFiber.1 hv
    refine mem_image.2 ⟨v, mem_sdiff.2 ⟨hv, ?_⟩, hvw⟩
    intro hvB'
    exact hvB (mem_residueFiber.2 ⟨hvB', hvw⟩)
  grw [← (card_le_card hA).trans (card_image_le.trans card_image_le),
    ← (card_le_card hB).trans card_image_le, ← card_union_le]
  refine card_le_card ?_
  intro w hw
  rw [mem_filter, not_and_or, not_le, not_le] at hw
  rcases hw.2 with h | h
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)

/-- **Sums with residue classes.** Let `I = [x, y]` be an interval of length at least `2 * d`, let
`A` be a set of integers, and let `B ⊆ [0, k * d]` contain the grid `{0, d, …, k * d}`. If
`2 * (#(I \ A) + #([0, k * d] \ B)) ≤ d`, then some `F ⊆ B` with `#F ≤ (k + 1) ^ 2` has
`#A + k * d ≤ #(A + F)`. -/
theorem exists_subset_card_le_add_mul_le_card_add {A B : Finset ℤ} {x y : ℤ} {k : ℕ} (hd : d ≠ 0)
    (hxy : x + 2 * d ≤ y + 1) (hB : B ⊆ Icc 0 (k * d : ℤ)) (hgrid : ∀ t ≤ k, (t * d : ℤ) ∈ B)
    (hh : 2 * (#(Icc x y \ A) + #(Icc 0 (k * d : ℤ) \ B)) ≤ d) :
    ∃ F ⊆ B, #F ≤ (k + 1) ^ 2 ∧ #A + k * d ≤ #(A + F) := by
  have : NeZero d := ⟨hd⟩
  set G := (range (k + 1)).image fun t : ℕ ↦ (t * d : ℤ) with hG
  have hGB : G ⊆ B := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    exact hgrid t (by simpa [Nat.lt_succ_iff] using ht)
  have hGcard : #G = k + 1 := by
    rw [card_image_of_injective _ (by intro s t h; simpa [hd] using h), card_range]
  set Z₀ := univ \ A.image fun u : ℤ ↦ (u : ZMod d) with hZ₀
  obtain ⟨W, hW, hWZ⟩ := exists_card_le_two_pow_mul_card_filter_le Z₀
    (fun z w ↦ ¬(2 ≤ #(residueFiber A (z - w)) ∧ k ≤ #(residueFiber B w)))
    (by
      intro z _
      grw [card_filter_not_le hxy z, ZMod.card]
      exact hh) k
  set U := Z₀.filter fun z ↦ ∀ w ∈ W, ¬(2 ≤ #(residueFiber A (z - w)) ∧
    k ≤ #(residueFiber B w)) with hU
  set F := G ∪ W.biUnion (residueFiber B) with hF
  refine ⟨F, union_subset hGB (biUnion_subset.2 fun w _ ↦ residueFiber_subset _ _), ?_, ?_⟩
  · grw [card_union_le, hGcard, card_biUnion_le, sum_le_card_nsmul _ _ (k + 1) (by
      intro w _
      exact card_residueFiber_le hd hB w), hW]
    rw [smul_eq_mul]
    nlinarith
  have hpt (z : ZMod d) : #(residueFiber A z) + k + (if z ∈ Z₀ then 1 else 0) ≤
      #(residueFiber (A + F) z) + (if z ∈ U then k + 1 else 0) := by
    by_cases hz : z ∈ Z₀
    · have hAz : residueFiber A z = ∅ := by
        refine filter_eq_empty_iff.2 ?_
        intro u hu huz
        exact (mem_sdiff.1 hz).2 (mem_image.2 ⟨u, hu, huz⟩)
      by_cases hzU : z ∈ U
      · simp [hz, hzU, hAz]
      obtain ⟨w, hw, hgood⟩ : ∃ w ∈ W, 2 ≤ #(residueFiber A (z - w)) ∧
          k ≤ #(residueFiber B w) := by
        by_contra! hcon
        exact hzU (mem_filter.2 ⟨hz, fun w hw ↦ by grind⟩)
      have hsub := add_subset_residueFiber_add (F := F) (z := z) (residueFiber_subset A (z - w))
        (subset_union_right.trans' (subset_biUnion_of_mem _ hw)) (by
          intro u hu v hv
          push_cast
          rw [(mem_residueFiber.1 hu).2, (mem_residueFiber.1 hv).2]
          ring)
      have hne : (residueFiber A (z - w)).Nonempty := card_pos.1 (by omega)
      by_cases hk : k = 0
      · subst hk
        simp [card_eq_zero.1 (Nat.le_zero.1 hW)] at hw
      have hne' : (residueFiber B w).Nonempty := card_pos.1 (by omega)
      have := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne'
      grw [card_le_card hsub] at this
      simp [hz, hzU, hAz]
      omega
    · have hzU : z ∉ U := fun h ↦ hz (mem_filter.1 h).1
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (by simpa [hZ₀] using hz)
      have hsub := add_subset_residueFiber_add (F := F) (z := (u : ZMod d))
        (residueFiber_subset A (u : ZMod d)) subset_union_left (by
          intro u' hu' v hv
          obtain ⟨t, -, rfl⟩ := mem_image.1 hv
          push_cast
          rw [(mem_residueFiber.1 hu').2]
          simp)
      have := cauchy_davenport_add_of_linearOrder_isCancelAdd
        (⟨u, mem_residueFiber.2 ⟨hu, rfl⟩⟩ : (residueFiber A (u : ZMod d)).Nonempty)
        (card_pos.1 (by omega) : G.Nonempty)
      grw [card_le_card hsub, hGcard] at this
      simp [hz, hzU]
      omega
  have hsum := sum_le_sum fun z (_ : z ∈ univ) ↦ hpt z
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_card_residueFiber,
    sum_card_residueFiber, sum_const, card_univ, ZMod.card, sum_ite_mem, sum_ite_mem, univ_inter,
    univ_inter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one] at hsum
  have h2k : (k + 1) * #U ≤ #Z₀ := (Nat.mul_le_mul_right _ Nat.lt_two_pow_self).trans hWZ
  nlinarith

end LargeSumsetsFromSmallSubsets.FewTranslates
