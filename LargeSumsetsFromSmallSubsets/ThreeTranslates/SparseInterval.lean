/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
import LargeSumsetsFromSmallSubsets.ThreeTranslates.DifferenceSet
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring.RingNF

/-!
# A sparse interval

The sparse interval lemma of the proof of Theorem 5 of Bollobás, Leader and Tiba. Let
`A, B ⊆ ZMod p` with `A ≠ univ`, `B ⊆ [0, m]` and `20 * (m + 1) ≤ 21 * #B`, and suppose that every
`c ∈ B - B` satisfies `#((A + {c}) \ A) ≤ l`. Then some window `μ + [-m, 5 * m - 1]` meets `A` in
at most `42 * l * m / (p - #A)` points.

By pigeonhole, `B - B` contains `[0, 2 * #B - m - 2]`, so `#((A + {c}) \ A) ≤ 7 * l` for
`c ∈ [0, 6 * m - 1]`. Counting the pairs `(x, c)` with `x ∉ A`, `c < 6 * m` and `x - c ∈ A` gives
a point `x ∉ A` whose window `x - [0, 6 * m - 1]` meets `A` in few points.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_card_inter_mul_le`: the sparse interval
  lemma.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.ThreeTranslates

open NearCauchyDavenport

section CommRing

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- **Pigeonhole.** If `B ⊆ [0, m]` and `c + m + 1 < 2 * #B`, then `c ∈ B - B`. -/
lemma natCast_mem_sub_of_subset_image_range {B : Finset R} {m c : ℕ}
    (hB : B ⊆ (range (m + 1)).image (fun i : ℕ ↦ (i : R))) (hc : c + m + 1 < 2 * #B) :
    (c : R) ∈ B - B := by
  by_contra h
  have hdisj : Disjoint B (B + {(c : R)}) := by
    refine disjoint_left.2 ?_
    intro x hx hxc
    exact h (mem_sub.2 ⟨x, hx, x - c, mem_add_singleton_iff.1 hxc, sub_sub_cancel x c⟩)
  have hsub : B ∪ (B + {(c : R)}) ⊆ (range (m + c + 1)).image (fun i : ℕ ↦ (i : R)) := by
    refine union_subset ?_ ?_
    · exact hB.trans (image_subset_image (range_subset_range.2 (by omega)))
    · intro x hx
      obtain ⟨i, hi, hix⟩ := mem_image.1 (hB (mem_add_singleton_iff.1 hx))
      refine mem_image.2 ⟨i + c, mem_range.2 (by grind), ?_⟩
      push_cast
      rw [hix, sub_add_cancel]
  have := (card_le_card hsub).trans card_image_le
  rw [card_union_of_disjoint hdisj, card_add_singleton, card_range] at this
  omega

/-- If `[0, w] ⊆ D`, then `[0, j * w] ⊆ j • D`. -/
lemma natCast_mem_nsmul {D : Finset R} {w : ℕ} (hD : ∀ i ≤ w, (i : R) ∈ D) (j : ℕ) {n : ℕ}
    (hn : n ≤ j * w) : (n : R) ∈ j • D := by
  induction j generalizing n with
  | zero => simp_all
  | succ j ih =>
    rw [succ_nsmul, ← Nat.sub_add_cancel (min_le_left n w), Nat.cast_add]
    exact add_mem_add (ih (by grind)) (hD _ (min_le_right n w))

/-- The window `μ + [-m, 5 * m - 1]` with `μ = x + 1 - 5 * m` is `x - [0, 6 * m - 1]`. -/
lemma card_inter_image_range_le (A : Finset R) (x : R) (m : ℕ) :
    #(A ∩ (range (6 * m)).image fun i : ℕ ↦ x + 1 - 5 * m - m + i) ≤
      #{c ∈ range (6 * m) | x - ((c : ℕ) : R) ∈ A} := by
  refine (card_le_card ?_).trans (card_image_le (f := fun c : ℕ ↦ x - c))
  intro y hy
  obtain ⟨hyA, hy⟩ := mem_inter.1 hy
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
  have hi := mem_range.1 hi
  have hx : x - ((6 * m - 1 - i : ℕ) : R) = x + 1 - 5 * m - m + i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  exact mem_image.2 ⟨6 * m - 1 - i, mem_filter.2 ⟨mem_range.2 (by omega), hx ▸ hyA⟩, hx⟩

end CommRing

variable {p : ℕ} [Fact p.Prime]

/-- Counting pairs: the points `x ∉ A` see `∑ c < N, #((A + {c}) \ A)` points of `A` in their
windows `x - [0, N - 1]`. -/
lemma sum_card_filter_sub_mem_eq (A : Finset (ZMod p)) (N : ℕ) :
    ∑ x ∈ Aᶜ, #{c ∈ range N | x - ((c : ℕ) : ZMod p) ∈ A} =
      ∑ c ∈ range N, #((A + {(c : ZMod p)}) \ A) := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range N) (t := Aᶜ)
    (fun (c : ℕ) (x : ZMod p) ↦ x - c ∈ A)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [← this]
  congr with c
  congr 1
  ext x
  simp [mem_add_singleton_iff, and_comm]

/-- **The sparse interval lemma.** Let `A, B ⊆ ZMod p` with `#A < p`, `B ⊆ [0, m]` and
`20 * (m + 1) ≤ 21 * #B`. If every `c ∈ B - B` satisfies `#((A + {c}) \ A) ≤ l`, then some window
`μ + [-m, 5 * m - 1]` meets `A` in at most `42 * l * m / (p - #A)` points. -/
theorem exists_card_inter_mul_le {A B : Finset (ZMod p)} {m l : ℕ} (hA : #A < p)
    (hB : B ⊆ (range (m + 1)).image (fun i : ℕ ↦ (i : ZMod p))) (hBm : 20 * (m + 1) ≤ 21 * #B)
    (hf : ∀ c ∈ B - B, #((A + {c}) \ A) ≤ l) :
    ∃ μ : ZMod p, #(A ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) * (p - #A) ≤
      42 * l * m := by
  have hBm' := (card_le_card hB).trans card_image_le
  rw [card_range] at hBm'
  have h7 (c : ℕ) (hc : c ∈ range (6 * m)) : #((A + {(c : ZMod p)}) \ A) ≤ 7 * l := by
    refine card_add_singleton_sdiff_le_of_mem_nsmul hf 7 (natCast_mem_nsmul (w := 2 * #B - m - 2)
      ?_ 7 (by grind))
    intro i hi
    exact natCast_mem_sub_of_subset_image_range hB (by omega)
  have hsum := sum_card_filter_sub_mem_eq A (6 * m) ▸ sum_le_sum h7
  rw [sum_const, card_range, smul_eq_mul] at hsum
  have hcard : #Aᶜ = p - #A := by rw [card_compl, ZMod.card]
  obtain ⟨x, -, hx⟩ := exists_le_of_sum_le (s := Aᶜ)
    (f := fun x ↦ #{c ∈ range (6 * m) | x - ((c : ℕ) : ZMod p) ∈ A} * #Aᶜ)
    (g := fun _ ↦ 42 * l * m)
    (card_pos.1 (by omega)) (by
      rw [← sum_mul, sum_const, smul_eq_mul, mul_comm]
      grw [hsum]
      grind)
  refine ⟨x + 1 - 5 * m, ?_⟩
  grw [card_inter_image_range_le, ← hcard]
  exact hx

end LargeSumsetsFromSmallSubsets.ThreeTranslates
