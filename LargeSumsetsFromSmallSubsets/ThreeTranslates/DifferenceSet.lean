/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Translates and the difference set

For a finite set `A` in an abelian group, the number `#((A + {c}) \ A)` of points of the translate
`A + {c}` outside `A` controls the sums of `A` with two-point sets:
`#(A + {x, y}) = #A + #((A + {y - x}) \ A)`. It is subadditive in `c`, it is the same for `A` and
its complement, and `∑ c, (#A - #((A + {c}) \ A)) = #A ^ 2` in a finite group.

The difference set lemma of the proof of Theorem 5 of Bollobás, Leader and Tiba: if
`A, B ⊆ ZMod p`, `#B ≥ 3` and every `c ∈ B - B` satisfies `#((A + {c}) \ A) ≤ #B - 2`, then
`#(B - B) < (2 + η) * (#B - 2) + 1`, provided `A` and its complement have at least
`13 * (#B - 2) / η` points. By subadditivity, `#((A + {c}) \ A) ≤ j * (#B - 2)` for
`c ∈ j • (B - B)`, so the sum identity bounds `∑ j < N, #(j • (B - B))` from above, while the
Cauchy-Davenport theorem bounds it from below. The two bounds are incompatible when `B - B` is
large.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.card_add_pair`: the sums with a two-point set.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.card_add_singleton_add_sdiff_le`: subadditivity.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.card_compl_add_singleton_sdiff`: complements.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.sum_card_sub_card_add_singleton_sdiff`: the sum
  identity.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.card_sub_lt_of_card_add_singleton_sdiff_le`: the
  difference set lemma.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.ThreeTranslates

open NearCauchyDavenport

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translating by `-x`: `#((A + {y}) \ (A + {x})) = #((A + {y - x}) \ A)`. -/
lemma card_add_singleton_sdiff_add_singleton (A : Finset G) (x y : G) :
    #((A + {y}) \ (A + {x})) = #((A + {y - x}) \ A) := by
  rw [← card_add_singleton ((A + {y - x}) \ A) x]
  congr 1
  ext u
  simp [mem_add_singleton_iff, sub_sub]

/-- **Sums with two points.** `#(A + {x, y}) = #A + #((A + {y - x}) \ A)`. -/
lemma card_add_pair (A : Finset G) (x y : G) : #(A + {x, y}) = #A + #((A + {y - x}) \ A) := by
  rw [insert_eq, add_union, union_comm, ← card_sdiff_add_card,
    card_add_singleton_sdiff_add_singleton, card_add_singleton, add_comm]

/-- **Subadditivity.** `#((A + {c + c'}) \ A) ≤ #((A + {c}) \ A) + #((A + {c'}) \ A)`. -/
lemma card_add_singleton_add_sdiff_le (A : Finset G) (c c' : G) :
    #((A + {c + c'}) \ A) ≤ #((A + {c}) \ A) + #((A + {c'}) \ A) := by
  grw [card_le_card (sdiff_triangle (A + {c + c'}) (A + {c'}) A), sup_eq_union, card_union_le,
    card_add_singleton_sdiff_add_singleton, add_sub_cancel_right]

/-- **Complements.** `A` and its complement have the same number of points outside their
translates. -/
lemma card_compl_add_singleton_sdiff [Fintype G] (A : Finset G) (c : G) :
    #((Aᶜ + {c}) \ Aᶜ) = #((A + {c}) \ A) := by
  rw [card_sdiff_comm (card_add_singleton A c)]
  congr 1
  ext u
  simp [mem_add_singleton_iff, and_comm]

/-- **The sum identity.** In a finite group, `∑ c, (#A - #((A + {c}) \ A)) = #A ^ 2`. -/
lemma sum_card_sub_card_add_singleton_sdiff [Fintype G] (A : Finset G) :
    ∑ c, (#A - #((A + {c}) \ A)) = #A ^ 2 := by
  have h (c : G) : #A - #((A + {c}) \ A) = #{x ∈ A | x - c ∈ A} := by
    have := card_inter_add_card_sdiff (A + {c}) A
    rw [card_add_singleton, inter_comm, ← filter_mem_eq_inter] at this
    simp only [mem_add_singleton_iff] at this
    omega
  have hx (x : G) : #{c | x - c ∈ A} = #A := by
    rw [← card_image_of_injective A (sub_right_injective : Function.Injective (x - ·))]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h ↦ ⟨x - c, h, sub_sub_cancel x c⟩, by rintro ⟨a, ha, rfl⟩; simpa⟩
  simp_rw [h]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := A)
    (fun c x ↦ x - c ∈ A)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, sum_congr rfl fun x _ ↦ hx x, sum_const, smul_eq_mul, sq]

/-- Points of `A` outside a translate by `j • D` number at most `j * l` when those outside the
translates by points of `D` number at most `l`. -/
lemma card_add_singleton_sdiff_le_of_mem_nsmul {A D : Finset G} {l : ℕ}
    (hD : ∀ c ∈ D, #((A + {c}) \ A) ≤ l) (j : ℕ) {c : G} (hc : c ∈ j • D) :
    #((A + {c}) \ A) ≤ j * l := by
  induction j generalizing c with
  | zero =>
    rw [zero_nsmul, mem_zero] at hc
    simp [hc, singleton_zero]
  | succ j ih =>
    rw [succ_nsmul] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hc
    grw [card_add_singleton_add_sdiff_le, ih hx, hD y hy, add_one_mul]

/-- `l` times the number of `j < N` with `c ∈ j • D` is at most `#A - #((A + {c}) \ A)`. -/
lemma card_filter_mem_nsmul_mul_le {A D : Finset G} {l N : ℕ} (hN : N * l ≤ #A)
    (hD : ∀ c ∈ D, #((A + {c}) \ A) ≤ l) (c : G) :
    #{j ∈ range N | c ∈ j • D} * l ≤ #A - #((A + {c}) \ A) := by
  set S := {j ∈ range N | c ∈ j • D}
  obtain hS | hS := S.eq_empty_or_nonempty
  · simp [hS]
  obtain ⟨hk, hkD⟩ := mem_filter.1 (S.min'_mem hS)
  have hf := card_add_singleton_sdiff_le_of_mem_nsmul hD _ hkD
  have hSk : #S ≤ N - S.min' hS := by
    rw [← Nat.card_Ico]
    refine card_le_card ?_
    intro j hj
    exact mem_Ico.2 ⟨S.min'_le j hj, mem_range.1 (mem_filter.1 hj).1⟩
  have := Nat.mul_le_mul_right l hSk
  rw [Nat.sub_mul] at this
  have := Nat.mul_le_mul_right l (mem_range.1 hk).le
  omega

/-- `(∑ j < N, #(j • D)) * l ≤ #A ^ 2` when `N * l ≤ #A` and every `c ∈ D` satisfies
`#((A + {c}) \ A) ≤ l`. -/
lemma sum_card_nsmul_mul_le [Finite G] {A D : Finset G} {l N : ℕ} (hN : N * l ≤ #A)
    (hD : ∀ c ∈ D, #((A + {c}) \ A) ≤ l) :
    (∑ j ∈ range N, #(j • D)) * l ≤ #A ^ 2 := by
  have := Fintype.ofFinite G
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range N) (t := univ)
    (fun j c ↦ c ∈ j • D)
  simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] at this
  rw [← sum_card_sub_card_add_singleton_sdiff A, this, sum_mul]
  exact sum_le_sum fun c _ ↦ card_filter_mem_nsmul_mul_le hN hD c

end AddCommGroup

/-- **Sums of a truncated progression.** `2 * ν * T * (N - 1) - T ^ 2` is at most
`2 * ν * ∑ j < N, min T (j * ν)`. -/
lemma mul_sub_sq_le_sum_min {ν : ℝ} (hν : 0 < ν) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    2 * ν * T * (N - 1) - T ^ 2 ≤ 2 * ν * ∑ j ∈ range N, min T (j * ν) := by
  induction N generalizing T with
  | zero =>
    rw [sum_range_zero, Nat.cast_zero]
    nlinarith
  | succ N ih =>
    rw [sum_range_succ', Nat.cast_zero, zero_mul, min_eq_right hT, add_zero]
    rcases lt_or_ge T ν with hTν | hνT
    · have hj (j : ℕ) : min T ((j + 1 : ℕ) * ν) = T := by
        refine min_eq_left ?_
        push_cast
        nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      simp_rw [hj, sum_const, card_range, nsmul_eq_mul]
      push_cast
      nlinarith
    · have hj (j : ℕ) : min T ((j + 1 : ℕ) * ν) = min (T - ν) (j * ν) + ν := by
        rw [← min_add_add_right]
        push_cast
        ring_nf
      simp_rw [hj, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      push_cast
      nlinarith [ih (T := T - ν) (by linarith)]

/-- The arithmetic of the difference set lemma: the two estimates for `∑ j < N, #(j • D)` are
incompatible when `#D - 1 ≥ (2 + η) * l`. -/
lemma not_sum_min_mul_le {p a l N δ : ℕ} {η : ℝ} (hl : 1 ≤ l) (hη : 0 < η) (hη₁ : η ≤ 1)
    (ha : 13 * l ≤ η * a) (hN : a < l * (N + 1)) (hp : 2 * a ≤ p) (hδ : (2 + η) * l ≤ δ) :
    ¬ (∑ j ∈ range N, min p (j * δ + 1)) * l ≤ a ^ 2 := by
  intro h
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hν : 0 < (2 + η) * l := by positivity
  have hsum : ∑ j ∈ range N, min (2 * a : ℝ) (j * ((2 + η) * l)) ≤
      ∑ j ∈ range N, ((min p (j * δ + 1) : ℕ) : ℝ) := by
    refine sum_le_sum ?_
    intro j _
    push_cast
    refine min_le_min (by exact_mod_cast hp) ?_
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have h' : (∑ j ∈ range N, (min p (j * δ + 1) : ℕ) : ℝ) * l ≤ a ^ 2 := by exact_mod_cast h
  have hN' : (a : ℝ) < l * (N + 1) := by exact_mod_cast hN
  have hmin := mul_sub_sq_le_sum_min hν N (by positivity : (0 : ℝ) ≤ 2 * a)
  have ha0 : (0 : ℝ) < a := by nlinarith
  have h₁ : (2 * (2 + η) * l * (2 * a) * (N - 1) - (2 * a) ^ 2) * l ≤
      2 * ((2 + η) * l) * a ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ l)]
  have h₂ : (2 + η) * l * (N - 1) - a ≤ (2 + η) * a / 2 := by
    have : 4 * a * ((2 + η) * l * (N - 1) - a) * l ≤ 4 * a * ((2 + η) * a / 2) * l := by
      nlinarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right this (by positivity)) (by positivity)
  nlinarith

variable {p : ℕ} [Fact p.Prime]

/-- **Iterated Cauchy-Davenport.** `min p (j * (#D - 1) + 1) ≤ #(j • D)` in `ZMod p`. -/
lemma min_le_card_nsmul {D : Finset (ZMod p)} (hD : D.Nonempty) (j : ℕ) :
    min p (j * (#D - 1) + 1) ≤ #(j • D) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := ZMod.cauchy_davenport (Fact.out : p.Prime) (hD.nsmul (n := j)) hD
    have := hD.card_pos
    rw [succ_nsmul, add_one_mul]
    omega

/-- The difference set lemma for a set `A` with `2 * #A ≤ p`. -/
lemma card_lt_of_two_mul_card_le {A D : Finset (ZMod p)} {l : ℕ} {η : ℝ} (hl : 1 ≤ l)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hD : D.Nonempty) (hf : ∀ c ∈ D, #((A + {c}) \ A) ≤ l)
    (hAp : 2 * #A ≤ p) (hA : 13 * l ≤ η * #A) : #D < (2 + η) * l + 1 := by
  by_contra! h
  have hδ : (2 + η) * l ≤ (#D - 1 : ℕ) := by
    rw [Nat.cast_sub (by exact_mod_cast hD.card_pos)]
    push_cast
    linarith
  refine not_sum_min_mul_le hl hη hη₁ hA (Nat.lt_mul_div_succ #A (by omega)) hAp hδ ?_
  grw [sum_le_sum fun j _ ↦ min_le_card_nsmul hD j]
  exact sum_card_nsmul_mul_le (Nat.div_mul_le_self _ _) hf

/-- **The difference set lemma.** Let `A, B ⊆ ZMod p` with `#B ≥ 3`, suppose that every
`c ∈ B - B` satisfies `#((A + {c}) \ A) ≤ #B - 2`, and let `0 < η ≤ 1`. If `A` and its complement
both have at least `13 * (#B - 2) / η` points, then `#(B - B) < (2 + η) * (#B - 2) + 1`. -/
theorem card_sub_lt_of_card_add_singleton_sdiff_le {A B : Finset (ZMod p)} {η : ℝ} (hB : 3 ≤ #B)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hf : ∀ c ∈ B - B, #((A + {c}) \ A) ≤ #B - 2)
    (hA : 13 * (#B - 2) ≤ η * #A) (hAc : 13 * (#B - 2) ≤ η * (p - #A)) :
    #(B - B) < (2 + η) * (#B - 2) + 1 := by
  have hB' : ((#B - 2 : ℕ) : ℝ) = #B - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hB'] at hA hAc ⊢
  have hD : (B - B).Nonempty := by
    obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < #B)
    exact ⟨b - b, sub_mem_sub hb hb⟩
  rcases le_or_gt (2 * #A) p with hAp | hAp
  · exact card_lt_of_two_mul_card_le (by omega) hη hη₁ hD hf hAp hA
  have hcard : #Aᶜ = p - #A := by rw [card_compl, ZMod.card]
  have hAp' : #A ≤ p := by simpa using card_le_univ A
  refine card_lt_of_two_mul_card_le (A := Aᶜ) (by omega) hη hη₁ hD ?_ (by omega) ?_
  · intro c hc
    rw [card_compl_add_singleton_sdiff]
    exact hf c hc
  · rwa [hcard, Nat.cast_sub hAp']

end LargeSumsetsFromSmallSubsets.ThreeTranslates
