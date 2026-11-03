/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

/-!
# Arithmetic progressions

The arithmetic progression `arithProg a d L = {a, a + d, …, a + (L - 1) * d}` in a commutative
ring, its behavior under sums, negation and affine maps, and, in `ZMod p`, the run lemma: a
nonempty set `B` with `#(B ∪ (B + {d})) ≤ #B + 1`, where `d ≠ 0`, is an arithmetic progression of
difference `d`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.arithProg a d L`: the progression of `L`
  terms with first term `a` and difference `d`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.eq_univ_of_add_singleton_eq`: a nonempty set
  in `ZMod p` invariant under translation by `d ≠ 0` is everything.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_eq_arithProg_of_card_union_le`: the run
  lemma.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

lemma mem_add_singleton_iff {G : Type*} [AddGroup G] [DecidableEq G] {s : Finset G} {c u : G} :
    u ∈ s + {c} ↔ u - c ∈ s := by
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 h
    rwa [mem_singleton.1 hy, add_sub_cancel_right]
  · intro h
    exact mem_add.2 ⟨u - c, h, c, mem_singleton_self c, sub_add_cancel u c⟩

section CommRing

variable {R S : Type*} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {a b c d u : R}
  {L M : ℕ}

/-- The arithmetic progression `{a, a + d, …, a + (L - 1) * d}`. -/
def arithProg (a d : R) (L : ℕ) : Finset R :=
  (range L).image fun i : ℕ ↦ a + i * d

lemma mem_arithProg : u ∈ arithProg a d L ↔ ∃ i < L, a + i * d = u := by
  simp [arithProg]

lemma add_mul_mem_arithProg {i : ℕ} (hi : i < L) : a + i * d ∈ arithProg a d L :=
  mem_arithProg.2 ⟨i, hi, rfl⟩

lemma card_arithProg_le (a d : R) (L : ℕ) : #(arithProg a d L) ≤ L :=
  card_image_le.trans (card_range L).le

lemma arithProg_mono (h : L ≤ M) : arithProg a d L ⊆ arithProg a d M :=
  image_subset_image (range_subset_range.2 h)

lemma arithProg_add_singleton : arithProg a d L + {c} = arithProg (a + c) d L := by
  ext u
  simp [mem_add, mem_arithProg, add_right_comm]

lemma arithProg_two : arithProg a d 2 = {a, a + d} := by
  ext u
  simp [mem_arithProg, Nat.le_one_iff_eq_zero_or_eq_one, eq_comm]

lemma arithProg_add_one (hL : L ≠ 0) :
    arithProg a d (L + 1) = arithProg a d L ∪ (arithProg a d L + {d}) := by
  ext u
  rw [mem_union, arithProg_add_singleton, mem_arithProg, mem_arithProg, mem_arithProg]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inl ⟨i, hi, rfl⟩
    · refine Or.inr ⟨i - 1, by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]
      ring
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + 1, by omega, by push_cast; ring⟩

lemma image_arithProg (f : R →+* S) : (arithProg a d L).image f = arithProg (f a) (f d) L := by
  simp [arithProg, image_image, Function.comp_def]

lemma image_add_mul_arithProg (c u : R) :
    (arithProg a d L).image (fun x ↦ c + u * x) = arithProg (c + u * a) (u * d) L := by
  simp only [arithProg, image_image, Function.comp_def]
  congr with i
  ring

lemma arithProg_add_arithProg_subset :
    arithProg a d L + arithProg b d M ⊆ arithProg (a + b) d (L + M - 1) := by
  intro u hu
  obtain ⟨_, hx, _, hy, rfl⟩ := mem_add.1 hu
  obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hx
  obtain ⟨j, hj, rfl⟩ := mem_arithProg.1 hy
  exact mem_arithProg.2 ⟨i + j, by omega, by push_cast; ring⟩

lemma neg_arithProg_subset : -arithProg a d L ⊆ arithProg (-a - (L - 1 : ℕ) * d) d L := by
  intro u hu
  obtain ⟨_, hx, rfl⟩ := mem_neg.1 hu
  obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hx
  refine mem_arithProg.2 ⟨L - 1 - i, by omega, ?_⟩
  push_cast [Nat.cast_sub (by omega : i ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L)]
  ring

lemma arithProg_add_arithProg_sub_arithProg_subset :
    arithProg a d L + arithProg a d L - arithProg a d L ⊆
      arithProg (a - (L - 1 : ℕ) * d) d (3 * L - 2) := by
  rw [sub_eq_add_neg]
  convert (add_subset_add arithProg_add_arithProg_subset neg_arithProg_subset).trans
    arithProg_add_arithProg_subset using 2
  · ring
  · omega

end CommRing

section ZMod

variable {p : ℕ} [Fact p.Prime]

lemma natCast_mul_injOn {d : ZMod p} (hd : d ≠ 0) :
    Set.InjOn (fun i : ℕ ↦ (i : ZMod p) * d) (Set.Iio p) := by
  intro i hi j hj h
  have := congrArg ZMod.val (mul_right_cancel₀ hd h)
  rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at this

lemma card_arithProg {a d : ZMod p} (hd : d ≠ 0) {L : ℕ} (hL : L ≤ p) :
    #(arithProg a d L) = L := by
  rw [arithProg, card_image_of_injOn, card_range]
  intro i hi j hj h
  exact natCast_mul_injOn hd (lt_of_lt_of_le (mem_range.1 hi) hL)
    (lt_of_lt_of_le (mem_range.1 hj) hL) (add_left_cancel h)

/-- Every element is `a + i * d` for some `i < p`. -/
lemma exists_lt_add_mul_eq (a : ZMod p) {d : ZMod p} (hd : d ≠ 0) (u : ZMod p) :
    ∃ i < p, a + i * d = u :=
  ⟨((u - a) / d).val, ZMod.val_lt _, by
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_sub_cancel]⟩

/-- A nonempty set invariant under translation by `d ≠ 0` is everything. -/
lemma eq_univ_of_add_singleton_eq {B : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hB : B.Nonempty) (h : B + {d} = B) : B = univ := by
  obtain ⟨a, ha⟩ := hB
  have hn : ∀ n : ℕ, a + n * d ∈ B := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [← h]
      exact mem_add.2 ⟨_, ih, d, mem_singleton_self d, by push_cast; ring⟩
  refine eq_univ_of_forall ?_
  intro u
  obtain ⟨i, -, rfl⟩ := exists_lt_add_mul_eq a hd u
  exact hn i

/-- A nonempty set `B` with `#(B ∪ (B + {d})) ≤ #B`, where `d ≠ 0`, is everything. -/
lemma eq_univ_of_card_union_le {B : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0) (hB : B.Nonempty)
    (h : #(B ∪ (B + {d})) ≤ #B) : B = univ := by
  have hsub : B + {d} ⊆ B :=
    union_eq_left.1 (eq_of_subset_of_card_le (s := B) subset_union_left h).symm
  exact eq_univ_of_add_singleton_eq hd hB (eq_of_subset_of_card_le hsub (card_add_singleton B d).ge)

/-- **The run lemma.** A nonempty set `B` with `#(B ∪ (B + {d})) ≤ #B + 1`, where `d ≠ 0`, is an
arithmetic progression of difference `d`. -/
lemma exists_eq_arithProg_of_card_union_le {B : Finset (ZMod p)} {d : ZMod p} (hd : d ≠ 0)
    (hB : B.Nonempty) (h : #(B ∪ (B + {d})) ≤ #B + 1) : ∃ a, B = arithProg a d #B := by
  by_cases hBu : B = univ
  · refine ⟨0, ?_⟩
    rw [hBu, card_univ, ZMod.card]
    exact (eq_univ_of_card _ (by rw [card_arithProg hd le_rfl, ZMod.card])).symm
  have hsd : #(B \ (B + {d})) ≤ 1 := by
    have := card_union_add_card_inter B (B + {d})
    have := card_sdiff_add_card_inter B (B + {d})
    rw [card_add_singleton] at *
    omega
  obtain ⟨a, ha, had⟩ : ∃ a ∈ B, a - d ∉ B := by
    by_contra! hall
    refine hBu (eq_univ_of_card_union_le (neg_ne_zero.2 hd) hB ?_)
    refine card_le_card (union_subset subset_rfl ?_)
    intro u hu
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.1 hu
    rw [mem_singleton] at hc
    subst hc
    simpa [sub_eq_add_neg] using hall b hb
  have hex : ∃ j : ℕ, a + j * d ∉ B := by
    obtain ⟨y, hy⟩ := not_forall.1 fun h' ↦ hBu (eq_univ_of_forall h')
    obtain ⟨i, -, rfl⟩ := exists_lt_add_mul_eq a hd y
    exact ⟨i, by simpa using hy⟩
  classical
  set j := Nat.find hex with hj
  have hjB : a + j * d ∉ B := Nat.find_spec hex
  have hlt : ∀ i < j, a + i * d ∈ B := fun i hi ↦ by simpa using Nat.find_min hex hi
  have hjp : j < p := by
    obtain ⟨y, hy⟩ := not_forall.1 fun h' ↦ hBu (eq_univ_of_forall h')
    obtain ⟨i, hi, rfl⟩ := exists_lt_add_mul_eq a hd y
    exact (Nat.find_min' hex hy).trans_lt hi
  have hsub : B ⊆ arithProg a d j := by
    intro z hz
    obtain ⟨i, hip, rfl⟩ := exists_lt_add_mul_eq a hd z
    rw [mem_arithProg]
    refine ⟨i, ?_, rfl⟩
    by_contra! hji
    have hji' : j < i := lt_of_le_of_ne hji (by rintro rfl; exact hjB hz)
    have hex' : ∃ i', j < i' ∧ a + i' * d ∈ B := ⟨i, hji', hz⟩
    set i' := Nat.find hex' with hi'
    obtain ⟨hji'', hi'B⟩ := Nat.find_spec hex'
    have hi'i : i' ≤ i := Nat.find_min' hex' ⟨hji', hz⟩
    have hprev : a + ((i' - 1 : ℕ) : ZMod p) * d ∉ B := by
      rcases Nat.lt_or_ge j (i' - 1) with hlt' | hle
      · intro hmem
        exact Nat.find_min hex' (by omega : i' - 1 < i') ⟨hlt', hmem⟩
      · rwa [(by omega : i' - 1 = j)]
    have h2 : 2 ≤ #(B \ (B + {d})) := by
      refine one_lt_card.2 ⟨a, ?_, a + i' * d, ?_, ?_⟩
      · refine mem_sdiff.2 ⟨ha, fun hm ↦ had ?_⟩
        obtain ⟨b, hb, c, hc, hbc⟩ := mem_add.1 hm
        rw [mem_singleton] at hc
        subst hc
        rwa [← hbc, add_sub_cancel_right]
      · refine mem_sdiff.2 ⟨hi'B, fun hm ↦ hprev ?_⟩
        obtain ⟨b, hb, c, hc, hbc⟩ := mem_add.1 hm
        rw [mem_singleton] at hc
        subst hc
        have : b = a + ((i' - 1 : ℕ) : ZMod p) * c := by
          rw [Nat.cast_sub (by omega)]
          linear_combination hbc
        rwa [← this]
      · intro heq
        have := natCast_mul_injOn hd (Fact.out : p.Prime).pos (by omega : i' < p)
          (by simpa using heq)
        omega
    omega
  have hEq : B = arithProg a d j := by
    refine eq_of_subset_of_card_le hsub (card_le_card ?_)
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_arithProg.1 hu
    exact hlt i hi
  refine ⟨a, ?_⟩
  rw [hEq, card_arithProg hd hjp.le]

end ZMod

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
