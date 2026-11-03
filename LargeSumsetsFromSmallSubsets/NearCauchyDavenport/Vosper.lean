/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Atom
public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-!
# Atoms in `ZMod p` and Vosper's theorem

In `ZMod p`, a `k`-atom `X` meets each of its nonzero translates in fewer than `k` points, so
`2`-atoms are Sidon sets. A Sidon set `R` has `#(F + R) - #F ≥ 2 * #R - 3` for every `2`-admissible
`F`. This bounds the size of atoms of sets with small sumsets, and gives Vosper's theorem: if
`#(A + B) = #A + #B - 1 ≤ p - 2` with `#A, #B ≥ 2`, then `A` and `B` are arithmetic progressions
of the same difference.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsAtom.card_inter_add_singleton_lt`: a
  `k`-atom meets its nonzero translates in fewer than `k` points.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.two_mul_card_sub_three_le`: the boundary bound
  for Sidon sets.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsAtom.card_le_add_two_mul`: the coarse atom
  bound, `#X ≤ k + 2 * t` for a `k`-atom `X` of `S` with `#(X + S) - #X ≤ #S + t - 1`.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_eq_arithProg_of_card_add_eq`:
  Vosper's theorem.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {R T : Finset G}

lemma card_add_singleton_inter_add_singleton (R : Finset G) (x y : G) :
    #((R + {x}) ∩ (R + {y})) = #(R ∩ (R + {y - x})) := by
  rw [← card_add_singleton (R ∩ (R + {y - x})) x, inter_add_singleton, add_assoc,
    singleton_add_singleton, sub_add_cancel]

lemma card_add_singleton_union_add_singleton (R : Finset G) (x y : G) :
    #((R + {x}) ∪ (R + {y})) + #(R ∩ (R + {y - x})) = 2 * #R := by
  rw [← card_add_singleton_inter_add_singleton, card_union_add_card_inter, card_add_singleton,
    card_add_singleton, two_mul]

/-- If `T` meets each nonzero translate in at most one point, and each sum `z + r₀` with `z ∈ T`
has a representation `z' + r` with `z' ∈ T` other than `z` and `r ∈ R`, then `#T < #R`. -/
lemma card_lt_card_of_forall_exists_add_eq {r₀ : G} (hr₀ : r₀ ∈ R)
    (hT : ∀ d ≠ 0, #(T ∩ (T + {d})) ≤ 1)
    (h : ∀ z ∈ T, ∃ z' ∈ T, z' ≠ z ∧ ∃ r ∈ R, z + r₀ = z' + r) : #T < #R := by
  choose! g hgT hgne f hfR hfg using h
  refine (card_le_card_of_injOn f (fun z hz ↦ mem_erase.2 ⟨fun hr ↦ hgne z hz ?_, hfR z hz⟩)
    ?_).trans_lt (card_erase_lt_of_mem hr₀)
  · have := hfg z hz
    rw [hr] at this
    exact (add_right_cancel this).symm
  intro z hz w hw hzw
  by_contra hne
  have hd : z - g z = w - g w := by
    have := hfg z hz
    have := hfg w hw
    grind
  have := hT (z - g z) (sub_ne_zero.2 (hgne z hz).symm)
  have : 2 ≤ #(T ∩ (T + {z - g z})) := by
    refine one_lt_card.2 ⟨z, ?_, w, ?_, hne⟩
    · exact mem_inter.2 ⟨hz, mem_add.2 ⟨g z, hgT z hz, _, mem_singleton_self _, by abel⟩⟩
    · exact mem_inter.2 ⟨hw, mem_add.2 ⟨g w, hgT w hw, _, mem_singleton_self _, by rw [hd]; abel⟩⟩
  omega

end AddCommGroup

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {A B R S X F : Finset (ZMod p)}

/-- A `k`-atom of a nonempty set meets each of its nonzero translates in fewer than `k` points. -/
lemma IsAtom.card_inter_add_singleton_lt (hX : IsAtom k S X) (hS : S.Nonempty) (hk : k ≠ 0)
    {d : ZMod p} (hd : d ≠ 0) : #(X ∩ (X + {d})) < k := by
  by_contra! h
  have hXd : X + {d} = X :=
    (eq_of_subset_of_card_le (hX.subset_of_le_card_inter (hX.1.add_singleton d) h)
      (card_add_singleton X d).le).symm
  have hXu := eq_univ_of_add_singleton_eq hd (card_pos.1 (by have := hX.1.1.1; omega)) hXd
  obtain ⟨s, hs⟩ := hS
  have := card_le_card (add_subset_add_left (s := X) (singleton_subset_iff.2 hs))
  have := hX.1.1.2
  rw [card_add_singleton, hXu, card_univ] at *
  omega

/-- **The boundary bound for Sidon sets.** If `R` is nonempty and meets each nonzero translate in
at most one point, then `#(F + R) - #F ≥ 2 * #R - 3` for every `2`-admissible `F`. -/
lemma two_mul_card_sub_three_le (hR₀ : R.Nonempty) (hR : ∀ d ≠ 0, #(R ∩ (R + {d})) ≤ 1)
    (hF : IsAdmissible 2 R F) : 2 * (#R : ℤ) - 3 ≤ #(F + R) - #F := by
  obtain ⟨T, hT⟩ := exists_isAtom ⟨F, hF⟩
  have hTs (d : ZMod p) (hd : d ≠ 0) : #(T ∩ (T + {d})) ≤ 1 := by
    have := hT.card_inter_add_singleton_lt hR₀ two_ne_zero hd
    omega
  have hT2 : #T ≤ 2 := by
    by_contra! h3
    have hrep (z : ZMod p) (hz : z ∈ T) (r : ZMod p) (hr : r ∈ R) :
        ∃ z' ∈ T, z' ≠ z ∧ ∃ r' ∈ R, z + r = z' + r' := by
      have hE : IsAdmissible 2 R (T.erase z) :=
        ⟨by rw [card_erase_of_mem hz]; omega,
          le_trans (by gcongr; exact erase_subset z T) hT.1.1.2⟩
      have heq : T.erase z + R = T + R := by
        refine eq_of_subset_of_card_le (add_subset_add_right (erase_subset z T)) ?_
        by_contra! hlt
        have := hT.2 _ (hT.1.of_isAdmissible hE (by rw [card_erase_of_mem hz]; omega))
        rw [card_erase_of_mem hz] at this
        omega
      obtain ⟨z', hz', r', hr', he⟩ := mem_add.1 (heq ▸ add_mem_add hz hr)
      exact ⟨z', mem_of_mem_erase hz', ne_of_mem_erase hz', r', hr', he.symm⟩
    obtain ⟨r₀, hr₀⟩ := hR₀
    obtain ⟨z₀, hz₀⟩ := card_pos.1 (by omega : 0 < #T)
    have h1 := card_lt_card_of_forall_exists_add_eq hr₀ hTs (fun z hz ↦ hrep z hz r₀ hr₀)
    have h2 : #R < #T := by
      refine card_lt_card_of_forall_exists_add_eq hz₀ hR ?_
      intro r hr
      obtain ⟨z', hz', hne, r', hr', he⟩ := hrep z₀ hz₀ r hr
      refine ⟨r', hr', fun h ↦ hne ?_, z', hz', by rw [add_comm, he, add_comm]⟩
      rw [h] at he
      exact (add_right_cancel he).symm
    omega
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (le_antisymm hT2 hT.1.1.1)
  have hκ := hT.1.2 F hF
  have hR1 := hR (y - x) (sub_ne_zero.2 hxy.symm)
  have hU := card_add_singleton_union_add_singleton R x y
  rw [card_pair hxy, add_comm, insert_eq, add_union] at hκ
  omega

/-- **The coarse atom bound.** If `#S ≥ 2`, `k ≥ 2` and `X` is a `k`-atom of `S` with
`#(X + S) + 1 ≤ #X + #S + t`, then `#X ≤ k + 2 * t`. -/
lemma IsAtom.card_le_add_two_mul (hX : IsAtom k S X) (hS : 2 ≤ #S) (hk : 2 ≤ k) {t : ℕ}
    (ht : #(X + S) + 1 ≤ #X + #S + t) : #X ≤ k + 2 * t := by
  have hSX : IsAdmissible 2 X S := ⟨hS, by have := hX.1.1.2; rw [add_comm S]; omega⟩
  obtain ⟨Y, hY⟩ := exists_isAtom ⟨S, hSX⟩
  have hX₀ : X.Nonempty := card_pos.1 (by have := hX.1.1.1; omega)
  have hYs (d : ZMod p) (hd : d ≠ 0) : #(Y ∩ (Y + {d})) ≤ 1 := by
    have := hY.card_inter_add_singleton_lt hX₀ two_ne_zero hd
    omega
  have hXY : IsAdmissible 2 Y X :=
    ⟨hk.trans hX.1.1.1, by have := hY.1.1.2; rwa [add_comm Y] at this⟩
  have hsid := two_mul_card_sub_three_le (card_pos.1 (by have := hY.1.1.1; omega)) hYs hXY
  have hfr := hY.1.2 S hSX
  obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := one_lt_card.1 (by have := hY.1.1.1; omega : 1 < #Y)
  have hsub : (X + {y₀}) ∪ (X + {y₁}) ⊆ X + Y :=
    union_subset (add_subset_add_left (singleton_subset_iff.2 hy₀))
      (add_subset_add_left (singleton_subset_iff.2 hy₁))
  have hU := card_add_singleton_union_add_singleton X y₀ y₁
  have hI := hX.card_inter_add_singleton_lt (card_pos.1 (by omega)) (by omega)
    (sub_ne_zero.2 hne.symm)
  have := card_le_card hsub
  rw [add_comm Y X, add_comm S X] at *
  omega

/-- **Vosper's theorem.** If `#A, #B ≥ 2` and `#(A + B) = #A + #B - 1 ≤ p - 2`, then `A` and `B`
are arithmetic progressions with the same difference. -/
theorem exists_eq_arithProg_of_card_add_eq (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (h : #(A + B) + 1 = #A + #B) (hp : #(A + B) + 2 ≤ p) :
    ∃ a b d : ZMod p, d ≠ 0 ∧ A = arithProg a d #A ∧ B = arithProg b d #B := by
  have hAB : IsAdmissible 2 B A := ⟨hA, by rwa [ZMod.card]⟩
  obtain ⟨X, hX⟩ := exists_isAtom ⟨A, hAB⟩
  have hκ := hX.1.2 A hAB
  have hX2 := hX.card_le_add_two_mul hB le_rfl (t := 0) (by omega)
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (le_antisymm hX2 hX.1.1.1)
  have hd : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  have hU := card_add_singleton_union_add_singleton B x y
  have hU' := card_union_add_card_inter B (B + {y - x})
  rw [card_pair hxy, add_comm, insert_eq, add_union] at hκ
  rw [card_add_singleton] at hU'
  obtain ⟨b, hb⟩ := exists_eq_arithProg_of_card_union_le (B := B) hd (card_pos.1 (by omega))
    (by omega)
  have hAP : #(A + arithProg 0 (y - x) #B) = #(A + B) := by
    rw [← card_add_singleton _ b, add_assoc, arithProg_add_singleton, zero_add, ← hb]
  have hstep (j : ℕ) (hj : j ≠ 0) (hjB : j + 1 ≤ #B) :
      #(A + arithProg 0 (y - x) j) + 1 ≤ #(A + arithProg 0 (y - x) (j + 1)) := by
    rw [arithProg_add_one hj, add_union, ← add_assoc]
    by_contra! hlt
    have hne : (A + arithProg 0 (y - x) j).Nonempty :=
      (card_pos.1 (by omega)).add ⟨0, mem_arithProg.2 ⟨0, by omega, by simp⟩⟩
    have hu := eq_univ_of_card_union_le hd hne (by omega)
    have := card_le_card (add_subset_add_left (s := A) (arithProg_mono (a := (0 : ZMod p))
      (d := y - x) (by omega : j ≤ #B)))
    rw [hu, card_univ, ZMod.card] at this
    omega
  have hchain (m : ℕ) (hm : m + 2 ≤ #B) :
      #(A + arithProg 0 (y - x) 2) + m ≤ #(A + arithProg 0 (y - x) (m + 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hstep (m + 2) (by omega) (by omega)
      have := ih (by omega)
      rw [add_right_comm m 1 2]
      omega
  have h2 := hchain (#B - 2) (by omega)
  rw [Nat.sub_add_cancel hB, hAP, arithProg_two, zero_add, insert_eq, add_union, singleton_zero,
    add_zero] at h2
  obtain ⟨a, ha⟩ := exists_eq_arithProg_of_card_union_le (B := A) hd (card_pos.1 (by omega))
    (by omega)
  exact ⟨a, b, y - x, hd, ha, hb⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
