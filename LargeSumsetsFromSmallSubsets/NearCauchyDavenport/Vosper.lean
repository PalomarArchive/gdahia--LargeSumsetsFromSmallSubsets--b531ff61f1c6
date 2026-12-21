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

private lemma card_add_singleton_inter_add_singleton (R : Finset G) (x y : G) :
    #((R + {x}) ∩ (R + {y})) = #(R ∩ (R + {y - x})) := by
  rw [← card_add_singleton (R ∩ (R + {y - x})) x, inter_add_singleton, add_assoc,
    singleton_add_singleton, sub_add_cancel]

private lemma card_add_singleton_union_add_singleton (R : Finset G) (x y : G) :
    #((R + {x}) ∪ (R + {y})) + #(R ∩ (R + {y - x})) = 2 * #R := by
  rw [← card_add_singleton_inter_add_singleton, card_union_add_card_inter, card_add_singleton,
    card_add_singleton, two_mul]

/-- If `T` meets each nonzero translate in at most one point, and each sum `z + r₀` with `z ∈ T`
has a representation `z' + r` with `z' ∈ T` other than `z` and `r ∈ R`, then `#T < #R`. -/
private lemma card_lt_card_of_forall_exists_add_eq {r₀ : G} (hr₀ : r₀ ∈ R)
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
  grind

end AddCommGroup

variable {p : ℕ} [Fact p.Prime] {k : ℕ} {A B R S X F : Finset (ZMod p)}

/-- A `k`-atom of a nonempty set meets each of its nonzero translates in fewer than `k` points. -/
lemma IsAtom.card_inter_add_singleton_lt (hX : IsAtom k S X) (hS : S.Nonempty) (hk : k ≠ 0)
    {d : ZMod p} (hd : d ≠ 0) : #(X ∩ (X + {d})) < k := by
  by_contra! h
  have hXd : X + {d} = X :=
    (eq_of_subset_of_card_le (hX.subset_of_le_card_inter (hX.isFragment.add_singleton d) h)
      (card_add_singleton X d).le).symm
  have hXu := eq_univ_of_add_singleton_eq hd
    (card_pos.1 ((Nat.pos_of_ne_zero hk).trans_le hX.isFragment.isAdmissible.le_card)) hXd
  obtain ⟨s, hs⟩ := hS
  have := card_le_card (add_subset_add_left (s := X) (singleton_subset_iff.2 hs))
  have := hX.isFragment.isAdmissible.card_add_add_le
  rw [card_add_singleton, hXu, card_univ] at *
  grind

/-- In a `2`-atom `T` of a nonempty `R`, every sum `z + r` with `z ∈ T` and `r ∈ R` is also a sum
`z' + r'` with `z' ∈ T` other than `z`, as soon as `#T ≥ 3`. -/
private lemma IsAtom.exists_add_eq {T : Finset (ZMod p)} (hT : IsAtom 2 R T) (h3 : 2 < #T)
    {z r : ZMod p} (hz : z ∈ T) (hr : r ∈ R) : ∃ z' ∈ T, z' ≠ z ∧ ∃ r' ∈ R, z + r = z' + r' := by
  have hE : IsAdmissible 2 R (T.erase z) :=
    ⟨by grind [card_erase_of_mem hz],
      by grw [erase_subset z T, hT.isFragment.isAdmissible.card_add_add_le]⟩
  have heq : T.erase z + R = T + R := by
    refine eq_of_subset_of_card_le (add_subset_add_right (erase_subset z T)) ?_
    by_contra! hlt
    have := hT.card_le (hT.isFragment.of_isAdmissible hE (by grind [card_erase_of_mem hz]))
    rw [card_erase_of_mem hz] at this
    grind
  obtain ⟨z', hz', r', hr', he⟩ := mem_add.1 (heq ▸ add_mem_add hz hr)
  exact ⟨z', mem_of_mem_erase hz', ne_of_mem_erase hz', r', hr', he.symm⟩

/-- A `2`-atom of a nonempty set `R` meeting each nonzero translate in at most one point has at
most two points: otherwise the representations of `IsAtom.exists_add_eq` give both `#T < #R` and
`#R < #T`. -/
private lemma IsAtom.card_le_two {T : Finset (ZMod p)} (hT : IsAtom 2 R T) (hR₀ : R.Nonempty)
    (hR : ∀ d ≠ 0, #(R ∩ (R + {d})) ≤ 1) : #T ≤ 2 := by
  by_contra! h3
  obtain ⟨r₀, hr₀⟩ := hR₀
  obtain ⟨z₀, hz₀⟩ := card_pos.1 (by grind : 0 < #T)
  have h1 := card_lt_card_of_forall_exists_add_eq hr₀
    (fun d hd ↦ by grind [hT.card_inter_add_singleton_lt ⟨r₀, hr₀⟩ two_ne_zero hd])
    (fun z hz ↦ hT.exists_add_eq h3 hz hr₀)
  have h2 : #R < #T := by
    refine card_lt_card_of_forall_exists_add_eq hz₀ hR ?_
    intro r hr
    obtain ⟨z', hz', hne, r', hr', he⟩ := hT.exists_add_eq h3 hz₀ hr
    refine ⟨r', hr', fun h ↦ hne ?_, z', hz', by rw [add_comm, he, add_comm]⟩
    rw [h] at he
    exact (add_right_cancel he).symm
  grind

/-- The boundary bound for Sidon sets: if `R` is nonempty and meets each nonzero translate in
at most one point, then `#(F + R) - #F ≥ 2 * #R - 3` for every `2`-admissible `F`. -/
lemma two_mul_card_sub_three_le (hR₀ : R.Nonempty) (hR : ∀ d ≠ 0, #(R ∩ (R + {d})) ≤ 1)
    (hF : IsAdmissible 2 R F) : 2 * (#R : ℤ) - 3 ≤ #(F + R) - #F := by
  obtain ⟨T, hT⟩ := exists_isAtom ⟨F, hF⟩
  obtain ⟨x, y, hxy, rfl⟩ :=
    card_eq_two.1 (le_antisymm (hT.card_le_two hR₀ hR) hT.isFragment.isAdmissible.le_card)
  have hκ := hT.isFragment.le hF
  have hR1 := hR (y - x) (sub_ne_zero.2 hxy.symm)
  have hU := card_add_singleton_union_add_singleton R x y
  rw [card_pair hxy, add_comm, insert_eq, add_union] at hκ
  grind

/-- Two translates of a `k`-atom `X` of a nonempty set overlap in fewer than `k` points, so
`2 * #X + 1 ≤ #(X + Y) + k` for every `Y` with two points. -/
private lemma IsAtom.two_mul_card_add_one_le (hX : IsAtom k S X) (hS : S.Nonempty) (hk : k ≠ 0)
    {Y : Finset (ZMod p)} (hY : 2 ≤ #Y) : 2 * #X + 1 ≤ #(X + Y) + k := by
  obtain ⟨y₀, hy₀, y₁, hy₁, hne⟩ := one_lt_card.1 hY
  have hsub : (X + {y₀}) ∪ (X + {y₁}) ⊆ X + Y :=
    union_subset (add_subset_add_left (singleton_subset_iff.2 hy₀))
      (add_subset_add_left (singleton_subset_iff.2 hy₁))
  have hU := card_add_singleton_union_add_singleton X y₀ y₁
  grind [card_le_card hsub, hX.card_inter_add_singleton_lt hS hk (sub_ne_zero.2 hne.symm)]

/-- **The coarse atom bound.** If `#S ≥ 2`, `k ≥ 2` and `X` is a `k`-atom of `S` with
`#(X + S) + 1 ≤ #X + #S + t`, then `#X ≤ k + 2 * t`. -/
lemma IsAtom.card_le_add_two_mul (hX : IsAtom k S X) (hS : 2 ≤ #S) (hk : 2 ≤ k) {t : ℕ}
    (ht : #(X + S) + 1 ≤ #X + #S + t) : #X ≤ k + 2 * t := by
  have hSX : IsAdmissible 2 X S :=
    ⟨hS, by grind [add_comm S X, hX.isFragment.isAdmissible.card_add_add_le]⟩
  obtain ⟨Y, hY⟩ := exists_isAtom ⟨S, hSX⟩
  have hX₀ : X.Nonempty := card_pos.1 (by grind [hX.isFragment.isAdmissible.le_card])
  have hsid := two_mul_card_sub_three_le (R := Y) (F := X)
    (card_pos.1 (by grind [hY.isFragment.isAdmissible.le_card]))
    (fun d hd ↦ by grind [hY.card_inter_add_singleton_lt hX₀ two_ne_zero hd])
    ⟨hk.trans hX.isFragment.isAdmissible.le_card,
      by grind [add_comm X Y, hY.isFragment.isAdmissible.card_add_add_le]⟩
  have := hX.two_mul_card_add_one_le (Y := Y) (card_pos.1 (by grind)) (by grind)
    hY.isFragment.isAdmissible.le_card
  have hfr := hY.isFragment.le hSX
  rw [add_comm Y X, add_comm S X] at *
  grind

/-- A `2`-atom of `B` gives a direction: if `#A, #B ≥ 2` and `#(A + B) = #A + #B - 1 ≤ p - 2`,
then some `d ≠ 0` has `#(B ∪ (B + {d})) ≤ #B + 1`. -/
private lemma exists_card_union_add_singleton_le (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (h : #(A + B) + 1 = #A + #B) (hp : #(A + B) + 2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ #(B ∪ (B + {d})) ≤ #B + 1 := by
  have hAB : IsAdmissible 2 B A := ⟨hA, by rwa [ZMod.card]⟩
  obtain ⟨X, hX⟩ := exists_isAtom ⟨A, hAB⟩
  have hκ := hX.isFragment.le hAB
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (le_antisymm
    (hX.card_le_add_two_mul hB le_rfl (t := 0) (by grind)) hX.isFragment.isAdmissible.le_card)
  have hU := card_union_add_card_inter B (B + {y - x})
  rw [card_pair hxy, add_comm, insert_eq, add_union] at hκ
  rw [card_add_singleton] at hU
  exact ⟨y - x, sub_ne_zero.2 hxy.symm, by grind [card_add_singleton_union_add_singleton B x y]⟩

/-- Adding a term to the progression `{0, d, …, (j - 1) * d}` with `d ≠ 0` adds a sum with a
nonempty `A`, when `A + {0, d, …, (j - 1) * d}` has at most `p - 2` points. -/
private lemma card_add_arithProg_add_one_le {d : ZMod p} (hd : d ≠ 0) (hA : A.Nonempty) {j : ℕ}
    (hj : j ≠ 0) (hp : #(A + arithProg 0 d j) + 2 ≤ p) :
    #(A + arithProg 0 d j) + 1 ≤ #(A + arithProg 0 d (j + 1)) := by
  rw [arithProg_add_one hj, add_union, ← add_assoc]
  by_contra! hlt
  have hne : (A + arithProg 0 d j).Nonempty :=
    hA.add ⟨0, mem_arithProg.2 ⟨0, by grind, by simp⟩⟩
  have hu := eq_univ_of_card_union_le hd hne (by grind)
  rw [hu, card_univ, ZMod.card] at hp
  grind

/-- Growing the progression `{0, d, …}` with `d ≠ 0` from `2` to `m + 2 ≤ n` terms adds at least
`m` sums with a nonempty `A`, when `A + {0, d, …, (n - 1) * d}` has at most `p - 2` points. -/
private lemma card_add_arithProg_two_add_le {d : ZMod p} (hd : d ≠ 0) (hA : A.Nonempty) {n : ℕ}
    (hp : #(A + arithProg 0 d n) + 2 ≤ p) {m : ℕ} (hm : m + 2 ≤ n) :
    #(A + arithProg 0 d 2) + m ≤ #(A + arithProg 0 d (m + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := card_le_card (add_subset_add_left (s := A) (arithProg_mono (a := (0 : ZMod p))
      (d := d) (by grind : m + 2 ≤ n)))
    have := card_add_arithProg_add_one_le hd hA (j := m + 2) (by grind) (by grind)
    rw [add_right_comm m 1 2]
    grind [ih (by grind)]

/-- **Vosper's theorem.** If `#A, #B ≥ 2` and `#(A + B) = #A + #B - 1 ≤ p - 2`, then `A` and `B`
are arithmetic progressions with the same difference. -/
lemma exists_eq_arithProg_of_card_add_eq (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (h : #(A + B) + 1 = #A + #B) (hp : #(A + B) + 2 ≤ p) :
    ∃ a b d : ZMod p, d ≠ 0 ∧ A = arithProg a d #A ∧ B = arithProg b d #B := by
  obtain ⟨d, hd, hBd⟩ := exists_card_union_add_singleton_le hA hB h hp
  obtain ⟨b, hb⟩ := exists_eq_arithProg_of_card_union_le hd (card_pos.1 (by grind)) hBd
  have hAP : #(A + arithProg 0 d #B) = #(A + B) := by
    rw [← card_add_singleton _ b, add_assoc, arithProg_add_singleton, zero_add, ← hb]
  have h2 := card_add_arithProg_two_add_le hd (A := A) (card_pos.1 (by grind)) (n := #B)
    (by rwa [hAP])
    (m := #B - 2) (by grind)
  rw [Nat.sub_add_cancel hB, hAP, arithProg_two, zero_add, insert_eq, add_union, singleton_zero,
    add_zero] at h2
  obtain ⟨a, ha⟩ := exists_eq_arithProg_of_card_union_le (B := A) hd (card_pos.1 (by grind))
    (by grind)
  exact ⟨a, b, d, hd, ha, hb⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
