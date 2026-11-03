/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset

/-!
# Atoms of a set in a finite abelian group

Let `S` be a nonempty subset of a finite abelian group `G` of order `N` and let `k ≥ 1`. A set `F`
is `k`-admissible for `S` if `#F ≥ k` and `#(F + S) ≤ N - k`. Among admissible sets, a fragment
minimizes the boundary `#(F + S) - #F`, and an atom is a fragment of least cardinality. This is the
isoperimetric method of Hamidoune, in the form of Serra and Zémor.

## Main definitions

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsAdmissible k S F`: `F` is `k`-admissible.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsFragment k S F`: `F` is a `k`-fragment.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsAtom k S X`: `X` is a `k`-atom.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_isAtom`: atoms exist when an admissible
  set does.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IsAtom.subset_of_le_card_inter`: the
  intersection property, a `k`-atom meeting a `k`-fragment in at least `k` points lies in it.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.card_le_two_mul_card_add_sub_card`: the
  half-expansion bound, `#(R + T) - #R ≥ #T / 2` when `T` contains `0`, generates `G`, and
  `R + T ≠ G`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ} {S F X : Finset G}

/-- `F` is `k`-admissible for `S`: `#F ≥ k` and `F + S` misses at least `k` elements. -/
def IsAdmissible (k : ℕ) (S F : Finset G) : Prop :=
  k ≤ #F ∧ #(F + S) + k ≤ Fintype.card G

/-- `F` is a `k`-fragment of `S`: a `k`-admissible set with the least boundary `#(F + S) - #F`. -/
def IsFragment (k : ℕ) (S F : Finset G) : Prop :=
  IsAdmissible k S F ∧ ∀ F', IsAdmissible k S F' → (#(F + S) : ℤ) - #F ≤ #(F' + S) - #F'

/-- `X` is a `k`-atom of `S`: a `k`-fragment of least cardinality. -/
def IsAtom (k : ℕ) (S X : Finset G) : Prop :=
  IsFragment k S X ∧ ∀ F, IsFragment k S F → #X ≤ #F

/-- An admissible set whose boundary is at most that of a fragment is a fragment. -/
lemma IsFragment.of_isAdmissible (hX : IsFragment k S X) (hF : IsAdmissible k S F)
    (h : (#(F + S) : ℤ) - #F ≤ #(X + S) - #X) : IsFragment k S F :=
  ⟨hF, fun F' hF' ↦ h.trans (hX.2 F' hF')⟩

/-- If some set is `k`-admissible for `S`, then `S` has a `k`-atom. -/
lemma exists_isAtom (h : ∃ F, IsAdmissible k S F) : ∃ X, IsAtom k S X := by
  classical
  obtain ⟨F, hF⟩ := h
  obtain ⟨F₀, hF₀, hmin⟩ := exists_min_image ((univ : Finset (Finset G)).filter (IsAdmissible k S))
    (fun F ↦ (#(F + S) : ℤ) - #F) ⟨F, by simpa using hF⟩
  simp only [mem_filter, mem_univ, true_and] at hF₀ hmin
  obtain ⟨X, hX, hXmin⟩ := exists_min_image ((univ : Finset (Finset G)).filter (IsFragment k S))
    card ⟨F₀, by simpa using ⟨hF₀, hmin⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hX hXmin
  exact ⟨X, hX, hXmin⟩

lemma IsAdmissible.add_singleton (hF : IsAdmissible k S F) (z : G) :
    IsAdmissible k S (F + {z}) := by
  rwa [IsAdmissible, card_add_singleton, add_right_comm, card_add_singleton]

lemma IsFragment.add_singleton (hF : IsFragment k S F) (z : G) : IsFragment k S (F + {z}) :=
  hF.of_isAdmissible (hF.1.add_singleton z) (by rw [card_add_singleton, add_right_comm,
    card_add_singleton])

/-- Translates of atoms are atoms. -/
lemma IsAtom.add_singleton (hX : IsAtom k S X) (z : G) : IsAtom k S (X + {z}) :=
  ⟨hX.1.add_singleton z, fun F hF ↦ (card_add_singleton X z).trans_le (hX.2 F hF)⟩

/-- The complement of `F + S`, reflected, is admissible with boundary at most that of `F`. -/
private lemma isAdmissible_neg_compl (hF : IsAdmissible k S F) :
    IsAdmissible k S (-(F + S)ᶜ) ∧
      (#(-(F + S)ᶜ + S) : ℤ) - #(-(F + S)ᶜ) ≤ #(F + S) - #F := by
  have hsub : -(F + S)ᶜ + S ⊆ (-F)ᶜ := by
    intro y hy
    obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.1 hy
    obtain ⟨b, hb, rfl⟩ := mem_neg.1 ha
    rw [mem_compl] at hb ⊢
    intro h
    obtain ⟨f, hf, hfe⟩ := mem_neg.1 h
    refine hb ?_
    have : b = f + s := by
      calc b = f + -f + b := by abel
        _ = f + s := by rw [hfe]; abel
    exact this ▸ add_mem_add hf hs
  have hcard := card_le_card hsub
  rw [card_compl, card_neg] at hcard
  obtain ⟨hk, hN⟩ := hF
  have hFN := card_le_univ F
  have hFS := card_le_univ (F + S)
  refine ⟨⟨by rw [card_neg, card_compl]; omega, by omega⟩, ?_⟩
  rw [card_neg, card_compl, Nat.cast_sub hFS]
  omega

/-- **The intersection property.** A `k`-atom that meets a `k`-fragment in at least `k` points
lies in it. -/
lemma IsAtom.subset_of_le_card_inter (hX : IsAtom k S X) (hF : IsFragment k S F)
    (h : k ≤ #(X ∩ F)) : X ⊆ F := by
  obtain ⟨hXf, hXmin⟩ := hX
  have hFX := hF.2 X hXf.1
  obtain ⟨hE, hEbd⟩ := isAdmissible_neg_compl hF.1
  have hXE := hXmin _ (hXf.of_isAdmissible hE (by linarith))
  rw [card_neg, card_compl] at hXE
  have hI : IsAdmissible k S (X ∩ F) :=
    ⟨h, (Nat.add_le_add_right (card_le_card (add_subset_add_right inter_subset_left)) k).trans
      hXf.1.2⟩
  have hIX := hXf.2 _ hI
  have hU := card_union_add_card_inter (X + S) (F + S)
  have hIS := card_le_card (inter_add_subset (s₁ := X) (s₂ := F) (t := S))
  have hXF := card_union_add_card_inter X F
  have hFS := card_le_univ (F + S)
  have hW : IsAdmissible k S (X ∪ F) := by
    refine ⟨hXf.1.1.trans (card_le_card subset_union_left), ?_⟩
    rw [union_add]
    omega
  have hWX := hXf.2 _ hW
  rw [union_add] at hWX
  have hIf : IsFragment k S (X ∩ F) := hXf.of_isAdmissible hI (by omega)
  have := hXmin _ hIf
  rw [← eq_of_subset_of_card_le inter_subset_left this]
  exact inter_subset_right

/-- **Half-expansion.** If `T` contains `0` and generates `G`, and `R` is nonempty with
`R + T ≠ G`, then `#(R + T) - #R ≥ #T / 2`. -/
lemma card_le_two_mul_card_add_sub_card {R T : Finset G} (hT₀ : 0 ∈ T)
    (hT : AddSubgroup.closure (T : Set G) = ⊤) (hR : R.Nonempty) (hRT : R + T ≠ univ) :
    #T ≤ 2 * (#(R + T) - #R) := by
  have hRTN : #(R + T) + 1 ≤ Fintype.card G := by
    rw [← card_univ]
    exact card_lt_card (ssubset_univ_iff.2 hRT)
  obtain ⟨H, hH⟩ := exists_isAtom (k := 1) (S := T) ⟨R, hR.card_pos, hRTN⟩
  obtain ⟨h₀, hh₀⟩ := card_pos.1 hH.1.1.1
  set H' := H + {-h₀} with hH'
  have hH'a : IsAtom 1 T H' := hH.add_singleton (-h₀)
  have h0 : (0 : G) ∈ H' := mem_add.2 ⟨h₀, hh₀, -h₀, mem_singleton_self _, add_neg_cancel h₀⟩
  have hfix : ∀ z ∈ H', H' + {z} = H' := by
    intro z hz
    refine (eq_of_subset_of_card_le (hH'a.subset_of_le_card_inter (hH'a.1.add_singleton z) ?_)
      (card_add_singleton H' z).le).symm
    exact card_pos.2 ⟨z, mem_inter.2 ⟨hz, by simpa using add_mem_add h0 (mem_singleton_self z)⟩⟩
  have hadd : ∀ a ∈ H', ∀ z ∈ H', a + z ∈ H' := by
    intro a ha z hz
    rw [← hfix z hz]
    exact add_mem_add ha (mem_singleton_self z)
  have hneg : ∀ z ∈ H', -z ∈ H' := by
    intro z hz
    have : (0 : G) ∈ H' + {z} := (hfix z hz).symm ▸ h0
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 this
    rw [mem_singleton] at hb
    subst hb
    rwa [← eq_neg_of_add_eq_zero_left hab]
  let K : AddSubgroup G :=
    { carrier := H'
      add_mem' := fun {a z} ha hz ↦ hadd a ha z hz
      zero_mem' := h0
      neg_mem' := fun {z} hz ↦ hneg z hz }
  obtain ⟨t, ht, htH⟩ : ∃ t ∈ T, t ∉ H' := by
    by_contra! hTH
    have hK : K = ⊤ := top_le_iff.1 (hT ▸ (AddSubgroup.closure_le K).2 hTH)
    have huniv : H' = univ := eq_univ_of_forall fun g ↦ (by
      have : g ∈ K := hK ▸ AddSubgroup.mem_top g
      exact this)
    have := hH'a.1.1.2
    rw [huniv, univ_add_of_zero_mem hT₀, card_univ] at this
    omega
  have hdisj : Disjoint H' (H' + {t}) := by
    rw [disjoint_left]
    intro a ha hat
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.1 hat
    rw [mem_singleton] at hc
    subst hc
    exact htH (by simpa using hadd _ ha _ (hneg b hb))
  have h2 : 2 * #H' ≤ #(H' + T) := by
    have := card_le_card (union_subset (subset_add_left H' hT₀)
      (add_subset_add_left (singleton_subset_iff.2 ht)))
    rw [card_union_of_disjoint hdisj, card_add_singleton H' t] at this
    omega
  have hT' : #T ≤ #(H' + T) := card_le_card (subset_add_right T h0)
  have hbd := hH'a.1.2 R ⟨hR.card_pos, hRTN⟩
  have hRT' : #R ≤ #(R + T) := card_le_card (subset_add_left R hT₀)
  omega

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
