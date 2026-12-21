/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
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

lemma IsAdmissible.le_card : IsAdmissible k S F → k ≤ #F := And.left

lemma IsAdmissible.card_add_add_le : IsAdmissible k S F → #(F + S) + k ≤ Fintype.card G :=
  And.right

lemma IsFragment.isAdmissible : IsFragment k S F → IsAdmissible k S F := And.left

/-- A fragment has a boundary at most that of any admissible set. -/
lemma IsFragment.le {F' : Finset G} : IsFragment k S F → IsAdmissible k S F' →
    (#(F + S) : ℤ) - #F ≤ #(F' + S) - #F' := fun ⟨_, h⟩ hF' ↦ h F' hF'

lemma IsAtom.isFragment : IsAtom k S X → IsFragment k S X := And.left

/-- An atom has at most as many elements as any fragment. -/
lemma IsAtom.card_le : IsAtom k S X → IsFragment k S F → #X ≤ #F := fun ⟨_, h⟩ hF ↦ h F hF

/-- An admissible set whose boundary is at most that of a fragment is a fragment. -/
lemma IsFragment.of_isAdmissible (hX : IsFragment k S X) (hF : IsAdmissible k S F)
    (h : (#(F + S) : ℤ) - #F ≤ #(X + S) - #X) : IsFragment k S F :=
  ⟨hF, fun _ hF' ↦ h.trans (hX.le hF')⟩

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
  hF.of_isAdmissible (hF.isAdmissible.add_singleton z) (by rw [card_add_singleton, add_right_comm,
    card_add_singleton])

/-- Translates of atoms are atoms. -/
lemma IsAtom.add_singleton (hX : IsAtom k S X) (z : G) : IsAtom k S (X + {z}) :=
  ⟨hX.isFragment.add_singleton z, fun _ hF ↦ (card_add_singleton X z).trans_le (hX.card_le hF)⟩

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
  refine ⟨⟨by grind [card_neg, card_compl], by grind⟩, ?_⟩
  rw [card_neg, card_compl, Nat.cast_sub hFS]
  grind

/-- A subset of an admissible set with at least `k` elements is admissible. -/
private lemma IsAdmissible.of_subset {Y : Finset G} (hF : IsAdmissible k S F) (hY : Y ⊆ F)
    (h : k ≤ #Y) : IsAdmissible k S Y :=
  ⟨h, (Nat.add_le_add_right (card_le_card (add_subset_add_right hY)) k).trans hF.card_add_add_le⟩

/-- An atom has at most as many elements as the complement of `F + S`, for a fragment `F`. -/
private lemma IsAtom.card_add_card_add_le (hX : IsAtom k S X) (hF : IsFragment k S F) :
    #X + #(F + S) ≤ Fintype.card G := by
  have hFX := hF.le hX.isFragment.isAdmissible
  obtain ⟨hE, hEbd⟩ := isAdmissible_neg_compl hF.isAdmissible
  have hXE := hX.card_le (hX.isFragment.of_isAdmissible hE (by linarith))
  rw [card_neg, card_compl] at hXE
  grind [card_le_univ (F + S)]

omit [Fintype G] in
/-- Submodularity of sumset sizes: `#((X ∩ F) + S) + #((X ∪ F) + S) ≤ #(X + S) + #(F + S)`. -/
private lemma card_inter_add_add_card_union_add_le (X F S : Finset G) :
    #((X ∩ F) + S) + #((X ∪ F) + S) ≤ #(X + S) + #(F + S) := by
  rw [union_add]
  grind [card_union_add_card_inter (X + S) (F + S),
    card_le_card (inter_add_subset (s₁ := X) (s₂ := F) (t := S))]

/-- **The intersection property.** A `k`-atom that meets a `k`-fragment in at least `k` points
lies in it. -/
lemma IsAtom.subset_of_le_card_inter (hX : IsAtom k S X) (hF : IsFragment k S F)
    (h : k ≤ #(X ∩ F)) : X ⊆ F := by
  have hI := hX.isFragment.isAdmissible.of_subset inter_subset_left h
  have hsub := card_inter_add_add_card_union_add_le X F S
  have hXF := card_union_add_card_inter X F
  have hW : IsAdmissible k S (X ∪ F) :=
    ⟨hX.isFragment.isAdmissible.le_card.trans (card_le_card subset_union_left), by
      grind [hX.card_add_card_add_le hF, hX.isFragment.le hI]⟩
  rw [← eq_of_subset_of_card_le inter_subset_left (hX.card_le (hX.isFragment.of_isAdmissible hI
    (by grind [hF.le hW])))]
  exact inter_subset_right

/-- A `1`-atom containing `0` is fixed by translation by any of its elements. -/
private lemma IsAtom.add_singleton_eq_self (hX : IsAtom 1 S X) (h0 : 0 ∈ X) {z : G} (hz : z ∈ X) :
    X + {z} = X := by
  refine (eq_of_subset_of_card_le (hX.subset_of_le_card_inter (hX.isFragment.add_singleton z) ?_)
    (card_add_singleton X z).le).symm
  exact card_pos.2 ⟨z, mem_inter.2 ⟨hz, by simpa using add_mem_add h0 (mem_singleton_self z)⟩⟩

/-- A `1`-atom containing `0` is an additive subgroup. -/
private lemma IsAtom.exists_addSubgroup (hX : IsAtom 1 S X) (h0 : 0 ∈ X) :
    ∃ K : AddSubgroup G, (K : Set G) = X := by
  have hadd : ∀ a ∈ X, ∀ z ∈ X, a + z ∈ X := by
    intro a ha z hz
    rw [← hX.add_singleton_eq_self h0 hz]
    exact add_mem_add ha (mem_singleton_self z)
  refine ⟨
    { carrier := X
      add_mem' := fun {a z} ha hz ↦ hadd a ha z hz
      zero_mem' := h0
      neg_mem' := ?_ }, rfl⟩
  intro z hz
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 ((hX.add_singleton_eq_self h0 hz).symm ▸ h0)
  rw [mem_singleton] at hb
  subst hb
  rwa [← eq_neg_of_add_eq_zero_left hab]

/-- A `1`-atom containing `0` of a generating set `S ∋ 0` misses some element of `S`. -/
private lemma IsAtom.exists_mem_notMem (hX : IsAtom 1 S X) (h0 : 0 ∈ X) (hS₀ : 0 ∈ S)
    (hS : AddSubgroup.closure (S : Set G) = ⊤) : ∃ t ∈ S, t ∉ X := by
  obtain ⟨K, hK⟩ := hX.exists_addSubgroup h0
  by_contra! hSX
  have hKS : K = ⊤ := top_le_iff.1 (hS ▸ (AddSubgroup.closure_le K).2 (hK ▸ hSX))
  have huniv : X = univ := by
    rw [← coe_inj, ← hK, hKS, coe_univ, AddSubgroup.coe_top]
  have := hX.isFragment.isAdmissible.card_add_add_le
  rw [huniv, univ_add_of_zero_mem hS₀, card_univ] at this
  grind

omit [Fintype G] in
/-- A finite subgroup `X` doubles when added to a set `S ∋ 0` that it does not contain. -/
private lemma two_mul_card_le_card_add {K : AddSubgroup G} (hK : (K : Set G) = X) (hS₀ : 0 ∈ S)
    {t : G} (ht : t ∈ S) (htX : t ∉ X) : 2 * #X ≤ #(X + S) := by
  have hdisj : Disjoint X (X + {t}) := by
    rw [disjoint_left]
    intro a ha hat
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.1 hat
    rw [mem_singleton] at hc
    subst hc
    rw [← mem_coe, ← hK] at ha hb htX
    exact htX (by simpa using K.sub_mem ha hb)
  have := card_le_card (union_subset (subset_add_left X hS₀)
    (add_subset_add_left (singleton_subset_iff.2 ht)))
  rw [card_union_of_disjoint hdisj, card_add_singleton X t] at this
  grind

/-- **Half-expansion.** If `T` contains `0` and generates `G`, and `R` is nonempty with
`R + T ≠ G`, then `#(R + T) - #R ≥ #T / 2`. -/
lemma card_le_two_mul_card_add_sub_card {R T : Finset G} (hT₀ : 0 ∈ T)
    (hT : AddSubgroup.closure (T : Set G) = ⊤) (hR : R.Nonempty) (hRT : R + T ≠ univ) :
    #T ≤ 2 * (#(R + T) - #R) := by
  have hRTN : #(R + T) + 1 ≤ Fintype.card G := by
    rw [← card_univ]
    exact card_lt_card (ssubset_univ_iff.2 hRT)
  obtain ⟨H, hH⟩ := exists_isAtom (k := 1) (S := T) ⟨R, hR.card_pos, hRTN⟩
  obtain ⟨h₀, hh₀⟩ := card_pos.1 hH.isFragment.isAdmissible.le_card
  have hH' := hH.add_singleton (-h₀)
  have h0 : (0 : G) ∈ H + {-h₀} :=
    mem_add.2 ⟨h₀, hh₀, -h₀, mem_singleton_self _, add_neg_cancel h₀⟩
  obtain ⟨K, hK⟩ := hH'.exists_addSubgroup h0
  obtain ⟨t, ht, htH⟩ := hH'.exists_mem_notMem h0 hT₀ hT
  grind [two_mul_card_le_card_add hK hT₀ ht htH, card_le_card (subset_add_right T h0),
    hH'.isFragment.le (F' := R) ⟨hR.card_pos, hRTN⟩, card_le_card (subset_add_left R hT₀)]

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
