/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Exterior sums

Let `E` be a set of integers in `[i, N - 1]` and let `B` contain `0` and `j - 1` and miss few
points of `[0, j - 1]`, where `i + j + 4 * d ≤ N` and `5 * #E + #([0, j - 1] \ B) ≤ d`. Then
`2 * (j / d) + 2` points `F ⊆ B` give at least `#E` sums `E + F` in the exterior interval
`[i + j - 1, N - 1]`.

The points of `E` within `2 * d` of the ends of `[i, N - 1]` use the shifts `j - 1` and `0`. Every
other point `a` has a block `[t * d, t * d + d - 1]` of shifts sending it into the exterior
interval. For each block, two points chosen greedily, each avoiding the sums already counted for
most points, give as many new sums as the block has points of `E`.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_le_card_union_biUnion_add`: the greedy
  choice of two points in each block.
* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_subset_card_le_card_inter_Icc`: exterior sums.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.FewTranslates

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Averaging.** Some `b ∈ V` has at most `#X * #S / #V` points `a ∈ X` with `a + b ∈ S`. -/
lemma exists_mul_card_filter_add_mem_le (S X : Finset G) {V : Finset G} (hV : V.Nonempty) :
    ∃ b ∈ V, #V * #(X.filter fun a ↦ a + b ∈ S) ≤ #X * #S := by
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := V)
    (fun a b ↦ a + b ∈ S)
  simp only [bipartiteAbove, bipartiteBelow] at hsum
  have hle (a : G) : #(V.filter fun b ↦ a + b ∈ S) ≤ #S := by
    refine card_le_card_of_injOn (a + ·) ?_ ?_
    · intro b hb
      exact (mem_filter.1 hb).2
    · intro b _ b' _ h
      exact add_left_cancel h
  obtain ⟨b, hb, h⟩ := exists_le_of_sum_le hV (f := fun b ↦ #V * #(X.filter fun a ↦ a + b ∈ S))
    (g := fun _ ↦ #X * #S) (by
      rw [← mul_sum, ← hsum, sum_const, smul_eq_mul]
      gcongr
      exact (sum_le_card_nsmul _ _ _ fun a _ ↦ hle a).trans (by simp))
  exact ⟨b, hb, h⟩

/-- Adding the translate `X + {b}` to `S` adds `#X` points, less those `a` with `a + b ∈ S`. -/
lemma add_card_le_card_union_add_singleton_add_card_filter (S X : Finset G) (b : G) :
    #S + #X ≤ #(S ∪ (X + {b})) + #(X.filter fun a ↦ a + b ∈ S) := by
  have h := card_union_add_card_inter S (X + {b})
  rw [card_add_singleton] at h
  have : #(S ∩ (X + {b})) ≤ #(X.filter fun a ↦ a + b ∈ S) := by
    refine card_le_card_of_injOn (· - b) ?_ ?_
    · intro s hs
      obtain ⟨hsS, hsX⟩ := mem_inter.1 hs
      obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hsX
      rw [mem_singleton] at hb'
      subst hb'
      simpa [ha] using hsS
    · intro s _ s' _ h
      exact sub_left_injective h
  omega

/-- **Two greedy points.** If `2 * #S + #X ≤ #V`, then two points `b₁, b₂ ∈ V` give
`#S + #X ≤ #(S ∪ (X + {b₁, b₂}))`. -/
lemma exists_card_add_le_card_union_add (S X : Finset G) {V : Finset G}
    (h : 2 * #S + #X ≤ #V) : ∃ P ⊆ V, #P ≤ 2 ∧ #S + #X ≤ #(S ∪ (X + P)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  have hV : V.Nonempty := card_pos.1 (by have := hX.card_pos; omega)
  obtain ⟨b₁, hb₁, h₁⟩ := exists_mul_card_filter_add_mem_le S X hV
  obtain ⟨b₂, hb₂, h₂⟩ := exists_mul_card_filter_add_mem_le (S ∪ (X + {b₁})) X hV
  have e₁ := add_card_le_card_union_add_singleton_add_card_filter S X b₁
  have e₂ := add_card_le_card_union_add_singleton_add_card_filter (S ∪ (X + {b₁})) X b₂
  have hS₁ : #(S ∪ (X + {b₁})) ≤ #S + #X := by grw [card_union_le, card_add_singleton]
  refine ⟨{b₁, b₂}, insert_subset hb₁ (singleton_subset_iff.2 hb₂), card_le_two, ?_⟩
  rw [(by rw [insert_eq, add_union, union_assoc] :
    S ∪ (X + {b₁, b₂}) = S ∪ (X + {b₁}) ∪ (X + {b₂}))]
  have := Nat.mul_le_mul_left #X hS₁
  have := Nat.mul_le_mul_left #X h
  have : (#(X.filter fun a ↦ a + b₁ ∈ S) + #(X.filter fun a ↦ a + b₂ ∈ S ∪ (X + {b₁}))) * #V ≤
      #X * #V := by nlinarith
  have := Nat.le_of_mul_le_mul_right this hV.card_pos
  omega

/-- **Greedy choice over blocks.** Let `S₀` be a set, and for each block `t ∈ T` let `X t` be a set
and `V t` a set of candidate points. If `#S₀ + 2 * ∑ t ∈ T, #(X t) ≤ M` and
`2 * M + #(X t) ≤ #(V t)` for every block, then two points `P t ⊆ V t` in each block give
`#S₀ + ∑ t ∈ T, #(X t) ≤ #(S₀ ∪ ⋃ t ∈ T, (X t + P t))`. -/
lemma exists_le_card_union_biUnion_add {ι : Type*} (X V : ι → Finset G)
    (S₀ : Finset G) {M : ℕ} (T : Finset ι) (hM : #S₀ + 2 * ∑ t ∈ T, #(X t) ≤ M)
    (hV : ∀ t ∈ T, 2 * M + #(X t) ≤ #(V t)) :
    ∃ P : ι → Finset G, (∀ t ∈ T, P t ⊆ V t ∧ #(P t) ≤ 2) ∧
      #S₀ + ∑ t ∈ T, #(X t) ≤ #(S₀ ∪ T.biUnion fun t ↦ X t + P t) ∧
      #(S₀ ∪ T.biUnion fun t ↦ X t + P t) ≤ #S₀ + 2 * ∑ t ∈ T, #(X t) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩
  | insert t T ht ih =>
    rw [sum_insert ht] at hM ⊢
    obtain ⟨P, hP, hlow, hup⟩ := ih (by omega) (fun s hs ↦ hV s (mem_insert_of_mem hs))
    set S := S₀ ∪ T.biUnion fun t ↦ X t + P t with hS
    obtain ⟨Q, hQ, hQc, hQS⟩ := exists_card_add_le_card_union_add S (X t)
      ((by omega : 2 * #S + #(X t) ≤ 2 * M + #(X t)).trans (hV t (mem_insert_self t T)))
    have hbi : (insert t T).biUnion (fun s ↦ X s + Function.update P t Q s) =
        (X t + Q) ∪ T.biUnion fun s ↦ X s + P s := by
      rw [biUnion_insert, Function.update_self]
      congr 1
      refine biUnion_congr rfl ?_
      intro s hs
      rw [Function.update_of_ne (by rintro rfl; exact ht hs)]
    refine ⟨Function.update P t Q, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_insert.1 hs with rfl | hs'
      · rw [Function.update_self]
        exact ⟨hQ, hQc⟩
      · rw [Function.update_of_ne (by rintro rfl; exact ht hs')]
        exact hP s hs'
    · rw [hbi, union_left_comm, ← hS, union_comm]
      omega
    · rw [hbi, union_left_comm, ← hS, union_comm]
      grw [card_union_le, card_add_le, hQc]
      omega

/-- The shift block of a point `a`: the index `t` of the block `[t * d, t * d + d - 1]` of shifts
sending `a` into `[i + j - 1, N - 1]`. -/
def shiftBlock (i j : ℤ) (d : ℕ) (a : ℤ) : ℤ := (max 0 (i + j - 1 - a) + d - 1) / d

lemma shiftBlock_nonneg {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) : 0 ≤ shiftBlock i j d a :=
  Int.ediv_nonneg (by have := le_max_left 0 (i + j - 1 - a); omega) (by positivity)

lemma le_shiftBlock_mul {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) :
    i + j - 1 - a ≤ shiftBlock i j d a * d := by
  have h := Int.lt_ediv_add_one_mul_self (max 0 (i + j - 1 - a) + d - 1) (by omega : (0 : ℤ) < d)
  have hm := le_max_right 0 (i + j - 1 - a)
  rw [add_mul, one_mul] at h
  rw [shiftBlock]
  linarith

lemma shiftBlock_mul_le {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) :
    shiftBlock i j d a * d ≤ max 0 (i + j - 1 - a) + d - 1 :=
  Int.ediv_mul_le _ (by omega)

/-- **Exterior sums.** Let `E ⊆ [i, N - 1]` and let `B` contain `0` and `j - 1`, where
`2 * d ≤ j`, `i + j + 4 * d ≤ N` and `5 * #E + #([0, j - 1] \ B) ≤ d`. Then some `F ⊆ B` with
`#F ≤ 2 * (j / d) + 2` has `#E ≤ #((E + F) ∩ [i + j - 1, N - 1])`. -/
theorem exists_subset_card_le_card_inter_Icc {E B : Finset ℤ} {i j N d : ℕ} (hd : d ≠ 0)
    (hE : E ⊆ Icc (i : ℤ) (N - 1)) (h0 : 0 ∈ B) (hj1 : (j - 1 : ℤ) ∈ B) (hdj : 2 * d ≤ j)
    (hN : i + j + 4 * d ≤ N) (hh : 5 * #E + #(Icc 0 (j - 1 : ℤ) \ B) ≤ d) :
    ∃ F ⊆ B, #F ≤ 2 * (j / d) + 2 ∧ #E ≤ #((E + F) ∩ Icc (i + j - 1 : ℤ) (N - 1)) := by
  set EL := E ∩ Icc (N - 2 * d : ℤ) (N - 1) with hEL
  set ER := E ∩ Icc (i : ℤ) (i + 2 * d - 1) with hER
  set E₀ := E ∩ Icc (i + 2 * d : ℤ) (N - 2 * d - 1) with hE₀
  set q : ℤ := ((j / d : ℕ) : ℤ) with hq
  have hqd : q * d ≤ j := by
    rw [hq]
    exact_mod_cast Nat.div_mul_le_self j d
  have hqd' : (j : ℤ) < q * d + d := by
    have := Nat.lt_mul_div_succ j (Nat.pos_of_ne_zero hd)
    rw [hq]
    push_cast
    nlinarith
  set τ := shiftBlock (i : ℤ) j d with hτ
  set X : ℤ → Finset ℤ := fun t ↦ E₀.filter (τ · = t) with hX
  set V : ℤ → Finset ℤ := fun t ↦ B ∩ Icc (t * d) (t * d + d - 1) with hV
  have hτq : ∀ a ∈ E₀, τ a ∈ Ico 0 q ∧ Icc (τ a * d) (τ a * d + d - 1) ⊆ Icc 0 (j - 1 : ℤ) ∧
      ∀ b ∈ Icc (τ a * d) (τ a * d + d - 1), a + b ∈ Icc (i + j - 1 : ℤ) (N - 1) := by
    intro a ha
    have ha := mem_Icc.1 (mem_inter.1 ha).2
    have h₁ : i + j - 1 - a ≤ τ a * d := le_shiftBlock_mul hd i j a
    have h₂ : τ a * d ≤ max 0 (i + j - 1 - a) + d - 1 := shiftBlock_mul_le hd i j a
    have h₃ : 0 ≤ τ a := shiftBlock_nonneg hd i j a
    have hlt : τ a < q := by
      by_contra! hcon
      have : q * d ≤ τ a * d := by gcongr
      omega
    refine ⟨mem_Ico.2 ⟨h₃, hlt⟩, ?_, ?_⟩
    · intro b hb
      have := mem_Icc.1 hb
      exact mem_Icc.2 ⟨by nlinarith, by omega⟩
    · intro b hb
      have := mem_Icc.1 hb
      exact mem_Icc.2 ⟨by omega, by omega⟩
  have hsumX : ∑ t ∈ Ico 0 q, #(X t) = #E₀ :=
    (card_eq_sum_card_fiberwise fun a ha ↦ (hτq a ha).1).symm
  have hEcard : #E = #EL + #ER + #E₀ := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · congr 1
      ext a
      simp only [hEL, hER, hE₀, mem_union, mem_inter, mem_Icc]
      constructor
      · intro ha
        have := mem_Icc.1 (hE ha)
        simp only [ha, true_and]
        omega
      · rintro ((⟨ha, -⟩ | ⟨ha, -⟩) | ⟨ha, -⟩) <;> exact ha
    · rw [disjoint_left]
      intro a ha ha'
      simp only [hEL, hER, hE₀, mem_union, mem_inter, mem_Icc] at ha ha'
      omega
    · rw [disjoint_left]
      intro a ha ha'
      simp only [hEL, hER, mem_inter, mem_Icc] at ha ha'
      omega
  set S₀ := EL ∪ (ER + {(j - 1 : ℤ)}) with hS₀
  have hS₀card : #S₀ = #EL + #ER := by
    rw [card_union_of_disjoint, card_add_singleton]
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ha'
    rw [mem_singleton] at hv
    subst hv
    have := mem_Icc.1 (mem_inter.1 ha).2
    have := mem_Icc.1 (mem_inter.1 hu).2
    omega
  obtain ⟨P, hP, hlow, -⟩ := exists_le_card_union_biUnion_add X V S₀ (M := 2 * #E) (Ico 0 q)
    (by omega) (by
      intro t ht
      have ht := mem_Ico.1 ht
      have hW : Icc (t * d) (t * d + d - 1) ⊆ Icc 0 (j - 1 : ℤ) := by
        refine Icc_subset_Icc (mul_nonneg ht.1 (by positivity)) ?_
        have : (t + 1) * d ≤ q * d := by gcongr; omega
        linarith
      have hcard : d ≤ #(V t) + #(Icc 0 (j - 1 : ℤ) \ B) := by
        have := card_le_card (sdiff_subset_sdiff hW (le_refl B))
        have h2 := card_sdiff_add_card_inter (Icc (t * d) (t * d + d - 1)) B
        rw [Int.card_Icc, (by ring : t * d + d - 1 + 1 - t * d = d), Int.toNat_natCast] at h2
        simp only [hV]
        rw [inter_comm]
        omega
      have : #(X t) ≤ #E := (card_le_card (filter_subset _ _)).trans
        (card_le_card inter_subset_left)
      omega)
  refine ⟨{0, (j - 1 : ℤ)} ∪ (Ico 0 q).biUnion P, union_subset (insert_subset h0
    (singleton_subset_iff.2 hj1)) (biUnion_subset.2 fun t ht ↦ (hP t ht).1.trans
      inter_subset_left), ?_, ?_⟩
  · grw [card_union_le, card_le_two, card_biUnion_le, sum_le_card_nsmul _ _ 2 fun t ht ↦
      (hP t ht).2, Int.card_Ico, smul_eq_mul, sub_zero, Int.toNat_natCast]
    omega
  rw [hEcard, ← hsumX, ← hS₀card]
  refine hlow.trans (card_le_card ?_)
  refine union_subset (union_subset ?_ ?_) ?_
  · intro a ha
    have := mem_Icc.1 (mem_inter.1 ha).2
    refine mem_inter.2 ⟨mem_add.2 ⟨a, (mem_inter.1 ha).1, 0, mem_union_left _ (mem_insert_self _ _),
      add_zero a⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩
  · intro s hs
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.1 hs
    rw [mem_singleton] at hv
    subst hv
    have := mem_Icc.1 (mem_inter.1 ha).2
    exact mem_inter.2 ⟨add_mem_add (mem_inter.1 ha).1 (mem_union_left _ (mem_insert_of_mem
      (mem_singleton_self _))), mem_Icc.2 ⟨by omega, by omega⟩⟩
  · intro s hs
    obtain ⟨t, ht, hs⟩ := mem_biUnion.1 hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    obtain ⟨haE, rfl⟩ := mem_filter.1 ha
    have hbV := (hP _ ht).1 hb
    exact mem_inter.2 ⟨add_mem_add (mem_inter.1 haE).1 (mem_union_right _ (mem_biUnion.2
      ⟨_, ht, hb⟩)), (hτq a haE).2.2 b (mem_inter.1 hbV).2⟩

end LargeSumsetsFromSmallSubsets.FewTranslates
