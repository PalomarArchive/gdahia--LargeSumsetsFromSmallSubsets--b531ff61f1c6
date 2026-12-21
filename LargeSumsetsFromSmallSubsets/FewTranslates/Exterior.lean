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

/-- Averaging: some `b ∈ V` has at most `#X * #S / #V` points `a ∈ X` with `a + b ∈ S`. -/
private lemma exists_mul_card_filter_add_mem_le (S X : Finset G) {V : Finset G} (hV : V.Nonempty) :
    ∃ b ∈ V, #V * #(X.filter fun a ↦ a + b ∈ S) ≤ #X * #S := by
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := V)
    (fun a b ↦ a + b ∈ S)
  simp only [bipartiteAbove, bipartiteBelow] at hsum
  have hle (a : G) : #(V.filter fun b ↦ a + b ∈ S) ≤ #S := by
    refine card_le_card_of_injOn (a + ·) ?_ ?_
    · intro b hb
      obtain ⟨-, hb⟩ := mem_filter.1 hb
      exact hb
    · intro b _ b' _ h
      exact add_left_cancel h
  obtain ⟨b, hb, h⟩ := exists_le_of_sum_le hV (f := fun b ↦ #V * #(X.filter fun a ↦ a + b ∈ S))
    (g := fun _ ↦ #X * #S) (by
      rw [← mul_sum, ← hsum, sum_const, smul_eq_mul]
      gcongr
      exact (sum_le_card_nsmul _ _ _ fun a _ ↦ hle a).trans (by simp))
  exact ⟨b, hb, h⟩

/-- Adding the translate `X + {b}` to `S` adds `#X` points, less those `a` with `a + b ∈ S`. -/
private lemma add_card_le_card_union_add_singleton_add_card_filter (S X : Finset G) (b : G) :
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
  grind

/-- **Two greedy points.** If `2 * #S + #X ≤ #V`, then two points `b₁, b₂ ∈ V` give
`#S + #X ≤ #(S ∪ (X + {b₁, b₂}))`. -/
private lemma exists_card_add_le_card_union_add (S X : Finset G) {V : Finset G}
    (h : 2 * #S + #X ≤ #V) : ∃ P ⊆ V, #P ≤ 2 ∧ #S + #X ≤ #(S ∪ (X + P)) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨∅, empty_subset _, by simp, by simp⟩
  have hV : V.Nonempty := card_pos.1 (by have := hX.card_pos; grind)
  obtain ⟨b₁, hb₁, h₁⟩ := exists_mul_card_filter_add_mem_le S X hV
  obtain ⟨b₂, hb₂, h₂⟩ := exists_mul_card_filter_add_mem_le (S ∪ (X + {b₁})) X hV
  have e₁ := add_card_le_card_union_add_singleton_add_card_filter S X b₁
  have e₂ := add_card_le_card_union_add_singleton_add_card_filter (S ∪ (X + {b₁})) X b₂
  have hS₁ : #(S ∪ (X + {b₁})) ≤ #S + #X := by grw [card_union_le, card_add_singleton]
  refine ⟨{b₁, b₂}, insert_subset hb₁ (singleton_subset_iff.2 hb₂), card_le_two, ?_⟩
  rw [(by rw [insert_eq, add_union, union_assoc] :
    S ∪ (X + {b₁, b₂}) = S ∪ (X + {b₁}) ∪ (X + {b₂}))]
  have : (#(X.filter fun a ↦ a + b₁ ∈ S) + #(X.filter fun a ↦ a + b₂ ∈ S ∪ (X + {b₁}))) * #V ≤
      #X * #V := by nlinarith [Nat.mul_le_mul_left #X hS₁, Nat.mul_le_mul_left #X h]
  have := Nat.le_of_mul_le_mul_right this hV.card_pos
  grind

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
    obtain ⟨P, hP, hlow, hup⟩ := ih (by grind) (fun s hs ↦ hV s (mem_insert_of_mem hs))
    set S := S₀ ∪ T.biUnion fun t ↦ X t + P t with hS
    obtain ⟨Q, hQ, hQc, hQS⟩ := exists_card_add_le_card_union_add S (X t)
      ((by grind : 2 * #S + #(X t) ≤ 2 * M + #(X t)).trans (hV t (mem_insert_self t T)))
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
      grind
    · rw [hbi, union_left_comm, ← hS, union_comm]
      grw [card_union_le, card_add_le, hQc]
      grind

/-- The shift block of a point `a`: the index `t` of the block `[t * d, t * d + d - 1]` of shifts
sending `a` into `[i + j - 1, N - 1]`. -/
private def shiftBlock (i j : ℤ) (d : ℕ) (a : ℤ) : ℤ := (max 0 (i + j - 1 - a) + d - 1) / d

private lemma shiftBlock_nonneg {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) : 0 ≤ shiftBlock i j d a :=
  Int.ediv_nonneg (by have := le_max_left 0 (i + j - 1 - a); grind) (by positivity)

private lemma le_shiftBlock_mul {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) :
    i + j - 1 - a ≤ shiftBlock i j d a * d := by
  have h := Int.lt_ediv_add_one_mul_self (max 0 (i + j - 1 - a) + d - 1) (by grind : (0 : ℤ) < d)
  have hm := le_max_right 0 (i + j - 1 - a)
  rw [add_mul, one_mul] at h
  rw [shiftBlock]
  linarith

private lemma shiftBlock_mul_le {d : ℕ} (hd : d ≠ 0) (i j a : ℤ) :
    shiftBlock i j d a * d ≤ max 0 (i + j - 1 - a) + d - 1 :=
  Int.ediv_mul_le _ (by grind)

/-- A point `a ∈ [i + 2 * d, N - 2 * d - 1]` has its shift block in `[0, j / d)`, and the shift
block sends `a` into `[i + j - 1, N - 1]`. -/
private lemma shiftBlock_mem_Ico {i j N d : ℕ} (hd : d ≠ 0) (hdj : 2 * d ≤ j)
    (hN : i + j + 4 * d ≤ N) {a : ℤ} (ha : a ∈ Icc (i + 2 * d : ℤ) (N - 2 * d - 1)) :
    shiftBlock i j d a ∈ Ico 0 ((j / d : ℕ) : ℤ) ∧
      ∀ b ∈ Icc (shiftBlock i j d a * d) (shiftBlock i j d a * d + d - 1),
        a + b ∈ Icc (i + j - 1 : ℤ) (N - 1) := by
  rw [mem_Icc] at ha
  have h₁ := le_shiftBlock_mul hd i j a
  have h₂ := shiftBlock_mul_le hd i j a
  refine ⟨mem_Ico.2 ⟨shiftBlock_nonneg hd i j a, ?_⟩, ?_⟩
  · by_contra! hcon
    have : ((j / d : ℕ) : ℤ) * d ≤ shiftBlock i j d a * d := by gcongr
    have : (j : ℤ) < ((j / d : ℕ) : ℤ) * d + d := by
      exact_mod_cast (by grind [Nat.lt_mul_div_succ j (Nat.pos_of_ne_zero hd)] : j < j / d * d + d)
    grind
  · intro b hb
    have := mem_Icc.1 hb
    exact mem_Icc.2 ⟨by grind, by grind⟩

/-- A block `[t * d, t * d + d - 1]` with `0 ≤ t < j / d` lies in `[0, j - 1]`. -/
private lemma Icc_mul_subset_Icc {j d : ℕ} {t : ℤ} (ht : t ∈ Ico 0 ((j / d : ℕ) : ℤ)) :
    Icc (t * d) (t * d + d - 1) ⊆ Icc 0 (j - 1 : ℤ) := by
  obtain ⟨ht₀, ht⟩ := mem_Ico.1 ht
  refine Icc_subset_Icc (mul_nonneg ht₀ (by positivity)) ?_
  have : (t + 1) * d ≤ ((j / d : ℕ) : ℤ) * d := by gcongr; grind
  have : ((j / d : ℕ) : ℤ) * d ≤ j := by exact_mod_cast Nat.div_mul_le_self j d
  linarith

/-- A block `[t * d, t * d + d - 1] ⊆ [0, j - 1]` has `d` points, each in `B` or a hole of `B` in
`[0, j - 1]`. -/
private lemma le_card_inter_Icc_add_card_sdiff (B : Finset ℤ) {j d : ℕ} {t : ℤ}
    (hW : Icc (t * d) (t * d + d - 1) ⊆ Icc 0 (j - 1 : ℤ)) :
    d ≤ #(B ∩ Icc (t * d) (t * d + d - 1)) + #(Icc 0 (j - 1 : ℤ) \ B) := by
  have := card_le_card (sdiff_subset_sdiff hW (le_refl B))
  have h := card_sdiff_add_card_inter (Icc (t * d) (t * d + d - 1)) B
  rw [Int.card_Icc, (by ring : t * d + d - 1 + 1 - t * d = d), Int.toNat_natCast] at h
  rw [inter_comm]
  grind

/-- A set `E ⊆ [i, N - 1]` with `i + 4 * d ≤ N` splits into its points in `[N - 2 * d, N - 1]`,
in `[i, i + 2 * d - 1]` and in `[i + 2 * d, N - 2 * d - 1]`. -/
private lemma card_eq_card_inter_Icc_add {E : Finset ℤ} {i N d : ℕ}
    (hE : E ⊆ Icc (i : ℤ) (N - 1)) (hN : i + 4 * d ≤ N) :
    #E = #(E ∩ Icc (N - 2 * d : ℤ) (N - 1)) + #(E ∩ Icc (i : ℤ) (i + 2 * d - 1)) +
      #(E ∩ Icc (i + 2 * d : ℤ) (N - 2 * d - 1)) := by
  rw [← card_union_of_disjoint, ← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_union, mem_inter, mem_Icc]
    constructor
    · intro ha
      have := mem_Icc.1 (hE ha)
      simp only [ha, true_and]
      grind
    · rintro ((⟨ha, -⟩ | ⟨ha, -⟩) | ⟨ha, -⟩) <;> exact ha
  · rw [disjoint_left]
    intro a ha ha'
    simp only [mem_union, mem_inter, mem_Icc] at ha ha'
    grind
  · rw [disjoint_left]
    intro a ha ha'
    simp only [mem_inter, mem_Icc] at ha ha'
    grind

/-- The points of `E` in `[N - 2 * d, N - 1]` and the translate by `j - 1` of its points in
`[i, i + 2 * d - 1]` are disjoint when `i + j + 4 * d ≤ N`. -/
private lemma card_inter_Icc_union_add_singleton (E : Finset ℤ) {i j N d : ℕ}
    (hN : i + j + 4 * d ≤ N) :
    #(E ∩ Icc (N - 2 * d : ℤ) (N - 1) ∪ (E ∩ Icc (i : ℤ) (i + 2 * d - 1) + {(j - 1 : ℤ)})) =
      #(E ∩ Icc (N - 2 * d : ℤ) (N - 1)) + #(E ∩ Icc (i : ℤ) (i + 2 * d - 1)) := by
  rw [card_union_of_disjoint, card_add_singleton]
  rw [disjoint_left]
  intro a ha ha'
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 ha'
  rw [mem_singleton] at hv
  subst hv
  obtain ⟨-, ha⟩ := mem_inter.1 ha
  obtain ⟨-, hu⟩ := mem_inter.1 hu
  grind

/-- Exterior sums. Let `E ⊆ [i, N - 1]` and let `B` contain `0` and `j - 1`, where
`2 * d ≤ j`, `i + j + 4 * d ≤ N` and `5 * #E + #([0, j - 1] \ B) ≤ d`. Then some `F ⊆ B` with
`#F ≤ 2 * (j / d) + 2` has `#E ≤ #((E + F) ∩ [i + j - 1, N - 1])`. -/
lemma exists_subset_card_le_card_inter_Icc {E B : Finset ℤ} {i j N d : ℕ} (hd : d ≠ 0)
    (hE : E ⊆ Icc (i : ℤ) (N - 1)) (h0 : 0 ∈ B) (hj1 : (j - 1 : ℤ) ∈ B) (hdj : 2 * d ≤ j)
    (hN : i + j + 4 * d ≤ N) (hh : 5 * #E + #(Icc 0 (j - 1 : ℤ) \ B) ≤ d) :
    ∃ F ⊆ B, #F ≤ 2 * (j / d) + 2 ∧ #E ≤ #((E + F) ∩ Icc (i + j - 1 : ℤ) (N - 1)) := by
  set EL := E ∩ Icc (N - 2 * d : ℤ) (N - 1)
  set ER := E ∩ Icc (i : ℤ) (i + 2 * d - 1)
  set E₀ := E ∩ Icc (i + 2 * d : ℤ) (N - 2 * d - 1)
  have hsumX : ∑ t ∈ Ico 0 ((j / d : ℕ) : ℤ), #(E₀.filter (shiftBlock i j d · = t)) = #E₀ :=
    (card_eq_sum_card_fiberwise fun a ha ↦ (shiftBlock_mem_Ico hd hdj hN (mem_inter.1 ha).2).1).symm
  have hEcard := card_eq_card_inter_Icc_add hE (by grind : i + 4 * d ≤ N)
  have hS₀card := card_inter_Icc_union_add_singleton E hN
  obtain ⟨P, hP, hlow, -⟩ := exists_le_card_union_biUnion_add
    (fun t ↦ E₀.filter (shiftBlock i j d · = t)) (fun t ↦ B ∩ Icc (t * d) (t * d + d - 1))
    (EL ∪ (ER + {(j - 1 : ℤ)})) (M := 2 * #E) (Ico 0 ((j / d : ℕ) : ℤ)) (by grind) (by
      intro t ht
      have := le_card_inter_Icc_add_card_sdiff B (Icc_mul_subset_Icc ht)
      have : #(E₀.filter (shiftBlock i j d · = t)) ≤ #E :=
        (card_le_card (filter_subset _ _)).trans (card_le_card inter_subset_left)
      grind)
  refine ⟨{0, (j - 1 : ℤ)} ∪ (Ico 0 ((j / d : ℕ) : ℤ)).biUnion P, union_subset (insert_subset h0
    (singleton_subset_iff.2 hj1)) (biUnion_subset.2 fun t ht ↦ (hP t ht).1.trans
      inter_subset_left), ?_, ?_⟩
  · grw [card_union_le, card_le_two, card_biUnion_le, sum_le_card_nsmul _ _ 2 fun t ht ↦
      (hP t ht).2, Int.card_Ico, smul_eq_mul, sub_zero, Int.toNat_natCast]
    grind
  rw [hEcard, ← hsumX, ← hS₀card]
  refine hlow.trans (card_le_card ?_)
  refine union_subset (union_subset ?_ ?_) ?_
  · intro a ha
    obtain ⟨haE, ha⟩ := mem_inter.1 ha
    rw [mem_Icc] at ha
    refine mem_inter.2 ⟨mem_add.2 ⟨a, haE, 0, mem_union_left _ (mem_insert_self _ _),
      add_zero a⟩, mem_Icc.2 ⟨by grind, by grind⟩⟩
  · intro s hs
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_add.1 hs
    rw [mem_singleton] at hv
    subst hv
    obtain ⟨haE, ha⟩ := mem_inter.1 ha
    rw [mem_Icc] at ha
    exact mem_inter.2 ⟨add_mem_add haE (mem_union_left _ (mem_insert_of_mem
      (mem_singleton_self _))), mem_Icc.2 ⟨by grind, by grind⟩⟩
  · intro s hs
    obtain ⟨t, ht, hs⟩ := mem_biUnion.1 hs
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    obtain ⟨haE, rfl⟩ := mem_filter.1 ha
    obtain ⟨hPV, -⟩ := hP _ ht
    obtain ⟨-, hbI⟩ := mem_inter.1 (hPV hb)
    obtain ⟨haE', ha₀⟩ := mem_inter.1 haE
    exact mem_inter.2 ⟨add_mem_add haE' (mem_union_right _ (mem_biUnion.2 ⟨_, ht, hb⟩)),
      (shiftBlock_mem_Ico hd hdj hN ha₀).2 b hbI⟩

end LargeSumsetsFromSmallSubsets.FewTranslates
