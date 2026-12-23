/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.ZMod
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Residues

/-!
# Few translates in `ℤ`

Theorems 1 and 2 of Bollobás, Leader and Tiba, *Large sumsets from small subsets*. If `A, B ⊆ ℤ`
are finite with `#B ≤ #A`, then some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`.
If only `α * #B ≤ #A`, then some `D ⊆ B` of at most `c α (1 / 2)` points has
`#A + #B - 1 ≤ #(A + D)`: when `#A < #B`, reduction modulo a large prime keeps the sizes of `A`,
`B` and their subsets, and Theorem 4 applies.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_le_card_add_three_of_card_le`: Theorem 1.
* `LargeSumsetsFromSmallSubsets.exists_subset_card_le_add_le_card_add_of_mul_card_le_int`:
  Theorem 2.
-/

@[expose] public section

open Finset
open scoped Pointwise
open LargeSumsetsFromSmallSubsets.ThreeTranslates

namespace LargeSumsetsFromSmallSubsets

/-- **Theorem 1** of Bollobás, Leader and Tiba. If `A, B ⊆ ℤ` are finite, `B` is nonempty and
`#B ≤ #A`, then some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_card_le {A B : Finset ℤ} (hB : B.Nonempty) (hBA : #B ≤ #A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  refine exists_le_card_add_three_of_add_singleton (-B.min' hB) ?_
  rw [← card_add_singleton B (-B.min' hB)] at hBA ⊢
  rw [add_singleton_eq_image] at hBA ⊢
  have h₂ : B.min' hB ≤ B.max' hB := min'_le_max' B hB
  apply exists_le_card_add_three_of_subset_Icc (m := (B.max' hB - B.min' hB).toNat) _ _ _ hBA
  · intro u hu
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
    have := B.min'_le b hb
    have := B.le_max' b hb
    grind
  · exact mem_image.2 ⟨_, B.min'_mem hB, by simp⟩
  · exact mem_image.2 ⟨_, B.max'_mem hB, by grind⟩

/-- A finite set of integers maps injectively to `ZMod p` when `p` exceeds twice the largest
absolute value of its elements. -/
private lemma injOn_intCast_of_natAbs_le {s : Finset ℤ} {N p : ℕ}
    (hs : ∀ x ∈ s, x.natAbs ≤ N) (hp : 2 * N < p) : Set.InjOn (fun x : ℤ ↦ (x : ZMod p)) s := by
  intro x hx y hy hxy
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
  have := hs x hx
  have := hs y hy
  have := Int.eq_zero_of_abs_lt_dvd hxy (by grind [abs_lt])
  grind

/-- Some prime `p ≥ 2 * (#A + #B)` makes the reduction modulo `p` injective on `A ∪ B`. -/
private lemma exists_prime_injOn_intCast (A B : Finset ℤ) :
    ∃ p, p.Prime ∧ 2 * (#A + #B) ≤ p ∧ Set.InjOn (Int.castAddHom (ZMod p)) ↑(A ∪ B) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (2 * (A ∪ B).sup Int.natAbs + 2 * (#A + #B) + 1)
  exact ⟨p, hp, by grind, injOn_intCast_of_natAbs_le (fun x hx ↦ le_sup (f := Int.natAbs) hx)
    (by grind)⟩

/-- Theorem 2 when `#A < #B`: reduce `A` and `B` modulo a large prime and apply Theorem 4. -/
private lemma exists_subset_card_le_add_le_card_add_of_card_lt {α : ℝ} (hα : 0 < α)
    {A B : Finset ℤ} (hAB : α * #B ≤ #A) (hAB' : #A < #B) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α (1 / 2) ∧ #A + #B - 1 ≤ #(A + D) := by
  obtain ⟨p, hp, hpAB, hinj⟩ := exists_prime_injOn_intCast A B
  have : Fact p.Prime := ⟨hp⟩
  have hA : #(A.image (Int.castAddHom (ZMod p))) = #A :=
    card_image_of_injOn (hinj.mono (coe_subset.2 subset_union_left))
  have hB : #(B.image (Int.castAddHom (ZMod p))) = #B :=
    card_image_of_injOn (hinj.mono (coe_subset.2 subset_union_right))
  have : (#A : ℝ) < #B := by exact_mod_cast hAB'
  have hα₁ : α ≤ 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α := ℝ) #B)]
  have : (2 * (#A + #B) : ℝ) ≤ p := by exact_mod_cast hpAB
  obtain ⟨D', hD'B, hD', hAD'⟩ := exists_subset_card_le_add_le_card_add (p := p) hα
    (by norm_num : (0 : ℝ) < 1 / 2) (A := A.image (Int.castAddHom (ZMod p)))
    (B := B.image (Int.castAddHom (ZMod p))) (by rwa [hA, hB])
    (by rw [hA, hB]; nlinarith [Nat.cast_nonneg (α := ℝ) #A]) (by rw [hA, hB]; linarith)
  obtain ⟨D, hDB, rfl⟩ := subset_image_iff.1 hD'B
  refine ⟨D, hDB, ?_, ?_⟩
  · rwa [card_image_of_injOn (hinj.mono (coe_subset.2 (hDB.trans subset_union_right)))] at hD'
  · rw [hA, hB, ← image_add] at hAD'
    exact hAD'.trans card_image_le

/-- **Theorem 2** of Bollobás, Leader and Tiba. Let `α > 0` and let `A, B ⊆ ℤ` be finite with
`B` nonempty and `α * #B ≤ #A`. Then some `D ⊆ B` of at most `c α (1 / 2)` points has
`#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add_of_mul_card_le_int {α : ℝ} (hα : 0 < α)
    {A B : Finset ℤ} (hB : B.Nonempty) (hAB : α * #B ≤ #A) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α (1 / 2) ∧ #A + #B - 1 ≤ #(A + D) := by
  obtain hBA | hAB' := le_or_gt #B #A
  · obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h⟩ := exists_le_card_add_three_of_card_le hB hBA
    refine ⟨{b₁, b₂, b₃}, by grind [insert_subset_iff], ?_, h⟩
    grw [card_le_three]
    grind [FewTranslates.le_c hα (by norm_num : (0 : ℝ) < 1 / 2)]
  exact exists_subset_card_le_add_le_card_add_of_card_lt hα hAB hAB'

end LargeSumsetsFromSmallSubsets
