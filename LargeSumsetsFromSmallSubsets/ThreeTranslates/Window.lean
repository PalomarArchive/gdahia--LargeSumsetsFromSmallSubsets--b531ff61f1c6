/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Residues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The cutting lemma in the integers

Let `B ⊆ [0, m]` contain `0` and `m`, and put `n = #B - 1`. Let `X` be a finite set of integers,
let `E ⊆ [0, 4 * m - 1]` and let `W ⊆ [-m, -1] ∪ [4 * m, 5 * m - 1]` with
`12 * (#E + #W) ≤ n`. If `#B ≤ #X + #E`, then some `b₁, b₂, b₃ ∈ B` have
`#X + #E + #B - 1 ≤ #(X + B') + #((E + B') \ (W + B'))` for `B' = {b₁, b₂, b₃}`.

In the cutting lemma in `ZMod p`, `X` is the lift of the part of `A` outside an arc of length
`4 * m`, `E` the lift of the part inside, and `W` the lift of the part in the two neighboring arcs
of length `m`.

The triple is `{0, b, m}` for `b` uniform in `B \ {m}`, or `{0, b₂, b₃}` for `b₂, b₃` uniform in
`B \ {m}`, depending on the number `t` of residue classes modulo `m` met by `X`. The sums of `X`
are bounded by the integer lemma. For the triple `{0, b, m}`, three quarters of `E` are found
in `E ∪ (E + {m})` away from `W + {0, b, m}`, and almost all of `E + {b}` is new. For the triple
`{0, b₂, b₃}`, few points of `E + {0, b₂, b₃}` lie in `W + {0, b₂, b₃}`.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_le_card_add_three_add_card_sdiff`: the
  cutting lemma in the integers.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.ThreeTranslates

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {E W : Finset G}

/-- A point of `(E + {0, b₂, b₃}) ∩ (W + {0, b₂, b₃})` is `e + u = w + v` for two different
summands `u, v` of `{0, b₂, b₃}`. -/
lemma card_add_three_inter_le (hEW : Disjoint E W) (b₂ b₃ : G) :
    #((E + {0, b₂, b₃}) ∩ (W + {0, b₂, b₃})) ≤ #((W + {b₂}) ∩ E) + #((E + {b₂}) ∩ W) +
      (#((W + {b₃}) ∩ E) + #((E + {b₃}) ∩ W) + #((W + {b₃}) ∩ (E + {b₂})) +
        #((E + {b₃}) ∩ (W + {b₂}))) := by
  have hsub : (E + {0, b₂, b₃}) ∩ (W + {0, b₂, b₃}) ⊆ (W + {b₂}) ∩ E ∪ (E + {b₂}) ∩ W ∪
      ((W + {b₃}) ∩ E ∪ (E + {b₃}) ∩ W ∪ (W + {b₃}) ∩ (E + {b₂}) ∪ (E + {b₃}) ∩ (W + {b₂})) := by
    intro u hu
    have := disjoint_left.1 hEW
    simp only [mem_inter, mem_union, mem_add_three_iff, mem_add_singleton_iff_sub_mem,
      sub_zero] at hu ⊢
    grind
  grw [card_le_card hsub, card_union_le, card_union_le, card_union_le, card_union_le,
    card_union_le]

/-- **Two random translates of a sparse set.** If `E` and `W` are disjoint, then for `b₂, b₃`
uniform in `B` the expected size of `(E + {0, b₂, b₃}) \ (W + {0, b₂, b₃})` is at least
`#E * (3 - 3 * #E / #B - 6 * #W / #B)`. -/
lemma three_mul_sq_mul_le_sum_sum_card_add_sdiff (hEW : Disjoint E W) (B : Finset G) :
    3 * #B ^ 2 * #E ≤ ∑ b₂ ∈ B, ∑ b₃ ∈ B, #((E + {0, b₂, b₃}) \ (W + {0, b₂, b₃})) +
      3 * #B * #E ^ 2 + 6 * #B * #E * #W := by
  have hZb := three_mul_sq_mul_le_sum_sum_card_add_of_injOn (AddMonoidHom.id G) (B := B)
    (Set.injOn_id _) E
  rw [AddMonoidHom.coe_id, image_id] at hZb
  have h₁ : ∑ b ∈ B, (#((W + {b}) ∩ E) + #((E + {b}) ∩ W)) ≤ 2 * (#E * #W) := by
    simp only [card_add_singleton_inter, sum_add_distrib]
    have := sum_card_filter_add_mem_le B W E
    have := sum_card_filter_add_mem_le B E W
    linarith [mul_comm #W #E]
  have h₂ (b₂ : G) : ∑ b₃ ∈ B, (#((W + {b₃}) ∩ E) + #((E + {b₃}) ∩ W) +
      #((W + {b₃}) ∩ (E + {b₂})) + #((E + {b₃}) ∩ (W + {b₂}))) ≤ 4 * (#E * #W) := by
    simp only [card_add_singleton_inter, sum_add_distrib]
    have := sum_card_filter_add_mem_le B W E
    have := sum_card_filter_add_mem_le B E W
    have := sum_card_filter_add_mem_le B W (E + {b₂})
    have := sum_card_filter_add_mem_le B E (W + {b₂})
    rw [card_add_singleton] at *
    linarith [mul_comm #W #E]
  have h₃ (b₂ b₃ : G) : #(E + {0, b₂, b₃}) ≤ #((E + {0, b₂, b₃}) \ (W + {0, b₂, b₃})) +
      (#((W + {b₂}) ∩ E) + #((E + {b₂}) ∩ W)) + (#((W + {b₃}) ∩ E) + #((E + {b₃}) ∩ W) +
        #((W + {b₃}) ∩ (E + {b₂})) + #((E + {b₃}) ∩ (W + {b₂}))) := by
    rw [← card_sdiff_add_card_inter _ (W + {0, b₂, b₃})]
    grw [card_add_three_inter_le hEW]
    omega
  have h₄ (b₂ : G) : ∑ b₃ ∈ B, #(E + {0, b₂, b₃}) ≤
      ∑ b₃ ∈ B, #((E + {0, b₂, b₃}) \ (W + {0, b₂, b₃})) +
        #B * (#((W + {b₂}) ∩ E) + #((E + {b₂}) ∩ W)) + 4 * (#E * #W) := by
    grw [sum_le_sum fun b₃ (_ : b₃ ∈ B) ↦ h₃ b₂ b₃, sum_add_distrib, sum_add_distrib, h₂ b₂,
      sum_const, smul_eq_mul]
  have := sum_le_sum fun b₂ (_ : b₂ ∈ B) ↦ h₄ b₂
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
  grw [h₁] at this
  nlinarith

end Group

variable {m : ℕ} {B E W X : Finset ℤ}

/-- **Choice of a window.** Split `[0, 4 * m - 1]` into four windows of length `m`, and take a
window with at most `#E / 4` points of `E`. The points of `E` left of the window, moved by `m`, and
the points of `E` right of the window form a set `Y ⊆ [m, 4 * m - 1]` with `3 * #E ≤ 4 * #Y`. -/
lemma exists_subset_Ico_three_mul_card_le_four_mul_card (hm : m ≠ 0)
    (hE : E ⊆ Ico 0 (4 * m : ℤ)) :
    ∃ Y ⊆ E ∪ (E + {(m : ℤ)}), Y ⊆ Ico (m : ℤ) (4 * m) ∧ 3 * #E ≤ 4 * #Y ∧ #Y ≤ #E := by
  have hm' : (0 : ℤ) < m := by omega
  obtain ⟨k, hk, hkE⟩ : ∃ k ∈ Ico (0 : ℤ) 4, 4 * #{e ∈ E | e / m = k} ≤ #E := by
    refine exists_le_of_sum_le (by simp) ?_
    rw [← mul_sum, ← card_eq_sum_card_fiberwise, sum_const, Int.card_Ico, smul_eq_mul]
    · simp [mul_comm]
    · intro e he
      have := mem_Ico.1 (hE he)
      exact mem_Ico.2 ⟨Int.ediv_nonneg this.1 hm'.le, (Int.ediv_lt_iff_lt_mul hm').2 this.2⟩
  rw [mem_Ico] at hk
  have hL (e : ℤ) : e / m < k ↔ e < k * m := Int.ediv_lt_iff_lt_mul hm'
  have hR (e : ℤ) : k < e / m ↔ (k + 1) * m ≤ e := by
    rw [← Int.le_ediv_iff_mul_le hm']
    omega
  have hk₁ : 0 ≤ k * m := by nlinarith
  have hk₂ : k * m ≤ 3 * m := by nlinarith
  have hpart : #{e ∈ E | e / m < k} + #{e ∈ E | e / m = k} + #{e ∈ E | k < e / m} = #E := by
    rw [← card_union_of_disjoint (disjoint_filter.2 (by grind)), ← filter_or,
      ← card_union_of_disjoint (disjoint_filter.2 (by grind)), ← filter_or,
      filter_true_of_mem (by grind)]
  have hdisj : Disjoint ({e ∈ E | e / m < k} + {(m : ℤ)}) {e ∈ E | k < e / m} := by
    rw [disjoint_left]
    intro y hy hy'
    rw [mem_add_singleton_iff_sub_mem, mem_filter, hL] at hy
    rw [mem_filter, hR] at hy'
    linarith
  refine ⟨{e ∈ E | e / m < k} + {(m : ℤ)} ∪ {e ∈ E | k < e / m}, ?_, ?_, ?_⟩
  · intro y hy
    simp only [mem_union, mem_add_singleton_iff_sub_mem, mem_filter] at hy ⊢
    grind
  · intro y hy
    simp only [mem_union, mem_add_singleton_iff_sub_mem, mem_filter, hL, hR] at hy
    rw [mem_Ico]
    obtain ⟨hy, hy'⟩ | ⟨hy, hy'⟩ := hy <;> have := mem_Ico.1 (hE hy) <;> constructor <;> linarith
  · rw [card_union_of_disjoint hdisj, card_add_singleton]
    omega

/-- **One random translate of the middle part.** Let `E ⊆ [0, 4 * m - 1]` and
`W ⊆ [-m, -1] ∪ [4 * m, 5 * m - 1]`. For `b` uniform in `B ⊆ [0, m - 1]`, the expected size of
`(E + {0, b, m}) \ (W + {0, b, m})` is at least `(7 / 4 - (#E + #W) / #B) * #E`. -/
lemma seven_mul_card_mul_card_le_four_mul_sum_card_add_sdiff (hm : m ≠ 0)
    (hB : B ⊆ Ico 0 (m : ℤ)) (hE : E ⊆ Ico 0 (4 * m : ℤ))
    (hW : W ⊆ Ico (-m : ℤ) 0 ∪ Ico (4 * m : ℤ) (5 * m)) :
    7 * #B * #E ≤
      4 * ∑ b ∈ B, #((E + {0, b, (m : ℤ)}) \ (W + {0, b, (m : ℤ)})) + 4 * #E * (#E + #W) := by
  obtain ⟨Y, hYE, hYI, hY₁, hY₂⟩ := exists_subset_Ico_three_mul_card_le_four_mul_card hm hE
  have key (b : ℤ) (hb : b ∈ B) : #Y + #E ≤ #((E + {0, b, (m : ℤ)}) \ (W + {0, b, (m : ℤ)})) +
      #{e ∈ E | e + b ∈ Y ∪ W.image fun w ↦ if w < 0 then w + m else w} := by
    replace hb := mem_Ico.1 (hB hb)
    refine card_add_card_le_card_add_card_filter _ (fun y hy ↦ mem_union_left _ hy) ?_ ?_
    · intro y hy
      have h₁ := hYE hy
      have h₂ := mem_Ico.1 (hYI hy)
      simp only [mem_sdiff, mem_add_three_iff, mem_union, mem_add_singleton_iff_sub_mem,
        sub_zero] at h₁ ⊢
      refine ⟨by grind, ?_⟩
      rintro (h | h | h) <;> have := hW h <;> grind
    · intro e he hT
      have he' := mem_Ico.1 (hE he)
      simp only [mem_sdiff, mem_add_three_iff, sub_zero, add_sub_cancel_right]
      refine ⟨.inr (.inl he), ?_⟩
      rintro (h | h | h)
      · exact hT (mem_union_right _ (mem_image.2 ⟨e + b, h, by have := hW h; grind⟩))
      · have := hW h
        grind
      · exact hT (mem_union_right _ (mem_image.2 ⟨e + b - m, h, by have := hW h; grind⟩))
  have hT : #(Y ∪ W.image fun w ↦ if w < 0 then w + m else w) ≤ #E + #W := by
    grw [card_union_le, card_image_le, hY₂]
  have h₁ := sum_le_sum key
  have h₂ := sum_card_filter_add_mem_le B E (Y ∪ W.image fun w ↦ if w < 0 then w + m else w)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h₁
  have := Nat.mul_le_mul_left #B hY₁
  have := Nat.mul_le_mul_left #E hT
  nlinarith

/-- **Cases 1 and 2 of the cutting lemma.** If `#B + 4 * (#E + #W) ≤ 4 * t`, where `t` is the
number of residue classes modulo `m` met by `X`, then for `b` uniform in `B ⊆ [0, m - 1]` the
expected value of `#(X + {0, b, m}) + #((E + {0, b, m}) \ (W + {0, b, m}))` is at least
`#X + #E + #B`. -/
lemma card_mul_le_sum_card_add_add_card_add_sdiff (hm : m ≠ 0) (hB : B ⊆ Ico 0 (m : ℤ))
    (hE : E ⊆ Ico 0 (4 * m : ℤ)) (hW : W ⊆ Ico (-m : ℤ) 0 ∪ Ico (4 * m : ℤ) (5 * m))
    (hBA : #B < #X + #E) (hs : 12 * (#E + #W) ≤ #B)
    (ht : #B + 4 * (#E + #W) ≤ 4 * #(X.image ((↑) : ℤ → ZMod m))) :
    #B * (#X + #E + #B) ≤ ∑ b ∈ B,
      (#(X + {0, b, (m : ℤ)}) + #((E + {0, b, (m : ℤ)}) \ (W + {0, b, (m : ℤ)}))) := by
  have hc := seven_mul_card_mul_card_le_four_mul_sum_card_add_sdiff hm hB hE hW
  have hs' := Nat.mul_le_mul_left #E hs
  rw [sum_add_distrib]
  by_cases h : #B ≤ #X ∨ #B ≤ #(X.image ((↑) : ℤ → ZMod m))
  · have := card_mul_add_card_le_sum_card_add hB h
    nlinarith
  push Not at h
  have hZa := card_mul_add_add_mul_sub_le_sum_card_add hB X
  zify [h.2.le] at hZa hc hs' ht hBA hs h ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 h.1.le),
    mul_nonneg (sub_nonneg.2 (by linarith : 4 * ((#E : ℤ) + #W) ≤ 3 * #B))
      (sub_nonneg.2 hBA.le)]

/-- **Case 3 of the cutting lemma.** If `4 * t < #B + 4 * (#E + #W)`, where `t` is the number of
residue classes modulo `m` met by `X`, then for `b₂, b₃` uniform in `B ⊆ [0, m - 1]` the expected
value of `#(X + {0, b₂, b₃}) + #((E + {0, b₂, b₃}) \ (W + {0, b₂, b₃}))` is at least
`#X + #E + #B`. -/
lemma card_sq_mul_le_sum_sum_card_add_add_card_add_sdiff (hB : B ⊆ Ico 0 (m : ℤ))
    (hEW : Disjoint E W) (hBA : #B < #X + #E) (hs : 12 * (#E + #W) ≤ #B)
    (ht : 4 * #(X.image ((↑) : ℤ → ZMod m)) < #B + 4 * (#E + #W)) :
    #B ^ 2 * (#X + #E + #B) ≤ ∑ b₂ ∈ B, ∑ b₃ ∈ B,
      (#(X + {0, b₂, b₃}) + #((E + {0, b₂, b₃}) \ (W + {0, b₂, b₃}))) := by
  have hZb := three_mul_sq_mul_le_sum_sum_card_add hB X
  have hd := three_mul_sq_mul_le_sum_sum_card_add_sdiff hEW B
  simp only [sum_add_distrib]
  have h₁ : 3 * #X * #(X.image ((↑) : ℤ → ZMod m)) ≤ #B * #X := by nlinarith
  have h₂ : 2 * (3 * #E ^ 2 + 6 * #E * #W) ≤ #B * #E := by nlinarith
  have h₃ := Nat.mul_le_mul_left #B h₁
  have h₄ := Nat.mul_le_mul_left #B h₂
  have h₅ := Nat.mul_le_mul_left (#B ^ 2) hBA.le
  nlinarith

/-- **The cutting lemma in the integers.** Let `B ⊆ [0, m]` contain `0` and `m`, let
`E ⊆ [0, 4 * m - 1]` and `W ⊆ [-m, -1] ∪ [4 * m, 5 * m - 1]` with `12 * (#E + #W) ≤ #B - 1`, and
let `#B ≤ #X + #E`. Then some `b₁, b₂, b₃ ∈ B` have
`#X + #E + #B - 1 ≤ #(X + B') + #((E + B') \ (W + B'))` for `B' = {b₁, b₂, b₃}`. -/
lemma exists_le_card_add_three_add_card_sdiff (hm : m ≠ 0) (hB : B ⊆ Icc 0 (m : ℤ))
    (hB0 : 0 ∈ B) (hBm : (m : ℤ) ∈ B) (hE : E ⊆ Ico 0 (4 * m : ℤ))
    (hW : W ⊆ Ico (-m : ℤ) 0 ∪ Ico (4 * m : ℤ) (5 * m)) (hBA : #B ≤ #X + #E)
    (hs : 12 * (#E + #W) ≤ #B - 1) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #X + #E + #B - 1 ≤
      #(X + {b₁, b₂, b₃}) + #((E + {b₁, b₂, b₃}) \ (W + {b₁, b₂, b₃})) := by
  have hB' : B.erase (m : ℤ) ⊆ Ico 0 (m : ℤ) := by
    intro b hb
    have := hB (mem_of_mem_erase hb)
    grind
  have hcard := card_erase_of_mem hBm
  have hne : (B.erase (m : ℤ)).Nonempty := ⟨0, mem_erase.2 ⟨by omega, hB0⟩⟩
  have hEW : Disjoint E W := by
    rw [disjoint_left]
    intro e he hw
    have := hE he
    have := hW hw
    grind
  have hBA' : #(B.erase (m : ℤ)) < #X + #E := by
    have := card_pos.2 ⟨0, hB0⟩
    omega
  have hs' : 12 * (#E + #W) ≤ #(B.erase (m : ℤ)) := by omega
  by_cases ht : 4 * #(X.image ((↑) : ℤ → ZMod m)) < #(B.erase (m : ℤ)) + 4 * (#E + #W)
  · obtain ⟨b₂, hb₂, b₃, hb₃, h⟩ := exists_le_of_card_sq_mul_le_sum_sum hne
      (card_sq_mul_le_sum_sum_card_add_add_card_add_sdiff hB' hEW hBA' hs' ht)
    exact ⟨0, hB0, b₂, mem_of_mem_erase hb₂, b₃, mem_of_mem_erase hb₃, by omega⟩
  · obtain ⟨b, hb, h⟩ := exists_le_of_card_mul_le_sum hne
      (card_mul_le_sum_card_add_add_card_add_sdiff hm hB' hE hW hBA' hs' (by omega))
    exact ⟨0, hB0, b, mem_of_mem_erase hb, m, hBm, by omega⟩

end LargeSumsetsFromSmallSubsets.ThreeTranslates
