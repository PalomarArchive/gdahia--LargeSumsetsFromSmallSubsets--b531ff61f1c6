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
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Sums of a set of integers with three translates

Let `B ⊆ [0, m - 1]` be a set of `n` integers, let `X` be a finite set of integers, and let `t` be
the number of residue classes modulo `m` met by `X`. For `b` uniform in `B`, the expected size of
`X + {0, b, m}` is at least `#X + t + #X * max 0 (1 - t / n)`, and for `b₂, b₃` uniform in `B` the
expected size of `X + {0, b₂, b₃}` is at least `#X * (3 - 3 * t / n)`. Expectations are written
as sums over `B` multiplied by powers of `n`.

The proof adds the translates one at a time: a translate `X + {b}` adds every point whose residue
class is not yet covered, and for each `x ∈ X` few `b ∈ B` move `x` into a covered class, since
reduction modulo `m` is injective on `B`. The second bound holds for any additive map that is
injective on `B`; with the identity it bounds the sums of `X` with three translates outright.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.card_mul_add_add_mul_sub_le_sum_card_add`: the
  bound for `X + {0, b, m}`.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.three_mul_sq_mul_le_sum_sum_card_add`: the bound
  for `X + {0, b₂, b₃}`.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_le_card_add_three_of_subset_Icc`:
  Theorem 1 of Bollobás, Leader and Tiba for `B ⊆ [0, m]` with `0, m ∈ B`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.ThreeTranslates

section Group

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

lemma add_singleton_eq_image (X : Finset G) (b : G) : X + {b} = X.image (· + b) := by
  ext u
  simp only [mem_add, mem_singleton, exists_eq_left, mem_image]

lemma mem_add_singleton_iff_sub_mem {X : Finset G} {u b : G} : u ∈ X + {b} ↔ u - b ∈ X := by
  rw [add_singleton_eq_image, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨u - b, h, sub_add_cancel u b⟩

private lemma add_three_eq_union (X : Finset G) (a b c : G) :
    X + {a, b, c} = X + {a} ∪ (X + {b}) ∪ (X + {c}) := by
  rw [insert_eq, insert_eq, add_union, add_union, union_assoc]

lemma mem_add_three_iff {X : Finset G} {u a b c : G} :
    u ∈ X + {a, b, c} ↔ u - a ∈ X ∨ u - b ∈ X ∨ u - c ∈ X := by
  simp only [add_three_eq_union, mem_union, mem_add_singleton_iff_sub_mem, or_assoc]

private lemma card_filter_add_singleton (P : G → Prop) [DecidablePred P] (X : Finset G) (b : G) :
    #{y ∈ X + {b} | P y} = #{x ∈ X | P (x + b)} := by
  rw [add_singleton_eq_image, filter_image, card_image_of_injective _ (add_left_injective b)]

lemma card_add_singleton_inter (X S : Finset G) (b : G) :
    #((X + {b}) ∩ S) = #{x ∈ X | x + b ∈ S} := by
  rw [← filter_mem_eq_inter, card_filter_add_singleton]

omit [DecidableEq G] in
/-- Let `P` hold on `Z ⊆ V`. If every point `x + b`, `x ∈ X`, with `¬P (x + b)` lies in `V`, then
`V` has at least `#Z + #X` points, up to the number of `x ∈ X` with `P (x + b)`. -/
lemma card_add_card_le_card_add_card_filter (P : G → Prop) [DecidablePred P] {Z V X : Finset G}
    {b : G} (hZ : ∀ z ∈ Z, P z) (hZV : Z ⊆ V) (hXV : ∀ x ∈ X, ¬P (x + b) → x + b ∈ V) :
    #Z + #X ≤ #V + #{x ∈ X | P (x + b)} := by
  classical
  have h := card_filter_add_card_filter_not (s := X + {b}) P
  rw [card_filter_add_singleton, card_add_singleton] at h
  have hV : Z ∪ {y ∈ X + {b} | ¬P y} ⊆ V := by
    refine union_subset hZV ?_
    intro y hy
    rw [mem_filter, mem_add_singleton_iff_sub_mem] at hy
    obtain ⟨hyX, hyP⟩ := hy
    simpa using hXV (y - b) hyX (by simpa using hyP)
  have := card_le_card hV
  rw [card_union_of_disjoint (disjoint_left.2 (by grind))] at this
  grind

/-- Adding a translate `X + {b}` to a set `Z` on which `P` holds adds every point `x + b` with
`¬P (x + b)`. -/
private lemma card_add_card_le_card_union_add_singleton_add_card_filter (P : G → Prop)
    [DecidablePred P] {Z : Finset G} (hZ : ∀ z ∈ Z, P z) (X : Finset G) (b : G) :
    #Z + #X ≤ #(Z ∪ (X + {b})) + #{x ∈ X | P (x + b)} := by
  refine card_add_card_le_card_add_card_filter P hZ subset_union_left ?_
  intro x _ _
  simp_all [mem_add_singleton_iff_sub_mem]

omit [DecidableEq G] in
/-- If `π` is injective on `B`, then for each `x` at most `#T` elements `b ∈ B` have
`π (x + b) ∈ T`. -/
private lemma sum_card_filter_map_add_mem_le (π : G →+ H) {B : Finset G} (hπ : Set.InjOn π B)
    (X : Finset G) (T : Finset H) : ∑ b ∈ B, #{x ∈ X | π (x + b) ∈ T} ≤ #X * #T := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := B) (t := X)
    (fun b x ↦ π (x + b) ∈ T)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x _
  apply card_le_card_of_injOn (π <| x + ·)
  · intro b hb
    obtain ⟨-, hb⟩ := mem_filter.1 hb
    simpa using hb
  · intro b hb c hc h
    simp only [map_add, add_right_inj] at h
    obtain ⟨hb, -⟩ := mem_filter.1 hb
    obtain ⟨hc, -⟩ := mem_filter.1 hc
    exact hπ hb hc h

omit [DecidableEq H] in
/-- For each `x`, at most `#T` elements `b ∈ B` have `x + b ∈ T`. -/
lemma sum_card_filter_add_mem_le (B X T : Finset G) :
    ∑ b ∈ B, #{x ∈ X | x + b ∈ T} ≤ #X * #T :=
  sum_card_filter_map_add_mem_le (AddMonoidHom.id G) (Set.injOn_id _) X T

/-- Two random translates: if `π` is injective on `B`, then for `b₂, b₃` uniform in `B` the
expected size of `X + {0, b₂, b₃}` is at least `#X * (3 - 3 * #(X.image π) / #B)`. -/
lemma three_mul_sq_mul_le_sum_sum_card_add_of_injOn (π : G →+ H) {B : Finset G}
    (hπ : Set.InjOn π B) (X : Finset G) :
    3 * #B ^ 2 * #X ≤ ∑ b₂ ∈ B, ∑ b₃ ∈ B, #(X + {0, b₂, b₃}) + 3 * #B * #X * #(X.image π) := by
  have key (b₂ b₃ : G) : 3 * #X ≤ #(X + {0, b₂, b₃}) + #{x ∈ X | π (x + b₂) ∈ X.image π} +
      #{x ∈ X | π (x + b₃) ∈ (X ∪ (X + {b₂})).image π} := by
    have h₁ := card_add_card_le_card_union_add_singleton_add_card_filter (π · ∈ X.image π)
      (Z := X) (by grind) X b₂
    have h₂ := card_add_card_le_card_union_add_singleton_add_card_filter
      (π · ∈ (X ∪ (X + {b₂})).image π) (Z := X ∪ (X + {b₂})) (by grind) X b₃
    rw [add_three_eq_union, singleton_zero, add_zero]
    grind
  have h₃ (b₂ : G) : ∑ b₃ ∈ B, #{x ∈ X | π (x + b₃) ∈ (X ∪ (X + {b₂})).image π} ≤
      #X * (2 * #(X.image π)) := by
    grw [sum_card_filter_map_add_mem_le π hπ, image_union, image_add, image_singleton, two_mul,
      card_union_le, card_add_singleton]
  have := sum_le_sum fun b₂ (_ : b₂ ∈ B) ↦ sum_le_sum fun b₃ (_ : b₃ ∈ B) ↦ key b₂ b₃
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at this
  grw [sum_le_sum fun b₂ (_ : b₂ ∈ B) ↦ h₃ b₂, ← mul_sum,
    sum_card_filter_map_add_mem_le π hπ X (X.image π), sum_const, smul_eq_mul] at this
  linarith

/-- Some `b ∈ B` attains the average of `f` over `B`. -/
lemma exists_le_of_card_mul_le_sum {ι : Type*} {B : Finset ι} (hB : B.Nonempty) {f : ι → ℕ}
    {k : ℕ} (h : #B * k ≤ ∑ b ∈ B, f b) : ∃ b ∈ B, k ≤ f b :=
  exists_le_of_sum_le hB (by simpa [mul_comm] using h)

/-- Some pair `b₂, b₃ ∈ B` attains the average of `f` over `B ×ˢ B`. -/
lemma exists_le_of_card_sq_mul_le_sum_sum {ι : Type*} {B : Finset ι} (hB : B.Nonempty)
    {f : ι → ι → ℕ} {k : ℕ} (h : #B ^ 2 * k ≤ ∑ b₂ ∈ B, ∑ b₃ ∈ B, f b₂ b₃) :
    ∃ b₂ ∈ B, ∃ b₃ ∈ B, k ≤ f b₂ b₃ := by
  obtain ⟨b₂, hb₂, h₂⟩ := exists_le_of_card_mul_le_sum hB (k := #B * k) (by rwa [← mul_assoc, ← sq])
  obtain ⟨b₃, hb₃, h₃⟩ := exists_le_of_card_mul_le_sum hB h₂
  exact ⟨b₂, hb₂, b₃, hb₃, h₃⟩

/-- The conclusion of Theorem 1 is invariant under translation of `B`. -/
lemma exists_le_card_add_three_of_add_singleton {A B : Finset G} (c : G) {k : ℕ}
    (h : ∃ b₁ ∈ B + {c}, ∃ b₂ ∈ B + {c}, ∃ b₃ ∈ B + {c}, k ≤ #(A + {b₁, b₂, b₃})) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, k ≤ #(A + {b₁, b₂, b₃}) := by
  simp only [add_singleton_eq_image, mem_image] at h
  obtain ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, _, ⟨b₃, hb₃, rfl⟩, h⟩ := h
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, ?_⟩
  rwa [← card_add_singleton _ c, add_assoc, insert_eq, insert_eq, union_add, union_add,
    singleton_add_singleton, singleton_add_singleton, singleton_add_singleton, ← insert_eq,
    ← insert_eq]

end Group

section Int

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- In each residue class met by `X`, the largest element `z` of `X` gives a point `z + m` of
`(X + {m}) \ X`. -/
private lemma card_image_le_card_add_singleton_sdiff (π : ℤ →+ H) {m : ℤ} (hm : 0 < m)
    (hπm : π m = 0) (X : Finset ℤ) : #(X.image π) ≤ #((X + {m}) \ X) := by
  refine (card_le_card ?_).trans (card_image_le (s := (X + {m}) \ X) (f := π))
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
  obtain ⟨z, hz, hmax⟩ := exists_max_image {y ∈ X | π y = π x} id ⟨x, by simp [hx]⟩
  obtain ⟨hzX, hzπ⟩ := mem_filter.1 hz
  refine mem_image.2 ⟨z + m, mem_sdiff.2 ⟨by simp [add_singleton_eq_image, hzX], ?_⟩, ?_⟩
  · intro h
    have := hmax (z + m) (by simp [h, hπm, hzπ])
    simp only [id_eq, add_le_iff_nonpos_right] at this
    grind
  · simp [hπm, hzπ]

/-- One random translate, for an additive map `π` with `π m = 0` that is injective on `B`. -/
private lemma card_mul_add_add_mul_sub_le_sum_card_add_of_map_eq_zero (π : ℤ →+ H) {m : ℤ}
    (hm : 0 < m) (hπm : π m = 0) {B : Finset ℤ} (hπ : Set.InjOn π B) (X : Finset ℤ) :
    #B * (#X + #(X.image π)) + #X * (#B - #(X.image π)) ≤ ∑ b ∈ B, #(X + {0, b, m}) := by
  have key (b : ℤ) : #X + #(X.image π) ≤ #(X + {0, b, m}) ∧
      2 * #X + #(X.image π) ≤ #(X + {0, b, m}) + #{x ∈ X | π (x + b) ∈ X.image π} := by
    have h₀ : (X ∪ (X + {m})).image π = X.image π := by
      rw [image_union, image_add, image_singleton, hπm, singleton_zero, add_zero, union_self]
    have h₁ := card_add_card_le_card_union_add_singleton_add_card_filter
      (π · ∈ (X ∪ (X + {m})).image π) (fun z hz ↦ mem_image_of_mem π hz) X b
    have h₂ := card_image_le_card_add_singleton_sdiff π hm hπm X
    have h₃ : X ∪ (X + {m}) ∪ (X + {b}) = X + {0, b, m} := by
      rw [add_three_eq_union, singleton_zero, add_zero, union_right_comm]
    have h₄ : #(X ∪ (X + {m})) = #X + #((X + {m}) \ X) := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
    have := card_le_card (union_subset_left (subset_of_eq h₃))
    rw [h₀, h₃] at h₁
    grind
  have h₁ := sum_le_sum fun b (_ : b ∈ B) ↦ (key b).left
  have h₂ := sum_le_sum fun b (_ : b ∈ B) ↦ (key b).right
  have h₃ := sum_card_filter_map_add_mem_le π hπ X (X.image π)
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h₁ h₂
  obtain h | h := le_total #B #(X.image π)
  · rw [Nat.sub_eq_zero_of_le h, mul_zero, add_zero]
    linarith
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd, Nat.add_sub_cancel_left]
    rw [hd] at h₂
    nlinarith

variable {m : ℕ} {B : Finset ℤ}

private lemma injOn_intCast_of_subset_Ico (hB : B ⊆ Ico 0 (m : ℤ)) :
    Set.InjOn (Int.castAddHom (ZMod m)) B :=
  (CharP.intCast_injOn_Ico (ZMod m) m).mono fun _ hb ↦ by simpa using hB hb

/-- The integer lemma, first bound. Let `B ⊆ [0, m - 1]` and let `t` be the number of residue
classes modulo `m` met by `X`. For `b` uniform in `B`, the expected size of `X + {0, b, m}` is at
least `#X + t + #X * max 0 (1 - t / #B)`. -/
lemma card_mul_add_add_mul_sub_le_sum_card_add (hB : B ⊆ Ico 0 (m : ℤ)) (X : Finset ℤ) :
    #B * (#X + #(X.image ((↑) : ℤ → ZMod m))) + #X * (#B - #(X.image ((↑) : ℤ → ZMod m))) ≤
      ∑ b ∈ B, #(X + {0, b, (m : ℤ)}) := by
  obtain rfl | ⟨b, hb⟩ := B.eq_empty_or_nonempty
  · simp
  have := card_mul_add_add_mul_sub_le_sum_card_add_of_map_eq_zero (Int.castAddHom (ZMod m))
    (m := m) (by grind [hB hb]) (by simp) (injOn_intCast_of_subset_Ico hB) X
  rwa [Int.coe_castAddHom] at this

/-- In particular, the expected size of `X + {0, b, m}` is at least `#X + #B` when `#B ≤ #X` or
when `X` meets at least `#B` residue classes modulo `m`. -/
lemma card_mul_add_card_le_sum_card_add (hB : B ⊆ Ico 0 (m : ℤ)) {X : Finset ℤ}
    (h : #B ≤ #X ∨ #B ≤ #(X.image ((↑) : ℤ → ZMod m))) :
    #B * (#X + #B) ≤ ∑ b ∈ B, #(X + {0, b, (m : ℤ)}) := by
  grw [← card_mul_add_add_mul_sub_le_sum_card_add hB X]
  obtain h' | h' := le_total #B #(X.image ((↑) : ℤ → ZMod m))
  · grw [← h']
    grind
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h'
    rw [hd, Nat.add_sub_cancel_left]
    rw [hd] at h
    obtain h | h := h <;> nlinarith

/-- The integer lemma, second bound. Let `B ⊆ [0, m - 1]` and let `t` be the number of
residue classes modulo `m` met by `X`. For `b₂, b₃` uniform in `B`, the expected size of
`X + {0, b₂, b₃}` is at least `#X * (3 - 3 * t / #B)`. -/
lemma three_mul_sq_mul_le_sum_sum_card_add (hB : B ⊆ Ico 0 (m : ℤ)) (X : Finset ℤ) :
    3 * #B ^ 2 * #X ≤
      ∑ b₂ ∈ B, ∑ b₃ ∈ B, #(X + {0, b₂, b₃}) + 3 * #B * #X * #(X.image ((↑) : ℤ → ZMod m)) := by
  have := three_mul_sq_mul_le_sum_sum_card_add_of_injOn (Int.castAddHom (ZMod m))
    (injOn_intCast_of_subset_Ico hB) X
  rwa [Int.coe_castAddHom] at this

/-- **Theorem 1** of Bollobás, Leader and Tiba for `B ⊆ [0, m]` with `0, m ∈ B`: some
`b ∈ B \ {m}` has `#A + #B - 1 ≤ #(A + {0, b, m})`. -/
lemma exists_le_card_add_three_of_subset_Icc {A : Finset ℤ} (hB : B ⊆ Icc 0 (m : ℤ))
    (hB0 : 0 ∈ B) (hBm : (m : ℤ) ∈ B) (hBA : #B ≤ #A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  obtain rfl | hm := eq_or_ne m 0
  · refine ⟨0, hB0, 0, hB0, 0, hB0, ?_⟩
    have := card_le_card hB
    simp_all
  have hB' : B.erase (m : ℤ) ⊆ Ico 0 (m : ℤ) := by
    intro b hb
    have := hB (mem_of_mem_erase hb)
    grind
  have hcard := card_erase_of_mem hBm
  obtain ⟨b, hb, h⟩ := exists_le_of_card_mul_le_sum ⟨0, mem_erase.2 ⟨by grind, hB0⟩⟩
    (card_mul_add_card_le_sum_card_add hB' (X := A) (.inl (by grind)))
  exact ⟨0, hB0, b, mem_of_mem_erase hb, m, hBm, by grind⟩

end Int

end LargeSumsetsFromSmallSubsets.ThreeTranslates
