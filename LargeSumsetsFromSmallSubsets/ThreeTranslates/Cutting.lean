/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IntegerInverse
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Residues
import LargeSumsetsFromSmallSubsets.ThreeTranslates.Window
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# The cutting lemma

Let `B ⊆ [0, m]` in `ZMod p` contain `0` and `m`, with `6 * m ≤ p`, and let `#B ≤ #A`. If the
interval `μ + [-m, 5 * m - 1]` contains at most `(#B - 1) / 12` points of `A`, then some
`b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`.

Cut `ZMod p` at the arc `M = μ + [0, 4 * m - 1]`. The part of `A` outside `M` lies in the arc
`μ + [4 * m, p - 1]`, and its sums with `B` lie in `μ + [4 * m, p - 1 + m]`, which has
`p - 3 * m` elements. Lifting it to the integers keeps the sizes of these sums. The sums of the
part of `A` inside `M` are counted directly: only the points of `A` in the two arcs of length `m`
next to `M` can meet them. This reduces the lemma to the cutting lemma in the integers.

For Theorem 6 of Bollobás, Leader and Tiba with `72 * #A ≤ p`, the window comes from averaging:
on average over `μ`, the interval `μ + [-m, 5 * m - 1]` contains `6 * m * #A / p ≤ m / 12` points
of `A`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.liftIco`: the integers `z ∈ [c, d)` with
  `μ + z ∈ A`.

## Main statements

* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_le_card_add_three_of_card_inter_le`: the
  cutting lemma.
* `LargeSumsetsFromSmallSubsets.ThreeTranslates.exists_mul_card_inter_le`: some window
  `μ + [-m, 5 * m - 1]` has at most `6 * m * #A / p` points of `A`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets

namespace ThreeTranslates

/-- Each point of `A` lies in exactly `#S` of the translates `S + {μ}`. -/
private lemma sum_card_add_singleton_inter {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S A : Finset G) : ∑ μ, #((S + {μ}) ∩ A) = #S * #A := by
  simp only [card_add_singleton_inter]
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := S)
    (fun μ x ↦ x + μ ∈ A)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this, ← smul_eq_mul, ← sum_const]
  congr with x
  rw [← card_add_singleton A (-x)]
  congr 1
  ext μ
  simp [mem_add_singleton_iff_sub_mem, add_comm]

variable {p : ℕ}

/-- The integers `z ∈ [c, d)` with `μ + z ∈ A`: the lift of `A` to the integer interval `[c, d)`
around `μ`. -/
def liftIco (μ : ZMod p) (A : Finset (ZMod p)) (c d : ℤ) : Finset ℤ :=
  {z ∈ Ico c d | μ + z ∈ A}

variable {μ : ZMod p} {A : Finset (ZMod p)} {c d e z : ℤ}

@[simp]
private lemma mem_liftIco : z ∈ liftIco μ A c d ↔ (c ≤ z ∧ z < d) ∧ μ + z ∈ A := by
  simp [liftIco]

private lemma liftIco_subset : liftIco μ A c d ⊆ Ico c d :=
  filter_subset _ _

private lemma card_liftIco_add_card_liftIco (hcd : c ≤ d) (hde : d ≤ e) :
    #(liftIco μ A c d) + #(liftIco μ A d e) = #(liftIco μ A c e) := by
  rw [← card_union_of_disjoint (disjoint_left.2 (by simp; grind))]
  congr 1
  ext z
  simp only [mem_union, mem_liftIco]
  grind

private lemma injOn_add_intCast (μ : ZMod p) (c : ℤ) :
    Set.InjOn (fun z : ℤ ↦ μ + (z : ZMod p)) (Set.Ico c (c + p)) := by
  intro z hz w hw h
  exact NearCauchyDavenport.intCast_injOn_Ico p c hz hw (add_left_cancel h)

/-- Lifting to an interval of at most `p` integers keeps the number of points. -/
private lemma card_liftIco (hcd : d ≤ c + p) :
    #(liftIco μ A c d) = #(A ∩ (Ico c d).image fun z : ℤ ↦ μ + (z : ZMod p)) := by
  have hinj : Set.InjOn (fun z : ℤ ↦ μ + (z : ZMod p)) (liftIco μ A c d) := by
    refine (injOn_add_intCast μ c).mono ?_
    intro z hz
    have := mem_Ico.1 (liftIco_subset hz)
    simp only [Set.mem_Ico]
    grind
  rw [← card_image_of_injOn hinj]
  congr 1
  ext u
  simp only [mem_image, mem_liftIco, mem_inter, mem_Ico]
  grind

private lemma image_Ico_add_intCast_eq_univ [NeZero p] (μ : ZMod p) (c : ℤ) :
    (Ico c (c + p)).image (fun z : ℤ ↦ μ + (z : ZMod p)) = univ := by
  refine eq_univ_of_card _ ?_
  rw [card_image_of_injOn (by simpa using injOn_add_intCast μ c), Int.card_Ico, ZMod.card]
  grind

private lemma image_range_eq_image_Ico (x : ZMod p) (c : ℤ) (n : ℕ) :
    (range n).image (fun i : ℕ ↦ x + i) =
      (Ico c (c + n)).image fun z : ℤ ↦ x - c + (z : ZMod p) := by
  ext u
  simp only [mem_image, mem_range, mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨c + i, by grind, by push_cast; ring⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z - c).toNat, by grind, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by grind)]
    push_cast
    ring

private lemma intCast_sub_natCast_self (z : ℤ) : ((z - p : ℤ) : ZMod p) = z := by
  simp

/-- An interval of `n ≤ p` residues has `n` points. -/
lemma card_image_range_add_natCast (x : ZMod p) {n : ℕ} (hn : n ≤ p) :
    #((range n).image fun i : ℕ ↦ x + i) = n := by
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact CharP.natCast_injOn_Iio (ZMod p) p (Set.mem_Iio.2 (by grind))
    (Set.mem_Iio.2 (by grind)) (add_left_cancel h)

lemma card_image_range_natCast {n : ℕ} (hn : n ≤ p) :
    #((range n).image fun i : ℕ ↦ (i : ZMod p)) = n := by
  simpa using card_image_range_add_natCast 0 hn

variable {m : ℕ}

/-- A set `B ⊆ [0, m]` of residues, `m < p`, has as many points as its lift to `[0, m]`. -/
private lemma card_liftIco_zero_eq_card {B : Finset (ZMod p)}
    (hB : B ⊆ (range (m + 1)).image fun i : ℕ ↦ (i : ZMod p)) (hmp : m < p) :
    #(liftIco 0 B 0 (m + 1)) = #B := by
  rw [card_liftIco (by grind), inter_eq_left.2]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (hB hb)
  exact mem_image.2 ⟨i, by simp only [mem_range] at hi; simp only [mem_Ico]; grind, by simp⟩

/-- The lifts of `A` to `[k, p - 1]` and to `[0, k - 1]` have `#A` points together. -/
private lemma card_liftIco_add_card_liftIco_eq_card [NeZero p] (hk : 0 ≤ c) (hkp : c ≤ p) :
    #(liftIco μ A c p) + #(liftIco μ A 0 c) = #A := by
  rw [add_comm, card_liftIco_add_card_liftIco hk hkp, card_liftIco (by grind),
    ← zero_add (p : ℤ), image_Ico_add_intCast_eq_univ, inter_univ]

/-- The lifts of `A` to the arcs `μ + [0, 4 * m - 1]`, `μ + [-m, -1]` and
`μ + [4 * m, 5 * m - 1]` have together as many points as `A` has in `μ + [-m, 5 * m - 1]`. -/
private lemma card_liftIco_add_card_union_le (hmp : 6 * m ≤ p) :
    #(liftIco μ A 0 (4 * m)) + #(liftIco μ A (-m) 0 ∪ liftIco μ A (4 * m) (5 * m)) ≤
      #(A ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) := by
  rw [card_union_of_disjoint (disjoint_left.2 (by simp; grind)), ← add_assoc,
    add_comm #(liftIco μ A 0 (4 * m)), card_liftIco_add_card_liftIco (by grind) (by grind),
    card_liftIco_add_card_liftIco (by grind) (by grind), card_liftIco (by grind),
    image_range_eq_image_Ico _ (-m)]
  simp only [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, sub_add_cancel]
  grind

variable {B X E W : Finset ℤ}

/-- Locality. Let `6 * m ≤ p`, `X ⊆ [4 * m, p - 1]`, `E ⊆ [0, 4 * m - 1]` and `B ⊆ [0, m]`.
If `W` contains the lifts of `A` to `[-m, -1]` and `[4 * m, 5 * m - 1]`, a point of `E + B`
outside `W + B` is not congruent to a point of `X + B` modulo `p`. -/
private lemma add_intCast_ne_of_mem_sdiff (hmp : 6 * m ≤ p) (hX : X ⊆ liftIco μ A (4 * m) p)
    (hE : E ⊆ Ico 0 (4 * m : ℤ)) (hW : liftIco μ A (-m) 0 ∪ liftIco μ A (4 * m) (5 * m) ⊆ W)
    (hB : B ⊆ Icc 0 (m : ℤ)) {u v : ℤ} (hu : u ∈ (E + B) \ (W + B)) (hv : v ∈ X + B) :
    μ + (u : ZMod p) ≠ μ + v := by
  intro huv
  replace huv := add_left_cancel huv
  obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hv
  obtain ⟨hu, hu'⟩ := mem_sdiff.1 hu
  obtain ⟨e, he, b, hb, rfl⟩ := mem_add.1 hu
  have := mem_Icc.1 (hB hb)
  have := mem_Icc.1 (hB hb')
  have := mem_Ico.1 (hE he)
  obtain ⟨ha, haA⟩ := mem_liftIco.1 (hX ha)
  apply hu'
  obtain hv | hv := lt_or_ge (a + b') p
  · have := NearCauchyDavenport.intCast_injOn_Ico p 0 (x₁ := e + b) (x₂ := a + b')
      (by simp only [Set.mem_Ico]; grind) (by simp only [Set.mem_Ico]; grind) huv
    exact mem_add.2 ⟨a, hW (mem_union_right _ (by simp only [mem_liftIco]; grind)), b', hb',
      by grind⟩
  · rw [← intCast_sub_natCast_self (a + b')] at huv
    have := NearCauchyDavenport.intCast_injOn_Ico p 0 (x₁ := e + b) (x₂ := a + b' - p)
      (by simp only [Set.mem_Ico]; grind) (by simp only [Set.mem_Ico]; grind) huv
    refine mem_add.2 ⟨a - p, hW (mem_union_left _ ?_), b', hb', by grind⟩
    simp only [mem_liftIco, intCast_sub_natCast_self]
    exact ⟨by grind, haA⟩

/-- Lifting and locality. Let `6 * m ≤ p`, let `X ⊆ [4 * m, p - 1]` and
`E ⊆ [0, 4 * m - 1]` be lifts of parts of `A` around `μ`, and let `W` contain the lifts of `A` to
`[-m, -1]` and `[4 * m, 5 * m - 1]`. For `B ⊆ [0, m]`, the sums `X + B` keep their size modulo `p`,
and the sums in `E + B` outside `W + B` are further sums of `A`. -/
private lemma card_add_add_card_sdiff_le_card_add (hmp : 6 * m ≤ p)
    (hX : X ⊆ liftIco μ A (4 * m) p) (hE : E ⊆ liftIco μ A 0 (4 * m))
    (hW : liftIco μ A (-m) 0 ∪ liftIco μ A (4 * m) (5 * m) ⊆ W) (hB : B ⊆ Icc 0 (m : ℤ)) :
    #(X + B) + #((E + B) \ (W + B)) ≤ #(A + B.image ((↑) : ℤ → ZMod p)) := by
  have hmem {Y : Finset ℤ} {c d u : ℤ} (hY : Y ⊆ liftIco μ A c d) (hu : u ∈ Y + B) :
      μ + (u : ZMod p) ∈ A + B.image ((↑) : ℤ → ZMod p) := by
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hu
    obtain ⟨-, hx⟩ := mem_liftIco.1 (hY hx)
    exact mem_add.2 ⟨_, hx, _, mem_image_of_mem _ hb, by push_cast; ring⟩
  have hU : Set.InjOn (fun z : ℤ ↦ μ + (z : ZMod p)) (X + B : Finset ℤ) := by
    refine (injOn_add_intCast μ (4 * m)).mono ?_
    intro u hu
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hu
    have := mem_Icc.1 (hB hb)
    have := mem_liftIco.1 (hX hx)
    simp only [Set.mem_Ico]
    grind
  have hV : Set.InjOn (fun z : ℤ ↦ μ + (z : ZMod p)) ((E + B) \ (W + B) : Finset ℤ) := by
    refine (injOn_add_intCast μ 0).mono ?_
    intro u hu
    obtain ⟨hu, -⟩ := mem_sdiff.1 hu
    obtain ⟨x, hx, b, hb, rfl⟩ := mem_add.1 hu
    have := mem_Icc.1 (hB hb)
    have := mem_liftIco.1 (hE hx)
    simp only [Set.mem_Ico]
    grind
  have hdisj : Disjoint ((X + B).image fun z : ℤ ↦ μ + (z : ZMod p))
      (((E + B) \ (W + B)).image fun z : ℤ ↦ μ + (z : ZMod p)) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
    obtain ⟨u, hu, huv⟩ := mem_image.1 hw'
    exact add_intCast_ne_of_mem_sdiff hmp hX (hE.trans liftIco_subset) hW hB hu hv huv
  rw [← card_image_of_injOn hU, ← card_image_of_injOn hV, ← card_union_of_disjoint hdisj]
  apply card_le_card
  intro w hw
  obtain hw | hw := mem_union.1 hw
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    exact hmem hX hu
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
    obtain ⟨hu, -⟩ := mem_sdiff.1 hu
    exact hmem hE hu

variable [Fact p.Prime]

/-- **The cutting lemma.** Let `6 * m ≤ p`, let `B ⊆ [0, m]` contain `0` and `m`, and let
`#B ≤ #A`. If the interval `μ + [-m, 5 * m - 1]` contains at most `(#B - 1) / 12` points of
`A`, then some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
lemma exists_le_card_add_three_of_card_inter_le {m : ℕ} (hm : 1 ≤ m)
    (hmp : 6 * m ≤ p) {A B : Finset (ZMod p)}
    (hB : B ⊆ (range (m + 1)).image fun i : ℕ ↦ (i : ZMod p)) (hB0 : 0 ∈ B)
    (hBm : (m : ZMod p) ∈ B) (hBA : #B ≤ #A) (μ : ZMod p)
    (hs : 12 * #(A ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) ≤ #B - 1) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) := by
  have hcardB := card_liftIco_zero_eq_card hB (by grind)
  have hcardA := card_liftIco_add_card_liftIco_eq_card (μ := μ) (A := A) (c := 4 * m)
    (by grind) (by grind)
  have hcardW := card_liftIco_add_card_union_le (μ := μ) (A := A) hmp
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h⟩ := exists_le_card_add_three_add_card_sdiff
    (X := liftIco μ A (4 * m) p) (E := liftIco μ A 0 (4 * m))
    (W := liftIco μ A (-m) 0 ∪ liftIco μ A (4 * m) (5 * m)) (by grind)
    (B := liftIco 0 B 0 (m + 1)) (by intro b hb; simp only [mem_liftIco] at hb; grind)
    (by simpa using hB0) (by simpa using hBm) liftIco_subset
    (union_subset_union liftIco_subset liftIco_subset) (by grind) (by grind)
  simp only [mem_liftIco, zero_add] at hb₁ hb₂ hb₃
  obtain ⟨hb₁I, hb₁⟩ := hb₁
  obtain ⟨hb₂I, hb₂⟩ := hb₂
  obtain ⟨hb₃I, hb₃⟩ := hb₃
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, ?_⟩
  have := card_add_add_card_sdiff_le_card_add (μ := μ) (A := A) hmp subset_rfl subset_rfl
    subset_rfl
    (B := {b₁, b₂, b₃}) (by grind)
  simp only [image_insert, image_singleton] at this
  grind

/-- Averaging over `μ`: the intervals `μ + [-m, 5 * m - 1]` contain `6 * m * #A` points of `A`
in total, so one of them contains at most `6 * m * #A / p` points of `A`. -/
lemma exists_mul_card_inter_le (A : Finset (ZMod p)) (hmp : 6 * m ≤ p) :
    ∃ μ : ZMod p, p * #(A ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) ≤ 6 * m * #A := by
  have hS (μ : ZMod p) : (range (6 * m)).image (fun i : ℕ ↦ μ - m + i) =
      (range (6 * m)).image (fun i : ℕ ↦ -(m : ZMod p) + i) + {μ} := by
    rw [add_singleton_eq_image, image_image]
    congr 1
    ext i
    simp only [Function.comp_apply]
    ring
  have hsum : ∑ μ : ZMod p, p * #(A ∩ (range (6 * m)).image fun i : ℕ ↦ μ - m + i) ≤
      ∑ _μ : ZMod p, 6 * m * #A := by
    simp only [hS, inter_comm A, ← mul_sum, sum_card_add_singleton_inter,
      card_image_range_add_natCast _ hmp, sum_const, card_univ, ZMod.card, smul_eq_mul]
    rw [mul_left_comm]
  obtain ⟨μ, -, hμ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨μ, hμ⟩

end ThreeTranslates

end LargeSumsetsFromSmallSubsets
