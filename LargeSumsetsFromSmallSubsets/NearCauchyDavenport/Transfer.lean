/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Data.Int.Interval
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.IntegerInverse
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Lift
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Transferring the direction of a progression

If `X ⊆ ZMod p` lies in a progression of difference `d` with `h` holes and `S + X` is small, then
`S` lies in a progression of difference `d` with at most `3 * t + 4 * h` holes, where
`#(S + X) = #S + #X - 1 + t`. The proof lifts `S` and `X` to the integers, applies the
dense-summand lemma to the part of `S` that lifts without wrapping around, and controls the rest
of `S` by counting points of circular intervals.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_arithProg_of_subset_arithProg`: the
  weak transfer lemma.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

variable {p : ℕ} [Fact p.Prime] {d : ZMod p}

/-- **Circular intervals.** If the window `[r, r + L - 1]` has at most `H` residues outside the
residues of `[A, B]`, where `A ≤ r < A + p`, `H < L` and `B - A + 1 + H < p`, then `r` lies within
`H` of `[A, B]` modulo `p`. -/
lemma le_or_le_of_card_image_Icc_sdiff_le (a : ZMod p) (hd : d ≠ 0) {A B r : ℤ} {L H : ℕ}
    (hr : A ≤ r) (hrp : r < A + p) (hB : B - A + 1 + H < p) (hL : H < L)
    (h : #((Icc r (r + L - 1)).image (fun z : ℤ ↦ a + (z : ZMod p) * d) \
      (Icc A B).image (fun z : ℤ ↦ a + (z : ZMod p) * d)) ≤ H) :
    r + L ≤ B + H + 1 ∨ A + p ≤ r + H := by
  by_contra! hcon
  have hK : (Icc (max r (B + 1)) (min (r + L - 1) (A + p - 1))).image
      (fun z : ℤ ↦ a + (z : ZMod p) * d) ⊆ (Icc r (r + L - 1)).image
      (fun z : ℤ ↦ a + (z : ZMod p) * d) \ (Icc A B).image (fun z : ℤ ↦ a + (z : ZMod p) * d) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [mem_Icc] at hz
    refine mem_sdiff.2 ⟨mem_image_of_mem _ (mem_Icc.2 ⟨by omega, by omega⟩), ?_⟩
    intro hw
    obtain ⟨w, hw, hwz⟩ := mem_image.1 hw
    rw [mem_Icc] at hw
    have := affine_injOn a hd A ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hwz
    omega
  have := card_le_card hK
  rw [card_image_of_injOn ((affine_injOn a hd A).mono ?_), Int.card_Icc] at this
  · omega
  · intro z hz
    have := mem_Icc.1 hz
    exact ⟨by omega, by omega⟩

omit [Fact p.Prime] in
/-- A window `[r + c, r + c + L - 1]` lies in `{b + r * d} + X` except for the `L - #V` points
coming from the holes of `V` in `[c, c + L - 1]`, where `X` is the image of `V`. -/
lemma card_image_Icc_sdiff_le (a : ZMod p) {b : ZMod p} {V : Finset ℤ} {c r : ℤ} {L : ℕ}
    (hV : V ⊆ Icc c (c + L - 1)) {Y T : Finset (ZMod p)} (hY : b + (r : ZMod p) * d ∈ Y) :
    #((Icc (r + c) (r + c + L - 1)).image (fun z : ℤ ↦ a + b + (z : ZMod p) * d) \ T) ≤
      #((Y + V.image fun z : ℤ ↦ a + (z : ZMod p) * d) \ T) + (L - #V) := by
  have hsub : (Icc (r + c) (r + c + L - 1)).image (fun z : ℤ ↦ a + b + (z : ZMod p) * d) \ T ⊆
      (Y + V.image fun z : ℤ ↦ a + (z : ZMod p) * d) \ T ∪
        (Icc c (c + L - 1) \ V).image fun v : ℤ ↦ a + b + ((r + v : ℤ) : ZMod p) * d := by
    intro y hy
    obtain ⟨hy, hyT⟩ := mem_sdiff.1 hy
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [mem_Icc] at hz
    by_cases hzV : z - r ∈ V
    · refine mem_union_left _ (mem_sdiff.2 ⟨mem_add.2 ⟨_, hY, _, mem_image_of_mem _ hzV, ?_⟩, hyT⟩)
      push_cast
      ring
    · exact mem_union_right _
        (mem_image.2 ⟨z - r, mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hzV⟩, by simp⟩)
  grw [card_le_card hsub, card_union_le, card_image_le, card_sdiff_of_subset hV, Int.card_Icc]
  omega

/-- The integers `u < 0` of a set `U ⊆ [-L, ∞)` with `u + v ≠ c - 1` for all `v ∈ V`, where
`V ⊆ [c, c + L - 1]`, number at most `L - #V`. -/
lemma card_filter_neg_add_card_le {U V : Finset ℤ} {c : ℤ} {L : ℕ} (hV : V ⊆ Icc c (c + L - 1))
    (hUV : ∀ u ∈ U, ∀ v ∈ V, u + v ≠ c - 1) (hU : ∀ u ∈ U, -(L : ℤ) ≤ u) :
    #(U.filter (· < 0)) + #V ≤ L := by
  have hdisj : Disjoint (U.filter (· < 0)) (V.image (c - 1 - ·)) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu'
    exact hUV _ (mem_filter.1 hu).1 v hv (by ring)
  have hsub : U.filter (· < 0) ∪ V.image (c - 1 - ·) ⊆ Icc (-(L : ℤ)) (-1) := by
    refine union_subset ?_ ?_
    · intro u hu
      obtain ⟨hu, hu0⟩ := mem_filter.1 hu
      exact mem_Icc.2 ⟨hU u hu, by omega⟩
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
      have := mem_Icc.1 (hV hv)
      exact mem_Icc.2 ⟨by omega, by omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ sub_right_injective,
    Int.card_Icc] at this
  omega

/-- The weak transfer lemma in lifted form. Here `V ⊆ [c, c + L - 1]` contains `c`, with
`L = #V + h`, the set `U` lies in `[-L, p - L - 1]`, and `c - 1` is not a sum `u + v`. -/
lemma exists_arithProg_of_card_add_le_of_subset_Icc (a b : ZMod p) (hd : d ≠ 0) {U V : Finset ℤ}
    {c : ℤ} {L h t : ℕ} (hV : V ⊆ Icc c (c + L - 1)) (hc : c ∈ V) (hL : L = #V + h)
    (hU : U ⊆ Icc (-(L : ℤ)) (-L + (p - 1 : ℕ))) (hUV : ∀ u ∈ U, ∀ v ∈ V, u + v ≠ c - 1)
    (hsum : #(U.image (fun z : ℤ ↦ b + (z : ZMod p) * d) +
      V.image (fun z : ℤ ↦ a + (z : ZMod p) * d)) + 1 ≤ #U + #V + t)
    (hs : t + 2 * h + 3 ≤ #U) (hx : 2 * t + 2 * h + 2 ≤ #V)
    (hp : #U + #V + 2 * t + 3 * h ≤ p) :
    ∃ e, U.image (fun z : ℤ ↦ b + (z : ZMod p) * d) ⊆ arithProg e d (#U + 3 * t + 4 * h) := by
  have hj := card_filter_neg_add_card_le hV hUV fun u hu ↦ (mem_Icc.1 (hU hu)).1
  have hU' := card_filter_add_card_filter_not (s := U) (· < 0)
  set U' := U.filter fun u ↦ ¬ u < 0
  have hne : U'.Nonempty := card_pos.1 (by omega)
  set A := U'.min' hne
  set B := U'.max' hne
  have hAB : U' ⊆ Icc A B := fun u hu ↦ mem_Icc.2 ⟨min'_le _ _ hu, le_max' _ _ hu⟩
  have hcardAB := card_le_card hAB
  rw [Int.card_Icc] at hcardAB
  have hU'0 : U' ⊆ Icc 0 (0 + (p - L - 1 : ℕ)) := by
    intro u hu
    obtain ⟨hu, hu0⟩ := mem_filter.1 hu
    have := mem_Icc.1 (hU hu)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hV' : V ⊆ Icc c (c + (L - 1 : ℕ)) := by
    intro v hv
    have := mem_Icc.1 (hV hv)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hcard := card_image_add_image b a hd hU'0 hV' (by omega)
  have hsub : U'.image (fun z : ℤ ↦ b + (z : ZMod p) * d) +
      V.image (fun z : ℤ ↦ a + (z : ZMod p) * d) ⊆ U.image (fun z : ℤ ↦ b + (z : ZMod p) * d) +
      V.image (fun z : ℤ ↦ a + (z : ZMod p) * d) :=
    add_subset_add (image_subset_image (filter_subset _ _)) subset_rfl
  have hle := card_le_card hsub
  have hdense := sub_add_card_le_card_add_of_dense hV hc hAB (min'_mem _ _) (max'_mem _ _)
    (E := t + #(U.filter (· < 0))) (by omega) (by omega) (by omega) (by omega)
  refine ⟨b + (A - (t + 2 * h : ℕ) : ℤ) * d, ?_⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₁ := Int.emod_nonneg (u - A) hp0.ne'
  have h₂ := Int.emod_lt_of_pos (u - A) hp0
  have hr : ((A + (u - A) % p : ℤ) : ZMod p) = u := by
    push_cast [ZMod.intCast_mod]
    ring
  have hT : U'.image (fun z : ℤ ↦ b + (z : ZMod p) * d) +
      V.image (fun z : ℤ ↦ a + (z : ZMod p) * d) ⊆
      (Icc (A + c) (B + c + L - 1)).image fun z : ℤ ↦ a + b + (z : ZMod p) * d := by
    rw [add_comm a b, ← image_affine_add]
    refine image_subset_image ?_
    intro z hz
    obtain ⟨u', hu', v, hv, rfl⟩ := mem_add.1 hz
    have := mem_Icc.1 (hAB hu')
    have := mem_Icc.1 (hV hv)
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have hw := card_image_Icc_sdiff_le a hV
    (T := (Icc (A + c) (B + c + L - 1)).image fun z : ℤ ↦ a + b + (z : ZMod p) * d)
    (hr ▸ mem_image_of_mem _ hu : b + ((A + (u - A) % p : ℤ) : ZMod p) * d ∈
      U.image fun z : ℤ ↦ b + (z : ZMod p) * d)
  grw [card_le_card (sdiff_subset_sdiff subset_rfl hT), card_sdiff_of_subset hsub] at hw
  rcases le_or_le_of_card_image_Icc_sdiff_le (a + b) hd (A := A + c) (B := B + c + L - 1)
    (r := A + (u - A) % p + c) (L := L) (H := t + 2 * h) (by omega) (by omega) (by omega)
    (by omega) (by omega) with h₃ | h₃
  · rw [← hr]
    exact add_mul_mem_arithProg_of_le_of_lt b d (by omega) (by omega)
  · rw [← hr, (by simp : ((A + (u - A) % p : ℤ) : ZMod p) = ((A + (u - A) % p - p : ℤ) : ZMod p))]
    exact add_mul_mem_arithProg_of_le_of_lt b d (by omega) (by omega)

/-- **Weak transfer.** Let `X` lie in a progression of difference `d ≠ 0` and length `#X + h`, and
let `#(S + X) + 1 ≤ #S + #X + t`. If `t + 2 * h + 3 ≤ #S`, `2 * t + 2 * h + 2 ≤ #X` and
`#S + #X + 2 * t + 3 * h ≤ p`, then `S` lies in a progression of difference `d` and length
`#S + 3 * t + 4 * h`. -/
theorem exists_arithProg_of_subset_arithProg {S X : Finset (ZMod p)} {a : ZMod p} (hd : d ≠ 0)
    {h t : ℕ} (hX : X ⊆ arithProg a d (#X + h)) (hsum : #(S + X) + 1 ≤ #S + #X + t)
    (hs : t + 2 * h + 3 ≤ #S) (hx : 2 * t + 2 * h + 2 ≤ #X)
    (hp : #S + #X + 2 * t + 3 * h ≤ p) : ∃ e, S ⊆ arithProg e d (#S + 3 * t + 4 * h) := by
  have hN : #X + h - 1 < p := by omega
  have hSp : p - 1 < p := by omega
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := S + X) (t := univ)
    (by rw [card_univ, ZMod.card]; omega)
  obtain ⟨V, hV, rfl⟩ := exists_subset_Icc_image_eq (U := X) (c := 0) (N := #X + h - 1)
    (by rw [zero_add]; exact hX.trans (arithProg_subset_image_Icc a d _))
  rw [card_image_affine a hd hV hN] at hsum hx hp hV
  have hne : V.Nonempty := card_pos.1 (by omega)
  set c := V.min' hne
  have hc := mem_Icc.1 (hV (min'_mem V hne))
  have hcV : V ⊆ Icc c (c + (#V + (h - c.toNat) : ℕ) - 1) := by
    intro v hv
    have := mem_Icc.1 (hV hv)
    exact mem_Icc.2 ⟨min'_le _ _ hv, by omega⟩
  have hch := card_le_card hcV
  rw [Int.card_Icc] at hch
  set L := #V + (h - c.toNat)
  obtain ⟨U, hU, rfl⟩ := exists_subset_Icc_image_eq ((subset_univ S).trans
    (image_affine_Icc_eq_univ (w - a - ((c - 1 : ℤ) : ZMod p) * d) hd (-L)).ge)
  rw [card_image_affine _ hd hU hSp] at hsum hs hp ⊢
  have hUV : ∀ u ∈ U, ∀ v ∈ V, u + v ≠ c - 1 := by
    intro u hu v hv huv
    refine hw (mem_add.2 ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hv, ?_⟩)
    rw [(by omega : v = c - 1 - u)]
    push_cast
    ring
  obtain ⟨e, he⟩ := exists_arithProg_of_card_add_le_of_subset_Icc a _ hd (h := h - c.toNat) hcV
    (min'_mem V hne) rfl hU hUV hsum (by omega) (by omega) (by omega)
  exact ⟨e, he.trans (arithProg_mono (by omega))⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
