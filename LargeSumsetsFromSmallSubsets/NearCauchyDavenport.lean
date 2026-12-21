/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Basic.Real.Basic
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Rectification
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Transfer
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Vosper
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Linarith.Frontend

/-!
# Near equality in the Cauchy-Davenport theorem

Corollary 24 of Bollobás, Leader and Tiba: for `β, γ > 0` there is `ε > 0` such that if
`A, B ⊆ ZMod p` have at least two elements, `#A + #B ≤ (1 - β) * p` and
`#(A + B) ≤ #A + #B - 1 + ε * min #A #B`, then `A` and `B` lie in arithmetic progressions of a
common difference with at most `γ * min #A #B` holes each. Here `ε = epsilon β γ`.

The proof follows a quantitative assertion: if `#(A + B) = #A + #B - 1 + t` with `t ≥ 1`,
`#B ≤ #A`, `#B ≥ 10 ^ 6 * t` and `p - #(A + B) ≥ 100 * t`, then `A` and `B` lie in progressions
of a common difference with at most `15 * t` and `63 * t` holes. A `100 * t`-atom of `A` has
doubling close to two by Petridis's minimal-growth argument and the Cauchy-Davenport theorem, so it
is rectified by `exists_arithProg_of_card_add_le`, and two applications of the weak transfer lemma
carry its direction to `A` and then to `B`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.epsilon β γ`: the constant
  `min (10⁻⁶) (min (β / 1000) (γ / 63))`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_subset_arithProg_of_card_add_eq`: the
  quantitative assertion.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_subset_arithProg_of_card_add_le`:
  Corollary 24.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

/-- **Petridis's minimal-growth argument.** Some nonempty `A₀ ⊆ A` has
`#(A₀ + X + X) * #A ^ 2 ≤ #(A + X) ^ 2 * #A₀`. -/
private lemma exists_subset_card_add_add_mul_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (X : Finset G) :
    ∃ A₀ ⊆ A, A₀.Nonempty ∧ #(A₀ + X + X) * #A ^ 2 ≤ #(A + X) ^ 2 * #A₀ := by
  obtain ⟨A₀, hA₀, hmin⟩ := exists_min_image (A.powerset.filter Finset.Nonempty)
    (fun A' ↦ (#(A' + X) : ℚ) / #A') ⟨A, by simp [hA]⟩
  obtain ⟨hA₀A, hA₀⟩ := by simpa using hA₀
  have hcross {A' : Finset G} (hA'A : A' ⊆ A) (hA' : A'.Nonempty) :
      #(A₀ + X) * #A' ≤ #(A' + X) * #A₀ := by
    have := hmin A' (by simp [hA'A, hA'])
    rw [div_le_div_iff₀ (by simpa using hA₀.card_pos) (by simpa using hA'.card_pos)] at this
    exact_mod_cast this
  have hP := Finset.pluennecke_petridis_inequality_add X (A := A₀) (B := X) (by
    intro A' hA'
    obtain rfl | hA'ne := A'.eq_empty_or_nonempty
    · simp
    · exact hcross (hA'.trans hA₀A) hA'ne)
  refine ⟨A₀, hA₀A, hA₀, le_of_mul_le_mul_right ?_ hA₀.card_pos⟩
  have hA := hcross subset_rfl hA
  rw [add_comm X A₀] at hP
  nlinarith [Nat.mul_le_mul hA hA, Nat.mul_le_mul_right (#A ^ 2) hP]

/-- The arithmetic step of the doubling estimate for the atom. -/
private lemma add_two_lt_of_mul_le {s m a R n t : ℕ} (h : s * a ^ 2 ≤ R ^ 2 * m)
    (hR : R + 1 ≤ a + n + t) (hm : m ≤ a) (hn : n ≤ 102 * t) (ha : 1000000 * t ≤ a)
    (ht : 1 ≤ t) : s + 2 < m + 2 * n + 3 * t := by
  by_contra! hc
  have hq : (R : ℤ) ≤ a + (n + t - 1 : ℤ) := by grind
  have hR0 : (0 : ℤ) ≤ R := by positivity
  have h₁ : ((m + 2 * (n + t - 1) + t : ℤ)) * a ^ 2 ≤ (a + (n + t - 1)) ^ 2 * m := by
    have : (R : ℤ) ^ 2 ≤ (a + (n + t - 1)) ^ 2 := by gcongr
    have : ((m + 2 * (n + t - 1) + t : ℤ)) ≤ s := by grind
    have hcast : (s : ℤ) * a ^ 2 ≤ R ^ 2 * m := by exact_mod_cast h
    nlinarith
  have hq0 : (0 : ℤ) ≤ n + t - 1 := by grind
  have h₂ : ((2 * (n + t - 1) + t : ℤ)) * a ≤ 2 * a * (n + t - 1) + (n + t - 1) ^ 2 := by
    have ha0 : (0 : ℤ) < a := by grind
    refine le_of_mul_le_mul_right ?_ ha0
    nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hm : (m : ℤ) ≤ a)
      (by positivity : (0 : ℤ) ≤ 2 * a * (n + t - 1) + (n + t - 1) ^ 2)]
  nlinarith

/-- The atom. Under the hypotheses of `exists_subset_arithProg_of_card_add_eq`, a `100 * t`-atom
`X` of `A` has at most `102 * t` points and `#(A + X) + 1 ≤ #A + #X + t`, and Petridis's argument
with the Cauchy-Davenport theorem gives `#(X + X) + 2 ≤ 2 * #X + 3 * t`. -/
private lemma exists_card_add_add_two_le {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} {t : ℕ}
    (ht : 1 ≤ t) (hBA : #B ≤ #A) (hAB : #(A + B) + 1 = #A + #B + t) (hB : 1000000 * t ≤ #B)
    (hp : #(A + B) + 100 * t ≤ p) :
    ∃ X : Finset (ZMod p), 100 * t ≤ #X ∧ #X ≤ 102 * t ∧ #(A + X) + 1 ≤ #A + #X + t ∧
      #(X + X) + 2 ≤ 2 * #X + 3 * t := by
  have hadm : IsAdmissible (100 * t) A B := ⟨by grind, by grind [add_comm B A, ZMod.card]⟩
  obtain ⟨X, hX⟩ := exists_isAtom ⟨B, hadm⟩
  have hXA := hX.isFragment.le hadm
  rw [add_comm B A] at hXA
  have hn := hX.isFragment.isAdmissible.le_card
  have hn' := hX.card_le_add_two_mul (S := A) (by grind) (by grind) (t := t) (by grind)
  have hXne : X.Nonempty := card_pos.1 (by grind)
  obtain ⟨A₀, hA₀A, hA₀, hP⟩ := exists_subset_card_add_add_mul_le (A := A) (card_pos.1 (by grind)) X
  have hA₀A' := card_le_card hA₀A
  have hs := add_two_lt_of_mul_le hP (R := #(A + X)) (n := #X) (by grind [add_comm A X])
    hA₀A' (by grind) (by grind) ht
  have hcd := min_le_iff.1 (ZMod.cauchy_davenport (Fact.out : p.Prime) hA₀ (hXne.add hXne))
  rw [← add_assoc] at hcd
  exact ⟨X, hn, by grind, by grind [add_comm A X], by grind⟩

/-- The quantitative assertion: if `#(A + B) + 1 = #A + #B + t` with `1 ≤ t`, `#B ≤ #A`,
`10 ^ 6 * t ≤ #B` and `#(A + B) + 100 * t ≤ p`, then `A` and `B` lie in progressions of a common
difference `d ≠ 0` of lengths `#A + 15 * t` and `#B + 63 * t`. -/
lemma exists_subset_arithProg_of_card_add_eq {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {t : ℕ} (ht : 1 ≤ t) (hBA : #B ≤ #A) (hAB : #(A + B) + 1 = #A + #B + t)
    (hB : 1000000 * t ≤ #B) (hp : #(A + B) + 100 * t ≤ p) :
    ∃ a b d : ZMod p, d ≠ 0 ∧ A ⊆ arithProg a d (#A + 15 * t) ∧
      B ⊆ arithProg b d (#B + 63 * t) := by
  obtain ⟨X, hn, hn', hXA, hXX⟩ := exists_card_add_add_two_le ht hBA hAB hB hp
  obtain ⟨a₁, d, hd, L, hXL, hL⟩ := exists_arithProg_of_card_add_le (X := X) (by grind)
    (by grind) (by grind)
  have hLX := (card_le_card hXL).trans (card_arithProg_le _ _ _)
  obtain ⟨e₁, hA₁⟩ := exists_arithProg_of_subset_arithProg (S := A) hd (h := L - #X) (t := t)
    (by rwa [Nat.add_sub_cancel' hLX]) hXA (by grind) (by grind) (by grind)
  obtain ⟨e₂, hB₂⟩ := exists_arithProg_of_subset_arithProg (S := B) hd
    (h := 3 * t + 4 * (L - #X)) (t := t) (by rwa [← add_assoc]) (by grind [add_comm B A])
    (by grind) (by grind) (by grind)
  exact ⟨e₁, e₂, d, hd, hA₁.trans (arithProg_mono (by grind)),
    hB₂.trans (arithProg_mono (by grind))⟩

/-- The constant `ε = min (10⁻⁶) (min (β / 1000) (γ / 63))` of Corollary 24. -/
noncomputable def epsilon (β γ : ℝ) : ℝ :=
  min (1 / 1000000) (min (β / 1000) (γ / 63))

lemma epsilon_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) : 0 < epsilon β γ := by
  unfold epsilon
  positivity

lemma epsilon_le_one_div (β γ : ℝ) : epsilon β γ ≤ 1 / 1000000 := min_le_left _ _

private lemma epsilon_le_div_left (β γ : ℝ) : epsilon β γ ≤ β / 1000 :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma epsilon_le_div_right (β γ : ℝ) : epsilon β γ ≤ γ / 63 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- A set `S` in a progression of `#S + k` terms leaves at most `k` holes. -/
private lemma card_arithProg_sdiff_le {p : ℕ} {S : Finset (ZMod p)} {a d : ZMod p} {k : ℕ}
    (h : S ⊆ arithProg a d (#S + k)) : #(arithProg a d (#S + k) \ S) ≤ k := by
  rw [card_sdiff_of_subset h]
  grind [card_arithProg_le a d (#S + k)]

/-- The defect of Corollary 24: under its hypotheses, `#(A + B) + 1 = #A + #B + t` for some `t`
with `10 ^ 6 * t ≤ #B`, `#(A + B) + 100 * t ≤ p` and `63 * t ≤ γ * #B`, and `#A + #B < p`. -/
private lemma exists_card_add_add_one_eq {p : ℕ} [Fact p.Prime] {β γ : ℝ} (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB : #A + #B ≤ (1 - β) * p) (h : #(A + B) ≤ #A + #B - 1 + epsilon β γ * #B) :
    ∃ t : ℕ, #A + #B < p ∧ #(A + B) + 1 = #A + #B + t ∧ 1000000 * t ≤ #B ∧
      #(A + B) + 100 * t ≤ p ∧ 63 * t ≤ γ * #B := by
  have hp : #A + #B < p := by
    exact_mod_cast (by
      nlinarith [mul_pos hβ (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p)] :
      (#A + #B : ℝ) < p)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by
    grind [ZMod.cauchy_davenport (Fact.out : p.Prime) (card_pos.1 (by grind) : A.Nonempty)
      (card_pos.1 (by grind) : B.Nonempty)] : #A + #B ≤ #(A + B) + 1)
  have ht' : (#(A + B) + 1 : ℝ) = #A + #B + t := by exact_mod_cast ht
  have hβB : β * #B ≤ β * p :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (by grind : #B ≤ p)) hβ.le
  refine ⟨t, hp, ht, ?_, ?_,
    by nlinarith [mul_le_mul_of_nonneg_right (epsilon_le_div_right β γ) (#B).cast_nonneg]⟩
  · exact_mod_cast (by
      nlinarith [mul_le_mul_of_nonneg_right (epsilon_le_one_div β γ) (#B).cast_nonneg] :
      (1000000 * t : ℝ) ≤ #B)
  · exact_mod_cast (by
      nlinarith [mul_le_mul_of_nonneg_right (epsilon_le_div_left β γ) (#B).cast_nonneg] :
      (#(A + B) + 100 * t : ℝ) ≤ p)

/-- Corollary 24 with `#B ≤ #A`. -/
private lemma exists_subset_arithProg_of_card_add_le_of_le {p : ℕ} [Fact p.Prime] {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hBA : #B ≤ #A) (hAB : #A + #B ≤ (1 - β) * p)
    (h : #(A + B) ≤ #A + #B - 1 + epsilon β γ * #B) :
    ∃ a b d : ZMod p, ∃ L M : ℕ, d ≠ 0 ∧ A ⊆ arithProg a d L ∧ B ⊆ arithProg b d M ∧
      #(arithProg a d L \ A) ≤ γ * #B ∧ #(arithProg b d M \ B) ≤ γ * #B := by
  obtain ⟨t, hp', ht, hB₁, hc, hγt⟩ := exists_card_add_add_one_eq hβ hA hB hAB h
  rcases Nat.eq_zero_or_pos t with ht0 | ht0
  · obtain ⟨a, b, d, hd, hA', hB'⟩ :=
      exists_eq_arithProg_of_card_add_eq hA hB (by grind) (by grind)
    refine ⟨a, b, d, _, _, hd, hA'.subset, hB'.subset, ?_, ?_⟩
    · rw [← hA', sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
      exact mul_nonneg hγ.le (Nat.cast_nonneg _)
    · rw [← hB', sdiff_self, bot_eq_empty, card_empty, Nat.cast_zero]
      exact mul_nonneg hγ.le (Nat.cast_nonneg _)
  obtain ⟨a, b, d, hd, hA', hB'⟩ := exists_subset_arithProg_of_card_add_eq ht0 hBA ht hB₁ hc
  refine ⟨a, b, d, _, _, hd, hA', hB', ?_, ?_⟩
  · grw [card_arithProg_sdiff_le hA']
    push_cast
    linarith
  · grw [card_arithProg_sdiff_le hB']
    push_cast
    linarith

/-- **Corollary 24 of Bollobás, Leader and Tiba.** Let `β, γ > 0`. If `A, B ⊆ ZMod p` have at
least two elements, `#A + #B ≤ (1 - β) * p` and
`#(A + B) ≤ #A + #B - 1 + epsilon β γ * min #A #B`, then `A` and `B` lie in arithmetic
progressions of a common difference `d ≠ 0` with at most `γ * min #A #B` holes each. -/
lemma exists_subset_arithProg_of_card_add_le {p : ℕ} [Fact p.Prime] {β γ : ℝ} (hβ : 0 < β)
    (hγ : 0 < γ) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hAB : #A + #B ≤ (1 - β) * p) (h : #(A + B) ≤ #A + #B - 1 + epsilon β γ * min #A #B) :
    ∃ a b d : ZMod p, ∃ L M : ℕ, d ≠ 0 ∧ A ⊆ arithProg a d L ∧ B ⊆ arithProg b d M ∧
      #(arithProg a d L \ A) ≤ γ * min #A #B ∧ #(arithProg b d M \ B) ≤ γ * min #A #B := by
  rcases le_total #B #A with hBA | hAB'
  · rw [min_eq_right hBA] at h ⊢
    exact exists_subset_arithProg_of_card_add_le_of_le hβ hγ hA hB hBA hAB (by exact_mod_cast h)
  · rw [min_eq_left hAB'] at h ⊢
    obtain ⟨b, a, d, M, L, hd, hB', hA', hBh, hAh⟩ :=
      exists_subset_arithProg_of_card_add_le_of_le hβ hγ hB hA hAB' (by linarith)
        (by rw [add_comm B A]; linarith)
    exact ⟨a, b, d, L, M, hd, hA', hB', hAh, hBh⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
