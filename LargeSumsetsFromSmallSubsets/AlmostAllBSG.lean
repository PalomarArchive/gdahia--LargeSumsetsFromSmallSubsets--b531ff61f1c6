/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.ArithmeticRemoval
import LargeSumsetsFromSmallSubsets.Cleanup
import Mathlib.Data.Finset.CastCard

/-!
# An almost-all Balog–Szemerédi–Gowers theorem with an explicit modulus

Let `X` and `Y` be finite nonempty subsets of an abelian group and let `P` be a finite set with
`#P ≤ L * min #X #Y`. If all but a `delta L η` proportion of the pairs of `X ×ˢ Y` have their sum in
`P`, then one can remove at most `η * #X` elements from `X` and at most `η * #Y` elements from `Y`
so that the sumset of the remaining sets has at most `#P + η * min #X #Y` elements. This is the
unequal-size form of Shao's almost-all Balog–Szemerédi–Gowers theorem, with `Γ` the set of pairs
whose sum lies in `P`.

The proof applies the two cleanup lemmas of `LargeSumsetsFromSmallSubsets.Cleanup` in turn. The
covering bound removes few elements and leaves sets `X₁` and `Y₁` with
`#(X₁ + Y₁) ≤ 4 * L ^ 3 * min #X₁ #Y₁`. The sharp cleanup, which rests on the arithmetic removal
lemma, then applies to `X₁` and `Y₁`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.delta`: the modulus `delta L η`.

## Main statements

* `LargeSumsetsFromSmallSubsets.exists_subset_card_sdiff_le_card_add_le_of_card_le`: the
  almost-all Balog–Szemerédi–Gowers theorem with the modulus `delta L η`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`: the proportion of pairs whose sum may
lie outside `P` in `exists_subset_card_sdiff_le_card_add_le_of_card_le`. It is small enough for the
covering bound and for the sharp cleanup at the doubling `4 * L ^ 3`. The numerals are natural
numbers, so that the definition contains no proofs. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) (ArithmeticRemoval.removalConst ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))

variable {L η : ℝ}

/-- The modulus is positive. -/
lemma delta_pos (hL : 1 ≤ L) (hη : 0 < η) : 0 < delta L η := by
  have := ArithmeticRemoval.removalConst_pos (K := (16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (ε := η / ((8 : ℕ) * L ^ 3)) (by positivity) (by positivity)
  exact lt_min (by positivity) (by positivity)

/-- The modulus is at most `η / 16`. -/
lemma delta_le (L η : ℝ) : delta L η ≤ η / 16 :=
  (min_le_left _ _).trans_eq (by norm_num)

/-- Four times the modulus lies below the threshold of the sharp cleanup at the doubling
`4 * L ^ 3` and the deletion proportion `η / 2`. -/
lemma four_mul_delta_le (hL : 1 ≤ L) :
    4 * delta L η ≤
      ArithmeticRemoval.removalConst (16 * (4 * L ^ 3) ^ 7) (η / 2 / (4 * L ^ 3)) := by
  have h := min_le_right (η / (16 : ℕ)) (ArithmeticRemoval.removalConst
    ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7) (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))
  rw [(by field_simp; ring : η / 2 / (4 * L ^ 3) = η / (8 * L ^ 3))]
  push_cast at h
  rw [delta]
  push_cast
  linarith

/-- If `s * (x * y) ≤ 2 * p ^ 3` with `0 ≤ p ≤ L * min x y`, then `s ≤ 2 * L ^ 3 * min x y`. -/
private lemma le_of_mul_le_two_mul_pow_three {s x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hpL : p ≤ L * min x y) (h : s * (x * y) ≤ 2 * p ^ 3) :
    s ≤ 2 * L ^ 3 * min x y := by
  have hn : 0 < min x y := lt_min hx hy
  refine le_of_mul_le_mul_right ?_ (pow_pos hn 2)
  nlinarith [pow_le_pow_left₀ hp hpL 3, mul_le_mul_of_nonneg_left
    (mul_le_mul (min_le_left x y) (min_le_right x y) hn.le hx.le) hs]

/-- A subset `X₁ ⊆ X` missing at most `ρ * #X` elements has at least `(1 - ρ) * #X` elements. -/
lemma sub_mul_le_card_of_card_sdiff_le {G : Type*} [DecidableEq G] {X X₁ : Finset G} {ρ : ℝ}
    (hX₁ : X₁ ⊆ X) (h : #(X \ X₁) ≤ ρ * #X) : (1 - ρ) * #X ≤ #X₁ := by
  rw [cast_card_sdiff hX₁] at h
  linarith

/-- Removing at most `a` elements from `X` and then at most `b` from the result removes at most
`a + b` elements from `X`. -/
lemma card_sdiff_le_add {G : Type*} [DecidableEq G] {X X₁ X₀ : Finset G} {a b : ℝ}
    (hX₁ : X₁ ⊆ X) (hX₀ : X₀ ⊆ X₁) (h₁ : #(X \ X₁) ≤ a) (h₀ : #(X₁ \ X₀) ≤ b) :
    #(X \ X₀) ≤ a + b := by
  rw [cast_card_sdiff (hX₀.trans hX₁)]
  rw [cast_card_sdiff hX₁] at h₁
  rw [cast_card_sdiff hX₀] at h₀
  linarith

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X Y P : Finset G}

/-- **Pruning.** Under the hypotheses of the almost-all Balog–Szemerédi–Gowers theorem, the
covering bound removes at most `η / 2 * #X` elements from `X` and at most `η / 2 * #Y` from `Y` and
leaves sets `X₁` and `Y₁`, each with at least half the elements, with
`#(X₁ + Y₁) ≤ 4 * L ^ 3 * min #X₁ #Y₁`. -/
lemma exists_subset_card_add_le_mul_min (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X₁ ⊆ X, ∃ Y₁ ⊆ Y, #(X \ X₁) ≤ η / 2 * #X ∧ #(Y \ Y₁) ≤ η / 2 * #Y ∧
      (#X : ℝ) ≤ 2 * #X₁ ∧ (#Y : ℝ) ≤ 2 * #Y₁ ∧ #(X₁ + Y₁) ≤ 4 * L ^ 3 * min (#X₁ : ℝ) #Y₁ := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hS₁⟩ :=
    Cleanup.exists_subset_card_sdiff_le_card_add_mul_le (ρ := η / 2) hX hY (delta_pos hL hη)
      (by linarith) (by linarith [delta_le L η]) hbad
  have hX₁c : (#X : ℝ) ≤ 2 * #X₁ := by nlinarith [sub_mul_le_card_of_card_sdiff_le hX₁ hX₁d]
  have hY₁c : (#Y : ℝ) ≤ 2 * #Y₁ := by nlinarith [sub_mul_le_card_of_card_sdiff_le hY₁ hY₁d]
  refine ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hX₁c, hY₁c, ?_⟩
  have hmin : min (#X : ℝ) #Y ≤ 2 * min (#X₁ : ℝ) #Y₁ := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min hX₁c hY₁c
  nlinarith [le_of_mul_le_two_mul_pow_three (L := L) (by exact_mod_cast hX.card_pos)
    (by exact_mod_cast hY.card_pos) (by positivity) (by positivity) hP hS₁,
    pow_pos (zero_lt_one.trans_le hL) 3]

/-- **The almost-all Balog–Szemerédi–Gowers theorem.** Let `X` and `Y` be finite nonempty subsets
of an abelian group, let `L ≥ 1` and `0 < η ≤ 1`, and let `P` be a finite set with
`#P ≤ L * min #X #Y`. If at most `delta L η * #X * #Y` pairs of `X ×ˢ Y` have their sum outside
`P`, then one can remove at most `η * #X` elements from `X` and at most `η * #Y` elements from `Y`
so that the sumset of the remaining sets has at most `#P + η * min #X #Y` elements. -/
theorem exists_subset_card_sdiff_le_card_add_le_of_card_le (hX : X.Nonempty) (hY : Y.Nonempty)
    (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1) (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hX₁d, hY₁d, hX₁c, hY₁c, hS⟩ :=
    exists_subset_card_add_le_mul_min hX hY hL hη hη₁ hP hbad
  have hX₁pos : (0 : ℝ) < #X₁ := by linarith [(Nat.cast_pos (α := ℝ)).2 hX.card_pos]
  have hY₁pos : (0 : ℝ) < #Y₁ := by linarith [(Nat.cast_pos (α := ℝ)).2 hY.card_pos]
  obtain ⟨X₀, hX₀, Y₀, hY₀, hX₀d, hY₀d, hS₀⟩ :=
    Cleanup.exists_subset_card_sdiff_le_card_add_le (P := P) (D := 4 * L ^ 3) (ρ := η / 2)
      (δ := 4 * delta L η) (card_pos.1 (by exact_mod_cast hX₁pos))
      (card_pos.1 (by exact_mod_cast hY₁pos)) (by nlinarith [one_le_pow₀ (n := 3) hL])
      (by positivity) hS (by linarith [delta_pos hL hη]) (four_mul_delta_le hL)
      (by
        refine (Nat.cast_le.2 (card_le_card (filter_subset_filter _
          (product_subset_product hX₁ hY₁)))).trans (hbad.trans ?_)
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hX₁c hY₁c (by positivity)
          (by positivity)) (delta_pos hL hη).le])
  have hmin₁ : min (#X₁ : ℝ) #Y₁ ≤ min (#X : ℝ) #Y :=
    min_le_min (by exact_mod_cast card_le_card hX₁) (by exact_mod_cast card_le_card hY₁)
  refine ⟨X₀, hX₀.trans hX₁, Y₀, hY₀.trans hY₁, ?_, ?_, ?_⟩
  · nlinarith [card_sdiff_le_add hX₁ hX₀ hX₁d hX₀d, min_le_left (#X : ℝ) #Y]
  · nlinarith [card_sdiff_le_add hY₁ hY₀ hY₁d hY₀d, min_le_right (#X : ℝ) #Y]
  · nlinarith

end LargeSumsetsFromSmallSubsets
