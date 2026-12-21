/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport
public import LargeSumsetsFromSmallSubsets.PopularSums
import LargeSumsetsFromSmallSubsets.AbelianGroup
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Lift
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Transfer
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Rify

/-!
# Approximation by progressions from one sampling argument

Let `A, B ⊆ ZMod p` satisfy the size conditions of Theorem 27 of Bollobás, Leader and Tiba, and
suppose that every set of a bounded number of points of `B` has a sumset with `A` of size at most
`#A + #B - 1 + ε * min #A #B`. One application of Theorem 8' gives large `A' ⊆ A` and `B' ⊆ B` with
`#(A' + B')` close to `#A' + #B' - 1` and a sample `D ⊆ B'` with `#(A' + D)` close to `#A + #B - 1`.
Corollary 24 puts `A'` and `B'` into progressions `P` and `Q` of a common difference with few
holes. Since `A' + D ⊆ P + Q`, the translates `A + {b}`, `b ∈ B`, have few points outside `P + Q`,
which puts every point of `B` close to `Q`.

## Main statements

* `LargeSumsetsFromSmallSubsets.FewTranslates.exists_arithProg_card_sdiff_le`: `A` is close to a
  progression `P`, and `B` lies in a progression `J` of the same difference with few holes whose
  ends are in `B`.
-/

@[expose] public section

open Finset
open scoped Pointwise
open LargeSumsetsFromSmallSubsets.NearCauchyDavenport

namespace LargeSumsetsFromSmallSubsets.FewTranslates

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Some sample of `c` points of `Y` has a sumset with `X` at least as large as the expected
size. -/
private lemma exists_subset_card_le_expectCardAdd_le (X : Finset G) {Y : Finset G}
    (hY : Y.Nonempty) (c : ℕ) : ∃ D ⊆ Y, #D ≤ c ∧ expectCardAdd X Y c ≤ #(X + D) := by
  have : Nonempty Y := hY.to_subtype
  obtain ⟨f, -, hf⟩ := exists_le_of_le_expect (s := univ)
    (f := fun f : Fin c → Y ↦ (#(X + univ.image fun i ↦ (f i : G)) : ℝ)) univ_nonempty
    (le_refl (expectCardAdd X Y c))
  refine ⟨univ.image fun i ↦ (f i : G), ?_, card_image_le.trans (by simp), hf⟩
  intro y hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  exact (f i).prop

/-- One sampling step: if every set of at most `C K μ (μ ^ 2 / (100 * K))` points of `B` has a
sumset with `A` of size less than `K * (1 - μ) * min #A #B`, then Theorem 8' gives `A' ⊆ A` and
`B' ⊆ B` of relative size at least `1 - μ` and such a set `D ⊆ B'` with
`(1 - μ) * #(A' + B') ≤ #(A' + D)`. -/
private lemma exists_subset_one_sub_mul_card_add_le_card_add {K μ : ℝ} (hK : 1 ≤ K)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 2) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) → #(A + D) < K * (1 - μ) * min #A #B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ D ⊆ B', #D ≤ C K μ (μ ^ 2 / (100 * K)) ∧ (1 - μ) * #A ≤ #A' ∧
      (1 - μ) * #B ≤ #B' ∧ (1 - μ) * #(A' + B') ≤ #(A' + D) := by
  obtain ⟨A', hA', B', hB', ha, hb, hmin⟩ :=
    exists_subset_min_le_expectCardAdd_subset hK hμ hμ₁ hA hB
  have hB1 : (1 : ℝ) ≤ #B := by exact_mod_cast hB.card_pos
  have hB'ne : B'.Nonempty := card_pos.1 (by exact_mod_cast (by nlinarith : (0 : ℝ) < #B'))
  obtain ⟨D, hD, hDc, hE⟩ := exists_subset_card_le_expectCardAdd_le A' hB'ne _
  refine ⟨A', hA', B', hB', D, hD, hDc, ha, hb, ?_⟩
  have hlt := h D (hD.trans hB') hDc
  have hAD : (#(A' + D) : ℝ) ≤ #(A + D) := by
    exact_mod_cast card_le_card (add_subset_add_right hA')
  have hmA : ((min #A #B : ℕ) : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : ((min #A #B : ℕ) : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hKA := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hmA (by linarith)).trans ha)
    (by linarith : (0 : ℝ) ≤ K)
  have hKB := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hmB (by linarith)).trans hb)
    (by linarith : (0 : ℝ) ≤ K)
  rcases min_le_iff.1 (hmin.trans hE) with h' | h'
  · rcases min_le_iff.1 h' with h' | h'
    · exact h'
    · linarith
  · linarith

/-- The cores have small doubling. Let `A' ⊆ A` and `B' ⊆ B` have relative size at least `1 - μ`,
where `0 < μ ≤ 1 / 100`, and write `m = min #A #B`. If `ε ≤ epsilon β δ / 4`,
`μ * (#A + #B) ≤ ε * m / 50` and `(1 - μ) * #(A' + B') ≤ #A + #B - 1 + ε * m`, then
`#(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B'`. -/
private lemma card_add_le_of_one_sub_mul_card_add_le {β δ ε μ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) {A B A' B' : Finset G}
    (ha' : (1 - μ) * #A ≤ #A') (hb' : (1 - μ) * #B ≤ #B')
    (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hX : (1 - μ) * #(A' + B') ≤ #A + #B - 1 + ε * min #A #B) :
    #(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B' := by
  set m := min #A #B
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hεm := mul_le_mul_of_nonneg_right (by linarith [epsilon_le_one_div β δ] : ε ≤ 1)
    (Nat.cast_nonneg (α := ℝ) m)
  have hμa := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)
  have hμb := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #B)
  have hmin' : 99 / 100 * (m : ℝ) ≤ ((min #A' #B' : ℕ) : ℝ) := by
    rcases min_choice #A' #B' with h | h <;> rw [h] <;> linarith
  have hX3 : (#(A' + B') : ℝ) ≤ 3 * (#A + #B) := by
    linarith [mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #(A' + B'))]
  linarith [mul_le_mul_of_nonneg_left hX3 hμ.le,
    mul_le_mul_of_nonneg_left hmin' (epsilon_pos hβ hδ).le,
    mul_le_mul_of_nonneg_right (by linarith : 4 * ε ≤ epsilon β δ) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg hμ.le (by positivity : (0 : ℝ) ≤ #A + #B)]

/-- The sums of `A' + D ⊆ S` and the points of `P + {b}` outside `S`, up to the translates of the
points of `P \ A`, are sums of `A` with `insert b D`. -/
private lemma card_add_add_card_add_singleton_sdiff_le {A A' D S : Finset G} (P : Finset G)
    (b : G) (hA' : A' ⊆ A) (hS : A' + D ⊆ S) :
    #(A' + D) + #((P + {b}) \ S) ≤ #(A + insert b D) + #(P \ A) := by
  have h₁ : (P + {b}) \ S ⊆ ((A + {b}) \ S) ∪ ((P \ A) + {b}) := by
    intro x hx
    obtain ⟨hx, hxS⟩ := mem_sdiff.1 hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hx
    by_cases hyA : y ∈ A
    · exact mem_union_left _ (mem_sdiff.2 ⟨add_mem_add hyA hz, hxS⟩)
    · exact mem_union_right _ (add_mem_add (mem_sdiff.2 ⟨hy, hyA⟩) hz)
  have h₂ : (A' + D) ∪ ((A + {b}) \ S) ⊆ A + insert b D :=
    union_subset (add_subset_add hA' (subset_insert _ _)) (sdiff_subset.trans
      (add_subset_add subset_rfl (singleton_subset_iff.2 (mem_insert_self _ _))))
  grw [card_le_card h₁, card_union_le, card_add_singleton, ← add_assoc,
    ← card_union_of_disjoint (disjoint_sdiff_self_right.mono_left hS), card_le_card h₂]

end AddCommGroup

variable {p : ℕ} [Fact p.Prime] {d : ZMod p}

/-- Circular intervals. Let `P` and `Q` be progressions of difference `d ≠ 0` and lengths `L`
and `M`. If `P + {u}` has at most `H < L` points outside `P + Q`, where `L + M + H ≤ p`, then `u`
lies at most `H` steps away from `Q`. -/
private lemma mem_image_Icc_of_card_add_singleton_sdiff_le (a b : ZMod p) (hd : d ≠ 0)
    {u : ZMod p} {L M H : ℕ} (hH : H < L) (hp : L + M + H ≤ p)
    (h : #((arithProg a d L + {u}) \ (arithProg a d L + arithProg b d M)) ≤ H) :
    u ∈ (Icc (-H : ℤ) (M - 1 + H)).image fun z : ℤ ↦ b + z * d := by
  obtain ⟨t, ht, rfl⟩ := exists_lt_add_mul_eq b hd u
  have hw : arithProg a d L + {b + t * d} =
      (Icc (t : ℤ) (t + L - 1)).image fun z : ℤ ↦ a + b + z * d := by
    rw [image_Icc_eq_arithProg, arithProg_add_singleton]
    congr 1
    push_cast
    ring
  have hS : arithProg a d L + arithProg b d M ⊆
      (Icc 0 (0 + (L + M - 1 : ℕ) - 1 : ℤ)).image fun z : ℤ ↦ a + b + z * d := by
    rw [image_Icc_eq_arithProg]
    simpa using arithProg_add_arithProg_subset
  rw [hw] at h
  rcases le_or_le_of_card_image_Icc_sdiff_le (a + b) hd (A := 0) (B := 0 + (L + M - 1 : ℕ) - 1)
    (r := t) (by grind) (by grind) (by grind) hH
    ((card_le_card (sdiff_subset_sdiff subset_rfl hS)).trans h) with h' | h'
  · exact mem_image.2 ⟨t, mem_Icc.2 ⟨by grind, by grind⟩, by simp⟩
  · exact mem_image.2 ⟨t - p, mem_Icc.2 ⟨by grind, by grind⟩, by simp⟩

omit [Fact p.Prime] in
/-- Trimming: a nonempty set in the image of an integer interval `[x, y]` lies in a progression
of the same difference with at most `y - x + 1` terms whose two ends are in the set. -/
private lemma exists_mem_subset_arithProg_of_subset_image_Icc {B : Finset (ZMod p)} {b : ZMod p}
    {x y : ℤ} (hB : B.Nonempty) (hBxy : B ⊆ (Icc x y).image fun z : ℤ ↦ b + z * d) :
    ∃ b₀ : ZMod p, ∃ j : ℕ, b₀ ∈ B ∧ b₀ + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b₀ d j ∧
      j ≤ y - x + 1 := by
  set V := (Icc x y).filter fun z : ℤ ↦ b + z * d ∈ B
  have hV : V.Nonempty := by
    obtain ⟨u, hu⟩ := hB
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hBxy hu)
    exact ⟨z, mem_filter.2 ⟨hz, hu⟩⟩
  obtain ⟨hlo, hlo'⟩ := mem_filter.1 (min'_mem V hV)
  obtain ⟨hhi, hhi'⟩ := mem_filter.1 (max'_mem V hV)
  have hle := min'_le V _ (max'_mem V hV)
  rw [mem_Icc] at hlo hhi
  refine ⟨b + V.min' hV * d, (V.max' hV - V.min' hV + 1).toNat, hlo', ?_, ?_, by grind⟩
  · rw [Int.toNat_of_nonneg (by grind)]
    convert hhi' using 1
    push_cast
    ring
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hBxy hu)
    have hzV : z ∈ V := mem_filter.2 ⟨hz, hu⟩
    have := le_max' V z hzV
    exact add_mul_mem_arithProg_of_le_of_lt b d (min'_le V z hzV) (by grind)

/-- A progression of difference `d ≠ 0` with at most `x` points outside `X`, where `#X + x < p`,
has at most `#X + x` terms. -/
private lemma le_card_add_of_card_arithProg_sdiff_le (a : ZMod p) (hd : d ≠ 0) {L : ℕ}
    {X : Finset (ZMod p)} {x : ℝ} (h : #(arithProg a d L \ X) ≤ x) (hx : #X + x < p) :
    L ≤ #X + x := by
  have hmin : min L p ≤ #(arithProg a d L \ X) + #X := by
    rw [← card_arithProg (a := a) hd (min_le_right L p)]
    exact (card_le_card (arithProg_mono (min_le_left L p))).trans card_le_card_sdiff_add_card
  rify at hmin
  rcases min_choice (L : ℝ) p with hm | hm <;> rw [hm] at hmin <;> linarith

/-- Every point of `B` is close to `Q`. Let `P` and `Q` be progressions of difference `d ≠ 0`
and lengths `L` and `M`, and let `0 ≤ η < L` with `L + M + η ≤ p`, and `A' ⊆ A` and `D` with
`A' + D ⊆ P + Q`. If `#(A + insert u D) + #(P \ A) ≤ #(A' + D) + η` for every `u ∈ B`, then `B`
lies in a progression of difference `d` of at most `M + 2 * η` terms whose ends are in `B`. -/
private lemma exists_mem_subset_arithProg_of_card_add_le (a b : ZMod p) (hd : d ≠ 0)
    {A A' B D : Finset (ZMod p)} {L M : ℕ} {η : ℝ} (hη : 0 ≤ η) (hηL : η < L)
    (hp : L + M + η ≤ p) (hB : B.Nonempty) (hA' : A' ⊆ A)
    (hS : A' + D ⊆ arithProg a d L + arithProg b d M)
    (h : ∀ u ∈ B, #(A + insert u D) + #(arithProg a d L \ A) ≤ #(A' + D) + η) :
    ∃ b₀ : ZMod p, ∃ j : ℕ, b₀ ∈ B ∧ b₀ + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b₀ d j ∧
      j ≤ M + 2 * η := by
  have hLMH : L + M + ⌊η⌋₊ ≤ p := by
    rify
    linarith [Nat.floor_le hη]
  have hBI : B ⊆ (Icc (-⌊η⌋₊ : ℤ) (M - 1 + ⌊η⌋₊)).image fun z : ℤ ↦ b + z * d := by
    intro u hu
    refine mem_image_Icc_of_card_add_singleton_sdiff_le a b hd ((Nat.floor_lt hη).2 hηL) hLMH ?_
    have := card_add_add_card_add_singleton_sdiff_le (arithProg a d L) u hA' hS
    have : #(A + insert u D) + #(arithProg a d L \ A) < #(A' + D) + ⌊η⌋₊ + 1 := by
      rify
      linarith [h u hu, Nat.lt_floor_add_one η]
    grind
  obtain ⟨b₀, j, hb₀, hb₀', hBJ, hj⟩ := exists_mem_subset_arithProg_of_subset_image_Icc hB hBI
  refine ⟨b₀, j, hb₀, hb₀', hBJ, ?_⟩
  have : j ≤ M + 2 * ⌊η⌋₊ := by grind
  rify at this
  linarith [Nat.floor_le hη]

/-- The core sumset is large. Let `A' ⊆ A` and `B' ⊆ B` have relative size at least `1 - μ`,
where `0 < μ ≤ 1 / 100`, with `2 ≤ #A`, `2 ≤ #B`, `#A + #B ≤ p` and
`μ * (#A + #B) ≤ ε * min #A #B / 50`. If `(1 - μ) * #(A' + B') ≤ #(A' + D)`, then the
Cauchy-Davenport theorem gives `#A + #B - 1 - ε * min #A #B / 25 ≤ #(A' + D)`. -/
private lemma sub_le_card_add_of_one_sub_mul_card_add_le {ε μ : ℝ} (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 100) {A B A' B' D : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hp : #A + #B ≤ p) (hA' : A' ⊆ A) (hB' : B' ⊆ B) (ha' : (1 - μ) * #A ≤ #A')
    (hb' : (1 - μ) * #B ≤ #B') (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (h : (1 - μ) * #(A' + B') ≤ #(A' + D)) :
    #A + #B - 1 - ε * min #A #B / 25 ≤ #(A' + D) := by
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hμa := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)
  have hμb := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #B)
  have hAB' := add_le_add (card_le_card hA') (card_le_card hB')
  have hCD := ZMod.cauchy_davenport (Fact.out : p.Prime)
    (card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < #A')) : A'.Nonempty)
    (card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < #B')) : B'.Nonempty)
  have hCD' : (#A' + #B' : ℝ) ≤ #(A' + B') + 1 := by
    exact_mod_cast (by grind : #A' + #B' ≤ #(A' + B') + 1)
  linarith [mul_le_mul_of_nonneg_left hCD' (by linarith : (0 : ℝ) ≤ 1 - μ),
    mul_le_mul_of_nonneg_left (by exact_mod_cast hAB' : (#A' + #B' : ℝ) ≤ #A + #B) hμ.le]

/-- Corollary 24 on the cores. Let `A' ⊆ A` and `B' ⊆ B` have relative size at least `1 - μ`,
where `μ ≤ 1 / 100`, with `2 ≤ #A`, `2 ≤ #B` and `#A + #B ≤ (1 - β) * p`. If
`#(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B'`, then `A'` and `B'` lie in progressions
of a common difference `d ≠ 0` with at most `δ * min #A #B` holes each. -/
private lemma exists_subset_arithProg_card_sdiff_le_of_subset {β δ μ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hμ₁ : μ ≤ 1 / 100) {A B A' B' : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) (hA' : A' ⊆ A) (hB' : B' ⊆ B) (ha' : (1 - μ) * #A ≤ #A')
    (hb' : (1 - μ) * #B ≤ #B') (hX : #(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B') :
    ∃ a b d : ZMod p, ∃ L M : ℕ, d ≠ 0 ∧ A' ⊆ arithProg a d L ∧ B' ⊆ arithProg b d M ∧
      #(arithProg a d L \ A') ≤ δ * min #A #B ∧ #(arithProg b d M \ B') ≤ δ * min #A #B := by
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hA'A : (#A' : ℝ) ≤ #A := by exact_mod_cast card_le_card hA'
  have hB'B : (#B' : ℝ) ≤ #B := by exact_mod_cast card_le_card hB'
  have hμa := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)
  have hμb := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #B)
  obtain ⟨a, b, d, L, M, hd, hAP, hBQ, hPA', hQB'⟩ := exists_subset_arithProg_of_card_add_le
    hβ hδ (by exact_mod_cast (by linarith : (1 : ℝ) < #A'))
    (by exact_mod_cast (by linarith : (1 : ℝ) < #B')) (by linarith) hX
  have hm'm : ((min #A' #B' : ℕ) : ℝ) ≤ min #A #B := by
    exact_mod_cast min_le_min (card_le_card hA') (card_le_card hB')
  exact ⟨a, b, d, L, M, hd, hAP, hBQ, hPA'.trans (mul_le_mul_of_nonneg_left hm'm hδ.le),
    hQB'.trans (mul_le_mul_of_nonneg_left hm'm hδ.le)⟩

/-- Lengths of the core progressions. Let `A' ⊆ A` and `B' ⊆ B`, where `#A'` is at least
`(1 - μ) * #A` with `0 < μ ≤ 1 / 100`, and let `2 ≤ #A`, `2 ≤ #B`, `#A + #B ≤ (1 - β) * p`,
`0 < δ ≤ β / 100`, `ε ≤ δ / 252` and `μ * (#A + #B) ≤ ε * m / 50`, where `m = min #A #B`. If
`A'` and `B'` lie in progressions `P` and `Q` of difference `d ≠ 0` and lengths `L` and `M`, each
with at most `δ * m` holes, then `P` misses at most `δ * m` points of `A`,
`2 * δ * m < L ≤ #A + δ * m`, `M ≤ #B + δ * m` and `L + M + 2 * δ * m ≤ p`. -/
private lemma card_sdiff_le_and_mul_lt_and_le (a b : ZMod p) (hd : d ≠ 0) {β δ ε μ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hδβ : δ ≤ β / 100) (hε : ε ≤ δ / 252) (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 100) {A B A' B' : Finset (ZMod p)} {L M : ℕ} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50) (hA' : A' ⊆ A)
    (hB' : B' ⊆ B) (ha' : (1 - μ) * #A ≤ #A') (hAP : A' ⊆ arithProg a d L)
    (hP : #(arithProg a d L \ A') ≤ δ * min #A #B)
    (hQ : #(arithProg b d M \ B') ≤ δ * min #A #B) :
    #(A \ arithProg a d L) ≤ δ * min #A #B ∧ 2 * δ * min #A #B < L ∧ L ≤ #A + δ * min #A #B ∧
      M ≤ #B + δ * min #A #B ∧ L + M + 2 * δ * min #A #B ≤ p := by
  set m := min #A #B
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hβp := mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) p)
  have hβ₁ : β < 1 := by
    by_contra! hb
    linarith [mul_nonneg (sub_nonneg.2 hb) (Nat.cast_nonneg (α := ℝ) p)]
  have hA'A : (#A' : ℝ) ≤ #A := by exact_mod_cast card_le_card hA'
  have hB'B : (#B' : ℝ) ≤ #B := by exact_mod_cast card_le_card hB'
  have hδm := mul_le_mul_of_nonneg_right hδβ (Nat.cast_nonneg (α := ℝ) m)
  have hβmp := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ p) hβ.le
  have hL := le_card_add_of_card_arithProg_sdiff_le a hd hP (by linarith)
  have hM := le_card_add_of_card_arithProg_sdiff_le b hd hQ (by linarith)
  refine ⟨?_, ?_, by linarith, by linarith, by linarith⟩
  · grw [card_le_card (sdiff_subset_sdiff subset_rfl hAP)]
    linarith [(by exact_mod_cast card_sdiff_add_card_eq_card hA' : (#(A \ A') : ℝ) + #A' = #A),
      mul_nonneg hμ.le (Nat.cast_nonneg (α := ℝ) #B),
      mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) m)]
  · linarith [(Nat.cast_le (α := ℝ)).2 ((card_le_card hAP).trans (card_arithProg_le _ _ _)),
      mul_le_mul_of_nonneg_right hβ₁.le (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)]

/-- Sampling the cores. Let `A, B ⊆ ZMod p` with `2 ≤ #A`, `2 ≤ #B` and `#A + #B ≤ p`, and
write `m = min #A #B`. Let `ε ≤ epsilon β δ / 4`, `0 < μ ≤ 1 / 100` and `1 ≤ K` with
`μ * (#A + #B) ≤ ε * m / 50` and `#A + #B + ε * m < K * (1 - μ) * m`. If every `D ⊆ B` of at
most `C K μ (μ ^ 2 / (100 * K))` points has `#(A + D) ≤ #A + #B - 1 + ε * m`, then there are
`A' ⊆ A` and `B' ⊆ B` of relative size at least `1 - μ` with
`#(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B'`, and such a set `D ⊆ B'` with
`#A + #B - 1 - ε * m / 25 ≤ #(A' + D)`. -/
private lemma exists_subset_card_add_le_of_forall_card_add_le {β δ ε μ K : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (hK : 1 ≤ K)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hp : #A + #B ≤ p)
    (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hKA : #A + #B + ε * min #A #B < K * (1 - μ) * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) → #(A + D) ≤ #A + #B - 1 + ε * min #A #B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ D ⊆ B', #D ≤ C K μ (μ ^ 2 / (100 * K)) ∧ (1 - μ) * #A ≤ #A' ∧
      (1 - μ) * #B ≤ #B' ∧ #(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B' ∧
      #A + #B - 1 - ε * min #A #B / 25 ≤ #(A' + D) := by
  obtain ⟨A', hA', B', hB', D, hDB', hDk, ha', hb', hcore⟩ :=
    exists_subset_one_sub_mul_card_add_le_card_add (A := A) (B := B) hK hμ (by linarith)
      (card_pos.1 (by grind)) (card_pos.1 (by grind)) (fun D hD hDk ↦ by linarith [h D hD hDk])
  have hN : (#(A' + D) : ℝ) ≤ #A + #B - 1 + ε * min #A #B :=
    (Nat.cast_le.2 (card_le_card (add_subset_add_right hA'))).trans (h D (hDB'.trans hB') hDk)
  exact ⟨A', hA', B', hB', D, hDB', hDk, ha', hb',
    card_add_le_of_one_sub_mul_card_add_le hβ hδ hεδ hμ hμ₁ ha' hb' hμA (hcore.trans hN),
    sub_le_card_add_of_one_sub_mul_card_add_le hμ hμ₁ hA hB hp hA' hB' ha' hb' hμA hcore⟩

/-- Cores in progressions. Under the hypotheses of `exists_arithProg_card_sdiff_le` with `r`
replaced by `ε * m`, Corollary 24 puts the cores `A' ⊆ A` and `D ⊆ B` of the sampling step into
progressions `P` and `Q` of a common difference `d ≠ 0`, of lengths `L` and `M` with
`2 * δ * m < L ≤ #A + δ * m`, `M ≤ #B + δ * m` and `L + M + 2 * δ * m ≤ p`, such that `P` has at
most `δ * m` holes in `A`, misses at most `δ * m` points of `A`, and
`#A + #B - 1 + ε * m ≤ #(A' + D) + δ * m`. -/
private lemma exists_add_subset_arithProg_add_arithProg {β δ ε μ K : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) (hδβ : δ ≤ β / 100) (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 100) (hK : 1 ≤ K) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hKA : #A + #B + ε * min #A #B < K * (1 - μ) * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) → #(A + D) ≤ #A + #B - 1 + ε * min #A #B) :
    ∃ A' ⊆ A, ∃ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) ∧ ∃ a b d : ZMod p, ∃ L M : ℕ, d ≠ 0 ∧
      A' + D ⊆ arithProg a d L + arithProg b d M ∧ #(arithProg a d L \ A) ≤ δ * min #A #B ∧
      #(A \ arithProg a d L) ≤ δ * min #A #B ∧ 2 * δ * min #A #B < L ∧
      L ≤ #A + δ * min #A #B ∧ M ≤ #B + δ * min #A #B ∧ L + M + 2 * δ * min #A #B ≤ p ∧
      #A + #B - 1 + ε * min #A #B ≤ #(A' + D) + δ * min #A #B := by
  have hεm := mul_le_mul_of_nonneg_right (by linarith [epsilon_le_div_right β δ] : ε ≤ δ / 252)
    (Nat.cast_nonneg (α := ℝ) (min #A #B))
  obtain ⟨A', hA', B', hB', D, hDB', hDk, ha', hb', hX, hlow⟩ :=
    exists_subset_card_add_le_of_forall_card_add_le hβ hδ hεδ hμ hμ₁ hK hA hB
      (by exact_mod_cast (by linarith [mul_nonneg hβ.le (Nat.cast_nonneg (α := ℝ) p)] :
        (#A + #B : ℝ) ≤ p)) hμA hKA h
  obtain ⟨a, b, d, L, M, hd, hAP, hBQ, hP, hQ⟩ :=
    exists_subset_arithProg_card_sdiff_le_of_subset hβ hδ hμ₁ hA hB hp hA' hB' ha' hb' hX
  obtain ⟨hAP', hL, hLA, hMB, hLMp⟩ := card_sdiff_le_and_mul_lt_and_le a b hd hβ hδ hδβ
    (by linarith [epsilon_le_div_right β δ]) hμ hμ₁ hA hB hp hμA hA' hB' ha' hAP hP hQ
  refine ⟨A', hA', D, hDB'.trans hB', hDk, a, b, d, L, M, hd,
    add_subset_add hAP (hDB'.trans hBQ), ?_, hAP', hL, hLA, hMB, hLMp, by linarith⟩
  grw [card_le_card (sdiff_subset_sdiff subset_rfl hA')]
  exact hP

/-- Approximation by progressions. Let `A, B ⊆ ZMod p` with `2 ≤ #A`, `2 ≤ #B` and
`#A + #B ≤ (1 - β) * p`, and write `m = min #A #B`. Let `0 < δ ≤ β / 100`,
`ε ≤ epsilon β δ / 4`, `0 < μ ≤ 1 / 100` and `1 ≤ K` with `μ * (#A + #B) ≤ ε * m / 50` and
`#A + #B + ε * m < K * (1 - μ) * m`. If every `D ⊆ B` of at most `C K μ (μ ^ 2 / (100 * K)) + 1`
points has `#(A + D) ≤ #A + #B - 1 + r`, where `r ≤ ε * m`, then there are progressions `P` of
length `i` and `J` of length `j` of a common difference such that `#(P \ A)` and `#(A \ P)` are at
most `δ * m`, `B ⊆ J`, `#(J \ B) ≤ 5 * δ * m`, both ends of `J` lie in `B`, `i ≤ #A + δ * m` and
`j ≤ #B + 5 * δ * m`. -/
lemma exists_arithProg_card_sdiff_le {β δ ε μ K : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hδβ : δ ≤ β / 100) (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (hK : 1 ≤ K)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hp : #A + #B ≤ (1 - β) * p)
    (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hKA : #A + #B + ε * min #A #B < K * (1 - μ) * min #A #B) {r : ℤ} (hr : r ≤ ε * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) + 1 → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ a b d : ZMod p, ∃ i j : ℕ, d ≠ 0 ∧ b ∈ B ∧ b + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b d j ∧
      #(arithProg a d i \ A) ≤ δ * min #A #B ∧ #(A \ arithProg a d i) ≤ δ * min #A #B ∧
      #(arithProg b d j \ B) ≤ 5 * δ * min #A #B ∧ i ≤ #A + δ * min #A #B ∧
      j ≤ #B + 5 * δ * min #A #B := by
  have h' : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) + 1 →
      (#(A + D) : ℝ) ≤ #A + #B - 1 + ε * min #A #B := by
    intro D hD hDk
    have : (#(A + D) : ℝ) ≤ #A + #B - 1 + r := by exact_mod_cast h D hD hDk
    linarith
  obtain ⟨A', hA', D, hDB, hDk, a, b, d, L, M, hd, hS, hPA, hAP, hL, hLA, hMB, hLMp, hlow⟩ :=
    exists_add_subset_arithProg_add_arithProg hβ hδ hδβ hεδ hμ hμ₁ hK hA hB hp hμA hKA
      (fun D hD hDk ↦ h' D hD (hDk.trans (Nat.le_succ _)))
  obtain ⟨b₀, j, hb₀, hb₀', hBJ, hj⟩ := exists_mem_subset_arithProg_of_card_add_le a b hd (B := B)
    (by positivity) hL hLMp (card_pos.1 (by grind)) hA' hS fun u hu ↦ by
      linarith [h' (insert u D) (insert_subset hu hDB)
        ((card_insert_le _ _).trans (Nat.succ_le_succ hDk))]
  have hJ : #(arithProg b₀ d j \ B) + #B ≤ j :=
    (card_sdiff_add_card_eq_card hBJ).trans_le (card_arithProg_le _ _ _)
  rify at hJ
  exact ⟨a, b₀, d, L, j, hd, hb₀, hb₀', hBJ, hPA, hAP, by linarith, hLA, by linarith⟩

end LargeSumsetsFromSmallSubsets.FewTranslates
