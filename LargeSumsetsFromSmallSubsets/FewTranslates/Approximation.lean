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
lemma exists_subset_card_le_expectCardAdd_le (X : Finset G) {Y : Finset G} (hY : Y.Nonempty)
    (c : ℕ) : ∃ D ⊆ Y, #D ≤ c ∧ expectCardAdd X Y c ≤ #(X + D) := by
  have : Nonempty Y := hY.to_subtype
  obtain ⟨f, -, hf⟩ := exists_le_of_le_expect (s := univ)
    (f := fun f : Fin c → Y ↦ (#(X + univ.image fun i ↦ (f i : G)) : ℝ)) univ_nonempty
    (le_refl (expectCardAdd X Y c))
  refine ⟨univ.image fun i ↦ (f i : G), ?_, card_image_le.trans (by simp), hf⟩
  intro y hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  exact (f i).2

/-- **One sampling step.** If every set of at most `C K μ (μ ^ 2 / (100 * K))` points of `B` has a
sumset with `A` of size less than `K * (1 - μ) * min #A #B`, then Theorem 8' gives `A' ⊆ A` and
`B' ⊆ B` of relative size at least `1 - μ` and such a set `D ⊆ B'` with
`(1 - μ) * #(A' + B') ≤ #(A' + D)`. -/
lemma exists_subset_one_sub_mul_card_add_le_card_add {K μ : ℝ} (hK : 1 ≤ K) (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 2) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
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

/-- The sums of `A' + D ⊆ S` and the points of `P + {b}` outside `S`, up to the translates of the
points of `P \ A`, are sums of `A` with `insert b D`. -/
lemma card_add_add_card_add_singleton_sdiff_le {A A' D S : Finset G} (P : Finset G) (b : G)
    (hA' : A' ⊆ A) (hS : A' + D ⊆ S) :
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

/-- **Circular intervals.** Let `P` and `Q` be progressions of difference `d ≠ 0` and lengths `L`
and `M`. If `P + {u}` has at most `H < L` points outside `P + Q`, where `L + M + H ≤ p`, then `u`
lies at most `H` steps away from `Q`. -/
lemma mem_image_Icc_of_card_add_singleton_sdiff_le (a b : ZMod p) (hd : d ≠ 0) {u : ZMod p}
    {L M H : ℕ} (hH : H < L) (hp : L + M + H ≤ p)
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
    (r := t) (by omega) (by omega) (by omega) hH
    ((card_le_card (sdiff_subset_sdiff subset_rfl hS)).trans h) with h' | h'
  · exact mem_image.2 ⟨t, mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
  · exact mem_image.2 ⟨t - p, mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩

omit [Fact p.Prime] in
/-- **Trimming.** A nonempty set in the image of an integer interval `[x, y]` lies in a progression
of the same difference with at most `y - x + 1` terms whose two ends are in the set. -/
lemma exists_mem_subset_arithProg_of_subset_image_Icc {B : Finset (ZMod p)} {b : ZMod p}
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
  refine ⟨b + V.min' hV * d, (V.max' hV - V.min' hV + 1).toNat, hlo', ?_, ?_, by omega⟩
  · rw [Int.toNat_of_nonneg (by omega)]
    convert hhi' using 1
    push_cast
    ring
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hBxy hu)
    have hzV : z ∈ V := mem_filter.2 ⟨hz, hu⟩
    have := le_max' V z hzV
    exact add_mul_mem_arithProg_of_le_of_lt b d (min'_le V z hzV) (by omega)

/-- A progression of length `L` has at least `min L p` points. -/
lemma min_le_card_sdiff_add_card (a : ZMod p) (hd : d ≠ 0) (L : ℕ) (X : Finset (ZMod p)) :
    min L p ≤ #(arithProg a d L \ X) + #X := by
  rw [← card_arithProg (a := a) hd (min_le_right L p)]
  exact (card_le_card (arithProg_mono (min_le_left L p))).trans card_le_card_sdiff_add_card

/-- **Every point of `B` is close to `Q`.** Let `P` and `Q` be progressions of difference `d ≠ 0`
and lengths `L` and `M` with `H < L` and `L + M + H ≤ p`, and let `A' ⊆ A` and `D` satisfy
`A' + D ⊆ P + Q`. If `#(A + insert u D) + #(P \ A) ≤ #(A' + D) + H` for every `u ∈ B`, then `B`
lies in a progression of difference `d` of at most `M + 2 * H` terms whose ends are in `B`. -/
lemma exists_mem_subset_arithProg_of_card_add_le (a b : ZMod p) (hd : d ≠ 0)
    {A A' B D : Finset (ZMod p)} {L M H : ℕ} (hH : H < L) (hp : L + M + H ≤ p)
    (hB : B.Nonempty) (hA' : A' ⊆ A) (hS : A' + D ⊆ arithProg a d L + arithProg b d M)
    (h : ∀ u ∈ B, #(A + insert u D) + #(arithProg a d L \ A) ≤ #(A' + D) + H) :
    ∃ b₀ : ZMod p, ∃ j : ℕ, b₀ ∈ B ∧ b₀ + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b₀ d j ∧
      j ≤ M + 2 * H := by
  have hBI : B ⊆ (Icc (-H : ℤ) (M - 1 + H)).image fun z : ℤ ↦ b + z * d := by
    intro u hu
    refine mem_image_Icc_of_card_add_singleton_sdiff_le a b hd hH hp ?_
    have := card_add_add_card_add_singleton_sdiff_le (arithProg a d L) u hA' hS
    have := h u hu
    omega
  obtain ⟨b₀, j, hb₀, hb₀', hBJ, hj⟩ := exists_mem_subset_arithProg_of_subset_image_Icc hB hBI
  exact ⟨b₀, j, hb₀, hb₀', hBJ, by omega⟩

/-- **Sampling the cores.** Let `A, B ⊆ ZMod p` with `2 ≤ #A`, `2 ≤ #B` and `#A + #B ≤ p`, and
write `m = min #A #B`. Let `ε ≤ epsilon β δ / 4`, `0 < μ ≤ 1 / 100` and `1 ≤ K` with
`μ * (#A + #B) ≤ ε * m / 50` and `#A + #B + ε * m < K * (1 - μ) * m`. If every `D ⊆ B` of at
most `C K μ (μ ^ 2 / (100 * K))` points has `#(A + D) ≤ #A + #B - 1 + ε * m`, then there are
`A' ⊆ A` and `B' ⊆ B` of relative size at least `1 - μ` with
`#(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B'`, and such a set `D ⊆ B'` with
`#A + #B - 1 - ε * m / 25 ≤ #(A' + D)`. -/
lemma exists_subset_card_add_le_of_forall_card_add_le {β δ ε μ K : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (hK : 1 ≤ K)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hp : #A + #B ≤ p)
    (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hKA : #A + #B + ε * min #A #B < K * (1 - μ) * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) → #(A + D) ≤ #A + #B - 1 + ε * min #A #B) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ D ⊆ B', #D ≤ C K μ (μ ^ 2 / (100 * K)) ∧ (1 - μ) * #A ≤ #A' ∧
      (1 - μ) * #B ≤ #B' ∧ #(A' + B') ≤ #A' + #B' - 1 + epsilon β δ * min #A' #B' ∧
      #A + #B - 1 - ε * min #A #B / 25 ≤ #(A' + D) := by
  set m := min #A #B
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hη := epsilon_pos hβ hδ
  have hη₁ : epsilon β δ ≤ 1 / 1000000 := min_le_left _ _
  have hεm := mul_le_mul_of_nonneg_right (by linarith : ε ≤ 1) hm0
  have hεm0 : 0 < ε * m := by linarith [mul_pos hμ (by linarith : (0 : ℝ) < #A + #B)]
  obtain ⟨A', hA', B', hB', D, hDB', hDk, ha', hb', hcore⟩ :=
    exists_subset_one_sub_mul_card_add_le_card_add (A := A) (B := B) hK hμ (by linarith)
      (card_pos.1 (by omega)) (card_pos.1 (by omega)) (fun D hD hDk ↦ by linarith [h D hD hDk])
  refine ⟨A', hA', B', hB', D, hDB', hDk, ha', hb', ?_⟩
  have hμa := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)
  have hμb := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #B)
  have hAB' := add_le_add (card_le_card hA') (card_le_card hB')
  have hCD := ZMod.cauchy_davenport (Fact.out : p.Prime)
    (card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < #A')) : A'.Nonempty)
    (card_pos.1 (by exact_mod_cast (by linarith : (0 : ℝ) < #B')) : B'.Nonempty)
  have hCD' : (#A' + #B' : ℝ) ≤ #(A' + B') + 1 := by
    exact_mod_cast (by omega : #A' + #B' ≤ #(A' + B') + 1)
  have hN : (#(A' + D) : ℝ) ≤ #A + #B - 1 + ε * m :=
    (Nat.cast_le.2 (card_le_card (add_subset_add_right hA'))).trans (h D (hDB'.trans hB') hDk)
  have hmin' : 99 / 100 * (m : ℝ) ≤ ((min #A' #B' : ℕ) : ℝ) := by
    rcases min_choice #A' #B' with h | h <;> rw [h] <;> linarith
  have hX3 : (#(A' + B') : ℝ) ≤ 3 * (#A + #B) := by
    linarith [mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #(A' + B'))]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hX3 hμ.le, mul_le_mul_of_nonneg_left hmin' hη.le,
      mul_le_mul_of_nonneg_right (by linarith : 4 * ε ≤ epsilon β δ) hm0]
  · linarith [mul_le_mul_of_nonneg_left hCD' (by linarith : (0 : ℝ) ≤ 1 - μ),
      mul_le_mul_of_nonneg_left (by exact_mod_cast hAB' : (#A' + #B' : ℝ) ≤ #A + #B) hμ.le]

/-- **Approximation by progressions.** Let `A, B ⊆ ZMod p` with `2 ≤ #A`, `2 ≤ #B` and
`#A + #B ≤ (1 - β) * p`, and write `m = min #A #B`. Let `0 < δ ≤ β / 100`,
`ε ≤ epsilon β δ / 4`, `0 < μ ≤ 1 / 100` and `1 ≤ K` with `μ * (#A + #B) ≤ ε * m / 50` and
`#A + #B + ε * m < K * (1 - μ) * m`. If every `D ⊆ B` of at most `C K μ (μ ^ 2 / (100 * K)) + 1`
points has `#(A + D) ≤ #A + #B - 1 + r`, where `r ≤ ε * m`, then there are progressions `P` of
length `i` and `J` of length `j` of a common difference such that `#(P \ A)` and `#(A \ P)` are at
most `δ * m`, `B ⊆ J`, `#(J \ B) ≤ 5 * δ * m`, both ends of `J` lie in `B`, `i ≤ #A + δ * m` and
`j ≤ #B + 5 * δ * m`. -/
theorem exists_arithProg_card_sdiff_le {β δ ε μ K : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    (hδβ : δ ≤ β / 100) (hεδ : ε ≤ epsilon β δ / 4) (hμ : 0 < μ) (hμ₁ : μ ≤ 1 / 100) (hK : 1 ≤ K)
    {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hp : #A + #B ≤ (1 - β) * p)
    (hμA : μ * (#A + #B) ≤ ε * min #A #B / 50)
    (hKA : #A + #B + ε * min #A #B < K * (1 - μ) * min #A #B) {r : ℤ} (hr : r ≤ ε * min #A #B)
    (h : ∀ D ⊆ B, #D ≤ C K μ (μ ^ 2 / (100 * K)) + 1 → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ a b d : ZMod p, ∃ i j : ℕ, d ≠ 0 ∧ b ∈ B ∧ b + (j - 1 : ℤ) * d ∈ B ∧ B ⊆ arithProg b d j ∧
      #(arithProg a d i \ A) ≤ δ * min #A #B ∧ #(A \ arithProg a d i) ≤ δ * min #A #B ∧
      #(arithProg b d j \ B) ≤ 5 * δ * min #A #B ∧ i ≤ #A + δ * min #A #B ∧
      j ≤ #B + 5 * δ * min #A #B := by
  set m := min #A #B with hm
  set k := C K μ (μ ^ 2 / (100 * K))
  have hA2 : (2 : ℝ) ≤ #A := by exact_mod_cast hA
  have hB2 : (2 : ℝ) ≤ #B := by exact_mod_cast hB
  have hmA : (m : ℝ) ≤ #A := by exact_mod_cast min_le_left _ _
  have hmB : (m : ℝ) ≤ #B := by exact_mod_cast min_le_right _ _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hβp : 0 ≤ β * p := by positivity
  have hβ₁ : β < 1 := by
    by_contra! hb
    linarith [mul_nonneg (sub_nonneg.2 hb) (Nat.cast_nonneg (α := ℝ) p)]
  have hηδ : epsilon β δ ≤ δ / 63 := (min_le_right _ _).trans (min_le_right _ _)
  have hεm := mul_le_mul_of_nonneg_right (by linarith : ε ≤ δ / 252) hm0
  have hδm := mul_le_mul_of_nonneg_right hδβ hm0
  have hβm := mul_le_mul_of_nonneg_right hβ₁.le hm0
  have h' : ∀ D ⊆ B, #D ≤ k + 1 → (#(A + D) : ℝ) ≤ #A + #B - 1 + ε * m := by
    intro D hD hDk
    have : (#(A + D) : ℝ) ≤ #A + #B - 1 + r := by exact_mod_cast h D hD hDk
    linarith
  obtain ⟨A', hA', B', hB', D, hDB', hDk, ha', hb', hX, hlow⟩ :=
    exists_subset_card_add_le_of_forall_card_add_le hβ hδ hεδ hμ hμ₁ hK hA hB
      (by exact_mod_cast (by linarith : (#A + #B : ℝ) ≤ p)) hμA hKA
      (fun D hD hDk ↦ h' D hD (hDk.trans k.le_succ))
  have hA'A : (#A' : ℝ) ≤ #A := by exact_mod_cast card_le_card hA'
  have hB'B : (#B' : ℝ) ≤ #B := by exact_mod_cast card_le_card hB'
  have hμa := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #A)
  have hμb := mul_le_mul_of_nonneg_right hμ₁ (Nat.cast_nonneg (α := ℝ) #B)
  obtain ⟨a₀, b₁, d, L, M, hd, hAP, hBQ, hPA', hQB'⟩ := exists_subset_arithProg_of_card_add_le
    hβ hδ (by exact_mod_cast (by linarith : (1 : ℝ) < #A'))
    (by exact_mod_cast (by linarith : (1 : ℝ) < #B')) (by linarith) hX
  have hm'm : ((min #A' #B' : ℕ) : ℝ) ≤ m := by
    exact_mod_cast min_le_min (card_le_card hA') (card_le_card hB')
  set P := arithProg a₀ d L
  set Q := arithProg b₁ d M
  have hP : (#(P \ A') : ℝ) ≤ δ * m := hPA'.trans (mul_le_mul_of_nonneg_left hm'm hδ.le)
  have hQ : (#(Q \ B') : ℝ) ≤ δ * m := hQB'.trans (mul_le_mul_of_nonneg_left hm'm hδ.le)
  have hL : ((min L p : ℕ) : ℝ) ≤ #(P \ A') + #A' := by
    exact_mod_cast min_le_card_sdiff_add_card a₀ hd L A'
  have hM : ((min M p : ℕ) : ℝ) ≤ #(Q \ B') + #B' := by
    exact_mod_cast min_le_card_sdiff_add_card b₁ hd M B'
  have hLp : min L p < p := by exact_mod_cast (by linarith : ((min L p : ℕ) : ℝ) < p)
  have hMp : min M p < p := by exact_mod_cast (by linarith : ((min M p : ℕ) : ℝ) < p)
  rw [min_eq_left (by omega : L ≤ p)] at hL
  rw [min_eq_left (by omega : M ≤ p)] at hM
  set H := ⌊2 * δ * m⌋₊
  have hH : (H : ℝ) ≤ 2 * δ * m := Nat.floor_le (by positivity)
  have hHL : H < L := by
    exact_mod_cast (by linarith [(Nat.cast_le (α := ℝ)).2 ((card_le_card hAP).trans
      (card_arithProg_le _ _ _))] : (H : ℝ) < L)
  have hLMH : L + M + H ≤ p := by
    exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ p) hβ.le] :
      (L + M + H : ℝ) ≤ p)
  have hext : ∀ u ∈ B, #(A + insert u D) + #(P \ A) ≤ #(A' + D) + H := by
    intro u hu
    have : (#(A + insert u D) + #(P \ A) : ℝ) < #(A' + D) + H + 1 := by
      linarith [h' (insert u D) (insert_subset hu (hDB'.trans hB'))
        ((card_insert_le _ _).trans (Nat.succ_le_succ hDk)), Nat.lt_floor_add_one (2 * δ * m),
        (Nat.cast_le (α := ℝ)).2 (card_le_card (sdiff_subset_sdiff (subset_refl P) hA'))]
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  obtain ⟨b₀, j, hb₀, hb₀', hBJ, hj⟩ := exists_mem_subset_arithProg_of_card_add_le a₀ b₁ hd hHL
    hLMH (card_pos.1 (by omega)) hA' (add_subset_add hAP (hDB'.trans hBQ)) hext
  have hjM : (j : ℝ) ≤ M + 2 * H := by exact_mod_cast hj
  have hJ := card_sdiff_add_card_eq_card hBJ
  rw [card_arithProg hd (by omega)] at hJ
  have hJ' : (#(arithProg b₀ d j \ B) : ℝ) + #B = j := by exact_mod_cast hJ
  have hAA' : (#(A \ A') : ℝ) + #A' = #A := by exact_mod_cast card_sdiff_add_card_eq_card hA'
  refine ⟨a₀, b₀, d, L, j, hd, hb₀, hb₀', hBJ, ?_, ?_, by linarith, by linarith, by linarith⟩
  · grw [card_le_card (sdiff_subset_sdiff subset_rfl hA')]
    exact hP
  · grw [card_le_card (sdiff_subset_sdiff subset_rfl hAP)]
    linarith [mul_nonneg hμ.le (Nat.cast_nonneg (α := ℝ) #B)]

end LargeSumsetsFromSmallSubsets.FewTranslates
