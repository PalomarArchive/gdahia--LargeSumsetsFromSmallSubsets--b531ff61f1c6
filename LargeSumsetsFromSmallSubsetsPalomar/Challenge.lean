/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Large sumsets from small subsets

Theorems 8 and 8' of Bollobás, Leader and Tiba, *Large sumsets from small subsets*,
[arXiv:2204.07559](https://arxiv.org/abs/2204.07559), with an explicit number of translates, and
the results used in their proof: an almost-all Balog–Szemerédi–Gowers theorem with an explicit
modulus, the arithmetic removal lemma in a set of small doubling and the cleanup lemma. The number
of translates is defined through the modulus `delta`, which is defined through the threshold
`ArithmeticRemoval.removalConst`, a fixed multiple of Mathlib's `triangleRemovalBound`.

The expected size of `A + {b₁, …, b_c}`, for `b₁, …, b_c` chosen independently and uniformly at
random from `B`, is the average over the functions `f : Fin c → B` of the size of the sumset of `A`
and the set of values of `f`.

The other results of Section 1 of the paper are stated with explicit constants, through
`FewTranslates.epsilon` and `FewTranslates.c`: Theorems 1 and 2 in `ℤ`, Theorems 3 to 7 and 9 in
`ZMod p`, Corollary 10 in `ℝ` and Corollary 11 in `UnitAddCircle`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace LargeSumsetsFromSmallSubsets

namespace ArithmeticRemoval

/-- The threshold below which the number of solutions of `a + b = c` must lie in the arithmetic
removal lemma, `exists_subset_card_sdiff_le_forall_add_ne'`. It is a fixed multiple of the
triangle removal bound. The numerals are natural numbers, so that the definition contains no
proofs. -/
noncomputable def removalConst (K ε : ℝ) : ℝ :=
  SimpleGraph.triangleRemovalBound (ε / ((36 : ℕ) * (1 + K) ^ 2)) / (2 : ℕ)

end ArithmeticRemoval

/-- The almost-all Balog–Szemerédi–Gowers modulus `Δ(L, η)`: the proportion of pairs whose sum may
lie outside `P` in `exists_subset_card_sdiff_le_card_add_le_of_card_le'`. -/
noncomputable def delta (L η : ℝ) : ℝ :=
  min (η / (16 : ℕ)) (ArithmeticRemoval.removalConst ((16 : ℕ) * ((4 : ℕ) * L ^ 3) ^ 7)
    (η / ((8 : ℕ) * L ^ 3)) / (4 : ℕ))

/-- The number of translates `𝒞(K, ε; η) = ⌈4 * K / Δ(2 * K, η) * log (4 / ε)⌉`. -/
noncomputable def C (K ε η : ℝ) : ℕ :=
  ⌈(4 : ℕ) * K / delta ((2 : ℕ) * K) η * Real.log ((4 : ℕ) / ε)⌉₊

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Theorem 8** of Bollobás, Leader and Tiba. Let `A` and `B` be finite nonempty subsets of an
abelian group, `K ≥ 1` and `0 < ε ≤ 1 / 2`. There are `A' ⊆ A` and `B' ⊆ B` with
`#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` such that, for `c = C K ε (ε / 4)` points
`b₁, …, b_c` chosen independently and uniformly at random from `B`,
`𝔼 #(A + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_subset_min_le_expectCardAdd' {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤
        𝔼 f : Fin (C K ε (ε / 4)) → B, (#(A + univ.image fun i ↦ (f i : G)) : ℝ) :=
  sorry

/-- **Theorem 8'** of Bollobás, Leader and Tiba. Let `A` and `B` be finite nonempty subsets of an
abelian group, `K ≥ 1` and `0 < ε ≤ 1 / 2`. There are `A' ⊆ A` and `B' ⊆ B` with
`#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` such that, for `c = C K ε (ε ^ 2 / (100 * K))`
points `b₁, …, b_c` chosen independently and uniformly at random from `B'`,
`𝔼 #(A' + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A') (K * #B')`. -/
theorem exists_subset_min_le_expectCardAdd_subset' {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A')) (K * #B') ≤
        𝔼 f : Fin (C K ε (ε ^ 2 / (100 * K))) → B', (#(A' + univ.image fun i ↦ (f i : G)) : ℝ) :=
  sorry

/-- **Theorem 8** of Bollobás, Leader and Tiba, as stated in the paper. For all `K` and `ε > 0`
there is `c` such that for all finite nonempty subsets `A` and `B` of an abelian group there are
`A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` and
`𝔼 #(A + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_forall_exists_subset_min_le_expectCardAdd' (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
      A.Nonempty → B.Nonempty → ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
        min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤
          𝔼 f : Fin c → B, (#(A + univ.image fun i ↦ (f i : G)) : ℝ) :=
  sorry

/-- **Theorem 8'** of Bollobás, Leader and Tiba, as stated in the paper. For all `K` and `ε > 0`
there is `c` such that for all finite nonempty subsets `A` and `B` of an abelian group there are
`A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and `#B' ≥ (1 - ε) * #B` and
`𝔼 #(A' + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A') (K * #B')`, where `b₁, …, b_c` are
chosen from `B'`. -/
theorem exists_forall_exists_subset_min_le_expectCardAdd_subset' (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] {A B : Finset G},
      A.Nonempty → B.Nonempty → ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
        min (min ((1 - ε) * #(A' + B')) (K * #A')) (K * #B') ≤
          𝔼 f : Fin c → B', (#(A' + univ.image fun i ↦ (f i : G)) : ℝ) :=
  sorry

/-- The almost-all Balog–Szemerédi–Gowers modulus is positive. -/
theorem delta_pos' {L η : ℝ} (hL : 1 ≤ L) (hη : 0 < η) : 0 < delta L η :=
  sorry

/-- **The almost-all Balog–Szemerédi–Gowers theorem.** Let `X` and `Y` be finite nonempty subsets
of an abelian group, let `L ≥ 1` and `0 < η ≤ 1`, and let `P` be a finite set with
`#P ≤ L * min #X #Y`. If at most `delta L η * #X * #Y` pairs of `X ×ˢ Y` have their sum outside
`P`, then one can remove at most `η * #X` elements from `X` and at most `η * #Y` elements from `Y`
so that the sumset of the remaining sets has at most `#P + η * min #X #Y` elements. -/
theorem exists_subset_card_sdiff_le_card_add_le_of_card_le' {L η : ℝ} {X Y P : Finset G}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hL : 1 ≤ L) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hP : #P ≤ L * min (#X : ℝ) #Y)
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ delta L η * (#X * #Y)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, #(X \ X') ≤ η * #X ∧ #(Y \ Y') ≤ η * #Y ∧
      #(X' + Y') ≤ #P + η * min (#X : ℝ) #Y :=
  sorry

namespace ArithmeticRemoval

/-- The threshold of the arithmetic removal lemma is positive. -/
theorem removalConst_pos' {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) : 0 < removalConst K ε :=
  sorry

/-- **Arithmetic removal lemma in a set of small doubling.** Let `X` be a finite subset of an
abelian group with `#(X + X) ≤ K * #X`, and let `A`, `B`, `C ⊆ X`. If `a + b = c` has at most
`δ * #X ^ 2` solutions with `a ∈ A`, `b ∈ B`, `c ∈ C`, where `0 ≤ δ ≤ removalConst K ε`, then one
can remove at most `ε * #X` elements from each of `A`, `B` and `C` so that no solution remains. -/
theorem exists_subset_card_sdiff_le_forall_add_ne' {X A B C : Finset G} {K ε δ : ℝ}
    (hA : A ⊆ X) (hB : B ⊆ X) (hC : C ⊆ X) (hK : 0 ≤ K) (hXX : #(X + X) ≤ K * #X) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ removalConst K ε)
    (hsol : #{x ∈ A ×ˢ B ×ˢ C | x.1 + x.2.1 = x.2.2} ≤ δ * #X ^ 2) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, ∃ C' ⊆ C, #(A \ A') ≤ ε * #X ∧ #(B \ B') ≤ ε * #X ∧ #(C \ C') ≤ ε * #X ∧
      ∀ a ∈ A', ∀ b ∈ B', ∀ c ∈ C', a + b ≠ c :=
  sorry

end ArithmeticRemoval

namespace Cleanup

/-- **The cleanup lemma.** Let `X` and `Y` be finite nonempty subsets of an abelian group with
`#(X + Y) ≤ D * min #X #Y`, where `D ≥ 1`, and let `P` be a finite set. If at most
`δ * #X * #Y` pairs of `X ×ˢ Y` have their sum outside `P`, where
`0 ≤ δ ≤ removalConst (16 * D ^ 7) (ρ / D)`, then one can remove at most `ρ * min #X #Y`
elements from each of `X` and `Y` so that the sumset of the remaining sets has at most
`#P + ρ * min #X #Y` elements. -/
theorem exists_subset_card_sdiff_le_card_add_le' {X Y P : Finset G} (hX : X.Nonempty)
    (hY : Y.Nonempty) {D ρ δ : ℝ} (hD : 1 ≤ D) (hρ : 0 < ρ)
    (hS : #(X + Y) ≤ D * min (#X : ℝ) #Y) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ ArithmeticRemoval.removalConst (16 * D ^ 7) (ρ / D))
    (hbad : #{p ∈ X ×ˢ Y | p.1 + p.2 ∉ P} ≤ δ * (#X * #Y)) :
    ∃ X₀ ⊆ X, ∃ Y₀ ⊆ Y, #(X \ X₀) ≤ ρ * min (#X : ℝ) #Y ∧ #(Y \ Y₀) ≤ ρ * min (#X : ℝ) #Y ∧
      #(X₀ + Y₀) ≤ #P + ρ * min (#X : ℝ) #Y :=
  sorry

end Cleanup

namespace FewTranslates

/-- The constant `ε(β) = β / 10 ^ 7` of Theorem 7 of Bollobás, Leader and Tiba. -/
noncomputable def epsilon (β : ℝ) : ℝ := β / (10 : ℕ) ^ 7

/-- The number of points `c(α, β)` of Theorems 4 and 7 of Bollobás, Leader and Tiba: one more than
the number `C K μ (μ ^ 2 / (100 * K))` of translates of Theorem 8' for `K = 4 / α` and
`μ = α * epsilon β / 100`, plus `⌈64 / α⌉ ^ 2 + 2 * ⌈32 / (α * β)⌉ + 10`. -/
noncomputable def c (α β : ℝ) : ℕ :=
  C ((4 : ℕ) / α) (α * epsilon β / (100 : ℕ))
      ((α * epsilon β / (100 : ℕ)) ^ 2 / ((100 : ℕ) * ((4 : ℕ) / α))) +
    ⌈(64 : ℕ) / α⌉₊ ^ 2 + 2 * ⌈(32 : ℕ) / (α * β)⌉₊ + 11

end FewTranslates

section ZMod

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 4** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. Then some `D ⊆ B` of at most
`c α β` points has `#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hAB : α * #B ≤ #A) (hBA : α * #A ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α β ∧ #A + #B - 1 ≤ #(A + D) :=
  sorry

/-- **Theorem 3** of Bollobás, Leader and Tiba. If `A, B ⊆ ZMod p` have `#A = #B` and
`3 * #B ≤ p`, then some `D ⊆ B` of at most `c 1 (1 / 3)` points has
`#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add_of_card_eq' {A B : Finset (ZMod p)}
    (hAB : #A = #B) (hp : 3 * #B ≤ p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c 1 (1 / 3) ∧ #A + #B - 1 ≤ #(A + D) :=
  sorry

/-- **Theorem 7** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`2 ≤ #A`, `2 ≤ #B`, `α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. If every
`D ⊆ B` of at most `c α β` points has `#(A + D) ≤ #A + #B - 1 + r`, where
`r ≤ α * epsilon β * #B`, then `B` lies in an arithmetic progression of `#B + r` terms. -/
theorem exists_subset_arithProg_of_forall_card_add_le_mul_card' {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : α * #B ≤ #A)
    (hBA : α * #A ≤ #B) (hp : #A + #B ≤ (1 - β) * p) {r : ℤ}
    (hr : r ≤ α * FewTranslates.epsilon β * #B)
    (h : ∀ D ⊆ B, #D ≤ FewTranslates.c α β → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ b d : ZMod p, B ⊆ (range (#B + r).toNat).image fun i : ℕ ↦ b + i * d :=
  sorry

/-- **Theorem 9** of Bollobás, Leader and Tiba. Let `β > 0` and let `A ⊆ ZMod p` with
`2 * #A ≤ (1 - β) * p` and `c 1 β * d + 1 ≤ epsilon β * #A`. If at most `d` partners `b ∈ F a`
are forbidden for each `a ∈ A`, then the restricted sumset of the sums `a + b` with `a, b ∈ A`
and `b ∉ F a` has at least `2 * #A - 1 - 2 * d` points. -/
theorem two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset' {β : ℝ} (hβ : 0 < β)
    {A : Finset (ZMod p)} {F : ZMod p → Finset (ZMod p)} {d : ℕ} (hF : ∀ a ∈ A, #(F a) ≤ d)
    (hA : FewTranslates.c 1 β * d + 1 ≤ FewTranslates.epsilon β * #A)
    (hp : 2 * #A ≤ (1 - β) * p) :
    2 * #A - 1 - 2 * d ≤ #(((A ×ˢ A).filter fun (a, b) ↦ b ∉ F a).image fun (a, b) ↦ a + b) :=
  sorry

/-- **Theorem 5** of Bollobás, Leader and Tiba, with `α = β / (2 * 10 ^ 7)`. Let `β > 0` and let
`A, B ⊆ ZMod p` with `B` nonempty, `2 * 10 ^ 7 * #B ≤ β * #A` and `#A + #B ≤ (1 - β) * p`. Then
some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_mul_card_le' {β : ℝ} (hβ : 0 < β) {A B : Finset (ZMod p)}
    (hB : B.Nonempty) (hBA : 2 * 10 ^ 7 * #B ≤ β * #A) (hp : #A + #B ≤ (1 - β) * p) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) :=
  sorry

/-- **Theorem 6** of Bollobás, Leader and Tiba, with `72 * #A ≤ p` in place of
`#A ≤ 2⁻²⁰ * p`. If `B ⊆ ZMod p` is an interval of `n ≥ 1` residues and `#B ≤ #A ≤ p / 72`, then
some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_eq_image_range' {A B : Finset (ZMod p)} {x : ZMod p} {n : ℕ}
    (hn : n ≠ 0) (hB : B = (range n).image fun i : ℕ ↦ x + i) (hBA : #B ≤ #A)
    (hAp : 72 * #A ≤ p) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) :=
  sorry

end ZMod

/-- **Theorem 1** of Bollobás, Leader and Tiba. If `A, B ⊆ ℤ` are finite, `B` is nonempty and
`#B ≤ #A`, then some `b₁, b₂, b₃ ∈ B` have `#A + #B - 1 ≤ #(A + {b₁, b₂, b₃})`. -/
theorem exists_le_card_add_three_of_card_le' {A B : Finset ℤ} (hB : B.Nonempty)
    (hBA : #B ≤ #A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, #A + #B - 1 ≤ #(A + {b₁, b₂, b₃}) :=
  sorry

/-- **Theorem 2** of Bollobás, Leader and Tiba. Let `α > 0` and let `A, B ⊆ ℤ` be finite with
`B` nonempty and `α * #B ≤ #A`. Then some `D ⊆ B` of at most `c α (1 / 2)` points has
`#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add_of_mul_card_le_int' {α : ℝ} (hα : 0 < α)
    {A B : Finset ℤ} (hB : B.Nonempty) (hAB : α * #B ≤ #A) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α (1 / 2) ∧ #A + #B - 1 ≤ #(A + D) :=
  sorry

section Continuous

open MeasureTheory

/-- **Corollary 10** of Bollobás, Leader and Tiba. If `A ⊆ ℝ` is bounded and measurable, `B ⊆ ℝ`
is compact and nonempty and `volume B ≤ volume A`, then
`volume A + volume B ≤ volume (A + {b₁, b₂, b₃})` for some `b₁, b₂, b₃ ∈ B`. -/
theorem exists_le_volume_add_three_of_volume_le' {A B : Set ℝ} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) (hB : IsCompact B) (hBne : B.Nonempty)
    (hBA : volume B ≤ volume A) :
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, volume A + volume B ≤ volume (A + {b₁, b₂, b₃}) :=
  sorry

/-- **Corollary 11** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A` and `B` be compact
sets in the circle with `B` nonempty, `α * volume.real B ≤ volume.real A` and
`volume.real A + volume.real B ≤ 1 - β`. Then some `D ⊆ B` of at most
`c (min (α / 2) (β / (4 * 10 ^ 7))) (β / 2)` points has
`volume.real A + volume.real B ≤ volume.real (A + D)`. -/
theorem exists_finset_le_volume_add' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Set UnitAddCircle} (hA : IsCompact A) (hB : IsCompact B) (hBne : B.Nonempty)
    (hAB : α * volume.real B ≤ volume.real A) (hABp : volume.real A + volume.real B ≤ 1 - β) :
    ∃ D : Finset UnitAddCircle, ↑D ⊆ B ∧
      #D ≤ FewTranslates.c (min (α / 2) (β / (4 * 10 ^ 7))) (β / 2) ∧
      volume.real A + volume.real B ≤ volume.real (A + (D : Set UnitAddCircle)) :=
  sorry

end Continuous

end LargeSumsetsFromSmallSubsets
