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

The results of Section 1 of Bollobás, Leader and Tiba, *Large sumsets from small subsets*,
[arXiv:2204.07559](https://arxiv.org/abs/2204.07559), with explicit constants, in the order of the
paper: Theorems 1 and 2 in `ℤ`, Theorems 3 to 7 in `ZMod p`, Theorem 8 in abelian groups, Theorem 9
in `ZMod p`, Corollary 10 in `ℝ` and Corollary 11 in `UnitAddCircle`. The numbers of translates are
given by `C` and `FewTranslates.c`, which are defined through Mathlib's `triangleRemovalBound`.

The expected size of `A + {b₁, …, b_c}`, for `b₁, …, b_c` chosen independently and uniformly at
random from `B`, is the average over the functions `f : Fin c → B` of the size of the sumset of `A`
and the set of values of `f`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace LargeSumsetsFromSmallSubsets

/-- The number of translates `⌈(triangleRemovalBound ((ε / K) ^ 100))⁻¹ ^ 2⌉`, after `K` is raised
to at least `1` and `ε` is lowered to at most `1 / 2`. -/
noncomputable def C (K ε : ℝ) : ℕ :=
  ⌈(SimpleGraph.triangleRemovalBound ((min ε ((1 : ℕ) / (2 : ℕ)) / max K 1) ^ 100))⁻¹ ^ 2⌉₊

namespace FewTranslates

/-- The constant `ε(β) = β / 10 ^ 7` of Theorem 7 of Bollobás, Leader and Tiba. -/
noncomputable def ε₀ (β : ℝ) : ℝ := β / (10 : ℕ) ^ 7

/-- The number of points `c(α, β)` of Theorems 4 and 7 of Bollobás, Leader and Tiba:
`2 * C K μ` for `K = 4 / α` and `μ = α * β / 10 ^ 9`. -/
noncomputable def c (α β : ℝ) : ℕ := 2 * C ((4 : ℕ) / α) (α * β / (10 : ℕ) ^ 9)

end FewTranslates

variable {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G] [DecidableEq G]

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

/-- **Theorem 3** of Bollobás, Leader and Tiba. If `A, B ⊆ ZMod p` have `#A = #B` and
`3 * #B ≤ p`, then some `D ⊆ B` of at most `c 1 (1 / 3)` points has
`#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add_of_card_eq' {A B : Finset (ZMod p)}
    (hAB : #A = #B) (hp : 3 * #B ≤ p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c 1 (1 / 3) ∧ #A + #B - 1 ≤ #(A + D) :=
  sorry

/-- **Theorem 4** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. Then some `D ⊆ B` of at most
`c α β` points has `#A + #B - 1 ≤ #(A + D)`. -/
theorem exists_subset_card_le_add_le_card_add' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {A B : Finset (ZMod p)} (hAB : α * #B ≤ #A) (hBA : α * #A ≤ #B)
    (hp : #A + #B ≤ (1 - β) * p) :
    ∃ D ⊆ B, #D ≤ FewTranslates.c α β ∧ #A + #B - 1 ≤ #(A + D) :=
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

/-- **Theorem 7** of Bollobás, Leader and Tiba. Let `α, β > 0` and let `A, B ⊆ ZMod p` with
`2 ≤ #A`, `2 ≤ #B`, `α * #B ≤ #A`, `α * #A ≤ #B` and `#A + #B ≤ (1 - β) * p`. If every
`D ⊆ B` of at most `c α β` points has `#(A + D) ≤ #A + #B - 1 + r`, where
`r ≤ α * ε₀ β * #B`, then `B` lies in an arithmetic progression of `#B + r` terms. -/
theorem exists_subset_arithProg_of_forall_card_add_le_mul_card' {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {A B : Finset (ZMod p)} (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hAB : α * #B ≤ #A)
    (hBA : α * #A ≤ #B) (hp : #A + #B ≤ (1 - β) * p) {r : ℤ}
    (hr : r ≤ α * FewTranslates.ε₀ β * #B)
    (h : ∀ D ⊆ B, #D ≤ FewTranslates.c α β → #(A + D) ≤ #A + #B - 1 + r) :
    ∃ b d : ZMod p, B ⊆ (range (#B + r).toNat).image fun i : ℕ ↦ b + i * d :=
  sorry

/-- **Theorem 8** of Bollobás, Leader and Tiba. Let `A` and `B` be finite nonempty subsets of an
abelian group and `ε > 0`. There are `A' ⊆ A` and `B' ⊆ B` with `#A' ≥ (1 - ε) * #A` and
`#B' ≥ (1 - ε) * #B` such that, for `c = C K ε` points `b₁, …, b_c` chosen independently and
uniformly at random from `B`,
`𝔼 #(A + {b₁, …, b_c}) ≥ min ((1 - ε) * #(A' + B')) (K * #A) (K * #B)`. -/
theorem exists_subset_min_le_expectCardAdd' (K : ℝ) {ε : ℝ} (hε : 0 < ε) {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * #A ≤ #A' ∧ (1 - ε) * #B ≤ #B' ∧
      min (min ((1 - ε) * #(A' + B')) (K * #A)) (K * #B) ≤
        𝔼 f : Fin (C K ε) → B, (#(A + univ.image fun i ↦ (f i : G)) : ℝ) :=
  sorry

/-- **Theorem 9** of Bollobás, Leader and Tiba. Let `β > 0` and let `A ⊆ ZMod p` with
`2 * #A ≤ (1 - β) * p` and `c 1 β * d + 1 ≤ ε₀ β * #A`. If at most `d` partners `b ∈ F a` are
forbidden for each `a ∈ A`, then the restricted sumset of the sums `a + b` with `a, b ∈ A` and
`b ∉ F a` has at least `2 * #A - 1 - 2 * d` points. -/
theorem two_mul_card_sub_one_sub_two_mul_le_card_restricted_sumset' {β : ℝ} (hβ : 0 < β)
    {A : Finset (ZMod p)} {F : ZMod p → Finset (ZMod p)} {d : ℕ} (hF : ∀ a ∈ A, #(F a) ≤ d)
    (hA : FewTranslates.c 1 β * d + 1 ≤ FewTranslates.ε₀ β * #A)
    (hp : 2 * #A ≤ (1 - β) * p) :
    2 * #A - 1 - 2 * d ≤ #(((A ×ˢ A).filter fun (a, b) ↦ b ∉ F a).image fun (a, b) ↦ a + b) :=
  sorry

section Continuous

open MeasureTheory

/-- **Corollary 10** of Bollobás, Leader and Tiba. If `A, B ⊆ ℝ` are compact and nonempty and
`volume B ≤ volume A`, then `volume A + volume B ≤ volume (A + {b₁, b₂, b₃})` for some
`b₁, b₂, b₃ ∈ B`. -/
theorem exists_le_volume_add_three_of_volume_le' {A B : Set ℝ} (hA : IsCompact A)
    (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty) (hBA : volume B ≤ volume A) :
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
