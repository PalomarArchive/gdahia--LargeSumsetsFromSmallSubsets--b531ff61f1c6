/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The semicircle bound

If `z₁, …, z_N` lie on the unit circle, some half-open semicircle contains at least
`(N + ‖∑ i, z i‖) / 2` of them. The proof integrates `cos θ` against the signed count of points in
the semicircle centered at `θ`.

For the points `e (y) = exp (2 * π * I * y / p)` with `y` in a set `Y ⊆ ZMod p`, `p` an odd prime,
the points of `Y` in such a semicircle are reductions of integers in an interval
`[c, c + (p - 1) / 2]`.

## Main definitions

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.InSemicircle x`: the angle `x` lies in
  `[-π / 2, π / 2)` modulo `2 * π`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_card_add_sum_cos_le`: the semicircle
  bound for a family of angles.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_card_add_norm_le_card_filter`: the
  semicircle bound in `ZMod p`.
-/

@[expose] public section

open Finset Real MeasureTheory intervalIntegral

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

/-- The angle `x` lies in `[-π / 2, π / 2)` modulo `2 * π`. -/
def InSemicircle (x : ℝ) : Prop := 0 < cos x ∨ (cos x = 0 ∧ sin x < 0)

private lemma inSemicircle_sub_two_pi {x : ℝ} : InSemicircle (x - 2 * π) ↔ InSemicircle x := by
  simp [InSemicircle, cos_sub_two_pi, sin_sub_two_pi]

private lemma inSemicircle_sub_pi {x : ℝ} : InSemicircle (x - π) ↔ ¬ InSemicircle x := by
  have := sin_sq_add_cos_sq x
  simp only [InSemicircle, cos_sub_pi, sin_sub_pi]
  constructor
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩) <;> linarith
  · intro h
    push Not at h
    rcases h.1.lt_or_eq with hc | hc
    · left
      linarith
    · right
      refine ⟨by linarith, ?_⟩
      have hs : sin x ≠ 0 := by
        intro hs
        rw [hs, hc] at this
        norm_num at this
      linarith [(h.2 hc).lt_of_ne hs.symm]

/-- An angle in the semicircle differs from an integer multiple of `2 * π` by an element of
`[-π / 2, π / 2)`. -/
private lemma InSemicircle.exists_int {x : ℝ} (hx : InSemicircle x) :
    ∃ k : ℤ, -(π / 2) ≤ x - k * (2 * π) ∧ x - k * (2 * π) < π / 2 := by
  have hpi := pi_pos
  have h1 := Int.floor_le ((x + π / 2) / (2 * π))
  have h2 := Int.lt_floor_add_one ((x + π / 2) / (2 * π))
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity)] at h2
  refine ⟨⌊(x + π / 2) / (2 * π)⌋, by linarith, ?_⟩
  by_contra! hge
  have hc := cos_sub_int_mul_two_pi x ⌊(x + π / 2) / (2 * π)⌋
  have hs := sin_sub_int_mul_two_pi x ⌊(x + π / 2) / (2 * π)⌋
  rcases hge.lt_or_eq with hlt | heq
  · have := cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
    rcases hx with h | ⟨h, -⟩ <;> linarith
  · rw [← heq, cos_pi_div_two] at hc
    rw [← heq, sin_pi_div_two] at hs
    rcases hx with h | ⟨-, h⟩ <;> linarith

open Classical in
/-- `cos (θ - α)`, with its sign flipped unless `ψ` lies in the semicircle centered at `θ`. -/
private noncomputable def semicircleCos (ψ α θ : ℝ) : ℝ :=
  if InSemicircle (ψ - θ) then cos (θ - α) else -cos (θ - α)

private lemma periodic_semicircleCos (ψ α : ℝ) :
    Function.Periodic (semicircleCos ψ α) (2 * π) := by
  classical
  intro θ
  simp only [semicircleCos]
  rw [(by ring : ψ - (θ + 2 * π) = ψ - θ - 2 * π), (by ring : θ + 2 * π - α = θ - α + 2 * π),
    cos_add_two_pi]
  exact if_congr inSemicircle_sub_two_pi rfl rfl

private lemma semicircleCos_eqOn_left (ψ α : ℝ) :
    Set.EqOn (semicircleCos ψ α) (fun θ ↦ cos (θ - α)) (Set.uIoo (ψ - π / 2) (ψ + π / 2)) := by
  intro θ hθ
  rw [Set.uIoo_of_le (by linarith [pi_pos])] at hθ
  have : 0 < cos (ψ - θ) := cos_pos_of_mem_Ioo ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  simp [semicircleCos, InSemicircle, this]

private lemma semicircleCos_eqOn_right (ψ α : ℝ) :
    Set.EqOn (semicircleCos ψ α) (fun θ ↦ -cos (θ - α))
      (Set.uIoo (ψ + π / 2) (ψ + 3 * π / 2)) := by
  intro θ hθ
  rw [Set.uIoo_of_le (by linarith [pi_pos])] at hθ
  have : cos (ψ - θ) < 0 := by
    rw [← cos_neg, neg_sub]
    exact cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2])
  simp [semicircleCos, InSemicircle, this.not_gt, this.ne]

private lemma intervalIntegrable_semicircleCos (ψ α a b : ℝ) :
    IntervalIntegrable (semicircleCos ψ α) volume a b := by
  have h₁ : IntervalIntegrable (semicircleCos ψ α) volume (ψ - π / 2) (ψ + π / 2) :=
    ((by fun_prop : Continuous fun θ ↦ cos (θ - α)).intervalIntegrable _ _).congr_uIoo
      (semicircleCos_eqOn_left ψ α).symm
  have h₂ : IntervalIntegrable (semicircleCos ψ α) volume (ψ + π / 2) (ψ + 3 * π / 2) :=
    ((by fun_prop : Continuous fun θ ↦ -cos (θ - α)).intervalIntegrable _ _).congr_uIoo
      (semicircleCos_eqOn_right ψ α).symm
  refine (periodic_semicircleCos ψ α).intervalIntegrable two_pi_pos.ne' (t := ψ - π / 2) ?_ a b
  rw [(by ring : ψ - π / 2 + 2 * π = ψ + 3 * π / 2)]
  exact h₁.trans h₂

private lemma integral_semicircleCos (ψ α : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, semicircleCos ψ α θ = 4 * cos (ψ - α) := by
  have h := (periodic_semicircleCos ψ α).intervalIntegral_add_eq 0 (ψ - π / 2)
  rw [zero_add, (by ring : ψ - π / 2 + 2 * π = ψ + 3 * π / 2)] at h
  rw [h, ← integral_add_adjacent_intervals (intervalIntegrable_semicircleCos ψ α _ (ψ + π / 2))
    (intervalIntegrable_semicircleCos ψ α _ _), integral_congr_uIoo (semicircleCos_eqOn_left ψ α),
    integral_congr_uIoo (semicircleCos_eqOn_right ψ α), intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_right cos α, intervalIntegral.integral_comp_sub_right cos α,
    integral_cos, integral_cos, (by ring : ψ + π / 2 - α = ψ - α + π / 2),
    (by ring : ψ - π / 2 - α = ψ - α - π / 2), (by ring : ψ + 3 * π / 2 - α = ψ - α + π / 2 + π),
    sin_add_pi, sin_add_pi_div_two, sin_sub_pi_div_two]
  ring

private lemma semicircleCos_self (α θ : ℝ) : semicircleCos α α θ = |cos (θ - α)| := by
  rw [semicircleCos, ← cos_neg, neg_sub]
  grind [InSemicircle, abs_of_nonneg, abs_of_nonpos]

open Classical in
/-- The number of angles `ψ i`, `i ∈ s`, in the semicircle centered at `θ`. -/
private noncomputable def semicircleCount {ι : Type*} (s : Finset ι) (ψ : ι → ℝ) (θ : ℝ) : ℕ :=
  #(s.filter fun i ↦ InSemicircle (ψ i - θ))

private lemma semicircleCount_add_pi {ι : Type*} (s : Finset ι) (ψ : ι → ℝ) (θ : ℝ) :
    semicircleCount s ψ (θ + π) + semicircleCount s ψ θ = #s := by
  classical
  have h : s.filter (fun i ↦ InSemicircle (ψ i - (θ + π))) =
      s.filter (fun i ↦ ¬ InSemicircle (ψ i - θ)) := by
    refine filter_congr ?_
    intro i _
    rw [(by ring : ψ i - (θ + π) = ψ i - θ - π), inSemicircle_sub_pi]
  rw [semicircleCount, semicircleCount, h, add_comm]
  exact card_filter_add_card_filter_not _

private lemma sum_semicircleCos {ι : Type*} (s : Finset ι) (ψ : ι → ℝ) (α θ : ℝ) :
    ∑ i ∈ s, semicircleCos (ψ i) α θ = (2 * semicircleCount s ψ θ - #s) * cos (θ - α) := by
  classical
  have h : (#(s.filter fun i ↦ InSemicircle (ψ i - θ)) : ℝ) +
      #(s.filter fun i ↦ ¬ InSemicircle (ψ i - θ)) = #s := by
    exact_mod_cast card_filter_add_card_filter_not _
  simp only [semicircleCos, semicircleCount]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linear_combination -cos (θ - α) * h

open Classical in
/-- **The semicircle bound.** For angles `ψ i`, `i ∈ s`, and any `α`, some semicircle contains at
least `(#s + ∑ i ∈ s, cos (ψ i - α)) / 2` of them. -/
lemma exists_card_add_sum_cos_le {ι : Type*} (s : Finset ι) (ψ : ι → ℝ) (α : ℝ) :
    ∃ θ, #s + ∑ i ∈ s, cos (ψ i - α) ≤ 2 * #(s.filter fun i ↦ InSemicircle (ψ i - θ)) := by
  classical
  have hbdd : BddAbove (Set.range (semicircleCount s ψ)) :=
    ⟨#s, by rintro _ ⟨θ, rfl⟩; exact card_filter_le _ _⟩
  obtain ⟨θ₀, hθ₀⟩ := Nat.sSup_mem (Set.range_nonempty (semicircleCount s ψ)) hbdd
  refine ⟨θ₀, ?_⟩
  have hle (θ : ℝ) : (semicircleCount s ψ θ : ℝ) ≤ semicircleCount s ψ θ₀ := by
    exact_mod_cast hθ₀ ▸ le_csSup hbdd ⟨θ, rfl⟩
  have hpt (θ : ℝ) : ∑ i ∈ s, semicircleCos (ψ i) α θ ≤
      (2 * semicircleCount s ψ θ₀ - #s) * semicircleCos α α θ := by
    rw [sum_semicircleCos, semicircleCos_self]
    have h1 := hle θ
    have h2 := hle (θ + π)
    have h3 : (semicircleCount s ψ (θ + π) : ℝ) + semicircleCount s ψ θ = #s := by
      exact_mod_cast semicircleCount_add_pi s ψ θ
    have habs : |2 * (semicircleCount s ψ θ : ℝ) - #s| ≤ 2 * semicircleCount s ψ θ₀ - #s :=
      abs_le.2 ⟨by linarith, by linarith⟩
    grw [← habs, ← abs_mul]
    exact le_abs_self _
  have hsum : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, semicircleCos (ψ i) α θ) volume 0 (2 * π) := by
    have := IntervalIntegrable.sum s
      (fun i _ ↦ intervalIntegrable_semicircleCos (ψ i) α 0 (2 * π))
    simpa only [Finset.sum_fn] using this
  have hint := integral_mono_on two_pi_pos.le hsum
    ((intervalIntegrable_semicircleCos α α 0 (2 * π)).const_mul _) (fun θ _ ↦ hpt θ)
  rw [integral_finsetSum (fun i _ ↦ intervalIntegrable_semicircleCos (ψ i) α 0 (2 * π)),
    intervalIntegral.integral_const_mul, integral_semicircleCos, sub_self, cos_zero] at hint
  simp_rw [integral_semicircleCos, ← mul_sum] at hint
  rw [semicircleCount] at hint
  linarith

/-- Rescaling a half-turn: if `x - r = q / (2 * π) * (φ + π / 2)` with `q > 0` and
`-(π / 2) ≤ φ < π / 2`, then `r ≤ x < r + q / 2`. -/
private lemma le_and_lt_add_of_sub_eq {q x r φ : ℝ} (hq : 0 < q)
    (hx : x - r = q / (2 * π) * (φ + π / 2)) (h₁ : -(π / 2) ≤ φ) (h₂ : φ < π / 2) :
    r ≤ x ∧ x < r + q / 2 := by
  have hpi := pi_pos
  have : q / (2 * π) * (φ + π / 2) < q / (2 * π) * π :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  rw [(by field_simp : q / (2 * π) * π = q / 2)] at this
  exact ⟨by nlinarith [mul_nonneg (by positivity : 0 ≤ q / (2 * π)) (by linarith : 0 ≤ φ + π / 2)],
    by linarith⟩

/-- For odd `p`, an integer `z` with `r ≤ z < r + p / 2` lies in `[⌈r⌉, ⌈r⌉ + (p - 1) / 2]`. -/
private lemma mem_Icc_ceil_of_le_of_lt {p : ℕ} (hodd : p % 2 = 1) {r : ℝ} {z : ℤ} (h₁ : r ≤ z)
    (h₂ : (z : ℝ) < r + p / 2) : z ∈ Icc ⌈r⌉ (⌈r⌉ + ((p - 1) / 2 : ℕ)) := by
  have hceil := Int.le_ceil r
  have h2 : 2 * (z - ⌈r⌉) < p := by
    have : ((2 * (z - ⌈r⌉) : ℤ) : ℝ) < (p : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact mem_Icc.2 ⟨Int.ceil_le.2 h₁, by grind⟩

variable {p : ℕ} [Fact p.Prime]

/-- A residue `y` whose angle `2 * π * y.val / p` lies in the semicircle centered at `θ` is the
reduction of an integer in `[c, c + (p - 1) / 2]`, where `c = ⌈p * θ / (2 * π) - p / 4⌉`. -/
private lemma exists_mem_Icc_intCast_eq (hp : p ≠ 2) {θ : ℝ} {y : ZMod p}
    (hy : InSemicircle (2 * π * y.val / p - θ)) :
    ∃ z ∈ Icc ⌈p * θ / (2 * π) - p / 4⌉ (⌈p * θ / (2 * π) - p / 4⌉ + ((p - 1) / 2 : ℕ)),
      (z : ZMod p) = y := by
  obtain ⟨k, hk₁, hk₂⟩ := hy.exists_int
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ((y.val - p * k : ℤ) : ℝ) - (p * θ / (2 * π) - p / 4) =
      p / (2 * π) * (2 * π * y.val / p - θ - k * (2 * π) + π / 2) := by
    push_cast
    field_simp
    ring
  obtain ⟨hz₁, hz₂⟩ := le_and_lt_add_of_sub_eq hp0 key hk₁ hk₂
  exact ⟨y.val - p * k, mem_Icc_ceil_of_le_of_lt
    (Nat.odd_iff.1 ((Fact.out : p.Prime).odd_of_ne_two hp)) hz₁ hz₂, by simp⟩

/-- **The semicircle bound in `ZMod p`.** For an odd prime `p` and `Y ⊆ ZMod p`, at least
`(#Y + ‖∑ y ∈ Y, e y‖) / 2` elements of `Y` are reductions of integers in an interval
`[c, c + (p - 1) / 2]`. -/
lemma exists_card_add_norm_le_card_filter (hp : p ≠ 2) (Y : Finset (ZMod p)) :
    ∃ c : ℤ, #Y + ‖∑ y ∈ Y, ZMod.stdAddChar y‖ ≤
      2 * #(Y.filter (· ∈ (Icc c (c + ((p - 1) / 2 : ℕ))).image (Int.cast : ℤ → ZMod p))) := by
  set W := ∑ y ∈ Y, ZMod.stdAddChar y with hW
  have hcos : ∑ y ∈ Y, cos (2 * π * y.val / p - Complex.arg W) = ‖W‖ := by
    have h1 : (‖W‖ : ℂ) =
        ∑ y ∈ Y, Complex.exp (((2 * π * y.val / p - Complex.arg W : ℝ) : ℂ) * Complex.I) := by
      calc (‖W‖ : ℂ)
          = ‖W‖ * Complex.exp (Complex.arg W * Complex.I) *
              Complex.exp (-(Complex.arg W * Complex.I)) := by
            rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        _ = W * Complex.exp (-(Complex.arg W * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
        _ = _ := by
            rw [hW, sum_mul]
            congr with y
            rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_add]
            congr 1
            push_cast
            ring
    have h2 := congrArg Complex.re h1
    simp_rw [Complex.ofReal_re, Complex.re_sum, Complex.exp_ofReal_mul_I_re] at h2
    exact h2.symm
  obtain ⟨θ, hθ⟩ := exists_card_add_sum_cos_le Y (fun y ↦ 2 * π * y.val / p) (Complex.arg W)
  refine ⟨⌈p * θ / (2 * π) - p / 4⌉, ?_⟩
  rw [hcos] at hθ
  grw [hθ]
  gcongr with y _
  intro hyθ
  obtain ⟨z, hz, hzy⟩ := exists_mem_Icc_intCast_eq hp hyθ
  exact mem_image.2 ⟨z, hz, hzy⟩

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
