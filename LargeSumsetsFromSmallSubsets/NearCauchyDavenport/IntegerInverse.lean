/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Progression
public import Mathlib.Data.Int.Interval
import LargeSumsetsFromSmallSubsets.NearCauchyDavenport.Atom
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Two weak inverse theorems for sumsets of integers

Both results reduce a set of integers modulo a suitable `m` and apply the half-expansion bound in
`ZMod m`.

## Main statements

* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.exists_arithProg_of_two_mul_card_add_lt`: a
  set `Y` of `k ≥ 2` integers with `2 * #(Y + Y) < 5 * k - 3` lies in an arithmetic progression of
  length at most `#(Y + Y) - k + 1` whose endpoints are in `Y`.
* `LargeSumsetsFromSmallSubsets.NearCauchyDavenport.max_sub_min_add_one_le`: if `X ⊆ [0, L - 1]`
  contains both endpoints and is dense in it, and `#(S + X) ≤ #S + #X - 1 + E`, then the interval
  hull of `S` has at most `#S + E` elements.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromSmallSubsets.NearCauchyDavenport

/-- Projecting `V` loses at least as many points as projecting a subset `U` of `V`. -/
private lemma card_image_add_card_le {α β : Type*} [DecidableEq β] (f : α → β) {U V : Finset α}
    (h : U ⊆ V) : #(V.image f) + #U ≤ #V + #(U.image f) := by
  classical
  have := card_le_card (image_subset_image (f := f) (union_sdiff_of_subset h).ge)
  rw [image_union] at this
  have := card_union_le (U.image f) ((V \ U).image f)
  have := card_image_le (s := V \ U) (f := f)
  have := card_sdiff_add_card_eq_card h
  grind

/-- Reduction modulo `m` is injective on `m` consecutive integers. -/
lemma intCast_injOn_Ico (m : ℕ) (c : ℤ) :
    Set.InjOn (Int.cast : ℤ → ZMod m) (Set.Ico c (c + m)) := by
  intro a ⟨ha₁, ha₂⟩ b ⟨hb₁, hb₂⟩ h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- In a finite abelian group, `A + B` is everything when `#A + #B` exceeds the order. -/
private lemma add_eq_univ_of_card_lt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (h : Fintype.card G < #A + #B) : A + B = univ := by
  refine eq_univ_of_forall ?_
  intro u
  obtain ⟨_, hu⟩ := inter_nonempty_of_card_lt_card_add_card (subset_univ A)
    (subset_univ (B.image (u - ·)))
    (by rwa [card_univ, card_image_of_injective _ sub_right_injective])
  obtain ⟨ha, hb⟩ := mem_inter.1 hu
  obtain ⟨b, hbB, rfl⟩ := mem_image.1 hb
  exact mem_add.2 ⟨u - b, ha, b, hbB, sub_add_cancel u b⟩

/-- A set containing `1` generates `ZMod m`. -/
private lemma closure_eq_top_of_one_mem {m : ℕ} [NeZero m] {T : Set (ZMod m)}
    (h : (1 : ZMod m) ∈ AddSubgroup.closure T) : AddSubgroup.closure T = ⊤ := by
  refine eq_top_iff.2 ?_
  intro u _
  rw [← ZMod.natCast_zmod_val u, ← nsmul_one]
  exact AddSubgroup.nsmul_mem _ h _

/-- The reduction modulo `m` of a set of integers with greatest common divisor `1` generates
`ZMod m`. -/
private lemma closure_image_intCast_eq_top {m : ℕ} [NeZero m] {Z : Finset ℤ} (hZ : Z.gcd id = 1) :
    AddSubgroup.closure ((Z.image (Int.cast : ℤ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) =
      ⊤ := by
  refine closure_eq_top_of_one_mem ?_
  obtain ⟨c, hc⟩ := Z.gcd_eq_sum_mul id
  rw [hZ] at hc
  have : (1 : ZMod m) = ∑ z ∈ Z, c z • (z : ZMod m) := by
    rw [← Int.cast_one, hc]
    push_cast
    simp [zsmul_eq_mul, mul_comm]
  rw [this]
  refine AddSubgroup.sum_mem _ fun z hz ↦ AddSubgroup.zsmul_mem _ ?_ _
  exact AddSubgroup.subset_closure (mem_coe.2 (mem_image_of_mem _ hz))

private lemma intCast_injOn_erase {Z : Finset ℤ} {M : ℕ} (hZ : Z ⊆ Icc 0 M) :
    Set.InjOn (Int.cast : ℤ → ZMod M) (Z.erase (M : ℤ)) := by
  refine (intCast_injOn_Ico M 0).mono ?_
  intro z hz
  have := mem_Icc.1 (hZ (mem_of_mem_erase hz))
  have := ne_of_mem_erase hz
  constructor <;> grind

/-- Reduction modulo `M` of a subset of `[0, M]` loses at most one point. -/
private lemma card_le_card_image_intCast_add_one {Z : Finset ℤ} {M : ℕ} (hZ : Z ⊆ Icc 0 M) :
    #Z ≤ #(Z.image (Int.cast : ℤ → ZMod M)) + 1 := by
  have := card_le_card (image_subset_image (f := (Int.cast : ℤ → ZMod M)) (erase_subset (M : ℤ) Z))
  rw [card_image_of_injOn (intCast_injOn_erase hZ)] at this
  have := pred_card_le_card_erase (s := Z) (a := (M : ℤ))
  grind

/-- Reduction modulo `M` of a subset of `[0, M]` containing `0` and `M` loses exactly one point. -/
private lemma card_image_intCast_add_one {Z : Finset ℤ} {M : ℕ} (hM : 0 < M) (hZ : Z ⊆ Icc 0 M)
    (h0 : 0 ∈ Z) (hMZ : (M : ℤ) ∈ Z) : #(Z.image (Int.cast : ℤ → ZMod M)) + 1 = #Z := by
  have himg : Z.image (Int.cast : ℤ → ZMod M) = (Z.erase (M : ℤ)).image Int.cast := by
    conv_lhs => rw [← insert_erase hMZ]
    rw [image_insert, insert_eq_of_mem]
    exact mem_image.2 ⟨0, mem_erase.2 ⟨by grind, h0⟩, by simp⟩
  rw [himg, card_image_of_injOn (intCast_injOn_erase hZ), card_erase_of_mem hMZ]
  have := card_pos.2 ⟨_, h0⟩
  grind

/-- Reduction modulo `M` identifies `Z + {M}` with `Z`. -/
private lemma image_intCast_union_add_singleton (Z : Finset ℤ) (M : ℕ) :
    (Z ∪ (Z + {(M : ℤ)})).image (Int.cast : ℤ → ZMod M) = Z.image Int.cast := by
  have : (Z ∪ (Z + {(M : ℤ)})).image (Int.castAddHom (ZMod M)) =
      Z.image (Int.castAddHom (ZMod M)) := by
    rw [image_union, image_add, image_singleton, (by simp : Int.castAddHom (ZMod M) M = 0),
      singleton_zero, add_zero, union_self]
  exact this

private lemma image_intCast_add (S X : Finset ℤ) (M : ℕ) :
    (S + X).image (Int.cast : ℤ → ZMod M) = S.image Int.cast + X.image Int.cast :=
  image_add (Int.castAddHom (ZMod M))

/-- The weak inverse theorem for a set `Z ⊆ [0, M]` containing `0` and `M` with greatest common
divisor `1`. -/
private lemma card_add_le_card_add_of_gcd_eq_one {Z : Finset ℤ} {M : ℕ} (hM : 0 < M)
    (hZ : Z ⊆ Icc 0 M) (h0 : 0 ∈ Z) (hMZ : (M : ℤ) ∈ Z) (hg : Z.gcd id = 1)
    (h : 2 * #(Z + Z) < 5 * #Z - 3) : #Z + M ≤ #(Z + Z) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hcard := card_image_intCast_add_one hM hZ h0 hMZ
  have hU : Z ∪ (Z + {(M : ℤ)}) ⊆ Z + Z :=
    union_subset (subset_add_left Z h0) (add_subset_add_left (singleton_subset_iff.2 hMZ))
  have hI : #(Z ∩ (Z + {(M : ℤ)})) ≤ 1 := by
    refine card_le_one.2 ?_
    intro u hu v hv
    obtain ⟨hu₁, hu₂⟩ := mem_inter.1 hu
    obtain ⟨hv₁, hv₂⟩ := mem_inter.1 hv
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ Z, z + M = u := by simpa [mem_add] using hu₂
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Z, w + M = v := by simpa [mem_add] using hv₂
    have := mem_Icc.1 (hZ hz)
    have := mem_Icc.1 (hZ hw)
    have := mem_Icc.1 (hZ hu₁)
    have := mem_Icc.1 (hZ hv₁)
    grind
  have hUcard := card_union_add_card_inter Z (Z + {(M : ℤ)})
  rw [card_add_singleton] at hUcard
  have hproj := card_image_add_card_le (Int.cast : ℤ → ZMod M) hU
  rw [image_intCast_union_add_singleton, image_intCast_add] at hproj
  by_cases hfull : Z.image (Int.cast : ℤ → ZMod M) + Z.image Int.cast = univ
  · rw [hfull, card_univ, ZMod.card] at hproj
    grind
  have hhalf := card_le_two_mul_card_add_sub_card (mem_image.2 ⟨0, h0, Int.cast_zero⟩)
    (closure_image_intCast_eq_top hg) (image_nonempty.2 ⟨_, h0⟩) hfull
  grind

/-- A set of integers with a nonzero element is the image under multiplication by its greatest
common divisor `g > 0` of a set with greatest common divisor `1`. -/
private lemma exists_eq_image_mul_gcd_eq_one {W : Finset ℤ} {w : ℤ} (hw : w ∈ W) (hw0 : w ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ ∃ Z : Finset ℤ, W = Z.image (g * ·) ∧ Z.gcd id = 1 := by
  have hg0 : W.gcd id ≠ 0 := fun h ↦ hw0 (gcd_eq_zero_iff.1 h w hw)
  obtain ⟨f, hf, hf1⟩ := W.extract_gcd id ⟨w, hw⟩
  refine ⟨W.gcd id, lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self normalize_gcd) hg0.symm,
    W.image f, ?_, by rwa [gcd_image]⟩
  rw [image_image]
  refine (image_congr ?_).trans image_id |>.symm
  intro v hv
  exact (hf v hv).symm

/-- The weak inverse theorem for a set `Z` of nonnegative integers containing `0` with greatest
common divisor `1`: its largest element `M` satisfies `#Z + M ≤ #(Z + Z)`. -/
private lemma exists_card_add_le_of_gcd_eq_one {Z : Finset ℤ} (h0 : 0 ∈ Z)
    (hZ0 : ∀ z ∈ Z, 0 ≤ z) (hZ : 2 ≤ #Z) (hg : Z.gcd id = 1) (h : 2 * #(Z + Z) < 5 * #Z - 3) :
    ∃ M : ℕ, (M : ℤ) ∈ Z ∧ Z ⊆ Icc 0 (M : ℤ) ∧ #Z + M ≤ #(Z + Z) := by
  have hm0 : 0 ≤ Z.max' ⟨0, h0⟩ := hZ0 _ (max'_mem _ _)
  have hMZ : ((Z.max' ⟨0, h0⟩).toNat : ℤ) ∈ Z := by
    simpa [Int.toNat_of_nonneg hm0] using max'_mem _ _
  have hsub : Z ⊆ Icc 0 ((Z.max' ⟨0, h0⟩).toNat : ℤ) := by
    intro z hz
    rw [mem_Icc, Int.toNat_of_nonneg hm0]
    exact ⟨hZ0 z hz, le_max' _ _ hz⟩
  refine ⟨_, hMZ, hsub, card_add_le_card_add_of_gcd_eq_one ?_ hsub h0 hMZ hg h⟩
  obtain ⟨z, hz, hz0⟩ := exists_mem_ne (by grind : 1 < #Z) 0
  grind [le_max' Z z hz, hZ0 z hz]

/-- A set `W` of integers with least element `0` is the image under multiplication by its greatest
common divisor of a set with greatest common divisor `1`. -/
private lemma exists_card_add_le_of_min_eq_zero {W : Finset ℤ} (hW : 2 ≤ #W)
    (h0 : 0 ∈ W) (hW₀ : ∀ w ∈ W, 0 ≤ w) (h : 2 * #(W + W) < 5 * #W - 3) :
    ∃ g : ℤ, 0 < g ∧ ∃ M : ℕ, g * M ∈ W ∧ W ⊆ (Icc 0 (M : ℤ)).image (g * ·) ∧
      #W + M ≤ #(W + W) := by
  obtain ⟨w₁, hw₁, hw₁0⟩ : ∃ w ∈ W, w ≠ 0 := exists_mem_ne (by grind) 0
  obtain ⟨g, hg, Z, rfl, hZ1⟩ := exists_eq_image_mul_gcd_eq_one hw₁ hw₁0
  have hinj : Function.Injective (g * ·) := mul_right_injective₀ hg.ne'
  have hZZ : Z.image (g * ·) + Z.image (g * ·) = (Z + Z).image (g * ·) :=
    (image_add (AddMonoidHom.mulLeft g)).symm
  simp only [hZZ, card_image_of_injective _ hinj] at hW h ⊢
  have h0Z : 0 ∈ Z := by
    obtain ⟨z, hz, hgz⟩ := mem_image.1 h0
    rwa [(mul_eq_zero.1 hgz).resolve_left hg.ne'] at hz
  obtain ⟨M, hMZ, hZM, hM⟩ := exists_card_add_le_of_gcd_eq_one h0Z
    (fun z hz ↦ nonneg_of_mul_nonneg_right (hW₀ _ (mem_image_of_mem _ hz)) hg) hW hZ1 h
  exact ⟨g, hg, M, mem_image_of_mem _ hMZ, image_subset_image hZM, hM⟩

/-- **A weak integer inverse theorem.** A set `Y` of `k ≥ 2` integers with
`2 * #(Y + Y) < 5 * k - 3` lies in an arithmetic progression of length `L` with
`k + L ≤ #(Y + Y) + 1` whose first and last terms are in `Y`. -/
lemma exists_arithProg_of_two_mul_card_add_lt {Y : Finset ℤ} (hY : 2 ≤ #Y)
    (h : 2 * #(Y + Y) < 5 * #Y - 3) :
    ∃ a e : ℤ, ∃ L : ℕ, 0 < e ∧ a ∈ Y ∧ a + (L - 1 : ℕ) * e ∈ Y ∧ Y ⊆ arithProg a e L ∧
      #Y + L ≤ #(Y + Y) + 1 := by
  have hne : Y.Nonempty := card_pos.1 (by grind)
  set a := Y.min' hne
  have hWY : #(Y + {-a} + (Y + {-a})) = #(Y + Y) := by
    rw [add_add_add_comm, singleton_add_singleton, card_add_singleton]
  have hW₀ : ∀ w ∈ Y + {-a}, 0 ≤ w := by
    intro w hw
    rw [mem_add_singleton_iff, sub_neg_eq_add] at hw
    have := min'_le _ _ hw
    grind
  obtain ⟨g, hg, M, hM, hsub, hcard⟩ := exists_card_add_le_of_min_eq_zero (W := Y + {-a})
    (by rwa [card_add_singleton]) (mem_add.2 ⟨a, min'_mem _ _, -a, mem_singleton_self _,
      add_neg_cancel a⟩) hW₀ (by rwa [hWY, card_add_singleton])
  rw [card_add_singleton, hWY] at hcard
  refine ⟨a, g, M + 1, hg, min'_mem _ _, ?_, ?_, by grind⟩
  · rw [mem_add_singleton_iff, sub_neg_eq_add] at hM
    rwa [Nat.add_sub_cancel, (by ring : a + (M : ℤ) * g = g * M + a)]
  · intro y hy
    obtain ⟨z, hz, hze⟩ := mem_image.1 (hsub (mem_add_singleton_iff.2 (by simpa using hy :
      y + -a - -a ∈ Y)))
    obtain ⟨hz0, hzM⟩ := mem_Icc.1 hz
    refine mem_arithProg.2 ⟨z.toNat, by grind, ?_⟩
    rw [Int.toNat_of_nonneg hz0, mul_comm]
    linarith

/-- A set `X ⊆ [0, L - 1]` with `2 * #X ≥ L + 2` contains two consecutive integers. -/
private lemma exists_add_one_mem {X : Finset ℤ} {L : ℕ} (hX : X ⊆ Icc 0 ((L : ℤ) - 1))
    (hx : L + 2 ≤ 2 * #X) : ∃ c ∈ X, c + 1 ∈ X := by
  by_contra! h
  have hdisj : Disjoint X (X + {1}) := by
    rw [disjoint_left]
    intro u hu hu'
    rw [mem_add_singleton_iff] at hu'
    exact h _ hu' (by simpa using hu)
  have hsub : X ∪ (X + {1}) ⊆ Icc 0 (L : ℤ) := by
    refine union_subset (hX.trans (Icc_subset_Icc le_rfl (by grind))) ?_
    intro u hu
    have := mem_Icc.1 (hX (mem_add_singleton_iff.1 hu))
    exact mem_Icc.2 ⟨by grind, by grind⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_add_singleton, Int.card_Icc] at this
  grind

/-- For `X ⊆ [0, m]` containing `0`, the union `X ∪ (X + {m})` has at least `#X` more points than
the reduction of `X` modulo `m`. -/
private lemma card_image_intCast_add_card_le {X : Finset ℤ} {m : ℕ} (hm : 0 < m)
    (hX : X ⊆ Icc 0 (m : ℤ)) (hX0 : 0 ∈ X) :
    #(X.image (Int.cast : ℤ → ZMod m)) + #X ≤ #(X ∪ (X + {(m : ℤ)})) := by
  have hUI := card_union_add_card_inter X (X + {(m : ℤ)})
  rw [card_add_singleton] at hUI
  have hI : X ∩ (X + {(m : ℤ)}) ⊆ {(m : ℤ)} := by
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := mem_inter.1 hu
    have := mem_Icc.1 (hX hu₁)
    have := mem_Icc.1 (hX (mem_add_singleton_iff.1 hu₂))
    exact mem_singleton.2 (by grind)
  by_cases hmX : (m : ℤ) ∈ X
  · have := card_image_intCast_add_one hm hX hX0 hmX
    have := card_le_card hI
    rw [card_singleton] at this
    grind
  · have : X ∩ (X + {(m : ℤ)}) = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu ↦ hmX ?_
      obtain ⟨hu', -⟩ := mem_inter.1 hu
      exact mem_singleton.1 (hI hu) ▸ hu'
    rw [this, card_empty] at hUI
    have := card_image_le (s := X) (f := (Int.cast : ℤ → ZMod m))
    grind

/-- The reduction modulo `m` of a set containing two consecutive integers generates `ZMod m`. -/
private lemma closure_image_intCast_eq_top_of_add_one_mem {m : ℕ} [NeZero m] {X : Finset ℤ}
    {c : ℤ} (hc : c ∈ X) (hc1 : c + 1 ∈ X) :
    AddSubgroup.closure ((X.image (Int.cast : ℤ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) =
      ⊤ := by
  refine closure_eq_top_of_one_mem ?_
  have hmem (z : ℤ) (hz : z ∈ X) : (z : ZMod m) ∈ AddSubgroup.closure
      ((X.image (Int.cast : ℤ → ZMod m) : Finset (ZMod m)) : Set (ZMod m)) :=
    AddSubgroup.subset_closure (mem_coe.2 (mem_image_of_mem _ hz))
  have := AddSubgroup.sub_mem _ (hmem _ hc1) (hmem _ hc)
  rwa [Int.cast_add, Int.cast_one, add_sub_cancel_left] at this

/-- The case `m ≥ L - 1` of `add_card_le_card_add_of_dense`, by reduction modulo `m`. -/
private lemma add_card_le_card_add_of_le {S X : Finset ℤ} {L m E : ℕ} (hm : 0 < m)
    (hX : X ⊆ Icc 0 ((L : ℤ) - 1)) (hX0 : 0 ∈ X) (hS : S ⊆ Icc 0 (m : ℤ)) (hS0 : 0 ∈ S)
    (hSm : (m : ℤ) ∈ S) (hLm : (L : ℤ) - 1 ≤ m) (hx : L + 2 ≤ 2 * #X)
    (hE : #(S + X) + 1 ≤ #S + #X + E) (hEx : 2 * E + 2 ≤ #X) : m + #X ≤ #(S + X) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hXm : X ⊆ Icc 0 (m : ℤ) := hX.trans (Icc_subset_Icc le_rfl hLm)
  have hU : X ∪ (X + {(m : ℤ)}) ⊆ S + X := by
    refine union_subset (subset_add_right X hS0) ?_
    rw [add_comm]
    exact add_subset_add_right (singleton_subset_iff.2 hSm)
  have hproj := card_image_add_card_le (Int.cast : ℤ → ZMod m) hU
  rw [image_intCast_union_add_singleton, image_intCast_add] at hproj
  have hcard := card_image_intCast_add_card_le hm hXm hX0
  by_cases hfull : S.image (Int.cast : ℤ → ZMod m) + X.image Int.cast = univ
  · rw [hfull, card_univ, ZMod.card] at hproj
    grind [card_le_card_image_intCast_add_one hXm]
  obtain ⟨c, hc, hc1⟩ := exists_add_one_mem hX hx
  grind [card_le_two_mul_card_add_sub_card (mem_image.2 ⟨0, hX0, Int.cast_zero⟩)
    (closure_image_intCast_eq_top_of_add_one_mem hc hc1) (image_nonempty.2 ⟨_, hS0⟩) hfull,
    card_image_intCast_add_one hm hS hS0 hSm, card_le_card_image_intCast_add_one hXm]

/-- A set `Y ⊆ [0, m - 1]` with `m + 2 ≤ #S + #Y`, where `S ⊆ [0, m]` contains `0` and `m`, has
`m + #Y ≤ #(S + Y)`: modulo `m` the sums cover every residue, and `Y + {m}` adds `#Y` more. -/
private lemma add_card_le_card_add_of_subset_Ico {S Y : Finset ℤ} {m : ℕ} (hm : 0 < m)
    (hY : Y ⊆ Ico 0 (m : ℤ)) (hS : S ⊆ Icc 0 (m : ℤ)) (hS0 : 0 ∈ S) (hSm : (m : ℤ) ∈ S)
    (h : m + 2 ≤ #S + #Y) : m + #Y ≤ #(S + Y) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hY₁ : #(Y.image (Int.cast : ℤ → ZMod m)) = #Y := by
    refine card_image_of_injOn ((intCast_injOn_Ico m 0).mono ?_)
    intro u hu
    have := mem_Ico.1 (hY hu)
    exact ⟨by grind, by grind⟩
  have hR := card_image_intCast_add_one hm hS hS0 hSm
  have hfull : S.image (Int.cast : ℤ → ZMod m) + Y.image Int.cast = univ :=
    add_eq_univ_of_card_lt (by rw [ZMod.card]; grind)
  have hU : Y ∪ (Y + {(m : ℤ)}) ⊆ S + Y := by
    refine union_subset (subset_add_right Y hS0) ?_
    rw [add_comm]
    exact add_subset_add_right (singleton_subset_iff.2 hSm)
  have hdisj : Disjoint Y (Y + {(m : ℤ)}) := by
    rw [disjoint_left]
    intro u hu hu'
    have := mem_Ico.1 (hY hu)
    have := mem_Ico.1 (hY (mem_add_singleton_iff.1 hu'))
    grind
  have hproj := card_image_add_card_le (Int.cast : ℤ → ZMod m) hU
  rw [image_intCast_union_add_singleton, image_intCast_add, hfull, card_univ, ZMod.card,
    card_union_of_disjoint hdisj, card_add_singleton] at hproj
  grind

/-- For `S ⊆ [0, m]` containing `m`, the sums of `S` with the points of `X` below `m` lie below
`2 * m`, and the translates by `m` of the other points of `X` lie at or above `2 * m`. -/
private lemma card_add_filter_add_card_filter_le {S : Finset ℤ} (X : Finset ℤ) {m : ℕ}
    (hS : S ⊆ Icc 0 (m : ℤ)) (hSm : (m : ℤ) ∈ S) :
    #(S + X.filter (· < (m : ℤ))) + #(X.filter fun z ↦ ¬ z < (m : ℤ)) ≤ #(S + X) := by
  have hdisj : Disjoint (S + X.filter (· < (m : ℤ)))
      ((X.filter fun z ↦ ¬ z < (m : ℤ)) + {(m : ℤ)}) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_add.1 hu
    have := mem_Icc.1 (hS hs)
    obtain ⟨-, hx⟩ := mem_filter.1 hx
    obtain ⟨-, hu'⟩ := mem_filter.1 (mem_add_singleton_iff.1 hu')
    grind
  have hsub : (S + X.filter (· < (m : ℤ))) ∪ ((X.filter fun z ↦ ¬ z < (m : ℤ)) + {(m : ℤ)}) ⊆
      S + X := by
    refine union_subset (add_subset_add_left (filter_subset _ _)) ?_
    rw [add_comm]
    exact add_subset_add (singleton_subset_iff.2 hSm) (filter_subset _ _)
  grw [← card_le_card hsub, card_union_of_disjoint hdisj, card_add_singleton]

/-- The case `m < L - 1` of `add_card_le_card_add_of_dense`, by reduction modulo `m` of the part of
`X` below `m`. -/
private lemma add_card_le_card_add_of_lt {S X : Finset ℤ} {L m : ℕ} (hm : 0 < m)
    (hX : X ⊆ Icc 0 ((L : ℤ) - 1)) (hS : S ⊆ Icc 0 (m : ℤ)) (hS0 : 0 ∈ S) (hSm : (m : ℤ) ∈ S)
    (hLm : (m : ℤ) < L - 1) (hs : L + 2 ≤ #S + #X) : m + #X ≤ #(S + X) := by
  have hX₁₂ := card_filter_add_card_filter_not (s := X) (· < (m : ℤ))
  have hX₂ : #(X.filter fun z ↦ ¬ z < (m : ℤ)) ≤ L - m := by
    have : X.filter (fun z ↦ ¬ z < (m : ℤ)) ⊆ Icc (m : ℤ) ((L : ℤ) - 1) := by
      intro u hu
      obtain ⟨hu, hum⟩ := mem_filter.1 hu
      have := mem_Icc.1 (hX hu)
      exact mem_Icc.2 ⟨by grind, by grind⟩
    grw [card_le_card this, Int.card_Icc]
    grind
  have hX₁ := add_card_le_card_add_of_subset_Ico hm (Y := X.filter (· < (m : ℤ))) ?_ hS hS0 hSm
    (by grind)
  · grind [card_add_filter_add_card_filter_le X hS hSm]
  intro u hu
  obtain ⟨hu, hum⟩ := mem_filter.1 hu
  have := mem_Icc.1 (hX hu)
  exact mem_Ico.2 ⟨by grind, hum⟩

/-- An integer summand dense in an interval. Let `X ⊆ [0, L - 1]` contain `0`, and let
`S ⊆ [0, m]` contain `0` and `m`. If `#S + #X ≥ L + 2`, `2 * #X ≥ L + 2`, `#X ≥ 2 * E + 2`
and `#(S + X) + 1 ≤ #S + #X + E`, then `m + #X ≤ #(S + X)`. -/
private lemma add_card_le_card_add_of_dense {S X : Finset ℤ} {L m E : ℕ}
    (hX : X ⊆ Icc 0 ((L : ℤ) - 1)) (hX0 : 0 ∈ X) (hS : S ⊆ Icc 0 (m : ℤ)) (hS0 : 0 ∈ S)
    (hSm : (m : ℤ) ∈ S) (hs : L + 2 ≤ #S + #X) (hx : L + 2 ≤ 2 * #X)
    (hE : #(S + X) + 1 ≤ #S + #X + E) (hEx : 2 * E + 2 ≤ #X) : m + #X ≤ #(S + X) := by
  have hXL := card_le_card hX
  rw [Int.card_Icc] at hXL
  have hm : 0 < m := by
    by_contra! h
    have : S ⊆ {0} := fun u hu ↦ mem_singleton.2 (by have := mem_Icc.1 (hS hu); grind)
    have := card_le_card this
    rw [card_singleton] at this
    grind
  rcases le_or_gt ((L : ℤ) - 1) m with hLm | hLm
  · exact add_card_le_card_add_of_le hm hX hX0 hS hS0 hSm hLm hx hE hEx
  · exact add_card_le_card_add_of_lt hm hX hS hS0 hSm hLm hs

/-- The dense-summand lemma in general position: if `X ⊆ [c, c + L - 1]` contains `c` and
`S ⊆ [A, B]` contains `A` and `B`, under the hypotheses of `add_card_le_card_add_of_dense`,
`B - A + #X ≤ #(S + X)`. -/
lemma sub_add_card_le_card_add_of_dense {S X : Finset ℤ} {c A B : ℤ} {L E : ℕ}
    (hX : X ⊆ Icc c (c + L - 1)) (hc : c ∈ X) (hS : S ⊆ Icc A B) (hA : A ∈ S) (hB : B ∈ S)
    (hs : L + 2 ≤ #S + #X) (hx : L + 2 ≤ 2 * #X) (hE : #(S + X) + 1 ≤ #S + #X + E)
    (hEx : 2 * E + 2 ≤ #X) : B - A + #X ≤ #(S + X) := by
  have hAB := (mem_Icc.1 (hS hB)).1
  have hadd : S + {-A} + (X + {-c}) = S + X + {-A + -c} := by
    rw [add_add_add_comm, singleton_add_singleton]
  have := add_card_le_card_add_of_dense (S := S + {-A}) (X := X + {-c}) (L := L)
    (m := (B - A).toNat) (E := E) ?_ (by simpa [mem_add_singleton_iff] using hc) ?_
    (by simpa [mem_add_singleton_iff] using hA) ?_ (by simpa) (by simpa) (by simpa [hadd])
    (by simpa)
  · rw [hadd, card_add_singleton, card_add_singleton] at this
    grind
  · intro u hu
    have := mem_Icc.1 (hX (mem_add_singleton_iff.1 hu))
    exact mem_Icc.2 ⟨by grind, by grind⟩
  · intro u hu
    have := mem_Icc.1 (hS (mem_add_singleton_iff.1 hu))
    exact mem_Icc.2 ⟨by grind, by grind⟩
  · rw [mem_add_singleton_iff, Int.toNat_of_nonneg (by grind)]
    simpa using hB

end LargeSumsetsFromSmallSubsets.NearCauchyDavenport
