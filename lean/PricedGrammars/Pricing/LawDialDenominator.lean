/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Skeleton.ComponentStructure
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Countable.FiniteSkeletonDialLimitReach
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.LawDialRational
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.WallAnyApproach

/-!
# The reduced denominator of the dial at a rule

Along the law dial at a rule `R` the discounted expected charge `y_R` is read on the reach of `R`
(the skeleton preconditioned at `R`, `ρ_R = ρ(M_{V_R})`); `ρ` is the radius of the whole law. In the
results below, unless a bullet names other tables, `γ` is a positive charge and `Q` a proper,
strictly positive law.

## Main results

* `Skeleton.dialDenominator_largestRealZero_reach`, `Skeleton.not_isRoot_dialDenominator_of_lt` —
  in lowest terms `y_R = Num/Den` on the reach of `R` (such a form exists, by
  `Skeleton.exists_isCoprime_dial`), the growth rate `ρ_R` is a zero of `Den` and `Den` has no
  real zero above it: `ρ_R` is the largest real zero.
* `Skeleton.dialDenominator_reach` — in addition, `Den` divides the characteristic polynomial of
  the mean matrix of the reach (`Skeleton.dvd_charpoly_of_dial`, with the numerators of
  `Skeleton.exists_charpoly_numerator`) and every complex zero of `Den` has modulus at most
  `ρ_R` (`Skeleton.norm_le_realRadius_of_dvd_charpoly`).
* `Skeleton.dialCommonDenominator` — the whole dial of `G`: the least common multiple of the
  reduced denominators of all rules divides the characteristic polynomial, has all complex zeros
  in the disc of radius `ρ`, no real zero above `ρ`, and `ρ` as a zero.
* `Skeleton.not_isRoot_readOffDenominator_reach` — the read-off at a production, in lowest terms
  `P/E`, has `E(ρ_R) ≠ 0`.
* `Skeleton.tendsto_readOff_nhdsGT_of_lt_reach` — below the law's radius the finite end at `R` is
  the read-off of the reach of `R` at the law's radius.
* `Skeleton.finiteEnd_eq_dialLimit_of_n_eq_one` — at a one-production rule whose reach has radius
  below the law's radius, the finite end and the dial limit coincide.
* `Skeleton.dialLimit_exit_eq_zero_finiteEnd_pos` — at a rule of a cyclic component largest in
  its reach, whose reach has radius below the law's radius, at a production with no reference
  into the component, the dial limit gives share `0` while the finite end is positive.
* `Skeleton.dialDenominator_reach_of_reached`, `Skeleton.dialDenominator_reach_of_pos` — the
  conclusions of `Skeleton.dialDenominator_reach` at tables whose rows need not sum to one: at a
  nonnegative charge and table with a positive charge per node at the rules reached from `R`, all of
  them reached through productions of positive `Q`; and at every positive charge and strictly
  positive table.
* `Skeleton.dialCommonDenominator_of_chargePerNode_pos` — the common denominator at every
  nonnegative charge and table with a positive charge per node at every rule.
* `Skeleton.shareScaleReadOff_pos_le_n`,
  `Skeleton.not_isRoot_readOffDenominator_reach_of_chargePerNode_pos` — at a positive charge and a
  nonnegative table with positive charges per node, the read-off at a production of positive `Q` is
  positive and at most `n_R`, and has no pole at the growth rate.

## Modeling decisions

* The dial at `R` is the dial of `G.precondition R` at the restricted law and charge
  (`Skeleton.discountedExpectedCharge` is a junk value below the radius of the whole law).
* A rational function in lowest terms is `Num/Den` with `IsCoprime Num Den` and real division.

## Scope

* Not stated: the existence of a lowest-terms form of the read-off; the exact order of the pole.
* That every rule reached from `R` is reached through productions of positive `Q` cannot be dropped
  from `Skeleton.dialDenominator_reach_of_reached`
  (`WallThroughZeroWitness.dialDenominator_not_isRoot`, in `Witness/WallThroughZeroWitness`).

## Tags

share scale, law dial, reduced denominator, wall, dial limit, finite end
-/

@[expose] public section

open Polynomial Filter Topology Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A nonzero real polynomial has no zero on a right neighbourhood of a point. -/
lemma eventually_eval_ne_zero_nhdsGT {D : ℝ[X]} (hD : D ≠ 0) (a : ℝ) :
    ∀ᶠ s in 𝓝[>] a, D.eval s ≠ 0 := by
  have hfin : {x | D.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hD
  have hcl : IsClosed ({x | D.IsRoot x} \ {a}) := (hfin.sdiff).isClosed
  have h1 : ({x | D.IsRoot x} \ {a})ᶜ ∈ 𝓝 a := hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs' h0
  exact hs ⟨h0, fun h => (ne_of_gt hs') h⟩

/-- **No real zero of a lowest-terms denominator above the growth rate.** Let `y_R = N/D` on `ρ <
𝔰`, `N`, `D` coprime. Then `D` has no zero above `ρ`. Here `γ` is a positive charge and `Q` proper.
-/
theorem not_isRoot_dialDenominator_of_lt {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) {R : V} {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hrel : ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D)
    {z : ℝ} (hz : (G.meanMatrix Q).realRadius < z) : ¬ D.IsRoot z := by
  obtain ⟨D0, N0, -, h0⟩ := discountedExpectedCharge_rational_in_shareScale (F := ℝ)
    (γ := γ) hQ.1 (fun R p => ⟨γ R p, by simp⟩) (fun R p => ⟨Q R p, by simp⟩)
  have hD : D ≠ 0 := by
    rintro rfl
    have := hrel _ hz
    have hpos := discountedExpectedCharge_pos hγ hQ hz R
    simp at this
    linarith
  have hfin : {x | D.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hD
  have hinf : (Set.Ioi (G.meanMatrix Q).realRadius \ {x | D.IsRoot x}).Infinite :=
    (Set.Ioi_infinite _).sdiff hfin
  have hpoly : N * D0 = D * N0 R := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hinf.mono fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := hs
    have hs2' : D.eval s ≠ 0 := hs2
    obtain ⟨hd0, hy0⟩ := h0 s hs1
    have hy := hrel s hs1
    have h1 := hy0 R
    simp only [Polynomial.coe_aeval_eq_eval] at hd0 hy hy0 h1 ⊢
    rw [hy] at h1
    simp only [Set.mem_ofPred_eq, eval_mul]
    field_simp at h1
    rw [mul_comm]; exact h1
  rintro hroot
  have hd0z : D0.eval z ≠ 0 := by
    have := (h0 z hz).1
    simpa using this
  have hN : N.eval z = 0 := by
    have := congrArg (eval z) hpoly
    simp only [eval_mul, hroot.eq_zero, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hd0z
  obtain ⟨a, b, hab⟩ := hcop
  have := congrArg (eval z) hab
  simp [hN, hroot.eq_zero] at this

/-- **A zero at the growth rate when the dial is unbounded there.** If `y_R = N/D` on `ρ < 𝔰` and
`y_R` is unbounded as `𝔰 ↓ ρ`, then `ρ` is a zero of `D`. Here `N` and `D` are real polynomials,
`y_R` is the discounted expected charge at `R` at share scale `𝔰`, and `ρ` is the radius of the mean
matrix of `Q`. -/
theorem isRoot_of_not_isBoundedUnder_dial {γ Q : G.ProdFun} {R : V} {N D : ℝ[X]}
    (hrel : ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D)
    (hunb : ¬ IsBoundedUnder (· ≤ ·) (𝓝[>] (G.meanMatrix Q).realRadius)
      (fun s => |G.discountedExpectedCharge γ Q s R|)) :
    D.IsRoot (G.meanMatrix Q).realRadius := by
  by_contra hD
  have hlim : Tendsto (fun s => N.eval s / D.eval s) (𝓝[>] (G.meanMatrix Q).realRadius)
      (𝓝 (N.eval _ / D.eval _)) :=
    ((N.continuous.tendsto _).div (D.continuous.tendsto _) hD).mono_left nhdsWithin_le_nhds
  refine hunb ((hlim.congr' ?_).abs.isBoundedUnder_le)
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Polynomial.coe_aeval_eq_eval] at hrel
  exact (hrel s hs).symm

/-- **The dial is unbounded at the growth rate.** At a positive charge and a proper strictly
positive law, if a component reachable from `R` has block radius `ρ(M_Q)`, the discounted
expected charge at `R` is unbounded as `𝔰 ↓ ρ(M_Q)`. -/
theorem not_isBoundedUnder_dial_of_reach_attains {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {R : V}
    (hT : ∃ T, G.Reach R T ∧ (G.meanMatrix Q).componentRadius (Condensation.component G T) =
      (G.meanMatrix Q).realRadius) :
    ¬ IsBoundedUnder (· ≤ ·) (𝓝[>] (G.meanMatrix Q).realRadius)
      (fun s => |G.discountedExpectedCharge γ Q s R|) := by
  rintro ⟨C, hC⟩
  have hC' : ∀ᶠ s in 𝓝[>] (G.meanMatrix Q).realRadius,
      |G.discountedExpectedCharge γ Q s R| ≤ C := Filter.eventually_map.1 hC
  set ρ := (G.meanMatrix Q).realRadius with hρdef
  have hy : ∀ s, ρ < s → 0 < G.discountedExpectedCharge γ Q s R := fun s hs =>
    discountedExpectedCharge_pos hγ hQ hs R
  rcases (Matrix.realRadius_nonneg (G.meanMatrix Q)).eq_or_lt with h0 | hρ
  · -- radius zero: `𝔰 y ≥ d_R > 0`
    have hd := chargePerNode_pos G hγ hQ R
    have hle : ∀ᶠ s in 𝓝[>] ρ, G.chargePerNode γ Q R ≤ s * C := by
      filter_upwards [hC', self_mem_nhdsWithin] with s hs hs'
      have hs0 : 0 < s := h0 ▸ hs'
      have h1 := congrFun (smul_discountedExpectedCharge γ hQ.1 hs') R
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1
      have h2 : 0 ≤ (G.meanMatrix Q *ᵥ G.discountedExpectedCharge γ Q s) R :=
        Finset.sum_nonneg fun j _ => mul_nonneg (G.meanMatrix_nonneg hQ.1 R j)
          (discountedExpectedCharge_pos hγ hQ hs' j).le
      have h3 : s * G.discountedExpectedCharge γ Q s R ≤ s * C :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hs0.le
      linarith
    have hlim : Tendsto (fun s : ℝ => s * C) (𝓝[>] ρ) (𝓝 (ρ * C)) :=
      ((continuous_id.mul continuous_const).tendsto ρ).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim hle
    rw [show ρ = 0 from h0.symm, zero_mul] at this
    linarith
  · -- positive radius: the pole of order `ord(R) ≥ 1`
    have hord : G.poleOrder Q R ≠ 0 := by
      intro h0
      have : Nonempty V := ⟨R⟩
      obtain ⟨T, hRT, hTr⟩ := hT
      have := (poleOrder_eq_zero_iff_lt hQ.1 R).1 h0 T hRT
      exact absurd hTr this.ne
    obtain ⟨hlc, hlim⟩ := leadingCoeff_pos_and_tendsto G γ hγ Q hQ hQpos hρ R
    have hk : 1 ≤ G.poleOrder Q R := Nat.one_le_iff_ne_zero.2 hord
    have hzero : Tendsto (fun s => (s - ρ) ^ G.poleOrder Q R * C) (𝓝[>] ρ) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s - ρ) (𝓝[>] ρ) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => s - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h2 := (h1.pow (G.poleOrder Q R)).mul_const C
      rwa [zero_pow (by omega), zero_mul] at h2
    have hz2 : Tendsto (fun s => (s - ρ) ^ G.poleOrder Q R *
        G.discountedExpectedCharge γ Q s R) (𝓝[>] ρ) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_nonneg (pow_nonneg (sub_nonneg.2 (le_of_lt hs)) _) (hy s hs).le
      · filter_upwards [hC', self_mem_nhdsWithin] with s hs hs'
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs)
          (pow_nonneg (sub_nonneg.2 (le_of_lt hs')) _)
    have := tendsto_nhds_unique hlim hz2
    linarith

/-- A quotient of real polynomials can be put in lowest terms. -/
lemma exists_isCoprime_of_ne_zero {N0 D0 : ℝ[X]} (hD0 : D0 ≠ 0) :
    ∃ N D g : ℝ[X], IsCoprime N D ∧ N0 = g * N ∧ D0 = g * D := by
  have hg : GCDMonoid.gcd N0 D0 ≠ 0 := gcd_ne_zero_of_right hD0
  refine ⟨N0 / GCDMonoid.gcd N0 D0, D0 / GCDMonoid.gcd N0 D0, GCDMonoid.gcd N0 D0,
    isCoprime_div_gcd_div_gcd hD0, ?_, ?_⟩
  · exact (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left _ _)).symm
  · exact (EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right _ _)).symm

/-- **The dial has a lowest-terms form.** On any skeleton, at any charge and a proper law, the
discounted expected charge at a rule is `Num/Den` with `Num`, `Den` coprime real polynomials on
`ρ < 𝔰`, with `ρ` the radius of the mean matrix of the law. -/
theorem exists_isCoprime_dial {γ Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    ∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D := by
  obtain ⟨D0, N0, hmon, h0⟩ := discountedExpectedCharge_rational_in_shareScale (F := ℝ)
    (γ := γ) hQ.1 (fun R p => ⟨γ R p, by simp⟩) (fun R p => ⟨Q R p, by simp⟩)
  obtain ⟨N, D, g, hcop, hN, hD⟩ := exists_isCoprime_of_ne_zero (N0 := N0 R) hmon.ne_zero
  refine ⟨N, D, hcop, fun s hs => ?_⟩
  obtain ⟨hd0, hy0⟩ := h0 s hs
  have h1 := hy0 R
  rw [hN, hD, map_mul, map_mul] at *
  have hg : aeval s g ≠ 0 := left_ne_zero_of_mul hd0
  have hd : aeval s D ≠ 0 := right_ne_zero_of_mul hd0
  field_simp
  rw [mul_assoc] at h1
  exact mul_left_cancel₀ hg (by linarith [h1])

/-- **The growth rate is the largest real zero of the reduced denominator of the dial at a rule.**
At a positive charge and a proper strictly positive law, at a rule `R`, read on the reach of `R`
(the skeleton preconditioned at `R`, with the radius `ρ_R` of its mean matrix): the discounted
expected charge `y_R` has a lowest-terms form `Num/Den`, and in every such form `ρ_R` is a zero of
`Den` and `Den` has no real zero above `ρ_R`. -/
theorem dialDenominator_largestRealZero_reach {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V) :
    (∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) ∧
    ∀ N D : ℝ[X], IsCoprime N D → (∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) →
      D.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius ∧
      ∀ z : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < z →
        ¬ D.IsRoot z := by
  have hγK : (G.precondition R).IsPositiveCharge (G.restrictProdFun R γ) := fun T p => hγ T.1 p
  have hQK := hQ.restrictProdFun R
  have hQKpos : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) :=
    fun T p => hQpos T.1 p
  refine ⟨exists_isCoprime_dial hQK _, fun N D hcop hrel => ⟨?_, fun z hz => ?_⟩⟩
  · exact isRoot_of_not_isBoundedUnder_dial hrel
      (not_isBoundedUnder_dial_of_reach_attains hγK hQK hQKpos (R := G.reachStart R)
        (by
          have : Nonempty {S : V // S ∈ G.reachSet R} := ⟨G.reachStart R⟩
          obtain ⟨T, hT⟩ := exists_componentRadius_eq_realRadius
            (G := G.precondition R) (Q := G.restrictProdFun R Q) hQK.1
          exact ⟨T, (G.isPreconditioned_precondition R) T, hT⟩))
  · exact not_isRoot_dialDenominator_of_lt hγK hQK hcop hrel hz

/-- **The read-off has no pole at the growth rate.** At a rule `R` and a production `p` at `R`, read
on the reach of `R`: in a lowest-terms form `P/E` of the read-off at share scale `𝔰` on `ρ_R < 𝔰`,
the denominator `E` does not vanish at `ρ_R`. Here `γ` is a positive charge and `Q` proper and
strictly positive. -/
theorem not_isRoot_readOffDenominator_reach {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V) (p : G.Production R)
    {P E : ℝ[X]} (hcop : IsCoprime P E)
    (hrel : ∀ s : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
      (G.precondition R).shareScaleReadOff (G.restrictProdFun R γ) s (G.restrictProdFun R Q)
        (G.reachStart R) p = aeval s P / aeval s E) :
    ¬ E.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
  have hγK : (G.precondition R).IsPositiveCharge (G.restrictProdFun R γ) := fun T p => hγ T.1 p
  have hQK := hQ.restrictProdFun R
  have hQKpos : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) :=
    fun T p => hQpos T.1 p
  set K := G.precondition R
  set ρ := (K.meanMatrix (G.restrictProdFun R Q)).realRadius with hρ
  intro hE
  have hsv : ∀ s, ρ < s → 0 < K.shareScaleReadOff (G.restrictProdFun R γ) s
      (G.restrictProdFun R Q) (G.reachStart R) p ∧
      K.shareScaleReadOff (G.restrictProdFun R γ) s (G.restrictProdFun R Q)
        (G.reachStart R) p ≤ K.n (G.reachStart R) := fun s hs => by
    have h := isShareVector_shareScaleReadOff hγK hQK hQKpos hs
    refine ⟨h.1 (G.reachStart R) p, ?_⟩
    rw [← h.2 (G.reachStart R)]
    exact Finset.single_le_sum (f := fun q => K.shareScaleReadOff (G.restrictProdFun R γ) s
      (G.restrictProdFun R Q) (G.reachStart R) q) (fun q _ => (h.1 (G.reachStart R) q).le)
      (Finset.mem_univ p)
  have hE0 : E ≠ 0 := by
    rintro rfl
    have := hrel (ρ + 1) (by linarith)
    have h1 := (hsv (ρ + 1) (by linarith)).1
    simp only [map_zero, div_zero] at this
    linarith
  have hev := eventually_eval_ne_zero_nhdsGT hE0 ρ
  have hbound : ∀ᶠ s in 𝓝[>] ρ,
      ‖P.eval s‖ ≤ (K.n (G.reachStart R) : ℝ) * |E.eval s| := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hs'
    have h := hrel s hs'
    simp only [Polynomial.coe_aeval_eq_eval] at h
    have hP : P.eval s = K.shareScaleReadOff (G.restrictProdFun R γ) s (G.restrictProdFun R Q)
        (G.reachStart R) p * E.eval s := by
      rw [h]; field_simp
    obtain ⟨h1, h2⟩ := hsv s hs'
    calc ‖P.eval s‖ = |E.eval s| * K.shareScaleReadOff (G.restrictProdFun R γ) s
          (G.restrictProdFun R Q) (G.reachStart R) p := by
          rw [Real.norm_eq_abs, hP, abs_mul, abs_of_pos h1, mul_comm]
      _ ≤ |E.eval s| * K.n (G.reachStart R) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hzero : Tendsto (fun s => (K.n (G.reachStart R) : ℝ) * |E.eval s|) (𝓝[>] ρ)
      (𝓝 0) := by
    have h := ((continuous_abs.comp E.continuous).tendsto ρ).const_mul
      (K.n (G.reachStart R) : ℝ)
    simp only [Function.comp_apply, hE.eq_zero, abs_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hP0 : Tendsto (fun s => P.eval s) (𝓝[>] ρ) (𝓝 0) :=
    squeeze_zero_norm' hbound hzero
  have hPρ : Tendsto (fun s => P.eval s) (𝓝[>] ρ) (𝓝 (P.eval ρ)) :=
    (P.continuous.tendsto ρ).mono_left nhdsWithin_le_nhds
  have hPz : P.eval ρ = 0 := tendsto_nhds_unique hPρ hP0
  obtain ⟨a, b, hab⟩ := hcop
  have := congrArg (eval ρ) hab
  simp [hPz, hE.eq_zero] at this

/-- **The finite end at a rule below the law's radius.** At a positive charge and a proper
strictly positive law, at a rule `R` whose reach has radius `ρ_R` below the radius `ρ` of the law:
as `𝔰 ↓ ρ` the read-off at `R` tends to the read-off of the reach of `R` at share scale `ρ`,
and
that read-off is strictly positive at every production. -/
theorem tendsto_readOff_nhdsGT_of_lt_reach {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V)
    (hlt : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius <
      (G.meanMatrix Q).realRadius) (p : G.Production R) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R p) (𝓝[>] (G.meanMatrix Q).realRadius)
      (𝓝 ((G.precondition R).shareScaleReadOff (G.restrictProdFun R γ)
        (G.meanMatrix Q).realRadius (G.restrictProdFun R Q) (G.reachStart R) p)) ∧
    0 < (G.precondition R).shareScaleReadOff (G.restrictProdFun R γ)
        (G.meanMatrix Q).realRadius (G.restrictProdFun R Q) (G.reachStart R) p := by
  have hγK : (G.precondition R).IsPositiveCharge (G.restrictProdFun R γ) := fun T p => hγ T.1 p
  have hQK := hQ.restrictProdFun R
  have hQKpos : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) :=
    fun T p => hQpos T.1 p
  refine ⟨?_, (isShareVector_shareScaleReadOff hγK hQK hQKpos hlt).1 (G.reachStart R) p⟩
  refine (tendsto_nhdsGT_of_poleOrder_eq_zero G γ hγ Q hQ hQpos R ?_).2.2 p
  intro T hT
  have hT' : T ∈ G.reachSet R := (G.mem_reachSet).2 hT
  rw [← componentRadius_component_precondition Q ⟨T, hT'⟩]
  exact lt_of_le_of_lt (Matrix.componentRadius_le_realRadius
    ((G.precondition R).meanMatrix_nonneg hQK.1) _) hlt

/-- At a one-production rule every share vector entry is `1`. Here `γ` is a positive charge, `Q` is
proper and strictly positive, and the read-off is at a share scale above the radius of the mean
matrix of `Q`. -/
lemma shareScaleReadOff_eq_one_of_n_eq_one {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) {R : V} (hn : G.n R = 1) (p : G.Production R) :
    G.shareScaleReadOff γ s Q R p = 1 := by
  have h := isShareVector_shareScaleReadOff hγ hQ hQpos hs
  have hsub : Subsingleton (G.Production R) := by
    have : Fintype.card (G.Production R) = 1 := hn
    exact (Fintype.card_le_one_iff_subsingleton).1 this.le
  have h2 := h.2 R
  rw [Fintype.sum_subsingleton _ p, hn] at h2
  simpa using h2

/-- **At a one-production rule: the finite end and the dial limit coincide.** At a rule `R` with a
single production and a reach of radius `ρ_R` below the law's radius, the read-off at `R` tends to
`1` as `𝔰 ↓ ρ`, and the dial limit at `R` of the law read on the countable skeleton is the one point
`1`. Here `γ` is a positive charge and `Q` proper and strictly positive. -/
theorem finiteEnd_eq_dialLimit_of_n_eq_one {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V) (hn : G.n R = 1)
    (hlt : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius <
      (G.meanMatrix Q).realRadius) :
    (∀ p : G.Production R, Tendsto (fun s => G.shareScaleReadOff γ s Q R p)
      (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 1)) ∧
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQ) R
      (fun _ => 1) := by
  have hγK : (G.precondition R).IsPositiveCharge (G.restrictProdFun R γ) := fun T p => hγ T.1 p
  have hQK := hQ.restrictProdFun R
  have hQKpos : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) :=
    fun T p => hQpos T.1 p
  have hnK : (G.precondition R).n (G.reachStart R) = 1 := hn
  refine ⟨fun p => ?_, ?_⟩
  · have h := (tendsto_readOff_nhdsGT_of_lt_reach hγ hQ hQpos R hlt p).1
    rwa [shareScaleReadOff_eq_one_of_n_eq_one hγK hQK hQKpos hlt hnK p] at h
  · rw [isDialLimitAt_toCountableSkeleton_iff_precondition γ hQ R hQK]
    have hrate := globalRate_toProperLaw_of_isPreconditioned hQK hQKpos
      (G.isPreconditioned_precondition R)
    have := isDialLimitAt_toCountableSkeleton_of_tendsto (G := G.precondition R)
      (γ := G.restrictProdFun R γ) (fun T p => (hγK T p).le) hQK hrate
      (L := fun _ => 1) (fun p => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (shareScaleReadOff_eq_one_of_n_eq_one hγK hQK hQKpos hs hnK p).symm)
    simp only [toCountableSkeleton_production, precondition_production, ENNReal.ofReal_one, hnK,
      Nat.cast_one, div_one] at this
    exact this

/-- **At an exit of a cyclic component largest in its reach: the finite end and the dial
limit differ.** At a positive charge and a proper strictly positive law, at a rule `R` of a
cyclic component `C` whose block radius is at least that of every cyclic component `R` reaches,
with the radius `ρ_R` of the reach of `R` below the law's radius, and a production `p` at `R`
with no occurrence in `C`: every dial limit `L` at `R` has `L p = 0`, while the finite end at `p`
(the read-off of the reach of `R` at share scale `ρ`) is strictly positive; so `L p` differs
from the finite end read as `m ↦ m / n_R`. -/
theorem dialLimit_exit_eq_zero_finiteEnd_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C)
    (hmax : ∀ C' ∈ Condensation.cycComponents G, (∃ S ∈ C', G.Reach R S) →
      (G.meanMatrix Q).componentRadius C' ≤ (G.meanMatrix Q).componentRadius C)
    (hlt : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius <
      (G.meanMatrix Q).realRadius) (p : G.Production R) (hexit : ∀ S ∈ C, G.mult R p S = 0) :
    (∀ L, (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ)
      (G.toProperLaw Q hQ) R L →
      L p = 0 ∧ L p ≠ ENNReal.ofReal ((G.precondition R).shareScaleReadOff
        (G.restrictProdFun R γ) (G.meanMatrix Q).realRadius (G.restrictProdFun R Q)
        (G.reachStart R) p) / G.n R) ∧
    0 < (G.precondition R).shareScaleReadOff (G.restrictProdFun R γ)
        (G.meanMatrix Q).realRadius (G.restrictProdFun R Q) (G.reachStart R) p := by
  have hpos := (tendsto_readOff_nhdsGT_of_lt_reach hγ hQ hQpos R hlt p).2
  refine ⟨fun L hL => ?_, hpos⟩
  have h0 := isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach hγ hQ hQpos hC hR hmax
  have hLL : L = G.toCountableShares (G.sizeBiasedShares Q C) R :=
    Set.singleton_eq_singleton_iff.1
      (((CountableSkeleton.isDialLimitAt_iff _ _ _ _).1 hL).symm.trans
        ((CountableSkeleton.isDialLimitAt_iff _ _ _ _).1 h0))
  have hsum : ∑ S ∈ C, (G.mult R p S : ℝ) * G.rightPerronVector Q C S = 0 :=
    Finset.sum_eq_zero fun S hS => by simp [hexit S hS]
  have hz : L p = 0 := by
    rw [hLL]
    simp [toCountableShares, sizeBiasedShares, sizeBiasedLaw, hsum]
  refine ⟨hz, ?_⟩
  rw [hz]
  exact (ENNReal.div_pos (ENNReal.ofReal_pos.2 hpos).ne'
    (ENNReal.natCast_ne_top _)).ne

/-- **The dial has the characteristic polynomial of the mean matrix as a common denominator.** At
every share scale `𝔰` above the radius, `charpoly(M_Q)(𝔰) ≠ 0` and
`charpoly(M_Q)(𝔰) · y_R(𝔰) = N_R(𝔰)` at every rule. Here `Q` has nonnegative rows, `y_R` is the
discounted expected charge at `R` and `N_R` is a real polynomial. -/
theorem exists_charpoly_numerator (γ : G.ProdFun) {Q : G.ProdFun} (hQ0 : ∀ R p, 0 ≤ Q R p) :
    ∃ N : V → ℝ[X], ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      aeval s (G.meanMatrix Q).charpoly ≠ 0 ∧ ∀ R,
        aeval s (G.meanMatrix Q).charpoly * G.discountedExpectedCharge γ Q s R =
          aeval s (N R) := by
  set A := G.meanMatrix Q with hA
  set dF : V → ℝ := G.chargePerNode γ Q
  refine ⟨fun R ↦ (A.charmatrix.adjugate *ᵥ fun S ↦ C (dF S)) R, fun s hs ↦ ?_⟩
  set f : ℝ[X] →+* ℝ := (aeval s : ℝ[X] →ₐ[ℝ] ℝ).toRingHom
  have hchar : A.charmatrix.map f = s • (1 : Matrix V V ℝ) - A := by
    ext i j
    by_cases h : i = j
    · subst h; simp [f]
    · simp [f, h, Matrix.one_apply_ne h]
  have hdet : aeval s A.charpoly = (s • (1 : Matrix V V ℝ) - A).det := by
    rw [← hchar]; exact RingHom.map_det f A.charmatrix
  have hu := isUnit_smul_one_sub_meanMatrix hQ0 hs
  have hu' := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨by rw [hdet]; exact hu'.ne_zero, fun R ↦ ?_⟩
  rw [discountedExpectedCharge_eq_inv_mulVec γ hQ0 hs, hdet]
  have hadj : (A.charmatrix.adjugate).map f = (s • (1 : Matrix V V ℝ) - A).adjugate := by
    rw [← hchar]; exact RingHom.map_adjugate f A.charmatrix
  have hN : aeval s ((A.charmatrix.adjugate *ᵥ fun S ↦ C (dF S)) R) =
      ((s • (1 : Matrix V V ℝ) - A).adjugate *ᵥ dF) R := by
    change f _ = _
    have hv : (⇑f ∘ fun S ↦ C (dF S)) = dF := by funext S; simp [f]
    rw [RingHom.map_mulVec, hadj, hv]
  rw [hN, Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    Ring.mul_inverse_cancel _ hu', one_mul]

/-- **Every lowest-terms denominator of the dial divides the characteristic polynomial of the mean
matrix.** If `y_R = N/D` on `ρ < 𝔰` with `N`, `D` coprime, then `D ∣ charpoly(M_Q)`. Here `γ` is a
positive charge and `Q` proper. -/
theorem dvd_charpoly_of_dial {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) {R : V} {N D : ℝ[X]} (hcop : IsCoprime N D)
    (hrel : ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D) :
    D ∣ (G.meanMatrix Q).charpoly := by
  obtain ⟨N0, h0⟩ := exists_charpoly_numerator (G := G) γ hQ.1
  have hz : (G.meanMatrix Q).realRadius < (G.meanMatrix Q).realRadius + 1 := by linarith
  have hD : D ≠ 0 := by
    rintro rfl
    have := hrel _ hz
    have hpos := discountedExpectedCharge_pos hγ hQ hz R
    simp at this
    linarith
  have hfin : {x | D.IsRoot x}.Finite := Polynomial.finite_setOfPred_isRoot hD
  have hinf : (Set.Ioi (G.meanMatrix Q).realRadius \ {x | D.IsRoot x}).Infinite :=
    (Set.Ioi_infinite _).sdiff hfin
  have hpoly : N * (G.meanMatrix Q).charpoly = D * N0 R := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hinf.mono fun s hs => ?_
    obtain ⟨hs1, hs2⟩ := hs
    have hs2' : D.eval s ≠ 0 := hs2
    obtain ⟨hd0, hy0⟩ := h0 s hs1
    have hy := hrel s hs1
    have h1 := hy0 R
    simp only [Polynomial.coe_aeval_eq_eval] at hd0 hy hy0 h1 ⊢
    rw [hy] at h1
    simp only [Set.mem_ofPred_eq, eval_mul]
    field_simp at h1
    rw [mul_comm]; exact h1
  exact hcop.symm.dvd_of_dvd_mul_right ⟨N0 R, by rw [mul_comm]; exact hpoly⟩

/-- **A divisor of the characteristic polynomial has all its complex zeros in the closed disc of
radius `ρ`.** If `D ∣ charpoly(A)` and `D(z) = 0` over `ℂ`, then `‖z‖ ≤ ρ(A)`. -/
theorem norm_le_realRadius_of_dvd_charpoly {A : Matrix V V ℝ} {D : ℝ[X]}
    (hD : D ∣ A.charpoly) {z : ℂ} (hz : aeval z D = 0) : ‖z‖ ≤ A.realRadius := by
  obtain ⟨c, hc⟩ := hD
  have hroot : (A.map Complex.ofReal).charpoly.IsRoot z := by
    have h := Matrix.charpoly_map A (algebraMap ℝ ℂ)
    have h' : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := h
    rw [h', hc]
    simp [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, hz]
  have hmem : z ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  have h1 : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) :=
    le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal)) => (‖k‖₊ : ENNReal))
      z hmem
  have h2 := ENNReal.toReal_mono (Matrix.spectralRadius_map_ofReal_ne_top A) h1
  simpa [Matrix.realRadius] using h2

/-- **No real zero above `ρ` of a divisor of the characteristic polynomial.** -/
theorem not_isRoot_of_dvd_charpoly {Q : G.ProdFun} (hQ0 : ∀ R p, 0 ≤ Q R p) {D : ℝ[X]}
    (hD : D ∣ (G.meanMatrix Q).charpoly) {z : ℝ} (hz : (G.meanMatrix Q).realRadius < z) :
    ¬ D.IsRoot z := by
  intro hr
  obtain ⟨c, hc⟩ := hD
  obtain ⟨N0, h0⟩ := exists_charpoly_numerator (G := G) 0 hQ0
  have := (h0 z hz).1
  rw [hc] at this
  simp [hr.eq_zero] at this

/-- **The reduced denominator of the dial at a rule.** At a positive charge and a proper strictly
positive law, at a rule `R`, read on the reach of `R` with radius `ρ_R`: the discounted expected
charge `y_R` has a lowest-terms form `Num/Den`, and in every such form `Den` divides the
characteristic polynomial of the mean matrix of the reach, `ρ_R` is a zero of `Den`, `Den` has no
real zero above `ρ_R`, and every complex zero of `Den` has modulus at most `ρ_R`. -/
theorem dialDenominator_reach {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V) :
    (∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) ∧
    ∀ N D : ℝ[X], IsCoprime N D → (∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) →
      D ∣ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).charpoly ∧
      D.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius ∧
      (∀ z : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < z →
        ¬ D.IsRoot z) ∧
      ∀ z : ℂ, aeval z D = 0 →
        ‖z‖ ≤ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
  have hγK : (G.precondition R).IsPositiveCharge (G.restrictProdFun R γ) := fun T p => hγ T.1 p
  have hQK := hQ.restrictProdFun R
  obtain ⟨hex, hall⟩ := dialDenominator_largestRealZero_reach hγ hQ hQpos R
  refine ⟨hex, fun N D hcop hrel => ?_⟩
  have hdvd := dvd_charpoly_of_dial hγK hQK hcop hrel
  obtain ⟨h1, h2⟩ := hall N D hcop hrel
  exact ⟨hdvd, h1, h2, fun z hz => norm_le_realRadius_of_dvd_charpoly hdvd hz⟩

/-- **The whole dial: a common reduced denominator.** On a nonempty rule type, at a positive
charge and a proper strictly positive law, every rule has a lowest-terms form of its discounted
expected charge on `ρ < 𝔰` (`ρ = ρ(M_Q)`, the radius of the whole law). For every such family
`Den_R`, their least common multiple `L` divides the characteristic polynomial of the mean
matrix, has every complex zero of modulus at most `ρ`, has no real zero above `ρ`, and has `ρ` as
a zero: `ρ` is the largest real zero. -/
theorem dialCommonDenominator [Nonempty V] {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∃ (N D : V → ℝ[X]), (∀ R, IsCoprime (N R) (D R)) ∧ ∀ s : ℝ,
      (G.meanMatrix Q).realRadius < s → ∀ R,
        G.discountedExpectedCharge γ Q s R = aeval s (N R) / aeval s (D R)) ∧
    ∀ (N D : V → ℝ[X]), (∀ R, IsCoprime (N R) (D R)) → (∀ s : ℝ,
      (G.meanMatrix Q).realRadius < s → ∀ R,
        G.discountedExpectedCharge γ Q s R = aeval s (N R) / aeval s (D R)) →
      Finset.univ.lcm D ∣ (G.meanMatrix Q).charpoly ∧
      (Finset.univ.lcm D).IsRoot (G.meanMatrix Q).realRadius ∧
      (∀ z : ℝ, (G.meanMatrix Q).realRadius < z → ¬ (Finset.univ.lcm D).IsRoot z) ∧
      ∀ z : ℂ, aeval z (Finset.univ.lcm D) = 0 → ‖z‖ ≤ (G.meanMatrix Q).realRadius := by
  refine ⟨?_, fun N D hcop hrel => ?_⟩
  · choose N D hcop hrel using fun R => exists_isCoprime_dial (γ := γ) hQ R
    exact ⟨N, D, hcop, fun s hs R => hrel R s hs⟩
  · have hdvd : Finset.univ.lcm D ∣ (G.meanMatrix Q).charpoly :=
      Finset.lcm_dvd fun R _ => dvd_charpoly_of_dial hγ hQ (hcop R) (fun s hs => hrel s hs R)
    refine ⟨hdvd, ?_, fun z hz => not_isRoot_of_dvd_charpoly hQ.1 hdvd hz,
      fun z hz => norm_le_realRadius_of_dvd_charpoly hdvd hz⟩
    obtain ⟨R, hR⟩ := exists_componentRadius_eq_realRadius (G := G) (Q := Q) hQ.1
    have hroot : (D R).IsRoot (G.meanMatrix Q).realRadius :=
      isRoot_of_not_isBoundedUnder_dial (fun s hs => hrel s hs R)
        (not_isBoundedUnder_dial_of_reach_attains hγ hQ hQpos
          ⟨R, (G.mem_reachSet).1 (G.self_mem_reachSet R), hR⟩)
    obtain ⟨c, hc⟩ := Finset.dvd_lcm (Finset.mem_univ R) (f := D)
    simp [Polynomial.IsRoot, hc, hroot.eq_zero]

end Skeleton

end PricedGrammars

/-! ### The dial at a rule, at tables that need not be proper -/

open Filter Topology Matrix Polynomial

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The dial has a lowest-terms form at every nonnegative table**: on any skeleton, at any charge
and nonnegative rows, the discounted expected charge at a rule is `N/D` with `N`, `D` coprime real
polynomials at every share scale above the radius of the mean matrix. -/
theorem exists_isCoprime_dial_of_nonneg {γ Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) (R : V) :
    ∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D := by
  obtain ⟨N0, h0⟩ := exists_charpoly_numerator (G := G) γ hQ
  have hD0 : (G.meanMatrix Q).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  obtain ⟨N, D, g, hcop, hN, hD⟩ := exists_isCoprime_of_ne_zero (N0 := N0 R) hD0
  refine ⟨N, D, hcop, fun s hs => ?_⟩
  obtain ⟨hd0, hy0⟩ := h0 s hs
  have h1 := hy0 R
  rw [hD, map_mul] at hd0
  rw [hN, hD, map_mul, map_mul, mul_assoc] at h1
  have hg : aeval s g ≠ 0 := left_ne_zero_of_mul hd0
  have hd : aeval s D ≠ 0 := right_ne_zero_of_mul hd0
  rw [eq_div_iff hd, mul_comm]
  exact mul_left_cancel₀ hg h1

/-- **Every lowest-terms denominator of the dial divides the characteristic polynomial** of the mean
matrix, at a nonnegative charge and nonnegative rows with a positive charge per node at the
rule. -/
theorem dvd_charpoly_of_dial_of_chargePerNode_pos {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (hQ : ∀ R p, 0 ≤ Q R p) {R : V} (hd : 0 < G.chargePerNode γ Q R) {N D : ℝ[X]}
    (hcop : IsCoprime N D) (hrel : ∀ s : ℝ, (G.meanMatrix Q).realRadius < s →
      G.discountedExpectedCharge γ Q s R = aeval s N / aeval s D) :
    D ∣ (G.meanMatrix Q).charpoly := by
  obtain ⟨N0, h0⟩ := exists_charpoly_numerator (G := G) γ hQ
  have hD : D ≠ 0 := by
    rintro rfl
    have hz : (G.meanMatrix Q).realRadius < (G.meanMatrix Q).realRadius + 1 := by linarith
    have h1 := hrel _ hz
    have h2 := discountedExpectedCharge_pos_of_chargePerNode_pos hγ hQ hz hd
    rw [map_zero, div_zero] at h1
    exact h2.ne' h1
  have hinf : (Set.Ioi (G.meanMatrix Q).realRadius \ {x | D.IsRoot x}).Infinite :=
    (Set.Ioi_infinite _).sdiff (Polynomial.finite_setOfPred_isRoot hD)
  have hpoly : N * (G.meanMatrix Q).charpoly = D * N0 R := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono fun s hs => ?_)
    have hs2 : aeval s D ≠ 0 := hs.2
    have h1 := (h0 s hs.1).2 R
    rw [hrel s hs.1, mul_div_assoc', div_eq_iff hs2] at h1
    change eval s (N * _) = eval s (D * _)
    simp only [Polynomial.coe_aeval_eq_eval] at h1
    rw [eval_mul, eval_mul]
    linarith
  exact hcop.symm.dvd_of_dvd_mul_right ⟨N0 R, by rw [mul_comm]; exact hpoly⟩

/-- **The dial is unbounded at the growth rate** at a rule `R` when, at a nonnegative charge and
nonnegative rows with a positive charge per node at every rule, the block of the mean matrix on the
rules `R` reaches through productions of positive `Q` has the radius of the whole matrix. -/
theorem not_isBoundedUnder_dial_of_reached {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (hQ : ∀ R p, 0 ≤ Q R p) (hd : ∀ T, 0 < G.chargePerNode γ Q T) {R : V}
    (hR : (G.meanMatrix Q).realRadius ≤ ((G.meanMatrix Q).blockOn
      {T | CountFlow.UsedReaches G (fun T q => 0 < Q T q) R T}).realRadius) :
    ¬ IsBoundedUnder (· ≤ ·) (𝓝[>] (G.meanMatrix Q).realRadius)
      (fun s => |G.discountedExpectedCharge γ Q s R|) := by
  rintro ⟨C, hC⟩
  set ρ := (G.meanMatrix Q).realRadius with hρ
  have hu : Tendsto (fun t : ℕ => ρ + 1 / ((t : ℝ) + 1)) atTop (𝓝 ρ) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgt : ∀ t : ℕ, ρ < ρ + 1 / ((t : ℝ) + 1) := fun t =>
    lt_add_of_pos_right _ (by positivity)
  have h1 := tendsto_discountedExpectedCharge_atTop_of_reach hγ (Q := fun _ => Q) (fun _ => hQ)
    hgt tendsto_const_nhds hu hd hR
  have h2 : Tendsto (fun t : ℕ => ρ + 1 / ((t : ℝ) + 1)) atTop (𝓝[>] ρ) :=
    tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hgt⟩
  obtain ⟨t, ht1, ht2⟩ := ((h2.eventually (Filter.eventually_map.1 hC)).and
    (h1.eventually_gt_atTop C)).exists
  exact absurd ((le_abs_self _).trans ht1) (not_le.2 ht2)

omit [DecidableEq V] in
/-- Reach through productions of positive `Q` passes to the skeleton preconditioned at the start. -/
theorem usedReaches_precondition {Q : G.ProdFun} {R T : V}
    (h : CountFlow.UsedReaches G (fun T q => 0 < Q T q) R T) :
    ∀ hT : T ∈ G.reachSet R, CountFlow.UsedReaches (G.precondition R)
      (fun T q => 0 < G.restrictProdFun R Q T q) (G.reachStart R) ⟨T, hT⟩ := by
  induction h with
  | refl => exact fun _ => .refl
  | @step T S h q hq hm ih =>
    intro hS
    have hT : T ∈ G.reachSet R := G.mem_reachSet.2 (h.mono fun _ _ _ => trivial)
    exact .step (ih hT) (q : (G.precondition R).Production ⟨T, hT⟩) hq hm

/-- **The reduced denominator of the dial at a rule, at tables that need not be proper.** Let
`γ ≥ 0`, let `Q ≥ 0` have a positive charge per node at every rule reached from `R`, and let every
rule reached from `R` be reached through productions of positive `Q`. Read the dial at `R` on the
skeleton preconditioned at `R`, with `ρ_R` the radius of its mean matrix. It has a form `N/D` with
`N`, `D` coprime, and in every such form `D` divides the characteristic polynomial of that matrix,
`D(ρ_R) = 0`, `D` has no real zero above `ρ_R`, and every complex zero of `D` has modulus at most
`ρ_R`. -/
theorem dialDenominator_reach_of_reached {γ Q : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    (hQ : ∀ R p, 0 ≤ Q R p) (R : V) (hd : ∀ T, G.Reach R T → 0 < G.chargePerNode γ Q T)
    (hr : ∀ T, G.Reach R T → CountFlow.UsedReaches G (fun T q => 0 < Q T q) R T) :
    (∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) ∧
    ∀ N D : ℝ[X], IsCoprime N D → (∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) →
      D ∣ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).charpoly ∧
      D.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius ∧
      (∀ z : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < z →
        ¬ D.IsRoot z) ∧
      ∀ z : ℂ, aeval z D = 0 →
        ‖z‖ ≤ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
  have hγK : ∀ T p, 0 ≤ G.restrictProdFun R γ T p := fun T p => hγ T.1 p
  have hQK : ∀ T p, 0 ≤ G.restrictProdFun R Q T p := fun T p => hQ T.1 p
  have hdK : ∀ T, 0 < (G.precondition R).chargePerNode (G.restrictProdFun R γ)
      (G.restrictProdFun R Q) T := fun T => hd T.1 (G.mem_reachSet.1 T.2)
  refine ⟨exists_isCoprime_dial_of_nonneg hQK _, fun N D hcop hrel => ?_⟩
  have hdvd := dvd_charpoly_of_dial_of_chargePerNode_pos hγK hQK (hdK _) hcop hrel
  refine ⟨hdvd, isRoot_of_not_isBoundedUnder_dial hrel
    (not_isBoundedUnder_dial_of_reached hγK hQK hdK (le_of_eq ?_)),
    fun z hz => not_isRoot_of_dvd_charpoly hQK hdvd hz,
    fun z hz => norm_le_realRadius_of_dvd_charpoly hdvd hz⟩
  congr 1
  ext T S
  have hmem : ∀ T, T ∈ {T | CountFlow.UsedReaches (G.precondition R)
      (fun T q => 0 < G.restrictProdFun R Q T q) (G.reachStart R) T} := fun T =>
    usedReaches_precondition (hr T.1 (G.mem_reachSet.1 T.2)) T.2
  rw [blockOn_of_mem (hmem T) (hmem S)]

/-- **The reduced denominator of the dial at a rule, at every strictly positive table.** The
conclusion of `dialDenominator_reach_of_reached` holds at a positive charge and strictly positive
rows, whatever the rows sum to. -/
theorem dialDenominator_reach_of_pos {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQpos : G.IsPositiveLaw Q) (R : V) :
    (∃ N D : ℝ[X], IsCoprime N D ∧ ∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) ∧
    ∀ N D : ℝ[X], IsCoprime N D → (∀ s : ℝ,
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
        (G.precondition R).discountedExpectedCharge (G.restrictProdFun R γ)
          (G.restrictProdFun R Q) s (G.reachStart R) = aeval s N / aeval s D) →
      D ∣ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).charpoly ∧
      D.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius ∧
      (∀ z : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < z →
        ¬ D.IsRoot z) ∧
      ∀ z : ℂ, aeval z D = 0 →
        ‖z‖ ≤ ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius :=
  dialDenominator_reach_of_reached (fun R p => (hγ R p).le) (fun R p => (hQpos R p).le) R
    (fun T _ => by
      have : Nonempty (G.Production T) := Fintype.card_pos_iff.1 (G.n_pos T)
      exact Finset.sum_pos (fun p _ => mul_pos (hQpos T p) (hγ T p)) Finset.univ_nonempty)
    fun _ h => h.mono fun T q _ => hQpos T q

/-- **The common denominator of the dial at every nonnegative table with a positive charge per
node.** Let `G` have a rule, `γ ≥ 0` and `Q ≥ 0` with a positive charge per node at every rule, and
`ρ` the radius of `M_Q`. The dial has coprime forms `N_R/D_R` at every rule on `(ρ, ∞)`, and for
every such family the least common multiple of the denominators divides the characteristic
polynomial of `M_Q`, has `ρ` as a zero and no real zero above it, and has all its complex zeros of
modulus at most `ρ`. -/
theorem dialCommonDenominator_of_chargePerNode_pos [Nonempty V] {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) (hd : ∀ T, 0 < G.chargePerNode γ Q T) :
    (∃ (N D : V → ℝ[X]), (∀ R, IsCoprime (N R) (D R)) ∧ ∀ s : ℝ,
      (G.meanMatrix Q).realRadius < s → ∀ R,
        G.discountedExpectedCharge γ Q s R = aeval s (N R) / aeval s (D R)) ∧
    ∀ (N D : V → ℝ[X]), (∀ R, IsCoprime (N R) (D R)) → (∀ s : ℝ,
      (G.meanMatrix Q).realRadius < s → ∀ R,
        G.discountedExpectedCharge γ Q s R = aeval s (N R) / aeval s (D R)) →
      Finset.univ.lcm D ∣ (G.meanMatrix Q).charpoly ∧
      (Finset.univ.lcm D).IsRoot (G.meanMatrix Q).realRadius ∧
      (∀ z : ℝ, (G.meanMatrix Q).realRadius < z → ¬ (Finset.univ.lcm D).IsRoot z) ∧
      ∀ z : ℂ, aeval z (Finset.univ.lcm D) = 0 → ‖z‖ ≤ (G.meanMatrix Q).realRadius := by
  refine ⟨?_, fun N D hcop hrel => ?_⟩
  · choose N D hcop hrel using fun R => exists_isCoprime_dial_of_nonneg (γ := γ) hQ R
    exact ⟨N, D, hcop, fun s hs R => hrel R s hs⟩
  have hdvd : Finset.univ.lcm D ∣ (G.meanMatrix Q).charpoly := Finset.lcm_dvd fun R _ =>
    dvd_charpoly_of_dial_of_chargePerNode_pos hγ hQ (hd R) (hcop R) fun s hs => hrel s hs R
  refine ⟨hdvd, ?_, fun z hz => not_isRoot_of_dvd_charpoly hQ hdvd hz,
    fun z hz => norm_le_realRadius_of_dvd_charpoly hdvd hz⟩
  set ρ := (G.meanMatrix Q).realRadius with hρ
  obtain ⟨R, hR⟩ : ∃ R, (D R).IsRoot ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨R₀, hR₀⟩ := Finite.exists_min fun T => G.chargePerNode γ Q T
    -- every rule's charge converges, so the total times the gap tends to zero
    have hlim : ∀ R, Tendsto (fun s => G.discountedExpectedCharge γ Q s R) (𝓝[>] ρ)
        (𝓝 ((N R).eval ρ / (D R).eval ρ)) := fun R => by
      refine (((N R).continuous.tendsto ρ).div ((D R).continuous.tendsto ρ)
        (hcon R)).mono_left nhdsWithin_le_nhds |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hrel s hs R).symm
    have h0 : Tendsto (fun s => (s - ρ) * ∑ R, G.discountedExpectedCharge γ Q s R) (𝓝[>] ρ)
        (𝓝 ((ρ - ρ) * ∑ R, (N R).eval ρ / (D R).eval ρ)) :=
      (((continuous_id.sub continuous_const).tendsto ρ).mono_left nhdsWithin_le_nhds).mul
        (tendsto_finsetSum _ fun R _ => hlim R)
    rw [sub_self, zero_mul] at h0
    refine absurd (ge_of_tendsto h0 ?_) (not_le.2 (hd R₀))
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hy := discountedExpectedCharge_nonneg hγ hQ hs
    refine Matrix.le_sub_realRadius_mul_of_add_mulVec_le (G.meanMatrix_nonneg hQ) (hd R₀) hR₀ hy
      (fun R => Finset.single_le_sum (fun S _ => hy S) (Finset.mem_univ R)) fun R => ?_
    have h1 := congrFun (smul_discountedExpectedCharge γ hQ hs) R
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h1
    exact h1.symm.le
  obtain ⟨c, hc⟩ := Finset.dvd_lcm (Finset.mem_univ R) (f := D)
  rw [Polynomial.IsRoot, hc, eval_mul, hR.eq_zero, zero_mul]

/-- **The read-off is a share row at every table**: at a positive charge, nonnegative rows and a
share scale above the radius of the mean matrix, at a rule with a positive charge per node, the
read-off is positive at every production of positive `Q` and at most the number of productions. -/
theorem shareScaleReadOff_pos_le_n {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) {R : V}
    (hd : 0 < G.chargePerNode γ Q R) {p : G.Production R} (hp : 0 < Q R p) :
    0 < G.shareScaleReadOff γ s Q R p ∧ G.shareScaleReadOff γ s Q R p ≤ G.n R := by
  have hγ0 : ∀ R p, 0 ≤ γ R p := fun R p => (hγ R p).le
  have hs0 : 0 < s := (Matrix.realRadius_nonneg _).trans_lt hs
  have hΓ := discountedExpectedCharge_pos_of_chargePerNode_pos hγ0 hQ hs hd
  have hΓ0 := discountedExpectedCharge_nonneg hγ0 hQ hs
  have hΓp : ∀ q : G.Production R, 0 < G.prodChargeAtDiscounted γ Q s R q := fun q =>
    prodCharge_pos_of_pos_charge hγ hΓ0 q
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hden := mul_pos hs0 hΓ
  refine ⟨div_pos (mul_pos (mul_pos hn hp) (hΓp p)) hden, ?_⟩
  have hsum : ∑ q : G.Production R, Q R q * G.prodChargeAtDiscounted γ Q s R q =
      s * G.discountedExpectedCharge γ Q s R := by
    have h := congrFun (smul_discountedExpectedCharge γ hQ hs) R
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
    rw [h]
    exact sum_mul_prodCharge Q γ _ R
  rw [shareScaleReadOff_apply, div_le_iff₀ hden, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn.le
  rw [← hsum]
  exact Finset.single_le_sum (f := fun q => Q R q * G.prodChargeAtDiscounted γ Q s R q)
    (fun q _ => mul_nonneg (hQ R q) (hΓp q).le) (Finset.mem_univ p)

/-- **The read-off has no pole at the growth rate, at tables that need not be proper.** Let `γ` be a
positive charge and `Q ≥ 0` with a positive charge per node at every rule reached from `R`, and let
`p` be a production of `R` with `Q(p|R) > 0`. Every form `P/E`, with `P`, `E` coprime polynomials,
of the read-off at `p` on the skeleton preconditioned at `R` above the radius `ρ_R` of its mean
matrix has `E(ρ_R) ≠ 0`. -/
theorem not_isRoot_readOffDenominator_reach_of_chargePerNode_pos {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : ∀ R p, 0 ≤ Q R p) (R : V)
    (hd : ∀ T, G.Reach R T → 0 < G.chargePerNode γ Q T) (p : G.Production R) (hp : 0 < Q R p)
    {P E : ℝ[X]} (hcop : IsCoprime P E)
    (hrel : ∀ s : ℝ, ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius < s →
      (G.precondition R).shareScaleReadOff (G.restrictProdFun R γ) s (G.restrictProdFun R Q)
        (G.reachStart R) p = aeval s P / aeval s E) :
    ¬ E.IsRoot ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
  set K := G.precondition R
  set ρ := (K.meanMatrix (G.restrictProdFun R Q)).realRadius with hρ
  intro hE
  have hsv : ∀ s, ρ < s → 0 < K.shareScaleReadOff (G.restrictProdFun R γ) s
      (G.restrictProdFun R Q) (G.reachStart R) p ∧
      K.shareScaleReadOff (G.restrictProdFun R γ) s (G.restrictProdFun R Q)
        (G.reachStart R) p ≤ K.n (G.reachStart R) := fun s hs =>
    shareScaleReadOff_pos_le_n (G := K) (R := G.reachStart R) (γ := G.restrictProdFun R γ)
      (Q := G.restrictProdFun R Q)
      (fun T q => hγ T.1 q) (fun T q => hQ T.1 q) hs
      (show 0 < G.chargePerNode γ Q R from hd R CountFlow.UsedReaches.refl) hp
  have hE0 : E ≠ 0 := by
    rintro rfl
    have h1 := hrel (ρ + 1) (by linarith)
    rw [map_zero, div_zero] at h1
    exact (hsv (ρ + 1) (by linarith)).1.ne' h1
  have hzero : Tendsto (fun s => (K.n (G.reachStart R) : ℝ) * |E.eval s|) (𝓝[>] ρ) (𝓝 0) := by
    have h := ((continuous_abs.comp E.continuous).tendsto ρ).const_mul
      (K.n (G.reachStart R) : ℝ)
    simp only [Function.comp_apply, hE.eq_zero, abs_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hP0 : Tendsto (fun s => P.eval s) (𝓝[>] ρ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_eval_ne_zero_nhdsGT hE0 ρ, self_mem_nhdsWithin] with s hs hs'
    have h := hrel s hs'
    simp only [Polynomial.coe_aeval_eq_eval] at h
    obtain ⟨h1, h2⟩ := hsv s hs'
    rw [h] at h1 h2
    rw [Real.norm_eq_abs, ← div_mul_cancel₀ (P.eval s) hs, abs_mul, abs_of_pos h1]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hPz : P.eval ρ = 0 := tendsto_nhds_unique
    ((P.continuous.tendsto ρ).mono_left nhdsWithin_le_nhds) hP0
  obtain ⟨a, b, hab⟩ := hcop
  have := congrArg (eval ρ) hab
  simp [hPz, hE.eq_zero] at this

end Skeleton

end PricedGrammars
