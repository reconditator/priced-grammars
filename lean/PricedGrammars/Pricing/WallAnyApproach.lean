/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Charge.CutSkeletonChoice
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.FinishingFrontier

/-!
# The wall along any approach

On a finite skeleton, at a positive charge `γ`, a proper law `Q` and a share scale `𝔰 > 0`, the
discounted expected charge `Γ̄^{γ,𝔰}_Q` (`Skeleton.discountedExpectedCharge`) solves, for `𝔰` above
the radius `ρ(M_Q)`, the expected-charge equation `𝔰·y = d^γ_Q + M_Q y` (`d^γ_Q` the charge per
node, `M_Q` the mean matrix). This module states once where that solution stops: the wall is where
the share scale meets the radius `ρ(M_Q)` of the mean matrix, read along every approach.

Inside: the equation has a nonnegative solution exactly when `ρ(M_Q) < 𝔰`, and that solution is the
discounted expected charge. Along ANY sequence of proper laws `Q_t → Q` and share scales
`𝔰_t → 𝔰 > 0` with `ρ(M_{Q_t}) < 𝔰_t` (no shape of approach, no irreducibility, no positivity of
the laws): the total `Σ_R Γ̄_t(R)` leaves every bound exactly when `ρ(M_Q) = 𝔰`; and then every
cluster point `y` of `Γ̄_t / Σ_S Γ̄_t(S)` is a nonnegative vector of sum one with `M_Q y = 𝔰·y`, and
along a subsequence the read-offs at share scale `𝔰_t` tend, at every rule with `y(R) > 0`, to the
charge-free read-off `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (𝔰·y(R))`.

## Main results

* `Skeleton.exists_nonneg_smul_eq_add_mulVec_iff`: a positive charge, a proper law,
  `𝔰 > 0`: a nonnegative solution of `𝔰·y = d^γ_Q + M_Q y` exists iff `ρ(M_Q) < 𝔰`.
* `Skeleton.eq_discountedExpectedCharge_of_smul_eq`: nonnegative rows and `ρ(M_Q) < 𝔰`: every
  solution is the discounted expected charge.
* `Skeleton.le_sub_realRadius_mul_sum_discountedExpectedCharge`: at least one rule, a
  charge `≥ c > 0`, a proper law, `ρ(M_Q) < 𝔰`: `c ≤ (𝔰 − ρ(M_Q))·Σ_R Γ̄(R)`.
* `Skeleton.tendsto_sum_discountedExpectedCharge_atTop_iff`: along any approach as above, the
  total leaves every bound iff `ρ(M_Q) = 𝔰`.
* `Skeleton.wallLimit_of_mapClusterPt_discountedExpectedCharge`: along any approach with
  `ρ(M_Q) = 𝔰`, the cluster points of the normalised charge and the read-offs' limits.
* `Skeleton.discountedExpectedCharge_wall_of_tendsto`: the two preceding results as one statement.
* `Skeleton.tendsto_discountedExpectedCharge_atTop_of_reach`: along nonnegative tables `Q_t → Q`
  and share scales `𝔰_t → 𝔰` with `ρ(M_{Q_t}) < 𝔰_t`, at a nonnegative charge with a positive charge
  per node of `Q` at every rule: `Γ̄_t(R)` leaves every bound where the block of `M_Q` on the rules
  that `R` reaches through productions of positive `Q` has radius at least `𝔰`;
  `Skeleton.tendsto_discountedExpectedCharge_of_componentRadius`: the same when `R` reaches so a set
  of rules whose block has radius at least `𝔰`.
* `Skeleton.tendsto_discountedExpectedCharge_of_realRadius_blockOn_lt`: `Γ̄_t(R)` converges to the
  value at the limit when `R` lies in a set of rules the tables do not leave and the block of `M_Q`
  on it has radius below `𝔰`.
* `Skeleton.discountedExpectedCharge_wall_dichotomy`: at a positive charge and a strictly positive
  `Q`, with `ρ_R` the radius of the block of `M_Q` on the rules reached from `R`: `ρ_R ≤ 𝔰`,
  `Γ̄_t(R)` tends to infinity exactly when `ρ_R = 𝔰`, and converges to the value at the limit when
  `ρ_R < 𝔰`.

## Modeling decisions

The approach is a sequence indexed by `ℕ` of pairs (law, share scale); the law's convergence is
in the product topology on `G.ProdFun`. "Leaves every bound" is stated for the total
`Σ_R Γ̄_t(R)`; since every `Γ̄_t(R)` is positive this is the same as the largest value leaving
every bound. The normalisation divides by that total, so cluster points lie in the standard
simplex. The read-off at share scale `𝔰` is `Skeleton.shareScaleReadOff`; at `𝔰 = 1` and the pricing
output of a share vector it is the share vector itself (the solved charge is then the expected
charge, `Skeleton.expectedCharge_chart`). The divergence half rests on the affine-supersolution gap
`Matrix.le_sub_realRadius_mul_of_add_mulVec_le`, not on a Perron vector, so reducible limit laws
are covered; the eigen half on `Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg`.

## Scope

Rule by rule, the question whether `Γ̄_t(R)` leaves every bound is settled at a strictly positive
`Q`. Where `Q` has zeros and `R` reaches the wall only through productions with `Q = 0`, the limits
do not decide it (`WallThroughZeroWitness.both_outcomes`, in `Witness/WallThroughZeroWitness`). No
rate at which `Γ̄_t(R)` grows is stated. The limits of the normalised charge and of the read-offs
are stated at the wall `ρ(M_Q) = 𝔰` only, and do not identify which nonnegative eigenvector, nor
which limit of the read-offs, an approach selects. The module treats finitely many rules only.
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- At a charge bounded below by `c` and a proper law, on a skeleton, the charge per
node is bounded below by `c` at every rule. -/
theorem le_chargePerNode_of_le_charge {γ Q : G.ProdFun} {c : ℝ}
    (hc : ∀ R p, c ≤ γ R p) (hQ : G.IsProperLaw Q) (R : V) : c ≤ G.chargePerNode γ Q R := by
  rw [chargePerNode_apply]
  calc c = ∑ p, Q R p * c := by rw [← Finset.sum_mul, hQ.2 R, one_mul]
    _ ≤ ∑ p, Q R p * γ R p :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hc R p) (hQ.1 R p)

/-- **The gap at a share scale**: on a skeleton with at least one rule, at a charge
bounded below by `c > 0`, a proper law `Q` and a share scale `𝔰` above the radius `ρ` of `M_Q`,
`c ≤ (𝔰 − ρ)·Σ_R Γ̄^{γ,𝔰}_Q(R)`. -/
theorem le_sub_realRadius_mul_sum_discountedExpectedCharge [Nonempty V]
    {γ Q : G.ProdFun} {c : ℝ} (hc0 : 0 < c) (hc : ∀ R p, c ≤ γ R p) (hQ : G.IsProperLaw Q)
    {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) :
    c ≤ (s - (G.meanMatrix Q).realRadius) * ∑ R, G.discountedExpectedCharge γ Q s R := by
  have hγ : ∀ R p, 0 ≤ γ R p := fun R p => hc0.le.trans (hc R p)
  have hy := discountedExpectedCharge_nonneg hγ hQ.1 hs
  have heq := smul_discountedExpectedCharge γ hQ.1 hs
  refine Matrix.le_sub_realRadius_mul_of_add_mulVec_le (G.meanMatrix_nonneg hQ.1) hc0
    (le_chargePerNode_of_le_charge hc hQ) hy
    (fun R => Finset.single_le_sum (fun S _ => hy S) (Finset.mem_univ R)) fun R => ?_
  have := congrFun heq R
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
  exact this.symm.le

/-- The rule-wise normalised discounted expected charge `Γ̄^{γ,𝔰}_Q(R) / Σ_S Γ̄^{γ,𝔰}_Q(S)` lies in
the standard simplex, on a skeleton with at least one rule, at a positive charge, a
proper law and a share scale above the radius. -/
theorem div_sum_discountedExpectedCharge_mem_stdSimplex [Nonempty V]
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) :
    (fun R => G.discountedExpectedCharge γ Q s R / ∑ S, G.discountedExpectedCharge γ Q s S) ∈
      stdSimplex ℝ V := by
  have hpos := discountedExpectedCharge_pos hγ hQ hs
  have hsum : 0 < ∑ S, G.discountedExpectedCharge γ Q s S :=
    Finset.sum_pos (fun S _ => hpos S) Finset.univ_nonempty
  refine ⟨fun R => div_nonneg (hpos R).le hsum.le, ?_⟩
  rw [← Finset.sum_div, div_self hsum.ne']

/-- **The eigen-identity at an unbounded approach**: along proper laws `Q_t → Q` and share
scales `𝔰_t → 𝔰` above the radii, if the total discounted expected charge `Σ_R Γ̄_t(R)` leaves
every bound, then every limit `y` of the normalised
discounted expected charge along a sequence of indices tending to infinity satisfies
`M_Q y = 𝔰·y`. -/
theorem mulVec_eq_smul_of_tendsto_normalized {γ : G.ProdFun} {Q : ℕ → G.ProdFun} {s : ℕ → ℝ}
    (hQ : ∀ t, G.IsProperLaw (Q t))
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim))
    (hsum : Tendsto (fun t => ∑ R, G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {y : V → ℝ}
    (hy : Tendsto (fun k R => G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) R /
      ∑ S, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) S) atTop (𝓝 y)) :
    G.meanMatrix Qlim *ᵥ y = slim • y := by
  set Γ : ℕ → V → ℝ := fun t => G.discountedExpectedCharge γ (Q t) (s t) with hΓ
  set tot : ℕ → ℝ := fun t => ∑ R, Γ t R with htot
  have hQφ := hQl.comp hφ
  have hsφ := hsl.comp hφ
  have htotφ : Tendsto (fun k => tot (φ k)) atTop atTop := hsum.comp hφ
  have hd : Continuous fun Q' : G.ProdFun => G.chargePerNode γ Q' := by
    have hfun : (fun Q' : G.ProdFun => G.chargePerNode γ Q') =
        fun Q' R => ∑ p : G.Production R, Q' R p * γ R p := by
      funext Q' R
      exact chargePerNode_apply G γ Q' R
    rw [hfun]
    fun_prop
  have hM : Tendsto (fun k => G.meanMatrix (Q (φ k))) atTop (𝓝 (G.meanMatrix Qlim)) :=
    (continuous_meanMatrix.tendsto Qlim).comp hQφ
  funext R
  -- the equation at `t`, divided by the total
  have heq : ∀ᶠ k in atTop, s (φ k) * (Γ (φ k) R / tot (φ k)) =
      G.chargePerNode γ (Q (φ k)) R / tot (φ k) +
        ∑ S, G.meanMatrix (Q (φ k)) R S * (Γ (φ k) S / tot (φ k)) := by
    filter_upwards [htotφ.eventually_gt_atTop 0] with k hk
    have := congrFun (smul_discountedExpectedCharge γ (hQ (φ k)).1 (hρ (φ k))) R
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct] at this
    simp only [hΓ, htot] at hk ⊢
    rw [mul_div_assoc', this, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_div_assoc]
  have hyR : ∀ S, Tendsto (fun k => Γ (φ k) S / tot (φ k)) atTop (𝓝 (y S)) :=
    fun S => (continuous_apply S).continuousAt.tendsto.comp hy
  have hL : Tendsto (fun k => s (φ k) * (Γ (φ k) R / tot (φ k))) atTop (𝓝 (slim * y R)) :=
    hsφ.mul (hyR R)
  have hdR : Tendsto (fun k => G.chargePerNode γ (Q (φ k)) R) atTop
      (𝓝 (G.chargePerNode γ Qlim R)) :=
    (continuous_apply R).continuousAt.tendsto.comp ((hd.tendsto Qlim).comp hQφ)
  have hRt : Tendsto (fun k => G.chargePerNode γ (Q (φ k)) R / tot (φ k) +
      ∑ S, G.meanMatrix (Q (φ k)) R S * (Γ (φ k) S / tot (φ k))) atTop
      (𝓝 (0 + ∑ S, G.meanMatrix Qlim R S * y S)) := by
    refine (hdR.div_atTop htotφ).add (tendsto_finsetSum _ fun S _ => ?_)
    exact (((continuous_apply S).comp (continuous_apply R)).continuousAt.tendsto.comp hM).mul
      (hyR S)
  have := tendsto_nhds_unique (hL.congr' heq) hRt
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, zero_add] at this ⊢
  exact this.symm

/-- On a skeleton with no rule the radius of every mean matrix is zero. -/
theorem realRadius_meanMatrix_eq_zero_of_isEmpty [IsEmpty V] (Q : G.ProdFun) :
    (G.meanMatrix Q).realRadius = 0 := by
  unfold Matrix.realRadius spectralRadius
  rw [spectrum.of_subsingleton]
  simp

/-- **The wall along any approach, the bound half**: on a skeleton, at a positive
charge, along proper laws `Q_t → Q` and share scales `𝔰_t → 𝔰 > 0` with `𝔰_t` above the radius of
`M_{Q_t}`, the total discounted expected charge `Σ_R Γ̄^{γ,𝔰_t}_{Q_t}(R)` leaves every bound exactly
when the radius of `M_Q` is `𝔰`. -/
theorem tendsto_sum_discountedExpectedCharge_atTop_iff {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t, G.IsProperLaw (Q t))
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim)) (hs0 : 0 < slim) :
    Tendsto (fun t => ∑ R, G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop ↔
      (G.meanMatrix Qlim).realRadius = slim := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, realRadius_meanMatrix_eq_zero_of_isEmpty]
    exact ⟨fun h => absurd h (not_tendsto_const_atTop _ _), fun h => absurd h hs0.ne⟩
  have hρl : Tendsto (fun t => (G.meanMatrix (Q t)).realRadius) atTop
      (𝓝 (G.meanMatrix Qlim).realRadius) :=
    (continuous_realRadius_meanMatrix.tendsto Qlim).comp hQl
  have hle : (G.meanMatrix Qlim).realRadius ≤ slim :=
    le_of_tendsto_of_tendsto' hρl hsl fun t => (hρ t).le
  constructor
  · intro hsum
    refine le_antisymm hle ?_
    obtain ⟨y, hyS, φ, hφ, hy⟩ := (isCompact_stdSimplex ℝ V).tendsto_subseq fun t =>
      div_sum_discountedExpectedCharge_mem_stdSimplex hγ (hQ t) (hρ t)
    have heig := mulVec_eq_smul_of_tendsto_normalized hQ hρ hQl hsl hsum hφ.tendsto_atTop hy
    have hQ0 : ∀ R p, 0 ≤ Qlim R p := fun R p =>
      ge_of_tendsto' (((continuous_apply p).comp (continuous_apply R)).continuousAt.tendsto.comp
        hQl) fun t => (hQ t).1 R p
    refine Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg (G.meanMatrix_nonneg hQ0) hyS.1
      (fun h0 => ?_) hs0.le fun R => ?_
    · have := hyS.2
      rw [h0] at this
      simp at this
    · rw [heig]; simp
  · intro heq
    obtain ⟨c, hc0, -, hc⟩ := G.exists_pos_le_of_pos hγ
    have hgap : ∀ t, c * (s t - (G.meanMatrix (Q t)).realRadius)⁻¹ ≤
        ∑ R, G.discountedExpectedCharge γ (Q t) (s t) R := fun t => by
      have h1 := le_sub_realRadius_mul_sum_discountedExpectedCharge hc0 hc (hQ t) (hρ t)
      have h2 : 0 < s t - (G.meanMatrix (Q t)).realRadius := sub_pos.2 (hρ t)
      rw [← div_eq_mul_inv, div_le_iff₀ h2]
      linarith
    refine tendsto_atTop_mono hgap (Tendsto.const_mul_atTop hc0 ?_)
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := hsl.sub hρl
      rwa [heq, sub_self] at this
    · exact Eventually.of_forall fun t => sub_pos.2 (hρ t)

/-- **The wall along any approach, the limit half**: on a skeleton, at a positive
charge, along proper laws `Q_t → Q` and share scales `𝔰_t → 𝔰 > 0` with `𝔰_t` above the radius of
`M_{Q_t}`, when the radius of `M_Q` is `𝔰`: every cluster point `y` of the normalised discounted
expected charge `Γ̄_t / Σ_S Γ̄_t(S)` is nonnegative, sums to one and satisfies `M_Q y = 𝔰·y`; and
along a subsequence on which the normalised charge tends to `y`, the read-off at share scale `𝔰_t`
tends, at every rule `R` with `y(R) > 0`, to the charge-free read-off
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (𝔰·y(R))`. -/
theorem wallLimit_of_mapClusterPt_discountedExpectedCharge {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t, G.IsProperLaw (Q t))
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim)) (hs0 : 0 < slim)
    (hwall : (G.meanMatrix Qlim).realRadius = slim) {y : V → ℝ}
    (hy : MapClusterPt y atTop fun t R => G.discountedExpectedCharge γ (Q t) (s t) R /
      ∑ S, G.discountedExpectedCharge γ (Q t) (s t) S) :
    (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ G.meanMatrix Qlim *ᵥ y = slim • y ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k R => G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) R /
          ∑ S, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) S) atTop (𝓝 y) ∧
        ∀ R, 0 < y R → ∀ p, Tendsto (fun k => G.shareScaleReadOff γ (s (φ k)) (Q (φ k)) R p)
          atTop (𝓝 ((G.n R : ℝ) * Qlim R p * (∑ S, (G.mult R p S : ℝ) * y S) /
            (slim * y R))) := by
  have hsum := (tendsto_sum_discountedExpectedCharge_atTop_iff hγ hQ hρ hQl hsl hs0).2 hwall
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact absurd (hwall.symm.trans (realRadius_meanMatrix_eq_zero_of_isEmpty Qlim)) hs0.ne'
  obtain ⟨φ, hφ, hyφ⟩ := hy.tendsto_subseq
  have hS : y ∈ stdSimplex ℝ V :=
    (isClosed_stdSimplex ℝ V).mem_of_tendsto hyφ (Eventually.of_forall fun k =>
      div_sum_discountedExpectedCharge_mem_stdSimplex hγ (hQ (φ k)) (hρ (φ k)))
  have heig := mulVec_eq_smul_of_tendsto_normalized hQ hρ hQl hsl hsum hφ.tendsto_atTop hyφ
  refine ⟨hS.1, hS.2, heig, φ, hφ, hyφ, fun R hR p => ?_⟩
  set Γ : ℕ → V → ℝ := fun t => G.discountedExpectedCharge γ (Q t) (s t) with hΓ
  set tot : ℕ → ℝ := fun t => ∑ R, Γ t R with htot
  have htotφ : Tendsto (fun k => tot (φ k)) atTop atTop := hsum.comp hφ.tendsto_atTop
  have hQφ := hQl.comp hφ.tendsto_atTop
  have hsφ := hsl.comp hφ.tendsto_atTop
  have hyR : ∀ S, Tendsto (fun k => Γ (φ k) S / tot (φ k)) atTop (𝓝 (y S)) :=
    fun S => (continuous_apply S).continuousAt.tendsto.comp hyφ
  have hQR : Tendsto (fun k => Q (φ k) R p) atTop (𝓝 (Qlim R p)) :=
    ((continuous_apply p).tendsto _).comp (((continuous_apply R).tendsto _).comp hQφ)
  have heq : ∀ᶠ k in atTop, G.shareScaleReadOff γ (s (φ k)) (Q (φ k)) R p =
      (G.n R : ℝ) * Q (φ k) R p * (γ R p / tot (φ k) +
        ∑ S, (G.mult R p S : ℝ) * (Γ (φ k) S / tot (φ k))) /
          (s (φ k) * (Γ (φ k) R / tot (φ k))) := by
    filter_upwards [htotφ.eventually_gt_atTop 0] with k hk
    rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply]
    simp only [hΓ, htot] at hk ⊢
    have key : γ R p / ∑ x, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) x +
        ∑ x, (G.mult R p x : ℝ) * (G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) x /
          ∑ x, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) x) =
        (γ R p + ∑ S, (G.mult R p S : ℝ) * G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) S) /
          ∑ x, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) x := by
      rw [add_div, Finset.sum_div]
      simp only [mul_div_assoc]
    rw [key, ← mul_div_assoc (s (φ k)), mul_div_assoc ((G.n R : ℝ) * Q (φ k) R p) (_ / _),
      div_div_div_cancel_right₀ hk.ne', mul_div_assoc]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hlim : Tendsto (fun k => (G.n R : ℝ) * Q (φ k) R p * (γ R p / tot (φ k) +
      ∑ S, (G.mult R p S : ℝ) * (Γ (φ k) S / tot (φ k))) /
        (s (φ k) * (Γ (φ k) R / tot (φ k)))) atTop
      (𝓝 ((G.n R : ℝ) * Qlim R p * (0 + ∑ S, (G.mult R p S : ℝ) * y S) / (slim * y R))) := by
    refine Tendsto.div ((tendsto_const_nhds.mul hQR).mul
      ((tendsto_const_nhds.div_atTop htotφ).add (tendsto_finsetSum _ fun S _ =>
        tendsto_const_nhds.mul (hyR S)))) (hsφ.mul (hyR R)) (mul_pos hs0 hR).ne'
  simpa only [zero_add] using hlim

/-- **The expected-charge equation has one solution inside the wall**: at nonnegative rows `Q` and a
share scale `𝔰` above the radius of `M_Q`, every solution `y` of `𝔰·y = d^γ_Q + M_Q y` is the
discounted expected charge. -/
theorem eq_discountedExpectedCharge_of_smul_eq (γ : G.ProdFun) {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ} (hs : (G.meanMatrix Q).realRadius < s) {y : V → ℝ}
    (hy : s • y = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ y) :
    y = G.discountedExpectedCharge γ Q s := by
  rw [discountedExpectedCharge_eq_inv_mulVec γ hQ hs]
  have hA : (s • 1 - G.meanMatrix Q) *ᵥ y = G.chargePerNode γ Q := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hy]
    abel
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_smul_one_sub_meanMatrix hQ hs)
  rw [← hA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **Inside the wall, as one equivalence**: on a skeleton, at a positive charge, a
proper law `Q` and a share scale `𝔰 > 0`, the expected-charge equation `𝔰·y = d^γ_Q + M_Q y` has a
nonnegative solution exactly when the radius of `M_Q` is below `𝔰`; the solution is then the
discounted expected charge (`eq_discountedExpectedCharge_of_smul_eq`), the series of
`hasSum_discountedExpectedCharge`. -/
theorem exists_nonneg_smul_eq_add_mulVec_iff {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : ℝ} (hs : 0 < s) :
    (∃ y : V → ℝ, (∀ R, 0 ≤ y R) ∧ s • y = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ y) ↔
      (G.meanMatrix Q).realRadius < s := by
  constructor
  · rintro ⟨y, hy0, hy⟩
    refine Matrix.realRadius_lt_of_add_mulVec_le (G.meanMatrix_nonneg hQ.1) hs
      (G.chargePerNode_pos hγ hQ) hy0 fun R => ?_
    have := congrFun hy R
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
    exact this.symm.le
  · intro hρ
    exact ⟨_, discountedExpectedCharge_nonneg (fun R p => (hγ R p).le) hQ.1 hρ,
      smul_discountedExpectedCharge γ hQ.1 hρ⟩

/-- **The wall along any approach**: on a skeleton, at a positive charge, along
proper laws `Q_t → Q` and share scales `𝔰_t → 𝔰 > 0` with `𝔰_t` above the radius of `M_{Q_t}`:
the total discounted expected charge leaves every bound exactly when the radius of `M_Q` is `𝔰`;
and then every cluster point `y` of the normalised discounted expected charge is a nonnegative
vector of sum one with `M_Q y = 𝔰·y`, along a subsequence of which the read-offs at share scale
`𝔰_t` tend, at every rule with `y(R) > 0`, to `n_R·Q(p|R)·(Σ_S c_p(S)·y(S)) / (𝔰·y(R))`. -/
theorem discountedExpectedCharge_wall_of_tendsto {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t, G.IsProperLaw (Q t))
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim)) (hs0 : 0 < slim) :
    (Tendsto (fun t => ∑ R, G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop ↔
      (G.meanMatrix Qlim).realRadius = slim) ∧
    ((G.meanMatrix Qlim).realRadius = slim → ∀ y : V → ℝ,
      (MapClusterPt y atTop fun t R => G.discountedExpectedCharge γ (Q t) (s t) R /
        ∑ S, G.discountedExpectedCharge γ (Q t) (s t) S) →
      (∀ R, 0 ≤ y R) ∧ ∑ R, y R = 1 ∧ G.meanMatrix Qlim *ᵥ y = slim • y ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun k R => G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) R /
            ∑ S, G.discountedExpectedCharge γ (Q (φ k)) (s (φ k)) S) atTop (𝓝 y) ∧
          ∀ R, 0 < y R → ∀ p, Tendsto (fun k => G.shareScaleReadOff γ (s (φ k)) (Q (φ k)) R p)
            atTop (𝓝 ((G.n R : ℝ) * Qlim R p * (∑ S, (G.mult R p S : ℝ) * y S) /
              (slim * y R)))) :=
  ⟨tendsto_sum_discountedExpectedCharge_atTop_iff hγ hQ hρ hQl hsl hs0,
    fun hwall _ hy => wallLimit_of_mapClusterPt_discountedExpectedCharge hγ hQ hρ hQl hsl hs0
      hwall hy⟩

end Skeleton

end PricedGrammars

/-! ### The wall, rule by rule -/

open Filter Topology Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The discounted expected charge is positive where the charge per node is**, at a nonnegative
charge, a nonnegative table and a share scale above the radius of the mean matrix. -/
theorem discountedExpectedCharge_pos_of_chargePerNode_pos {γ Q : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hQ : ∀ R p, 0 ≤ Q R p) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s) {R : V} (hd : 0 < G.chargePerNode γ Q R) :
    0 < G.discountedExpectedCharge γ Q s R := by
  have hs0 : 0 < s := (Matrix.realRadius_nonneg _).trans_lt hs
  have h := congrFun (smul_discountedExpectedCharge γ hQ hs) R
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
  have h2 : 0 ≤ (G.meanMatrix Q *ᵥ G.discountedExpectedCharge γ Q s) R :=
    Finset.sum_nonneg fun j _ => mul_nonneg (G.meanMatrix_nonneg hQ R j)
      (discountedExpectedCharge_nonneg hγ hQ hs j)
  exact (pos_iff_pos_of_mul_pos (by rw [h]; exact add_pos_of_pos_of_nonneg hd h2)).1 hs0

/-- **Where the discounted expected charge leaves every bound.** Let `γ ≥ 0`, let nonnegative tables
`Q_t → Q` and share scales `𝔰_t → 𝔰` with `𝔰_t` above the radius of `M_{Q_t}`, and let the charge
per node of `Q` be positive at every rule. At a rule `R` for which the block of `M_Q` on the rules
that `R` reaches through productions of positive `Q` has radius at least `𝔰`, the discounted
expected charge `Γ̄_t(R)` tends to infinity. -/
theorem tendsto_discountedExpectedCharge_atTop_of_reach {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p)
    {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t R p, 0 ≤ Q t R p)
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim))
    (hd : ∀ T, 0 < G.chargePerNode γ Qlim T) {R : V}
    (hR : slim ≤ ((G.meanMatrix Qlim).blockOn
      {T | CountFlow.UsedReaches G (fun T q => 0 < Qlim T q) R T}).realRadius) :
    Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop := by
  classical
  set U : Set V := {T | CountFlow.UsedReaches G (fun T q => 0 < Qlim T q) R T} with hU
  set Γ : ℕ → V → ℝ := fun t => G.discountedExpectedCharge γ (Q t) (s t) with hΓ
  have hΓ0 : ∀ t T, 0 ≤ Γ t T := fun t => discountedExpectedCharge_nonneg hγ (hQ t) (hρ t)
  have hs0 : ∀ t, 0 < s t := fun t => (Matrix.realRadius_nonneg _).trans_lt (hρ t)
  have hslim0 : 0 ≤ slim := ge_of_tendsto' hsl fun t => (hs0 t).le
  have hQe : ∀ T (p : G.Production T), Tendsto (fun t => Q t T p) atTop (𝓝 (Qlim T p)) :=
    fun T p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQl T) p
  have hQl0 : ∀ T p, 0 ≤ Qlim T p := fun T p => ge_of_tendsto' (hQe T p) fun t => hQ t T p
  have hMe : ∀ T S, Tendsto (fun t => G.meanMatrix (Q t) T S) atTop
      (𝓝 (G.meanMatrix Qlim T S)) := fun T S =>
    tendsto_finsetSum _ fun p _ => (hQe T p).mul_const _
  have hde : ∀ T, Tendsto (fun t => G.chargePerNode γ (Q t) T) atTop
      (𝓝 (G.chargePerNode γ Qlim T)) := fun T =>
    tendsto_finsetSum _ fun p _ => (hQe T p).mul_const _
  have heq : ∀ t T, s t * Γ t T = G.chargePerNode γ (Q t) T +
      ∑ S, G.meanMatrix (Q t) T S * Γ t S := fun t T => by
    have h := congrFun (smul_discountedExpectedCharge γ (hQ t) (hρ t)) T
    rwa [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at h
  have hdt0 : ∀ t T, 0 ≤ G.chargePerNode γ (Q t) T := fun t T =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hQ t T p) (hγ T p)
  have hM0 := fun t => G.meanMatrix_nonneg (hQ t)
  by_contra hcon
  -- a subsequence bounded at `R`
  obtain ⟨b, hb⟩ : ∃ b, ∃ᶠ t in atTop, Γ t R ≤ b := by
    rw [tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨b, hb⟩ := hcon
    exact ⟨b, hb.mono fun t ht => ht.le⟩
  obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hb
  have hφt := hφ.tendsto_atTop
  -- it is bounded at every rule reached through positive productions
  have hbdd : ∀ T, T ∈ U → ∃ C, ∀ᶠ k in atTop, Γ (φ k) T ≤ C := by
    intro T hT
    induction hT with
    | refl => exact ⟨b, Eventually.of_forall hφb⟩
    | @step T S _ q hq hm ih =>
      obtain ⟨C, hC⟩ := ih
      set a := G.meanMatrix Qlim T S
      have ha0 : 0 < a := meanMatrix_pos_of_pos_of_mult_ne_zero (hQl0 T) hq hm
      refine ⟨(slim + 1) * C / (a / 2), ?_⟩
      filter_upwards [hC, (hsl.comp hφt).eventually_lt_const (lt_add_one slim),
        ((hMe T S).comp hφt).eventually_const_lt (half_lt_self ha0)] with k h1 h2 h3
      simp only [Function.comp_apply] at h2 h3
      rw [le_div_iff₀ (half_pos ha0)]
      have h4 : G.meanMatrix (Q (φ k)) T S * Γ (φ k) S ≤ s (φ k) * Γ (φ k) T := by
        rw [heq]
        exact le_add_of_nonneg_of_le (hdt0 _ T) (Finset.single_le_sum
          (f := fun S => G.meanMatrix (Q (φ k)) T S * Γ (φ k) S)
          (fun S _ => mul_nonneg (hM0 _ T S) (hΓ0 _ S)) (Finset.mem_univ S))
      calc Γ (φ k) S * (a / 2) ≤ G.meanMatrix (Q (φ k)) T S * Γ (φ k) S := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right h3.le (hΓ0 _ S)
        _ ≤ s (φ k) * Γ (φ k) T := h4
        _ ≤ (slim + 1) * C := mul_le_mul h2.le h1 (hΓ0 _ T) (by linarith)
  choose! C hC using hbdd
  -- a limit point on the reached rules
  set z : ℕ → V → ℝ := fun k T => if T ∈ U then Γ (φ k) T else 0 with hz
  have hbox : ∀ᶠ k in atTop, z k ∈ Set.Icc (0 : V → ℝ) fun T => max (C T) 0 := by
    have : ∀ᶠ k in atTop, ∀ T, T ∈ U → Γ (φ k) T ≤ C T :=
      eventually_all.2 fun T => by
        by_cases hT : T ∈ U
        · filter_upwards [hC T hT] with k hk _ using hk
        · exact Eventually.of_forall fun _ h => absurd h hT
    filter_upwards [this] with k hk
    refine ⟨fun T => ?_, fun T => ?_⟩
    · by_cases hT : T ∈ U
      · simp only [hz, if_pos hT]; exact hΓ0 _ T
      · simp only [hz, if_neg hT]; exact le_rfl
    · by_cases hT : T ∈ U
      · simp only [hz, if_pos hT]; exact (hk T hT).trans (le_max_left _ _)
      · simp only [hz, if_neg hT]; exact le_max_right _ _
  obtain ⟨y, hy, ψ, hψ, hyψ⟩ := (isCompact_Icc (a := (0 : V → ℝ))
    (b := fun T => max (C T) 0)).tendsto_subseq' hbox.frequently
  have hyT : ∀ T, T ∈ U → Tendsto (fun k => Γ (φ (ψ k)) T) atTop (𝓝 (y T)) := fun T hT => by
    have h := tendsto_pi_nhds.1 hyψ T
    simpa only [Function.comp_apply, hz, if_pos hT] using h
  have hφψ := hφt.comp hψ.tendsto_atTop
  -- the limit point is a supersolution on the reached rules
  have hsup : ∀ T, T ∈ U → G.chargePerNode γ Qlim T +
      ∑ S, (G.meanMatrix Qlim).blockOn U T S * y S ≤ slim * y T := by
    intro T hT
    refine le_of_tendsto_of_tendsto' (((hde T).comp hφψ).add (tendsto_finsetSum _
      (f := fun S k => if S ∈ U then G.meanMatrix (Q (φ (ψ k))) T S * Γ (φ (ψ k)) S else 0)
      fun S _ => ?_)) ((hsl.comp hφψ).mul (hyT T hT)) fun k => ?_
    · by_cases hS : S ∈ U
      · simp only [if_pos hS, blockOn_of_mem hT hS]
        exact ((hMe T S).comp hφψ).mul (hyT S hS)
      · have h0 : (G.meanMatrix Qlim).blockOn U T S = 0 := by
          simp only [blockOn, Matrix.of_apply]
          exact if_neg fun h => hS h.2
        simp only [if_neg hS, h0, zero_mul]
        exact tendsto_const_nhds
    · simp only [Function.comp_apply]
      rw [heq]
      refine add_le_add_right (Finset.sum_le_sum fun S _ => ?_) _
      split_ifs with hS
      · exact le_rfl
      · exact mul_nonneg (hM0 _ T S) (hΓ0 _ S)
  have hB0 : ∀ T S, 0 ≤ (G.meanMatrix Qlim).blockOn U T S :=
    blockOn_nonneg (G.meanMatrix_nonneg hQl0) U
  have hRU : R ∈ U := CountFlow.UsedReaches.refl
  have hslim : 0 < slim := by
    refine lt_of_le_of_ne hslim0 fun h0 => ?_
    have h1 := hsup R hRU
    rw [← h0, zero_mul] at h1
    have h2 : 0 ≤ ∑ S, (G.meanMatrix Qlim).blockOn U R S * y S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hB0 R S) (hy.1 S)
    linarith [hd R]
  refine absurd hR (not_le.2 ?_)
  refine Matrix.realRadius_lt_of_add_mulVec_le hB0 hslim
    (d := fun T => if T ∈ U then G.chargePerNode γ Qlim T else slim)
    (z := fun T => if T ∈ U then y T else 1) (fun T => ?_) (fun T => ?_) fun T => ?_
  · split_ifs
    · exact hd T
    · exact hslim
  · split_ifs
    · exact hy.1 T
    · exact zero_le_one
  · by_cases hT : T ∈ U
    · have h : ((G.meanMatrix Qlim).blockOn U).mulVec (fun T => if T ∈ U then y T else 1) T =
          ∑ S, (G.meanMatrix Qlim).blockOn U T S * y S := by
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hS : S ∈ U
        · simp only [if_pos hS]
        · have h0 : (G.meanMatrix Qlim).blockOn U T S = 0 := by
            simp only [blockOn, Matrix.of_apply]
            exact if_neg fun h => hS h.2
          simp only [h0, zero_mul]
      rw [h]
      simp only [if_pos hT]
      exact hsup T hT
    · have h : ((G.meanMatrix Qlim).blockOn U).mulVec (fun T => if T ∈ U then y T else 1) T =
          0 := by
        refine Finset.sum_eq_zero fun S _ => ?_
        have h0 : (G.meanMatrix Qlim).blockOn U T S = 0 := by
          simp only [blockOn, Matrix.of_apply]
          exact if_neg fun h => hT h.1
        simp only [h0, zero_mul]
      rw [h]
      simp only [if_neg hT]
      linarith

/-- **A rule that reaches a block at the wall.** Let `γ ≥ 0`, let nonnegative tables `Q_t → Q` and
share scales `𝔰_t → 𝔰` with `𝔰_t` above the radius of `M_{Q_t}`, and let the charge per node of `Q`
be positive at every rule. If a set `C` of rules, all reached from `R` through productions of
positive `Q`, has a block of `M_Q` of radius at least `𝔰`, then `Γ̄_t(R)` tends to infinity. -/
theorem tendsto_discountedExpectedCharge_of_componentRadius {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t R p, 0 ≤ Q t R p)
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim))
    (hd : ∀ T, 0 < G.chargePerNode γ Qlim T) {R : V} {C : Finset V}
    (hC : ∀ T ∈ C, CountFlow.UsedReaches G (fun T q => 0 < Qlim T q) R T)
    (hR : slim ≤ (G.meanMatrix Qlim).componentRadius C) :
    Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop := by
  classical
  have hQl0 : ∀ T p, 0 ≤ Qlim T p := fun T p =>
    ge_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQl T) p) fun t => hQ t T p
  have hM := G.meanMatrix_nonneg hQl0
  have : Nonempty V := ⟨R⟩
  refine tendsto_discountedExpectedCharge_atTop_of_reach hγ hQ hρ hQl hsl hd (hR.trans ?_)
  rw [componentRadius_eq]
  refine realRadius_mono (blockOn_nonneg hM _) fun T S => ?_
  by_cases h : T ∈ (C : Set V) ∧ S ∈ (C : Set V)
  · rw [blockOn_of_mem h.1 h.2]
    exact (blockOn_of_mem (A := G.meanMatrix Qlim)
      (S := {T | CountFlow.UsedReaches G (fun T q => 0 < Qlim T q) R T}) (hC T h.1)
      (hC S h.2)).ge
  · have h0 : (G.meanMatrix Qlim).blockOn (C : Set V) T S = 0 := by
      simp only [blockOn, Matrix.of_apply]
      exact if_neg h
    rw [h0]
    exact blockOn_nonneg hM _ T S

/-- **Below the wall the discounted expected charge converges.** Let `γ` be a charge, nonnegative
tables `Q_t → Q` and share scales `𝔰_t → 𝔰`. Let `U` be a set of rules that the tables do not leave
from some `t` on (`M_{Q_t}(T, S) = 0` for `T ∈ U`, `S ∉ U`), and let the block of `M_Q` on `U` have
radius below `𝔰`. Then at every rule `R ∈ U` the discounted expected charge `Γ̄_t(R)` converges to
`Γ̄^{γ,𝔰}_Q(R)`, the value at the limit. -/
theorem tendsto_discountedExpectedCharge_of_realRadius_blockOn_lt (γ : G.ProdFun)
    {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t R p, 0 ≤ Q t R p) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim)) {U : Set V}
    (hU : ∀ᶠ t in atTop, ∀ T ∈ U, ∀ S, S ∉ U → G.meanMatrix (Q t) T S = 0)
    (hlt : ((G.meanMatrix Qlim).blockOn U).realRadius < slim) {R : V} (hR : R ∈ U) :
    Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop
      (𝓝 (G.discountedExpectedCharge γ Qlim slim R)) := by
  classical
  set cut : G.ProdFun → G.ProdFun := fun Q T p => if T ∈ U then Q T p else 0 with hcut
  have hQe : ∀ T (p : G.Production T), Tendsto (fun t => Q t T p) atTop (𝓝 (Qlim T p)) :=
    fun T p => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQl T) p
  have hQl0 : ∀ T p, 0 ≤ Qlim T p := fun T p => ge_of_tendsto' (hQe T p) fun t => hQ t T p
  have hcut0 : ∀ {Q : G.ProdFun}, (∀ T p, 0 ≤ Q T p) → ∀ T p, 0 ≤ cut Q T p := fun h T p => by
    simp only [hcut]
    split_ifs
    · exact h T p
    · exact le_rfl
  have hMlim : ∀ T ∈ U, ∀ S, S ∉ U → G.meanMatrix Qlim T S = 0 := fun T hT S hS =>
    tendsto_nhds_unique (tendsto_finsetSum _ fun p _ => (hQe T p).mul_const _)
      (tendsto_const_nhds.congr' (hU.mono fun t ht => (ht T hT S hS).symm))
  -- on `U` the charges are those of the rows cut to `U`
  have hsame : ∀ (Q : G.ProdFun) (s : ℝ), (∀ T ∈ U, ∀ S, S ∉ U → G.meanMatrix Q T S = 0) →
      G.discountedExpectedCharge γ Q s R = G.discountedExpectedCharge γ (cut Q) s R := by
    intro Q s hcl
    simp only [discountedExpectedCharge, Pi.smul_apply, neumannSolve]
    refine congrArg _ (tsum_congr fun k => ?_)
    refine pow_mulVec_eq_of_forall_mem (U := U) (fun T hT S => ?_) (fun T hT S hS => ?_)
      (fun T hT => ?_) k R hR
    · simp only [Matrix.smul_apply, meanMatrix_apply, hcut, if_pos hT]
    · rw [Matrix.smul_apply, hcl T hT S hS, smul_zero]
    · simp only [chargePerNode_apply, hcut, if_pos hT]
  have hblock : G.meanMatrix (cut Qlim) = (G.meanMatrix Qlim).blockOn U := by
    ext T S
    by_cases hT : T ∈ U
    · have h1 : G.meanMatrix (cut Qlim) T S = G.meanMatrix Qlim T S := by
        simp only [meanMatrix_apply, hcut, if_pos hT]
      by_cases hS : S ∈ U
      · rw [h1, blockOn_of_mem hT hS]
      · rw [h1, hMlim T hT S hS]
        simp only [blockOn, Matrix.of_apply]
        exact (if_neg fun h => hS h.2).symm
    · have h0 : (G.meanMatrix Qlim).blockOn U T S = 0 := by
        simp only [blockOn, Matrix.of_apply]
        exact if_neg fun h => hT h.1
      rw [h0]
      simp only [meanMatrix_apply, hcut, if_neg hT, zero_mul, Finset.sum_const_zero]
  have hcutl : Tendsto (fun t => cut (Q t)) atTop (𝓝 (cut Qlim)) :=
    tendsto_pi_nhds.2 fun T => tendsto_pi_nhds.2 fun p => by
      by_cases hT : T ∈ U
      · simp only [hcut, if_pos hT]; exact hQe T p
      · simp only [hcut, if_neg hT]; exact tendsto_const_nhds
  have hρl : (G.meanMatrix (cut Qlim)).realRadius < slim := by rw [hblock]; exact hlt
  have hρe : ∀ᶠ t in atTop, (G.meanMatrix (cut (Q t))).realRadius < s t :=
    ((continuous_realRadius_meanMatrix.tendsto _).comp hcutl).eventually_lt hsl hρl
  rw [hsame Qlim slim hMlim]
  have hform : Tendsto (fun t => (s t • (1 : Matrix V V ℝ) - G.meanMatrix (cut (Q t)))⁻¹ *ᵥ
      G.chargePerNode γ (cut (Q t))) atTop (𝓝 (G.discountedExpectedCharge γ (cut Qlim) slim)) := by
    rw [discountedExpectedCharge_eq_inv_mulVec γ (hcut0 hQl0) hρl]
    have hdet : (slim • (1 : Matrix V V ℝ) - G.meanMatrix (cut Qlim)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1
        (isUnit_smul_one_sub_meanMatrix (hcut0 hQl0) hρl)).ne_zero
    have hA : Tendsto (fun t => s t • (1 : Matrix V V ℝ) - G.meanMatrix (cut (Q t))) atTop
        (𝓝 (slim • (1 : Matrix V V ℝ) - G.meanMatrix (cut Qlim))) :=
      (hsl.smul_const _).sub ((continuous_meanMatrix.tendsto _).comp hcutl)
    have hinv : Tendsto (fun t => (s t • (1 : Matrix V V ℝ) - G.meanMatrix (cut (Q t)))⁻¹) atTop
        (𝓝 (slim • (1 : Matrix V V ℝ) - G.meanMatrix (cut Qlim))⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (((continuous_id.matrix_det.tendsto _).comp hA).inv₀ hdet).smul
        ((continuous_id.matrix_adjugate.tendsto _).comp hA)
    refine tendsto_pi_nhds.2 fun T => tendsto_finsetSum _ fun S _ => ?_
    refine (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv T) S).mul ?_
    exact tendsto_finsetSum _ fun p _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hcutl S) p).mul_const _
  refine (tendsto_pi_nhds.1 hform R).congr' ?_
  filter_upwards [hU, hρe] with t ht ht'
  rw [hsame (Q t) (s t) ht, discountedExpectedCharge_eq_inv_mulVec γ (hcut0 (hQ t)) ht']

/-- **The wall, rule by rule, at a strictly positive limit.** Let `γ` be a positive charge,
nonnegative tables `Q_t → Q` with `Q` strictly positive, and share scales `𝔰_t → 𝔰` with `𝔰_t`
above the radius of `M_{Q_t}`. At a rule `R` let `ρ_R` be the radius of the block of `M_Q` on the
rules reached from `R`. Then `ρ_R ≤ 𝔰`; the discounted expected charge `Γ̄_t(R)` tends to infinity
exactly when `ρ_R = 𝔰`; and when `ρ_R < 𝔰` it converges to the value `Γ̄^{γ,𝔰}_Q(R)` at the
limit. -/
theorem discountedExpectedCharge_wall_dichotomy {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {Q : ℕ → G.ProdFun} {s : ℕ → ℝ} (hQ : ∀ t R p, 0 ≤ Q t R p)
    (hρ : ∀ t, (G.meanMatrix (Q t)).realRadius < s t) {Qlim : G.ProdFun} {slim : ℝ}
    (hQl : Tendsto Q atTop (𝓝 Qlim)) (hsl : Tendsto s atTop (𝓝 slim))
    (hpos : G.IsPositiveLaw Qlim) (R : V) :
    ((G.meanMatrix Qlim).blockOn {T | G.Reach R T}).realRadius ≤ slim ∧
      (Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop atTop ↔
        ((G.meanMatrix Qlim).blockOn {T | G.Reach R T}).realRadius = slim) ∧
      (((G.meanMatrix Qlim).blockOn {T | G.Reach R T}).realRadius < slim →
        Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop
          (𝓝 (G.discountedExpectedCharge γ Qlim slim R))) := by
  have : Nonempty V := ⟨R⟩
  have hQl0 : ∀ T p, 0 ≤ Qlim T p := fun T p => (hpos T p).le
  have hM := G.meanMatrix_nonneg hQl0
  have hle : ((G.meanMatrix Qlim).blockOn {T | G.Reach R T}).realRadius ≤ slim :=
    (realRadius_mono (blockOn_nonneg hM _) (blockOn_le hM _)).trans
      (le_of_tendsto_of_tendsto' ((continuous_realRadius_meanMatrix.tendsto Qlim).comp hQl) hsl
        fun t => (hρ t).le)
  have hd : ∀ T, 0 < G.chargePerNode γ Qlim T := fun T => by
    have : Nonempty (G.Production T) := Fintype.card_pos_iff.1 (G.n_pos T)
    exact Finset.sum_pos (fun p _ => mul_pos (hpos T p) (hγ T p)) Finset.univ_nonempty
  have hset : {T | CountFlow.UsedReaches G (fun T q => 0 < Qlim T q) R T} = {T | G.Reach R T} :=
    Set.ext fun T => ⟨fun h => h.mono fun _ _ _ => trivial, fun h => h.mono fun T q _ => hpos T q⟩
  have hconv : ((G.meanMatrix Qlim).blockOn {T | G.Reach R T}).realRadius < slim →
      Tendsto (fun t => G.discountedExpectedCharge γ (Q t) (s t) R) atTop
        (𝓝 (G.discountedExpectedCharge γ Qlim slim R)) := fun hlt =>
    tendsto_discountedExpectedCharge_of_realRadius_blockOn_lt γ hQ hQl hsl
      (U := {T | G.Reach R T}) (Eventually.of_forall fun t T hT S hS => by
        rw [meanMatrix_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hm : G.mult T p S = 0
        · rw [hm, Nat.cast_zero, mul_zero]
        · exact absurd (G.reach_of_reach_of_mult_ne_zero hT p hm) hS) hlt
        CountFlow.UsedReaches.refl
  refine ⟨hle, ⟨fun h => ?_, fun h => ?_⟩, hconv⟩
  · by_contra hne
    exact not_tendsto_nhds_of_tendsto_atTop h _ (hconv (lt_of_le_of_ne hle hne))
  · refine tendsto_discountedExpectedCharge_atTop_of_reach (fun R p => (hγ R p).le) hQ hρ hQl hsl
      hd ?_
    rw [hset, h]

end Skeleton

end PricedGrammars
