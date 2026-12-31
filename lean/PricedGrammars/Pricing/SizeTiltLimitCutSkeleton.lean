/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.SizeTiltLimitExistence
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.Census.DressedCensusRadius
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.LinearWallLimits
import PricedGrammars.Pricing.ShareBox

/-!
# The limit at the wall of the size tilt's share vectors, on either arm, at radius at most one

The size tilt of `Q` is formed on the grammar `G`; the shares are read on the priced skeleton
`G.cutIf cut` (the read-off of the cut arm). This module proves that the read-off has a limit at the
wall for both values of the flag, the cut arm of `Skeleton.exists_tendsto_chartInv_sizeTiltRows`.

## Main definitions

* `Skeleton.withMult` — the skeleton with other multiplicities.

## Main results

* `Skeleton.isSubcriticalLaw_withMult` — on the skeleton with fewer references, a subcritical law
  stays subcritical.
* `Skeleton.chartInv_withMult_sizeTiltRows_bounded` — the read-off lies in `[0, n_R]` below the
  wall.
* `Skeleton.continuousOn_chartInv_withMult_sizeTiltRows` — it is continuous below the wall.
* `Skeleton.exists_polynomial_relation_chartInv_withMult_sizeTiltRows` — it satisfies a nonzero
  bivariate polynomial relation below the wall.
* `Skeleton.exists_tendsto_chartInv_withMult_sizeTiltRows` — the limit exists, on every skeleton
  with fewer references.
* `Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows` — the limit exists on `G.cutIf cut`, at
  every value of the flag.
* `Skeleton.exists_isClosedShare_tendsto_chartInv_cutIf_sizeTiltRows` — as the parameter rises to
  one the share vectors converge at every rule, and their limit is a closed share vector.

## Modeling decisions

* The size tilt is that of `G` (its size transforms count the nodes of `G`); only the mean matrix
  and the expected charges of the read-off use the multiplicities of `G.cutIf cut`, here any
  multiplicities `m ≤ G.mult` through `withMult`.
* At `cut = false` the statement is that of `exists_tendsto_chartInv_sizeTiltRows`
  (`Skeleton.cutIf_false`).

## Scope

Strictly positive proper rows with `ρ(M_Q) ≤ 1` on a finite productive skeleton, a positive charge.

## Tags

size tilt, share vector, wall, cut skeleton
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The skeleton with other multiplicities**: the productions, counts and costs of `G`, the
references replaced by `m`. The cut skeleton `G.cutIf cut` has the references of
`G.withMult (G.cutIf cut).mult`; at `cut = true` its surcharge is `0` in place of that of `G`. -/
def withMult (G : Skeleton V) (m : ∀ R, G.Production R → V → ℕ) : Skeleton V :=
  { G with mult := m }

/-- **Fewer references keep a law subcritical**: if `m ≤ G.mult` pointwise, a nonnegative
subcritical law of `G` is subcritical on `G.withMult m`. -/
theorem isSubcriticalLaw_withMult (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S) {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (hsub : G.IsSubcriticalLaw Q) :
    (G.withMult m).IsSubcriticalLaw Q := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isSubcriticalLaw_of_isEmpty (G.withMult m) Q
  obtain ⟨w, hw, hlt⟩ := (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt
    (G.meanMatrix_nonneg hQ)).1 hsub
  refine (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt
    ((G.withMult m).meanMatrix_nonneg hQ)).2 ⟨w, hw, fun i => lt_of_le_of_lt ?_ (hlt i)⟩
  simp only [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j).le
  simp only [Skeleton.meanMatrix, Matrix.of_apply]
  exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hm i q j)
    (hQ i q)

/-- **The tilt of a safe law is safe on the skeleton with fewer references.** Here `G` is
productive, `Q` is proper and strictly positive, and `0 < x` is below the wall of `Q`. -/
theorem sizeTiltRows_safe_withMult (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S) (hprod : G.Productive)
    {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q) {x : ℝ} (hx0 : 0 < x)
    (hx : ENNReal.ofReal x < G.tiltWall Q) (hQ : G.IsProperLaw Q) :
    (G.withMult m).IsProperLaw (G.sizeTiltRows Q x) ∧
      (G.withMult m).IsPositiveLaw (G.sizeTiltRows Q x) ∧
      (G.withMult m).IsSubcriticalLaw (G.sizeTiltRows Q x) := by
  obtain ⟨h1, h2, h3⟩ := sizeTiltRows_safe_of_lt_tiltWall hprod hpos hx0 hx hQ
  exact ⟨h1, h2, isSubcriticalLaw_withMult m hm h1.1 h3⟩

/-- **The read-off shares on the cut arm are bounded**: in `[0, n_R]` below the wall. Here `G` is
productive, `γ` a positive charge, `Q` proper and strictly positive, `x > 0`, and the multiplicities
`m` are at most those of `G`. -/
theorem chartInv_withMult_sizeTiltRows_bounded (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S) (hprod : G.Productive)
    {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) {x : ℝ}
    (hx0 : 0 < x) (hx : ENNReal.ofReal x < G.tiltWall Q) (R : V) (p : G.Production R) :
    0 ≤ (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p ∧
      (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p ≤ G.n R := by
  obtain ⟨h1, h2, h3⟩ := sizeTiltRows_safe_withMult m hm hprod hpos hx0 hx hQ
  have hsv := ChargedChartBijection.isShareVector_chartInv (G := G.withMult m) hγ h1 h2 h3
  refine ⟨(hsv.1 R p).le, ?_⟩
  have := Finset.single_le_sum
    (f := fun q => (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R q)
    (fun q _ => (hsv.1 R q).le) (Finset.mem_univ p)
  have h := hsv.2 R
  exact this.trans h.le

/-- **Continuity of the cut-arm read-off** in the size parameter below the wall. Here `G` is
productive, `γ` is a positive charge, `Q` is proper and strictly positive and the counts `m` of the
cut arm are at most the reference counts of `G`. -/
theorem continuousOn_chartInv_withMult_sizeTiltRows (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S) (hprod : G.Productive)
    {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (R : V) (p : G.Production R) :
    ContinuousOn (fun x => (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p) (belowWall G Q) := by
  intro x0 hx0
  obtain ⟨hP0, hPos0, hS0⟩ := sizeTiltRows_safe_withMult m hm hprod hpos hx0.1 hx0.2 hQ
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx0.2
  have h01 : x0 < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.1.le).1 hr1
  have hZ : ∀ S, ContinuousAt (fun x => (BranchingGap.sizeTransform G Q x S).toReal) x0 :=
    fun S => continuousAt_sizeTransform_toReal Q S hx0.1 h01
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S)))
  have hZne : ∀ S, (BranchingGap.sizeTransform G Q x0 S).toReal ≠ 0 := fun S =>
    (ENNReal.toReal_pos (BranchingGap.sizeTransform_pos hprod hpos hx0.1 S).ne'
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hx0.2 (iInf_le _ S)))).ne'
  have hrow : ∀ S (q : G.Production S), ContinuousAt (fun x => G.sizeTiltRows Q x S q) x0 := by
    intro S q
    simp only [sizeTiltRows_apply]
    refine ContinuousAt.div (ContinuousAt.mul (continuousAt_const.mul continuousAt_id)
      (tendsto_finsetProd _ fun T _ => (hZ T).pow _)) (hZ S) (hZne S)
  have hrowT : ∀ S (q : G.Production S),
      Tendsto (fun x => G.sizeTiltRows Q x S q) (𝓝[belowWall G Q] x0)
        (𝓝 (G.sizeTiltRows Q x0 S q)) := fun S q => (hrow S q).tendsto.mono_left nhdsWithin_le_nhds
  have hMT : Tendsto (fun x => (G.withMult m).meanMatrix (G.sizeTiltRows Q x))
      (𝓝[belowWall G Q] x0) (𝓝 ((G.withMult m).meanMatrix (G.sizeTiltRows Q x0))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Skeleton.meanMatrix, Matrix.of_apply]
    exact tendsto_finsetSum _ fun q _ => (hrowT i q).mul_const _
  have hdT : Tendsto (fun x => (G.withMult m).chargePerNode γ (G.sizeTiltRows Q x))
      (𝓝[belowWall G Q] x0) (𝓝 ((G.withMult m).chargePerNode γ (G.sizeTiltRows Q x0))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    exact tendsto_finsetSum _ fun q _ => (hrowT i q).mul_const _
  have hsum0 := Matrix.summable_pow_apply_of_spectralRadius_lt_one hS0
  have hres := Matrix.tendsto_inv_one_sub (Matrix.isUnit_one_sub_of_summable_pow_entry hsum0) hMT
  have hET : ∀ S, Tendsto (fun x => (G.withMult m).expectedCharge γ (G.sizeTiltRows Q x) S)
      (𝓝[belowWall G Q] x0) (𝓝 ((G.withMult m).expectedCharge γ (G.sizeTiltRows Q x0) S)) := by
    intro S
    have h1 : Tendsto (fun x => ((1 - (G.withMult m).meanMatrix (G.sizeTiltRows Q x))⁻¹ *ᵥ
        (G.withMult m).chargePerNode γ (G.sizeTiltRows Q x)) S) (𝓝[belowWall G Q] x0)
        (𝓝 (((1 - (G.withMult m).meanMatrix (G.sizeTiltRows Q x0))⁻¹ *ᵥ
          (G.withMult m).chargePerNode γ (G.sizeTiltRows Q x0)) S)) := by
      simp only [Matrix.mulVec_apply_eq_sum]
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hres S) j)).mul (tendsto_pi_nhds.1 hdT j)
    rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum0] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨-, -, hSx⟩ := sizeTiltRows_safe_withMult m hm hprod hpos hx.1 hx.2 hQ
    rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one hSx)]
    rfl
  have hEne : (G.withMult m).expectedCharge γ (G.sizeTiltRows Q x0) R ≠ 0 :=
    (ChargedChartBijection.expectedCharge_pos (G := G.withMult m) hγ hP0 hS0 R).ne'
  have hnum : Tendsto (fun x => (G.n R : ℝ) * G.sizeTiltRows Q x R p *
      (G.withMult m).prodChargeAtExpected γ (G.sizeTiltRows Q x) R p) (𝓝[belowWall G Q] x0)
      (𝓝 ((G.n R : ℝ) * G.sizeTiltRows Q x0 R p *
        (G.withMult m).prodChargeAtExpected γ (G.sizeTiltRows Q x0) R p)) := by
    refine (tendsto_const_nhds.mul (hrowT R p)).mul ?_
    exact tendsto_const_nhds.add (tendsto_finsetSum _ fun S _ => tendsto_const_nhds.mul (hET S))
  exact hnum.div (hET R) hEne

open RealAlgebraicFunction in
/-- **A nonzero polynomial relation** `P(x, sp_x(p)) = 0` for the read-off shares `sp_x` of the size
tilt, on all of `(0, x*)`, by analyticity and algebraic dependence. Here `G` is productive, `γ` is a
positive charge, and `Q` is proper and strictly positive. The size tilt is that of `G`, and the
shares are read on `G.withMult m`, the skeleton `G` with multiplicities `m` at most its own. -/
theorem exists_polynomial_relation_chartInv_withMult_sizeTiltRows (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S)
    (hprod : G.Productive) {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (R : V) (p : G.Production R) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧
      ∀ x ∈ belowWall G Q,
        TiltLimit.rel P x ((G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p) = 0 := by
  classical
  set I := belowWall G Q
  set z : V → ℝ → ℝ := fun S x => (BranchingGap.sizeTransform G Q x S).toReal with hzdef
  rcases I.eq_empty_or_nonempty with hI0 | ⟨x₀, hx₀⟩
  · exact ⟨1, one_ne_zero, fun x hx => by rw [hI0] at hx; exact hx.elim⟩
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hpos R p).le
  have hfin : ∀ x ∈ I, ∀ S, BranchingGap.sizeTransform G Q x S ≠ ⊤ := fun x hx S =>
    sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hx.2 (iInf_le _ S))
  have hZpos : ∀ x ∈ I, ∀ S, 0 < z S x := fun x hx S =>
    ENNReal.toReal_pos (BranchingGap.sizeTransform_pos hprod hpos hx.1 S).ne' (hfin x hx S)
  have hz : ∀ S, AnalyticOnNhd ℝ (z S) I := fun S x hx => by
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx.2
    have h01 : x < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1.le).1 hr1
    exact analyticAt_sizeTransform_toReal Q S hx.1 h01
      (sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S)))
  set F : V → MvPolynomial V ℝ[X] := fun R => MvPolynomial.X R - ∑ p : G.Production R,
    MvPolynomial.C (Polynomial.C (Q R p) * Polynomial.X) * ∏ S, MvPolynomial.X S ^ G.mult R p S
  have hF : ∀ R, ∀ x ∈ I, evalAt z x (F R) = 0 := fun R x hx => by
    simp only [F, map_sub, map_sum, map_mul, map_prod, map_pow, evalAt_X, evalAt_C,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [sub_eq_zero]
    exact toReal_sizeTransform_eq_sum hQ0 hx.1.le (hfin x hx R)
  have hJ : ∃ x₀ ∈ I, (Matrix.of fun i j => evalAt z x₀ (MvPolynomial.pderiv j (F i))).det ≠ 0 := by
    refine ⟨x₀, hx₀, ?_⟩
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hx₀.2
    have h01 : x₀ < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx₀.1.le).1 hr1
    have hfinr : ∀ S, BranchingGap.sizeTransform G Q r S ≠ ⊤ := fun S =>
      sizeTransform_ne_top_of_lt_sizeWall (lt_of_lt_of_le hr2 (iInf_le _ S))
    have : Nonempty V := ⟨R⟩
    have hY : G.tiltStar Q x₀ = fun S => z S x₀ := funext fun S =>
      tiltStar_eq_toReal_sizeTransform hQ0 hx₀.1.le (hfin x₀ hx₀) S
    have hrad : (G.tiltJacobian Q x₀ (fun S => z S x₀)).realRadius < 1 := by
      rw [← hY]
      exact (Matrix.realRadius_lt_one_iff _).2
        (spectralRadius_tiltJacobian_tiltStar_lt_one hprod hpos hx₀.1 h01 hfinr)
    have hmat : (Matrix.of fun i j => evalAt z x₀ (MvPolynomial.pderiv j (F i))) =
        1 - G.tiltJacobian Q x₀ (fun S => z S x₀) := by
      ext i j
      simp only [Matrix.of_apply, F, map_sub, MvPolynomial.pderiv_X, map_sum, Matrix.sub_apply,
        Matrix.one_apply, Pi.single_apply]
      congr 1
      · by_cases h : i = j <;> simp [h]
      · simp only [tiltJacobian, Matrix.of_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [MvPolynomial.pderiv_C_mul, map_mul, evalAt_C, evalAt_pderiv_prod_X_pow,
          ← Finset.mul_prod_erase Finset.univ (fun T => z T x₀ ^ G.mult i p T)
          (Finset.mem_univ j)]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rcases Nat.eq_zero_or_pos (G.mult i p j) with h0 | h0
        · simp [h0]
        · rw [eq_div_iff (hZpos x₀ hx₀ j).ne']
          obtain ⟨k, hk⟩ : ∃ k, G.mult i p j = k + 1 := ⟨_, (Nat.sub_add_cancel h0).symm⟩
          rw [hk, Nat.add_sub_cancel]
          push_cast
          ring
    rw [hmat]
    exact (Matrix.isUnit_det_one_sub_of_realRadius_lt_one hrad).ne_zero
  have hsafe := fun x (hx : x ∈ I) => sizeTiltRows_safe_withMult m hm hprod hpos hx.1 hx.2 hQ
  have hq : ∀ S (q : G.Production S), IsRatFn I z fun x => G.sizeTiltRows Q x S q := fun S q =>
    ((((IsRatFn.const (Q S q)).mul IsRatFn.param).mul (IsRatFn.prod Finset.univ fun T _ =>
      (IsRatFn.coord T).pow (G.mult S q T))).div (IsRatFn.coord S)
      fun x hx => (hZpos x hx S).ne').congr fun _ _ => rfl
  have hA : ∀ i j, IsRatFn I z fun x => (1 - (G.withMult m).meanMatrix (G.sizeTiltRows Q x)) i j :=
    fun i j => ((IsRatFn.const ((1 : Matrix V V ℝ) i j)).sub (IsRatFn.sum Finset.univ
      fun q _ => (hq i q).mul (IsRatFn.const ((G.withMult m).mult i q j : ℝ)))).congr fun _ _ => rfl
  have hdet : ∀ x ∈ I, (1 - (G.withMult m).meanMatrix (G.sizeTiltRows Q x)).det ≠ 0 := fun x hx =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_one_sub_of_summable_pow_entry
      (Matrix.summable_pow_apply_of_spectralRadius_lt_one (hsafe x hx).2.2))).ne_zero
  have hd : ∀ S, IsRatFn I z
      fun x => (G.withMult m).chargePerNode γ (G.sizeTiltRows Q x) S := fun S =>
    (IsRatFn.sum Finset.univ fun q _ => (hq S q).mul (IsRatFn.const (γ S q))).congr
      fun _ _ => rfl
  have hE : ∀ S, IsRatFn I z
      fun x => (G.withMult m).expectedCharge γ (G.sizeTiltRows Q x) S := fun S =>
    (IsRatFn.sum Finset.univ fun j _ => (IsRatFn.inv_apply hA hdet S j).mul (hd j)).congr
      fun x hx => by
        unfold Skeleton.expectedCharge
        rw [← Matrix.inv_one_sub_mulVec_eq_neumannSolve
          (Matrix.summable_pow_apply_of_spectralRadius_lt_one (hsafe x hx).2.2)]
        rfl
  have hm : IsRatFn I z fun x => (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p :=
    ((((IsRatFn.const (G.n R : ℝ)).mul (hq R p)).mul ((IsRatFn.const (γ R p)).add
      (IsRatFn.sum Finset.univ fun S _ =>
        (IsRatFn.const ((G.withMult m).mult R p S : ℝ)).mul (hE S)))).div
      (hE R) fun x hx => (ChargedChartBijection.expectedCharge_pos (G := G.withMult m) hγ
        (hsafe x hx).1
        (hsafe x hx).2.2 R).ne').congr fun _ _ => rfl
  obtain ⟨P, hP0, hP⟩ := exists_rel_of_isRatFn (isPreconnected_belowWall Q) hz F hF hJ hm
  exact ⟨P, hP0, fun x hx => by rw [TiltLimit.rel_eq_eval_map]; exact hP x hx⟩

/-- **The size-tilt limit: the share vectors of the size tilt converge at the wall.** On a finite
productive skeleton, at proper strictly positive rows `Q` that finish (`ρ(M_Q) ≤ 1`), and a
positive charge `γ`, the read-off share `(G.withMult m).chartInv γ (sizeTiltRows Q x) R p`, for
any multiplicities `m ≤ G.mult`, has a limit as `x` tends to the wall `x* = tiltWall Q` from
below, and as `x → ∞` when `x* = ∞`.  No hypothesis on the critical components. -/
theorem exists_tendsto_chartInv_withMult_sizeTiltRows (m : ∀ R, G.Production R → V → ℕ)
    (hm : ∀ R (p : G.Production R) S, m R p S ≤ G.mult R p S) (hprod : G.Productive)
    {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w) (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => (G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) := by
  have hcont := continuousOn_chartInv_withMult_sizeTiltRows m hm hprod hγ hQ hpos R p
  obtain ⟨P, hP0, hP⟩ :=
    exists_polynomial_relation_chartInv_withMult_sizeTiltRows m hm hprod hγ hQ hpos R p
  have hwall1 : (1 : ENNReal) ≤ G.tiltWall Q := one_le_tiltWall hprod hQ hpos hρ
  have hB : ∀ x ∈ belowWall G Q,
      |(G.withMult m).chartInv γ (G.sizeTiltRows Q x) R p| ≤ G.n R := fun x hx => by
    obtain ⟨h0, h1⟩ := chartInv_withMult_sizeTiltRows_bounded m hm hprod hγ hQ hpos hx.1 hx.2 R p
    rw [abs_of_nonneg h0]; exact h1
  refine ⟨fun w hw => ?_, fun hw => ?_⟩
  · have hw1 : 1 ≤ w := by
      have := hw ▸ hwall1
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff'] at this
      rcases this with h | h
      · exact h
      · norm_num at h
    have hset : belowWall G Q = Set.Ioo 0 w := by
      ext x
      simp only [belowWall, hw, Set.mem_ofPred_eq, Set.mem_Ioo]
      refine and_congr_right fun hx0 => ?_
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx0.le]
    rw [hset] at hcont hB hP
    exact TiltLimit.exists_tendsto_nhdsLT_of_polynomial_relation (by linarith) hcont (B := G.n R)
      hB hP0 hP
  · have hset : belowWall G Q = Set.Ioi 0 := by
      ext x
      simp only [belowWall, hw, Set.mem_ofPred_eq, Set.mem_Ioi]
      exact and_iff_left_of_imp fun _ => ENNReal.ofReal_lt_top
    rw [hset] at hcont hB hP
    exact TiltLimit.exists_tendsto_atTop_of_polynomial_relation hcont (B := G.n R) hB hP0 hP

/-- **The cut arm: the read-off shares of the size tilt converge at the wall**, at either value of
the flag. The size tilt is that of `G`; the shares are read on `G.cutIf cut`. Here `G` is
productive, `γ` a positive charge and `Q` proper and strictly positive, with mean matrix of radius
at most one. -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows (cut : Bool) (hprod : G.Productive)
    {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.tiltWall Q = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] w)
        (𝓝 L)) ∧
    (G.tiltWall Q = ⊤ →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) atTop (𝓝 L)) :=
  exists_tendsto_chartInv_withMult_sizeTiltRows (G := G) (G.cutIf cut).mult
    (fun _ p S => cutIf_mult_le G cut p S) hprod hγ hQ hpos hρ R p

/-- **As the parameter rises to one the share vectors of the size tilts converge to a closed share
vector**, on either arm: at a proper, strictly positive law of spectral radius at most one on a
productive skeleton, at a positive charge, whatever the number and the arrangement of the critical
components. At a law of radius one this is the approach to the wall. -/
theorem exists_isClosedShare_tendsto_chartInv_cutIf_sizeTiltRows (cut : Bool)
    (hprod : G.Productive) {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    ∃ mbar : G.ProdFun, G.IsClosedShare mbar ∧
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x)) (𝓝[<] 1) (𝓝 mbar) := by
  have hwall := one_le_tiltWall hprod hQ hpos hρ
  have hbelow : Set.Ioo (0 : ℝ) 1 ⊆ belowWall G Q := fun x hx =>
    ⟨hx.1, (ENNReal.ofReal_lt_one.2 hx.2).trans_le hwall⟩
  have hlim : ∀ R (p : G.Production R), ∃ L,
      Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1) (𝓝 L) := by
    intro R p
    rcases hwall.eq_or_lt with h1 | h1
    · exact (exists_tendsto_chartInv_cutIf_sizeTiltRows cut hprod hγ hQ hpos hρ R p).1 1
        (by rw [← h1, ENNReal.ofReal_one])
    · exact ⟨_, (continuousOn_chartInv_withMult_sizeTiltRows (G := G) (G.cutIf cut).mult
        (fun _ p S => cutIf_mult_le G cut p S) hprod hγ hQ hpos R p 1
        ⟨one_pos, by rwa [ENNReal.ofReal_one]⟩).mono_left (nhdsWithin_le_of_mem
          (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) hbelow))⟩
  choose L hL using hlim
  have hT : Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x)) (𝓝[<] 1) (𝓝 L) :=
    tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => hL R p
  refine ⟨L, G.isClosed_setOf_isClosedShare.mem_of_tendsto hT ?_, hT⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  obtain ⟨h1, h2, h3⟩ := sizeTiltRows_safe_withMult (G := G) (G.cutIf cut).mult
    (fun _ p S => cutIf_mult_le G cut p S) hprod hpos hx.1 (hbelow hx).2 hQ
  exact (ChargedChartBijection.isShareVector_chartInv (G := G.cutIf cut) hγ h1 h2 h3).isClosedShare

end Skeleton

end PricedGrammars

end
