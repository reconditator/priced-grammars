/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Moments.Covariance
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Classical.Probability.ContractionChebyshev
import PricedGrammars.Classical.Probability.GeomFilter
import PricedGrammars.Estimation.GaugeFixedIteration

/-!
# The linearised tuning iteration under evaluation noise

If each evaluation of the solved charges carried a centred error of covariance `Σ/n`, the linearised
second-order iteration about logits of full rank would settle at the noise scale
`r_n = √(tr Σ/(n·σ_J²))`: at every round where the noiseless contraction has reached `r_n`, the
iterate exceeds `K·r_n` with probability at most `ε`, for a `K` that depends neither on the sample
size `n` nor on the round. This is a statement about a hypothetical noisy evaluation of the solved
charges.

## Main results

* `Skeleton.cutIf_noisyIterate_boundedInProbability` — the `O_p(r_n)` bound on a
  skeleton at any charge, on either arm.

## Modeling decisions

* **Only second moments.** The bound uses the square integrability, the zero means and the
  diagonal of the covariance of the errors; independence across rounds is not needed.
* **Pathwise, then Chebyshev.** The round bound of the linearised iteration is unrolled pathwise
  through `Real.geomFilter`, and the Chebyshev step `MeasureTheory.measure_norm_ge_mul_le`
  is
  applied to the filtered noise.

## Scope

The noise is external to the iteration (as in `noisyIterate`); nothing here draws from an
iterate, and nothing is claimed without full column rank on the gauge quotient.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The linearised iterates settle at the noise scale.** On a skeleton at any charge, on either
arm, about logits `ηtrue` where the residual Jacobian has full column rank on the gauge quotient
with least gain `σ_J > 0`: drive the linearised iteration (damping `μ ≥ 0`, gain `α ∈ (0, 1]`,
gauge-fixed start `δ₀`) by square-integrable centred errors `ξ n t` whose covariance is `Σ/n`, for a
matrix `Σ` of positive trace. Then for every tolerance `ε > 0` there is a constant `K > 0` such that
at every sample size `n` and every round `t` at which the noiseless contraction `ϱ_c^t·‖δ₀‖`, with
`ϱ_c = 1 − α·σ_J²/(σ_J² + μ)`, has reached the noise scale `r_n = √(tr Σ/(n·σ_J²))`, the probability
that `‖δ_t‖ ≥ K·r_n` is at most `ε`. -/
theorem cutIf_noisyIterate_boundedInProbability (G : Skeleton V)
    (γ : G.ProdFun) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (ηtrue : G.ProdFun)
    (hrank : (G.cutIf cut).IsQuotientFullRank γ ηtrue)
    (hσ : 0 < (G.cutIf cut).quotientMinGain γ ηtrue) (μ α : ℝ) (hμ : 0 ≤ μ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (δ₀ : G.ProdFun) (hδ₀ : G.IsGaugeFixed δ₀)
    (Sig : Matrix V V ℝ) (hSig : 0 < Sig.trace)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → ℕ → Ω → V → ℝ)
    (hmem : ∀ n t R, MemLp (fun ω => ξ n t ω R) 2 P)
    (hmean : ∀ n t R, ∫ ω, ξ n t ω R ∂P = 0)
    (hcov : ∀ n t R S, covariance (fun ω => ξ n t ω R) (fun ω => ξ n t ω S) P = Sig R S / n) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ n t : ℕ, 0 < n →
      (1 - α * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2 /
          ((G.cutIf cut).quotientMinGain γ ηtrue ^ 2 + μ)) ^ t *
          ‖WithLp.toLp 2 (Sigma.uncurry δ₀)‖ ≤
        Real.sqrt (Sig.trace / (n * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2)) →
      P {ω | K * Real.sqrt (Sig.trace / (n * (G.cutIf cut).quotientMinGain γ ηtrue ^ 2)) ≤
          ‖WithLp.toLp 2 (Sigma.uncurry
            ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun t => ξ n t ω) t))‖} ≤
        ENNReal.ofReal ε := by
  set σ := (G.cutIf cut).quotientMinGain γ ηtrue with hσdef
  set sg := sInf ((G.cutIf cut).quotientGainSet
      ((G.cutIf cut).residualJacobian γ ηtrue)) with hsgdef
  have hs : 0 < sg := Real.sqrt_pos.mp hσ
  have hσsq : σ ^ 2 = sg := Real.sq_sqrt hs.le
  have hσs : Real.sqrt sg = σ := rfl
  set c := 1 - α * sg / (sg + μ) with hcdef
  have hsμ : 0 < sg + μ := by linarith
  have hfrac : sg / (sg + μ) ≤ 1 := (div_le_one hsμ).mpr (by linarith)
  have hfrac0 : 0 < sg / (sg + μ) := div_pos hs hsμ
  have hc0 : 0 ≤ c := by
    have : α * sg / (sg + μ) ≤ 1 := by
      rw [mul_div_assoc]
      nlinarith
    linarith
  have hc1 : c < 1 := by
    have : 0 < α * sg / (sg + μ) := by rw [mul_div_assoc]; positivity
    linarith
  have h1c : 0 < 1 - c := by linarith
  set C := α ^ 2 / (1 - c) ^ 2 with hCdef
  have hC : 0 < C := by positivity
  intro ε hε
  set K' := Real.sqrt (C / ε) with hK'def
  have hK' : 0 < K' := Real.sqrt_pos.mpr (div_pos hC hε)
  refine ⟨1 + K', by linarith, fun n t hn hcontr => ?_⟩
  rw [hσsq] at hcontr ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < Sig.trace / (n * sg) := div_pos hSig (mul_pos hn' hs)
  set r := Real.sqrt (Sig.trace / (n * sg)) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = Sig.trace / (n * sg) := Real.sq_sqrt hpos.le
  set β := α / Real.sqrt sg with hβ
  have hβ2 : β ^ 2 = α ^ 2 / sg := by rw [hβ, div_pow, Real.sq_sqrt hs.le]
  -- the Euclidean length of an error and its square
  have hbsq : ∀ k ω, ‖WithLp.toLp 2 (ξ n k ω)‖ ^ 2 = ∑ R, ξ n k ω R * ξ n k ω R :=
    fun k ω => EuclideanSpace.norm_toLp_sq (ξ n k ω)
  have hbeq : ∀ k ω, ‖WithLp.toLp 2 (ξ n k ω)‖ = Real.sqrt (∑ R, ξ n k ω R * ξ n k ω R) := by
    intro k ω
    rw [← hbsq, Real.sqrt_sq (norm_nonneg _)]
  have hbmeas : ∀ k, AEStronglyMeasurable (fun ω => β * ‖WithLp.toLp 2 (ξ n k ω)‖) P := by
    intro k
    simp_rw [hbeq]
    refine AEStronglyMeasurable.const_mul ?_ β
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    exact Finset.aestronglyMeasurable_fun_sum _ fun R _ =>
      (hmem n k R).aestronglyMeasurable.mul (hmem n k R).aestronglyMeasurable
  -- the filtered noise
  set Y : Ω → ℝ := fun ω => Real.geomFilter c (fun k => β * ‖WithLp.toLp 2 (ξ n k ω)‖) t with hYdef
  set q : ℕ → Ω → ℝ := fun k ω => β ^ 2 / (1 - c) * ∑ R, ξ n k ω R * ξ n k ω R with hqdef
  have hqint : ∀ k, Integrable (q k) P := fun k =>
    (integrable_finsetSum _ fun R _ => (show Integrable (fun ω => ξ n k ω R * ξ n k ω R) P from
      (hmem n k R).integrable_mul (hmem n k R))).const_mul _
  -- pathwise bound
  have hpath : ∀ ω, ‖WithLp.toLp 2 (Sigma.uncurry
      ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun t => ξ n t ω) t))‖ ≤
      c ^ t * ‖WithLp.toLp 2 (Sigma.uncurry δ₀)‖ + Y ω := by
    intro ω
    have h := Real.le_pow_mul_add_geomFilter (c := c)
      (a := fun k => ‖WithLp.toLp 2 (Sigma.uncurry
        ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun t => ξ n t ω) k))‖)
      (u := fun k => β * ‖WithLp.toLp 2 (ξ n k ω)‖) hc0
      (fun k => (noisyIterate_bound (H := G.cutIf cut) γ ηtrue hrank hs hμ hα0 hα1
        hδ₀ (fun t => ξ n t ω) k).2) t
    exact h
  -- the event is inside a tail event of the filtered noise
  have hsub : {ω | (1 + K') * r ≤ ‖WithLp.toLp 2 (Sigma.uncurry
      ((G.cutIf cut).noisyIterate γ ηtrue μ α δ₀ (fun t => ξ n t ω) t))‖} ⊆
      {ω | ENNReal.ofReal (K' * r) ≤ ‖Y ω‖ₑ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := hpath ω
    have hY : K' * r ≤ Y ω := by linarith
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hY.trans (le_abs_self _))
  refine (measure_mono hsub).trans ?_
  -- second moment of the filtered noise
  have hYsq : ∀ ω, Y ω ^ 2 ≤ Real.geomFilter c (fun k => q k ω) t := by
    intro ω
    refine (Real.sq_geomFilter_le hc0 hc1 t).trans (Real.geomFilter_mono hc0 (fun k => le_of_eq ?_)
        t)
    simp only [hqdef]
    rw [mul_pow, hbsq]
    ring
  have hQint : Integrable (fun ω => Real.geomFilter c (fun k => q k ω) t) P :=
    Real.integrable_geomFilter hqint t
  have hq_int : ∀ k, ∫ ω, q k ω ∂P = β ^ 2 / (1 - c) * (Sig.trace / n) := by
    intro k
    simp only [hqdef]
    rw [integral_const_mul, integral_finsetSum _ fun R _ =>
      (show Integrable (fun ω => ξ n k ω R * ξ n k ω R) P from
        (hmem n k R).integrable_mul (hmem n k R))]
    congr 1
    have hRR : ∀ R, ∫ ω, ξ n k ω R * ξ n k ω R ∂P = Sig R R / n := by
      intro R
      have h := hcov n k R R
      simp only [covariance, hmean, sub_zero] at h
      exact h
    simp_rw [hRR]
    rw [← Finset.sum_div]
    rfl
  have hB : 0 ≤ β ^ 2 / (1 - c) * (Sig.trace / n) :=
    mul_nonneg (div_nonneg (sq_nonneg _) h1c.le) (div_nonneg hSig.le hn'.le)
  have hEQ : ∫ ω, Real.geomFilter c (fun k => q k ω) t ∂P ≤ C * r ^ 2 := by
    rw [Real.integral_geomFilter hqint t]
    simp_rw [hq_int]
    refine (Real.geomFilter_const_le hc0 hc1 hB t).trans (le_of_eq ?_)
    rw [hβ2, hr2, hCdef]
    field_simp
  have hsq : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * r ^ 2) := by
    calc ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Real.geomFilter c (fun k => q k ω) t) ∂P := by
          refine lintegral_mono fun ω => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
            sq_abs]
          exact ENNReal.ofReal_le_ofReal (hYsq ω)
      _ = ENNReal.ofReal (∫ ω, Real.geomFilter c (fun k => q k ω) t ∂P) := by
          refine (ofReal_integral_eq_lintegral_ofReal hQint ?_).symm
          refine Filter.Eventually.of_forall fun ω => ?_
          refine Real.geomFilter_nonneg hc0 (fun k => ?_) t
          exact mul_nonneg (div_nonneg (sq_nonneg _) h1c.le)
            (Finset.sum_nonneg fun R _ => mul_self_nonneg _)
      _ ≤ ENNReal.ofReal (C * r ^ 2) := ENNReal.ofReal_le_ofReal hEQ
  have hmeasY : AEStronglyMeasurable Y P := Real.aestronglyMeasurable_geomFilter hbmeas t
  refine (MeasureTheory.measure_norm_ge_mul_le P hmeasY hK' hr hsq).trans (le_of_eq ?_)
  congr 1
  rw [hK'def, Real.sq_sqrt (div_pos hC hε).le]
  field_simp

end Skeleton

end PricedGrammars
