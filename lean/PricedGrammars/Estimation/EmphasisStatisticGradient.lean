/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChargeReadoutRecharge
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
import PricedGrammars.Estimation.CountShareDifferentiability
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Solver.EmphasisSensitivity

/-!
# The gradient of a statistic's mean vector, and of the derivation entropy, in the emphasis

Fix a positive charge `γ` and a share vector `m` on a productive skeleton. An emphasis
`h` re-charges the skeleton by `γ̃ = γ·e^h` (the `Recharge.rechargedCharge`), and the rows
are the chart `P = χ_{γ̃}(m)` with `Γ̄` the from-zero solve of `m` at `γ̃`. For a real (signed)
per-production statistic `y` that does not depend on `h`, its mean vector is the expected
charge `φ^y = Γ̄^y_P` of the rows `P` at the charge `y`. This file differentiates
`h ↦ φ^y(s)` along the coordinate direction of a production `p` of a rule `R`:

`∂φ^y(s)/∂h_p = −v_s(R)·P(p|R)·y_φ(p)·γ̃(p)/Γ̄(p) + Σ_S g_s(S)·∂Γ̄(S)/∂h_p`,

with `v_s` the tree-law visitation from `s`, `Γ̄(·)` the solved charges through the productions,
`y_φ(p) = y(p) + Σ_S c_p(S)·φ^y(S)` the conditional mean of the statistic, and
`g_s(S) = v_s(S)·φ^y(S)/Γ̄(S) − Σ_{R'} v_s(R') Σ_{q∈R'} P(q|R')·y_φ(q)·c_q(S)/Γ̄(q)`. It then shows
that the entropy of the derivation law has the same gradient as the mean vector of the surprisal
`y = −ln P` frozen at the current emphasis: the variation of the surprisal itself contributes
nothing, since every row sums to one.

## Main results

* `EmphasisGradient.differentiableAt_expectedCharge_emphasisChart` — the mean vector of every
  signed statistic is differentiable in the emphasis.
* `EmphasisGradient.expectedCharge_eq_sum_smul_prodBasis` — at a subcritical law the expected
  charge of a statistic is the combination of the expected charges of the
  coordinate directions.
* `EmphasisGradient.fderiv_expectedCharge_emphasisChart_apply_eq` — the affine identity
  `φ^y = d^y + M·φ^y` differentiated along an emphasis direction.
* `EmphasisGradient.fderiv_expectedCharge_emphasisChart_prodBasis` — the gradient formula above.
* `EmphasisGradient.fderiv_derivationEntropy_emphasisChart` — the gradient of the derivation
  entropy is the gradient of the mean vector of the frozen surprisal.
* `EmphasisGradient.cutIf_fderiv_expectedCharge_emphasisChart`,
  `EmphasisGradient.cutIf_fderiv_derivationEntropy_emphasisChart` — the two statements on
  either arm of an admissible grammar.

## Modeling decisions

* **Differentiation through the fixed point.** The formula is obtained by differentiating the affine
  identity of the expected charge along the coordinate line and the pricing identity
  through the differential of the chart in the emphasis, then contracting with the tree-law
  visitation, which solves `v_s = 𝟙_s + Mᵀ·v_s`.
* **Signed statistics.** The analyticity of the expected charge is at a positive charge
  slot; a signed statistic is the difference of two positive ones, and the expected
  charge is linear in the charge slot at a subcritical law.
* **The entropy as an expected charge.** At a proper subcritical law the entropy of the
  derivation law is the expected charge of the surprisal of its own rows; the surprisal
  is split into its frozen value and a remainder vanishing at the current emphasis, whose
  contribution is the expected charge of a statistic centred on every rule, hence zero.
* **Pricing coordinates.** The rows are the pricing output of the re-charged skeleton at fixed
  shares; no probability row is formed or edited.

## Scope

First derivatives only, at a positive charge and a share vector on a productive skeleton,
and on either arm of an admissible grammar. The derivative of the solve in the emphasis is
left as Mathlib's derivative; its closed form is the `fderiv_emphasisSolve_prodBasis`.

## Tags

emphasis, gradient, statistic, expected charge, derivation entropy, tree-law visitation
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace EmphasisGradient

open Skeleton Recharge

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Skeleton V}

/-! ### Differentiability and linearity of the expected charge -/

/-- **The mean vector of every signed statistic is differentiable in the emphasis.** On a productive
skeleton, at a positive charge `γ` and a share vector `m`, the expected
charge `h ↦ Γ̄^y_{P(h)}` of a statistic `y` of either sign at the rows `P(h) = χ_{γ·e^h}(m)` is
differentiable at every emphasis. -/
theorem differentiableAt_expectedCharge_emphasisChart (hG : H.Productive)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) (y h : H.ProdFun) :
    DifferentiableAt ℝ
      (fun h' : H.ProdFun => H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h := by
  have hmem : ∀ h' : H.ProdFun, H.IsProperLaw (H.chart (rechargedCharge γ h') m) ∧
      H.IsPositiveLaw (H.chart (rechargedCharge γ h') m) ∧
        H.IsSubcriticalLaw (H.chart (rechargedCharge γ h') m) := fun h' =>
    ChargedChartBijection.chart_mem hG (rechargedCharge_pos hγ h') hm
  have hpos : ∀ c : H.ProdFun, H.IsPositiveCharge c → DifferentiableAt ℝ
      (fun h' : H.ProdFun => H.expectedCharge c (H.chart (rechargedCharge γ h') m)) h := by
    intro c hc
    have hdoor :=
        ChargedSolveAnalytic.analyticAt_expectedCharge hc (hmem h).2.1 (hmem h).2.2
    exact hdoor.differentiableAt.comp h
      (EmphasisSensitivity.differentiableAt_emphasisChart hG hγ hm.1 h)
  set c : H.ProdFun := fun R p => |y R p| + 1 with hcdef
  have hc : H.IsPositiveCharge c := fun R p => by
    have := abs_nonneg (y R p)
    simp only [hcdef]
    linarith
  have hyc : H.IsPositiveCharge (fun R p => y R p + c R p) := fun R p => by
    have := neg_abs_le (y R p)
    simp only [hcdef]
    linarith
  have hsplit : (fun h' : H.ProdFun => H.expectedCharge y (H.chart (rechargedCharge γ h') m)) =
      fun h' => (1 : ℝ) • H.expectedCharge (fun R p => y R p + c R p)
          (H.chart (rechargedCharge γ h') m) +
        (-1 : ℝ) • H.expectedCharge c (H.chart (rechargedCharge γ h') m) := by
    funext h'
    rw [← expectedCharge_linear H (hmem h').2.2 (fun R p => y R p + c R p) c 1 (-1)]
    congr 1
    funext R p
    ring
  rw [hsplit]
  exact ((hpos _ hyc).const_smul (1 : ℝ)).add ((hpos _ hc).const_smul (-1 : ℝ))

/-- **The expected charge is the combination of the expected charges of the
coordinate directions**: at a subcritical law `Q`, `Γ̄^y_Q = Σ_a y(a)·Γ̄^{e_a}_Q`, with `e_a` the
coordinate direction of the production `a`. -/
theorem expectedCharge_eq_sum_smul_prodBasis [DecidableEq (Σ R : V, H.Production R)] {Q :
    H.ProdFun}
    (hQ : H.IsSubcriticalLaw Q) (y : H.ProdFun) :
    H.expectedCharge y Q = ∑ a : Σ R : V, H.Production R,
        y a.1 a.2 • H.expectedCharge (H.prodBasis a) Q := by
  let L : H.ProdFun →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun z => H.expectedCharge z Q
      map_add' := fun z z' => by
        have h := expectedCharge_linear H hQ z z' 1 1
        simp only [one_mul, one_smul] at h
        exact h
      map_smul' := fun a z => by
        have h := expectedCharge_linear H hQ z z a 0
        simp only [zero_mul, add_zero, zero_smul] at h
        exact h }
  have hy : y = ∑ a : Σ R : V, H.Production R, y a.1 a.2 • H.prodBasis a :=
    sigmaCurry_eq_sum_prodBasis (Sigma.uncurry y)
  change L y = ∑ a : Σ R : V, H.Production R, y a.1 a.2 • L (H.prodBasis a)
  conv_lhs => rw [hy]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul L _ _

/-! ### The differentiated affine identity -/

/-- **The affine identity differentiated along an emphasis direction**: with `dφ` the derivative of
the mean vector `φ^y` along `dh` and `dP` that of the rows, `dφ(T) = Σ_q dP(q|T)·y_φ(q) + Σ_q
P(q|T)·Σ_S c_q(S)·dφ(S)`. Here `H` is productive, `γ` a positive charge and `m` a share vector. -/
theorem fderiv_expectedCharge_emphasisChart_apply_eq (hG : H.Productive)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) (y h dh : H.ProdFun)
    (T : V) :
    fderiv ℝ (fun h' : H.ProdFun =>
        H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h dh T =
      ∑ q : H.Production T,
          fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h dh T q *
            H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T q +
        ∑ q : H.Production T, H.chart (rechargedCharge γ h) m T q *
          ∑ S, (H.mult T q S : ℝ) *
            fderiv ℝ (fun h' : H.ProdFun =>
                H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h
              dh S := by
  have hφ := differentiableAt_expectedCharge_emphasisChart hG hγ hm y h
  have hΦ := EmphasisSensitivity.differentiableAt_emphasisChart hG hγ hm.1 h
  have hL := hasDerivAt_line_apply hφ dh T
  have hid : (fun t : ℝ => H.expectedCharge y (H.chart (rechargedCharge γ (h + t • dh)) m) T) =
      fun t : ℝ => ∑ q : H.Production T, H.chart (rechargedCharge γ (h + t • dh)) m T q *
        (y T q + ∑ S, (H.mult T q S : ℝ) *
          H.expectedCharge y (H.chart (rechargedCharge γ (h + t • dh)) m) S) := by
    funext t
    have hsub := (ChargedChartBijection.chart_mem hG
      (rechargedCharge_pos hγ (h + t • dh)) hm).2.2
    exact (ChargedChartBijection.sum_mul_prodChargeAtExpected hsub y T).symm
  rw [hid] at hL
  have hline : ∀ q : H.Production T, HasDerivAt
      (fun t : ℝ => H.chart (rechargedCharge γ (h + t • dh)) m T q)
      (fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h dh T q) 0 :=
    fun q => hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_logitLine hΦ.hasFDerivAt dh) T) q
  have hR := HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
    (hline q).fun_mul
      ((HasDerivAt.fun_sum (u := Finset.univ) fun S _ =>
        (hasDerivAt_line_apply hφ dh S).const_mul (H.mult T q S : ℝ)).const_add (y T q))
  simp only [zero_smul, add_zero] at hR
  rw [hL.unique hR, ← Finset.sum_add_distrib]
  rfl

/-! ### The gradient formula -/

/-- **The gradient of a statistic's mean vector in the emphasis.** On a productive skeleton,
at a positive charge `γ`, a share vector `m` and an emphasis `h`, with `γ̃ = γ·e^h`, `P` the
rows, `Γ̄` the solve, `Γ̄(·)` the solved charges through the productions, `v_s` the mean
tree-law visitation from `s`, `φ^y` the mean vector of a signed statistic `y` and `y_φ` its
conditional mean, all at `(γ̃, m)`, and `dΓ̄` the derivative of the solve along the coordinate
direction of a production `p` of `R`:
`∂φ^y(s)/∂h_p = −v_s(R)·P(p|R)·y_φ(p)·γ̃(p)/Γ̄(p) + Σ_S g_s(S)·dΓ̄(S)` with
`g_s(S) = v_s(S)·φ^y(S)/Γ̄(S) − Σ_{R'} v_s(R') Σ_{q∈R'} P(q|R')·y_φ(q)·c_q(S)/Γ̄(q)`. -/
theorem fderiv_expectedCharge_emphasisChart_prodBasis [DecidableEq (Σ R : V, H.Production R)]
    (hG : H.Productive) {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (hm : H.IsShareVector m) (y h : H.ProdFun) (s R : V) (p : H.Production R) :
    fderiv ℝ (fun h' : H.ProdFun => H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h
        (H.prodBasis ⟨R, p⟩) s =
      -(H.meanTreeLawVisitation (rechargedCharge γ h) m s R * H.chart (rechargedCharge γ h) m R p *
          H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) R p *
          rechargedCharge γ h R p /
          H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ
              h) m) R p) +
        ∑ S : V,
          (H.meanTreeLawVisitation (rechargedCharge γ h) m s S *
              H.expectedCharge y (H.chart (rechargedCharge γ h) m) S /
              H.chargedLfp (rechargedCharge γ h) m S -
            ∑ R' : V, H.meanTreeLawVisitation (rechargedCharge γ h) m s R' *
              ∑ q : H.Production R', H.chart (rechargedCharge γ h) m R' q *
                H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ
                    h) m)) R' q *
                (H.mult R' q S : ℝ) /
                H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ
                    h) m) R' q) *
          fderiv ℝ (fun h' : H.ProdFun => H.chargedLfp (rechargedCharge γ h') m) h
            (H.prodBasis ⟨R, p⟩) S := by
  have hγt : H.IsPositiveCharge (rechargedCharge γ h) := rechargedCharge_pos hγ h
  have hmem := ChargedChartBijection.chart_mem hG hγt hm
  have hsub := hmem.2.2
  have hWfix : H.IsNonnegFixedPoint (rechargedCharge γ h) m
      (H.chargedLfp (rechargedCharge γ h) m) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγt hm.1 hG
  have hWpos : ∀ T, 0 < H.chargedLfp (rechargedCharge γ h) m T :=
    UnnormalizedSharePricing.nonnegFixedPoint_pos hγt hm.1 hWfix
  have hwpos : ∀ T (q : H.Production T), 0 <
      H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ
          h) m) T q :=
    fun _ q => ChargedSolveDynamics.prodCharge_pos hγt hWfix.1 q
  -- the mean vector is the rows averaged against the conditional mean
  have hφsum : ∀ T, H.expectedCharge y (H.chart (rechargedCharge γ h) m) T =
      ∑ q : H.Production T, H.chart (rechargedCharge γ h) m T q *
        H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T q :=
    fun T => (ChargedChartBijection.sum_mul_prodChargeAtExpected hsub y T).symm
  -- the differentiated affine identity, as an affine system for the derivative
  set e := H.prodBasis ⟨R, p⟩ with he
  set b : V → ℝ := fun T => ∑ q : H.Production T,
    fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h e T q *
      H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T
          q with hbdef
  have hx : (fun T => fderiv ℝ
      (fun h' : H.ProdFun => H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h e T) =
      b + H.meanMat (rechargedCharge γ h) m (H.chargedLfp (rechargedCharge γ h) m) *ᵥ
        (fun T => fderiv ℝ
          (fun h' : H.ProdFun =>
              H.expectedCharge y (H.chart (rechargedCharge γ h') m)) h e T) := by
    funext T
    rw [fderiv_expectedCharge_emphasisChart_apply_eq hG hγ hm y h e T]
    simp only [Pi.add_apply, hbdef, mulVec, dotProduct, meanMat_apply, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => ?_
    rw [← chart_eq]
    ring
  -- the tree-law visitation solves the transposed system
  have hvis : H.meanTreeLawVisitation (rechargedCharge γ h) m s = Pi.single s 1 +
      (H.meanMat (rechargedCharge γ h) m (H.chargedLfp (rechargedCharge γ h) m))ᵀ *ᵥ
        H.meanTreeLawVisitation (rechargedCharge γ h) m s := by
    have hsum : ∀ i j : V, Summable fun k =>
        ((H.meanMat (rechargedCharge γ h) m (H.chargedLfp (rechargedCharge γ h) m))ᵀ ^
            k) i j := by
      intro i j
      simp only [← transpose_pow, transpose_apply]
      exact Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub j i
    rw [meanTreeLawVisitation_eq]
    exact Matrix.neumannSolve_eq hsum _
  have hkey := apply_eq_dotProduct_of_affine s hx hvis
  -- the source, from the differential of the chart in the emphasis
  set dW : V → ℝ := fderiv ℝ (fun h' : H.ProdFun =>
      H.chargedLfp (rechargedCharge γ h') m) h e
    with hdW
  set c : ℝ := H.chart (rechargedCharge γ h) m R p *
      H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) R p *
      rechargedCharge γ h R p /
      H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ h) m) R
          p with hcdef
  set b₁ : V → ℝ := fun T => H.expectedCharge y (H.chart (rechargedCharge γ h) m) T * dW T /
    H.chargedLfp (rechargedCharge γ h) m T with hb₁
  set b₃ : V → ℝ := fun T => ∑ q : H.Production T, H.chart (rechargedCharge γ h) m T q *
      H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T q *
      (∑ S, (H.mult T q S : ℝ) * dW S) /
      H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ h) m)
          T q with hb₃
  have hb : b = b₁ - Pi.single R c - b₃ := by
    funext T
    have hterm : ∀ q : H.Production T,
        fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h e T q *
            H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T q =
          H.chart (rechargedCharge γ h) m T q *
              H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ
                  h) m)) T q *
              (dW T / H.chargedLfp (rechargedCharge γ h) m T) -
            H.chart (rechargedCharge γ h) m T q *
              H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ
                  h) m)) T q *
              rechargedCharge γ h T q /
              H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge
                  γ h) m) T q *
              e T q -
            H.chart (rechargedCharge γ h) m T q *
              H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ
                  h) m)) T q *
              (∑ S, (H.mult T q S : ℝ) * dW S) /
              H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ
                  h) m) T q := by
      intro q
      rw [EmphasisSensitivity.fderiv_emphasisChart_apply hG hγ hm.1 h e T q]
      ring
    simp only [hbdef, Pi.sub_apply, hb₁, hb₃]
    rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← hφsum T, sum_mul_prodBasis H (fun T' q =>
        H.chart (rechargedCharge γ h) m T' q *
          H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) T' q *
          rechargedCharge γ h T' q /
          H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ h) m)
              T' q) R p T]
    ring
  rw [hkey, hb, dotProduct_sub, dotProduct_sub, dotProduct_single]
  have hB₁ : H.meanTreeLawVisitation (rechargedCharge γ h) m s ⬝ᵥ b₁ =
      ∑ S : V, H.meanTreeLawVisitation (rechargedCharge γ h) m s S *
        H.expectedCharge y (H.chart (rechargedCharge γ h) m) S /
        H.chargedLfp (rechargedCharge γ h) m S * dW S := by
    simp only [dotProduct, hb₁]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hB₃ : H.meanTreeLawVisitation (rechargedCharge γ h) m s ⬝ᵥ b₃ =
      ∑ S : V, (∑ R' : V, H.meanTreeLawVisitation (rechargedCharge γ h) m s R' *
        ∑ q : H.Production R', H.chart (rechargedCharge γ h) m R' q *
          H.prodChargeFun y (H.expectedCharge y (H.chart (rechargedCharge γ h) m)) R' q *
          (H.mult R' q S : ℝ) /
          H.prodChargeFun (rechargedCharge γ h) (H.chargedLfp (rechargedCharge γ
              h) m) R' q) *
        dW S := by
    simp only [dotProduct, hb₃, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hB₁, hB₃, hcdef]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-! ### The derivation entropy -/

/-- **The gradient of the derivation entropy in the emphasis is that of the frozen surprisal.** On
a productive skeleton, at a positive charge `γ`, a share vector `m` and an emphasis
`h`, with `y = −ln P` the surprisal of the rows `P = χ_{γ·e^h}(m)` frozen at `h`: the derivative
of the entropy `h' ↦ H_{P(h')}(s)` of the derivation law is the derivative of the mean vector
`h' ↦ φ^y_{P(h')}(s)` of the frozen statistic — the variation of the surprisal contributes
nothing, the rows summing to one. -/
theorem fderiv_derivationEntropy_emphasisChart (hG : H.Productive)
    {γ m : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hm : H.IsShareVector m) (h : H.ProdFun)
    (s : V) {y : H.ProdFun}
    (hy : ∀ (R : V) (q : H.Production R), y R q = -Real.log (H.chart (rechargedCharge γ h) m R q)) :
    fderiv ℝ (fun h' : H.ProdFun => H.derivationEntropy (H.chart (rechargedCharge γ h') m) s) h =
      fderiv ℝ (fun h' : H.ProdFun =>
          H.expectedCharge y (H.chart (rechargedCharge γ h') m) s) h := by
  classical
  have hmem : ∀ h' : H.ProdFun, H.IsProperLaw (H.chart (rechargedCharge γ h') m) ∧
      H.IsPositiveLaw (H.chart (rechargedCharge γ h') m) ∧
        H.IsSubcriticalLaw (H.chart (rechargedCharge γ h') m) := fun h' =>
    ChargedChartBijection.chart_mem hG (rechargedCharge_pos hγ h') hm
  have hΦ := EmphasisSensitivity.differentiableAt_emphasisChart hG hγ hm.1 h
  -- the remainder of the surprisal, vanishing at `h`
  set z : H.ProdFun → H.ProdFun := fun h' R q =>
    -Real.log (H.chart (rechargedCharge γ h') m R q) - y R q with hzdef
  -- the expected charges of the coordinate directions, read at `s`
  set D : (Σ R : V, H.Production R) → H.ProdFun → ℝ := fun a h' =>
    H.expectedCharge (H.prodBasis a) (H.chart (rechargedCharge γ h') m) s with hDdef
  have hsplit : (fun h' : H.ProdFun =>
      H.derivationEntropy (H.chart (rechargedCharge γ h') m) s) =
      fun h' => H.expectedCharge y (H.chart (rechargedCharge γ h') m) s +
        ∑ a : Σ R : V, H.Production R, z h' a.1 a.2 * D a h' := by
    funext h'
    rw [derivationEntropy_eq_expectedCharge_neg_log (hmem h').1 (hmem h').2.2]
    have hlin := expectedCharge_linear H (hmem h').2.2 y (z h') 1 1
    have hzy : (fun R p => (1 : ℝ) * y R p + 1 * z h' R p) =
        fun R p => -Real.log (H.chart (rechargedCharge γ h') m R p) := by
      funext R p
      simp only [hzdef]
      ring
    rw [hzy] at hlin
    rw [hlin, expectedCharge_eq_sum_smul_prodBasis (hmem h').2.2 (z h')]
    simp only [one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hDdef]
  -- each summand differentiates to `D a h • dz_a`, since `z h = 0`
  have hcoord : ∀ a : Σ R : V, H.Production R, HasFDerivAt
      (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m a.1 a.2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H.Production a.1 => ℝ) a.2).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => H.Production T → ℝ) a.1).comp
          (fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h))) h := fun a =>
    hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hΦ.hasFDerivAt a.1) a.2
  have hz : ∀ a : Σ R : V, H.Production R, HasFDerivAt (fun h' => z h' a.1 a.2)
      (-((H.chart (rechargedCharge γ h) m a.1 a.2)⁻¹ •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H.Production a.1 => ℝ) a.2).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => H.Production T → ℝ) a.1).comp
            (fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h))))) h := by
    intro a
    have hlog := (hcoord a).log ((hmem h).2.1 a.1 a.2).ne'
    exact hlog.neg.sub_const _
  have hz0 : ∀ a : Σ R : V, H.Production R, z h a.1 a.2 = 0 := fun a => by
    simp only [hzdef, hy a.1 a.2, sub_self]
  have hD : ∀ a : Σ R : V, H.Production R, DifferentiableAt ℝ (D a) h := fun a =>
    differentiableAt_pi.1
      (differentiableAt_expectedCharge_emphasisChart hG hγ hm (H.prodBasis a) h) s
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (hz a).mul (hD a).hasFDerivAt
  simp only [hz0, zero_smul, zero_add] at hsum
  -- the contribution of the remainder is the expected charge of a centred statistic
  have hzero : ∑ a ∈ Finset.univ, D a h • -((H.chart (rechargedCharge γ h) m a.1 a.2)⁻¹ •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H.Production a.1 => ℝ) a.2).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun T => H.Production T → ℝ) a.1).comp
          (fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h)))) = 0 := by
    ext dh
    set dP := fderiv ℝ (fun h' : H.ProdFun => H.chart (rechargedCharge γ h') m) h dh with hdP
    set u : H.ProdFun := fun R q => -((H.chart (rechargedCharge γ h) m R q)⁻¹ * dP R q)
      with hudef
    have hrow : ∀ R, ∑ q : H.Production R, dP R q = 0 := by
      have hev : ∀ᶠ h' in nhds h, ∀ R,
          ∑ q : H.Production R, H.chart (rechargedCharge γ h') m R q = (fun _ => (1 : ℝ)) R :=
        Filter.Eventually.of_forall fun h' R => (hmem h').1.2 R
      exact fun R => sum_fderiv_apply_eq_zero hΦ hev dh R
    have hcharge : H.chargePerNode u (H.chart (rechargedCharge γ h) m) = 0 := by
      funext R
      rw [chargePerNode_apply, Pi.zero_apply, ← neg_eq_zero, ← hrow R, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq := ((hmem h).2.1 R q).ne'
      simp only [hudef]
      field_simp
    have h0 := congrFun (expectedCharge_eq_zero_of_chargePerNode_eq_zero (hmem h).2.2 hcharge) s
    rw [expectedCharge_eq_sum_smul_prodBasis (hmem h).2.2 u] at h0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, _root_.neg_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      _root_.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hudef, hDdef]
    ring
  rw [hzero] at hsum
  have hA : HasFDerivAt (fun h' => H.expectedCharge y (H.chart (rechargedCharge γ h') m) s)
      (fderiv ℝ (fun h' => H.expectedCharge y (H.chart (rechargedCharge γ h') m) s) h) h :=
    (differentiableAt_pi.1
      (differentiableAt_expectedCharge_emphasisChart hG hγ hm y h) s).hasFDerivAt
  have hfin : HasFDerivAt (fun h' => H.expectedCharge y (H.chart (rechargedCharge γ h') m) s +
      ∑ a : Σ R : V, H.Production R, z h' a.1 a.2 * D a h')
      (fderiv ℝ (fun h' => H.expectedCharge y (H.chart (rechargedCharge γ h') m) s) h + 0) h :=
    hA.add hsum
  rw [hsplit, hfin.fderiv, add_zero]

/-! ### The admissible grammar, on either arm -/

/-- **The gradient of a statistic's mean vector in the emphasis at an admissible grammar**, on
either arm (the priced skeleton `G.cutIf cut`): for every signed statistic `y` and every production
`p` of a rule `R`, `∂φ^y(s)/∂h_p = −v_s(R)·P(p|R)·y_φ(p)·γ̃(p)/Γ̄(p) + Σ_S g_s(S)·∂Γ̄(S)/∂h_p`,
every object as in `fderiv_expectedCharge_emphasisChart_prodBasis`, read on the priced skeleton at
`(γ·e^h, m)`. Here `m` is a share vector. -/
theorem cutIf_fderiv_expectedCharge_emphasisChart {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (h m : G.ProdFun)
    (hm : G.IsShareVector m) :
    ∀ (y : G.ProdFun) (R : V) (p : G.Production R),
      fderiv ℝ (fun h' => (G.cutIf cut).expectedCharge y
          ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m)) h
          ((G.cutIf cut).prodBasis ⟨R, p⟩) s =
        -((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R *
            (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R p *
            (G.cutIf cut).prodChargeFun y ((G.cutIf cut).expectedCharge y
              ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R p *
            Recharge.rechargedCharge γ h R p /
            (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
              ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m) R p) +
        ∑ S : V,
          ((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s S *
              (G.cutIf cut).expectedCharge y
                ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m) S /
              (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m S -
            ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R' *
              ∑ q : G.Production R', (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m
                  R' q *
                (G.cutIf cut).prodChargeFun y ((G.cutIf
                    cut).expectedCharge y
                  ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R' q *
                ((G.cutIf cut).mult R' q S : ℝ) /
                (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                  ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                      h) m) R' q) *
          fderiv ℝ (fun h' =>
              (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h') m)
            h ((G.cutIf cut).prodBasis ⟨R, p⟩) S :=
  fun y R p => fderiv_expectedCharge_emphasisChart_prodBasis
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos hm y h s R p

/-- **The gradient of the derivation entropy in the emphasis at an admissible grammar**, on either
arm: for the surprisal `y = −ln P` of the current rows (frozen at `h`), the derivative of the
entropy of the derivation law of the priced skeleton from `s` along the coordinate direction of a
production `p` of `R` is the right-hand side of the statistic gradient
(`cutIf_fderiv_expectedCharge_emphasisChart`) at `y`. Here `m` is a share vector, and the current
rows are the chart of the priced skeleton at `(γ·e^h, m)`. -/
theorem cutIf_fderiv_derivationEntropy_emphasisChart {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (h m : G.ProdFun)
    (hm : G.IsShareVector m) :
    ∀ y : G.ProdFun, (∀ (R' : V) (q : G.Production R'),
        y R' q = -Real.log ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R' q)) →
      ∀ (R : V) (p : G.Production R),
        fderiv ℝ (fun h' => (G.cutIf cut).derivationEntropy
            ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m) s) h
            ((G.cutIf cut).prodBasis ⟨R, p⟩) =
          -((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s R *
              (G.cutIf cut).chart (Recharge.rechargedCharge γ h) m R p *
              (G.cutIf cut).prodChargeFun y ((G.cutIf cut).expectedCharge y
                ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R p *
              Recharge.rechargedCharge γ h R p /
              (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                    h) m) R p) +
          ∑ S : V,
            ((G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s S *
                (G.cutIf cut).expectedCharge y
                  ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m) S /
                (G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ h) m S -
              ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation (Recharge.rechargedCharge γ h) m s
                  R' *
                ∑ q : G.Production R', (G.cutIf cut).chart (Recharge.rechargedCharge γ h)
                    m
                    R' q *
                  (G.cutIf cut).prodChargeFun y ((G.cutIf
                      cut).expectedCharge y
                    ((G.cutIf cut).chart (Recharge.rechargedCharge γ h) m)) R' q *
                  ((G.cutIf cut).mult R' q S : ℝ) /
                  (G.cutIf cut).prodChargeFun (Recharge.rechargedCharge γ h)
                    ((G.cutIf cut).chargedLfp (Recharge.rechargedCharge γ
                        h) m) R' q) *
            fderiv ℝ (fun h' => (G.cutIf cut).chargedLfp
                (Recharge.rechargedCharge γ h') m) h
              ((G.cutIf cut).prodBasis ⟨R, p⟩) S := by
  intro y hy R p
  have hG := G.cutIf_productive cut hadm.productive
  have hdoor := differentiableAt_expectedCharge_emphasisChart hG hadm.charge_pos hm y h
  have hent := fderiv_derivationEntropy_emphasisChart hG hadm.charge_pos hm h s hy
  have hL : fderiv ℝ (fun h' => (G.cutIf cut).expectedCharge y
      ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m) s) h
      ((G.cutIf cut).prodBasis ⟨R, p⟩) =
      fderiv ℝ (fun h' => (G.cutIf cut).expectedCharge y
        ((G.cutIf cut).chart (Recharge.rechargedCharge γ h') m)) h
        ((G.cutIf cut).prodBasis ⟨R, p⟩) s := by
    rw [fderiv_apply hdoor s]
    rfl
  rw [hent, hL]
  exact cutIf_fderiv_expectedCharge_emphasisChart hadm cut h m hm y R p

end EmphasisGradient

end PricedGrammars
