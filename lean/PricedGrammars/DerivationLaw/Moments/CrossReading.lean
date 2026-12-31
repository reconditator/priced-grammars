/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
import PricedGrammars.Pricing.ChargeRescale

/-!
# Reading one law in a second accounting: the work distribution and the agreement residual

Let `Q` be a row assignment (in use, the output of a priced grammar at some charge) and `B` a
charge on the same skeleton. Read at the charge `B`, the law `Q` has an expected `B`-charge
`Γ̄^B_Q = Σ_k M_Q^k·d^B_Q`, production charges at it
`Γ̄^B_Q(p) = B(p) + Σ_S c_p(S)·Γ̄^B_Q(S)`
and the shares the chart reads off at `B`, `m_p = n_R·Q(p|R)·Γ̄^B_Q(p)/Γ̄^B_Q(R)` — the
`expectedCharge B Q`, `prodChargeAtExpected B Q` and `chartInv B Q`. This file names what is
read from them: the work
distribution `m|_R/n_R` of a rule (entry `m_p/n_R` at `p`) (the fraction of the rule's expected
`B`-charge that flows through `p`), the agreement residual `res_R = ln n_R − H(m|_R/n_R)` of a rule,
and its visit-weighted total `res_s = Σ_R v^Q_s(R)·res_R` from a start.

## Main definitions

* `Skeleton.workShare` — the work distribution `m_p/n_R` with `m = chartInv B Q`.
* `Skeleton.agreementResidual` — `res_R = ln n_R − H(m|_R/n_R)`, `H` the Shannon
  entropy of a row `DerivationLaw.ruleEntropy`.
* `Skeleton.agreementResidualFrom` — `res_s = Σ_R v^Q_s(R)·res_R`, `v^Q_s` the sibling
  `treeLawVisitation`.

## Main results

Definitional lemmas (`workShare_apply`, `agreementResidual_eq`, `agreementResidualFrom_eq`),
and:

* `CrossAgreement.workShare_const_mul`, `CrossAgreement.agreementResidual_const_mul`,
  `CrossAgreement.agreementResidualFrom_const_mul` — rescaling the charge `B` by a nonzero
  constant leaves the work distribution and both agreement residuals unchanged.

## Modeling decisions

* **Measurement only.** Every object takes the law `Q` and the charge `B` as production
  functions and returns numbers; the shares the chart reads off are measured, never installed, and
no law is formed
  or edited.
* **Reuse.** The cross expected charges and the cross shares are the law's expected
  charges at the charge `B` and the shares the chart reads off from them: `expectedCharge B Q`
  (`Γ̄^B_Q`, JUNK VALUE
  `0` at a coordinate whose Neumann series is not summable), `prodChargeAtExpected B Q` and
  `chartInv B Q` (JUNK VALUE `0` where `Γ̄^B_Q(R) = 0`). The argument order is charge first, law
  second.
* **Division and logarithm conventions.** `workShare` divides by `n_R`;
  `agreementResidual` uses `Real.log` and `Real.negMulLog`.
* **Visitation.** `agreementResidualFrom` weights by the sibling `treeLawVisitation Q s` (the
  Neumann form of the expected visits of `Q`, JUNK VALUE `0` off summability).

## Scope

Objects, definitional lemmas and the invariance under a nonzero rescaling of the charge. Nothing
here proves that the work distribution is a probability row, that the shares the chart reads off
price back to `Q` or are the unique share vector pricing it, that the residual is a divergence from
the uniform row,
that it is nonnegative or when it vanishes, or how any of these objects vary with the charge
beyond a constant rescaling.

## Tags

cross-reading, reading off by the chart, work distribution, agreement residual, expected
charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The work distribution** of the law `Q` read at the charge `B`: `m_p/n_R` with
`m = chartInv B Q` the shares the chart reads off at `B` (the fraction of the rule's expected
`B`-charge flowing through `p`). Inherits the junk values of `Skeleton.chartInv`. -/
noncomputable def workShare (B Q : G.ProdFun) : G.ProdFun :=
  fun R p => G.chartInv B Q R p / (G.n R : ℝ)

/-- Unfolding the work distribution. -/
lemma workShare_apply (B Q : G.ProdFun) (R : V) (p : G.Production R) :
    G.workShare B Q R p = G.chartInv B Q R p / (G.n R : ℝ) := rfl

/-- **The agreement residual** of a rule: `res_R = ln n_R − H(m|_R/n_R)`, with
`m|_R/n_R = workShare B Q R` and `H` the Shannon entropy of a row. -/
noncomputable def agreementResidual (B Q : G.ProdFun) (R : V) : ℝ :=
  Real.log (G.n R) - DerivationLaw.ruleEntropy G (G.workShare B Q) R

/-- Unfolding the agreement residual through the entropy sum. -/
lemma agreementResidual_eq (B Q : G.ProdFun) (R : V) :
    G.agreementResidual B Q R
      = Real.log (G.n R) - ∑ p : G.Production R, Real.negMulLog (G.workShare B Q R p) := rfl

/-- **The agreement residual from a start**: `res_s = Σ_R v^Q_s(R)·res_R`, with `v^Q_s` the
sibling `treeLawVisitation Q s` (JUNK VALUE `0` at coordinates whose series is not summable). -/
noncomputable def agreementResidualFrom (B Q : G.ProdFun) (s : V) : ℝ :=
  ∑ R : V, G.treeLawVisitation Q s R * G.agreementResidual B Q R

/-- Unfolding the agreement residual from a start. -/
lemma agreementResidualFrom_eq (B Q : G.ProdFun) (s : V) :
    G.agreementResidualFrom B Q s = ∑ R : V, G.treeLawVisitation Q s R * G.agreementResidual B Q R
        :=
  rfl

end Skeleton

open MeasureTheory Matrix PricedGrammars.Skeleton in
/-- **The work distribution depends only on the direction of the charge**: rescaling `B` by a
nonzero constant leaves `workShare B Q` unchanged. -/
theorem CrossAgreement.workShare_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (B Q : G.ProdFun) {c : ℝ} (hc : c ≠ (0 : ℝ)) :
    G.workShare (fun R p ↦ c * B R p) Q = G.workShare B Q := by
  have h : G.chartInv (fun R p => c * B R p) Q = G.chartInv B Q :=
    ChargeRescale.chartInv_smul G B Q hc
  funext R p
  rw [workShare_apply, workShare_apply, h]

open MeasureTheory Matrix PricedGrammars.Skeleton in
/-- **The agreement residual depends only on the direction of the charge.** -/
theorem CrossAgreement.agreementResidual_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (B Q : G.ProdFun) {c : ℝ} (hc : c ≠ (0 : ℝ)) :
    G.agreementResidual (fun R p ↦ c * B R p) Q = G.agreementResidual B Q := by
  funext R
  rw [agreementResidual_eq, agreementResidual_eq, workShare_const_mul B Q hc]

open MeasureTheory Matrix PricedGrammars.Skeleton in
/-- **The agreement residual from a start depends only on the direction of the charge.** -/
theorem CrossAgreement.agreementResidualFrom_const_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (B Q : G.ProdFun) {c : ℝ} (hc : c ≠ (0 : ℝ)) :
    G.agreementResidualFrom (fun R p ↦ c * B R p) Q = G.agreementResidualFrom B Q := by
  funext s
  rw [agreementResidualFrom_eq, agreementResidualFrom_eq, agreementResidual_const_mul B Q hc]

end PricedGrammars
