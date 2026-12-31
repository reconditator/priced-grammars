/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# At the unit charge the expected charge is the expected size

Charge every production one. The charge a derivation accumulates is then the number of production
applications in it, its size. So at a proper subcritical row assignment `Q` the expected charge of
the law, `E^1_Q(R)`, is the expected size of a derivation drawn from `R`, and the share vector
that reads `Q` at the unit charge is written in expected sizes:
`m(p) = n_R·Q(p|R)·(1 + Σ_S c_p(S)·E^1_Q(S)) / E^1_Q(R)`.

## Main results

* `Skeleton.lintegral_nodeCount_eq_expectedCharge_unitCharge` — the lower integral of the
  size against the derivation law from `R` is `E^1_Q(R)`.
* `Skeleton.expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount` — `E^1_Q(R)` read
  back as the real value of that integral.
* `Skeleton.tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge` — the same expected size
  read as the series `Σ_τ |τ|·Q(τ)` over the derivations from `R`.

The share formula `m(p) = n_R·Q(p|R)·(1 + Σ_S c_p(S)·E^1_Q(S)) / E^1_Q(R)` is not restated here:
it is `Skeleton.chartInv_apply` with `Skeleton.prodChargeAtExpected_apply` (both of
`PricingOutput`) read at the unit charge, and holds by unfolding.

## Modeling decisions

* **Rows are any proper subcritical assignment.** Nothing asks the rows to be a pricing output;
  the statements read the derivation law `derivationMeasure`.
* **Size is the node count.** The size of a derivation is `DerivationLaw.nodeCount`, the
  number of its production applications.

## Scope

Only the unit charge is treated; the reading at any nonnegative function in place of the charge is
`lintegral_accumulatedCharge_eq_expectedCharge`, of which these are the unit-charge readings.

## Tags

expected size, unit charge, reading off by the chart
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The expected size is the expected unit charge.** At a proper subcritical row assignment, the
lower integral of the size of a derivation from `R` is `E^1_Q(R)`. -/
theorem lintegral_nodeCount_eq_expectedCharge_unitCharge {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R : V) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(G.derivationMeasure Q hQ R) =
      ENNReal.ofReal (G.expectedCharge G.unitCharge Q R) := by
  rw [← G.lintegral_accumulatedCharge_eq_expectedCharge (γ := G.unitCharge) (fun _ _ =>
      zero_le_one) hQ
    hsub R]
  exact lintegral_congr fun τ => (G.accumulatedCharge_unitCharge τ).symm

/-- **The expected unit charge as a real number** is the real value of the lower integral of the
size of a derivation from `R`. Here `Q` is proper and subcritical. -/
theorem expectedCharge_unitCharge_eq_toReal_lintegral_nodeCount {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    G.expectedCharge G.unitCharge Q R =
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(G.derivationMeasure Q hQ R)).toReal := by
  rw [G.lintegral_nodeCount_eq_expectedCharge_unitCharge hQ hsub R, ENNReal.toReal_ofReal
    (ChargedChartBijection.expectedCharge_nonneg (γ := G.unitCharge) (fun _ _ =>
        one_pos) hQ.1 R)]

open DerivationLaw in
variable {G} in
omit [DecidableEq V] in
/-- **The expected size of a proper subcritical law is its expected charge at the unit
charge**, read as the series `Σ_τ |τ|·P(τ)`. -/
theorem tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge [DecidableEq V] {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (R : V) :
    ∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P) =
      ENNReal.ofReal (G.expectedCharge G.unitCharge P R) := by
  rw [← G.lintegral_nodeCount_eq_expectedCharge_unitCharge hP hsub R,
    MeasureTheory.lintegral_countable']
  exact tsum_congr fun τ => by rw [RootConditioning.derivationMeasure_singleton G hP hsub τ]

end Skeleton

end PricedGrammars
