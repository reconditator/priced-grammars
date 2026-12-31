/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Diversity.DiversityLevelFairnessWitness
import PricedGrammars.Pricing.DoubleStayExitWitness

/-!
# The Diversity base on a one-rule skeleton

On a skeleton with a single rule `R` every reference is a reference to `R` itself. Its component is
`{R}`, nothing lies strictly below it, a production is a stay exactly when it references `R`, and
its stay multiplicity is its multiplicity at `R`. Every Diversity charge is `1`, so the base solved
charge through a production `p` is `1 + c_p·Γ̄_D(R)`, `c_p` the multiplicity of `p` at `R`, the stay
gain of `p` is `ln(1 + c_p·Γ̄_D(R))`, and, on a productive skeleton, the harmonic-mean fixed-point
equation of the base reads `Γ̄_D(R)·Σ_p 1/(1 + c_p·Γ̄_D(R)) = n_R`.

## Main results

The component structure of a one-rule skeleton is proved in
`PricedGrammars.Skeleton.ReferenceComponents` (the component of the rule is `{R}`,
`Condensation.component_eq_singleton_of_fin_one`; the stays and their in-component
multiplicities are read off the multiplicities at the rule, `Condensation.isStay_iff_of_fin_one`,
`Condensation.stayMult_eq_of_fin_one`) and in
`PricedGrammars.Skeleton.ComponentStructure` (no cyclic component lies strictly below
it, `Condensation.isAcyclicStrictlyBelow_of_fin_one`; the component is cyclic exactly when some
production references the rule, `Condensation.not_isAcyclicComponent_iff_of_fin_one`). On it:

* `Skeleton.diversityCharge_eq_one_of_fin_one` — every Diversity charge is `1`.
* `Skeleton.diversityBase_prodSolvedCharge_of_fin_one` — the base solved charge through
  a production is `1 + c_p·Γ̄_D(R)`.
* `Skeleton.stayGain_diversityExportVector_of_fin_one` — the stay gain at the base is
  `ln(1 + c_p·Γ̄_D(R))`.
* `Skeleton.diversityBase_solvedCharge_mul_sum_inv_of_fin_one` — on a productive skeleton,
  `Γ̄_D(R)·Σ_p 1/(1 + c_p·Γ̄_D(R)) = n_R`.

## Modeling decisions

* **The skeleton is indexed by `Fin 1`.** Every statement is about an arbitrary skeleton with one
  rule; the production count and the multiplicities are arbitrary, the costs play no role.
* **Pricing coordinates only.** The objects are the component structure, the Diversity charge, the
  solved charges of the Diversity base and the stay gain; no probability is formed or edited.

## Scope

One-rule skeletons only. The fixed-point equation needs a productive skeleton; the
other statements hold on every one-rule skeleton. The equation is not solved here: its root is
identified skeleton by skeleton.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable (G : Skeleton (Fin 1))

end Condensation

namespace Skeleton

variable (G : Skeleton (Fin 1))

/-- **Every Diversity charge of a one-rule skeleton is `1`.** -/
theorem diversityCharge_eq_one_of_fin_one (R : Fin 1) (p : G.Production R) : G.diversityCharge R p
    = 1 :=
  DiversityDivergence.charge_eq_one_of_fin_one G _ R p

/-- **The base solved charge through a production of a one-rule skeleton** is
`1 + c_p·Γ̄_D(R)`, `c_p` the multiplicity of the production at the rule. -/
theorem diversityBase_prodSolvedCharge_of_fin_one (R : Fin 1) (p : G.Production R) :
    G.diversityBase.prodSolvedCharge R p =
      1 + (G.mult R p R : ℝ) * G.diversityBase.solvedCharge R := by
  rw [diversityBase_prodSolvedCharge, diversityProdCharge_eq_charge_add_inSum,
    diversityInSum_apply, Condensation.component_eq_singleton_of_fin_one, Finset.sum_singleton,
    DiversityDivergence.charge_eq_one_of_fin_one, diversityBase_solvedCharge]

/-- **The stay gain at the base on a one-rule skeleton** is `ln(1 + c_p·Γ̄_D(R))`, `c_p` the
multiplicity of the production at the rule. Here the stay gain is read at the Diversity export
vector and equal shares. -/
theorem stayGain_diversityExportVector_of_fin_one (R : Fin 1) (p : G.Production R) :
    G.stayGain G.diversityExportVector G.equalShares R p =
      Real.log (1 + (G.mult R p R : ℝ) * G.diversityBase.solvedCharge R) := by
  rw [stayGain_apply, ← diversityBase_prodSolvedCharge,
    diversityBase_prodSolvedCharge_of_fin_one, DiversityDivergence.charge_eq_one_of_fin_one,
        div_one]

/-- **The fixed-point equation of the base on a one-rule skeleton**: on a productive skeleton,
`Γ̄_D(R)·Σ_p 1/(1 + c_p·Γ̄_D(R)) = n_R`, `c_p` the multiplicity of the production `p` at the rule.
-/
theorem diversityBase_solvedCharge_mul_sum_inv_of_fin_one (hG : G.Productive)
    (R : Fin 1) :
    G.diversityBase.solvedCharge R * ∑ p : G.Production R,
        (1 + (G.mult R p R : ℝ) * G.diversityBase.solvedCharge R)⁻¹ = G.n R := by
  rw [← G.diversityBase_solvedCharge_mul_sum_inv hG R]
  simp only [diversityBase_prodSolvedCharge_of_fin_one]

end Skeleton

end PricedGrammars
