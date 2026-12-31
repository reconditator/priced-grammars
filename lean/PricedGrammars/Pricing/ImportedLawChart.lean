/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Reading an external law as a share vector, and refusing the ones that cannot be read

An external law `Q` on a skeleton is a row-stochastic assignment: it is a *datum*, not an object
of the pricing layer. At a charge `γ` the chart reads it off as a share vector `chartInv γ Q`
— the shares whose pricing at `γ` reproduces `Q` — and nothing in the skeleton is edited to do so:
the law itself is never stored, and everything below is phrased through `chart` and `chartInv`.

The pieces of the reading are proved where their ingredients live (`ChargedChartBijection`,
`ChargeRescale`); this file adds the admissibility of the skeleton that carries the law.

*The reading.* For a proper, strictly positive law with a subcritical mean matrix, at any charge
positive on every production: the skeleton is forced to derive everywhere
(`ImportedLaw.productive_of_importable`), the read shares are a share vector pricing to `Q`
(`ChargedChartBijection.isShareVector_chartInv`, `ChargedChartBijection.chart_chartInv`) and the
only one (`ImportedLaw.eq_chartInv_of_chart_eq`), their solved charges are the expected charge
read off the law (`ChargedChartBijection.isNonnegFixedPoint_chartInv_expectedCharge`),
the read shares are the equal shares exactly when `Q` is already the equal-share pricing
(`ImportedLaw.chartInv_eq_equalShares_iff`), and the skeleton is admissible at any start rule from
which every rule is reachable. Changing the charge multiplies the read shares by the ratio of the
production charges at the law's expected charges and the inverse ratio of the expected charges at
the rules (`ImportedLaw.chartInv_eq_chartInv_mul`), and leaves the output `Q` alone; proportional
charges read the same shares (`ChargeRescale.chartInv_smul`).

## Main results

* `ImportedLaw.isAdmissibleGrammar_of_importable` — on a skeleton, at a charge
  positive on every production and a proper, strictly positive, subcritical law, the skeleton is
  admissible at every start rule from which every rule is reachable.

## Modeling decisions

* **The law is read, never installed.** Every statement is phrased through `chartInv` and `chart`;
  no probability row is stored on the skeleton, and the only objects that carry data are the
  charge, the shares and the solved charges.
* **Pricing coordinates throughout.** The change of charge is a ratio of the production charges
  and of the expected charges at the rules — pricing coordinates — and the law is the *output* of
  the pricing at those expected charges, never an input that is edited.
* **The charge is arbitrary.** No normalisation of the charge is assumed anywhere; proportional
  charges are shown to read the same shares rather than being quotiented out by fiat.
* **Admissibility is the three clauses.** The admissible grammar produced here is
  `IsAdmissibleGrammar`: preconditioned, productive, active charge. Preconditioning at the
  start rule is a hypothesis, not a consequence; a rule the start cannot reach is not read.

## Scope

Nothing here constructs a law, and nothing claims a reading for a law with zeros: strict
positivity on every production is a hypothesis of the reading, and the skeleton on which a law
with zeros is read is built elsewhere. The refusal of a law that is not subcritical is stated in
`UnnormalizedSharePricing`, not here.

## Tags

external law, chart, reading off, share vector, charge, admissible grammar, subcritical
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The reading of a positive subcritical law -/

/-- **A skeleton carrying an importable law is admissible at a start that reaches everything.** Let
`Q` be a proper, strictly positive law with a subcritical mean matrix on a skeleton,
and `γ` a charge positive on every production. Then the skeleton is an admissible grammar at `γ`
at any start rule `s` from which every rule is reachable. -/
theorem isAdmissibleGrammar_of_importable {s : V} (hpre : G.IsPreconditioned s)
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) : G.IsAdmissibleGrammar s γ :=
  .mk hpre (productive_of_importable hγ hQ hQpos hsub) (hγ.isActiveCharge s)

end ImportedLaw

end PricedGrammars
