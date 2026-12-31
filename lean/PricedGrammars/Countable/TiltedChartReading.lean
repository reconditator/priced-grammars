/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTiltBeyondOne
public import PricedGrammars.Countable.Chart

/-!
# The tilted chart

For a charge `γ`, a law `Q` on a countable skeleton and an `x ∈ [0, ∞]` at which the charge
transform `L_x` is positive and finite at every rule, the *tilted chart* gives `Q` the exact
read-off `chartInv γ Q^{(x)}` of its charge tilt `Q^{(x)}` at `x`. This module names that composite
and shows that the read-off is exact where the charge tilt has finite expected charge: under a
charge floor the chart prices the tilted chart back to the charge-tilt rows.

## Main definitions

* `PricedGrammars.CountableSkeleton.ProperLaw.tiltedChart` — the tilted chart at `x`.

## Main results

* `PricedGrammars.CountableSkeleton.ProperLaw.tiltedChart_def` — the tilted chart is the exact
  read-off of the charge tilt `ProperLaw.chargeTiltLawOfNeTop`, by `rfl`.
* `PricedGrammars.CountableSkeleton.ProperLaw.chart_tiltedChart` — under a charge floor, where the
  charge tilt has finite expected charge, the chart of the tilted chart is the charge-tilt rows
  `chargeTiltRows γ Q.rows x`.

## Modeling decisions

* The tilt is the law `ProperLaw.chargeTiltLawOfNeTop`, whose positivity and finiteness proofs of
  `L_x` are arguments; at `x ≤ 1` it is `ProperLaw.chargeTiltLaw`
  (`ProperLaw.chargeTiltLawOfNeTop_eq_chargeTiltLaw`).
* The tilted chart is defined at every such `x`, through the exact read-off `chartInv`, which is
  defined at every law. The read-off is exact (`chart_tiltedChart`) under two hypotheses: the
  charge tilt has finite expected charge (`HasFiniteExpectedCharge`), and `γ` has a charge floor
  (`HasChargeFloor`).

## Scope

* Exactness is stated under a charge floor and finite expected charge of the tilt; neither is
  dropped here. Injectivity of the tilted chart on the laws that finish is
  `ProperLaw.eq_of_chartInv_chargeTiltLawOfNeTop_eq`, stated on the composite.
* The tilted chart is a reading of `Q`; nothing here installs a law.

## Tags

countable skeleton, charge tilt, chart, read-off
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The tilted chart** at `x`: the exact read-off `sp^{Γ̄^γ_{Q^{(x)}}}` of the charge tilt
`Q^{(x)}` of a law `Q`, at an `x` where the charge transform `L_x` is positive and finite at every
rule. -/
def ProperLaw.tiltedChart (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (x : ℝ≥0∞)
    (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (ht : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) : ∀ R, G.Production R → ℝ≥0∞ :=
  G.chartInv γ (chargeTiltLawOfNeTop γ Q x h0 ht)

/-- **The tilted chart is the exact read-off of the charge tilt**: `tiltedChart γ Q x` is
`chartInv γ` of the law `chargeTiltLawOfNeTop γ Q x`, at an `x` where the charge transform `L_x` is
positive and finite at every rule. -/
theorem ProperLaw.tiltedChart_def (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (x : ℝ≥0∞)
    (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (ht : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) :
    tiltedChart γ Q x h0 ht = G.chartInv γ (chargeTiltLawOfNeTop γ Q x h0 ht) := rfl

/-- **The tilted chart is an exact read-off**: under a charge floor, at an `x` where the charge
transform `L_x` is positive and finite at every rule and the charge tilt of `Q` at `x` has finite
expected charge, the chart of the tilted chart is the charge-tilt rows `Q^{(x)}`. -/
theorem ProperLaw.chart_tiltedChart {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    (Q : G.ProperLaw) {x : ℝ≥0∞} (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (ht : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤)
    (hfin : G.HasFiniteExpectedCharge γ (chargeTiltLawOfNeTop γ Q x h0 ht).rows) :
    G.chart γ (tiltedChart γ Q x h0 ht) = G.chargeTiltRows γ Q.rows x :=
  (chart_chartInv hfl hfin).trans (chargeTiltLawOfNeTop_rows γ Q x h0 ht)

end CountableSkeleton

end PricedGrammars
