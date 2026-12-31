/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTiltBeyondOne
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.ChargeTiltReading

/-!
# The charge-tilted law finishes almost surely under its tree law

Where the charge transform `L_x` is positive and finite at every rule, the charge-tilted rows finish
at every rule (`CountableSkeleton.isFinishing_chargeTiltRows`); under the tree law of the tilted law
the tree from every rule is finite with the tilted law's finishing probability `q(R)`
(`CountableSkeleton.productionArrayLaw_extinct`), so with probability one.

## Main results

* `CountableSkeleton.ProperLaw.productionArrayLaw_extinct_chargeTiltLawOfNeTop` — the tree of the
  tilted law from every rule is finite almost surely.

## Modeling decisions

* The tilted law is `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop`; "finite" is the event
  `MarkedGaltonWatson.Extinct` under `CountableSkeleton.ProperLaw.productionArrayLaw`.

## Scope

* Only the range where `L_x` is positive and finite at every rule, where the tilted law is defined.

## Tags

countable skeleton, charge tilt, tree law, finishing
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge-tilted law finishes almost surely**: where `L_x` is positive and finite at every
rule, the tree of the tilted law from every rule is finite with probability one. -/
theorem ProperLaw.productionArrayLaw_extinct_chargeTiltLawOfNeTop
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (x : ℝ≥0∞)
    (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R)
    (htop : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤) (R : V) :
    (chargeTiltLawOfNeTop γ Q x h0 htop).productionArrayLaw
      (MarkedGaltonWatson.Extinct G.mult R) = 1 :=
  (productionArrayLaw_extinct (chargeTiltLawOfNeTop γ Q x h0 htop) R).trans
    (congrFun (isFinishing_chargeTiltRows γ (fun R => (h0 R).ne') htop) R)

end CountableSkeleton

end PricedGrammars
