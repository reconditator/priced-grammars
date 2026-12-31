/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTiltBeyondOne
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.ChargeTiltReading
import PricedGrammars.Countable.FinishingSolvedCharge

/-!
# The tilted chart is injective on the laws that finish

The tilted chart reads a law `Q` off as the exact read-off `chartInv γ Q^{(x)}` of its charge tilt
at `x`. A charge tilt finishes (`CountableSkeleton.isFinishing_chargeTiltRows`), and at a positive
charge a law that finishes, of finite expected charge, is determined by its read-off
(`CountableSkeleton.ProperLaw.eq_of_chartInv_eq_of_isFinishing`), so equal read-offs of two tilts
give equal tilts; and the tilt is injective on the laws that finish
(`CountableSkeleton.ProperLaw.eq_of_chargeTiltRows_eq`).
Hence two laws that finish and whose tilts at `x` have the same read-off are equal.

## Main results

* `CountableSkeleton.ProperLaw.eq_of_chartInv_chargeTiltLawOfNeTop_eq` — a positive charge,
  `0 < x < ∞`, two finishing laws `Q`, `Q'` with `L_x` positive and finite at every rule for both
  and tilts of finite expected charge: equal read-offs of the tilts force `Q = Q'`.

## Modeling decisions

* The tilt is the law `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop` (rows
  `CountableSkeleton.chargeTiltRows`), defined where `L_x` is positive and finite at every rule.
* Finite expected charge of the tilts is a hypothesis; for strictly positive laws and `0 < x < 1`
  it holds by `CountableSkeleton.ProperLaw.chargeTiltLawOfNeTop_mem_lawsOfFiniteExpectedCharge`.

## Scope

* No charge floor is assumed. That the chart prices the read-off of a law back to the law
  (`CountableSkeleton.chart_chartInv`) is stated under a charge floor; injectivity does not use it.

## Tags

countable skeleton, charge tilt, chart, read-off, injective, finishing
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The tilted chart is injective on the laws that finish.** At a positive charge, for
`0 < x < ∞` and two finishing laws whose charge transforms `L_x` are positive and finite at every
rule and whose tilts have finite expected charge, equal read-offs of the two tilts force the laws
to be equal. -/
theorem ProperLaw.eq_of_chartInv_chargeTiltLawOfNeTop_eq {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {Q Q' : G.ProperLaw} (hQ : G.IsFinishing Q.rows)
    (hQ' : G.IsFinishing Q'.rows) {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤)
    (h0 : ∀ R, 0 < G.chargeTransform γ Q.rows x R) (ht : ∀ R, G.chargeTransform γ Q.rows x R ≠ ⊤)
    (h0' : ∀ R, 0 < G.chargeTransform γ Q'.rows x R)
    (ht' : ∀ R, G.chargeTransform γ Q'.rows x R ≠ ⊤)
    (hfin : G.HasFiniteExpectedCharge γ (chargeTiltLawOfNeTop γ Q x h0 ht).rows)
    (hfin' : G.HasFiniteExpectedCharge γ (chargeTiltLawOfNeTop γ Q' x h0' ht').rows)
    (h : G.chartInv γ (chargeTiltLawOfNeTop γ Q x h0 ht) =
      G.chartInv γ (chargeTiltLawOfNeTop γ Q' x h0' ht')) : Q = Q' := by
  have hrows := congrArg rows (eq_of_chartInv_eq_of_isFinishing hγ
    (by rw [chargeTiltLawOfNeTop_rows]; exact
      isFinishing_chargeTiltRows γ (fun R => (h0 R).ne') ht)
    (by rw [chargeTiltLawOfNeTop_rows]; exact
      isFinishing_chargeTiltRows γ (fun R => (h0' R).ne') ht') hfin hfin' h)
  rw [chargeTiltLawOfNeTop_rows, chargeTiltLawOfNeTop_rows] at hrows
  exact eq_of_chargeTiltRows_eq γ hQ hQ' hx0 hxt (fun R => (h0 R).ne') ht
    (fun R => (h0' R).ne') ht' hrows

end CountableSkeleton

end PricedGrammars
