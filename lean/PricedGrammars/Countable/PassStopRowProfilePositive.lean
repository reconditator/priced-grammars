/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# The row profiles of the pass/stop chain are strictly positive

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge, the chain profile of a law `Q`
of finite expected charge at a point `t` of its harmonic ray is read on the rule `R → t_k` as its
reduced profile at `{R_0}`; its entry at the block `t_k` is
`Π_{i<k} Q(pass|R_i)·Q(stop|R_k)·(k + 1)/(Γ̄_Q(R_0) + t)`
(`PricedGrammars.CountableSkeleton.reducedProfile_passStopRayProfile`). This module records that
every such entry is strictly positive.

## Main results

* `PricedGrammars.CountableSkeleton.reducedProfile_passStopRayProfile_pos` — for `Q` of finite
  expected charge at the unit charge (so strictly positive) and every `t ≥ 0`, every entry of the
  row profile is positive.

## Modeling decisions

* The law is a member of `lawsOfFiniteExpectedCharge` at the unit charge: strictly positive rows
  and a finite expected charge at every rule, which make the numerator nonzero and the
  denominator finite.

## Scope

* Positivity only; the total of the row profile and the converse (every strictly positive vector
  of total in `(0, 1]` arises) are
  `PricedGrammars.CountableSkeleton.passStop_rowProfile_harmonicRay` and
  `PricedGrammars.CountableSkeleton.exists_passStopRayProfile_reducedProfile_eq`.

## Tags

pass/stop chain, row profile, harmonic ray, positivity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Finset

namespace PricedGrammars

namespace CountableSkeleton

/-- **Every entry of a row profile on the harmonic ray is positive**: at the unit charge, for a law
of finite expected charge on the pass/stop chain and a point `t` of its ray, the row profile (the
reduced profile at `{R_0}`) is positive at every block `t_k`. -/
theorem reducedProfile_passStopRayProfile_pos {Q : passStop.ProperLaw}
    (hQ : Q ∈ passStop.lawsOfFiniteExpectedCharge passStop.unitCharge) (t : ℝ≥0) (k : ℕ) :
    0 < passStopRayRowProfile Q t k := by
  rw [passStopRayRowProfile, passStopRaySolvedCharge, reducedProfile_passStopRayProfile hQ t k,
    ENNReal.div_pos_iff]
  refine ⟨?_, ENNReal.add_ne_top.mpr ⟨hQ.2 0, ENNReal.coe_ne_top⟩⟩
  refine mul_ne_zero (mul_ne_zero ?_ (hQ.1 k false).ne') (by simp)
  exact prod_ne_zero_iff.mpr fun i _ => (passStop_rows_true_pos hQ.1 i).1

end CountableSkeleton

end PricedGrammars
