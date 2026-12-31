/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEM

/-!
# The maximisation step keeps the base shares at a rule the law never visits

At a rule `R` whose expected count under a law `μ` of derivations is zero
(`ruleMass (expectedCountsUnder μ) R = 0`), the maximisation step returns the base shares `m⁰`
at `R`, on either arm (`Skeleton.mStep` on the full skeleton, `Skeleton.cutMStep` on the cut
skeleton). This restates `Skeleton.shareAtCounts_of_not_pos` through `Skeleton.countSystemShares_eq`
for the maximisation step; it is the unvisited-rule case beside the plug-in limit of
`PricedGrammars.Estimation.SourceLawPlugIn`.

## Main results

* `Skeleton.arm_mStep_of_ruleMass_eq_zero` — at a rule of zero expected count the maximisation
  step on the arm `cut` is the base share vector there.

## Modeling decisions

* The arm is read by `cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ)`: the cut skeleton when `cut`
  is true, the full skeleton otherwise.

## Scope

* No hypothesis on the charge, the base shares or the law is read; nothing is said at a rule of
  positive expected count. An infinite expected count reads `0` (`Skeleton.expectedCountsUnder`), so
  at a law of infinite mean size the hypothesis can hold at a visited rule.

## Tags

maximisation step, share map at counts, unvisited rule
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

/-- **The maximisation step at an unvisited rule.** At a rule `R` of zero expected count under
`μ`, the maximisation step on either arm gives every production of `R` its base share. An infinite
expected count reads `0` (`Skeleton.expectedCountsUnder`), so at a law of infinite mean size the
hypothesis does not say that `R` is never visited. -/
theorem arm_mStep_of_ruleMass_eq_zero {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    {s : V} (γ m0 : G.ProdFun) (cut : Bool) (μ : Measure (G.Derivation s)) {R : V}
    (hR : G.ruleMass (G.expectedCountsUnder μ) R = 0) (p : G.Production R) :
    cond cut (G.cutMStep γ m0 μ) (G.mStep γ m0 μ) R p = m0 R p := by
  have hn : ¬ 0 < G.ruleMass (G.expectedCountsUnder μ) R := by rw [hR]; exact lt_irrefl 0
  cases cut
  · exact (congrFun (congrFun (countSystemShares_eq G γ m0 _) R) p).trans
      (shareAtCounts_of_not_pos G γ m0 _ _ hn p)
  · exact (congrFun (congrFun (countSystemShares_eq (Condensation.cutGraph G) γ m0 _) R) p).trans
      (shareAtCounts_of_not_pos (Condensation.cutGraph G) γ m0 _ _ hn p)

end Skeleton

end PricedGrammars
