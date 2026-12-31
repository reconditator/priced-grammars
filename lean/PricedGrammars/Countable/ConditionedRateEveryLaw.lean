/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import PricedGrammars.Countable.ConditionedUses
import PricedGrammars.Countable.ExactDepthLimit

/-!
# The conditioned rows have bounded Collatz–Wielandt number at most one, at every law

A law `Q` on a countable skeleton is read through the derivations that finish by its conditioned
rows `Q_fin(p|R) = Q(p|R) Π_S q(S) ^ c_p(S) / q(R)` (`CountableSkeleton.extinctionDualRows`), with
`q` the finishing probabilities. Where some rule cannot finish (`q(S) = 0`) the conditioned rows are
not the rows of a law: they vanish at the rules with `q = 0` and are probability rows elsewhere.
This module proves that under boundedly many references per production their bounded
Collatz–Wielandt number `ρ_1c` is at most one at EVERY rule, with no hypothesis on `q`.

## Main results

* `CountableSkeleton.tsum_extinctionDualRows_le_one` — for every law, the conditioned rows have mass
  at most one at every rule (one where `q > 0`, by `CountableSkeleton.tsum_extinctionDualRows`, zero
  where `q = 0`).
* `CountableSkeleton.boundedCollatzWielandt_extinctionDualRows_eq_zero_of_extinctionVector_eq_zero`
  — at a rule that cannot finish the conditioned row is zero and `ρ_1c = 0` there.
* `CountableSkeleton.boundedCollatzWielandt_extinctionDualRows_le_one_of_refsBoundedBy` — at
  most `bd` references per production, every law, every rule: `ρ_1c ≤ 1` for the conditioned rows.

## Modeling decisions

* The conditioned rows are read from the law and its finishing probabilities; nothing here forms or
  installs a law, and the rows at a rule with `q = 0` are the zero row given by `[0, ∞]`'s
  conventions.
* `ρ_1c` is `CountableSkeleton.boundedCollatzWielandt`, the bounded Collatz–Wielandt number of the
  mean matrix of the rows at a rule.
* The route: from a rule that can finish the conditioned rows finish almost surely
  (`CountableSkeleton.tsum_derivMass_extinctionDualRows_eq_one`), while `ρ_1c > 1` under boundedly
  many references per production forces survival with positive probability for rows of mass at most
  one (`MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt`).

## Scope

* Boundedly many references per production are used. Without them the bound is proved only where `q`
  stays away from one
  (`CountableSkeleton.boundedCollatzWielandt_extinctionDualRows_le_one_of_add_le`); with neither,
  nothing is claimed here.
* The local rate of the conditioned rows is `CountableSkeleton.localRate_extinctionDualRows_le_one`
  (at `0 < q R < 1`); this module adds nothing to it.

## References

* J. Maillard and O. Tough, survival of branching processes with countably many types and the
  bounded Collatz–Wielandt number (Thm 2.4).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.

## Tags

conditioned law, Harris dual, bounded Collatz–Wielandt number, boundedly many references per
production, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The conditioned rows have mass at most one**: for every law, at every rule (one where the
rule can finish, zero where it cannot). -/
theorem tsum_extinctionDualRows_le_one (Q : G.ProperLaw) (R : V) :
    ∑' p, G.extinctionDualRows Q.rows R p ≤ 1 := by
  by_cases h0 : G.extinctionVector Q.rows R = 0
  · rw [ENNReal.tsum_eq_zero.mpr (extinctionDualRows_eq_zero_of_extinctionVector_eq_zero _ h0)]
    exact zero_le_one
  · exact (tsum_extinctionDualRows h0 (extinctionVector_ne_top Q R)).le

/-- **At a rule that cannot finish the conditioned rows have `ρ_1c = 0`**: the conditioned row
there is zero, so no positive rate is carried by any bounded vector positive at the rule. -/
theorem boundedCollatzWielandt_extinctionDualRows_eq_zero_of_extinctionVector_eq_zero
    (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (h0 : G.extinctionVector Q R = 0) :
    G.boundedCollatzWielandt (G.extinctionDualRows Q) R = 0 := by
  refine le_antisymm (NonnegKernel.boundedCollatzWielandt_le fun ρ u _ huR hρ => ?_) bot_le
  have hrow : (G.meanMatrix (G.extinctionDualRows Q) • u) R = 0 := by
    rw [NonnegKernel.smul_apply]
    refine ENNReal.tsum_eq_zero.mpr fun S => ?_
    have hK : G.meanMatrix (G.extinctionDualRows Q) R S = 0 := by
      rw [meanMatrix_apply]
      exact ENNReal.tsum_eq_zero.mpr fun p => by
        rw [extinctionDualRows_eq_zero_of_extinctionVector_eq_zero Q h0 p, zero_mul]
    rw [hK, zero_mul]
  have h := hρ R
  rw [hrow, Pi.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
  exact le_of_eq (h.resolve_right huR)

/-- **The conditioned rows have `ρ_1c ≤ 1` at every rule, at every law, under boundedly many
references per production**: on a skeleton with at most `bd` references per production, for every
law (some rules may be unable to finish), the bounded Collatz–Wielandt number of the conditioned
rows is at most one at every rule. -/
theorem boundedCollatzWielandt_extinctionDualRows_le_one_of_refsBoundedBy {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) (R : V) :
    G.boundedCollatzWielandt (G.extinctionDualRows Q.rows) R ≤ 1 := by
  by_cases h0 : G.extinctionVector Q.rows R = 0
  · rw [boundedCollatzWielandt_extinctionDualRows_eq_zero_of_extinctionVector_eq_zero _ h0]
    exact zero_le_one
  by_contra hlt
  rw [not_le] at hlt
  have hsurv : G.extinctionVector (G.extinctionDualRows Q.rows) R < 1 :=
    MultitypeGaltonWatson.lfp_markGenFun_lt_one_of_one_lt_boundedCollatzWielandt hbd
      (tsum_extinctionDualRows_le_one Q) hlt
  rw [← tsum_derivMass, tsum_derivMass_extinctionDualRows_eq_one Q h0] at hsurv
  exact lt_irrefl _ hsurv

end CountableSkeleton

end PricedGrammars
