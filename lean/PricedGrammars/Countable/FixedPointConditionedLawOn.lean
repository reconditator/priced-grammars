/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.ComponentSystem
import PricedGrammars.Countable.LocalSurvival

/-!
# The conditioned law of a fixed point of the tree system, on the rules where it is positive

Let `fx ∈ [0, 1]^V` be a fixed point of the tree system of a law `Q`. At a rule `R` with
`fx(R) > 0` the rows conditioned by `fx`, `Q(p|R)·Π_S fx(S)^{c_p(S)}/fx(R)`
(`CountableSkeleton.fixedPointDualRows`), are a probability row. A production that references a
rule with `fx = 0` gets probability zero, so these rows are a law on the system of the set
`A = {R | fx(R) > 0}` (`CountableSkeleton.componentSkeleton`), whose rules are those of `A` and
whose productions keep their references into `A`: the conditioned law `Q_fx` of a fixed point. Where
`fx` is positive at every rule it is `CountableSkeleton.ProperLaw.fixedPointConditionedLaw` read on
all rules; at `fx = q` it is the conditioned law `Q_fin` on the rules where `q > 0`.

## Main definitions

* `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn` — `Q_fx` on the system of
  `{R | fx(R) > 0}`.

## Main results

* `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn_rows` — its rows are the rows
  conditioned by `fx`.
* `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn_rows_eq_zero` — a production
  referencing a rule with `fx = 0` has probability zero; so no reference that the system on
  `{fx > 0}` cuts carries mass.
* `CountableSkeleton.ProperLaw.meanMatrix_fixedPointConditionedLawOn` — its mean matrix is the
  mean matrix of the conditioned rows restricted to `{fx > 0}`.
* `CountableSkeleton.ProperLaw.fixedPointConditionedLawOn_rows_eq_fixedPointConditionedLaw` —
  where `fx > 0` at every rule, its rows are those of
  `CountableSkeleton.ProperLaw.fixedPointConditionedLaw`.

## Modeling decisions

* **A law on a sub-skeleton.** The rules where `fx = 0` carry no conditioned row (the formula
  divides by `0`), so `Q_fx` is a law of the system on `{fx > 0}` rather than of `G`; its
  productions are the productions of `G` at those rules, its references those into
  `{fx > 0}`. Since the productions referencing a rule with `fx = 0` have probability zero, the
  cut references carry no mass.
* **A reading.** `Q_fx` is read from `Q` and `fx`; nothing installs it.

## Scope

* No statement that `Q_fx` is the law of `Q` conditioned on an event of the derivation (the
  multiplicative-functional reading) is made here: that needs the law on infinite derivations, on
  which it is read in another module
  (`CountableSkeleton.ProperLaw.map_extendTree_treeLaw_fixedPointConditionedLawOn_eq_cond`).
* Nothing here proves properties (finishing, safety, exactness) of `Q_fx`.

## Tags

countable skeleton, tree system, fixed point, conditioned law, Doob transform
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The conditioned law of a fixed point** `fx` of the tree system, on the rules where `fx` is
positive: the law on the system of `{R | 0 < fx R}` whose row at `R` is
`Q(p|R)·Π_S fx(S)^{c_p(S)}/fx(R)`. -/
def ProperLaw.fixedPointConditionedLawOn (Q : G.ProperLaw) (fx : V → ℝ≥0∞)
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) :
    (G.componentSkeleton {R | 0 < fx R}).ProperLaw where
  productionLaw R := ⟨fun p => G.fixedPointDualRows Q.rows fx R.1 p,
    ENNReal.summable.hasSum_iff.mpr (tsum_fixedPointDualRows hfx.2 (show 0 < fx R.1 from R.2).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hfx.1 R.1)))⟩

variable {Q : G.ProperLaw} {fx : V → ℝ≥0∞}

/-- **The rows of the conditioned law `Q_fx` of a fixed point `fx` of the tree system**, on the
rules where `fx` is positive, are the rows of `Q` conditioned by `fx`. -/
theorem ProperLaw.fixedPointConditionedLawOn_rows (hfx : G.IsTreeSystemFixedPoint Q.rows fx)
    (R : {R | 0 < fx R}) (p : G.Production R.1) :
    (Q.fixedPointConditionedLawOn fx hfx).rows R p = G.fixedPointDualRows Q.rows fx R.1 p := rfl

/-- **A production that references a rule where the fixed point vanishes has conditioned
probability zero.** -/
theorem ProperLaw.fixedPointConditionedLawOn_rows_eq_zero
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (R : {R | 0 < fx R}) (p : G.Production R.1)
    {S : V} (hS : G.mult R.1 p S ≠ 0) (hS0 : fx S = 0) :
    (Q.fixedPointConditionedLawOn fx hfx).rows R p = 0 := by
  rw [fixedPointConditionedLawOn_rows, fixedPointDualRows_apply,
    Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hS)
      (by rw [hS0, zero_pow hS]), mul_zero, ENNReal.zero_div]

/-- **The mean matrix of the conditioned law of a fixed point** is the mean matrix of the
conditioned rows restricted to the rules where the fixed point is positive. -/
theorem ProperLaw.meanMatrix_fixedPointConditionedLawOn
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) :
    (G.componentSkeleton {R | 0 < fx R}).meanMatrix (Q.fixedPointConditionedLawOn fx hfx).rows =
      (G.meanMatrix (G.fixedPointDualRows Q.rows fx)).restrict {R | 0 < fx R} :=
  meanMatrix_componentSkeleton (G.fixedPointDualRows Q.rows fx) {R | 0 < fx R}

/-- **Where the fixed point is positive at every rule**, the conditioned law on the rules where
it is positive has the rows of the conditioned law of the fixed point. -/
theorem ProperLaw.fixedPointConditionedLawOn_rows_eq_fixedPointConditionedLaw
    (hfx : G.IsTreeSystemFixedPoint Q.rows fx) (hpos : ∀ R, 0 < fx R) (R : {R | 0 < fx R})
    (p : G.Production R.1) :
    (Q.fixedPointConditionedLawOn fx hfx).rows R p =
      (Q.fixedPointConditionedLaw fx hfx hpos).rows R.1 p := rfl

end CountableSkeleton

end PricedGrammars

end
