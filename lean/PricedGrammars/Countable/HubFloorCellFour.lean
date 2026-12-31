/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.HubFloorFinishing
import PricedGrammars.Countable.UniformReturnCellFour

/-!
# A hub floor empties cell 4, with any number of productions at each rule

At a strictly positive law with `M_Q` irreducible on a productive skeleton, a hub floor at a rule
`o` (a constant `c > 0` with `c` plus the avoidance probability of `{o}` at most one from every
rule) keeps the law out of cell 4, whether or not every rule has finitely many productions.

## Main results

* `CountableSkeleton.IsPositiveLaw.not_isCell4_of_hubFloor` — countably many rules, a productive
  skeleton, a strictly positive law, `M_Q` irreducible, a hub floor at `o`: the law is not in
  cell 4. Rules may have infinitely many productions.

## Modeling decisions

* Cell 4 is `CountableSkeleton.IsCell4`: global rate one at every rule and the law does not
  finish. A law that does not finish has local rate above one at `o` under the hub floor
  (`CountableSkeleton.one_lt_localRate_of_hubFloor`), while cell 4 bounds the local rate by one at
  every rule (`CountableSkeleton.localRate_le_one_of_isCell4`), for every row function.
* The result has `CountableSkeleton.not_isCell4_of_hubFloor` (which also takes finitely many
  productions at every rule) as its case on a skeleton with finitely many productions at every rule.

## Scope

* A productive skeleton, a strictly positive law, irreducibility and the hub floor are kept; this
  module does not treat whether any of them can be dropped.
* Only cell 4 is treated here; cell 6 is `CountableSkeleton.not_isCell6_of_hubFloor`.

## Tags

hub floor, cell 4, local rate, global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} [Countable V]

/-- **A hub floor empties cell 4, with any number of productions at each rule**: at an irreducible
strictly positive law on a productive skeleton with a hub floor at `o`, the law is not in cell 4. -/
theorem IsPositiveLaw.not_isCell4_of_hubFloor (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V} {c : ℝ≥0∞}
    (hc : 0 < c) (hfloor : ∀ R, c + G.avoidanceVector Q.rows {o} R ≤ 1) :
    ¬ G.IsCell4 Q.rows := fun h =>
  (one_lt_localRate_of_hubFloor hG hQ hirr hc hfloor h.2).not_ge (localRate_le_one_of_isCell4 h o)

end CountableSkeleton

end PricedGrammars
