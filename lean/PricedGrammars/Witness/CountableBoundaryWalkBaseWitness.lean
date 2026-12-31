/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBoundaryWalkWitness
import PricedGrammars.Countable.SolvedChargeTargets
import PricedGrammars.Witness.CountableBoundaryWalkTargetWitness

/-!
# The boundary walk: the default base can be inexact

The default base, a share profile constant on every row, exists exactly on skeletons with finitely
many productions at every rule. On the boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ |
⟨R_{n+1}⟩ | ⟨R_{n+2}⟩`, whose rows are finite, the default base is the equal shares `1/3`, and it is
inexact at the unit charge. That no base profile on the boundary walk meets the bounded-charge
profiles' witness condition is `CountableSkeleton.BoundaryWalkWitness.not_exists_witnessBase`.

## Main results

* `CountableSkeleton.BoundaryWalkWitness.exists_defaultBase_iff_and_inexact` — on every countable
  skeleton a share profile constant on every row exists iff every rule has finitely many
  productions; the boundary walk has finitely many productions at every rule and its constant
  profile is inexact at the unit charge.

## Modeling decisions

* **The default base** is a share profile with `sp R p = sp R q` for any two productions of a
  row; on a rule with infinitely many productions no such profile sums to one.

## Scope

A witness for the inexactness: one skeleton and the unit charge. The existence criterion holds
on every countable skeleton. Whether some other base on the boundary walk is exact is not
stated.

## Tags

witness, countable skeleton, boundary walk, base profile, least derivation size, default base
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkWitness

/-- **The default base** (a share profile constant on every row). On every countable skeleton it
exists iff every rule has finitely many productions (on a rule with infinitely many productions no
profile is constant); on the boundary walk, which has finitely many productions at every rule, the
constant profile `1/3` is inexact at the unit charge. -/
theorem exists_defaultBase_iff_and_inexact :
    (∀ {V : Type u} (G : CountableSkeleton V),
      (∃ sp, G.IsShareProfile sp ∧ ∀ R (p q : G.Production R), sp R p = sp R q) ↔
        ∀ R, Finite (G.Production R)) ∧
    boundaryWalk.HasFiniteProductions ∧ boundaryWalk.IsShareProfile third ∧
      (∀ n (p q : boundaryWalk.Production n), third n p = third n q) ∧
      ¬ boundaryWalk.IsExactProfile boundaryWalk.unitCharge third :=
  ⟨fun G => exists_isShareProfile_forall_eq_iff (G := G), finiteProductions_inexact_base.1,
    finiteProductions_inexact_base.2.1, fun _ _ _ => rfl, finiteProductions_inexact_base.2.2⟩

end BoundaryWalkWitness

end CountableSkeleton

end PricedGrammars
