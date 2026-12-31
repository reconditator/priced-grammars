/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.Pricing.NaturalDomainInterior

/-!
# Without a branching component every strictly positive proper law finishes

On a productive skeleton with no branching component, no proper strictly positive law
leaves a derivation from a start unfinished with positive probability. This restates, as one
statement about the set of such laws,
`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent` read through
`Matrix.realRadius_lt_one_iff` and the finishing criterion
`Skeleton.forall_extinctionVector_eq_one_iff`; it is the side of the unfinished-row statements of
`PricedGrammars.DerivationLaw.BranchingProcess.RowLawUnfinished` where the set is empty.

## Main results

* `Skeleton.setOf_extinctionVector_lt_one_eq_empty_of_forall_not_isBranchingComponent` —
  productive, no branching component: the set of proper strictly positive laws whose
  finishing probability from `s` is below one is empty.

## Modeling decisions

* The finishing probability is `Skeleton.extinctionVector`; a law is a production function read
  on the skeleton, not necessarily a pricing output.

## Scope

* Only strictly positive laws; the start `s` is not required to reach every rule.

## Tags

finishing probability, branching component, subcritical law
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-- **No branching component, no unfinished law.** On a productive skeleton with no
branching component, no proper strictly positive law finishes from `s` with probability below
one. -/
theorem setOf_extinctionVector_lt_one_eq_empty_of_forall_not_isBranchingComponent {V : Type*}
    [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive)
    (hnb : ∀ R, ¬ Condensation.IsBranchingComponent G R) :
    {Q : G.ProdFun | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.extinctionVector Q s < 1} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Q ⟨hQ, hpos, hlt⟩ => ?_
  have hsub := NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent hG hQ hpos hnb
  have h1 := (forall_extinctionVector_eq_one_iff hG hQ hpos).2
    ((Matrix.realRadius_lt_one_iff _).2 hsub).le s
  exact hlt.ne h1

end Skeleton

end PricedGrammars
