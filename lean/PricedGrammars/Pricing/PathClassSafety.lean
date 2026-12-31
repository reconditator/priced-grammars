/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# On a productive path class with every rule reachable, every proper strictly positive law is safe

The reach of a start `s` is in the path class (`Condensation.IsPathClassFrom`) when every production
of every rule reachable from `s` carries at most one reference occurrence. When the reach is in the
path class and every rule is reachable from `s`, no production keeps two references inside its
component, so no component branches; on a productive skeleton every proper strictly positive law is
then subcritical.

## Main results

* `Condensation.not_isBranchingComponent_of_isPathClassFrom` — path class from `s` and every rule
  reachable from `s`: no rule lies in a branching component.
* `Skeleton.isSubcriticalLaw_of_isPathClassFrom` — productive, every rule reachable
  from `s`, path class from `s`: every proper strictly positive law is subcritical.

## Modeling decisions

* "Every rule reachable from `s`" is `Skeleton.IsPreconditioned`; an admissible grammar
  (`Skeleton.IsAdmissibleGrammar`) carries it together with productivity, so the
  second result holds on every admissible grammar whose reach is in the path class, at no charge
  hypothesis: the charge is not read.
* Subcritical is `Skeleton.IsSubcriticalLaw` (spectral radius of the mean matrix below one).

## Scope

* The reachability hypothesis cannot be dropped: `UnreachedRuleWitness.isPathClassFrom_zero` and
  `UnreachedRuleWitness.not_isSubcriticalLaw` give a productive skeleton in the path
  class from its start, not preconditioned there, carrying a proper strictly positive law that is
  not subcritical.
* Only strictly positive laws are treated; a law with zero rows is not covered.

## Tags

path class, branching component, subcritical law
-/

@[expose] public section

namespace PricedGrammars

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Condensation

/-- **The path class has no branching component.** If the reach of `s` is in the path class and
every rule is reachable from `s`, no rule lies in a branching component. -/
theorem not_isBranchingComponent_of_isPathClassFrom {G : Skeleton V} {s : V}
    (hpc : IsPathClassFrom G s) (hpre : G.IsPreconditioned s) (R : V) :
    ¬ IsBranchingComponent G R := by
  rintro ⟨S, -, p, hp⟩
  have hS : S ∈ downClosure G s :=
    (mem_downClosure G s S).2 ((G.reach_iff_eq_or_reach).1 (hpre S))
  have h1 := hpc S hS p
  have h2 : stayMult G S p ≤ ∑ T, G.mult S p T :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

end Condensation

namespace Skeleton

/-- **Every strictly positive proper law is safe on the path class.** On a productive
skeleton with every rule reachable from `s`, if the reach of `s` is in the path class then every
proper strictly positive law is subcritical. -/
theorem isSubcriticalLaw_of_isPathClassFrom {G : Skeleton V} {s : V}
    (hG : G.Productive) (hpre : G.IsPreconditioned s) (hpc : Condensation.IsPathClassFrom G s)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) : G.IsSubcriticalLaw Q :=
  NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent hG hQ hpos
    (Condensation.not_isBranchingComponent_of_isPathClassFrom hpc hpre)

end Skeleton

end PricedGrammars
