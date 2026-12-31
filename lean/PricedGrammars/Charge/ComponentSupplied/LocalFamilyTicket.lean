/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.GrammarIso
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# Component-supplied cost families, their local ticket and local cost families; a local ticket gives
  the ticket

A cost family puts a charge on every skeleton. Some families produce that charge one component of
the dependency graph at a time: the charge on the productions of a component is computed from the
priced grammar strictly below it, solved once per skeleton and then held fixed.
This module names that way of producing a charge, the positivity obligation such a family can
discharge one component at a time (its *local ticket*), the agreement of two skeletons on everything
reachable from a rule (on possibly different types of rules), and the families whose charge at a
rule reads only what is reachable from it (*local* families). It then proves that the local ticket
gives the skeleton ticket: induction up the condensation turns positivity one component at a time
into positivity everywhere, and the supplied pass then prices every skeleton of the ticket.

## Main definitions

The agreement of two skeletons on everything reachable from a rule,
`Skeleton.ReachAgreement` (with `Skeleton.reachRoot`,
`Skeleton.ReachAgreement.rootEquiv`,
`Skeleton.ReachAgreement.restrict` and its reachability lemmas), is in
`PricedGrammars.Skeleton.GrammarIso`.

* `CostFamily.ComponentSupply` — a component supply of a cost family: on every skeleton, frozen
  shares (a share vector) and a supplier of charges from a state of the cut skeleton that reads
  below, whose assembled supplied charge is the family's charge.
* `CostFamily.ComponentSupply.HasLocalTicket` — on every preconditioned, productive
  skeleton and at every rule `R`, if the assembled supplied charge is positive on every
  production of every rule strictly below `R`, it is positive on every production of `R`.
* `UniformCostFamily` — a cost family on every type of rules (in one universe); the Diversity
  family as such is `UniformCostFamily.diversity` of
  `PricedGrammars.Diversity.DiversityTicket`.
* `stepFamily` — the step charge `1 + cost` as a cost family on one type of rules.
* `UniformCostFamily.IsLocal` — under any agreement of two productive skeletons on any
  two types of rules, the family's charges on corresponding productions of the two roots are equal.

## Main results

Component supplies and locality (definitional and structural lemmas):

* `CostFamily.ComponentSupply.charge_apply` — the family's charge is the assembled supplied
  charge, pointwise.
* `CostFamily.ComponentSupply.hasLocalTicket_of_hasSkeletonTicket` — a family that already
  has the skeleton ticket has the local ticket for every component supply.
* `UniformCostFamily.IsLocal.charge_eq_of_reach` — between productive skeletons, a local uniform
  family's charge agrees at every rule reachable from the rule of the agreement, in particular on
  every rule of its component.
* `stepFamily_charge`, `stepFamily_hasSkeletonTicket` — the step family charges the step charge
  and has the skeleton ticket.

The local ticket gives the ticket (a component supply with the local ticket):

* `CostFamily.ComponentSupply.isPositiveCharge_of_hasLocalTicket` — on every
  preconditioned, productive skeleton, the assembled supplied charge is positive.
* `CostFamily.ComponentSupply.hasSkeletonTicket_of_hasLocalTicket` — the family has the skeleton
  ticket; with `hasLocalTicket_of_hasSkeletonTicket`, the two tickets imply each other.
* `CostFamily.ComponentSupply.localTicket_priced` — the ticket together with the priced
  conclusions of the supplied pass on every skeleton of the ticket: the family's charge is the
  assembled supplied charge, the cut skeleton is productive, the pass is frozen from stage `|V|`
  on, the assembled result is a fixed point of the cut skeleton, and the cut skeleton's
  pricing output at the supplied charge and the frozen shares is positive and subcritical.

## Modeling decisions

* **A component supply describes how a family computes its charge**, one component at a time from
  the priced grammar below (the Diversity family's own, reading the solved charges below, is
  `diversityComponentSupply`). The local ticket is the ticket in the shape a component-at-a-time
  argument proves it.
* **The ticket is the skeleton ticket.** The local ticket is stated at the same skeletons as
  `CostFamily.HasSkeletonTicket`: preconditioned at a start rule, productive.
* **Components are indexed by their rules.** "At every component `C`" is "at every rule `R`",
  with `C` the component of `R`; "strictly below `C`" is `Condensation.StrictlyBelow G S R`, which
  is the same set for every rule of the component. On a preconditioned skeleton every production is
  active, so "every active production of `C`" is every production of every rule of `C`.
* **Induction on strictly below.** The local ticket is applied along the well-founded order
  `Condensation.StrictlyBelow` (`Condensation.strictlyBelow_induction`); no order of the components
  is chosen.
* **Positivity everywhere gives the active charge.** Positivity on every production is stronger
  than positivity on the productions reachable from the start, so no use of preconditioning is
  needed beyond the hypotheses of the local ticket.
* **The priced grammar below is read at the assembled data.** The supplied charge is the frozen
  one, `G.suppliedCharge supply m`, supplied from the assembled result of the supplied
  pass. "The priced grammar strictly below `C` is admissible" is read as: that charge is positive
  on every production of every rule strictly below `C`. The skeleton clause below `C` (productive)
  is inherited from the skeleton; the charge clause is the only one to ask.
* **Frozen shares are part of the supply.** A component-supplied charge is solved at some share
  vector and frozen; the supply names it per skeleton (the Diversity charge freezes at equal
  shares). The supplier reads a state of the cut skeleton (`X R = ℝ` in `ReadsBelow`): at the
  frozen shares the priced grammar below a component is a function of the solved charges below.
* **Agreement across types of rules.** The rules outside the reachable sub-skeletons may differ,
  in number as in content, so the two skeletons may live on different types of rules. The
  agreement is a bijection of the reachable rules (subtypes of `G.Reach R₀`, `G'.Reach R₀'`)
  with `R₀ ↦ R₀'`, and production bijections at every reachable rule transporting the
  multiplicity towards every reachable rule and preserving the surcharge field (the production
  data a data charge reads). A reference of a reachable rule is reachable, so every reference is
  transported; out-degrees are preserved because the production maps are bijections.
* **A family on every type of rules.** A cost family is a family on one type of rules, so
  comparing skeletons on two types needs a family on every type: `UniformCostFamily` gives one
  on every finite type with decidable equality in one universe.
* **Locality is stated at the rule of the agreement.** `IsLocal` asks the charge to agree on the
  productions of the root at which the agreement is given; agreement at every rule of the component
  of the root follows by restriction (every rule of the component is reachable from the root).
* **Locality among skeletons passing the charge-free clauses.** Both skeletons are asked to be
  productive; preconditioning is not asked, since a sub-skeleton reachable from
  a rule is compared, not a whole grammar at its start.

## Scope

Nothing here proves that a component-supplied family is local, that the Diversity family is local,
or that two agreeing skeletons have corresponding components, component systems, solved charges,
pricing outputs or component radii. No component supply is built here, and no statement says that
every family has one or that any particular family has the local ticket; the Diversity family's
supply reading the solved charges below a rule is `diversityComponentSupply` in
`DiversityComponentSupply`.

## Tags

cost family, component-supplied charge, local ticket, locality, agreement, reachable
sub-skeleton, supplied pass
-/

@[expose] public section
section ComponentSupplyLocality

namespace PricedGrammars

/-! ### Component-supplied cost families and the local ticket -/

namespace CostFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A **component supply** of a cost family `F`: on every skeleton `G`, frozen shares (a share
vector) and a supplier of charges from a state of the cut skeleton that reads below (the charge at
a rule depends only on the state's values at the rules strictly below it), such that the family's
charge is the assembled supplied charge at those shares. -/
structure ComponentSupply (F : CostFamily V) where
  /-- The shares at which the supplied charge of a skeleton is solved and frozen. -/
  shares : (G : Skeleton V) → G.ProdFun
  /-- The frozen shares form a share vector. -/
  shares_isShareVector : ∀ G : Skeleton V, G.IsShareVector (shares G)
  /-- The supplier of charges from a state of the cut skeleton. -/
  supply : (G : Skeleton V) → (V → ℝ) → G.ProdFun
  /-- The supplier reads below. -/
  readsBelow : ∀ G : Skeleton V, G.ReadsBelow (X := fun _ => ℝ) (supply G)
  /-- The family's charge is the assembled supplied charge at the frozen shares. -/
  charge_eq : ∀ G : Skeleton V, F.charge G = G.suppliedCharge (supply G) (shares G)

namespace ComponentSupply

variable {F : CostFamily V}

/-- The family's charge is the assembled supplied charge, pointwise. -/
theorem charge_apply (S : F.ComponentSupply) (G : Skeleton V) (R : V) (p : G.Production R) :
    F.charge G R p = G.suppliedCharge (S.supply G) (S.shares G) R p := by
  rw [S.charge_eq G]

/-- The **local ticket** of a component supply: on every skeleton preconditioned at a start rule
and productive, and at every rule `R` (every component, through its rules), if the assembled
supplied charge is positive on every production of every rule strictly below `R`, it is positive
on every production of `R`. -/
def HasLocalTicket (S : F.ComponentSupply) : Prop :=
  ∀ (G : Skeleton V) (s : V), G.IsPreconditioned s → G.Productive →
    ∀ R : V,
      (∀ T : V, Condensation.StrictlyBelow G T R → ∀ q : G.Production T,
        0 < G.suppliedCharge (S.supply G) (S.shares G) T q) →
      ∀ p : G.Production R, 0 < G.suppliedCharge (S.supply G) (S.shares G) R p

/-- A family with the skeleton ticket has the local ticket for every component supply: its
charge is already positive on every production of every such skeleton. -/
theorem hasLocalTicket_of_hasSkeletonTicket (S : F.ComponentSupply)
    (hF : F.HasSkeletonTicket) : S.HasLocalTicket := by
  intro G s hpre hprod R _ p
  rw [← S.charge_apply G R p]
  exact hF G s hpre hprod R (hpre R) p

end ComponentSupply

end CostFamily

/-! ### Cost families on every type of rules, and local cost families -/

universe u

/-- A **cost family on every type of rules**: a cost family on every finite type of rules with
decidable equality (all in one universe). The same family can then be read on skeletons whose
rules differ in number and content. -/
structure UniformCostFamily : Type (u + 1) where
  /-- The cost family on rules of type `V`. -/
  family : (V : Type u) → [Fintype V] → [DecidableEq V] → CostFamily V

/-- **The step family**: on every skeleton it charges the step charge `1 + cost`. -/
def stepFamily (V : Type*) [Fintype V] : CostFamily V where
  charge G := G.stepCharge

/-- The charge of the step family is the step charge. -/
@[simp]
theorem stepFamily_charge (V : Type*) [Fintype V] (G : Skeleton V) :
    (stepFamily V).charge G = G.stepCharge := rfl

namespace UniformCostFamily

/-- A cost family on every type of rules is **local** when its charge on the productions of a
rule reads only the sub-skeleton reachable from that rule: for any two productive skeletons, on
any two types of rules, that agree from `R` and `R'`, the charges on corresponding productions of
`R` and `R'` are equal. -/
def IsLocal (F : UniformCostFamily.{u}) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (V' : Type u) [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V'), G.Productive →
    G'.Productive → ∀ (R : V) (R' : V') (a : G.ReachAgreement G' R R') (p : G.Production R),
    (F.family V').charge G' R' (a.rootEquiv p) = (F.family V).charge G R p

/-- A local family's charge agrees at **every rule reachable** from the rule of the agreement, at
its image under the rule bijection, in particular on every rule of its component. Here `G` and `G'`
are productive. -/
theorem IsLocal.charge_eq_of_reach {F : UniformCostFamily.{u}} (hF : F.IsLocal)
    {V : Type u} [Fintype V] [DecidableEq V] {V' : Type u} [Fintype V'] [DecidableEq V']
    {G : Skeleton V} {G' : Skeleton V'} (hprod : G.Productive)
    (hprod' : G'.Productive) {R : V} {R' : V'}
    (a : G.ReachAgreement G' R R') {S : V} (hS : G.Reach R S) (p : G.Production S) :
    (F.family V').charge G' (a.ruleEquiv ⟨S, hS⟩).1 (a.productionEquiv ⟨S, hS⟩ p) =
      (F.family V).charge G S p := by
  have h := hF V V' G G' hprod hprod' S _ (a.restrict hS _ rfl) p
  rw [(a.restrict hS _ rfl).apply_rootEquiv ((F.family V').charge G')] at h
  exact h

end UniformCostFamily

/-- **The step family holds the skeleton ticket**: on every preconditioned, productive
skeleton and every start rule, the step charge `1 + cost` is positive on every active
production. -/
theorem stepFamily_hasSkeletonTicket (V : Type*) [Fintype V] : (PricedGrammars.stepFamily
    V).HasSkeletonTicket :=
  fun G s _ _ => G.isActiveCharge_stepCharge s

end PricedGrammars

end ComponentSupplyLocality

section LocalTicketAssembly

namespace PricedGrammars

namespace CostFamily

namespace ComponentSupply

variable {V : Type*} [Fintype V] [DecidableEq V] {F : CostFamily V}

/-- **The local ticket gives positivity everywhere**: on a preconditioned, productive
skeleton, induction up the condensation makes the assembled supplied charge positive on every
production. -/
theorem isPositiveCharge_of_hasLocalTicket (S : F.ComponentSupply) (hS : S.HasLocalTicket)
    (G : Skeleton V) (s : V) (hpre : G.IsPreconditioned s)
    (hprod : G.Productive) : G.IsPositiveCharge (G.suppliedCharge (S.supply G) (S.shares G)) :=
  Condensation.strictlyBelow_induction G
    (fun R ih => hS G s hpre hprod R ih)

/-- **The local ticket gives the skeleton ticket.** -/
theorem hasSkeletonTicket_of_hasLocalTicket (S : F.ComponentSupply) (hS : S.HasLocalTicket) :
    F.HasSkeletonTicket := by
  intro G s hpre hprod
  rw [S.charge_eq G]
  exact (S.isPositiveCharge_of_hasLocalTicket hS G s hpre hprod).isActiveCharge s

/-- **The assembled route**: a family with a component supply having the local ticket has the
skeleton ticket, and on every preconditioned, productive skeleton the supplied pass
prices its charge (the assembled supplied charge): the cut skeleton is productive, the pass is
frozen from stage `|V|` on, the assembled result is a fixed point of the cut skeleton at
the frozen shares, and the cut skeleton's pricing output at the supplied charge and the frozen
shares is positive and subcritical. -/
theorem localTicket_priced (S : F.ComponentSupply) (hS : S.HasLocalTicket) :
    F.HasSkeletonTicket ∧
    ∀ (G : Skeleton V) (s : V), G.IsPreconditioned s → G.Productive →
      F.charge G = G.suppliedCharge (S.supply G) (S.shares G) ∧
      (Condensation.cutGraph G).Productive ∧
      (∀ k, Fintype.card V ≤ k →
        G.suppliedPassStage (S.supply G) (S.shares G) k =
          G.suppliedChargedLfp (S.supply G) (S.shares G)) ∧
      (Condensation.cutGraph G).IsNonnegFixedPoint (G.suppliedCharge (S.supply G)
          (S.shares G))
        (S.shares G) (G.suppliedChargedLfp (S.supply G) (S.shares G)) ∧
      G.IsPositiveLaw ((Condensation.cutGraph G).pricingOutput
        (G.suppliedCharge (S.supply G) (S.shares G)) (S.shares G)
        (G.suppliedChargedLfp (S.supply G) (S.shares G))) ∧
      G.IsSubcriticalLaw ((Condensation.cutGraph G).pricingOutput
        (G.suppliedCharge (S.supply G) (S.shares G)) (S.shares G)
        (G.suppliedChargedLfp (S.supply G) (S.shares G))) :=
  ⟨S.hasSkeletonTicket_of_hasLocalTicket hS, fun G s hpre hprod =>
    have hpos := S.isPositiveCharge_of_hasLocalTicket hS G s hpre hprod
    ⟨S.charge_eq G, Condensation.cutGraph_productive G hprod,
      fun _ hk => G.suppliedPassStage_eq_suppliedChargedLfp (S.shares G) (S.readsBelow G) hk,
      G.isNonnegFixedPoint_suppliedChargedLfp hprod (S.shares_isShareVector G).1
        (S.readsBelow G) hpos,
      G.isPositiveLaw_suppliedPricingOutput hprod (S.shares G) (S.shares_isShareVector G)
        (S.supply G) (S.readsBelow G) hpos,
      G.isSubcriticalLaw_suppliedPricingOutput hprod (S.shares G) (S.shares_isShareVector G)
        (S.supply G) (S.readsBelow G) hpos⟩⟩

end ComponentSupply

end CostFamily

end PricedGrammars

end LocalTicketAssembly
