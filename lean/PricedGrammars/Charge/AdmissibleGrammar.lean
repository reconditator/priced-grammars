/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# Admissibility read off a charge, and the entry ticket of a cost family

A grammar is admissible when its skeleton is preconditioned at the start rule and is productive,
and its charge is positive on every active production. This file names that three-clause
predicate and states the skeleton ticket of a cost family: its charge is positive on
every active production of every skeleton passing the two charge-free clauses.

## Main definitions

* `Skeleton.IsAdmissibleGrammar` — the three admissibility clauses: preconditioned, productive,
  and a charge positive on every active production.
* `Skeleton.IsAdmissibleSkeleton` — admissible at some charge.
* `CostFamily.HasSkeletonTicket` — the entry ticket of a cost family.

## Main results

* `Skeleton.IsAdmissibleGrammar.charge_pos` — under preconditioning the charge of an
  admissible grammar is positive on every production.
* `CostFamily.HasSkeletonTicket.isAdmissibleGrammar` — with the ticket, every
  preconditioned, productive skeleton is an admissible grammar at the family's charge.
* `Skeleton.exists_isAdmissibleGrammar` — a preconditioned, productive skeleton is
  admissible at some charge.
* `Skeleton.IsAdmissibleGrammar.of_isPositiveCharge` — a grammar admissible at one charge is
  admissible at every charge positive on every production.

## Modeling decisions

* **Three clauses, one about the charge.** `IsAdmissibleGrammar` reads the skeleton, the start rule
  and the charge only; positivity of the charge on the active productions is the one charge clause.
* **Preconditioning is what makes every production active.** Positivity is asked on the
  productions of rules reachable from the start; under `IsPreconditioned` that is every rule,
  which is what turns positivity on the active productions into positivity everywhere.
* **Cost families elsewhere.** The Diversity family and its ticket are in
  `PricedGrammars.Diversity.DiversityTicket`; admissibility under a re-charge `γ·e^h`
  is `Recharge.isAdmissibleGrammar_rechargedCharge` of
  `PricedGrammars.Pricing.ChargeReadoutRecharge`.

## Scope

Nothing here decides any admissibility clause, or relates admissibility to the existence of a fixed
point, a pricing or a derivation law, and no cost family is registered here.

## Tags

grammar, admissibility, charge, cost family, entry ticket
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Admissibility read off a charge -/

/-- An **admissible grammar**, read off the charge alone: every rule is reachable from the start
rule `s`, every rule is productive, and the charge `γ` is strictly positive on every active
production. -/
structure IsAdmissibleGrammar (s : V) (γ : G.ProdFun) : Prop where
  /-- Every rule is reachable from `s`. -/
  preconditioned : G.IsPreconditioned s
  /-- Every rule is productive. -/
  productive : G.Productive
  /-- The charge is positive on every active production. -/
  activeCharge : G.IsActiveCharge s γ

/-- Under preconditioning every production is active, so the charge of an admissible grammar is
positive on every production of every rule. -/
theorem IsAdmissibleGrammar.charge_pos {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (h : G.IsAdmissibleGrammar s γ) (R : V) (p : G.Production R) : 0 < γ R p :=
  h.activeCharge R (h.preconditioned R) p

/-- **The skeleton is admissible from a start**: some charge makes `Skeleton.IsAdmissibleGrammar`
hold. By `Skeleton.exists_isAdmissibleGrammar` this says that `G` is preconditioned at `s` and
productive. -/
def IsAdmissibleSkeleton (s : V) : Prop :=
  ∃ γ : G.ProdFun, G.IsAdmissibleGrammar s γ

end Skeleton

/-! ### The skeleton ticket of a cost family -/

namespace CostFamily

variable {V : Type*} [Fintype V] {F : CostFamily V}

/-- The **skeleton ticket** of a cost family: on every preconditioned, productive skeleton, the
family's charge is positive on every active production: the entry ticket of the cost-family
contract, stated on the charge-free admissibility clauses alone. -/
def HasSkeletonTicket (F : CostFamily V) : Prop :=
  ∀ (G : Skeleton V) (s : V), G.IsPreconditioned s → G.Productive →
    G.IsActiveCharge s (F.charge G)

/-- With a skeleton ticket, every preconditioned, productive skeleton is an admissible
grammar at the family's charge. -/
theorem HasSkeletonTicket.isAdmissibleGrammar (h : F.HasSkeletonTicket) {G : Skeleton V}
    {s : V} (hpre : G.IsPreconditioned s) (hprod : G.Productive) :
    G.IsAdmissibleGrammar s (F.charge G) :=
  ⟨hpre, hprod, h G s hpre hprod⟩

end CostFamily

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- **A skeleton preconditioned at a start and productive is admissible at some charge**
(the unit charge). -/
theorem Skeleton.exists_isAdmissibleGrammar {W : Type*} [Fintype W]
    {H : PricedGrammars.Skeleton W} {r : W}
    (hpre : H.IsPreconditioned r) (hG : H.Productive) : ∃ γ, H.IsAdmissibleGrammar r γ :=
  ⟨fun _ _ => 1, ⟨hpre, hG, IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) r⟩⟩

open MeasureTheory in
open scoped ENNReal in
/-- **Admissibility moves to any positive charge.** The grammar clauses of admissibility do not
read the charge, and a charge positive on every production is active. -/
theorem Skeleton.IsAdmissibleGrammar.of_isPositiveCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ γ' : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hγ' : G.IsPositiveCharge γ') : G.IsAdmissibleGrammar s γ' :=
  ⟨hadm.preconditioned, hadm.productive, hγ'.isActiveCharge s⟩

end PricedGrammars
