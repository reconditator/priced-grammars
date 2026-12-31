/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Skeleton.GrammarCoarsening

/-!
# Naming invariance, merge invariance, and the contract of a cost family

A cost family is admitted when, beside its ticket, it is local, naming invariant and merge
invariant. Locality is defined in `LocalFamilyTicket` (`UniformCostFamily.IsLocal`). This file names
the two other clauses and the contract as one predicate.

*Naming invariance* compares two isomorphic skeletons: bijections of the rules and of the
productions carrying the start to the start, each rule's productions to its image's, and each
production's references and surcharge field to its image's. The family must charge
corresponding productions identically.

*Merge invariance* compares a skeleton with a merge of it: a surjective rule map, the start
alone over the start, with, at every rule, a bijection of its productions onto those of the
image rule that identifies a production only with its relabelled equal (same surcharge field,
each reference relabelled by the rule map). The merge *fuses no components* when the
rule map induces a bijection of the components of the two dependency graphs. The family must charge
every production as its image, for every merge fusing no components.

A skeleton on `Option V` of which preconditioning at `some s` prunes the fresh rule `none` and no
other rule is isomorphic, with starts, to a skeleton on `V` whose productions match those of the
`some` rules.

## Main definitions

The isomorphisms of skeletons with starts `Skeleton.SkeletonIso` (rule bijection sending
start to start, production bijections, multiplicities and surcharge fields transported) and the
merges `Skeleton.SkeletonMerge` (a coarsening, `GrammarCoarsening.Coarsening`, with
surjective rule map, the start alone over the image start, bijective production maps and the
surcharge field kept) are in `PricedGrammars.Skeleton.GrammarIso`, with the
lemmas `Skeleton.SkeletonIso.reach_map`, `Skeleton.SkeletonIso.reach_map_iff` (an
isomorphism matches reachability), `Skeleton.SkeletonIso.toReachAgreement` (an
isomorphism is an agreement from every rule and its image) and `Skeleton.SkeletonIso.trans`
(the composite of two isomorphisms of skeletons with starts).

* `Skeleton.SkeletonMerge.FusesNoComponents` — a rule lies in the component of another
  exactly when its image lies in the component of the other's image.
* `UniformCostFamily.IsNamingInvariant`, `UniformCostFamily.IsMergeInvariant` — the two
  invariance clauses of the contract, among productive skeletons.
* `UniformCostFamily.HasSkeletonTickets` — the skeleton ticket on every type of rules.
* `UniformCostFamily.SatisfiesContract` — the full contract: ticket on every type of rules,
  locality, naming invariance and merge invariance.
* `UniformCostFamily.step` — the step family on every type of rules.
* `Skeleton.optionPreconditionSkeletonIso` — a skeleton on `Option V` preconditioned at
  `some s`, when `none` is unreachable from `some s` and every `some T` is reachable, as an
  isomorphism of skeletons with starts onto `G`, given production bijections keeping references
  and surcharges.

## Main results

* `UniformCostFamily.IsLocal.isNamingInvariant` — **every local family is naming invariant**.
* `UniformCostFamily.step_isLocal`, `UniformCostFamily.step_isMergeInvariant`,
  `UniformCostFamily.step_satisfiesContract` — the step family is local and merge invariant, so it
  satisfies the contract.

The fact it reads — an isomorphism of skeletons with starts carries which rules a rule
references (`Skeleton.SkeletonIso.exists_mult_ne_zero_iff`) — is proved in
`PricedGrammars.Skeleton.GrammarIso`.

## Modeling decisions

* **Production data is the surcharge field.** The skeleton carries references (multiplicity
  rows) and a surcharge field per production; tokens are not part of the grammar model. An
  isomorphism and a merge keep the surcharge field and transport the references; that is all
  the production data there is to keep.
* **References one by one.** For an isomorphism, multiplicities are transported through the
  rule bijection. For a merge, the references of a production and of its image correspond
  through the reference bijection of the underlying coarsening, respecting the rule map; this is
  the relabelling of references by the rule map.
* **Reuse of the coarsening.** A merge extends the `GrammarCoarsening.Coarsening`
  (fine grammar as source) by exactly the clauses the merge adds: rule surjectivity, the start
  fiber, bijective production maps and the kept surcharge field. The grammar
  isomorphism `GrammarIso.Iso` is not reused: it lives on `Type` only, carries no start and
  does not keep the surcharge field, so it cannot state naming invariance of a family that
  reads the surcharge.
* **Components through their rules.** "The rule map induces a bijection of the components" is:
  for all rules `R`, `S`, `S` lies in the component of `R` iff `ψ S` lies in the component of `ψ R`.
  This makes the induced map on components well defined and injective; it is onto because `ψ` is.
* **Charge-free clause: productive.** Both invariance clauses are asked among
  productive skeletons, as locality is. Preconditioning at the start is not asked:
  the clauses are then stronger than on preconditioned skeletons alone. The start is carried
  by both notions.
* **Frozen supplied charge.** A family's charge is read as the family gives it (for a
  component-supplied family, the charge frozen at its supply's shares); no share vector is
  quantified at the family level.

## Scope

Merge invariance is proved here for the step family alone (the Diversity family's is
`UniformCostFamily.diversity_isMergeInvariant`, in `DiversityLocality`). Nothing here proves that a
merge preserves productivity, nor that an isomorphism is a merge. Naming
invariance of a local family is proved; merge invariance is not derived from locality.

## Tags

cost family, naming invariance, merge invariance, isomorphism, merge, contract
-/

@[expose] public section

namespace PricedGrammars

universe u v

namespace Skeleton

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V']

namespace SkeletonMerge

variable {G : Skeleton V} {G' : Skeleton V'} {s : V} {s' : V'}

/-- A merge **fuses no components** when its rule map induces a bijection of the components of the
two dependency graphs: a rule lies in the component of another exactly when its image lies in the
component of the other's image. -/
def FusesNoComponents [DecidableEq V] [DecidableEq V'] (μ : G.SkeletonMerge G' s s') : Prop :=
  ∀ R S : V, S ∈ Condensation.component G R ↔ μ.vmap S ∈ Condensation.component G' (μ.vmap R)

end SkeletonMerge

end Skeleton

/-! ### The invariance clauses and the contract -/

namespace UniformCostFamily

/-- A cost family on every type of rules is **naming invariant** when it charges isomorphic
skeletons identically on corresponding productions: for any two productive skeletons on any two
types of rules and any isomorphism between them, the charge of the image of a production is the
charge of the production. -/
def IsNamingInvariant (F : UniformCostFamily.{u}) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (V' : Type u) [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (s : V) (s' : V'),
    G.Productive → G'.Productive →
    ∀ (e : G.SkeletonIso G' s s') (R : V) (p : G.Production R),
    (F.family V').charge G' (e.ruleEquiv R) (e.productionEquiv R p) = (F.family V).charge G R p

/-- A cost family on every type of rules is **merge invariant** when, for every merge fusing no
components between two productive skeletons on any two types of rules, it charges every
production as its image. -/
def IsMergeInvariant (F : UniformCostFamily.{u}) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (V' : Type u) [Fintype V'] [DecidableEq V']
    (G : Skeleton V) (G' : Skeleton V') (s : V) (s' : V'),
    G.Productive → G'.Productive →
    ∀ μ : G.SkeletonMerge G' s s', μ.FusesNoComponents → ∀ (R : V) (p : G.Production R),
    (F.family V').charge G' (μ.vmap R) (μ.emap R p) = (F.family V).charge G R p

/-- A cost family on every type of rules **has the skeleton ticket on every type of rules**. -/
def HasSkeletonTickets (F : UniformCostFamily.{u}) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V], (F.family V).HasSkeletonTicket

/-- A cost family on every type of rules **satisfies the contract** of a cost family: it has
the skeleton ticket on every type of rules, and it is local, naming invariant and merge
invariant. -/
structure SatisfiesContract (F : UniformCostFamily.{u}) : Prop where
  /-- The skeleton ticket on every type of rules. -/
  ticket : F.HasSkeletonTickets
  /-- Locality. -/
  isLocal : F.IsLocal
  /-- Naming invariance. -/
  isNamingInvariant : F.IsNamingInvariant
  /-- Merge invariance. -/
  isMergeInvariant : F.IsMergeInvariant

/-- **Every local family is naming invariant**: an isomorphism is an agreement from every rule
and its image. -/
theorem IsLocal.isNamingInvariant {F : UniformCostFamily.{u}} (hF : F.IsLocal) :
    F.IsNamingInvariant := by
  intro V _ _ V' _ _ G G' s s' hprod hprod' e R p
  exact hF V V' G G' hprod hprod' R (e.ruleEquiv R) (e.toReachAgreement R) p

/-! ### The step family satisfies the contract -/

/-- **The step family on every type of rules**: on every skeleton it charges the step charge
`1 + cost`. -/
def step : UniformCostFamily.{u} where
  family V _ _ := stepFamily V

/-- **The step family is local**: the step charge of a production is read off its surcharge, which
an agreement of the reachable sub-skeletons preserves. -/
theorem step_isLocal : step.{u}.IsLocal := by
  intro V _ _ V' _ _ G G' _ _ R R' a p
  change G'.stepCharge R' (a.rootEquiv p) = G.stepCharge R p
  rw [a.apply_rootEquiv G'.stepCharge]
  exact congrArg (1 + ·) (a.cost_eq (G.reachRoot R) p)

/-- **The step family is merge invariant**: a merge keeps the surcharge of every production, so the
step charge of a production is the step charge of its image. -/
theorem step_isMergeInvariant : step.{u}.IsMergeInvariant := by
  intro V _ _ V' _ _ G G' s s' _ _ μ _ R p
  exact congrArg (1 + ·) (μ.cost_eq R p)

/-- **The step family satisfies the contract of a cost family**: ticket, locality, naming invariance
and merge invariance. -/
theorem step_satisfiesContract : step.{u}.SatisfiesContract :=
  ⟨fun V _ _ => stepFamily_hasSkeletonTicket V, step_isLocal, step_isLocal.isNamingInvariant,
    step_isMergeInvariant⟩

end UniformCostFamily

/-- **An `Option` skeleton pruned of its fresh rule is the old skeleton.** A skeleton on `Option V`
preconditioned at `some s`, when `none` is unreachable from `some s` and every `some T` is
reachable, is isomorphic to `G` with starts `reachStart (some s)` and `s`: the rule `some T` goes
to `T`, and its productions go through a given bijection keeping references and surcharges. -/
noncomputable def Skeleton.optionPreconditionSkeletonIso {V : Type} [Fintype V]
    (M : PricedGrammars.Skeleton (Option V))
    (G : PricedGrammars.Skeleton V) (s : V)
    (hnone : Option.none ∉ M.reachSet (Option.some s))
    (hsome : ∀ (T : V), Option.some T ∈ M.reachSet (Option.some s))
    (φ : (T : V) → M.Production (Option.some T) ≃ G.Production T)
    (hmult : ∀ (T : V) (e : M.Production (Option.some T)) (S : V),
      G.mult T ((φ T : M.Production (Option.some T) → G.Production T) e) S =
        M.mult (Option.some T) e (Option.some S))
    (hcost : ∀ (T : V) (e : M.Production (Option.some T)),
      G.cost T ((φ T : M.Production (Option.some T) → G.Production T) e) = M.cost (Option.some T) e)
          :
    (M.precondition (Option.some s)).SkeletonIso G (M.reachStart (Option.some s)) s where
  ruleEquiv :=
    { toFun := fun r => r.1.get (Option.ne_none_iff_isSome.1 fun h => hnone (h ▸ r.2))
      invFun := fun T => ⟨some T, hsome T⟩
      left_inv := fun r => Subtype.ext (Option.some_get _)
      right_inv := fun _ => rfl }
  ruleEquiv_start := rfl
  productionEquiv
    | ⟨none, hr⟩ => absurd hr hnone
    | ⟨some T, _⟩ => φ T
  mult_eq := by
    rintro ⟨_ | T, hr⟩ e ⟨_ | S, hS⟩
    · exact absurd hr hnone
    · exact absurd hr hnone
    · exact absurd hS hnone
    · exact hmult T e S
  cost_eq := by
    rintro ⟨_ | T, hr⟩ e
    · exact absurd hr hnone
    · exact hcost T e

end PricedGrammars
