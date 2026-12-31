/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarCoarsening

/-!
# Refining a grammar by annotating references, and the split of one rule

A *split* refines a rule into context-distinguished copies. The context a copy
records is read off the *parent production*: an occurrence of the rule on the right-hand
side of a production is annotated, and every node filling that occurrence carries
the annotation. This file builds the refined grammar as an object.

The general construction takes the annotation itself as the datum: a
`RefLabeling` assigns to every reference of every production a fine rule lying
over the coarse rule referenced. The refined grammar keeps each fine rule's production
list equal to its coarse rule's — a copy carries the full production list of the
rule it copies — and gives a production the multiplicity, at each fine rule, of
the references the labelling sends there. Because the labelling partitions a coarse
production's references, the fine and coarse right-hand sides agree after forgetting
the annotation, which is exactly the arrow back onto the original grammar.

The named instance splits a single rule `A` by a feature on its parent
productions: the rule alphabet becomes "every rule other than `A`, plus one copy of `A`
per feature value". That is `splitGraph`.

## Main definitions

* `PricedGrammars.SplitGrammar.RefLabeling`, `…refineGraph`,
  `…refineCoarsening`: the general refinement and the arrow that forgets it.
* `PricedGrammars.SplitGrammar.SplitRule`, `…splitBase`, `…splitLabeling`,
  `…splitGraph`, `…splitCoarsening`: the split of a single rule by a feature on
  parent productions.

## Main results

* `forget_refine_injective` — **the annotation is recoverable**: the tree map
  `GrammarCoarsening.Coarsening.forget` of a refinement is injective, so a refinement destroys no
  information about a derivation. It is the coarsening whose production maps are the identity;
  the split's coarsening `splitCoarsening` is by definition the refinement's at its labelling.
* `card_refAt` — the references of a production to a rule number that rule's
  multiplicity.

## Modeling decisions

* **Refinement by reference labelling.** A grammar is a `Skeleton`; a refinement is a
  `RefLabeling` annotating every reference of every production with a fine rule over the
  rule referenced. Each fine rule keeps its base rule's production list and each production its
  cost; only the multiplicities are redistributed.
* **The split of one rule.** `splitGraph` is the labelling that sends each reference to the rule
  `A` to the copy named by a feature value and leaves every other reference on its own rule; the
  feature is an arbitrary function on references.
* **The arrow back.** `refineCoarsening` is a `GrammarCoarsening.Coarsening` from the fine
  grammar onto the base grammar.

## Scope

The file is structural. It says nothing about charges, solved charges, shares, laws,
productivity or subcriticality of the refined grammar. `forget_refine_injective` is injectivity
of the forgetful map on derivations only. A feature value that labels no reference gives a copy that
no production reaches; the construction keeps it and removes no unreachable rule.

## Implementation notes

* The feature is carried as a function on *all* references, read only at the
  references whose rule is the one being split. That is strictly more general than a
  function on the occurrences of the split rule and removes a transport along an
  equality of rules from every statement below.
* No hypothesis on the start rule appears: the annotation lives on references and a root stands
  at no reference, so a derivation may be rooted at any fine rule.

## Tags

grammar, refinement, split, coarsening, reference labelling
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SplitGrammar

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.GrammarCoarsening

variable {V : Type*} [Fintype V] {V' : Type*} [Fintype V'] [DecidableEq V']

/-! ### Refining by a reference labelling -/

/-- A **reference labelling**: an annotation of every reference of every production by
a fine rule lying over the rule referenced. -/
structure RefLabeling (G : Skeleton V) (V' : Type*) where
  /-- The rule a fine rule refines. -/
  base : V' → V
  /-- The fine rule a reference is annotated with. -/
  lab : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → V'
  /-- The annotation refines the rule referenced. -/
  lab_base : ∀ (R : V) (p : G.Production R) (x : Σ S : V, Fin (G.mult R p S)),
    base (lab R p x) = x.1

variable {G : Skeleton V}

/-- **The refined grammar.** Each fine rule carries the production list of the rule
it refines, and a production's multiplicity at a fine rule counts the references
the labelling sends there. -/
noncomputable def refineGraph (G : Skeleton V) (ℓ : RefLabeling G V') :
    Skeleton V' where
  Production := fun R' => G.Production (ℓ.base R')
  eFin := fun R' => G.eFin (ℓ.base R')
  nonempty := fun _ => inferInstance
  mult := fun R' p S' =>
    Fintype.card {x : Σ S : V, Fin (G.mult (ℓ.base R') p S) // ℓ.lab (ℓ.base R') p x = S'}
  cost := fun R' p => G.cost (ℓ.base R') p
  cost_nonneg := fun R' p => G.cost_nonneg (ℓ.base R') p

/-- The refined grammar's multiplicity counts the references the labelling sends to the
given fine rule. -/
@[simp] theorem refineGraph_mult (ℓ : RefLabeling G V') (R' : V')
    (p : (refineGraph G ℓ).Production R') (S' : V') :
    (refineGraph G ℓ).mult R' p S'
      = Fintype.card
          {x : Σ S : V, Fin (G.mult (ℓ.base R') p S) // ℓ.lab (ℓ.base R') p x = S'} := rfl

/-- **The arrow that forgets a refinement.** Its production maps are identities:
a fine rule's productions *are* the productions of the rule it refines. -/
noncomputable def refineCoarsening (G : Skeleton V) (ℓ : RefLabeling G V') :
    Coarsening (refineGraph G ℓ) G where
  vmap := ℓ.base
  emap := fun _ p => p
  ref := fun R' p => fiberFinEquiv (ℓ.lab (ℓ.base R') p)
  ref_fst := fun R' p x => ℓ.lab_base (ℓ.base R') p x

/-- The forgetting arrow sends a fine rule to the rule it refines. -/
@[simp] theorem refineCoarsening_vmap (ℓ : RefLabeling G V') (R' : V') :
    (refineCoarsening G ℓ).vmap R' = ℓ.base R' := rfl

/-- The forgetting arrow acts as the identity on productions. -/
@[simp] theorem refineCoarsening_emap (ℓ : RefLabeling G V') (R' : V')
    (p : (refineGraph G ℓ).Production R') : (refineCoarsening G ℓ).emap R' p = p := rfl

/-- **A refinement destroys no information about a derivation.** Its production
maps are injective, so the tree map is injective. -/
theorem forget_refine_injective (ℓ : RefLabeling G V') {R' : V'}
    (t₁ t₂ : (refineGraph G ℓ).Derivation R') :
    Coarsening.forget (refineCoarsening G ℓ) R' t₁ = Coarsening.forget
      (refineCoarsening G ℓ) R' t₂ → t₁ = t₂ :=
  Coarsening.forget_inj (refineCoarsening G ℓ) (fun _ _ _ h => h) t₁ t₂

/-! ### The references to a fixed rule -/

/-- A reference of a production to a named rule is an index below the multiplicity of that rule in
the production. -/
def refAtEquiv (G : Skeleton V) {R : V} (p : G.Production R) (S₀ : V) :
    {x : Σ S : V, Fin (G.mult R p S) // x.1 = S₀} ≃ Fin (G.mult R p S₀) where
  toFun := fun z => z.2 ▸ z.1.2
  invFun := fun i => ⟨⟨S₀, i⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨S, i⟩, rfl⟩
    rfl
  right_inv := fun _ => rfl

/-- The references of a production to a named rule are counted by that rule's
multiplicity. -/
theorem card_refAt [DecidableEq V] (G : Skeleton V) {R : V} (p : G.Production R) (S₀ : V) :
    Fintype.card {x : Σ S : V, Fin (G.mult R p S) // x.1 = S₀} = G.mult R p S₀ := by
  rw [Fintype.card_congr (refAtEquiv G p S₀), Fintype.card_fin]

/-! ### The split of one rule by a feature on parent productions -/

variable {F : Type*} [Fintype F] [DecidableEq F] [DecidableEq V]

/-- The rule alphabet of a split: every rule other than the one being split, plus
one copy of that rule per feature value. -/
abbrev SplitRule (V : Type*) (A : V) (F : Type*) : Type _ := {v : V // v ≠ A} ⊕ F

/-- The rule a split rule refines. -/
def splitBase (A : V) (F : Type*) : SplitRule V A F → V :=
  Sum.elim Subtype.val fun _ => A

omit [Fintype V] [DecidableEq V] in
/-- An unsplit rule refines itself. -/
@[simp] theorem splitBase_inl (A : V) (F : Type*) (v : {v : V // v ≠ A}) :
    splitBase A F (Sum.inl v) = v.1 := rfl

omit [Fintype V] [DecidableEq V] in
/-- Every copy of the split rule refines the split rule. -/
@[simp] theorem splitBase_inr (A : V) (F : Type*) (f : F) :
    splitBase A F (Sum.inr f : SplitRule V A F) = A := rfl

/-- The reference labelling of a split: a reference to the split rule is annotated
by its feature value, and every other reference keeps its own rule. -/
noncomputable def splitLabeling (G : Skeleton V) (A : V)
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    RefLabeling G (SplitRule V A F) where
  base := splitBase A F
  lab := fun R p x => if h : x.1 = A then Sum.inr (feat R p x) else Sum.inl ⟨x.1, h⟩
  lab_base := fun R p x => by
    by_cases h : x.1 = A
    · rw [dif_pos h, splitBase_inr, h]
    · rw [dif_neg h, splitBase_inl]

omit [Fintype F] [DecidableEq F] in
/-- The split's reference labelling refines a split rule to `splitBase`. -/
@[simp] theorem splitLabeling_base (G : Skeleton V) (A : V)
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (R' : SplitRule V A F) :
    (splitLabeling G A feat).base R' = splitBase A F R' := rfl

/-- **The split grammar** of the shape the theory uses: the split rule is replaced
by one copy per feature value, every occurrence of it is sent to the copy its
feature names, and each copy carries the split rule's full production list. -/
noncomputable def splitGraph (G : Skeleton V) (A : V)
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    Skeleton (SplitRule V A F) :=
  refineGraph G (splitLabeling G A feat)

/-- **The arrow that erases the annotation.** -/
noncomputable def splitCoarsening (G : Skeleton V) (A : V)
    (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    Coarsening (splitGraph G A feat) G :=
  refineCoarsening G (splitLabeling G A feat)

end SplitGrammar

end PricedGrammars
