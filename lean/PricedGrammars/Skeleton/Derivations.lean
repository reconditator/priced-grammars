/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth

/-!
# Complete derivations: absorbing ⟺ productive

Complete derivations as a genuine tree datatype, and the equivalence between
absorption and productivity.

## Main definitions

* `Skeleton.Derivation` — a complete derivation from `R`: a finite rooted
  tree; at every node a production is chosen and a sub-derivation is given for every reference
  occurrence (multiplicity counted by `Fin`); a node applying a production with no references
  ends a branch.
* `Skeleton.Absorbing` — a complete derivation exists from every rule.
* `Skeleton.IsProductive` — a rule with a complete derivation applying a production at every
  node.

## Main results

* `Skeleton.nonempty_derivation_iff` — rule by rule:
  a complete derivation from `R` exists iff `R` is productive.
* `Skeleton.absorbing_iff_productive` — `G` is absorbing iff `G`
  is productive.
* `RootConditioning.node_injective`, `RootConditioning.range_node_eq` — assembling an
  offspring into a derivation at a fixed production is injective, with image the set of derivations
  whose root takes that production; `Skeleton.rootedOffspringEquiv` packages this as an equivalence.
* `SingleReferenceStrata.oneOffspring_bijective`, `SingleReferenceStrata.offspring_subsingleton`
  (with `SingleReferenceStrata.nilOffspring`) — a production with a single reference has its
  offspring in bijection with the derivations of that reference; a production with none has exactly
  one offspring.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` over a finite rule type; a complete
  derivation is a finite derivation tree, with one sub-derivation for every reference
  occurrence (multiplicity counted). Derivations are data, not strings. The
  **offspring** of a node applying a production is its children: a family of sub-derivations, one
  from the referenced rule at every reference; a derivation rooted at the production is its
  offspring assembled.
* **No law.** No law, charge or share vector enters; the equivalences are about existence of
  derivations only.

## Scope

The file proves existence — a complete derivation from a rule exists exactly when the rule is
productive — and the decomposition of a derivation at its root production. It does not count
derivations, bound their sizes, or attach any probability to them.

## Implementation notes

Derivation *size* and the probabilistic derivation semantics are not defined here; they are
`DerivationLaw.derivSize` and `DerivationLaw.derivPMF`. The equivalence needs only
existence.

## Tags

skeleton, complete derivation, productivity, absorbing
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- A *complete derivation* from the rule `R`: a chosen production of `R` together with a complete
derivation from every reference occurrence; a production with no references ends the branch. The
type lives in the universe of the type `V` of rules: the `children` field quantifies over `V`. -/
inductive Derivation : V → Type _
  | node {R : V} (p : G.Production R)
      (children : ∀ S, Fin (G.mult R p S) → Derivation S) : Derivation R

/-- `G` is *absorbing* when a complete derivation exists from
every rule. -/
def Absorbing : Prop := ∀ R, Nonempty (G.Derivation R)

/-- Every complete derivation witnesses productivity (the `⇒` half of
`nonempty_derivation_iff`): induction on the height of the derivation. -/
lemma isProductive_of_derivation : ∀ {R : V}, G.Derivation R → G.IsProductive R
  | _, .node p children =>
      .step p fun S hS =>
        isProductive_of_derivation (children S ⟨0, Nat.pos_of_ne_zero hS⟩)

/-- Every productive rule admits a complete derivation (the `⇐` half of
`nonempty_derivation_iff`): induction on the productive depth, expanding the witness production
at every node. -/
lemma nonempty_derivation_of_isProductive {R : V} (h : G.IsProductive R) :
    Nonempty (G.Derivation R) := by
  induction h with
  | @step R p _ ih =>
      refine ⟨.node p fun S i => ?_⟩
      have hS : G.mult R p S ≠ 0 :=
        Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) i.2)
      exact Classical.choice (ih S hS)

/-- **Absorbing ⟺ productive, rule by rule.** A complete derivation from `R` exists
iff `R` is productive. -/
theorem nonempty_derivation_iff (R : V) :
    Nonempty (G.Derivation R) ↔ G.IsProductive R :=
  ⟨fun ⟨wlk⟩ => G.isProductive_of_derivation wlk,
   fun h => G.nonempty_derivation_of_isProductive h⟩

/-- **Absorbing ⟺ productive.** `G` is absorbing iff `G` is productive. -/
theorem absorbing_iff_productive : G.Absorbing ↔ G.Productive :=
  forall_congr' fun R => G.nonempty_derivation_iff R

end Skeleton

/-! ### Assembling an offspring at a fixed production -/

namespace RootConditioning

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Assembling an offspring into a derivation at a fixed production is injective. -/
theorem node_injective {R : V} (p : G.Production R) :
    Function.Injective
      (fun c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) =>
        (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)) := by
  intro c c' h
  simp only [Derivation.node.injEq, heq_eq_eq, true_and] at h
  funext x
  obtain ⟨S, i⟩ := x
  exact congrFun (congrFun h S) i

/-- The image of the assembly is exactly the event that the root applies the production. -/
theorem range_node_eq {R : V} (p : G.Production R) :
    Set.range
        (fun c : (∀ x : (Σ U : V, Fin (G.mult R p U)), G.Derivation x.1) =>
          (Derivation.node p (fun S i => c ⟨S, i⟩) : G.Derivation R)) =
      {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch} := by
  ext σ
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨ch, rfl⟩
    exact ⟨fun x => ch x.1 x.2, rfl⟩

end RootConditioning

namespace SingleReferenceStrata

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The offspring of a production with at most one reference -/

omit [DecidableEq V] in
/-- A production with no reference has at most one offspring (that it has one is the definition
`SingleReferenceStrata.nilOffspring`). -/
lemma offspring_subsingleton {R : V} {p : G.Production R} (hp : ∀ S, G.mult R p S = 0) :
    Subsingleton (∀ S, Fin (G.mult R p S) → G.Derivation S) :=
  ⟨fun a b => funext fun S => funext fun i => absurd i.isLt (by have := hp S; omega)⟩

omit [DecidableEq V] in
/-- The empty offspring of a production with no reference. -/
def nilOffspring {R : V} {p : G.Production R} (hp : ∀ S, G.mult R p S = 0) :
    ∀ S, Fin (G.mult R p S) → G.Derivation S :=
  fun S i => absurd i.isLt (by have := hp S; omega)

/-- The offspring of a production that references no rule but `T`: the one derivation `v` from `T`
at every occurrence of `T`. -/
def oneOffspring {R T : V} {p : G.Production R} (h0 : ∀ S, S ≠ T → G.mult R p S = 0)
    (v : G.Derivation T) : ∀ S, Fin (G.mult R p S) → G.Derivation S :=
  fun S i =>
    if hS : S = T then cast (congrArg G.Derivation hS.symm) v
    else absurd i.isLt (by have := h0 S hS; omega)

/-- The single reference of the offspring built from one derivation is that derivation. -/
lemma oneOffspring_self {R T : V} {p : G.Production R} (h0 : ∀ S, S ≠ T → G.mult R p S = 0)
    (v : G.Derivation T) (i : Fin (G.mult R p T)) : oneOffspring h0 v T i = v := by
  simp [oneOffspring]

/-- Reading an offspring from its single reference is a bijection. -/
lemma oneOffspring_bijective {R T : V} {p : G.Production R} (h1 : G.mult R p T = 1)
    (h0 : ∀ S, S ≠ T → G.mult R p S = 0) :
    Function.Bijective (oneOffspring (G := G) (p := p) h0) := by
  constructor
  · intro v w hvw
    have := congrFun (congrFun hvw T) ⟨0, by omega⟩
    rwa [oneOffspring_self, oneOffspring_self] at this
  · intro ch
    refine ⟨ch T ⟨0, by omega⟩, funext fun S => funext fun i => ?_⟩
    by_cases hS : S = T
    · subst hS
      rw [oneOffspring_self]
      exact congrArg _ (Fin.ext (by have := i.isLt; omega))
    · exact absurd i.isLt (by have := h0 S hS; omega)

/-! ### Sums and products over the references -/

omit [DecidableEq V] in
/-- A sum over the references of a production with a single reference to `T` is its value at
that reference. -/
lemma sum_oneOffspring {M : Type*} [AddCommMonoid M] {R T : V} {p : G.Production R}
    (h1 : G.mult R p T = 1) (h0 : ∀ S, S ≠ T → G.mult R p S = 0)
    (g : ∀ S, Fin (G.mult R p S) → M) :
    ∑ c : Σ S : V, Fin (G.mult R p S), g c.1 c.2 = g T ⟨0, by omega⟩ := by
  classical
  rw [Fintype.sum_sigma]
  refine (Finset.sum_eq_single T ?_ ?_).trans ?_
  · intro S _ hS
    have hempty : IsEmpty (Fin (G.mult R p S)) :=
      ⟨fun i => absurd i.isLt (by have := h0 S hS; omega)⟩
    simp
  · intro h; exact absurd (Finset.mem_univ T) h
  · have hsub : Subsingleton (Fin (G.mult R p T)) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact Finset.sum_eq_single _ (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun h => absurd (Finset.mem_univ _) h)

omit [DecidableEq V] in
/-- A product over the references of a production with a single reference to `T` is its value at
that reference. -/
lemma prod_oneOffspring {M : Type*} [CommMonoid M] {R T : V} {p : G.Production R}
    (h1 : G.mult R p T = 1) (h0 : ∀ S, S ≠ T → G.mult R p S = 0)
    (g : ∀ S, Fin (G.mult R p S) → M) :
    ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 c.2 = g T ⟨0, by omega⟩ := by
  classical
  rw [Fintype.prod_sigma]
  refine (Finset.prod_eq_single T ?_ ?_).trans ?_
  · intro S _ hS
    have hempty : IsEmpty (Fin (G.mult R p S)) :=
      ⟨fun i => absurd i.isLt (by have := h0 S hS; omega)⟩
    simp
  · intro h; exact absurd (Finset.mem_univ T) h
  · have hsub : Subsingleton (Fin (G.mult R p T)) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    exact Finset.prod_eq_single _ (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun h => absurd (Finset.mem_univ _) h)

end SingleReferenceStrata

/-- **The derivations rooted at a production are its offspring**: a family of derivations, one
from the referenced rule at every reference of `p`, assembles into the derivation rooted at `p`. -/
noncomputable def Skeleton.rootedOffspringEquiv {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {R : V} (p : G.Production R) : ((x : (U : V) ×
        Fin
    (G.mult R p U)) → G.Derivation x.fst) ≃ { τ // ∃ ch, τ =
    PricedGrammars.Skeleton.Derivation.node p ch } :=
  (Equiv.ofInjective _ (RootConditioning.node_injective p)).trans
    (Equiv.setCongr (RootConditioning.range_node_eq p))

end PricedGrammars
