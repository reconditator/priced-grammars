/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Skeleton

/-!
# Components of a countable skeleton, their order, and class WF

Two rules of a countable skeleton lie in the same *component* when each reaches the other in the
dependency relation (reach is reflexive, so every rule lies in its own component). The components
form a type, ordered by reach: a component lies *below* another when it is reached from it. This
order is a partial order (the condensation). The *downward closure* of a component is the set of
rules reached from it. A skeleton is in *class WF* when every component is finite and there is no
infinite strictly descending chain of components; on finitely many rules every skeleton is.

## Main definitions

* `CountableSkeleton.component` — the component of a rule, a set of rules.
* `CountableSkeleton.componentSetoid` — mutual reach, an equivalence relation on the rules.
* `CountableSkeleton.Component` — the type of components, with `CountableSkeleton.toComponent`.
* `CountableSkeleton.Component.rules`, `CountableSkeleton.Component.downClosure` — the rules of a
  component and the rules below it.
* `CountableSkeleton.IsClassWF` — class WF.

## Main results

* `CountableSkeleton.toComponent_eq_toComponent_iff` — two rules have one component iff they
  reach each other.
* `CountableSkeleton.toComponent_le_toComponent_iff` — the component of `R` lies below that of
  `S` iff `S` reaches `R`; the components carry a partial order (an instance).
* `CountableSkeleton.Component.rules_toComponent`,
  `CountableSkeleton.Component.downClosure_toComponent` — the rules of the component of `R` are
  its component, and the rules below it are the rules `R` reaches.
* `CountableSkeleton.isClassWF_of_finite` — with finitely many rules every skeleton is in
  class WF.

## Modeling decisions

* **The skeleton's dependency relation.** Components are those of the dependency relation of the
  skeleton (`CountableSkeleton.Refs`, reflexive-transitive reach), not of a law's mean matrix; for
  a strictly positive law the two agree (`CountableSkeleton.meanMatrix_ne_zero_iff_refs`).
* **Below means reached from.** `C ≤ D` when `D` reaches `C`, so a descending chain follows the
  references; class WF asks the strict order `<` to be well founded (`WellFoundedLT`).
* **Components as a quotient.** `Component` is the quotient of the rules by mutual reach; a
  component's rules are recovered by `Component.rules`, and every component is the component of
  one of its rules by `Quotient.exists_rep`.

## Scope

Nothing here relates components to laws, to the charged operator or to finishing. The condensation
is not given a graph structure beyond its order; bounded blocks at a rule set and the
two-mechanisms dichotomy are not defined or proved.

## Tags

countable skeleton, component, strongly connected component, condensation, well-founded
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The component of a rule** `R`: the rules `S` such that `R` reaches `S` and `S` reaches `R`.
It contains `R`. -/
def component (R : V) : Set V := {S | G.Reach R S ∧ G.Reach S R}

/-- **Mutual reach**, the equivalence relation whose classes are the components. -/
def componentSetoid : Setoid V where
  r R S := G.Reach R S ∧ G.Reach S R
  iseqv := ⟨fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩,
    fun h => ⟨h.2, h.1⟩, fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- **The components** of a skeleton: the classes of rules under mutual reach. -/
def Component : Type _ := Quotient G.componentSetoid

/-- The component of a rule, as an element of the type of components. -/
def toComponent (R : V) : G.Component := Quotient.mk G.componentSetoid R

variable {G}

theorem mem_component_iff {R S : V} : S ∈ G.component R ↔ G.Reach R S ∧ G.Reach S R := Iff.rfl

theorem self_mem_component (R : V) : R ∈ G.component R :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- Two rules have one component iff they reach each other. -/
theorem toComponent_eq_toComponent_iff {R S : V} :
    G.toComponent R = G.toComponent S ↔ S ∈ G.component R :=
  Quotient.eq (r := G.componentSetoid)

/-- **The order on components**: `C ≤ D` when a rule of `D` reaches a rule of `C` (so every rule of
`D` reaches every rule of `C`), i.e. `C` lies below `D`. -/
instance : PartialOrder G.Component where
  le C D := Quotient.liftOn₂ C D (fun R S => G.Reach S R) fun _ _ _ _ h₁ h₂ =>
    propext ⟨fun h => h₂.2.trans (h.trans h₁.1), fun h => h₂.1.trans (h.trans h₁.2)⟩
  le_refl C := Quotient.inductionOn C fun _ => Relation.ReflTransGen.refl
  le_trans C D E := Quotient.inductionOn₃ C D E fun _ _ _ h₁ h₂ => h₂.trans h₁
  le_antisymm C D := Quotient.inductionOn₂ C D fun _ _ h₁ h₂ => Quotient.sound ⟨h₂, h₁⟩

/-- The component of `R` lies below the component of `S` iff `S` reaches `R`. -/
theorem toComponent_le_toComponent_iff {R S : V} :
    G.toComponent R ≤ G.toComponent S ↔ G.Reach S R := Iff.rfl

/-- **The rules of a component.** -/
def Component.rules (C : G.Component) : Set V := {R | G.toComponent R = C}

/-- **The downward closure of a component**: the rules whose component lies below it, i.e. the
rules reached from it. -/
def Component.downClosure (C : G.Component) : Set V := {R | G.toComponent R ≤ C}

/-- The rules of the component of `R` are its component. -/
theorem Component.rules_toComponent (R : V) : (G.toComponent R).rules = G.component R := by
  ext S
  exact toComponent_eq_toComponent_iff.trans ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The downward closure of the component of `R` is the set of rules `R` reaches. -/
theorem Component.downClosure_toComponent (R : V) :
    (G.toComponent R).downClosure = G.reachSet R := by
  ext S
  exact toComponent_le_toComponent_iff

variable (G)

/-- A skeleton is in **class WF** when every component is finite and there is no infinite strictly
descending chain of components (the order on components is well founded). -/
def IsClassWF : Prop := (∀ R, (G.component R).Finite) ∧ WellFoundedLT G.Component

/-- **With finitely many rules every skeleton is in class WF.** -/
theorem isClassWF_of_finite [Finite V] : G.IsClassWF := by
  refine ⟨fun R => Set.toFinite _, ?_⟩
  have : Finite G.Component := Quotient.finite _
  infer_instance

end CountableSkeleton

end PricedGrammars

end
