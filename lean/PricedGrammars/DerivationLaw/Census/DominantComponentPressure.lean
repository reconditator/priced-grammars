/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Skeleton.ComponentDepth

/-!
# The pressure of a cyclic component, and the dominant component at an order

The growth rate of the derivation strata is read from a start rule. A cyclic component of the
dependency graph is read at its own rules: the **pressure of the component** at an order is the
supremum, over the rules of the component, of the pressure read at that rule. At an order, a
component is **dominant** from a start when it has a rule the start reaches (the start itself
counting) and its component pressure is the pressure from the start, and **lowest dominant** when
moreover no component strictly below it in the condensation is dominant. Every dominant component
has a lowest dominant component at or below it, by descent on the depth of a component in the
condensation.

## Main definitions

* `Skeleton.componentPressure` — the supremum over the rules of a cyclic component of the
  pressure read at that rule, in `EReal`.
* `Skeleton.IsDominantComponent`, `Skeleton.IsLowestDominantComponent` — a cyclic
  component reachable from the start whose component pressure is the pressure from the start, and
  one with no dominant component strictly below it.

## Main results

* `Skeleton.pressure_le_componentPressure`, `Skeleton.componentPressure_le` — the
  component pressure bounds the pressure at every rule of the component, and is the least such
  bound.
* `Skeleton.exists_isLowestDominantComponent` — from a dominant component one descends, by the
  depth of the component in the condensation, to a lowest dominant component.

## Modeling decisions

* **The law is measured, not changed.** Every object is read off the strata of the law of rows
  `Q` taken as a hypothesis and off the dependency graph; no law is indexed by the order.
* **The component pressure is a supremum, not a representative.** `componentPressure` is the
  supremum over the rules of the component of the per-rule `pressure`. `EReal` is a complete linear
  order, so the supremum is canonical and no rule of the component has to be chosen — the component
  has no distinguished rule and no order on the rules is available. JUNK VALUE `⊥` on an empty set
  of rules (never for a cyclic component, which is nonempty). That the pressure is the same at every
  rule of a cyclic component, so that the supremum is that common value, is a theorem and is not
  proved here.
* **Dominance carries reachability.** `IsDominantComponent` asks that some rule of the component lie
  in the down-closure of the start (the start itself included), as well as the equality of the
  component pressure with the pressure from the start. Nothing here decides dominance: an equality
  of two `EReal` limit superiors has no decision procedure and none is used.
* **Below is the below of the condensation.** `IsLowestDominantComponent` quantifies over
  the `Skeleton.CycBelow`, one rule of one component strictly below one rule of the other,
  and the descent is on the `Skeleton.cycDepth`, the number of components transitively
  below.

## Scope

Not proved here: that the component pressure is the same at every rule of a cyclic component; that
the pressure from a start is the supremum, or the maximum, of the component pressures of the
components it reaches; that a dominant component exists whenever a cyclic component is reachable
(the descent proved here starts from a dominant component that is given); that a lowest dominant
component is unique — two incomparable ones may both be lowest; that the strata converge along any
set of sizes. Nothing here relates the component pressure to a spectral radius, to a component
radius or to the discovery exponent.

## Tags

cyclic component, pressure, dominant component, condensation, descent
-/

@[expose] public section

namespace PricedGrammars

/-! ### A real power of a strictly positive reading -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The pressure of a cyclic component -/

/-- **The pressure of a cyclic component** `C` at an order `β` under rows `Q`: the supremum, over
the rules of `C`, of the pressure read at that rule. The supremum is taken in `EReal`, a complete
linear order, so no rule of the component has to be chosen. JUNK VALUE `⊥` when `C` has no rule
(never for a cyclic component). -/
noncomputable def componentPressure (G : Skeleton V) (Q : G.ProdFun) (C : G.CycComponent)
    (β : ℝ) : EReal :=
  ⨆ R ∈ C.1, G.pressure Q R β

variable {G : Skeleton V}

/-- Unfolding the pressure of a cyclic component. -/
theorem componentPressure_eq (Q : G.ProdFun) (C : G.CycComponent) (β : ℝ) :
    G.componentPressure Q C β = ⨆ R ∈ C.1, G.pressure Q R β := rfl

/-- The pressure at a rule of a cyclic component is at most the pressure of the component. -/
theorem pressure_le_componentPressure (Q : G.ProdFun) {C : G.CycComponent} {R : V} (hR : R ∈ C.1)
    (β : ℝ) : G.pressure Q R β ≤ G.componentPressure Q C β :=
  le_iSup₂ (f := fun R (_ : R ∈ C.1) => G.pressure Q R β) R hR

/-- The pressure of a cyclic component is the least bound of the pressures at its rules. -/
theorem componentPressure_le (Q : G.ProdFun) {C : G.CycComponent} {β : ℝ} {x : EReal}
    (h : ∀ R ∈ C.1, G.pressure Q R β ≤ x) : G.componentPressure Q C β ≤ x :=
  iSup₂_le h

/-! ### The dominant component at an order -/

/-- **A dominant component** at the order `β` from the start `s`: a cyclic component with a rule in
the down-closure of `s` (the start itself included) whose component pressure is the pressure from
`s`. -/
def IsDominantComponent (G : Skeleton V) (Q : G.ProdFun) (s : V) (C : G.CycComponent) (β : ℝ)
    :
    Prop :=
  (∃ R ∈ C.1, R ∈ Condensation.downClosure G s) ∧
    G.componentPressure Q C β = G.pressure Q s β

/-- **A lowest dominant component** at the order `β` from the start `s`: a dominant component below
which, in the condensation, no component is dominant. -/
def IsLowestDominantComponent (G : Skeleton V) (Q : G.ProdFun) (s : V) (C : G.CycComponent)
    (β : ℝ) : Prop :=
  G.IsDominantComponent Q s C β ∧ ∀ D : G.CycComponent, G.CycBelow D C → ¬ G.IsDominantComponent Q s
      D β

/-- **Descent to a lowest dominant component**: a dominant component either is lowest dominant or
lies above a dominant component of strictly smaller depth in the condensation, so a lowest dominant
component exists whenever a dominant component does. -/
theorem exists_isLowestDominantComponent (Q : G.ProdFun) (s : V) (β : ℝ) {C : G.CycComponent}
    (hC : G.IsDominantComponent Q s C β) : ∃ D : G.CycComponent, G.IsLowestDominantComponent Q s D β
        := by
  classical
  have key : ∀ n : ℕ, ∀ E : G.CycComponent, G.cycDepth E = n → G.IsDominantComponent Q s E β →
      ∃ D : G.CycComponent, G.IsLowestDominantComponent Q s D β := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro E hEn hE
      by_cases hlow : ∀ D : G.CycComponent, G.CycBelow D E → ¬ G.IsDominantComponent Q s D β
      · exact ⟨E, hE, hlow⟩
      · obtain ⟨D, hDE, hD⟩ : ∃ D : G.CycComponent, G.CycBelow D E ∧ G.IsDominantComponent Q s D β
            := by
          by_contra hcon
          exact hlow fun D hDE hD => hcon ⟨D, hDE, hD⟩
        exact ih (G.cycDepth D) (hEn ▸ G.cycDepth_lt_of_cycBelow hDE) D rfl hD
  exact key _ C rfl hC

end Skeleton

end PricedGrammars
