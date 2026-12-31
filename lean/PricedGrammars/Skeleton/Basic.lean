/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic

/-!
# Skeletons and the harmonic mean — core definitions

Core definitions of the harmonic-mean construction on finite skeletons.

## Main definitions

* `Skeleton V` — a finite skeleton on rule type `V`: every rule has finitely many productions and
  at least one, and every production carries a traversal-cost surcharge `cost R p = κ_p ≥ 0` (the
  zero-cost case is `cost = 0`).
* `Skeleton.n` — the out-degree `n_R`.
* `Skeleton.stepProdCharge` — the production charge `γ_x(p) = 1 + κ_p + Σ_S
  c_p(S)·x(S)`
* `Skeleton.Φ`  — charged operator `Φ(x)(R) = n_R / Σ_p γ_x(p)⁻¹`
* `Skeleton.P`  — harmonic probability `P(p|R) = Γ̄(R)/(n_R·γ_{Γ̄}(p))`
* `Skeleton.IsFixedPoint` — the fixed-point predicate `Φ Γ̄ = Γ̄`.

## Main results

The definitions carry no theorem about the construction; this module states none.

## Modeling decisions

* **A grammar is a `Skeleton`.** Rules are the rules of a finite type `V`; the
  productions of a rule form a finite type `Production R`, nonempty at every rule (the field
  `nonempty`, an instance); a production records only how many times each rule occurs among its
  references (`mult`), not their order.
* **The charge here is the step charge.** `stepProdCharge` prices a production at
  `1 + κ_p` plus the state on its references, with `κ_p = cost R p ≥ 0`.
* **Flat shares.** `P` divides by the production count `n_R`: every production of a rule gets
  the same share of the rule's value.

## Scope

Nothing is proved here about the construction. `Φ` and `P` are defined at every state; nothing here
shows that `P` is a probability row, and no fixed point is constructed or characterized here. The
step charge `1 + κ_p` of `stepProdCharge` is at least `1` on every production, so a charge taking
values in `(0, 1)` is not expressible through it; a general charge is carried by
`Skeleton.chargedPhi`, defined in `ProductionCharge`.

## Implementation notes

We work over `ℝ` rather than `[0,∞)`, with nonnegativity carried as explicit hypotheses.

Every definition here carries a nonnegative traversal-cost surcharge `κ_p`
(the `cost` field); the zero-cost case is `κ = 0`.

## Tags

skeleton, harmonic mean, fixed point, grammar
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

/-- A finite skeleton: each rule `R : V` has a finite nonempty type `Production R` of productions,
and each production `p` carries a multiplicity function `mult R p : V → ℕ` where `mult R p S =
c_p(S)` counts occurrences of `S` among `p`'s references (the finite multiset of references of `p`),
and a surcharge `cost R p = κ_p ≥ 0`. -/
structure Skeleton (V : Type*) [Fintype V] where
  /-- The productions at each rule. -/
  Production : V → Type
  /-- Each rule has finitely many productions. -/
  eFin : ∀ R, Fintype (Production R)
  /-- Each rule has a production. -/
  nonempty : ∀ R, Nonempty (Production R)
  /-- `mult R p S` = multiplicity of reference `S` in production `p`. -/
  mult : ∀ R, Production R → V → ℕ
  /-- Traversal-cost surcharge `κ_p`: at the step charge, traversing `p` costs `1 + κ_p`. -/
  cost : ∀ R, Production R → ℝ
  /-- Cost surcharges are nonnegative. -/
  cost_nonneg : ∀ R p, 0 ≤ cost R p

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

attribute [instance] Skeleton.nonempty

/-- The production type `G.Production R` is a `Fintype`, from the skeleton's `eFin` field. -/
instance instFintypeProduction (R : V) : Fintype (G.Production R) := G.eFin R

/-- `n_R` = number of productions of `R`. -/
def n (R : V) : ℕ := Fintype.card (G.Production R)

/-- Step-charge production charge `γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)`. -/
def stepProdCharge (x : V → ℝ) {R : V} (p : G.Production R) : ℝ :=
  1 + G.cost R p + ∑ S, (G.mult R p S : ℝ) * x S

/-- Charged operator `Φ(x)(R) = n_R / Σ_p γ_x(p)⁻¹`, where `n_R` is the number of productions of `R`
and `γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)` is the step charge of `p`. -/
noncomputable def Φ (x : V → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p : G.Production R, (G.stepProdCharge x p)⁻¹

/-- Harmonic probability assignment `P(p|R) = Γ(R)/(n_R·γ_Γ(p))`, where `n_R` is the number of
productions of `R` and `γ_Γ(p) = 1 + κ_p + Σ_S c_p(S)·Γ(S)` is the step charge of `p`. -/
noncomputable def P (Γ : V → ℝ) {R : V} (p : G.Production R) : ℝ :=
  Γ R / ((G.n R : ℝ) * G.stepProdCharge Γ p)

/-- A state `Γ` is a *fixed point* when `Φ Γ = Γ` pointwise, `Φ` being the charged operator at the
step charge (`Skeleton.Φ`). -/
def IsFixedPoint (Γ : V → ℝ) : Prop := ∀ R, G.Φ Γ R = Γ R

end Skeleton

end PricedGrammars
