/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ComponentSystems
import PricedGrammars.Pricing.ChargedCertificate

/-!
# The class-shifted charge

A charged system on a skeleton couples every rule to every rule it references. The
components of the dependency graph cut that coupling into pieces: at the component of `R`, the
values of the rules outside the component are held fixed and priced into the charge additively.
This file names that shifted charge and shows that the cut skeleton's production charge at the
shifted charge, read at the vector that supplied the shift, is the global production charge.

## Main definitions

* `componentCharge G γ x` — the charge `γ` shifted, at a production of `R`, by the value
  `Σ_{S ∉ component G R} c_p(S)·x(S)` of its off-component references.

## Main results

* `prodCharge_cut_componentCharge` — the cut production charge at the shifted charge splits as the
  charge, the off-component value of `y`, and the in-component value of the state.
* `prodCharge_cut_componentCharge_self` — read at `x` itself, the cut production charge at the
  shifted charge is the global production charge at `γ`. No hypothesis.
* `le_componentCharge`, `componentCharge_pos` — the shift is nonnegative on a vector that is
  nonnegative off the component, so a positive charge stays positive after a shift by a nonnegative
  vector.

## Modeling decisions

* **The shift is a sum over the complement of the component.** `componentCharge` is
  `Skeleton.effectiveCharge` on the component of each production's own rule: it adds
  `Σ_{S ∈ (component G R)ᶜ} c_p(S)·x(S)`, the exact complement of the in-component sum by which
  `Condensation.prodCharge_cut_eq` presents the cut production charge, so the two recombine into
  `G`'s own production charge by `Finset.sum_add_sum_compl`.
* **No positivity is built in.** `componentCharge` is defined for every real charge and vector;
  `componentCharge_pos` supplies positivity from `0 < γ` and `0 ≤ x`.

## Scope

This file is bookkeeping: a sum split on top of `Condensation.prodCharge_cut_eq`. It works at the
level of production charges only: nothing here defines a component system or its operator, relates a
class-by-class solve to the global charged fixed point, proves existence or uniqueness of a
class-by-class solve, or treats changing the charge or the shares.

## Tags

skeleton, charge, reference component, condensation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The shifted charge -/

/-- **The shifted charge.** At a production `p` of `R`, the charge `γ R p` plus the value
`Σ_{S ∉ component G R} c_p(S)·x(S)` that `x` assigns to the production's references outside the
component of `R`: the effective charge `Skeleton.effectiveCharge` on the component of `R`. Solving
the component of `R` at this charge holds those outside values fixed. -/
noncomputable def componentCharge (γ : ∀ R : V, G.Production R → ℝ) (x : V → ℝ) :
    ∀ R : V, G.Production R → ℝ :=
  fun R p => G.effectiveCharge γ x (component G R) R p

/-! ### The shift reads only the outside of the component -/

/-- **The shift is nonnegative** on a vector that is nonnegative off the component. -/
theorem le_componentCharge (γ : ∀ R : V, G.Production R → ℝ) {x : V → ℝ} {R : V}
    (hx : ∀ S, S ∉ component G R → 0 ≤ x S) (p : G.Production R) :
    γ R p ≤ componentCharge G γ x R p :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun S hS =>
    mul_nonneg (Nat.cast_nonneg _) (hx S (Finset.mem_compl.mp hS))

/-- **A positive charge stays positive** after the shift by a nonnegative vector. -/
theorem componentCharge_pos {γ : ∀ R : V, G.Production R → ℝ} (hγ : ∀ R p, 0 < γ R p)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) (p : G.Production R) :
    0 < componentCharge G γ x R p :=
  (hγ R p).trans_le (le_componentCharge G γ (fun S _ => hx S) p)

/-! ### The component system read at its own vector -/

/-- **The cut production charge at the shifted charge** is the charge, plus the off-component value
of `y`, plus the in-component value of the state. -/
theorem prodCharge_cut_componentCharge (γ : ∀ R : V, G.Production R → ℝ) (y x : V → ℝ) {R : V}
    (p : G.Production R) :
    (cutGraph G).prodCharge (componentCharge G γ y) x p
      = γ R p + ∑ S ∈ (component G R)ᶜ, (G.mult R p S : ℝ) * y S
          + ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S :=
  prodCharge_cut_eq G (componentCharge G γ y) x R p

/-- **At its own vector, the cut production charge at the shifted charge is the global production
charge.** -/
theorem prodCharge_cut_componentCharge_self (γ : ∀ R : V, G.Production R → ℝ) (x : V → ℝ) {R : V}
    (p : G.Production R) :
    (cutGraph G).prodCharge (componentCharge G γ x) x p = G.prodCharge γ x p := by
  rw [prodCharge_cut_componentCharge, add_assoc, add_comm (∑ S ∈ (component G R)ᶜ, _),
    Finset.sum_add_sum_compl]
  rfl

end Condensation

end PricedGrammars
