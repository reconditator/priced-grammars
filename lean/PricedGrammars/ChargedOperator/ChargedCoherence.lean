/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.DerivationLaw.Moments.ProductionAverages

/-!
# Coherence on the charge axis

At a general charge `γ` (production charge `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)`), a probability
assignment `P`, priced or not, is coherent with a nonnegative trial state `x` when its expectation
of the charged production charges returns `x`: `𝔼_P[γ_x] = x`. The statements name the trial state
`x`. This file defines the predicate and shows that it gives the induced affine identity.

## Main definitions

* `IsChargedCoherent γ P x` — `P` is a probability assignment, `x` a
  nonnegative trial state, and `𝔼_P[γ_x] = x` on every
  rule.

## Main results

* `IsChargedCoherent.affine` — coherence gives the induced affine identity `x = d_γ(P) + M(P)·x`,
  with `d_γ(P) = Σ_p P·γ_p` the charge per node (`Skeleton.chargePerNode`) and the ordinary mean
  matrix (the charge never touches `M`). No further hypothesis.

## Modeling decisions

* **The assignment is arbitrary.** `IsChargedCoherent` takes any real assignment
  `P`, not only a pricing output. The charge `γ` is a real parameter with no sign
  hypothesis.

## Scope

* Only the affine identity is derived. Nothing here proves that coherence implies
  subcriticality (`ρ(M(P)) < 1`), nor that any particular pricing output is coherent.

## Tags

skeleton, charge, coherence, affine identity
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The charged coherence predicate -/

section Predicate

variable (γ P : ∀ R, G.Production R → ℝ) (x : V → ℝ)

/-- **Coherence at the charged production charge.** The pair `(P, x)` is
*charged-coherent* for the charge `γ` when `P` is a probability assignment,
`x` is a nonnegative trial state, and the
assignment's own expectation of the charged production charges is `x`:

`𝔼_P[γ_x] = x(R)` on every rule. -/
structure IsChargedCoherent : Prop where
  /-- The assignment is nonnegative. -/
  prob_nonneg : ∀ R (p : G.Production R), 0 ≤ P R p
  /-- The assignment is normalized at every rule. -/
  normalized : ∀ R, ∑ p : G.Production R, P R p = 1
  /-- The trial state is nonnegative. -/
  state_nonneg : ∀ S, 0 ≤ x S
  /-- Coherence at the charged production charge: the assignment average of the production charges
  `γ_x` is `x`. -/
  expect_prodCharge : ∀ R,
    G.pricedAvg P R (fun p => G.prodCharge γ x p) = x R

end Predicate

section Consequences

variable {G} {γ P : ∀ R, G.Production R → ℝ} {x : V → ℝ}

/-- **Charged coherence gives the induced affine identity.** The pair's state `x` solves
`x = d_γ(P) + M(P)·x`: charge per node plus the mean-matrix continuation. The charge enters only
through `d_γ`. -/
lemma IsChargedCoherent.affine (h : G.IsChargedCoherent γ P x) :
    x = G.chargePerNode γ P + G.meanMatrix P *ᵥ x := by
  funext R
  have hexp := h.expect_prodCharge R
  rw [pricedAvg, sum_mul_prodCharge P γ x R] at hexp
  exact hexp.symm

variable [DecidableEq V]

end Consequences

end Skeleton

end PricedGrammars
