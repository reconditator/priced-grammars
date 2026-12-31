/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TangentCalculus

/-!
# A solved charge as a potential of its tangent linearisation

At any solved charge `x` (a fixed point of the charged operator finite and positive at every rule),
at unnormalised shares, the tangent linearisation is exact at its base point:
`x = Φ^lin_x(0) + D_x x`, with `D_x` the tangent map and `Φ^lin_x(0)` the tangent constant at `x`.
So `x` is the potential `Σ_k D_x^k Φ^lin_x(0)` exactly when `D_x^n x → 0` at every rule. At the
least fixed point this always holds
(`CountableSkeleton.chargedLfp_eq_potential_solverJacobian`); at another solved charge it
is a property of that charge.

## Main results

* `CountableSkeleton.IsSolvedCharge.tangentConst_add_tangentMap_smul` — `x = Φ^lin_x(0) + D_x x`.
* `CountableSkeleton.IsSolvedCharge.eq_potential_tangentMap_iff` — `x` is the potential of its
  tangent linearisation iff `D_x^n x → 0` at every rule.

## Modeling decisions

* The tangent map and constant are those of `PricedGrammars.Countable.TangentCalculus`, read at
  the solved charge `x` in place of the least fixed point.

## Scope

Nothing is claimed about which solved charges have `D_x^n x → 0`.

## Tags

countable skeleton, tangent linearisation, potential, solved charge
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **The tangent linearisation fixes a solved charge**: `x = Φ^lin_x(0) + D_x x`, at unnormalised
shares. -/
theorem IsSolvedCharge.tangentConst_add_tangentMap_smul (hm : G.IsUnnormalizedShares m)
    (hx : G.IsSolvedCharge γ m x) : x = G.tangentConst γ m x + G.tangentMap γ m x • x := by
  have h := tangentAffine_self (γ := γ) hm (y := x) (fun R => by rw [hx.fixed]; exact hx.ne_top R)
  rw [tangentAffine_apply, hx.fixed] at h
  exact h.symm

/-- **A solved charge is a potential of its tangent linearisation exactly when the powers of the
tangent map dissipate it**: `x = Σ_k D_x^k Φ^lin_x(0)` iff `(D_x^n x)(R) → 0` at every rule. Here
`x` is a solved charge at unnormalised shares. -/
theorem IsSolvedCharge.eq_potential_tangentMap_iff (hm : G.IsUnnormalizedShares m)
    (hx : G.IsSolvedCharge γ m x) :
    x = (G.tangentMap γ m x).potential (G.tangentConst γ m x) ↔
      ∀ R, Tendsto (fun n => (G.tangentMap γ m x ^ n • x) R) atTop (𝓝 0) := by
  have hsol := hx.tangentConst_add_tangentMap_smul hm
  rw [← NonnegKernel.harmonicPart_eq_zero_iff_eq_potential hsol hx.ne_top]
  exact NonnegKernel.harmonicPart_eq_zero_iff_tendsto (NonnegKernel.isExcessive_of_eq hsol)

end CountableSkeleton

end PricedGrammars
