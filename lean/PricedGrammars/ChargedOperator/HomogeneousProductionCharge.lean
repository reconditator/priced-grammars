/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic

/-!
# The homogeneous production charge

Rescaling a state by a large factor `c` makes the base `1 + κ_p` of every
step production charge negligible; what remains is the **homogeneous production charge** `Σ_S
c_p(S)·x(S)`. This module defines it.

## Main definitions

* `homProdCharge` — the homogeneous production charge `Σ_S c_p(S)·x(S)`.

## Main results

None: the module holds the definition only.

## Modeling decisions

* The object lives on the library's skeleton `G`; the full production charge is the step
  production charge `γ_x(p) = 1 + κ_p + Σ_S c_p(S)·x(S)` and the homogeneous production charge drops
  the base `1 + κ_p`. It is linear in the state `x` and reads no charge.

## Scope

* No homogeneous operator, rescaling limit, limiting probabilities, homogeneous mean matrix or
  spectral radius is defined or proved here; the identification of the homogeneous production charge
  as the step production charge less its base is not stated as a theorem here either.

## Tags

homogeneous production charge, harmonic mean, divergent limit
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The homogeneous production charge -/

/-- **The homogeneous production charge**: `γ_x` with the base `1 + κ_p` dropped. -/
def homProdCharge (x : V → ℝ) {R : V} (p : G.Production R) : ℝ := ∑ S, (G.mult R p S : ℝ)
    * x S

end Skeleton

end PricedGrammars
