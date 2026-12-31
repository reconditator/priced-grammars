/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TiltOperator
public import PricedGrammars.DerivationLaw.Collision.PoweredSums

/-!
# The escort rows of order `β`

Given rows `Q` on a skeleton and a real order `β`, the escort rows of order `β` are
`Q_β(p|R) = Q(p|R)^β · Π_S Y_β(S)^{c_p(S)} / Y_β(R)`, where `Y_β(R) = Σ_τ Q(τ)^β` is the powered sum
over the derivations from `R`. They are the tilted assignment of the powered rows `Q^β` at
multiplier one and the vector `Y_β`: where the powered sums are finite, the rows nonnegative and
`β ≥ 0`, the named law of the powered rows, whose derivation law from a start `s` is
`Q(τ)^β / Y_β(s)`. This module names the object and records how it unfolds; no property of the
escort is proved here.

## Main definitions

* `Skeleton.escortRows` — the escort rows `Q_β` of rows `Q` at order `β`.

## Main results

* `Skeleton.escortRows_def` — the escort rows are the tilted assignment of the powered rows
  `Q^β` at multiplier one and the powered sums `Y_β` read in `ℝ`.
* `Skeleton.escortRows_apply` — the entry formula
  `Q_β(p|R) = Q(p|R)^β · Π_S Y_β(S)^{c_p(S)} / Y_β(R)`, with `Y_β` read in `ℝ`.

## Modeling decisions

* **The powered sums are read in `ℝ`** through `ENNReal.toReal`, so `Y_β(S)` contributes the junk
  value `0` wherever it is infinite; the escort rows are then a well-defined row assignment at
  every order and every skeleton, and every statement about their meaning carries finiteness of
  `Y_β`. Where `Y_β` is finite and the rows are nonnegative at a nonnegative order, they agree
  with the named rows of the powered weights
  (`Skeleton.tiltProb_rpow_poweredSum_eq_namedRows`).
* **The power is the real power** `Real.rpow`, applied entrywise to the rows; the rows are not
  renormalised row by row (the normalisation is by the powered sums, a whole-derivation one).
* **Pricing coordinates.** The escort rows name a target law. They are computed from the input
  rows `Q`; they are not the pricing output of a charge and a share vector, and no row is
  installed by this definition. What a pricing installs to reach them is a share vector.

## Scope

* Only the definition and its unfolding are here; not even nonnegativity. That the escort rows are
  proper, strictly positive and generate the escort law, that they are subcritical past the
  discovery exponent, and that a unique share vector prices to them at every positive charge,
  are NOT proved in this module; results of that kind are stated on the unfolded tilted
  assignment in `PricedGrammars.DerivationLaw.Collision.PoweredEscort`.
* At orders where `Y_β` is infinite at some rule, the definition returns junk values and carries
  no meaning.

## Tags

escort, powered sum, tilted assignment, named rows
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The escort rows of order `β`** of rows `Q`: `Q_β(p|R) = Q(p|R)^β · Π_S Y_β(S)^{c_p(S)} /
Y_β(R)`, the tilted assignment of the powered rows `Q^β` at multiplier one and the powered sums `Y_β
= poweredSum Q β`, read in `ℝ` (the junk value `0` at a rule where `Y_β` is zero or infinite, and an
infinite `Y_β(S)` in the product read as `0`). Where `Y_β` is finite, the law these rows generate
from `s` gives each derivation `τ` the mass `Q(τ)^β / Y_β(s)`. -/
noncomputable def escortRows (G : Skeleton V) (Q : G.ProdFun) (β : ℝ) : G.ProdFun :=
  G.tiltProb (fun R p => Q R p ^ β) 1 (fun S => (G.poweredSum Q β S).toReal)

variable {G : Skeleton V}

/-- Unfolding the escort rows as a tilted assignment. -/
theorem escortRows_def (Q : G.ProdFun) (β : ℝ) :
    escortRows G Q β =
      G.tiltProb (fun R p => Q R p ^ β) 1 (fun S => (G.poweredSum Q β S).toReal) :=
  rfl

/-- The entry formula of the escort rows. -/
theorem escortRows_apply (Q : G.ProdFun) (β : ℝ) (R : V) (p : G.Production R) :
    escortRows G Q β R p =
      Q R p ^ β * (∏ S, (G.poweredSum Q β S).toReal ^ G.mult R p S) /
        (G.poweredSum Q β R).toReal := by
  rw [escortRows_def, tiltProb, mul_one]

end Skeleton

end PricedGrammars
