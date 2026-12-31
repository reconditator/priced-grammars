/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence

/-!
# The code-length charge on a charge

Given a charge `γ` and rows `Q′` on the productions of a grammar skeleton, the code-length charge
on `γ` adds to each production the code length `−ln Q′(p|R)` of the production in the code of
`Q′`: `γ + γ^code_{Q′}`. At the unit charge it is the code-length charge `1 + γ^code_{Q′}`.

## Main definitions

* `Skeleton.codeLengthChargeOn` — the charge `γ + codeStat Q′`.

## Main results

* `Skeleton.codeLengthChargeOn_apply` — the charge unfolds to `γ R p + codeStat Q′ R p`.

## Modeling decisions

* The code-length statistic is `Skeleton.codeStat`, with value `0` at a production of
  zero row (`ln 0 = 0`); the charge `γ` and the rows `Q′` are arbitrary functions on
  productions, positivity and properness being separate hypotheses where they are needed.

## Scope

* Only the definition and its unfolding are here. That the code-length charge on a positive charge
  is a positive charge for proper rows (`Skeleton.isPositiveCharge_codeLengthChargeOn`), and its
  readings as row means and visit-weighted sums, are in
  `PricedGrammars.DerivationLaw.Moments.JointMomentsAndCodeLength`.

## Tags

charge, code length
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The code-length charge on a charge** `γ`: `γ + γ^code_{Q′}`, the charge `γ` plus the code
length `−ln Q′(p|R)` of each production in the code of rows `Q′` (`0` where `Q′(p|R) = 0`). -/
def codeLengthChargeOn (γ Q' : G.ProdFun) : G.ProdFun :=
  fun R p => γ R p + G.codeStat Q' R p

/-- The code-length charge on a charge `γ` unfolds to `γ` plus the code-length statistic of the rows
`Q′`. -/
lemma codeLengthChargeOn_apply (γ Q' : G.ProdFun) (R : V) (p : G.Production R) :
    G.codeLengthChargeOn γ Q' R p = γ R p + G.codeStat Q' R p := rfl

end Skeleton

end PricedGrammars
