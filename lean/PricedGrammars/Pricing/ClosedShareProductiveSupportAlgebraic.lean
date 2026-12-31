/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.FieldTheory.AlgebraicClosure
import PricedGrammars.Pricing.ClosedShareProductiveSupport

/-!
# Algebraic solved charges at a closed share vector, on its productive support

On a finite skeleton, at a positive charge and a closed share vector `m` (zeros
allowed, nothing asked of the support grammar), when every charge and every share is algebraic
over a field `F` (embedded in `ℝ`), the from-zero solve at every rule productive in the support
grammar of `m` is algebraic over `F`. This is the form with algebraic data of
`Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range`, whose data lie in
the image of a ring.

## Main results

* `Skeleton.isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_isAlgebraic` — a
  positive charge, a closed share vector, charges and shares algebraic over a field `F`: the
  from-zero solve is algebraic over `F` at every rule productive in the support grammar.

## Modeling decisions

* The data are read in the relative algebraic closure of `F` in `ℝ`, a subring containing every
  charge and share, and the conclusion is brought back to `F` by the tower of algebraic
  extensions.
* The from-zero solve is `Skeleton.chargedLfp`, read at a rule; that it is finite exactly at the
  rules productive in the support grammar is
  `Skeleton.bddAbove_iterate_zero_iff_isProductive`.

## Scope

* Only the from-zero solve at a rule productive in the support grammar is treated here; the
  pricing-output probabilities and the expected charge on a closed face whose support grammar is
  not productive are not treated in this module.
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {F : Type*} [Field F] [Algebra F ℝ]

/-- **Every finite solved charge at a closed share vector with algebraic data is algebraic.** On
a skeleton, at a positive charge and a closed share vector `m` (zeros allowed, no
hypothesis on the support grammar), with every charge and share algebraic over a field `F`, the
from-zero solve at every rule that is productive in the support grammar of `m` is algebraic over
`F`. -/
theorem isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_isAlgebraic
    {γ m : G.ProdFun} (hγa : ∀ R p, IsAlgebraic F (γ R p)) (hma : ∀ R p, IsAlgebraic F (m R p))
    (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {R : V}
    (hR : (G.maskSub hm.support).IsProductive R) :
    IsAlgebraic F (G.chargedLfp γ m R) := by
  have : Algebra.IsAlgebraic F (algebraicClosure F ℝ) := algebraicClosure.isAlgebraic F ℝ
  exact (isAlgebraic_chargedLfp_of_isClosedShare_of_isProductive_of_mem_range
    (K := algebraicClosure F ℝ)
    (fun R p ↦ ⟨⟨γ R p, mem_algebraicClosure_iff.2 (hγa R p)⟩, rfl⟩)
    (fun R p ↦ ⟨⟨m R p, mem_algebraicClosure_iff.2 (hma R p)⟩, rfl⟩) hγ hm hR).restrictScalars F

end Skeleton

end PricedGrammars
