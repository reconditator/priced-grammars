/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Pricing.PreconditionPricing

/-!
# A law read on the rules reachable from the start

Restricting a law on a grammar to the rules reachable from a start
(`Skeleton.restrictProdFun`, the law on the preconditioned skeleton `H.precondition r`) keeps
it proper, strictly positive and subcritical.

## Main results

* `Skeleton.IsProperLaw.restrictProdFun` — a proper law stays proper.
* `Skeleton.isPositiveLaw_restrictProdFun` — a strictly positive law stays strictly positive.
* `Skeleton.isSubcriticalLaw_restrictProdFun` — a nonnegative subcritical law stays
  subcritical: its mean matrix is a principal submatrix of the nonnegative ambient one.

## Modeling decisions

* The restricted law is the ambient law read at the reachable rules; no row is changed.

## Scope

* Only the three readability properties are transported; nothing about the derivation laws of the
  two skeletons is compared here.

## Tags

derivation law, preconditioning, reachable rules, subcritical
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open scoped Matrix in
/-- **A positive law read on the reachable rules is positive** on the preconditioned
skeleton. -/
theorem isPositiveLaw_restrictProdFun {W : Type} [Fintype W]
    (H : PricedGrammars.Skeleton W) (r : W) {Q : H.ProdFun} (hQ : H.IsPositiveLaw Q)
        :
    (H.precondition r).IsPositiveLaw (H.restrictProdFun r Q) :=
  fun R p => hQ R.1 p

/-- **A proper law read on the rules reachable from a rule `s` is proper** on the preconditioned
skeleton. -/
theorem IsProperLaw.restrictProdFun {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    (G.precondition s).IsProperLaw (G.restrictProdFun s Q) :=
  ⟨fun T p => hQ.1 T.1 p, fun T => hQ.2 T.1⟩

open scoped Matrix in
/-- **A subcritical law read on the reachable rules is subcritical** on the preconditioned
skeleton: its mean matrix is a principal submatrix of the nonnegative ambient one. -/
theorem isSubcriticalLaw_restrictProdFun {W : Type} [Fintype W]
    (H : PricedGrammars.Skeleton W) (r : W) [DecidableEq W] {Q : H.ProdFun}
    (hQ : ∀ (R : W) (p : H.Production R), (0 : ℝ) ≤ Q R p) (hsub : H.IsSubcriticalLaw Q) :
    (H.precondition r).IsSubcriticalLaw (H.restrictProdFun r Q) := by
  have : Nonempty {R : W // R ∈ H.reachSet r} := ⟨H.reachStart r⟩
  change spectralRadius ℂ (((H.precondition r).meanMatrix (H.restrictProdFun r Q)).map
    Complex.ofReal) < 1
  rw [ImportedLaw.meanMatrix_precondition]
  exact lt_of_le_of_lt
    (Matrix.spectralRadius_submatrix_le (H.meanMatrix_nonneg hQ)
      Subtype.val_injective) hsub

end PricedGrammars.Skeleton
