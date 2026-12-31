/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareSlice
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.PreconditionPricing

/-!
# The preconditioned support of an external law

An external law may vanish on some productions. The productions it never takes are no part of the
datum, so the skeleton on which the law is read is the support subskeleton `G_Q` — the skeleton
whose productions at a rule are those the law gives positive value — preconditioned at the start
rule, which deletes the rules the start can no longer reach.

This file shows that this skeleton is exactly the kind of skeleton a positive law is read on: the
law restricted to it is proper and strictly positive, and subcriticality of the
law passes down to it. The last point is the only one with content: the mean matrix of the
restricted law is the mean matrix of the law itself, read on the surviving rules — a principal
submatrix of a nonnegative matrix — and the spectral radius of such a submatrix does not exceed
the spectral radius of the whole.

## Main results

* `ImportedLaw.meanMatrix_restrict_eq` — the mean matrix on the preconditioned support is the
  principal submatrix of the ambient one.
* `ImportedLaw.isProperLaw_restrict`, `ImportedLaw.isPositiveLaw_restrict_keptSet` — the restricted
  law is proper and strictly positive there.
* `ImportedLaw.isSubcriticalLaw_restrict` — subcriticality passes down to the preconditioned
  support.
* The same three facts without a mask, for a law read on the rules reachable from a start, are
  `Skeleton.IsProperLaw.restrictProdFun`, `Skeleton.isPositiveLaw_restrictProdFun` and
  `Skeleton.isSubcriticalLaw_restrictProdFun` of
  `PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction`.

## Modeling decisions

* **The support is a mask, not an edit of the law.** The surviving productions are the support
  mask of the law; the law is read on the subskeleton by restriction, and extension by zero
  recovers it exactly. No value is rounded, floored or renormalised. The masked support grammar
  reads the support as a kept set: a proper law's support keeps a production at every rule
  (`IsProperLaw.support`); `isPositiveLaw_restrict_keptSet` and
  `meanMatrix_restrict_eq`, which have no properness hypothesis, take that as their hypothesis
  `hA`.
* **For an arbitrary production function the support is a plain family.**
  `Skeleton.supportTable_pos` (in `PricedGrammars.StructureChange.SupportRestriction`) states that
  the law read on the restriction along the support (`Skeleton.restrictToKept`) is strictly
  positive; the restriction is formed exactly when the start derives within the support, and no kept
  set is asked. The mean-matrix identity is not stated there: the restriction also drops the
  productions of the support with a reference that does not derive within it, whose entries the
  ambient mean matrix keeps.
* **Preconditioning is a deletion of unreachable rules.** It acts on the subskeleton, after the
  mask: a rule the start still reaches under the law survives, a rule it cannot reach is an
  orphan and is dropped. Nothing is claimed about the dropped rules.
* **Subcriticality travels down only.** The restricted law is subcritical when the law is; the
  converse is not stated, and the part of the law the start cannot reach is never read.

## Scope

At a start that does not derive within the support of `Q` the restriction along the support is
not formed. No gate is decided here: whether the
surviving rules all derive is a hypothesis elsewhere, and nothing in this file uses or establishes
it. Nothing here prices anything, and nothing here claims
that the reading on the preconditioned support agrees with any reading on the ambient skeleton.

## Tags

external law, support, mask, preconditioning, mean matrix, principal submatrix, subcritical
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The support subskeleton -/

/-- **A proper law restricts to a proper law on its preconditioned support.** -/
theorem isProperLaw_restrict {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    ((G.maskSub hQ.support).precondition s).IsProperLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask)) :=
  ⟨fun _ p => hQ.1 _ p.1, fun _ => sum_supportRestrict hQ⟩

/-- **A law is strictly positive on its preconditioned support**, the support read as a kept set
(`hA`: it keeps a production at every rule), the masked support grammar
preconditioned at `s`. -/
theorem isPositiveLaw_restrict_keptSet {Q : G.ProdFun} (hA : G.IsKeptSet (G.supportMask Q))
    (s : V) :
    ((G.maskSub (G.supportOf Q hA)).precondition s).IsPositiveLaw
      ((G.maskSub (G.supportOf Q hA)).restrictProdFun s (G.supportRestrict Q Q hA)) :=
  fun _ p => (G.mem_supportMask Q p.1).1 p.2

/-- **The mean matrix on the preconditioned support is a principal submatrix of the ambient mean
matrix**, for a nonnegative law whose support is a kept set (`hA`). -/
theorem meanMatrix_restrict_eq {Q : G.ProdFun} (hA : G.IsKeptSet (G.supportMask Q))
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) (s : V) :
    ((G.maskSub (G.supportOf Q hA)).precondition s).meanMatrix
        ((G.maskSub (G.supportOf Q hA)).restrictProdFun s (G.supportRestrict Q Q hA))
      = (G.meanMatrix Q).submatrix Subtype.val Subtype.val := by
  rw [meanMatrix_precondition, meanMatrix_supportRestrict hA hQ0]

variable [DecidableEq V]

/-- **Subcriticality passes down to the preconditioned support.** The restricted mean matrix is a
principal submatrix of the nonnegative mean matrix of the law, and the spectral radius of such a
submatrix does not exceed that of the whole. Here `Q` is a proper, subcritical law. -/
theorem isSubcriticalLaw_restrict {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V)
    (hsub : G.IsSubcriticalLaw Q) :
    ((G.maskSub hQ.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask)) := by
  have : Nonempty {R : V // R ∈ (G.maskSub hQ.support).reachSet s} :=
    ⟨(G.maskSub hQ.support).reachStart s⟩
  have hmat : ((G.maskSub hQ.support).precondition s).meanMatrix
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask))
      = (G.meanMatrix Q).submatrix Subtype.val Subtype.val :=
    meanMatrix_restrict_eq hQ.isKeptSet_supportMask hQ.1 s
  change spectralRadius ℂ ((((G.maskSub hQ.support).precondition s).meanMatrix
    ((G.maskSub hQ.support).restrictProdFun s
      (G.supportRestrict Q Q hQ.isKeptSet_supportMask))).map
      Complex.ofReal) < 1
  rw [hmat]
  exact lt_of_le_of_lt
    (Matrix.spectralRadius_submatrix_le (G.meanMatrix_nonneg hQ.1)
      Subtype.val_injective) hsub

end ImportedLaw

end PricedGrammars
