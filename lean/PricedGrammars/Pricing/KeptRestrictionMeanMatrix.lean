/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.KeptRestriction
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity

/-!
# The mean matrix of a restriction along a family of productions

A production function `Q` of a skeleton `G` is read on the restriction along a family `K` of
productions at a start `s` that derives within `K` (`Skeleton.restrictToKept`): the rules the start
reaches along the productions of `K` all of whose references derive within `K`, each with those
productions. This file compares the mean matrix of the law read there with the mean matrix of `Q`
on `G`.

The restriction keeps a rule's productions only in part, so its mean matrix is not in general the
principal submatrix of the ambient one: a production of `K` with a reference that does not derive
within `K` is dropped, and its entries are lost. What holds at every family is the inequality: at
a nonnegative `Q`, every entry of the restricted mean matrix is at most the matching entry of the
ambient mean matrix. That is enough for subcriticality to pass down.

## Main results

* `Skeleton.meanMatrix_restrictToKept_le` — at nonnegative `Q`, every family `K` and every start
  that derives within `K`, the mean matrix of `Q` read on the restriction along `K` is entrywise at
  most the principal submatrix of the mean matrix of `Q` on the surviving rules.
* `Skeleton.isSubcriticalLaw_restrictToKept` — at nonnegative subcritical `Q`, the law read on the
  restriction along any family `K` at a start deriving within `K` is subcritical.

## Modeling decisions

* **The family is plain.** `K` is any family of productions: it may be empty at some rule, and it
  need not be the support of `Q`. The support of `Q` (`Skeleton.supportMask`) is the instance read
  for an external law, beside `ImportedLaw.meanMatrix_restrict_eq`, which states the equality at a
  support that keeps a production at every rule, on the masked support grammar
  preconditioned at the start.
* **The law is read, not edited.** The law on the restriction is `Skeleton.keptProdFun`: its value
  at a kept production is the value of `Q` at that production; no row is rescaled.
* **Nonnegativity.** `Q` is asked to be nonnegative, since the inequality compares a sum over the
  kept productions with the sum over all productions of a rule.

## Scope

The restriction is formed only at a start that derives within `K`; at another start nothing is
stated here. Only the one-sided entrywise bound and its consequence for subcriticality are proved
here: when the restricted mean matrix equals the principal submatrix, and any converse passage of
subcriticality from the restriction to `G`, are not treated here.

## Tags

mean matrix, restriction, kept family, principal submatrix, subcritical, spectral radius
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The restricted mean matrix is entrywise at most the principal submatrix**: at a nonnegative
production function `Q`, a family `K` and a start `s` that derives within `K`, every entry of the
mean matrix of `Q` read on the restriction along `K` at `s` is at most the matching entry of the
mean matrix of `Q` on `G`. -/
theorem meanMatrix_restrictToKept_le {Q : G.ProdFun} (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p)
    (K : ∀ R, Finset (G.Production R)) {s : V} (hs : G.IsMaskProductive K s)
    (R S : {R : V // R ∈ G.keptReachSet K s hs}) :
    (G.restrictToKept K s hs).meanMatrix (G.keptProdFun K s hs Q) R S ≤
      (G.meanMatrix Q).submatrix Subtype.val Subtype.val R S := by
  rw [meanMatrix_apply, Matrix.submatrix_apply, meanMatrix_apply]
  change ∑ p : {p : G.Production R.1 // p ∈ G.keptProductiveMask K R.1},
    Q R.1 p.1 * (G.mult R.1 p.1 S.1 : ℝ) ≤ _
  rw [Finset.sum_coe_sort (G.keptProductiveMask K R.1)
    (fun p => Q R.1 p * (G.mult R.1 p S.1 : ℝ))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun p _ _ => mul_nonneg (hQ0 R.1 p) (Nat.cast_nonneg _)

variable [DecidableEq V]

/-- **Subcriticality passes down to the restriction along any family**: at a nonnegative
subcritical production function `Q`, a family `K` and a start `s` that derives within `K`, the law
read on the restriction along `K` at `s` is subcritical. Its mean matrix is entrywise below a
principal submatrix of the mean matrix of `Q`, whose spectral radius does not exceed that of the
whole. -/
theorem isSubcriticalLaw_restrictToKept {Q : G.ProdFun}
    (hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p) (hsub : G.IsSubcriticalLaw Q)
    (K : ∀ R, Finset (G.Production R)) {s : V} (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).IsSubcriticalLaw (G.keptProdFun K s hs Q) := by
  have : Nonempty {R : V // R ∈ G.keptReachSet K s hs} := ⟨G.keptStart K s hs⟩
  exact lt_of_le_of_lt
    ((Matrix.spectralRadius_le_of_entrywise_le
      ((G.restrictToKept K s hs).meanMatrix_nonneg fun R p => hQ0 R.1 p.1)
      (meanMatrix_restrictToKept_le hQ0 K hs)).trans
      (Matrix.spectralRadius_submatrix_le (G.meanMatrix_nonneg hQ0) Subtype.val_injective))
    hsub

end Skeleton

end PricedGrammars
