/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic
public import PricedGrammars.Countable.Skeleton

/-!
# First moments of a row function on a countable skeleton: the mean matrix and the charge per node

A *row function* gives every production of every rule a value in `[0, ∞]`: the rows of a law, or
the pricing output at a vector. Its *mean matrix* `M(R,S) = Σ_{p ∈ out(R)} Q(p|R)·c_p(S)` and, at
a charge `γ`, its *charge per node* `d(R) = Σ_{p ∈ out(R)} Q(p|R)·γ(p)` are defined here once, so
that the mean matrix and the charge per node of a law and those of a pricing output are the same
definitions read at different rows.

## Main definitions

* `CountableSkeleton.meanMatrix` — the mean matrix of a row function, a `NonnegKernel V`.
* `CountableSkeleton.chargePerNode` — the charge per node of a row function at a charge.

## Main results

* `CountableSkeleton.meanMatrix_apply`, `CountableSkeleton.chargePerNode_apply` — the entries as
  series over the row; no hypothesis.

## Modeling decisions

* **The mean matrix is a `NonnegKernel V`.** Its powers, its action on functions `V → ℝ≥0∞` and
  its potential are those of `NonnegKernel` (composition by series over `V`), never the entrywise
  operations of a bare function type.
* **Rows in `[0, ∞]`.** Row values and the series are in `ℝ≥0∞`, so the entries need no
  summability hypothesis and may be `⊤` on a rule with infinitely many productions.
* **One definition for laws and pricing outputs.** The mean matrix and the charge per node take a
  row function, not a law or a pricing state; the pricing side reads them at the pricing output.

## Scope

No hypothesis is placed on the row function: it need not be a probability row. Nothing is claimed
about the finiteness of the entries, the powers of the kernel or its potential.

## Tags

countable skeleton, mean matrix, charge per node, first moments
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The mean matrix** `M(R,S) = Σ_{p ∈ out(R)} Q(p|R)·c_p(S)` of a row function `Q`: the
expected number of references to `S` at a node of `R` when `Q` is a probability row there. -/
def meanMatrix (Q : ∀ R, G.Production R → ℝ≥0∞) : NonnegKernel V :=
  fun R S => ∑' p, Q R p * G.mult R p S

/-- **The charge per node** `d(R) = Σ_{p ∈ out(R)} Q(p|R)·γ(p)` of a row function `Q` at a charge
`γ`: the charge per node at `R` when `Q` is a probability row there. -/
def chargePerNode (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ℝ≥0∞ :=
  ∑' p, Q R p * γ R p

variable {G}

/-- The entries of the mean matrix. -/
theorem meanMatrix_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    G.meanMatrix Q R S = ∑' p, Q R p * G.mult R p S := rfl

/-- Unfolding the charge per node. -/
theorem chargePerNode_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞)
    (R : V) : G.chargePerNode γ Q R = ∑' p, Q R p * γ R p := rfl

end CountableSkeleton

end PricedGrammars

end
