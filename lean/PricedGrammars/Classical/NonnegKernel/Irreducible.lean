/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Basic

/-!
# Irreducible nonnegative kernels and the restriction of a kernel to a set

A nonnegative kernel `K` on an arbitrary type `ι` is *irreducible* when every ordered pair of
indices is joined by a chain of positive entries of positive length, the kernel form of
`Matrix.IsIrreducible` (whose quiver of positive entries is strongly connected by paths of positive
length). The *restriction* of `K` to a set `C` is the kernel on the subtype `C` with the same
entries.

## Main definitions

* `NonnegKernel.IsIrreducible` — irreducibility: every `j` is reached from every `i` along a
  nonempty chain of nonzero entries.
* `NonnegKernel.restrict` — the restriction of a kernel to a set of indices.

## Main results

* `NonnegKernel.restrict_apply` — the entries of the restriction; no hypothesis.
* `NonnegKernel.IsIrreducible.ne_zero_row` — an irreducible kernel has a nonzero entry in every
  row.

## Modeling decisions

* **Paths of positive length.** As in `Matrix.IsIrreducible`, the chain from `i` to `i` must have
  at least one step, so the zero kernel on one index is not irreducible.
* **Restriction to a subtype.** The restriction is a kernel on `C` itself, not a kernel on `ι`
  vanishing off `C`, so that functions on `C` (positive on `C`, undefined off it) are acted on
  directly.

## Scope

* Nothing is claimed about the powers of an irreducible kernel, its convergence parameter, its
  periods or its harmonic functions; the equivalence with positivity of some power at every pair
  is not proved here.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967) 361–386;
E. Seneta, *Non-negative Matrices and Markov Chains*, Springer 2006, ch. 6.

## Tags

nonnegative kernel, irreducible, communicating class, restriction
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- A kernel is **irreducible** when every index `j` is reached from every index `i` along a
nonempty chain of nonzero entries `K i i₁ ≠ 0, K i₁ i₂ ≠ 0, …, K iₙ j ≠ 0`. -/
def IsIrreducible (K : NonnegKernel ι) : Prop :=
  ∀ i j, Relation.TransGen (fun a b => K a b ≠ 0) i j

/-- The **restriction** of a kernel to a set `C` of indices: the kernel on `C` with the entries of
`K` between members of `C`. -/
def restrict (K : NonnegKernel ι) (C : Set ι) : NonnegKernel C := fun i j => K i j

/-- **The entries of the restriction** of `K` to `C` are the entries of `K`:
`(K.restrict C) i j = K i j`. -/
theorem restrict_apply (K : NonnegKernel ι) (C : Set ι) (i j : C) : K.restrict C i j = K i j :=
  rfl

/-- An irreducible kernel has a nonzero entry in every row. -/
theorem IsIrreducible.ne_zero_row {K : NonnegKernel ι} (hK : K.IsIrreducible) (i : ι) :
    ∃ j, K i j ≠ 0 := by
  obtain ⟨j, hj, -⟩ := Relation.TransGen.head'_iff.mp (hK i i)
  exact ⟨j, hj⟩

end NonnegKernel

end
