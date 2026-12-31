/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Potential
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# The Green kernel of an irreducible kernel is nonzero everywhere

An irreducible nonnegative kernel reaches every index from every index along nonzero entries, so
its Green kernel `∑' n, K ^ n` is nonzero at every pair of indices: every index serves as a point
from which the kernel reaches every index.

## Main results

* `NonnegKernel.IsIrreducible.green_apply_ne_zero` — for an irreducible kernel, `green K i j ≠ 0`
  for all `i, j`; on every index.

## Modeling decisions

* Reach from `i` to `j` is read through `NonnegKernel.green_apply_ne_zero_iff`: a nonzero Green
  entry is the reflexive-transitive closure of the nonzero entries, which irreducibility (its
  transitive closure) contains.

## Scope

* Only the support of the Green kernel is treated; its finiteness is not (see
  `NonnegKernel.IsIrreducible.green_eq_top_iff` for the dichotomy along an irreducible kernel).

## Tags

irreducible kernel, Green kernel, reachability, nonnegative kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The Green kernel of an irreducible kernel is nonzero**: if `K` is irreducible, every entry
`green K i j` of its Green kernel is nonzero. -/
theorem IsIrreducible.green_apply_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible) (i j : ι) :
    green K i j ≠ 0 :=
  (green_apply_ne_zero_iff K i j).2 (hK i j).to_reflTransGen

end NonnegKernel
