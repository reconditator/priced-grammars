/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# A local rate above one is seen at a finite time

The convergence norm of a nonnegative kernel at an index, its local rate, is the growth rate of the
masses with which powers of the kernel return to the index. It exceeds one exactly when one of
these return masses exceeds one: if none does the rate is at most one, and one return mass above
one is repeated along its multiples.

## Main results

* `NonnegKernel.one_lt_convergenceNorm_iff` — the convergence norm at `o` exceeds one exactly when
  `(K ^ n) o o > 1` for some `n`.

## Modeling decisions

* The kernel is any nonnegative kernel, with values in `[0, ∞]`; no irreducibility is asked.

## Scope

* The same reading at a level other than one is not stated.

## Tags

nonnegative kernel, convergence norm, local rate
-/

@[expose] public section

open scoped ENNReal

/-- **The local rate exceeds one exactly when some return mass does.** -/
theorem NonnegKernel.one_lt_convergenceNorm_iff {ι : Type*} (K : NonnegKernel ι) (o : ι) :
    1 < K.convergenceNorm o ↔ ∃ n, 1 < (K ^ n) o o := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact absurd h (not_lt.2 (NonnegKernel.convergenceNorm_le_one hn))
  · rintro ⟨n, hn⟩
    have h0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    exact (ENNReal.one_lt_rpow hn (by positivity)).trans_le
      (NonnegKernel.pow_apply_self_rpow_le_convergenceNorm K o h0)
