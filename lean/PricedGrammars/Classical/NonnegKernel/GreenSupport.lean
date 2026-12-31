/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Logic.Relation
public import PricedGrammars.Classical.NonnegKernel.Potential
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The support of the powers and of the Green kernel of a nonnegative kernel

For a nonnegative kernel `K` on an arbitrary type, an entry `(K ^ n) i j` is nonzero for some `n`
exactly when `j` is reached from `i` along a (possibly empty) chain of nonzero entries of `K`; so
the Green kernel `∑' n, K ^ n` is nonzero at `(i, j)` exactly on the reflexive-transitive closure
of the nonzero entries: the expected visits from `i` are positive exactly at the indices
reachable from `i`.

## Main results

* `NonnegKernel.exists_pow_apply_ne_zero_iff` — `∃ n, (K ^ n) i j ≠ 0` iff `j` is reached from
  `i` along nonzero entries; no hypothesis.
* `NonnegKernel.green_apply_ne_zero_iff` — `green K i j ≠ 0` iff the same reachability; no
  hypothesis.

## Modeling decisions

* Reachability is Mathlib's `Relation.ReflTransGen` of the relation `K a b ≠ 0`, so the empty
  chain counts: `green K i i ≠ 0` always, from the term `n = 0`.
* The entries live in `[0, ∞]`; an infinite entry counts as nonzero, and no finiteness of `K` or
  of its Green kernel is assumed.

## Scope

Only the support (zero or not) is described; no bound on the size of a nonzero entry, and no
statement about where the Green kernel is finite, is given.

## Tags

nonnegative kernel, Green kernel, support, reachability
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The support of the powers**: some power of `K` has a nonzero entry at `(i, j)` exactly when
`j` is reached from `i` along a chain of nonzero entries of `K` (the empty chain included). -/
theorem exists_pow_apply_ne_zero_iff (K : NonnegKernel ι) (i j : ι) :
    (∃ n, (K ^ n) i j ≠ 0) ↔ Relation.ReflTransGen (fun a b => K a b ≠ 0) i j := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing j with
    | zero =>
      by_cases hij : i = j
      · exact hij ▸ Relation.ReflTransGen.refl
      · exact absurd (one_apply_of_ne hij) (by simpa using hn)
    | succ n ih =>
      rw [pow_succ, mul_apply] at hn
      obtain ⟨l, hl⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr hn)
      exact (ih l (left_ne_zero_of_mul hl)).tail (right_ne_zero_of_mul hl)
  · intro h
    induction h with
    | refl => exact ⟨0, by rw [pow_zero, one_apply_self]; exact one_ne_zero⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, mul_apply]
      exact ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero hn hbc)).trans_le
        (ENNReal.le_tsum _))

/-- **The support of the Green kernel**: `green K i j ≠ 0` exactly when `j` is reached from `i`
along a chain of nonzero entries of `K` (the empty chain included). -/
theorem green_apply_ne_zero_iff (K : NonnegKernel ι) (i j : ι) :
    green K i j ≠ 0 ↔ Relation.ReflTransGen (fun a b => K a b ≠ 0) i j := by
  rw [← exists_pow_apply_ne_zero_iff, green_apply, Ne, ENNReal.tsum_eq_zero, not_forall]

end NonnegKernel

end
