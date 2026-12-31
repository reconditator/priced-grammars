/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.LocalSurvival

/-!
# A first-moment bound on the mass that does not finish

For a law `Q` on a countable skeleton, the union bound at a node reads
`1 − T_Q(x)(R) ≤ (M_Q • (1 − x))(R)` for `x ≤ 1`
(`CountableSkeleton.one_le_generatingMap_add_meanMatrix_smul`). Iterated, it bounds the mass not
finished by the tree system's iterates by the mean matrix's powers, and starting the iteration at
`T_Q(0)` (the probability that a node has no child) bounds the mass that does not finish by the
mean number of nodes at depth `m` that have a child:
`1 − q(R) ≤ (M_Q^m • (1 − T_Q(0)))(R)` at every depth `m`.

## Main results

* `CountableSkeleton.one_sub_generatingMap_iterate_le` — for a law and `x ≤ 1`,
  `1 − T_Q^m(x)(R) ≤ (M_Q^m • (1 − x))(R)`.
* `CountableSkeleton.one_sub_extinctionVector_le_meanMatrix_pow_smul` — for a law, at every depth
  `m`, `1 − q(R) ≤ (M_Q^m • (1 − T_Q(0)))(R)`.

## Modeling decisions

* The bounds hold for every law on every countable skeleton; values are in `[0, ∞]` with truncated
  subtraction.

## Scope

* These are upper bounds only. A law finishes from `R` when the right-hand side tends to zero along
  some sequence of depths; no converse is claimed.

## Tags

countable skeleton, tree system, union bound, first moment, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The iterated union bound**: for a law and `x ≤ 1`, the mass not finished after `m` rounds of
the tree system from `x` is at most the mean matrix's `m`-th power applied to `1 − x`. -/
theorem one_sub_generatingMap_iterate_le (Q : G.ProperLaw) {x : V → ℝ≥0∞} (hx : x ≤ 1) (m : ℕ)
    (R : V) :
    1 - (G.generatingMap Q.rows)^[m] x R ≤ (G.meanMatrix Q.rows ^ m • fun S => 1 - x S) R := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    have hx1 : (G.generatingMap Q.rows)^[m] x ≤ 1 := by
      rw [← Function.iterate_fixed (generatingMap_one Q) m]
      exact (G.generatingMap Q.rows).monotone.iterate m hx
    rw [Function.iterate_succ_apply', (NonnegKernel.pow_succ_smul _ m _).2]
    refine tsub_le_iff_left.2 ((one_le_generatingMap_add_meanMatrix_smul Q hx1 R).trans
      (add_le_add le_rfl ?_))
    exact NonnegKernel.smul_mono_right _ (fun S => ih S) R

/-- **The mass that does not finish is at most the mean number of nodes with a child at depth
`m`**: for a law, `1 − q(R) ≤ (M_Q^m • (1 − T_Q(0)))(R)` at every `m`, where `1 − T_Q(0)(S)` is the
probability that an `S`-node has a child. -/
theorem one_sub_extinctionVector_le_meanMatrix_pow_smul (Q : G.ProperLaw) (m : ℕ) (R : V) :
    1 - G.extinctionVector Q.rows R ≤
      (G.meanMatrix Q.rows ^ m • fun S => 1 - G.generatingMap Q.rows 0 S) R := by
  have h0 : G.generatingMap Q.rows 0 ≤ 1 := by
    rw [← generatingMap_one Q]
    exact (G.generatingMap Q.rows).monotone zero_le
  refine le_trans (tsub_le_tsub_left ?_ 1) (one_sub_generatingMap_iterate_le Q h0 m R)
  rw [extinctionVector_apply_eq_iSup, ← Function.iterate_succ_apply]
  exact le_iSup (fun n => (G.generatingMap Q.rows)^[n] 0 R) (m + 1)

end CountableSkeleton

end PricedGrammars
