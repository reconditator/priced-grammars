/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableUnboundedRefsWitness
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# The unbounded chain: the finishing law has infinite expected size

On the chain without returns `CountableSkeleton.UnboundedRefsWitness.unboundedChain`, the law
`chainFinishingLaw` finishes
(`CountableSkeleton.UnboundedRefsWitness.isFinishing_chainFinishingLaw`) but has mean `3` at every
rule, with the bounded Perron vector `1` at eigenvalue `3`, and its expected size is infinite from
every rule.

## Main results

* `CountableSkeleton.UnboundedRefsWitness.expectedSize_chainFinishingLaw_eq_top` — infinite
  expected size at every rule.

## Modeling decisions

* The expected size is `CountableSkeleton.expectedSize` (the sum of the generation means).

## Scope

* A witness: one law on one skeleton.

## Tags

witness, countable skeleton, chain, unboundedly many references per production, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedRefsWitness

/-- **The finishing chain law has infinite expected size** at every rule: the expected number of
nodes at depth `n` is at least `3^n ≥ 1`. -/
theorem expectedSize_chainFinishingLaw_eq_top (R : ℕ) :
    unboundedChain.expectedSize chainFinishingLaw.rows R = ⊤ := by
  set P := chainPerronVector chainMean_chainFinishingLaw
  have hP : P.radius = 3 ∧ P.vec = fun _ => 1 := ⟨rfl, rfl⟩
  rw [expectedSize_apply]
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
    (ENNReal.tsum_le_tsum fun n => le_trans ?_ (P.le_pow_smul_one n R)))
  rw [hP.1, hP.2]
  simp only [ciSup_const, inv_one, one_mul, mul_one]
  exact one_le_pow₀ (by norm_num)

end UnboundedRefsWitness

end CountableSkeleton

end PricedGrammars
