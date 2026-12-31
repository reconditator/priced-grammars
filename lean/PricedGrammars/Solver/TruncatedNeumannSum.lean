/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.ClusterWitness
public import PricedGrammars.Solver.OneBit
public import PricedGrammars.Solver.PolicyEvaluation
import PricedGrammars.Solver.LadderMatrixAction

/-!
# Truncated Neumann sums of the policy action

At a point `x` the linear part `A_q` of the harmonic policy acts on vectors through `aqApply`, and
its iterates through `aqIter`. This file defines the truncated Neumann sum `S_K v = Σ_{k<K} A_q^k v`
of that action, the object in which a depth-`K` unrolling of a feasibility inequality
`Ψ ≤ r + A_q Ψ` is written, and proves its elementary recursions.

## Main definitions

* `Skeleton.truncSum` — the truncated Neumann sum `Σ_{k<K} A_q^k v`.

## Main results

* `truncSum_zero`, `truncSum_one` — the sum of depth zero vanishes, of depth one is `v`.
* `truncSum_succ` — the tail recursion `S_{K+1} = S_K + A_q^K v`.
* `truncSum_eq_sum_pow_mulVec` — the matrix form `S_K = (Σ_{k<K} A_q^k) v`.
* `ClusterWitness.clusterPsi_eq_certProfileTwo` — the witness potential
  `ClusterWitness.clusterPsi` (defined in `ClusterWitness`) is the certificate profile
  `Skeleton.certProfileTwo` of `OneBit` read on the cluster witness at scale `μ = 2`.

## Modeling decisions

The linear part is the action `aqApply` with matrix `hqMatrix`; `truncSum` is defined for any
`x` and any vector `v`, with no supersolution or positivity hypothesis.

## Scope

This file is a frame: one definition and its recursions. It states no feasibility or
depth-`K` rule, proves no unrolling inequality, and makes no statement about convergence of
the full Neumann series.

## Tags

skeleton, certificate profile, Neumann series, policy matrix
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Truncated sums -/

/-- The **truncated Neumann sum** `Σ_{k<K} A_q^k v` of the `A_q`-action at `x`. -/
noncomputable def truncSum (x v : V → ℝ) (K : ℕ) : V → ℝ :=
  fun R => ∑ k ∈ Finset.range K, G.aqIter x v k R

/-! ### Iterates of the action -/

/-- One iterate of the `A_q`-action is one application of it. -/
@[simp] lemma aqIter_one (x v : V → ℝ) : G.aqIter x v 1 = G.aqApply x v := rfl

/-! ### Recursions of the truncated sum -/

/-- The empty truncated sum vanishes. -/
@[simp] lemma truncSum_zero (x v : V → ℝ) (R : V) : G.truncSum x v 0 R = 0 := by
  simp [truncSum]

/-- The tail recursion `S_{K+1} = S_K + A_q^K v` of the truncated Neumann sum
`S_K = Σ_{k<K} A_q^k v` of the `A_q`-action. -/
lemma truncSum_succ (x v : V → ℝ) (K : ℕ) (R : V) :
    G.truncSum x v (K + 1) R = G.truncSum x v K R + G.aqIter x v K R := by
  simp [truncSum, Finset.sum_range_succ]

/-- The truncated sum of depth one is the vector itself. -/
@[simp] lemma truncSum_one (x v : V → ℝ) (R : V) : G.truncSum x v 1 R = v R := by
  simp [truncSum, aqIter]

/-- The matrix form `S_K = (Σ_{k<K} A_q^k) v`. -/
lemma truncSum_eq_sum_pow_mulVec [DecidableEq V] (x v : V → ℝ) (K : ℕ) (R : V) :
    G.truncSum x v K R = ((∑ k ∈ Finset.range K, G.hqMatrix x ^ k) *ᵥ v) R := by
  simp only [truncSum, G.aqIter_eq_pow_mulVec, Matrix.sum_mulVec, Finset.sum_apply]

end Skeleton

namespace ClusterWitness

open Skeleton

/-- The potential `clusterPsi` of the cluster witness is the certificate profile of its skeleton at
its solved charges `clusterSolvedCharge`, its supersolution `clusterx` and the scale `μ = 2`. -/
lemma clusterPsi_eq_certProfileTwo : clusterPsi
    = clusterG.certProfileTwo clusterSolvedCharge clusterx 2 :=
  rfl

end ClusterWitness

end PricedGrammars
