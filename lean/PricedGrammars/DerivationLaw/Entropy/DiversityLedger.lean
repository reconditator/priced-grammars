/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.RelativeEntropy
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The log-diversity vector and its visit identity

The *log-diversity vector* of a real assignment `Q` on a skeleton is the
vector `ln D` solving the affine system

  `ln D(R) = H(R) + Σ_S M(R, S) · ln D(S)`,

where `H(R) = Σ_p (−Q(p∣R) · log Q(p∣R))` is the rule's own entropy over its
productions and `M = G.meanMatrix Q` is the assignment's mean matrix, whose
`(R, S)` entry is the expected number of type-`S` children a use of `R` makes.
The exponential `D(R) = exp (ln D(R))` is the rule's *diversity*.

This module defines the rule entropy, the log-diversity vector and the diversity,
and proves the visit identity in both of its readings.

**The visit identity, read twice.** Under subcriticality the same number is both
the solve of the above system at the start rule and the visit-weighted total of the
per-rule entropies, `Σ_R v_s(R) · H(R)`, where `v_s` is the expected number of
times a derivation started at `s` visits `R`. The two readings are the two solves
of one matrix — the system `y = H + M · y` and its transpose
`v = 1[· = s] + Mᵀ · v` — and `sum_mul_eq_of_affine_of_affine_transpose` is that
pairing, stated for an arbitrary matrix and proved by reindexing a double sum.
Instantiated at the mean matrix it is `logDiversity_eq_sum_visits_mul`, and
exponentiated it is `diversity_eq_exp_sum_visits_mul`.

**Standing hypotheses.** Most results below use some of three: the assignment is
nonnegative (`hQ0`), it sums to one at every rule that has productions
(`hQnorm`), and its mean matrix has spectral radius below one (`hrho`). The first
two say `Q` is a probability assignment; the third is what makes the Neumann
series converge, and it is the only one that is about the grammar rather than
about `Q` alone. Positivity of the diversity needs none of them.

## Main definitions

* `PricedGrammars.DerivationLaw.ruleEntropy` — the entropy `H(R)` of a
  rule's own production row.
* `PricedGrammars.DerivationLaw.logDiversity` — the log-diversity vector
  `ln D`, the Neumann solve of `y = H + M · y`.
* `PricedGrammars.DerivationLaw.diversity` — `D = exp (ln D)`.

## Main results

* `PricedGrammars.DerivationLaw.logDiversity_eq_sum_visits_mul` — under
  `hQ0`, `hQnorm` and `hrho`, the log-diversity at a start rule is the
  visit-weighted total of the rule entropies.
* `PricedGrammars.DerivationLaw.diversity_eq_exp_sum_visits_mul` — the
  same identity, exponentiated, under the same hypotheses.
* `PricedGrammars.DerivationLaw.logDiversity_eq_add_mulVec`,
  `PricedGrammars.DerivationLaw.logDiversity_apply_eq_add_sum` — under
  `hrho`, the log-diversity vector solves its system, in vector and pointwise form.
* `PricedGrammars.DerivationLaw.ruleEntropy_nonneg` — a probability
  row has nonnegative entropy.
* `PricedGrammars.DerivationLaw.diversity_pos` — the diversity is
  strictly positive, with no hypothesis at all.
* `PricedGrammars.Skeleton.continuous_ruleEntropy` — the vector of the rule entropies is continuous
  in the assignment.

The bound `Real.mul_neg_log_le_negMulLog` (`negMulLog` dominates `x ↦ x·(−log s)` on
`[0, s]`) is in `PricedGrammars.Classical.InformationTheory.NegMulLogBounds`; the pairing
of a solve with the transpose solve, for an arbitrary matrix
(`Matrix.sum_mul_eq_of_affine_of_affine_transpose`), is in
`PricedGrammars.Classical.NonnegMatrix.NeumannInverse`.

## Modeling decisions

* **The assignment is an input.** `logDiversity` is stated for an arbitrary real assignment
  `Q` on the productions of a `Skeleton` over a finite `V`. The law it is meant for is
  the charged base's `Condensation.baseAssign`, the pricing output of a strictly positive
  field; `Condensation.sum_baseAssign` checks that this law meets the normalisation
  hypothesis.
* **Standing hypotheses.** Nonnegative rows, rows summing to one at every rule, and a mean matrix of
  spectral radius below one (`hrho`), each asked only by the results that use it. Positivity of the
  diversity needs none of them.
* **Real layer, natural logarithm.** Everything is over `ℝ`, and the entropies are in nats.

## Scope

The solve and the visit identity are proved only under the subcriticality
hypothesis `hrho`; at a critical or supercritical assignment the Neumann solve is still defined,
but nothing here says what it is. The identity pairs the log-diversity with the expected visits
`PricedGrammars.CriticalVisits.visits`; its reading as the entropy of the derivation law
is not stated here. The charged-base instance `Condensation.sum_baseAssign` asks for a
productive grammar at all and a strictly positive field, and it discharges the
normalisation hypothesis only, not subcriticality.

## Implementation notes

### Two layers, and the `Z`/`z` notation

The objects here are on the real layer: a `Skeleton` over a finite `V` carries
real-valued assignments, entropies and Neumann solves, with nonnegativity carried
as explicit hypotheses, declared in the namespace
`PricedGrammars.DerivationLaw`. Their extended-real counterparts — the
offspring law and its derivation weights, the score gauge, the graded masses — are
declared in `DerivationLaw`, `ScoreTransform`, `GradedMass` and `ScoreRay`,
where no finiteness hypothesis is needed to state them. A quantity on both layers
is related by a named bridge, as in
`PricedGrammars.DerivationLaw.prodProb_eq_toReal`: the real
object is the `toReal` of its extended-real counterpart (under a finiteness
hypothesis where one is needed).

On both layers `Z` names a vector (a potential, the solve of the one-step
recursion) and `z` a scalar (a multiplier, the per-step factor; on `ℝ` the
exponential of an additive score).

### Why the log-diversity is the Neumann solve, and not a least fixed point

`logDiversity` is *defined* as `Matrix.neumannSolve`, the entrywise
series `Σ_k M^k · H`, rather than as a least fixed point of the affine operator.
Solvability and uniqueness are then `Matrix.neumannSolve_eq` and
`Matrix.eq_neumannSolve`, applied rather than re-proved. Under subcriticality the
affine system has exactly one solution, so "the least" and "the" fixed point are
the same vector. The definition is total; the statements that identify it with a
solve or an entropy total carry `hrho`.

### The rule entropy is the library's `entropy` at a rule's row

`ruleEntropy` is `InformationTheory.entropy` evaluated on a
rule's production row over the full index. It is given a name because the
log-diversity system reads it as a vector indexed by rules, not because it is a new
object; `ruleEntropy_def` is the unfolding.

## Tags

diversity, entropy, log-diversity, Neumann series, skeleton, visitation
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace DerivationLaw

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The pairing of a solve with its transpose solve -/

/-! ### The log-diversity objects -/

/-- **The entropy of a rule's own production row**: `H(R) = Σ_p −Q(p∣R)·log Q(p∣R)`,
the Shannon entropy of the assignment restricted to the productions of `R`. -/
noncomputable def ruleEntropy (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (R : V) : ℝ :=
  InformationTheory.entropy Finset.univ (Q R)

omit [DecidableEq V] in
/-- The rule entropy, unfolded to its sum. -/
theorem ruleEntropy_def (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    ruleEntropy G Q R = ∑ p : G.Production R, Real.negMulLog (Q R p) := rfl

/-- **The log-diversity vector** `ln D` of an assignment: the Neumann solve of the affine system
`y = H + M · y` whose sources are the rules' own entropies and whose matrix is the assignment's mean
matrix. Its value at a rule is that rule's log-diversity; it carries no start rule, because the
system does not have one. JUNK VALUE: `0` at a coordinate whose series is not summable. -/
noncomputable def logDiversity (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) :
    V → ℝ :=
  Matrix.neumannSolve (G.meanMatrix Q) (ruleEntropy G Q)

/-- **The diversity of a rule**, `D(R) = exp (ln D(R))`: the exponential of the log-diversity. It is
`1` where the series of the log-diversity is not summable. -/
noncomputable def diversity (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (R : V) : ℝ :=
  Real.exp (logDiversity G Q R)

/-! ### The rule entropy is nonnegative -/

omit [DecidableEq V] in
/-- **A probability row has nonnegative entropy.** Each production's share lies
in `[0, 1]`, where `−x·log x` is nonnegative. -/
theorem ruleEntropy_nonneg (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1) (R : V) :
    0 ≤ ruleEntropy G Q R := by
  rw [ruleEntropy_def]
  refine Finset.sum_nonneg fun p _ => Real.negMulLog_nonneg (hQ0 R p) ?_
  rw [← hQnorm R]
  exact Finset.single_le_sum (fun q _ => hQ0 R q) (Finset.mem_univ p)

/-! ### The log-diversity vector solves its system -/

/-- **The log-diversity vector solves the log-diversity system**, in vector form. Here `Q` is
subcritical. -/
theorem logDiversity_eq_add_mulVec (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) :
    logDiversity G Q = ruleEntropy G Q + G.meanMatrix Q *ᵥ logDiversity G Q :=
  Matrix.neumannSolve_eq (Matrix.summable_pow_apply_of_spectralRadius_lt_one hrho) _

/-- **The log-diversity vector solves the log-diversity system**, rule by rule: a rule's
log-diversity is its own entropy plus the mean-matrix-weighted total of its children's
log-diversities. Here `Q` is subcritical. -/
theorem logDiversity_apply_eq_add_sum (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    logDiversity G Q R
      = ruleEntropy G Q R + ∑ S, G.meanMatrix Q R S * logDiversity G Q S := by
  have h := congrFun (logDiversity_eq_add_mulVec G Q hrho) R
  rwa [Pi.add_apply, Matrix.mulVec_apply_eq_sum] at h

/-! ### Sign -/

/-- **The diversity is strictly positive**, with no hypothesis on the grammar or
on the assignment: it is an exponential. Positivity is the only sign property
asserted here. -/
theorem diversity_pos (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ) (R : V) :
    0 < diversity G Q R :=
  Real.exp_pos _

/-! ### The visit identity -/

/-- **The visit identity.** The log-diversity of the start rule is the visit-weighted total of the
rules' own entropies: each rule contributes its entropy once per expected visit. The left side is
the solve of the log-diversity system, the right side the solve of its transpose paired against the
sources — one number, two computations. Here `Q` is proper and subcritical. -/
theorem logDiversity_eq_sum_visits_mul (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    logDiversity G Q s
      = ∑ R, CriticalVisits.visits G Q s R * ruleEntropy G Q R :=
  (sum_mul_eq_of_affine_of_affine_transpose
    (fun R => logDiversity_apply_eq_add_sum G Q hrho R)
    (fun R => CriticalVisits.visits_renewal hQ0 hQnorm hrho s R)).symm

/-- **The two solves are one number.** The diversity of the start rule is the exponential of the
visit-weighted entropy total — the log-diversity vector solved once globally and the visitation
solved once transposed agree. Here `Q` is proper and subcritical. -/
theorem diversity_eq_exp_sum_visits_mul (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQ0 : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (s : V) :
    diversity G Q s
      = Real.exp (∑ R, CriticalVisits.visits G Q s R * ruleEntropy G Q R) := by
  rw [diversity, logDiversity_eq_sum_visits_mul G Q hQ0 hQnorm hrho]

/-! ### The charged base's law meets the log-diversity vector's hypotheses -/

end DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The row entropies are continuous in the law. -/
theorem continuous_ruleEntropy : Continuous fun P : G.ProdFun => DerivationLaw.ruleEntropy G P :=
  continuous_pi fun R => continuous_finsetSum _ fun p _ => Real.continuous_negMulLog.comp
    ((continuous_apply p).comp (continuous_apply R))

end Skeleton

end PricedGrammars
