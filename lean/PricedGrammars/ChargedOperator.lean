/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.ChargedOperator.AssignMatrixPattern
public import PricedGrammars.ChargedOperator.ChargedAtShares
public import PricedGrammars.ChargedOperator.ChargedAtSharesWellPosed
public import PricedGrammars.ChargedOperator.ChargedCoherence
public import PricedGrammars.ChargedOperator.ChargedLfp
public import PricedGrammars.ChargedOperator.ChargedLfpComap
public import PricedGrammars.ChargedOperator.ChargedRate
public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.ChargedOperator.ChargedSolveBracket
public import PricedGrammars.ChargedOperator.ChargedSolveDynamics
public import PricedGrammars.ChargedOperator.ChargedSubcritical
public import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence
public import PricedGrammars.ChargedOperator.ChargedWellPosed
public import PricedGrammars.ChargedOperator.ComponentLocality
public import PricedGrammars.ChargedOperator.ConcaveUniqueness
public import PricedGrammars.ChargedOperator.CondensationRadius
public import PricedGrammars.ChargedOperator.Convergence
public import PricedGrammars.ChargedOperator.Divergence
public import PricedGrammars.ChargedOperator.Epochs
public import PricedGrammars.ChargedOperator.ExitProductionWitness
public import PricedGrammars.ChargedOperator.HarmonicPolicyJacobian
public import PricedGrammars.ChargedOperator.HomogeneousProductionCharge
public import PricedGrammars.ChargedOperator.MeanMatrixIrreducibility
public import PricedGrammars.ChargedOperator.MeanMatrixMulVec
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.ChargedOperator.ProductionCharge
public import PricedGrammars.ChargedOperator.ProductionChargeDerivative
public import PricedGrammars.ChargedOperator.ProductionChargePositive
public import PricedGrammars.ChargedOperator.Productivity
public import PricedGrammars.ChargedOperator.ReachClosedOperator
public import PricedGrammars.ChargedOperator.ReferenceSelection
public import PricedGrammars.ChargedOperator.RowNormalizedLaw
public import PricedGrammars.ChargedOperator.Schedules
public import PricedGrammars.ChargedOperator.ShareCeilingFence
public import PricedGrammars.ChargedOperator.StepAtShares
public import PricedGrammars.ChargedOperator.StepAtSharesPersistence
public import PricedGrammars.ChargedOperator.StepAtSharesSchedules
public import PricedGrammars.ChargedOperator.StepProductionChargeBounds
public import PricedGrammars.ChargedOperator.SubcriticalCertificate
public import PricedGrammars.ChargedOperator.SubsolutionFloor

/-! # ChargedOperator — the charged operator and its fixed point

The solved charges `Γ̄` of a priced grammar are the fixed point of the charged operator
`Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹`, with production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`
(`Skeleton.prodCharge`); at the fixed point it is the solved charge through the production, `Γ̄(p)`.
This folder solves that operator at every positive charge `γ` and every share vector `m` (positive,
summing to `n_R` at every rule), on every skeleton: a nonnegative fixed point exists exactly when
the skeleton is productive, it is unique, it is the least supersolution and the limit of every fair
scheduled iteration from every nonnegative start, with two-sided geometric envelopes; at a
non-productive rule every such iteration diverges to `+∞`. The from-zero solve `Skeleton.chargedLfp`
names the fixed point without an existence hypothesis. The folder also carries the step-charge,
equal-share operator where the theory began, the affine identity `Γ̄ = d_γ + M·Γ̄` that reads the
solved charges through the mean matrix, the certificates that the mean matrix has spectral radius
below one, the bridge from that spectral condition to extinction of the branching, and the Neumann
solutions of the mean and covariance systems.

## Reading order

### The operator at the step charge

* `StepProductionChargeBounds` — at the step charge `1 + cost` and a nonnegative state every
  production charge is at least `1`, so `Φ` divides by a positive sum.
* `Convergence` — below a nonnegative post-fixed point, the synchronous iteration from `0` rises
  and converges.
* `Productivity` — a production of each productive rule into smaller productive depth, the
  structural bound, and convergence on a productive skeleton.
* `Divergence` — divergence at every non-productive rule; convergence everywhere iff productive.
* `Schedules` — fair schedules for the asynchronous iteration, and their finite windows.
* `Epochs` — stretches of a schedule in which every rule is recomputed at least once.
* `SubsolutionFloor` — at positive shares a nonnegative subsolution lies below every nonnegative
  supersolution.
* `StepAtShares` — unnormalised shares inside the harmonic mean, and the number `(√17 − 1)/4`, the
  solved charge of a one-rule witness grammar.
* `StepAtSharesPersistence` — monotonicity, envelopes and convergence of the operator at shares.
* `StepAtSharesSchedules` — the asynchronous iteration of the operator at shares.
* `ConcaveUniqueness` — concavity through `0`, uniqueness of the fixed point at shares, global
  convergence.
* `HomogeneousProductionCharge` — the production charge with its base `1 + cost` removed, for
  rescaled states.
* `HarmonicPolicyJacobian` — the harmonic policy and the closed-form solver Jacobian at equal
  shares; on a productive skeleton, a production that avoids a given nonempty set of rules.
* `ReferenceSelection` — the choice of one reference in each production, and the matrices that
  count the productions of a rule by the reference chosen.

### The operator at a general charge and share vector

* `ProductionCharge` — the production charge with the charge as a parameter; the equal-share
  identity and the affine identity.
* `ProductionChargePositive` — a positive charge keeps every production charge positive at a
  nonnegative state.
* `ChargedWellPosed` — functions in place of the charge without free derivations, and uniqueness of
  positive charged fixed points.
* `ChargedAtSharesWellPosed` — a nonnegative function with no free derivation in place of the
  charge: on a productive skeleton, exactly one fixed point at subnormalised shares, strictly
  positive, with a floor. If the function is positive on the productions that reference no rule,
  every production charge is positive at a positive state.
* `ChargedCoherence` — coherence of an arbitrary row with a trial state gives the affine identity.
* `ChargedAtShares` — the operator carrying both a charge and a share vector.
* `ChargedSolve` — the solve objects: schedules, stopping rule, super- and subsolutions, the
  from-zero solve.
* `ChargedSolveBracket` — brackets of the fixed point by sub- and supersolutions, packaged for a
  solver.
* `ChargedSolveDynamics` — existence iff productive, uniqueness, bounds and fair convergence.
* `ChargedUnproductiveDivergence` — divergence off the productive set at every positive charge and
  share vector.
* `ExitProductionWitness` — an exit and strong connectivity do not certify productivity (a witness).
* `ChargedLfp` — the from-zero solve is the fixed point, and the chart prices
  through any fixed point.
* `ChargedRate` — two-sided geometric envelopes of the scheduled iteration around `Γ̄`.
* `ReachClosedOperator` — the operator at a reachable rule reads only the reach of the start.
* `ChargedLfpComap` — the from-zero solve pulls back along a reference-closed embedding.
* `ProductionChargeDerivative` — the harmonic policy at a charge and the differential of the
  production charge.

### Mean matrices, subcriticality and the spectral radius

* `AssignMatrixPattern` — which entries of a mean matrix are positive, read off the productions.
* `Moments` — the mean matrix of a row, the variance and covariance sources, the Neumann solutions.
* `RowNormalizedLaw` — the row normalised from a positive production function, a comparison
  object.
* `ChargedSubcritical` — the reachability certificate for `ρ(M) < 1` from the affine identity.
* `SubcriticalCertificate` — spectral radius below one makes a proper law subcritical: its expected
  generation sizes tend to zero.
* `CondensationRadius` — the spectral radius is the supremum over the condensation blocks.
* `ComponentLocality` — component-local facts: block radius bounds, block-wise subcriticality,
  locality of the solve.
* `ShareCeilingFence` — on a productive skeleton, a closed-form ceiling on the radius at every share
  vector.
* `MeanMatrixIrreducibility` — when the mean matrix is irreducible.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `MeanMatrixMulVec` — The mean matrix applied to a vector

## Main results

* `Skeleton.productive_iff_forall_exists_lim` — at the step charge and equal shares, the
  synchronous iteration from `0` converges at every rule iff the skeleton is productive.
* `Skeleton.fixedPointAtShares_unique` — at the step charge and positive unnormalised shares, at
  most one nonnegative fixed point; no productivity hypothesis.
* `Skeleton.eq_chargePerNode_add_mulVec` — the affine identity `x = d_γ + M·x` at equal shares, at
  every state with positive production charges (not only at a fixed point).
* `Skeleton.chargedFixedPoint_unique` — at equal shares and a nonnegative function in place of the
  charge, on a nonempty type of rules each of which reaches a charged production, two strictly
  positive fixed points with positive production charges coincide.
* `ChargedSolveDynamics.exists_isNonnegFixedPoint_iff_and_unique` — on every skeleton, at a
  positive charge and a share vector: a nonnegative fixed point exists iff the skeleton is
  productive, and there is at most one.
* `ChargedSolveDynamics.isNonnegFixedPoint_bounds` — productive, positive charge, share vector: the
  least charge `≤ Γ̄ ≤` the structural bound, and `Γ̄` lies below every supersolution.
* `ChargedSolveDynamics.tendsto_chargedIter` — positive charge, positive unnormalised
  shares, given a fixed point: every fair scheduled iteration from every nonnegative start converges
  to it.
* `Skeleton.tendsto_chargedIter_atTop_of_not_isProductive` — positive charge, share vector:
  at a non-productive rule every fair scheduled iteration from a nonnegative start diverges.
* `ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq` — positive
  charge, positive unnormalised shares, productive skeleton: the fixed point is the from-zero solve.
* `ChargedRate.epoch_envelopes` — positive charge, share vector, along any
  sequence of epochs of a fair schedule: the gap to `Γ̄` shrinks at least geometrically, from below
  for the run from `0` and from above for the run from a multiple `a·Γ̄`, `a ≥ 1`.
* `Skeleton.chargedSpectralRadius_lt_one` — at equal shares, a nonnegative function in place of the
  charge with no free derivation on a productive skeleton, at any strictly positive state (not only
  a fixed point): the mean matrix of the assignment has spectral radius below one.
* `SubcriticalCertificate.isSubcritical_of_spectralRadius_lt_one` — for any proper law, a mean
  matrix of spectral radius below one makes the law subcritical; no irreducibility assumed.
* `Skeleton.spectralRadius_meanMatrix_lt_one_iff` — for a nonnegative row, the mean matrix is
  subcritical iff every condensation block is.
* `ShareCeilingFence.ceiling_explicit` — productive skeleton, share vector: the closed-form ceiling
  `(1 − w^|V|)^(1/|V|)` on the radius of the mean matrix of the pricing output at every positive
  charge, `w` the witness share, positive on a nonempty type of rules
  (`ShareCeilingFence.witnessShare_pos`), so that the ceiling is then below one.
* `Skeleton.meanVector_eq` — under entrywise summability of the powers of the mean matrix,
  the Neumann sum solves the mean system `φ = r̄ + M·φ`.

## Modeling decisions

* **States, charges and shares are real.** A state is `V → ℝ`; a charge and a share vector are
  real production functions passed as separate arguments, so the skeleton's `cost` field is read
  only by the step-charge operator. Signs are hypotheses of the statements, never of the
  definitions. A share vector is positive and sums to `n_R` at every rule; an unnormalised share
  vector (`Skeleton.IsUnnormalizedShares`) asks only positivity.
* **Lean's division.** `a / 0 = 0`; the from-zero solve takes the junk value `0` where the orbit
  from `0` is unbounded. Statements that read a quotient assume the production charges nonzero or
  positive.
* **Schedules.** A schedule is any sequence of finite rule sets; state `t + 1` recomputes exactly
  the rules of `U t`. Fair means every rule is recomputed infinitely often, with no bound on gaps.
* **Two readings of subcriticality.** The spectral one is `ρ(M) < 1`, for the spectral radius of the
  complexified real mean matrix; the operational one, `DerivationLaw.IsSubcritical`, says that the
  expected population of a generation, in `ℝ≥0∞`, tends to zero. Where a Neumann sum is needed,
  `ρ(M) < 1` is carried as entrywise summability of the powers of `M`.
* **Rows given as input.** Mean matrices, moments and the affine identity take an arbitrary real
  row per rule; the instances of interest are pricing outputs. `RowNormalizedLaw` normalises a
  positive production function and is a comparison object, not the pricing output of a charge and
  a share vector.

## Scope

* Convergence and rates are proved only at a charge strictly positive on every production.
* A nonnegative function in place of the charge has, on a productive skeleton and under
  `Skeleton.NoFreeDerivation`, exactly one nonnegative fixed point at positive subnormalised shares
  (`Skeleton.existsUnique_isNonnegFixedPoint_of_noFreeDerivation`); at equal shares its mean matrix
  is subcritical at every strictly positive state. The pricing output at a function positive on the
  productions that reference no rule is in `Pricing/`
  (`Skeleton.existsUnique_pos_isNonnegFixedPoint_of_nonneg`).
* The convergence rate is the linear one of the floor modulus; no superlinear rate, no sharpness
  and no bound on the number of steps before the stopping rule halts is proved. Newton and policy
  steps are in `Solver/`.
* Several modules are at the step charge or at equal shares only (the first group,
  `ProductionCharge`, `ChargedWellPosed`, `ChargedSubcritical`); the general forms are the
  charged-solve modules.
* The bridge goes from spectral radius to extinction only; the converse is not stated here. The
  reachability certificate gives `ρ < 1` with no numerical margin; `ShareCeilingFence` gives an
  explicit ceiling that is not claimed sharp.
* Moments are solved only under the summability hypothesis, which is not discharged here for any
  row. The derivation law itself, its visitation and its moments as expectations are in
  `DerivationLaw/`; the chart and the pricing output as a law are in `Pricing/`.

## Tags

charged operator, expected charge, fixed point, fair schedule, productivity, divergence,
affine identity, subcriticality, spectral radius, Neumann series
-/
