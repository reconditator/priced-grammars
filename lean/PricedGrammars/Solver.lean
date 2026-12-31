/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Solver.BracketExchangeRate
public import PricedGrammars.Solver.BracketFunctionalInstances
public import PricedGrammars.Solver.BracketIntervalCertificate
public import PricedGrammars.Solver.BracketMomentEnclosure
public import PricedGrammars.Solver.BracketRowsUnconditional
public import PricedGrammars.Solver.BracketVisitation
public import PricedGrammars.Solver.BracketVisitationEnclosure
public import PricedGrammars.Solver.BracketVisitationLimit
public import PricedGrammars.Solver.CertificateFrameShares
public import PricedGrammars.Solver.CertifiedPressureEnclosure
public import PricedGrammars.Solver.ChargeConcavity
public import PricedGrammars.Solver.ChargedBracketEnclosure
public import PricedGrammars.Solver.ChargedCertificateFrameDefect
public import PricedGrammars.Solver.ChargedErrorSourceVariance
public import PricedGrammars.Solver.ChargedLayerSolve
public import PricedGrammars.Solver.ChargedNewton
public import PricedGrammars.Solver.ChargedNewtonRounded
public import PricedGrammars.Solver.ChargedNewtonRoundedBits
public import PricedGrammars.Solver.ChargedNewtonSchedule
public import PricedGrammars.Solver.ChargedOneBitEnvelope
public import PricedGrammars.Solver.ChargedResidualBound
public import PricedGrammars.Solver.ClusterWitness
public import PricedGrammars.Solver.EmphasisSensitivity
public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.Solver.InflatedPredictorCheck
public import PricedGrammars.Solver.IterationCount
public import PricedGrammars.Solver.LadderMatrixAction
public import PricedGrammars.Solver.NewtonFromBelow
public import PricedGrammars.Solver.NewtonFromBelowEnvelope
public import PricedGrammars.Solver.OneBit
public import PricedGrammars.Solver.OneBitEnvelope
public import PricedGrammars.Solver.OnlySelfRefsChargedDefect
public import PricedGrammars.Solver.PolicyEvaluation
public import PricedGrammars.Solver.ResolveChange
public import PricedGrammars.Solver.ResolveChangeSolve
public import PricedGrammars.Solver.ShareStepExplicitRadius
public import PricedGrammars.Solver.SolveSensitivity
public import PricedGrammars.Solver.SolverCalculus
public import PricedGrammars.Solver.SolverJacobianPricingOutput
public import PricedGrammars.Solver.SolverRescale
public import PricedGrammars.Solver.StateLaw
public import PricedGrammars.Solver.StepChargeEqualShareBridge
public import PricedGrammars.Solver.TangentCalculus
public import PricedGrammars.Solver.TangentChainKilledChain
public import PricedGrammars.Solver.TangentChainProductionData
public import PricedGrammars.Solver.TangentSpectralMargin
public import PricedGrammars.Solver.TruncatedNeumannSum
public import PricedGrammars.Solver.UnnormalizedShareSolveDynamics

/-! # Solver — computing and certifying the solved charges

This folder computes the solved charges `Γ̄`, the fixed point of the charged operator
`Φ_{γ,m}` of `ChargedOperator/`, and certifies what a computed state says about them: the
Newton–policy step and its schedule, the tangent calculus that drives it, brackets of `Γ̄` and the
enclosures of the pricing output and its measurements that a bracket gives, layered solves over a
set of rules, and re-solving after a change of skeleton, charge or shares. The standing
assumptions are a finite skeleton, a positive charge `γ` and positive unnormalised shares `m`
(share vectors where a rate needs them); most statements take a nonnegative fixed point
`Γ̄` as a hypothesis rather than constructing it. The fixed point's existence and uniqueness, the
fair schedules and the convergence of the plain iteration are in `ChargedOperator/`.

## Reading order

### The calculus at a trial state

- `SolverCalculus` — residual, error, relative error and its norm, tangent constant, at any state.
- `TangentCalculus` — the affine tangent map: exact at its base point, dominating the operator.
- `TangentSpectralMargin` — the tangent map is subcritical at a supersolution, with its margin.
- `SolverRescale` — how each solver object scales when charge, state and reference scale together.
- `UnnormalizedShareSolveDynamics` — the scheduled iteration and its stopping rule at unnormalised
  shares.

### The Newton–policy step

- `ChargedNewton` — the step, its decrease from a supersolution and the convergence of its iterates.
- `ChargedNewtonSchedule` — step counts from the structural bound to a target relative error.
- `IterationCount` — the two-sided bound on the iteration count `N(μ₀, ε)`, at `1 ≤ μ₀` and
  `ε ≤ 1/2`.
- `ChargedOneBitEnvelope` — one step's graded envelope, exact and with an inexact inner solve.
- `OneBitEnvelope` — the envelope `B(ξ) = ξ(2μ − ξ)/(2μ + 1)` as a named function.
- `ChargedResidualBound` — residual audits and the bracket of a scheduled run from zero.
- `ChargedErrorSourceVariance` — the error source as a priced variance, with its ceiling.
- `NewtonFromBelow` — Newton's step for the reciprocal of the solved charge: from a subsolution it
  stays below.
- `NewtonFromBelowEnvelope` — the rate of that step, and the bracket of the solved charge closed
  from both sides.
- `StateLaw` — the rows read at a state: at a supersolution `y` they form a law that finishes at
  expected charge at most `y`.

### The bounded-depth certificate frame

- `CertificateFrameShares` — the certificate profile and truncated sums, at general charge and
  shares.
- `ChargedCertificateFrameDefect` — soundness of the frame and the depth-one defect.
- `OnlySelfRefsChargedDefect` — the depth-one defect at a rule that references only itself.
- `StepChargeEqualShareBridge` — the frame read at the step charge `1 + cost` and equal shares.
- `PolicyEvaluation` — the affine data of a policy evaluation at the step charge and equal shares.
- `OneBit` — the truncation ladder and the one-bit certificate profile at the step charge.
- `LadderMatrixAction` — the ladder as a Neumann partial sum of the policy matrix.
- `TruncatedNeumannSum` — the truncated Neumann sum of the policy action and its recursions.
- `ClusterWitness` — a witness grammar at which the depth-two certificate inequality fails.

### Brackets and enclosures

- `ChargedBracketEnclosure` — a bracket `y ≤ Γ̄ ≤ x` encloses the pricing output and its radius.
- `BracketVisitation` — the objects an enclosure is read from: row bounds and interval ends.
- `BracketVisitationEnclosure` — the visitation of the pricing output under a bracket.
- `BracketVisitationLimit` — the enclosures close as the bracket closes.
- `BracketFunctionalInstances` — a visit-weighted sum and two functionals under a bracket.
- `BracketMomentEnclosure` — variance and covariance of a statistic under a bracket.
- `BracketRowsUnconditional` — each functional's row, total and limit parts, packaged.
- `BracketExchangeRate` — the exchange rate and the code length enclosed from a bracket; both
  enclosures close.
- `BracketIntervalCertificate` — the interval certificate of the stratum sums from a bracket.
- `CertifiedPressureEnclosure` — the pressure enclosed by the powered bracket matrices.
- `ExpectedChargeCertificates` — corner operators, the accumulated-charge operator of the law and
  the extinction dual for an external law.

### Sensitivity, layers and re-solving

- `SolveSensitivity` — the derivative of `(γ, m) ↦ Γ̄_{γ,m}`, and the solve monotone in the charge.
- `EmphasisSensitivity` — the solve and the chart differentiated in an emphasis `γ·e^h`.
- `InflatedPredictorCheck` — an inflated first-order predictor passes the check for small share
  steps.
- `ShareStepExplicitRadius` — an explicit radius of share steps for that predictor.
- `ChargedLayerSolve` — the solve over the rules off a set of supplied values, and its bands.
- `ResolveChange` — the objects of a warm-started re-solve after a change.
- `ResolveChangeSolve` — what the old solution still gives after a change.

### Also in this folder

The lines below are the titles of the modules, not statements: a title leaves hypotheses out, and
they stand in the module.

* `ChargeConcavity` — Concavity of the solved charge in the charge on a productive skeleton
* `ChargedNewtonRoundedBits` — The rounded Newton solve: dyadic rounding, bit sizes and the step
  count
* `SolverJacobianPricingOutput` — The solver Jacobian through the pricing output, and where its
  resolvent reaches
* `TangentChainKilledChain` — The killed chain of the solver's tangent map, and when its radius
  tends to one
* `TangentChainProductionData` — Production data of the killed chain: subsequences and criteria

## Main results

Names are full; the hypotheses listed are those a reader would otherwise assume away.

- `PricedGrammars.Skeleton.chargedPhiAtShares_le_tangentAffine` — the tangent
  affine map at any nonnegative state dominates `Φ_{γ,m}` on nonnegative states; positive charge,
  positive unnormalised shares, no fixed point needed.
- `PricedGrammars.Skeleton.realRadius_tangentMap_lt_one_of_isSupersolution` — the
  tangent map at a supersolution has spectral radius below one.
- `PricedGrammars.Skeleton.isSupersolution_newtonStep` — the step from a
  nonnegative state with subcritical tangent map is a supersolution; a fixed point is assumed.
- `PricedGrammars.Skeleton.tendsto_newtonIter` — the iterates from a supersolution
  converge to `Γ̄`; a fixed point is assumed; no rate.
- `PricedGrammars.Skeleton.errorNorm_newtonStep_le_and_le_min` — one step from a
  supersolution maps relative error `ξ` to at most `ξ²/(2ξ + 1) ≤ min(ξ/2, ξ²)`.
- `PricedGrammars.Skeleton.errorNorm_newtonIter_structuralBound_le` — from the
  structural bound, an explicit step count (productive depth, degree, multiplicity, least share,
  charge ratio, `log log(1/ε)`) reaches relative error `ε ≤ 1/2`; productive, a share vector.
- `PricedGrammars.Skeleton.sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual`
  — a residual audit: `x − Γ̄ ≤ (1 − J)⁻¹ e_x` at every nonnegative state, with `J` the tangent map
  at `Γ̄` and `e_x` the residual; one-sided.
- `PricedGrammars.Skeleton.newtonBracket_chargedIter_zero` — a scheduled run from
  zero and one step from it bracket `Γ̄`, once the run's tangent map is subcritical.
- `PricedGrammars.UnnormalizedShareSolveDynamics.halts_iff_productive` — under a fair schedule
  the run halts iff the skeleton is productive; `Σ_p m_p ≤ n_R` at unproductive rules, and
  a tolerance below `n_R·γ_min/Σ_p m_p` at every unproductive rule.
- `PricedGrammars.Skeleton.chargedCertProfile_frame_bounds` — soundness of the
  certificate frame: a feasible profile bounds the step's error by half the relative error.
- `PricedGrammars.Skeleton.PricedGrammar.visits_bracket_enclosure` — a sub- and a
  supersolution enclose the visitation of the pricing output; the upper half needs a checked vector.
- `PricedGrammars.Skeleton.PricedGrammar.bracket_enclosures_close` — the enclosures
  of a visit-weighted functional close as the bracket closes; qualitative, no rate.
- `PricedGrammars.Skeleton.certifiedPressure_enclosure` — the powered bracket
  matrices enclose the pressure; an admissible grammar, a share vector and its solved charges;
  the enclosure is stated on the path class.
- `PricedGrammars.SolveSensitivity.fderiv_chargedLfp_apply` — the derivative of the solve in charge
  and unnormalised shares is `(1 − J)⁻¹` applied to the sum of the charge and share differentials;
  productive, strictly positive charge and unnormalised shares.
- `ShareStepExplicitRadius.isSupersolution_inflated_shareStepPredictor_of_radius`
  — an explicit, a posteriori radius of share steps within which the inflated predictor passes.
- `PricedGrammars.ChargedLayer.layer_band` — supplied values within a relative error
  `ε < 1` of `Γ̄` on a set of rules give a layer fixed point within the same relative error of `Γ̄`
  off it; productive, a share vector.
- `PricedGrammars.GrammarChange.unaffectedRules_resolve` — after a change, the rules
  unaffected by it are reference-closed and keep their solved charges.

## Modeling decisions

- **Trial states are vectors on the rules.** Every object reads a state `x : V → ℝ` through the
  production charge `γ_x(p) = γ_p + Σ_S c_p(S)·x(S)`; the only production-indexed inputs are the
  charge and the unnormalised shares. No probability row is edited: rows appear as the pricing
  output at a state, between the two formulas a bracket gives, or as an external law that is only
  read.
- **The reference is an argument.** Errors, ratios and certificates take the reference `Γ̄` (or
  the bracket ends) explicitly and assume it is a nonnegative fixed point; uniqueness of that
  fixed point is the comparison of `ChargedOperator/`.
- **Unnormalised shares and share vectors.** The calculus is stated at positive unnormalised shares
  `m` (a positive number on every production, with no normalisation:
  `Skeleton.IsUnnormalizedShares`); rates and the structural bound use share vectors (unnormalised
  shares summing to the out-degree `n_R` at every rule: `Skeleton.IsShareVector`),
  where the floor of the operator is the least charge.
- **Two strengths of hypothesis for a step**: a trial state with subcritical tangent map for the
  identities, a supersolution for the decrease and the iteration theory.
- **Lean's junk values** (the matrix inverse at a singular matrix, `a / 0 = 0`, an unsummable
  visitation read as `0`) are ruled out by the hypotheses of each statement that reads them.
- **The step charge with equal shares** is where the policy-evaluation frame, the one-bit ladder
  and the cluster witness live; `StepChargeEqualShareBridge` identifies the general frame with it
  there.

## Scope

- No quadratic rate as a separate contraction theorem: the step bounds are the graded cap
  `ξ²/(2ξ + 1)`, from a supersolution and, for the step from below, from a positive subsolution
  (`NewtonFromBelowEnvelope`), and the step counts from the structural bound; the
  structural bound is crude in the charge and the shape, and only upper envelopes are proved.
- Inexact inner solves are treated for one step. A run of steps with an error at each is treated
  only for iterates rounded up inside a window (`ChargedNewtonRounded`); no damped step, no start
  that is not a supersolution with `ρ(D_x) ≥ 1`.
- The bracket enclosures need a checked vector for their upper halves, and their limits are
  qualitative; the pressure enclosure is stated on the path class only.
- The certificate frame is sound one-sidedly: a failed certificate says nothing about the bound. No
  bounded certificate depth suffices: for every `K ≥ 1` an admissible grammar at equal shares, with
  a strict supersolution at error norm one, has a rule at which every certificate of depth at most
  `K` fails by `11/1000·Γ̄`
  (`PricedGrammars.ClusterFamilyWitness.exists_charged_bounded_depth_defeated`, in
  `Witness/ChargedClusterFamilyWitness`). `ClusterWitness` here defeats depth two for one potential.
- The share-step radius is a posteriori (it reads `Γ̄` at the old shares) and not sharp; joint
  steps of charge and shares are not treated; the derivatives are first order.
- At exact supplied values the layer's fixed point is exact for every supplied set; one
  evaluation of the layer operator returns the exact values when no rule off the supplied set
  references another such rule. The bands are about fixed points, not about the iterations that
  compute them.
- The policy-evaluation objects and the one-bit ladder are stated at the step charge `1 + cost`
  and equal shares only.

## Tags

solved charge, Newton step, policy iteration, tangent map, supersolution, bracket, certificate,
enclosure, sensitivity, re-solve
-/
