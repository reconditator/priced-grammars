/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableKilledWalkWitness
public import PricedGrammars.Witness.CountableRootlessFlowWitness
import PricedGrammars.Witness.CountableCountSystemReadingsWitness
import PricedGrammars.Witness.CountableInexactChainReadingsWitness

/-!
# Witnesses of measuring on countable skeletons, stated whole

Three witness statements, each one conjunction of facts proved in the witness modules it imports,
in the witness's own namespace.

* The inexact chain: the readings of the standing clause of the entropy-and-charge readings, five
  holding and the accumulated-charge ones failing, with the expected charge in its tree-law
  visitation form.
* The rootless flow: the invariant measures are the `c·2^n`, the only harmonic function is zero, the
  count system at its expected uses is unique; the tree-law visitation, the expected size `7/3`; the
  flows `(Gr_Q(s, ·) + ϰ_c)·Q` conserve flow, are anchored and strictly positive, and are the
  tree-law expected uses of no law for `c ≠ 0`.
* The killed walk: a positive harmonic function, which the symmetric mean matrix makes an
  invariant measure; the expected sizes `5/2, 15/4, 35/8`; finite expected charge; the count
  system at its expected uses has a second finite solution.

## Main results

* `CountableSkeleton.InexactChainWitness.standingClause_treeLawVisitation_readings`
* `CountableSkeleton.RootlessFlowWitness.rootlessFlow_readings`
* `CountableSkeleton.KilledWalkWitness.killedWalk_readings`

## Modeling decisions

* Each package states its parts as proved; nothing is added. The killed walk's strictly positive
  flow of infinite total is `CountableSkeleton.KilledWalkWitness.infiniteTotal_counterexample_pos`
  and the terminal rule in the class of bounded blocks is
  `CountableSkeleton.LeastFixedPointWitness.boundedBlocks_refs_readings`, each in its witness
  module.

## Scope

* Decimal values (`0.174289`, the relative residual of the harmonic function) are not stated.

## Tags

witness, countable skeleton, standing clause, count system, invariant measure, harmonic function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- **The standing clause on the inexact chain, whole**, at the law `(1/2, 1/2)` and the unit
charge: the readings of `CountableSkeleton.InexactChainWitness.standingClause_readings`, and the
expected charge in its tree-law visitation form `Σ_R v_{R_0}(R)·d(R) = 2` against `x(R_0) = 3`. -/
theorem standingClause_treeLawVisitation_readings :
    ((∀ n, ∑' b : passStop.Production n,
          halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b =
        solvedCharge n) ∧
      (∀ n (b : passStop.Production n),
        halfLaw.rows n b * passStop.prodCharge passStop.unitCharge solvedCharge b =
          shares n b * solvedCharge n) ∧
      (∀ n, (halfLaw.rows n false).toReal *
            (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) false).toReal -
          (solvedCharge n).toReal * (halfLaw.rows n false).toReal =
        (solvedCharge n).toReal * ((shares n false).toReal - (halfLaw.rows n false).toReal)) ∧
      (∀ n, ∑ b : Bool, (halfLaw.rows n b).toReal *
          Real.log ((passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal /
            ((shares n b).toReal * (solvedCharge n).toReal)) = Real.log 2 ∧
        -∑ b : Bool, (halfLaw.rows n b).toReal * Real.log (halfLaw.rows n b).toReal =
          Real.log 2) ∧
      (∀ n, -Real.log (∑ b : Bool, ((shares n b).toReal * (solvedCharge n).toReal /
          (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal) ^ 2) =
        Real.log 2) ∧
      (∑' τ : passStop.Derivation 0,
          passStop.derivMass halfLaw.rows τ * Derivation.accumulatedCharge passStop.unitCharge τ =
        2 ∧ solvedCharge 0 = 3) ∧
      passStop.expectedCharge passStop.unitCharge halfLaw.rows 0 = 2 ∧
      (∀ n, (solvedCharge n).toReal * (∑ b : Bool, (shares n b).toReal *
            (passStop.prodCharge passStop.unitCharge solvedCharge (R := n) b).toReal -
          (solvedCharge n).toReal) = (1 + 2 ^ n) ^ 2) ∧
      (∀ n, ∑ b : Bool, (halfLaw.rows n b).toReal * (passStop.prodCharge passStop.unitCharge
            (passStop.expectedCharge passStop.unitCharge halfLaw.rows) (R := n) b).toReal ^ 2 -
          (∑ b : Bool, (halfLaw.rows n b).toReal * (passStop.prodCharge passStop.unitCharge
            (passStop.expectedCharge passStop.unitCharge halfLaw.rows) (R := n) b).toReal) ^ 2 =
        1) ∧
      passStop.expectedSize halfLaw.rows 0 = 2 ∧
      (passStop.chartInv passStop.unitCharge halfLaw 0 false = 4⁻¹ ∧
        passStop.chartInv passStop.unitCharge halfLaw 0 true = 3 / 4) ∧
      (shares 0 false = 6⁻¹ ∧ shares 0 true = 5 / 6)) ∧
    (∑' R, passStop.treeLawVisitation halfLaw.rows 0 R *
        passStop.chargePerNode passStop.unitCharge halfLaw.rows R = 2 ∧
      solvedCharge 0 = 3) :=
  ⟨standingClause_readings, tsum_treeLawVisitation_mul_chargePerNode_halfLaw⟩

end InexactChainWitness

namespace RootlessFlowWitness

/-- **The rootless flow, whole.** The finite invariant measures of the mean matrix are the
`ϰ_c = c·2^n`, `c < ∞`; the only finite nonnegative harmonic function is zero; the count system at
the law's expected uses has one finite solution, the expected charge; the tree-law visitation from
`s` is `(1, 2/3, 1/3, 1/6, …)` and the expected size `7/3`; for every `c < ∞` the flow
`(Gr_Q(s, ·) + ϰ_c)·Q` conserves flow with root mass `𝟙_s`, is anchored and strictly positive, and
for `c ≠ 0` it is the tree-law expected uses of no law. Here the charge is the unit charge. -/
theorem rootlessFlow_readings :
    (∀ ϰ : Option ℕ → ℝ≥0∞, ϰ ∈ rootlessSkeleton.invariantMeasureCone rootlessLaw.rows ↔
      ∃ c, c ≠ ⊤ ∧ ϰ = invariantFn c) ∧
    (∀ {h : Option ℕ → ℝ≥0∞},
      (rootlessSkeleton.meanMatrix rootlessLaw.rows).IsHarmonic h → h = 0) ∧
    (∀ x : Option ℕ → ℝ≥0∞,
      rootlessSkeleton.IsCountSystemSolution rootlessSkeleton.unitCharge
        (fun R p => rootlessSkeleton.treeLawVisitation rootlessLaw.rows none R * rootlessLaw.rows R
            p) x →
      (∀ R, x R ≠ ⊤) →
      x = rootlessSkeleton.expectedCharge rootlessSkeleton.unitCharge rootlessLaw.rows) ∧
    rootlessSkeleton.treeLawVisitation rootlessLaw.rows none = visitFn ∧
    rootlessSkeleton.expectedSize rootlessLaw.rows none = 7 / 3 ∧
    (∀ {c : ℝ≥0∞}, c ≠ ⊤ →
      rootlessSkeleton.ConservesFlow (flow c) (Pi.single none 1) ∧
      rootlessSkeleton.IsAnchored (flow c) (Pi.single none 1) ∧
      (∀ R (p : rootlessSkeleton.Production R), 0 < flow c R p) ∧
      (c ≠ 0 → ∀ Q' : rootlessSkeleton.ProperLaw,
        ¬ ∀ R p, rootlessSkeleton.treeLawExpectedUses Q'.rows none R p = flow c R p)) :=
  ⟨mem_invariantMeasureCone_iff, fun hh => eq_zero_of_isHarmonic hh,
    fun x hx hfin => countSystem_unique x hx hfin, treeLawVisitation_rootlessLaw,
    expectedSize_rootlessLaw,
    fun hc => ⟨conservesFlow_flow hc, isAnchored_flow _, flow_pos _,
      fun hc0 Q' => not_forall_treeLawExpectedUses_eq_flow hc hc0 Q'⟩⟩

end RootlessFlowWitness

namespace KilledWalkWitness

/-- **The killed walk, whole.** The mean matrix is symmetric; `𝔥(n) = 2^n − 2^{−n}/4` is positive
(`𝔥(0) = 3/4`) and harmonic, and so an invariant measure; the expected sizes from `R_0, R_1, R_2`
are `5/2, 15/4, 35/8`; the expected charge `y` is finite at every rule; and `y + 𝔥` is a second
finite solution of the count system at the law's expected uses. Here the charge is the unit charge.
-/
theorem killedWalk_readings :
    (killedWalk.meanMatrix walkLaw.rows).transpose = killedWalk.meanMatrix walkLaw.rows ∧
    harmonicFn 0 = ENNReal.ofReal (3 / 4) ∧ (∀ n, 0 < harmonicFn n) ∧
    (killedWalk.meanMatrix walkLaw.rows).IsHarmonic harmonicFn ∧
    harmonicFn ∈ killedWalk.invariantMeasureCone walkLaw.rows ∧
    (killedWalk.expectedSize walkLaw.rows 0 = ENNReal.ofReal (5 / 2) ∧
      killedWalk.expectedSize walkLaw.rows 1 = ENNReal.ofReal (15 / 4) ∧
      killedWalk.expectedSize walkLaw.rows 2 = ENNReal.ofReal (35 / 8)) ∧
    (∀ n, killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows n ≠ ⊤) ∧
    (killedWalk.IsCountSystemSolution killedWalk.unitCharge
        (fun R p => killedWalk.treeLawVisitation walkLaw.rows 0 R * walkLaw.rows R p)
        (killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn) ∧
      (∀ R, (killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn) R ≠
        ⊤) ∧
      killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows + harmonicFn ≠
        killedWalk.expectedCharge killedWalk.unitCharge walkLaw.rows) :=
  ⟨transpose_meanMatrix, harmonicFn_zero, harmonicFn_pos, isHarmonic_harmonicFn,
    harmonicFn_mem_invariantMeasureCone, expectedSize_walkLaw_values, expectedCharge_ne_top,
    countSystem_not_unique⟩

end KilledWalkWitness

end CountableSkeleton

end PricedGrammars

end
