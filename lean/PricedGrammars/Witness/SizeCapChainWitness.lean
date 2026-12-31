/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Witness.ChainTruncationWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# One derivation per size along the sweep at any ratio cap

The grammar `S → a⟨S⟩ | b` (`ChainTruncationWitness.skeleton`) has exactly one derivation of each
size `n ≥ 1`, one cyclic component `{S}`, reachable and rigid, and discovery exponent `0` at every
proper, strictly positive, subcritical base; the distinct count of any draws is at most the largest
size drawn. This file runs the budgeted sweep at an arbitrary ratio cap `C` (`CappedRamp.RatioCap`)
over an arbitrary repeat measure `ℛ` (`RepeatMeasure`) on it and reads two rates from the sweep's
contract `CappedRamp.IsBudgetedSweep C` alone.

Every stage law is a member of the size family truncated at its frontier `J_j ≥ 1`, and such a
member discovers at most `J + ln M / ln(1/r) + 1/(1 − r)` derivations in `M` draws, `r` the
base's probability of the stay `S → a⟨S⟩`
(`ChainTruncationWitness.toReal_expectedDistinct_single_le`): at a fixed stage the expected distinct
count of `M` draws is `O(ln M)`. The contract keeps the expected repeat fraction of the run at the
end of every stage within the budget `δ`, so the run's first `N_{j+1}` draws carry at least `(1 −
δ)·N_{j+1}` distinct derivations in expectation; the history carries at most its `N_j ≤ N_{j+1}/e`
draws, the stage at most `J_j + O(ln N_{j+1})`, so the frontier is at least `(1 − δ − e⁻¹)·N_{j+1} −
K·ln N_{j+1}` for one constant `K`.

So on this one grammar, `S → a⟨S⟩ | b`, at a proper, strictly positive, subcritical base and on a
clock with slack, the frontier of the budgeted sweep is at least `1 − δ − e⁻¹` times the count, less
a logarithmic term, at every ratio cap (`CappedRamp.chainWitness_stageFrontier_ge`). Nothing is
stated for other grammars.

## Main results

* `CappedRamp.chainWitness_stage_discovery_log` — at every ratio cap, for every sequence of
  stage laws meeting the contract over a proper, strictly positive, subcritical base: at every
  stage `j` there is a constant `K` with at most `K·ln M` distinct derivations in expectation
  among `M ≥ 2` draws of the stage law.
* `CappedRamp.chainWitness_stageFrontier_ge` — at every ratio cap, for every sequence of stage laws
  meeting the contract over a proper, strictly positive, subcritical base, on a clock with slack:
  one constant `K` with frontier `J_j ≥ (1 − δ − e⁻¹)·N_{j+1} − K·ln N_{j+1}` at every stage.
* `CappedRamp.chain_witness` — the witness collected: the exact count, the rigid reachable cyclic
  component, the zero discovery exponent, the pathwise distinct-count bound, and the two rates along
  the sweep `CappedRamp.stageLaws C` of every proper, strictly positive, subcritical base, at every
  ratio cap `C` over every repeat measure, at a budget `δ ∈ (0, 1)`, a tolerance `η > 0`, on a clock
  with slack.

## Modeling decisions

* **Through the contract.** The two rates are stated for every sequence of laws meeting
  `CappedRamp.IsBudgetedSweep C` with the node count as the size; the sweep at `C` meets it by
  `Skeleton.ratioCap_isBudgetedSweep_of_derivations` (the grammar is productive and its
  cyclic component is reachable). The fields read are the qualification of the frontier (`J_j ≥ 1`),
  the membership of the stage law in the family truncated at the frontier, and the bound `δ` on
  the expected repeat fraction of the history extended by the stage. None of them reads the cap
  beyond the frontier's qualification, so every rate holds at every ratio cap with one proof.
* **Measure-free parts reused.** The grammar, its derivations, the exact count, the cyclic
  component, the discovery exponent, the pathwise bound and the discovery bound for a member of a
  truncated family are the declarations of `ChainTruncationWitness`, used by name.
* **Laws named, not built.** The stage laws are those of the sweep, each named by an extremal
  property of the family of the base.
* **Constants.** The logarithmic constant of a stage depends on its frontier and the base's
  probability of the stay; the constant of the frontier floor depends on that probability only, not
  on the cap. The budget `δ < 1` is a hypothesis of the collected statement that its proof does not
  read.

## Scope

* One witness grammar: these are statements about `S → a⟨S⟩ | b`, showing that the sweep's
  frontier can grow linearly in the count while each stage law discovers only logarithmically.
  This is a floor at every ratio cap: a smaller cap cannot lower it, because the floor is read
  from the budget and the shape of the stage laws, not from the certificate.
* The frontier floor is a lower bound read from the budget and the geometric tail of the
  saturated class; nothing here computes a frontier exactly or bounds it from above.
* The rates hold for every repeat measure because they read only the expected repeat fraction,
  which the contract bounds by `δ` for every repeat measure.

## Tags

witness, cyclic component, one derivation per size, rigid component, frontier, ratio cap, repeat
measure, repeat budget, distinct count, logarithmic discovery
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open Skeleton DerivationLaw Condensation ClassInvariantLaw Occupancy StageClock
  ChainTruncationWitness

section Contract

variable {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
  (hPsub : skeleton.IsSubcriticalLaw P) {Pm : ProbabilityMeasure (skeleton.Derivation 0)}
  (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
  {C : RatioCap.{0} (skeleton.Derivation 0)}
  {R : RepeatMeasure (skeleton.Derivation 0)} {δ η : ℝ} {N : ℕ → ℕ}
  {law : ℕ → ProbabilityMeasure (skeleton.Derivation 0)}
  (hsw : IsBudgetedSweep C Pm nodeCount R δ η N law)

include hPm hsw in
/-- Each stage law of a budgeted sweep at a ratio cap is a member of the family truncated at its
frontier, and the frontier is at least `1`. Here the sweep is over the derivation law of a proper
`P` from the start rule. -/
theorem chainWitness_stage_isMember (j : ℕ) :
    1 ≤ stageFrontier C Pm nodeCount R δ η N law j ∧
    ClassInvariantLaw.IsMember (skeleton.derivationMeasure P hPp 0)
      (truncatedSize nodeCount (stageFrontier C Pm nodeCount R δ η N law j))
      (law j : Measure (skeleton.Derivation 0)) := by
  refine ⟨(hsw.qualifying j).1, ?_⟩
  rw [← hPm]
  exact hsw.isMember j

include hPpos hPsub hPm hsw in
/-- **Each stage law of a budgeted sweep at a ratio cap discovers logarithmically**: at every stage
`j` there is a constant `K` with at most `K·ln M` distinct derivations in expectation among `M ≥ 2`
draws of the stage law. Here `P` is proper, strictly positive and subcritical and the base `Pm` is
its derivation law from the start rule. -/
theorem chainWitness_stage_discovery_log (j : ℕ) :
    ∃ K : ℝ, ∀ M : ℕ, 2 ≤ M →
      (DrawFamily.single (law j : Measure (skeleton.Derivation 0)) M).expectedDistinct.toReal ≤
        K * Real.log M := by
  obtain ⟨hJ, hmem⟩ := chainWitness_stage_isMember hPp hPm hsw j
  set J := stageFrontier C Pm nodeCount R δ η N law j
  obtain ⟨hr0, hr1, -⟩ := rows_spec hPp hPpos
  have hlr : 0 < Real.log (P 0 0)⁻¹ := Real.log_pos (one_lt_inv₀ hr0 |>.2 hr1)
  have hK : 0 ≤ (J : ℝ) + (1 - P 0 0)⁻¹ := by
    have : (0 : ℝ) ≤ (1 - P 0 0)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  refine ⟨((J : ℝ) + (1 - P 0 0)⁻¹) / Real.log 2 + 1 / Real.log (P 0 0)⁻¹, fun M hM => ?_⟩
  have h := toReal_expectedDistinct_single_le hPp hPpos hPsub hJ hmem (M := M) (by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlM : Real.log 2 ≤ Real.log M :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hK' : (J : ℝ) + (1 - P 0 0)⁻¹ ≤ ((J : ℝ) + (1 - P 0 0)⁻¹) / Real.log 2 * Real.log M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlM hK
  have hdiv : Real.log M / Real.log (P 0 0)⁻¹ = 1 / Real.log (P 0 0)⁻¹ * Real.log M := by ring
  nlinarith

include hPpos hPsub hPm hsw in
/-- **The frontier of a budgeted sweep at a ratio cap grows at least linearly in the count**: on a
clock with slack there is one constant `K` with `J_j ≥ (1 − δ − e⁻¹)·N_{j+1} − K·ln N_{j+1}` at
every stage `j`. The budget forces `(1 − δ)·N_{j+1}` distinct derivations in expectation; the
history supplies at most its `N_j ≤ N_{j+1}/e` draws, and the stage at most `J_j + ln
N_{j+1}/ln(1/r) + 1/(1 − r)`. Here `P` is proper, strictly positive and subcritical and the base
`Pm` is its derivation law from the start rule. -/
theorem chainWitness_stageFrontier_ge {σ : ℝ} (hN : IsSlackCheckpoints N σ) :
    ∃ K : ℝ, ∀ j : ℕ,
      (1 - δ - Real.exp (-1)) * N (j + 1) - K * Real.log (N (j + 1)) ≤
        (stageFrontier C Pm nodeCount R δ η N law j : ℝ) := by
  obtain ⟨hr0, hr1, -⟩ := rows_spec hPp hPpos
  have hlr : 0 < Real.log (P 0 0)⁻¹ := Real.log_pos (one_lt_inv₀ hr0 |>.2 hr1)
  have h1r : (0 : ℝ) ≤ (1 - P 0 0)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨1 / Real.log (P 0 0)⁻¹ + (1 - P 0 0)⁻¹, fun j => ?_⟩
  set hist := earlierStages N law j with hhist
  set m := stageDrawCount N (N (j + 1)) j with hm
  set J := stageFrontier C Pm nodeCount R δ η N law j with hJdef
  obtain ⟨hJ, hmem⟩ := chainWitness_stage_isMember hPp hPm hsw j
  -- the budget along the run
  have hrep : (hist.extend (law j) m).repeatFraction ≤ δ := hsw.stageRepeatFraction_le j
  have hNpos : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hEt : hist.expectedDistinct ≠ ⊤ := DrawFamily.expectedDistinct_ne_top hist hF
  -- the history has at most `N_{j+1}/e` draws
  have hhistN : (hist.drawCount : ℝ) ≤ Real.exp (-1) * N (j + 1) := by
    cases j with
    | zero =>
      have h0 : hist.drawCount = 0 := by
        simp [hhist, DrawFamily.drawCount, earlierStages]
      rw [h0, Nat.cast_zero]
      positivity
    | succ i =>
      rw [hhist, drawCount_earlierStages_succ hN law i, Real.exp_neg, ← div_eq_inv_mul,
        le_div_iff₀ (Real.exp_pos 1), mul_comm]
      exact hN.exp_mul_le (i + 1)
  have hEle : hist.expectedDistinct.toReal ≤ hist.drawCount := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (DrawFamily.expectedDistinct_le_drawCount hist hF)
    rwa [ENNReal.toReal_natCast] at this
  -- the stage alone
  have hm1 : 1 ≤ m := hN.stageDrawCount_pos j
  have hmN : m ≤ N (j + 1) := by
    have := stageDrawCount_add_drawCount_earlierStages N law j
    omega
  have hS := toReal_expectedDistinct_single_le hPp hPpos hPsub hJ hmem hm1
  have hSt : (DrawFamily.single (law j : Measure (skeleton.Derivation 0)) m).expectedDistinct ≠
      ⊤ :=
    DrawFamily.expectedDistinct_ne_top _ fun _ _ => by
      change IsProbabilityMeasure (law j : Measure (skeleton.Derivation 0))
      infer_instance
  -- the run's distinct count is at most the history's plus the stage's
  have hext : (hist.extend (law j) m).expectedDistinct.toReal ≤
      hist.expectedDistinct.toReal +
        (DrawFamily.single (law j : Measure (skeleton.Derivation 0))
          m).expectedDistinct.toReal := by
    rw [← ENNReal.toReal_add hEt hSt]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hEt, hSt⟩)
      (DrawFamily.expectedDistinct_extend_le_add_single hist _ m)
  have hlow : (1 - δ) * N (j + 1) ≤ (hist.extend (law j) m).expectedDistinct.toReal := by
    rw [DrawFamily.repeatFraction_eq, hhist, hm, drawCount_extend_earlierStages] at hrep
    rw [hhist, hm]
    have h1 : 1 - δ ≤ ((earlierStages N law j).extend (law j)
        (stageDrawCount N (N (j + 1)) j)).expectedDistinct.toReal / N (j + 1) := by linarith
    rwa [le_div_iff₀ hNpos] at h1
  -- the logarithms
  have hlogm : Real.log m ≤ Real.log (N (j + 1)) :=
    Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmN)
  have hlogN : 1 ≤ Real.log (N (j + 1)) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have h1 := hN.exp_mul_le j
    have h2 : (1 : ℝ) ≤ N j := by exact_mod_cast hN.one_le j
    nlinarith [Real.exp_pos 1]
  have hdiv : Real.log m / Real.log (P 0 0)⁻¹ ≤
      1 / Real.log (P 0 0)⁻¹ * Real.log (N (j + 1)) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hlogm (by positivity)
  have hconst : (1 - P 0 0)⁻¹ ≤ (1 - P 0 0)⁻¹ * Real.log (N (j + 1)) :=
    le_mul_of_one_le_right h1r hlogN
  nlinarith

end Contract

/-- **The witness, collected, along the sweep at every ratio cap over a repeat measure.** On
`S → a⟨S⟩ | b`: one derivation of each size `n ≥ 1`; the one cyclic component `{S}` is reachable and
rigid; every proper, strictly positive, subcritical base has discovery exponent `0`; the distinct
count is at most the largest size drawn; and along the sweep `CappedRamp.stageLaws C` of every such
base, at every ratio cap `C`, over every repeat measure, at a budget `δ ∈ (0, 1)`, a tolerance
`η > 0` and on a clock with slack, each stage law discovers `O(ln M)` derivations in `M` draws while
the frontier is at least `(1 − δ − e⁻¹)·N_{j+1} − K·ln N_{j+1}`.

Kept, though the proof does not read it: that `P` is strictly positive, in the clause on the
discovery exponent, and `δ < 1`. The bases of the program are strictly positive, and a budget lies
in `(0, 1)`. -/
theorem chain_witness :
    (∀ n : ℕ, DerivationSizeCount.exactCount skeleton 0 n = if 1 ≤ n then 1 else 0) ∧
    ¬ IsAcyclicBelow skeleton 0 ∧
    cycComponents skeleton = {{0}} ∧ IsRigid skeleton {0} ∧
    (∀ P : skeleton.ProdFun, skeleton.IsProperLaw P → skeleton.IsPositiveLaw P →
      skeleton.IsSubcriticalLaw P → skeleton.discoveryExponent P 0 = 0) ∧
    (∀ (n : ℕ) (ω : ℕ → skeleton.Derivation 0),
      ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
        (((Finset.range n).sup fun i => nodeCount (ω i) : ℕ) : ℝ)) ∧
    ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
      skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      ∀ C : RatioCap.{0} (skeleton.Derivation 0),
      ∀ R : RepeatMeasure (skeleton.Derivation 0),
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        (∀ j : ℕ, ∃ K : ℝ, ∀ M : ℕ, 2 ≤ M →
          (DrawFamily.single (stageLaws C Pm nodeCount R δ η N j :
              Measure (skeleton.Derivation 0)) M).expectedDistinct.toReal ≤
            K * Real.log M) ∧
        ∃ K : ℝ, ∀ j : ℕ,
          (1 - δ - Real.exp (-1)) * N (j + 1) - K * Real.log (N (j + 1)) ≤
            (truncationLevel C Pm nodeCount R δ η
              (earlierStages N (stageLaws C Pm nodeCount R δ η N) j)
              (stageDrawCount N (N (j + 1)) j) : ℝ) :=
  ⟨exactCount_eq, not_isAcyclicBelow_zero, cycComponents_eq, isRigid,
    fun _ hPp _ hPsub => discoveryExponent_eq_zero hPp hPsub, distinctCountUpto_le_sup_nodeCount,
    fun _ hPp hPpos hPsub Pm hPm C R _ hδ _ _ hη _ _ hN =>
      have hsw := ratioCap_isBudgetedSweep_of_derivations admissible.1 hPp hPpos hPsub C Pm hPm
        R not_isAcyclicBelow_zero hN hδ hη
      ⟨chainWitness_stage_discovery_log hPp hPpos hPsub hPm hsw,
        chainWitness_stageFrontier_ge hPp hPpos hPsub hPm hsw hN⟩⟩

end CappedRamp

end PricedGrammars
