/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLeastFixedPointWitness
public import PricedGrammars.Witness.PathRuleSpreadWitness
public import PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness
public import PricedGrammars.Witness.ReducibleDeepRootWitness
public import PricedGrammars.Witness.ReducibleGrowthWitness
public import PricedGrammars.Witness.ReducibleSurvivalRateWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Witness.CountableChartWitness
import PricedGrammars.Witness.CountableSizeSplitWitness

/-!
# Explicit forms of six witnesses

Each theorem here restates facts proved in a witness module in the form a statement reads them:
which side of a two-sided tail bound fails at each of two reducible laws, with the radii and the
hypotheses there; the explicit third fixed point of a reducible supercritical law and the
reachability and means of its components; the reachability of the two critical components of a
deep-root witness; the path class of the path rule; the explicit rows of a recursive Markov chain
with a chosen outlet and the equation of its return probability; and the one-rule terminal skeleton,
which has no solved charge at a profile and a charge without the rule floor.

## Main results

* `ReducibleSurvivalRateWitness.eventually_lt_tail_start` — on `A → ⟨A⟩ | ⟨B⟩ | a`, `B → ⟨B⟩ | b`
  under the law `chainPairLaw β` (`(1/2, 1/4, 1/4)` at `A`, `(β, 1 − β)` at `B`), at `β = 1/2`,
  where it is proper: for every real `c₂`, the probability that a derivation from `A` has a node at
  depth `n` exceeds `c₂ (1/2)^n` for all large `n` (from the exact tail
  `ReducibleSurvivalRateWitness.tail_start_eq`).
* `ReducibleSurvivalRateWitness.eventually_tail_second_lt` — at `β = 1/4`, where `chainPairLaw β` is
  proper: for every `c₁ > 0`, the probability that a derivation from `B` has a node at depth `n` is
  below `c₁ (1/2)^n` for all large `n` (from `ReducibleSurvivalRateWitness.tail_second_eq`).
* `ReducibleSurvivalRateWitness.componentRadius_half` — at `β = 1/2` the components `{A}` and `{B}`
  both have the radius of the mean matrix of `chainPairLaw β`.
* `ReducibleSurvivalRateWitness.tailHypotheses_quarter` — at `β = 1/4`: `chainPairLaw β` is a proper
  law, its mean matrix has radius `0 < ρ < 1`, the strictly positive left vector `(1, 1)` at `ρ`,
  and is not irreducible.
* `ReducibleGrowthWitness.not_reach_zero_meanMatrix_diag` — on `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
  `B → ⟨B⟩⟨B⟩ | b` under the law `twoBranchLaw b` (`(1/2, 1/2)` at `s`, `(3/5, 2/5)` at `A`,
  `(b, 1 − b)` at `B`), no rule reaches `s`; the means of `{A}` and `{B}` are `6/5, 6/5` at
  `b = 3/5` and `6/5, 8/5` at `b = 4/5`.
* `ReducibleDeepRootWitness.not_reach_twoCritical` — on `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
  `B → ⟨B⟩⟨B⟩⟨B⟩ | b`: `A` and `B` do not reach each other and no production references `s`.
* `PathRuleSpreadWitness.isPathClassFrom_pathRule` — `S → a⟨S⟩ | b` is in the path class.
* `RecursiveMarkovChain.ChosenOutletWitness.law_rows_zero_six`,
  `RecursiveMarkovChain.ChosenOutletWitness.exists_pricedLaw_rows` — the rows of the law of the
  case of the chosen outlet at `a` and `b`, and, at every charge with a per-rule floor, a share
  profile whose priced law has those rows (from
  `RecursiveMarkovChain.ChosenOutletWitness.exists_pricedLaw_eq_law`).
* `RecursiveMarkovChain.ChosenOutletWitness.outcomeTotal_equation_of_rows` — every proper law on the
  vertex skeleton with those rows at `a` and `b` has the return probability `t` from `a` to `x_A` of
  the chain with its rows solving `t = 37/200 + (163/200)·t²` (from
  `RecursiveMarkovChain.ChosenOutletWitness.run_outcomeTotal_equation`).
* `ReducibleGrowthWitness.extra_fixedPoint_eq` — on `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`,
  `B → ⟨B⟩⟨B⟩ | b` at `b = 3/5` under the law `twoBranchLaw b`, taken proper: the radius `ρ` of the
  mean matrix is `6/5`, `(5/6, 1, 1)` is a strictly positive right vector at `ρ`, the mean matrix is
  not irreducible, and `(5/6, 1, 2/3)` is a fixed point of the generating map in the unit cube that
  is neither the finishing probabilities nor `𝟙`; the explicit form of
  `ReducibleGrowthWitness.extra_fixedPoint`.
* `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton_ruleFloor_needed_for_solvedCharge` —
  the terminal skeleton `R → a_1 | a_2 | …`, on which no rule references any, at the shares
  `2^{−k}` and the positive charge `4^{−k}`: the rule floor fails, the least fixed point
  is `0`, and no solved charge exists.

## Modeling decisions

* The skeletons, laws and the tail sums are those of the witness modules
  `PricedGrammars.Witness.ReducibleSurvivalRateWitness`,
  `PricedGrammars.Witness.ReducibleGrowthWitness`,
  `PricedGrammars.Witness.ReducibleDeepRootWitness`,
  `PricedGrammars.Witness.PathRuleSpreadWitness`,
  `PricedGrammars.Witness.RecursiveMarkovChainChosenOutletWitness` and
  `PricedGrammars.Witness.CountableLeastFixedPointWitness`; the laws are read on their skeletons,
  and nothing here installs them. The priced law of the chain is the pricing output of a share
  profile at the given charge.
* The depth tail is the total mass, in `ℝ`, of the rows law on the derivations whose
  height exceeds `n`, as in the witness module.

## Scope

* Witnesses only: each theorem is about one fixed skeleton, and locates where a general statement
  stops. The tail statements are made at the two values `β = 1/2` and `β = 1/4` only.
* Which outlet the chosen outlet is, is not specified; the row and equation statements hold
  for either.

## Tags

witness, reducible law, depth tail, fixed point, path class, recursive Markov chain,
terminal skeleton
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace ReducibleSurvivalRateWitness

open Skeleton

/-- **The upper side fails at `β = 1/2`**: whatever `c₂`, the probability that a derivation from `A`
has a node at depth `n` exceeds `c₂ (1/2)^n` for all large `n`. Here the skeleton is `chainPair` and
its law `chainPairLaw (1 / 2)`, taken proper. -/
theorem eventually_lt_tail_start (hQ : chainPair.IsProperLaw (chainPairLaw (1 / 2))) (c₂ : ℝ) :
    ∀ᶠ n in atTop, c₂ * (1 / 2 : ℝ) ^ n <
      (∑' τ : chainPair.Derivation 0, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 2)) hQ) τ else 0).toReal := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * c₂)] with n hn
  rw [(tail_start_eq hQ n).1, mul_comm c₂]
  exact mul_lt_mul_of_pos_left (by linarith) (pow_pos (by norm_num) n)

/-- **The lower side fails at `β = 1/4`**: whatever `c₁ > 0`, the probability that a derivation from
`B` has a node at depth `n` is below `c₁ (1/2)^n` for all large `n`. Here the skeleton is
`chainPair` and its law `chainPairLaw (1 / 4)`, taken proper. -/
theorem eventually_tail_second_lt (hQ : chainPair.IsProperLaw (chainPairLaw (1 / 4))) (c₁ : ℝ)
    (hc₁ : 0 < c₁) :
    ∀ᶠ n in atTop,
      (∑' τ : chainPair.Derivation 1, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 4)) hQ) τ else 0).toReal <
        c₁ * (1 / 2 : ℝ) ^ n := by
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).eventually (gt_mem_nhds hc₁)] with n hn
  rw [(tail_second_eq hQ n).2, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow]
  exact mul_lt_mul_of_pos_right hn (pow_pos (by norm_num) n)

/-- **The radii of the two components at `β = 1/2`**: the components `{A}` and `{B}` both have the
radius of the mean matrix. Here the mean matrix is that of `chainPairLaw (1 / 2)` on the skeleton
`chainPair`. -/
theorem componentRadius_half :
    (chainPair.meanMatrix (chainPairLaw (1 / 2))).componentRadius
        (Condensation.component chainPair 0) =
      (chainPair.meanMatrix (chainPairLaw (1 / 2))).realRadius ∧
    (chainPair.meanMatrix (chainPairLaw (1 / 2))).componentRadius
        (Condensation.component chainPair 1) =
      (chainPair.meanMatrix (chainPairLaw (1 / 2))).realRadius := by
  obtain ⟨hc0, hc1, -, -⟩ := component_chainPair
  have hnn := meanMatrix_chainPairLaw_nonneg (β := 1 / 2) (by norm_num)
  rw [realRadius_chainPairLaw (by norm_num) le_rfl]
  rw [hc0, hc1, Matrix.componentRadius_singleton hnn, Matrix.componentRadius_singleton hnn,
    meanMatrix_chainPairLaw]
  simp

/-- **The hypotheses of the two-sided tail bound at `β = 1/4`, but irreducibility**:
`chainPairLaw (1 / 4)` on the skeleton `chainPair` is a proper law, its mean matrix has radius
`0 < ρ < 1`, the strictly positive left vector `(1, 1)` at `ρ`, and is not irreducible. -/
theorem tailHypotheses_quarter :
    chainPair.IsProperLaw (chainPairLaw (1 / 4)) ∧
    0 < (chainPair.meanMatrix (chainPairLaw (1 / 4))).realRadius ∧
    (chainPair.meanMatrix (chainPairLaw (1 / 4))).realRadius < 1 ∧
    (∀ R, 0 < (![1, 1] : Fin 2 → ℝ) R) ∧
    (![1, 1] : Fin 2 → ℝ) ᵥ* chainPair.meanMatrix (chainPairLaw (1 / 4)) =
      (chainPair.meanMatrix (chainPairLaw (1 / 4))).realRadius • ![1, 1] ∧
    ¬ (chainPair.meanMatrix (chainPairLaw (1 / 4))).IsIrreducible := by
  rw [realRadius_chainPairLaw (by norm_num) (by norm_num)]
  refine ⟨isProperLaw_chainPairLaw (by norm_num) (by norm_num), by norm_num,
    by norm_num, fun R => ?_, leftVector_slower, not_isIrreducible_chainPairLaw _⟩
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp

end ReducibleSurvivalRateWitness

namespace ReducibleGrowthWitness

open Skeleton

/-- **The third fixed point at `b = 3/5`, explicitly**: the radius `ρ` of the mean matrix is `6/5`,
with the strictly positive right vector `(5/6, 1, 1)`, the mean matrix is not irreducible, and
`(5/6, 1, 2/3)` is a fixed point of the generating map in the unit cube that is neither the
finishing probabilities nor `𝟙`. Here the skeleton is `twoBranch` and its law
`twoBranchLaw (3 / 5)`, taken proper. -/
theorem extra_fixedPoint_eq (hQ : twoBranch.IsProperLaw (twoBranchLaw (3 / 5))) :
    (twoBranch.meanMatrix (twoBranchLaw (3 / 5))).realRadius = 6 / 5 ∧
    twoBranch.meanMatrix (twoBranchLaw (3 / 5)) *ᵥ ![5 / 6, 1, 1] = (6 / 5 : ℝ) • ![5 / 6, 1, 1] ∧
    (∀ R, 0 < (![5 / 6, 1, 1] : Fin 3 → ℝ) R) ∧
    ¬ (twoBranch.meanMatrix (twoBranchLaw (3 / 5))).IsIrreducible ∧
    (![5 / 6, 1, 2 / 3] : Fin 3 → ℝ) ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
    (twoBranch.offspringSystem (twoBranchLaw (3 / 5)) hQ.1).evalReal ![5 / 6, 1, 2 / 3] =
      ![5 / 6, 1, 2 / 3] ∧
    (![5 / 6, 1, 2 / 3] : Fin 3 → ℝ) ≠ twoBranch.extinctionVector (twoBranchLaw (3 / 5)) ∧
    (![5 / 6, 1, 2 / 3] : Fin 3 → ℝ) ≠ 1 := by
  obtain ⟨hρ, hMv, hirr, -⟩ := extra_fixedPoint hQ
  have hq : twoBranch.extinctionVector (twoBranchLaw (3 / 5)) 1 ≤ 2 / 3 :=
    extinctionVector_twoBranchLaw_le (y := fun _ => 2 / 3) (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun R => by
        rw [generatingMap_twoBranchLaw]
        rcases Fin.fin3_cases R with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]) 1
  refine ⟨hρ, hMv, fun R => ?_, hirr, ⟨fun i => ?_, fun i => ?_⟩, ?_, fun h => ?_, fun h => ?_⟩
  · rcases Fin.fin3_cases R with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · rw [← generatingMap_eq_evalReal_offspringSystem, generatingMap_twoBranchLaw]
    ext i
    rcases Fin.fin3_cases i with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  · have h1 := congrFun h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  · have h2 := congrFun h 2
    norm_num [Matrix.cons_val_two] at h2

/-- **No rule reaches `s`, and the means of `{A}` and `{B}`**: the diagonal entries of the mean
matrix are `6/5` and `6/5` at `b = 3/5`, and `6/5` and `8/5` at `b = 4/5`. Here the mean matrices
are those of the laws `twoBranchLaw b` on the skeleton `twoBranch`. -/
theorem not_reach_zero_meanMatrix_diag :
    (∀ R : Fin 3, ¬ Condensation.ReachByStep twoBranch R 0) ∧
    twoBranch.meanMatrix (twoBranchLaw (3 / 5)) 1 1 = 6 / 5 ∧
    twoBranch.meanMatrix (twoBranchLaw (3 / 5)) 2 2 = 6 / 5 ∧
    twoBranch.meanMatrix (twoBranchLaw (4 / 5)) 2 2 = 8 / 5 ∧
    twoBranch.meanMatrix (twoBranchLaw (4 / 5)) 1 1 = 6 / 5 := by
  have hrefs : ∀ T : Fin 3, ¬ Condensation.Refs twoBranch T 0 := fun T ⟨p, hp⟩ =>
    hp (by simp [twoBranch])
  refine ⟨fun R h => ?_, ?_, ?_, ?_, ?_⟩
  · cases h with
    | single h => exact hrefs R h
    | tail _ h => exact hrefs _ h
  all_goals rw [meanMatrix_twoBranchLaw]; norm_num [Matrix.cons_val_two]

end ReducibleGrowthWitness

namespace ReducibleDeepRootWitness

open Skeleton

/-- **`{A}` and `{B}` cannot reach each other, and no rule reaches `s`**: neither of `A`, `B`
reaches the other, and no production references `s`. Here the skeleton is `twoCritical`. -/
theorem not_reach_twoCritical :
    ¬ Condensation.ReachByStep twoCritical 1 2 ∧ ¬ Condensation.ReachByStep twoCritical 2 1 ∧
    ∀ (R : Fin 3) (p : twoCritical.Production R), twoCritical.mult R p 0 = 0 := by
  have hstay : ∀ T : Fin 3, T ≠ 0 → ∀ {S U : Fin 3}, Condensation.ReachByStep twoCritical S U →
      S = T → U = T := by
    intro T hT S U h
    have hstep : ∀ {a b : Fin 3}, Condensation.Refs twoCritical a b → a = T → b = T := by
      rintro a b ⟨p, hp⟩ rfl
      by_contra hb
      exact hp (by fin_cases a <;> simp_all [twoCritical])
    induction h with
    | single h => exact hstep h
    | tail _ h ih => exact fun hS => hstep h (ih hS)
  refine ⟨fun h => absurd (hstay 1 (by decide) h rfl) (by decide),
    fun h => absurd (hstay 2 (by decide) h rfl) (by decide), fun R p => ?_⟩
  simp

end ReducibleDeepRootWitness

namespace PathRuleSpreadWitness

open Skeleton

/-- **The path rule is in the path class**: every production of `S → a⟨S⟩ | b` carries at most
one reference occurrence. -/
theorem isPathClassFrom_pathRule : Condensation.IsPathClassFrom pathRule () :=
  fun _ _ p => by cases p <;> simp

end PathRuleSpreadWitness

namespace RecursiveMarkovChain

namespace ChosenOutletWitness

open CountableSkeleton
open scoped NNReal ENNReal

/-- **The rows of the law of a case, by the chosen outlet**: at `a` the law of the case of the
chosen outlet gives `1/20` to `x_A`, `1/20` to the call whose references name `e₁` and `9/10` to the
other call; at `b` it gives `1/10` to the chosen outlet and `9/10` to the other. Here the law is on
the vertex skeleton of `chain`. -/
theorem law_rows_zero_six {first : Bool} (hc : chosen = if first then 7 else 8) :
    (∀ p : chain.vertexSkeleton.Production 0, (law first).rows 0 p =
      if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else if chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) ∧
    ∀ p : chain.vertexSkeleton.Production 6, (law first).rows 6 p =
      if p.1 = chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞) := by
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [law_rows]
    obtain ⟨w, hw⟩ := p
    dsimp only
    simp only [isVertexStep_iff] at hw
    rcases hw with ⟨-, rfl | rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [callReturnMult_one, returnVertex_one_chosen hc, lawRow_zero_one]
      cases first <;> simp [Finsupp.single_left_inj]
    · rw [callReturnMult_two, returnVertex_two_chosen hc, lawRow_zero_two]
      cases first <;> simp [Finsupp.single_left_inj]
    · rw [lawRow_zero_five]
      simp
    · exact absurd h (by decide)
    · exact absurd rfl h
  · rw [law_rows, hc]
    obtain ⟨w, hw⟩ := p
    dsimp only
    simp only [isVertexStep_iff] at hw
    rcases hw with ⟨h, -⟩ | ⟨-, rfl | rfl⟩ | ⟨-, h, -⟩
    · exact absurd h (by decide)
    · rw [lawRow_six_seven]
      cases first <;> simp
    · rw [lawRow_six_eight]
      cases first <;> simp
    · exact absurd rfl h

/-- **A profile prices the rows fixed by the chosen outlet**: at every charge with a per-rule floor,
some share profile has the priced law with `1/20` to `x_A`, `1/20` to the call whose references name
`e₁` and `9/10` to the other call at `a`, and `1/10` to the chosen outlet and `9/10` to the other at
`b`. Here the profile and the priced law are on the vertex skeleton of `chain`. -/
theorem exists_pricedLaw_rows (γ : ∀ v, chain.vertexSkeleton.Production v → ℝ≥0)
    (hfl : chain.vertexSkeleton.HasPerRuleChargeFloor γ) :
    ∃ sp, ∃ hsp : chain.vertexSkeleton.IsShareProfile sp,
      let P := (isSolvedCharge_chargedLfp_of_hasChargeFloor productive hsp
        hfl.hasChargeFloor_of_finite).pricedLaw
      (∀ p : chain.vertexSkeleton.Production 0, P.rows 0 p =
        if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
        else if chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
        else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) ∧
      ∀ p : chain.vertexSkeleton.Production 6, P.rows 6 p =
        if p.1 = chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain ⟨sp, hsp, heq⟩ := exists_pricedLaw_eq_law hc hfl
  refine ⟨sp, hsp, ?_⟩
  simp only [heq]
  exact law_rows_zero_six hc

/-- **The equation of the return probability at these rows**: every proper law on the vertex
skeleton of `chain` with the rows of `exists_pricedLaw_rows` at `a` and `b` gives, for the return
probability `t = ot(a, x_A)` from `a` to `x_A` in the chain with its rows,
`t = 37/200 + (163/200)·t²`. -/
theorem outcomeTotal_equation_of_rows (Q : chain.vertexSkeleton.ProperLaw)
    (h0 : ∀ p : chain.vertexSkeleton.Production 0, Q.rows 0 p =
      if p.1 = 5 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else if chain.callReturnMult p.1 = Finsupp.single 3 1 then ((1 / 20 : ℝ≥0) : ℝ≥0∞)
      else ((9 / 10 : ℝ≥0) : ℝ≥0∞))
    (h6 : ∀ p : chain.vertexSkeleton.Production 6, Q.rows 6 p =
      if p.1 = chosen then ((1 / 10 : ℝ≥0) : ℝ≥0∞) else ((9 / 10 : ℝ≥0) : ℝ≥0∞)) :
    (chain.ofVertexLaw Q).outcomeTotal ((chain.ofVertexLaw Q).pair 0 (some 5)) =
      ((37 / 200 : ℝ≥0) : ℝ≥0∞) + ((163 / 200 : ℝ≥0) : ℝ≥0∞) *
        (chain.ofVertexLaw Q).outcomeTotal ((chain.ofVertexLaw Q).pair 0 (some 5)) ^ 2 := by
  obtain ⟨first, hc⟩ := exists_chosen_eq
  obtain ⟨hl0, hl6⟩ := law_rows_zero_six hc
  have hQ : Q = law first := by
    refine ProperLaw.rows_injective (funext fun v => funext fun p => ?_)
    by_cases hv0 : v = 0
    · subst hv0
      rw [h0, hl0]
    by_cases hv6 : v = 6
    · subst hv6
      rw [h6, hl6]
    have hsub : ∀ q : chain.vertexSkeleton.Production v, q = p := fun ⟨w, hw⟩ => by
      obtain ⟨w', hw'⟩ := p
      have h1 := (isVertexStep_iff v w).1 hw
      have h2 := (isVertexStep_iff v w').1 hw'
      simp only [hv0, hv6, false_and, false_or, ne_eq, not_false_eq_true, true_and] at h1 h2
      exact Subtype.ext (h1.trans h2.symm)
    have hone : ∀ L : chain.vertexSkeleton.ProperLaw, L.rows v p = 1 := fun L => by
      rw [← L.tsum_rows v, tsum_eq_single p fun q hq => absurd (hsub q) hq]
    rw [hone, hone]
  subst hQ
  change (run first).outcomeTotal ((run first).pair 0 (some 5)) = _ + _ *
    (run first).outcomeTotal ((run first).pair 0 (some 5)) ^ 2
  refine (run_outcomeTotal_equation first).trans ?_
  generalize (run first).outcomeTotal ((run first).pair 0 (some 5)) = t
  have key : ∀ a b c d e f g : ℝ≥0, (a : ℝ≥0∞) * (b * t ^ 2 + c) + d * (e + f * t ^ 2) + g =
      ((a * c + d * e + g : ℝ≥0) : ℝ≥0∞) + ((a * b + d * f : ℝ≥0) : ℝ≥0∞) * t ^ 2 := by
    intro a b c d e f g
    push_cast
    ring
  rw [key]
  cases first <;> simp only [lawRow_zero_one, lawRow_zero_two, lawRow_zero_five,
    lawRow_six_seven, lawRow_six_eight, if_true, Bool.false_eq_true, if_false] <;>
    congr 3 <;> norm_num

end ChosenOutletWitness

end RecursiveMarkovChain

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The rule floor is needed for a solved charge, even where nothing recurs.** On the skeleton
`R → a_1 | a_2 | …` no rule references any rule and the skeleton is productive. At the share
profile `2^{−k}` and the positive charge `4^{−k}` the positive rule floor fails, the least fixed
point is `0`, and there is no solved charge. -/
theorem terminalSkeleton_ruleFloor_needed_for_solvedCharge :
    (∀ R S, ¬ terminalSkeleton.Refs R S) ∧ terminalSkeleton.Productive ∧
      terminalSkeleton.IsShareProfile halfShares ∧
      terminalSkeleton.IsPositiveCharge quarterCharge ∧
      ¬ terminalSkeleton.HasPositiveRuleFloor quarterCharge halfShares ∧
      terminalSkeleton.chargedLfp quarterCharge halfShares = 0 ∧
      ∀ x, ¬ terminalSkeleton.IsSolvedCharge quarterCharge halfShares x :=
  ⟨fun _ _ => terminalSkeleton_not_refs, ChartWitness.productive_terminalSkeleton,
    isShareProfile_halfShares, isPositiveCharge_quarterCharge,
    not_hasPositiveRuleFloor_quarterCharge, chargedLfp_quarterCharge, fun x hx =>
      (hx.pos ()).ne' ((congrFun hx.fixed ()).symm.trans
        (congrFun (chargedPhiAtShares_quarterCharge x) ()))⟩

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
