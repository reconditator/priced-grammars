/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnRunCharge
public import PricedGrammars.Countable.RecursiveMarkovChainReturnTail
import PricedGrammars.Countable.FiniteSkeletonMasses
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds

/-!
# The tails of the return time and of the total charge as events of the run

Let `𝔠` be a recursive Markov chain on countably many vertices, run on its stack configurations. The
probabilities of returning at step `n` or later, summed over `n`, are the expected number of visits
of the run, counted on the runs that return. The probability of returning by `x` at a total charge
in a set is the mass of the derivations from `(v, x)` whose accumulated charge is in it; on finitely
many vertices this puts the tail of the total charge as a probability of the run.

## Main results

* `RecursiveMarkovChain.tsum_stackRun_lateReturnPaths`,
  `RecursiveMarkovChain.tsum_stackRun_lateReturnPathsBy` — the sum of the tails of the return time,
  over all outlets and by one outlet.
* `RecursiveMarkovChain.stackRun_returnCharge_mem` — the probability of returning by an outlet at a
  total charge in a given set, on countably many vertices.
* `RecursiveMarkovChain.stackRun_lt_returnCharge_finite` — on finitely many vertices, the
  probability of returning by an outlet at a total charge above `t ≥ 0`, in the form of
  `RecursiveMarkovChain.tendsto_rpow_mul_returnCharge_tail`.

## Modeling decisions

* The number of visits of a run is the number of times at which it has a configuration; the visit of
  the outlet by which it returns is counted.
* The total charge of a run is that of its derivation, `RecursiveMarkovChain.returnCharge`, at any
  charge on the returnable pairs. The real charge of the finite skeleton is read in `[0, ∞)`.
* The return probability is kept as a factor: the runs that never return are left out of the event.

## Scope

The finite form is stated on finitely many vertices in `Type`, where the finite skeleton of
returnable pairs is formed. The limit of the tail is not proved here.

## Tags

recursive Markov chain, return time, tail, total charge, number of visits, derivation
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

universe u

variable {V : Type u} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-! ### The sum of the tails of the return time -/

/-- **The sum of the tails of the return time by one outlet** is the number of visits of the run,
integrated over the runs that return by `x`. -/
theorem tsum_stackRun_lateReturnPathsBy {v x : V} (h : 𝔠.CanReturnBy v x) :
    ∑' n, 𝔠.stackRun v (lateReturnPathsBy x n) =
      ∫⁻ ω in returnPathsBy x, ∑' n, (ω n).elim 0 (fun _ => 1) ∂𝔠.stackRun v := by
  classical
  have hsub : ∀ n, (lateReturnPathsBy x n : Set (ℕ → Option (List V × V))) ⊆ returnPathsBy x :=
    fun n ω ⟨m, _, hm⟩ => ⟨m, hm⟩
  have hmeas : ∀ n, MeasurableSet (lateReturnPathsBy x n : Set (ℕ → Option (List V × V))) := by
    intro n
    have : (lateReturnPathsBy x n : Set (ℕ → Option (List V × V))) =
        ⋃ m, ⋃ _ : n ≤ m, {ω | ω m = some ([], x)} := by ext ω; simp [lateReturnPathsBy]
    rw [this]
    exact .iUnion fun m => .iUnion fun _ => measurable_pi_apply m (measurableSet_singleton _)
  have h1 : ∀ n, 𝔠.stackRun v (lateReturnPathsBy x n) =
      ∫⁻ ω in returnPathsBy x, (lateReturnPathsBy x n).indicator 1 ω ∂𝔠.stackRun v := fun n => by
    rw [lintegral_indicator_one (hmeas n), Measure.restrict_apply (hmeas n),
      Set.inter_eq_left.2 (hsub n)]
  simp_rw [h1, setLIntegral_stackRun_returnPathsBy_eq_tsum h]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.tsum_mul_left]
  refine congrArg _ (tsum_congr fun n => ?_)
  by_cases hn : n < (runConfigs τ []).length
  · have h2 : runPath τ ∈ lateReturnPathsBy x n := by
      have h3 := runConfigs_getLast? τ []
      rw [List.getLast?_eq_getElem?] at h3
      exact ⟨_, by omega, h3⟩
    rw [Set.indicator_of_mem h2]
    simp [runPath, List.getElem?_eq_getElem hn]
  · rw [runPath_eq_none τ (not_lt.1 hn), Set.indicator_of_notMem]
    · rfl
    · rintro ⟨m, hm, hm'⟩
      rw [runPath_eq_none τ ((not_lt.1 hn).trans hm)] at hm'
      cases hm'

/-- **The sum of the tails of the return time is the expected number of visits of the returning
runs**: the probabilities of returning at step `n` or later, summed over `n`, are the expected
number of vertices that the run from `v` visits, each visit counted, over the runs that return, the
others counting zero. -/
theorem tsum_stackRun_lateReturnPaths (v : V) :
    ∑' n, 𝔠.stackRun v (𝔠.lateReturnPaths n) =
      ∫⁻ ω in 𝔠.returnPaths, ∑' n, (ω n).elim 0 (fun _ => 1) ∂𝔠.stackRun v := by
  rw [setLIntegral_returnPaths_eq_tsum_outlet]
  simp_rw [stackRun_lateReturnPaths]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  by_cases h : 𝔠.CanReturnBy v x.1
  · exact tsum_stackRun_lateReturnPathsBy h
  · rw [setLIntegral_measure_zero _ _
      (by rw [stackRun_returnPathsBy_of_kind x.2, returnProb_eq_zero h])]
    exact ENNReal.tsum_eq_zero.2 fun n => stackRun_lateReturnPathsBy_eq_zero h x.2 n

/-! ### The total charge of the returning runs -/

/-- **The law of the total charge of the returning runs**: at every charge on the returnable pairs,
the probability that the run from `v` returns by `x` at a total charge in the set `B` is the mass of
the derivations from `(v, x)` whose accumulated charge is in `B`. -/
theorem stackRun_returnCharge_mem {v x : V} (h : 𝔠.CanReturnBy v x)
    (γ : ∀ r, 𝔠.returnPairSkeleton.Production r → ℝ≥0) (B : Set ℝ≥0∞) [DecidablePred (· ∈ B)] :
    𝔠.stackRun v {ω | ω ∈ returnPathsBy x ∧ returnCharge h γ ω ∈ B} =
      ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩, if τ.accumulatedCharge γ ∈ B then
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ else 0 := by
  classical
  have h1 : (𝔠.stackRun v).restrict (returnPathsBy x) {ω | returnCharge h γ ω ∈ B} = _ :=
    congrArg (fun μ : Measure _ => μ {ω | returnCharge h γ ω ∈ B})
      (restrict_stackRun_returnPathsBy h)
  rw [Measure.restrict_apply' (measurableSet_returnPathsBy x), Set.inter_comm,
    Measure.sum_apply_of_countable] at h1
  refine h1.trans (tsum_congr fun τ => ?_)
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hτ : τ.accumulatedCharge γ ∈ B
  · rw [if_pos hτ, Set.indicator_of_mem (by rwa [Set.mem_ofPred_eq, returnCharge_runPath]),
      Pi.one_apply, mul_one]
  · rw [if_neg hτ, Set.indicator_of_notMem (by rwa [Set.mem_ofPred_eq, returnCharge_runPath]),
      mul_zero]

/-- **The tail of the total charge as an event of the run.** On finitely many vertices, at a real
charge `γ ≥ 0` and `t ≥ 0`, the probability of returning by `x` at a total charge above `t` is the
probability of returning by `x` times the probability, under the pair law, of the derivations from
`(v, x)` whose total charge is above `t`. The right side is the factor whose decay
`RecursiveMarkovChain.tendsto_rpow_mul_returnCharge_tail` gives. At `t < 0` the left side would
leave out the runs of charge zero, `ENNReal.ofReal t` being `0`. -/
theorem stackRun_lt_returnCharge_finite {V : Type} {Rt : Type*} [Fintype V]
    {𝔠 : RecursiveMarkovChain V Rt} {γ : 𝔠.finiteReturnPairSkeleton.ProdFun}
    (hγ : ∀ r p, 0 ≤ γ r p) {v x : V} (h : 𝔠.CanReturnBy v x) {t : ℝ} (ht : 0 ≤ t) :
    (𝔠.stackRun v {ω | ω ∈ returnPathsBy x ∧
        ENNReal.ofReal t < returnCharge h (fun r p => (γ r p).toNNReal) ω}).toReal =
      (𝔠.returnProb v x).toReal * ∑' τ : 𝔠.finiteReturnPairSkeleton.Derivation ⟨(v, x), h⟩,
        if t < τ.pathStat γ then τ.prob 𝔠.finitePairLaw else 0 := by
  classical
  have h1 := stackRun_returnCharge_mem h (fun r p => (γ r p).toNNReal) (Set.Ioi (ENNReal.ofReal t))
  simp only [Set.mem_Ioi] at h1
  have key : ∀ (G : CountableSkeleton 𝔠.ReturnPair) (hG : G = 𝔠.returnPairSkeleton)
      (P : ∀ R, G.Production R → ℝ≥0∞) (P' : ∀ R, 𝔠.returnPairSkeleton.Production R → ℝ≥0∞)
      (c : ∀ R, G.Production R → ℝ≥0) (c' : ∀ R, 𝔠.returnPairSkeleton.Production R → ℝ≥0),
      HEq P P' → HEq c c' →
      (∑' τ : G.Derivation ⟨(v, x), h⟩,
        if ENNReal.ofReal t < τ.accumulatedCharge c then G.derivMass P τ else 0) =
      ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩,
        if ENNReal.ofReal t < τ.accumulatedCharge c' then 𝔠.returnPairSkeleton.derivMass P' τ
        else 0 := by
    rintro G rfl P P' c c' h h'; rw [eq_of_heq h, eq_of_heq h']
  have h2 := key _ toCountableSkeleton_finiteReturnPairSkeleton
    (fun r p => ENNReal.ofReal (𝔠.finitePairLaw r p)) 𝔠.pairLaw.rows
    (𝔠.finiteReturnPairSkeleton.toCountableCharge γ) (fun r p => (γ r p).toNNReal)
    (heq_of_eq (by funext r p; exact ENNReal.ofReal_toReal (pairLaw_rows_ne_top r p))) HEq.rfl
  rw [← Skeleton.tsum_toCountable] at h2
  simp_rw [Skeleton.accumulatedCharge_toCountable, Skeleton.derivMass_toCountable
    (isProperLaw_finitePairLaw (𝔠 := 𝔠)).1,
    Skeleton.accumulatedCharge_eq_ofReal_pathStat _ hγ] at h2
  have h3 : ∀ τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩,
      𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ =
        𝔠.returnProb v x * 𝔠.returnPairSkeleton.derivMass 𝔠.pairLaw.rows τ := fun τ => by
    rw [derivMass_pairLaw, ENNReal.mul_div_cancel (returnProb_ne_zero_iff.2 h)
      (returnProb_ne_top _ _)]
  simp_rw [h3, ← mul_ite_zero] at h1
  rw [ENNReal.tsum_mul_left, ← h2] at h1
  rw [h1, ENNReal.toReal_mul, ENNReal.tsum_toReal_eq fun τ => by split_ifs <;> simp]
  refine congrArg _ (tsum_congr fun τ => ?_)
  have h4 := Skeleton.Derivation.prob_nonneg
    (isProperLaw_finitePairLaw (𝔠 := 𝔠)).1 τ
  by_cases h5 : t < τ.pathStat γ
  · rw [if_pos h5, if_pos ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt h5)).2 h5),
      ENNReal.toReal_ofReal h4]
  · rw [if_neg h5, if_neg fun h6 => h5 (ENNReal.ofReal_lt_ofReal_iff'.1 h6).1, ENNReal.toReal_zero]

end RecursiveMarkovChain

end PricedGrammars
