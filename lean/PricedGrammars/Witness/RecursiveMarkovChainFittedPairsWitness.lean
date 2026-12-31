/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainFittedRuns
public import PricedGrammars.Witness.RecursiveMarkovChainReturnPairWitness
import PricedGrammars.Countable.CorpusCountSystemFinite

/-!
# Three finished runs whose fitted law is the pair law of no chain

The shares fitted from finished runs of a chain price, on the returnable pairs, the relative
frequencies of the runs at every pair they visit (`RecursiveMarkovChain.fittedRuns_prices`). In the
chain `e → e | x₁ | x₂` the odds of the loop against the step to the outlet may then differ between
the pairs `(e, x₁)` and `(e, x₂)` in a way that no single row at `e` gives.

## Main results

* `RecursiveMarkovChain.TwoLoopsWitness.exists_runs_fitted_not_program` — three finished runs of
  the chain `e → e | x₁ | x₂` whose fitted shares price a law on the returnable pairs that is the
  pair law of no chain with the same steps.

## Modeling decisions

* The runs are `e e x₁`, `e e x₂` and `e x₂`, with equal weights, at every positive charge and every
  base shares. They fit the loop with probability `1/2` at `(e, x₁)` and `1/3` at `(e, x₂)`.

## Scope

* The statement is about one chain and three runs of it.

## Tags

recursive Markov chain, returnable pair, fitted shares, relative frequencies, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace TwoLoopsWitness

open CountableSkeleton

theorem kind_zero : loop.kind 0 = .ordinary := rfl

theorem kind_ne_zero {x : Fin 3} (hx : x ≠ 0) : loop.kind x = .outlet := by
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · rfl

theorem transition_ne_zero (w : Fin 3) : loop.transition 0 w ≠ 0 := by
  rw [Rows.program_transition]
  fin_cases w <;> simp [rows]

/-- The run `e x` of the chain `e → e | x₁ | x₂`, for an outlet `x`. -/
def shortRun {x : Fin 3} (hx : x ≠ 0) : loop.returnPairSkeleton.Derivation
    ⟨(0, x), canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩⟩ :=
  stepRun kind_zero (transition_ne_zero x) (.outlet (kind_ne_zero hx)) (outletRun (kind_ne_zero hx))

/-- The run `e e x` of the chain `e → e | x₁ | x₂`, for an outlet `x`. -/
def longRun {x : Fin 3} (hx : x ≠ 0) : loop.returnPairSkeleton.Derivation
    ⟨(0, x), canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩⟩ :=
  stepRun kind_zero (transition_ne_zero 0) _ (shortRun hx)

open scoped Classical in
theorem useCount_eq_statisticSum {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    {r₀ : 𝔠.ReturnPair} (p₀ : 𝔠.returnPairSkeleton.Production r₀) {r : 𝔠.ReturnPair}
    (τ : 𝔠.returnPairSkeleton.Derivation r) :
    τ.useCount p₀ = τ.statisticSum fun (r : 𝔠.ReturnPair)
      (p : 𝔠.returnPairSkeleton.Production r) => if r.1 = r₀.1 ∧ p.1 = p₀.1 then 1 else 0 := by
  rw [← Derivation.tsum_tsum_useCount_mul, tsum_eq_single r₀ fun r hr => ?_,
    tsum_eq_single p₀ fun p hp => ?_]
  · simp
  · rw [if_neg fun h => hp (Subtype.ext h.2), mul_zero]
  · exact ENNReal.tsum_eq_zero.2 fun p => by
      rw [if_neg fun h => hr (Subtype.ext h.1), mul_zero]

open scoped Classical in
theorem visitCount_eq_statisticSum {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    (r₀ : 𝔠.ReturnPair) {r : 𝔠.ReturnPair} (τ : 𝔠.returnPairSkeleton.Derivation r) :
    τ.visitCount r₀ = τ.statisticSum fun (r : 𝔠.ReturnPair)
      (_ : 𝔠.returnPairSkeleton.Production r) => if r.1 = r₀.1 then 1 else 0 := by
  rw [← Derivation.tsum_tsum_useCount_mul, tsum_eq_single r₀ fun r hr => ?_]
  · simp [Derivation.tsum_useCount]
  · exact ENNReal.tsum_eq_zero.2 fun p => by
      rw [if_neg fun h => hr (Subtype.ext h), mul_zero]

/-- The pair `(e, x)` of the chain `e → e | x₁ | x₂`, for an outlet `x`. -/
def loopPair {x : Fin 3} (hx : x ≠ 0) : loop.ReturnPair :=
  ⟨(0, x), canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩⟩

/-- The loop at the pair `(e, x)` of the chain `e → e | x₁ | x₂`, for an outlet `x`. -/
def loopStep {x : Fin 3} (hx : x ≠ 0) : loop.returnPairSkeleton.Production (loopPair hx) :=
  returnStep (canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩) (some 0) ((isReturnStep_iff hx).2 (Or.inl rfl))

theorem visitCount_shortRun {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    (shortRun hx).visitCount (loopPair hy) = if x = y then 1 else 0 := by
  classical
  rw [visitCount_eq_statisticSum, shortRun, stepRun, Derivation.statisticSum_singleNode,
    outletRun, Derivation.statisticSum_leafNode]
  simp [loopPair, hx]

theorem visitCount_longRun {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    (longRun hx).visitCount (loopPair hy) = if x = y then 2 else 0 := by
  classical
  have h := visitCount_shortRun hx hy
  rw [visitCount_eq_statisticSum] at h ⊢
  rw [longRun, stepRun, Derivation.statisticSum_singleNode, h]
  by_cases hxy : x = y
  · simp [loopPair, hxy, one_add_one_eq_two]
  · simp [loopPair, hxy]

theorem useCount_shortRun {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    (shortRun hx).useCount (loopStep hy) = 0 := by
  classical
  rw [useCount_eq_statisticSum, shortRun, stepRun, Derivation.statisticSum_singleNode,
    outletRun, Derivation.statisticSum_leafNode]
  simp [loopPair, loopStep, returnStep, hx]

theorem useCount_longRun {x y : Fin 3} (hx : x ≠ 0) (hy : y ≠ 0) :
    (longRun hx).useCount (loopStep hy) = if x = y then 1 else 0 := by
  classical
  have h := useCount_shortRun hx hy
  rw [useCount_eq_statisticSum] at h ⊢
  rw [longRun, stepRun, Derivation.statisticSum_singleNode, h]
  simp [loopPair, loopStep, returnStep]

/-- The outlet `x`, returnable from `e` in the chain `e → e | x₁ | x₂`. -/
def out {x : Fin 3} (hx : x ≠ 0) : {x // loop.CanReturnBy 0 x} :=
  ⟨x, canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩⟩

/-- Some outlet of the chain `e → e | x₁ | x₂` is returnable from `e`. -/
instance : Nonempty {x // loop.CanReturnBy 0 x} := ⟨out one_ne_zero⟩

theorem fin_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

/-- **The three runs** `e e x₁`, `e e x₂` and `e x₂` of the chain `e → e | x₁ | x₂`. -/
def threeRuns : Fin 3 → Σ x, loop.returnPairSkeleton.Derivation (loop.startPair 0 x) :=
  ![⟨out one_ne_zero, longRun one_ne_zero⟩, ⟨out fin_two_ne_zero, longRun fin_two_ne_zero⟩,
    ⟨out fin_two_ne_zero, shortRun fin_two_ne_zero⟩]

open scoped Classical in
/-- **Fitted shares need not price the pair law of a chain.** On the returnable pairs of the chain
`e → e | x₁ | x₂`, with a start rule, at every positive charge and every base shares, the shares
fitted from the runs `e e x₁`, `e e x₂` and `e x₂` with equal weights price the loop with
probability `1/2` at `(e, x₁)` and `1/3` at `(e, x₂)`, and no chain with the same steps has the
priced law as its pair law. -/
theorem exists_runs_fitted_not_program
    {γ : ∀ r, (loop.returnPairSkeleton.addStart (loop.startPair 0)).Production r → ℝ≥0}
    (hγ : (loop.returnPairSkeleton.addStart (loop.startPair 0)).IsPositiveCharge γ)
    (m0 : ∀ r, (loop.returnPairSkeleton.addStart (loop.startPair 0)).Production r → ℝ≥0∞) :
    let P := (loop.returnPairSkeleton.addStart (loop.startPair 0)).chart γ
      ((startCorpus (loop.startPair 0) threeRuns (fun _ => 1) fun _ => one_pos).plugInEstimate γ m0)
    P (some (loopPair (x := 1) one_ne_zero)) (loopStep _) = 1 / 2 ∧
      P (some (loopPair fin_two_ne_zero)) (loopStep _) = 1 / 3 ∧
      ∀ 𝔡 : RecursiveMarkovChain (Fin 3) Unit, SameSteps loop 𝔡 →
        ¬∀ v x (hx : loop.CanReturnBy v x) s (hs : loop.IsReturnStep v x s),
          P (some ⟨(v, x), hx⟩) (returnStep hx s hs) = 𝔡.pairProb v x s := by
  intro P
  have h := (fittedRuns_prices (𝔠 := loop) 0 (by decide) threeRuns (fun _ => 1)
    (fun _ => one_pos) hγ m0).2.2.2.1
  have h1 : P (some (loopPair (x := 1) one_ne_zero)) (loopStep _) = 1 / 2 := by
    refine (h (loopPair (x := 1) one_ne_zero) ⟨0, ?_⟩ (loopStep _)).trans ?_
    · change (longRun _).visitCount _ ≠ 0
      rw [visitCount_longRun]; simp
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (_ * (longRun one_ne_zero).useCount _ + _ * (longRun fin_two_ne_zero).useCount _ +
        _ * (shortRun fin_two_ne_zero).useCount _) / (_ * (longRun one_ne_zero).visitCount _ +
        _ * (longRun fin_two_ne_zero).visitCount _ + _ * (shortRun fin_two_ne_zero).visitCount _) =
            _
      simp [visitCount_longRun, visitCount_shortRun, useCount_longRun, useCount_shortRun]
  have h2 : P (some (loopPair fin_two_ne_zero)) (loopStep _) = 1 / 3 := by
    refine (h (loopPair fin_two_ne_zero) ⟨1, ?_⟩ (loopStep _)).trans ?_
    · change (longRun _).visitCount _ ≠ 0
      rw [visitCount_longRun]; simp
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      change (_ * (longRun one_ne_zero).useCount _ + _ * (longRun fin_two_ne_zero).useCount _ +
        _ * (shortRun fin_two_ne_zero).useCount _) / (_ * (longRun one_ne_zero).visitCount _ +
        _ * (longRun fin_two_ne_zero).visitCount _ + _ * (shortRun fin_two_ne_zero).visitCount _) =
            _
      simp [visitCount_longRun, visitCount_shortRun, useCount_longRun, useCount_shortRun]
      norm_num
  refine ⟨h1, h2, fun 𝔡 hS hP => ?_⟩
  have key : ∀ x (hx : x ≠ 0), P (some (loopPair hx)) (loopStep hx) = 𝔡.transition 0 0 := by
    intro x hx
    have hr : loop.CanReturnBy 0 x := canReturnBy_iff.2 ⟨hx, Or.inl rfl⟩
    have h3 := pairProb_ordinary_mul (𝔠 := 𝔡) (v := 0) (hS.kind ▸ rfl) 0 x
    refine (hP 0 x hr (some 0) ((isReturnStep_iff hx).2 (Or.inl rfl))).trans ?_
    exact (ENNReal.mul_left_inj (returnProb_ne_zero_iff.2 (hS.canReturnBy hr))
      (returnProb_ne_top _ _)).1 h3
  have h4 := (h1.symm.trans (key 1 one_ne_zero)).trans ((key 2 fin_two_ne_zero).symm.trans h2)
  have h5 := congrArg ENNReal.toReal h4
  norm_num at h5

end TwoLoopsWitness

end RecursiveMarkovChain

end PricedGrammars
