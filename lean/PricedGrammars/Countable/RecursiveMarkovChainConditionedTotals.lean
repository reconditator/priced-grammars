/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
import PricedGrammars.Countable.CutTableDerivations
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# Time and reward of a recursive Markov chain conditioned on its outlet, over all derivations

The chain conditioned on its outlet (`RecursiveMarkovChain.outletConditionedLaw`) is a law on the
system of the outcome skeleton where the outcome probability is positive. Its expected charge from
a pair `(v, x)` of positive outcome probability is a weighted sum over the derivations of that
system; since a derivation of the whole outcome skeleton through a zero weight or through a pair
of zero outcome probability has weight product zero, it is equally the sum over ALL finished
derivations of the outcome skeleton from `(v, x)`:
`Σ_τ Π_{u∈τ} ω^oc(p_u)·Γ(τ)/ot(v, x)`, `Γ(τ)` the accumulated charge. At the unit charge the
expected size is the size-weighted total of the outcome table from `(v, x)` over `ot(v, x)`,
finite or not.

## Main results

* `RecursiveMarkovChain.outletConditionedLaw_expectedCharge_tsum` — from every pair of positive
  outcome probability: the expected charge at any charge of the outcome skeleton (each production
  at its own charge), and the expected size, which is the expected charge at the unit charge, as
  sums over all finished derivations of the outcome skeleton divided by the outcome probability.
* `RecursiveMarkovChain.meanMatrix_dualRows_smul_ordinary`,
  `RecursiveMarkovChain.meanMatrix_dualRows_smul_call`,
  `RecursiveMarkovChain.meanMatrix_dualRows_smul_outlet` — the mean matrix of the outcome table's
  rows conditioned by any vector `fx`, kind by kind: at an ordinary vertex it steps to `(v′, ℴ)`
  with weight `tr(v, v′)·fx(v′, ℴ)/fx(v, ℴ)`; at a call vertex and an outlet outcome to
  `(il(c), x′)` and `(rv(c, x′), ℴ)` with weight `fx(il(c), x′)·fx(rv(c, x′), ℴ)/fx(c, ℴ)`; at an
  outlet it is zero.

## Modeling decisions

* **The charge** `γ` is given on the whole outcome skeleton and read on the system of positive
  outcome probability as `fun R p => γ R.1 p`.
* **The size-weighted total** of the outcome table from `R` is
  `Σ_τ Π_{u∈τ} ω^oc(p_u)·|τ|` over the finished derivations from `R`, in `[0, ∞]`.

## Scope

Only the pairs of positive outcome probability carry the conditioned law; nothing is stated at a
pair of outcome probability zero.

## Tags

recursive Markov chain, conditioned law, expected charge, expected size, size-weighted total
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-- **Time and reward conditioned on the outlet, over all finished derivations**: under the chain
conditioned on its outlet, from a pair `(v, x)` of positive outcome probability, the expected
charge at a charge `γ` of the outcome skeleton is `Σ_τ Π_{u∈τ} ω^oc(p_u)·Γ(τ)/ot(v, x)` over all
finished derivations `τ` of the outcome skeleton from `(v, x)`; the expected charge at the unit
charge is the expected size, and it is the size-weighted total of the outcome table from `(v, x)`
over `ot(v, x)`, finite or not. -/
theorem outletConditionedLaw_expectedCharge_tsum (γ : ∀ R, 𝔠.outcomeSkeleton.Production R → ℝ≥0)
    (R : {R | 0 < 𝔠.outcomeTotal R}) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedCharge
        (fun R p => γ R.1 p) 𝔠.outletConditionedLaw.rows R =
      (∑' τ : 𝔠.outcomeSkeleton.Derivation R.1,
        𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ * τ.accumulatedCharge γ) /
        𝔠.outcomeProb R.1 ∧
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedCharge
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).unitCharge
        𝔠.outletConditionedLaw.rows R =
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedSize
        𝔠.outletConditionedLaw.rows R ∧
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedSize
        𝔠.outletConditionedLaw.rows R =
      (∑' τ : 𝔠.outcomeSkeleton.Derivation R.1,
        𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ * (τ.nodeCount : ℝ≥0∞)) /
        𝔠.outcomeProb R.1 := by
  obtain ⟨hc, hs⟩ := outletConditionedLaw_expectedCharge (𝔠 := 𝔠) (fun R p => γ R.1 p) R
  refine ⟨?_, congrFun (expectedCharge_unitCharge 𝔠.outletConditionedLaw) R, ?_⟩
  · rw [hc, tsum_derivMass_cutTable_mul_accumulatedCharge 𝔠.outcomeTable γ R]
  · rw [hs, tsum_derivMass_cutTable_mul_nodeCount 𝔠.outcomeTable R]

/-! ### The mean matrix of the conditioned rows, kind by kind -/

/-- **The sum of a vector `Y` over the two references** `a` and `b` of a production, each counted
with its multiplicity, is `Y(a) + Y(b)`. -/
theorem sum_mult_mul_single_add_single {α : Type*} (a b : α) (Y : α → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single a 1 + Finsupp.single b 1).support,
        (((Finsupp.single a 1 + Finsupp.single b 1 : α →₀ ℕ) S : ℕ) : ℝ≥0∞) * Y S =
      Y a + Y b := by
  change (Finsupp.single a 1 + Finsupp.single b 1).sum (fun S k => (k : ℝ≥0∞) * Y S) = _
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- A sum over the references of a production with one reference. -/
theorem sum_mult_mul_single {α : Type*} (a : α) (Y : α → ℝ≥0∞) :
    ∑ S ∈ (Finsupp.single a 1).support, (((Finsupp.single a 1 : α →₀ ℕ) S : ℕ) : ℝ≥0∞) * Y S =
      Y a := by
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same]
  simp

/-- The mean matrix of the outcome table's rows conditioned by a vector `fx`, acting on `Y`, as a
sum over every `Option V` of the production's value. -/
theorem meanMatrix_dualRows_smul_eq (fx Y : 𝔠.OutcomePair → ℝ≥0∞) (R : 𝔠.OutcomePair) :
    (𝔠.outcomeSkeleton.meanMatrix (𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable fx) • Y)
        R =
      (𝔠.outcomeWeight R.1.1 R.1.2 none *
          ((𝔠.outcomeMult R.1.1 R.1.2 none).prod fun S k => fx S ^ k) / fx R *
          ∑ S ∈ (𝔠.outcomeMult R.1.1 R.1.2 none).support,
            ((𝔠.outcomeMult R.1.1 R.1.2 none S : ℕ) : ℝ≥0∞) * Y S) +
        ∑' w, 𝔠.outcomeWeight R.1.1 R.1.2 (some w) *
          ((𝔠.outcomeMult R.1.1 R.1.2 (some w)).prod fun S k => fx S ^ k) / fx R *
          ∑ S ∈ (𝔠.outcomeMult R.1.1 R.1.2 (some w)).support,
            ((𝔠.outcomeMult R.1.1 R.1.2 (some w) S : ℕ) : ℝ≥0∞) * Y S := by
  rw [meanMatrix_smul_apply]
  exact tsum_outcomeProduction (R := R) (fun s => 𝔠.outcomeWeight R.1.1 R.1.2 s *
      ((𝔠.outcomeMult R.1.1 R.1.2 s).prod fun S k => fx S ^ k) / fx R *
      ∑ S ∈ (𝔠.outcomeMult R.1.1 R.1.2 s).support,
        ((𝔠.outcomeMult R.1.1 R.1.2 s S : ℕ) : ℝ≥0∞) * Y S)
    fun s hs => by rw [outcomeWeight_eq_zero_of_not_isOutcomeStep hs]; simp

/-- **At an ordinary vertex** the conditioned mean matrix steps to `(v′, ℴ)` with weight
`tr(v, v′)·fx(v′, ℴ)/fx(v, ℴ)`. -/
theorem meanMatrix_dualRows_smul_ordinary (fx Y : 𝔠.OutcomePair → ℝ≥0∞) {R : 𝔠.OutcomePair}
    (hk : 𝔠.kind R.1.1 = .ordinary) :
    (𝔠.outcomeSkeleton.meanMatrix (𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable fx) • Y)
        R =
      ∑' w, 𝔠.transition R.1.1 w * fx (𝔠.pair w R.1.2) / fx R * Y (𝔠.pair w R.1.2) := by
  rw [meanMatrix_dualRows_smul_eq]
  simp only [outcomeWeight, outcomeMult, hk, zero_mul, ENNReal.zero_div, zero_add,
    prod_single_one, sum_mult_mul_single]

open scoped Classical in
/-- **At a call vertex and an outlet outcome** the conditioned mean matrix steps, for every
outlet `x′` of the called routine, to `(il(c), x′)` and `(rv(c, x′), ℴ)` with weight
`fx(il(c), x′)·fx(rv(c, x′), ℴ)/fx(c, ℴ)`. -/
theorem meanMatrix_dualRows_smul_call (fx Y : 𝔠.OutcomePair → ℝ≥0∞) {R : 𝔠.OutcomePair}
    (hk : 𝔠.kind R.1.1 = .call) (ho : R.1.2 ≠ none) :
    (𝔠.outcomeSkeleton.meanMatrix (𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable fx) • Y)
        R =
      ∑' w, (if w ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)) then 1 else 0) *
        (fx (𝔠.pair (𝔠.inlet R.1.1) (some w)) * fx (𝔠.pair (𝔠.returnVertex R.1.1 w) R.1.2)) /
          fx R * (Y (𝔠.pair (𝔠.inlet R.1.1) (some w)) +
            Y (𝔠.pair (𝔠.returnVertex R.1.1 w) R.1.2)) := by
  rw [meanMatrix_dualRows_smul_eq]
  simp only [outcomeWeight, outcomeMult, hk, if_neg ho, zero_mul, ENNReal.zero_div, zero_add,
    prod_single_add_single, sum_mult_mul_single_add_single]

/-- **At an outlet** the conditioned mean matrix is zero. -/
theorem meanMatrix_dualRows_smul_outlet (fx Y : 𝔠.OutcomePair → ℝ≥0∞) {R : 𝔠.OutcomePair}
    (hk : 𝔠.kind R.1.1 = .outlet) :
    (𝔠.outcomeSkeleton.meanMatrix (𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable fx) • Y)
        R = 0 := by
  rw [meanMatrix_dualRows_smul_eq]
  simp [outcomeWeight, outcomeMult, hk]

end RecursiveMarkovChain

end PricedGrammars
