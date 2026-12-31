/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Witness.CountableDoublingLimitWitness
public import PricedGrammars.Witness.CountableLapsInfiniteSizeWitness
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
public import PricedGrammars.Witness.CountableLoopUnrollingWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.Census
import PricedGrammars.Witness.CountableChoiceChainWitness
import PricedGrammars.Witness.CountableLapsInfiniteSizeValuesWitness
import PricedGrammars.Witness.CountableSizeSplitWitness
import PricedGrammars.Witness.CountableSolvedChargeContinuumFloorWitness

/-!
# Witnesses of structure changes on countable skeletons, stated whole

Five witness statements, each one conjunction of facts proved in the witness modules it imports,
in the witness's own namespace.

* The carved pass chain (`bs = 1`, `c = 4`, equal shares): its blocks inlined onto `R_0` carry the
  charges `1 + Σ_{n<k} 4^{−n}` in `[1, 7/3]`; the pass charges `4^{−n}` have no floor; the solved
  charges fill the interval between the least and the greatest fixed point at `R_0`, which differ;
  the least pricing fails to finish from `R_0`.
* KEEP's doubling limit moves the solved charge: the rule `R → ⟨R⟩ | a` at `(σ, 1 − σ)` and the unit
  charge has the solved charge `1/√(1 − σ)`, the limit rule the unique `σ/((1 − σ)(−ln(1 − σ)))`,
  and the two differ at `σ = 3/5`.
* The uncapped unrolling of `R → a | ⟨R⟩` lumps onto the pass/stop chain at its depth-dependent
  profile, which is inexact.
* On `s → t_k`: infinitely many derivations, all of size one, no cycle; and at every law that
  finishes the number of distinct derivations in `N` draws is `o(N)`.
* Laps' forced law of infinite expected size, with its exact rationals.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.carvedPassChain_readings`
* `CountableSkeleton.DoublingLimitWitness.keep_moves_solvedCharge`
* `CountableSkeleton.LoopUnrollingWitness.unrolling_lumps_inexact`
* `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton_sizes_readings`
* `CountableSkeleton.LapsInfiniteSizeWitness.forcedLaw_readings`

## Modeling decisions

* Each package states its parts as proved; nothing is added.
* The occupancy statement on `s → t_k` is stated under the discrete σ-algebra
  (`CountableSkeleton.Derivation.instMeasurableSpace`), the only σ-algebra on the derivations with
  measurable points.

## Scope

* Decimal values (of the failure probability, of the solved charges of the doubling steps) are not
  stated; nor is it stated that the rules `T_d`, `V_{d,i}` of Laps' witness are exit-free (only that
  its exit rules are infinitely many).

## Tags

witness, countable skeleton, carved pass chain, inlining, unrolling, Laps, occupancy
-/

@[expose] public section

noncomputable section

open Filter Asymptotics MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

/-- **The carved pass chain, whole.** At `c = 4`, `bs = 1` and equal shares: the blocks inlined onto
`R_0` carry `1 + Σ_{n<k} 4^{−n}`, in `[1, 7/3]`; the pass charges have no floor; the least and the
greatest fixed points are solved charges, the solved charges at `R_0` fill the interval between
them, and the two differ; the law priced at the least fails to finish from `R_0`. -/
theorem carvedPassChain_readings :
    (∀ k : ℕ, (passStop.inlineOntoCharge
        (fun n b => passCharge 4 n b) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) :
          ℝ≥0∞) = ∑ i ∈ Finset.range k, (4⁻¹ : ℝ≥0∞) ^ i + 1) ∧
    (∀ k : ℕ, 1 ≤ (passStop.inlineOntoCharge
        (fun n b => passCharge 4 n b) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) :
          ℝ≥0∞) ∧
      (passStop.inlineOntoCharge
        (fun n b => passCharge 4 n b) {0} ⟨0, Set.mem_singleton 0⟩ (passStopBlockEquiv 0 k) :
          ℝ≥0∞) ≤ 7 / 3) ∧
    ¬ (passChain 1).HasChargeFloor (passCharge 4) ∧
    (passChain 1).IsSolvedCharge (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares) ∧
    (passChain 1).IsSolvedCharge (passCharge 4) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp ∧
    {v | ∃ x, (passChain 1).IsSolvedCharge (passCharge 4) halfShares x ∧ x 0 = v} =
      Set.Icc ((passChain 1).chargedLfp (passCharge 4) halfShares 0)
        (((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0) ∧
    (passChain 1).chargedLfp (passCharge 4) halfShares 0 <
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 ∧
    (passChain 1).extinctionVector ((passChain 1).pricingOutput (passCharge 4) halfShares
      ((passChain 1).chargedLfp (passCharge 4) halfShares)) 0 < 1 :=
  ⟨inlineOntoCharge_passCharge_passStopBlockEquiv, inlineOntoCharge_passCharge_mem,
    not_hasChargeFloor (by norm_num) 1,
    isSolvedCharge_least four_ne_zero, isSolvedCharge_greatest four_ne_zero,
    setOf_apply_zero_eq_Icc four_ne_zero one_ne_zero,
    chargedLfp_zero_lt_gfp_zero (by norm_num) one_ne_zero,
    extinctionVector_pricingOutput_chargedLfp_lt_one (by norm_num)⟩

end SolvedChargeContinuumWitness

namespace LoopUnrollingWitness

open InexactChainWitness

/-- **The inexact chain is the uncapped unrolling of `R → a | ⟨R⟩` at an inexact profile**: the
depth-indexed unrolling of the loop at the unit charge and the depth-dependent shares lumps onto the
pass/stop chain at the inexact chain's shares, and that profile of the unrolling is inexact. -/
theorem unrolling_lumps_inexact :
    loop.depthUnrolled.IsPricingLumpingOf passStop Prod.snd (fun x p => loop.unitCharge x.1 p)
      depthShares passStop.unitCharge shares ∧
    ¬ loop.depthUnrolled.IsExactProfile (loop.depthUnrolledCharge loop.unitCharge 1)
      depthShares :=
  ⟨isPricingLumpingOf_passStop, not_isExactProfile_depthShares⟩

end LoopUnrollingWitness

namespace LeastFixedPointWitness

/-- **The ramp's sizes on `s → t_k`**: infinitely many derivations, every one of size one (the
size set is `{1}`), no cycle; and at every law that finishes, under the discrete σ-algebra on
the derivations, the number of distinct derivations among `N`
independent draws is `o(N)` in mean and almost surely. -/
theorem terminalSkeleton_sizes_readings :
    (Infinite (terminalSkeleton.Derivation ()) ∧ (∀ τ : terminalSkeleton.Derivation (), τ.nodeCount
        = 1) ∧
      ¬ terminalSkeleton.Refs () ()) ∧
    ∀ (P : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) (h : terminalSkeleton.extinctionVector P ()
        = 1),
      (fun N : ℕ => ∫ ω, ((ProbabilityTheory.Occupancy.distinctCount ω : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (terminalSkeleton.derivPMF P h).toMeasure))
          =o[atTop] (fun N : ℕ => (N : ℝ)) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (terminalSkeleton.derivPMF P h).toMeasure),
          (fun N : ℕ => ProbabilityTheory.Occupancy.distinctCountUpto N ω)
            =o[atTop] (fun N : ℕ => (N : ℝ)) :=
  ⟨infinite_derivations_without_cycle.1, fun P h => isLittleO_distinctCount_derivPMF P h⟩

end LeastFixedPointWitness

namespace LapsInfiniteSizeWitness

open Rule

/-- **Laps' forced law of infinite expected size, whole.** Finitely many productions at every rule,
a strictly positive law of finite expected charge at the unit charge, infinitely many exit rules;
the forced law finishes and has infinite expected size; under a floor no share profile of the copy
prices it; a pass from `H` holds `31/12` nodes in expectation and comes back to `H` with probability
`1/14`; the expected size is `217/78`; the partial sums of `Σ_d 2^{−(d+1)}2^d` are `N/2`. -/
theorem forcedLaw_readings :
    ((∀ R, Finite (skeleton.Production R)) ∧ IsPositiveLaw law ∧
      law ∈ skeleton.lawsOfFiniteExpectedCharge skeleton.unitCharge ∧
      (skeleton.exitRuleSet hub).Infinite ∧
      ∑' τ, setting.forcedLaw law.rows hub τ = 1 ∧
      ∑' τ, setting.forcedLaw law.rows hub τ * (τ.nodeCount : ℝ≥0∞) = ⊤ ∧
      ∀ (γ : ∀ x, copy.Production x → ℝ≥0), copy.HasChargeFloor γ →
        ∀ m, copy.IsShareProfile m →
          copy.pricingOutput γ m (copy.chargedLfp γ m) ≠ decorated.rows) ∧
    ((skeleton.meanMatrix law.rows).tabooRowSumSeries hub).evalENNReal 1 = 31 / 12 ∧
      skeleton.firstReturnMass law.rows hub = 14⁻¹ ∧
      skeleton.expectedSize law.rows hub = 217 / 78 ∧
      ∀ N : ℕ, ∑ d ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (d + 1) * 2 ^ d = N / 2 :=
  ⟨forcedLaw_finishes_at_infinite_size, law_values⟩

end LapsInfiniteSizeWitness

namespace DoublingLimitWitness

/-- **KEEP's doubling limit moves the solved charge.** For `0 < σ < 1` the rule `R → ⟨R⟩ | a` at
the shares `(σ, 1 − σ)` and the unit charge has the solved charge `1/√(1 − σ)`; the limit rule has
the unique solved charge `σ/((1 − σ)(−ln(1 − σ)))`; at `σ = 3/5` the first is strictly below the
second. -/
theorem keep_moves_solvedCharge :
    (∀ {σ : ℝ}, 0 < σ → σ < 1 →
      staySkeleton.IsSolvedCharge staySkeleton.unitCharge (doublingShares σ)
        (fun _ => ENNReal.ofReal (1 / √(1 - σ)))) ∧
    (∀ {σ : ℝ}, 0 < σ → σ < 1 → ∀ y : ↥(Set.univ : Set Unit) → ℝ≥0∞,
      (fragmentSkeleton doublingLimit).IsSolvedCharge
          (fragmentCharge staySkeleton.unitCharge doublingLimit)
          (fragmentRows (doublingShares σ) doublingLimit) y ↔
        y = fun _ => ENNReal.ofReal (σ / ((1 - σ) * (-Real.log (1 - σ))))) ∧
    1 / √(1 - 3 / 5 : ℝ) < (3 / 5) / ((1 - 3 / 5) * (-Real.log (1 - 3 / 5))) :=
  ⟨fun h0 h1 => isSolvedCharge_staySkeleton h0 h1,
    fun h0 h1 y => isSolvedCharge_doublingLimit_iff h0 h1 y, solvedCharge_lt_limit⟩

end DoublingLimitWitness

end CountableSkeleton

end PricedGrammars

end
