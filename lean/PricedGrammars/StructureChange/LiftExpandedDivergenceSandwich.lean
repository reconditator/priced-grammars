/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.StructureChange.BlockLift
import PricedGrammars.Classical.InformationTheory.FiberDivergenceSandwich -- shake: keep (example)
import PricedGrammars.StructureChange.LiftExpandedDivergence -- shake: keep (example)

/-!
# The expected log-number of segmentations of a block lift as a sum over fibres

The divergence of a pushforward is sandwiched in `[0, ∞]` for probability tables on a countable
set (`PricedGrammars.Classical.InformationTheory.FiberDivergenceSandwich`). Three statements of
the library are its measure readings: the bracket of the conditional entropy of a law on the
derivations of a block lift by the expected log-number of segmentations, the chain rule for the
entropy of a probability measure along a map, and relative entropy as cross-reading minus
entropy. A measure `μ` on a countable set is read as its point-mass table `a ↦ μ{a}`; the image
of a point under `Measure.map f μ` is the fibre sum of the table
(`InformationTheory.map_singleton_eq_coverSum`), and the total of the table is `μ(univ)`
(`InformationTheory.tsum_measure_singleton`). The one object these two facts do not already
identify is the segmentation count of a block lift, joined here to the fibre count.

## Main results

* `BlockLift.lintegral_log_ncard_eq_tsum_log_card_fiber` — for every measure `μ` on the
  derivations of `G[ℬ]`, the expected log-number of segmentations `∫ ln #seg(ex τ) dμ` is the
  table sum `Σ_τ μ{τ}·ln #ex⁻¹(ex τ)` of the pushforward sandwich.

## Modeling decisions

* The three library statements are re-derived below as `example`s from the table forms, at
  their own hypotheses: `BlockLift.condEntropy_le_lintegral_log_ncard` (every finite measure)
  from `InformationTheory.condEntropy_le_tsum_log_card_fiber`,
  `InformationTheory.tsum_negMulLog_eq_map_add` (every probability measure) from
  `InformationTheory.tsum_negMulLog_eq_coverSum_add`, and
  `DataProcessing.discDiv_eq_cross_sub_entropy` from `InformationTheory.discDiv_add_tsum_negMulLog`.
  Their own proofs stand beside these.
* The last join is read where both statements apply: probability measures, `P` positive at every
  point, finite cross-reading. There the additive identity `KL + H = C` in `[0, ∞]` gives the
  finiteness of `H` and `KL` and the real identity `KL = C − H`.

## Scope

* The table identity `KL + H = C` assumes only that `P` charges every point `ν` charges and makes
  no finiteness claim; the real form assumes that `P` charges every point and the cross-reading is
  finite, and says in addition that the entropy and the divergence are finite. Neither statement
  is restated here at the other's hypotheses.
* The finiteness of the fibres of the unfold is the library's `BlockLift.fiber_finite_ncard_le`;
  its bound `(1 + |ℬ|)^{|σ|}` is not read here.
* The three `example`s state the conclusions of the library statements at their own hypotheses
  and add none.

## Tags

block lift, segmentation, conditional entropy, chain rule, relative entropy, pushforward
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace BlockLift

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {ℬ : BlockSet G} {s : V}

/-- **The expected log-number of segmentations is the fibre-count series.** For every measure `μ`
on the derivations of `G[ℬ]`, `∫ ln #seg(ex τ) dμ = Σ_τ μ{τ}·ln #ex⁻¹(ex τ)`, the number of
segmentations being the number of points of the fibre of the unfold. -/
theorem lintegral_log_ncard_eq_tsum_log_card_fiber
    (μ : Measure ((liftGraph G ℬ).Derivation s)) :
    ∫⁻ τ, ENNReal.ofReal (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ =
      ∑' τ, μ {τ} *
        ENNReal.ofReal (Real.log (Nat.card {x // unfold G ℬ x = unfold G ℬ τ} : ℝ)) := by
  rw [lintegral_countable']
  refine tsum_congr fun τ => ?_
  rw [mul_comm, ← Nat.card_coe_set_eq]
  rfl

/-- The bracket of the conditional entropy by the expected log-number of segmentations
(`BlockLift.condEntropy_le_lintegral_log_ncard`, at its own hypotheses), from the bracket of the
pushforward sandwich. -/
example (μ : Measure ((liftGraph G ℬ).Derivation s)) [IsFiniteMeasure μ] :
    ∑' τ, μ {τ} * ENNReal.ofReal (-Real.log ((μ {τ}).toReal /
        (Measure.map (unfold G ℬ (R := s)) μ {unfold G ℬ τ}).toReal)) ≤
      ∫⁻ τ, ENNReal.ofReal (Real.log ((fiber G ℬ (unfold G ℬ τ)).ncard : ℝ)) ∂μ := by
  rw [lintegral_log_ncard_eq_tsum_log_card_fiber]
  simp only [InformationTheory.map_singleton_eq_coverSum]
  exact InformationTheory.condEntropy_le_tsum_log_card_fiber (fun τ => μ {τ}) (unfold G ℬ)
    (by rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _)
    fun σ => (fiber_finite_ncard_le G ℬ σ).1.to_subtype

end BlockLift

/-- The chain rule for the entropy of a probability measure along a map
(`InformationTheory.tsum_negMulLog_eq_map_add`, at its own hypotheses), from the table form. -/
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α] [Countable β]
    [DiscreteMeasurableSpace α] [MeasurableSingletonClass β] (f : α → β) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    ∑' a, ENNReal.ofReal (Real.negMulLog (μ {a}).toReal) =
      ∑' b, ENNReal.ofReal (Real.negMulLog (Measure.map f μ {b}).toReal) +
        ∑' a, μ {a} *
          ENNReal.ofReal (-Real.log ((μ {a}).toReal / (Measure.map f μ {f a}).toReal)) := by
  simp only [InformationTheory.map_singleton_eq_coverSum]
  exact InformationTheory.tsum_negMulLog_eq_coverSum_add (fun a => μ {a}) f
    (by rw [InformationTheory.tsum_measure_singleton, measure_univ])

/-- Relative entropy as cross-reading minus entropy, with the finiteness of both
(`DataProcessing.discDiv_eq_cross_sub_entropy`, at its own hypotheses), from the table identity
`KL + H = C`. -/
example {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (ν P : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (hP : ∀ a, P {a} ≠ 0)
    (hC : ∑' a, ν {a} * ENNReal.ofReal (-Real.log (P {a}).toReal) ≠ ⊤) :
    ∑' a, ENNReal.ofReal (Real.negMulLog (ν {a}).toReal) ≠ ⊤ ∧
      InformationTheory.discDiv (fun a => ν {a}) (fun a => P {a}) ≠ ⊤ ∧
      (InformationTheory.discDiv (fun a => ν {a}) (fun a => P {a})).toReal =
        (∑' a, ν {a} * ENNReal.ofReal (-Real.log (P {a}).toReal)).toReal -
          (∑' a, ENNReal.ofReal (Real.negMulLog (ν {a}).toReal)).toReal := by
  have key := InformationTheory.discDiv_add_tsum_negMulLog (fun a => ν {a}) (fun a => P {a})
    (by rw [InformationTheory.tsum_measure_singleton, measure_univ])
    (by rw [InformationTheory.tsum_measure_singleton, measure_univ]) fun a _ => hP a
  rw [← key] at hC ⊢
  obtain ⟨hKL, hH⟩ := ENNReal.add_ne_top.1 hC
  refine ⟨hH, hKL, ?_⟩
  rw [ENNReal.toReal_add hKL hH]
  ring

end PricedGrammars
