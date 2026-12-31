/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.TwoExitRuleConcentrationWitness
import PricedGrammars.Sweep.Laps.NoChoiceHeaviestMass

/-!
# A cycle with two exit rules on which the minimum spreads mass

The witness grammar is the two-rule cycle `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`
(`CoarsestMergeWitness.start`, rules `A = 0`, `B = 1`, productions `0` the reference and `1` the
terminal one), the grammar of `PricedGrammars.Witness.TwoExitRuleConcentrationWitness`. There `A` is
the rule that hesitates and `B` the one that stops, and a minimum of one raises the heaviest mass
(`Laps.TwoExitRuleWitness.concentration_witness`). Here the rows are the other way round: `x` has
probability `9/10` and `y` probability `1/2`. Under the base law the derivation `x` holds `9/10`; a
minimum of one forces a stay at `A`, hands the end to `B`, and the heaviest forced mass is `1/2`.
The same grammar, by the choice of its law, so shows both effects: which one occurs depends on the
exit row met after the forced stays.

## Main results

* `Laps.TwoExitRuleWitness.spreading_witness` — at `P(a⟨B⟩ | A) = 1/10` and `P(b⟨A⟩ | B) = 1/2`, the
  heaviest derivation from `A` has mass `9/10` under the base and `1/2` under the forced law at
  minimum one and width one.
* `Laps.TwoExitRuleWitness.forcedLaw_singleton_le_max` — at minimum one and width one, for every
  proper law whose references have probability below one, no derivation from `A` has forced mass
  above the larger of the two probabilities of `B`, and `Laps.TwoExitRuleWitness.forcedLaw_refStop`
  attains the probability of `y`.

## Modeling decisions

* The heaviest mass is stated as an attained bound: one derivation has the value and none has more.
* The start `A` lies in the cyclic component, so its entry does not read the switch, which is
  arbitrary.

## Scope

One grammar, from the start `A`, at minimum one and width one on its one cyclic component.

## Tags

witness, forced law, exit rule, heaviest derivation
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars
namespace Laps
namespace TwoExitRuleWitness
open Skeleton Condensation DecoratedSkeleton
open CoarsestMergeWitness (start)

variable {P : start.ProdFun}

/-- **No derivation has more than `B`'s likelier production**: at minimum one and width one, every
derivation from `A` has forced mass at most `max P(b⟨A⟩ | B) P(y | B)`. Here the grammar is the
two-rule cycle `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`, and `P` is a proper law whose references have
probability below one. -/
theorem forcedLaw_singleton_le_max (hPp : start.IsProperLaw P)
    (h0 : ∀ R : Fin 2, P R (refProduction R) < 1) (σ : DecoratedSkeleton start)
    (hmin : ∀ C, σ.minimum C = 1) (hwid : ∀ C, σ.width C = 1) (τ : start.Derivation 0) :
    σ.forcedLaw P hPp 0 {τ} ≤
      ENNReal.ofReal (max (P 1 (refProduction 1)) (P 1 (stopProduction 1))) := by
  have h := forcedLaw_refStop σ hmin hwid hPp h0
  by_cases hτ : τ = refStop
  · rw [hτ, h]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · refine (forcedLaw_singleton_le_one_sub_of_ne hPp (isSubcriticalLaw_start hPp (h0 0) (h0 1)) hτ
      (hPp.1 1 _) h.ge).trans (ENNReal.ofReal_le_ofReal ?_)
    have := sum_P_start hPp 1
    exact le_max_of_le_left (by linarith)

/-- **The minimum can spread mass** (a witness). On the two-rule cycle `A → a⟨B⟩ | x`,
`B → b⟨A⟩ | y`, with `P(a⟨B⟩ | A) = 1/10` and `P(b⟨A⟩ | B) = 1/2`: under the base law some
derivation from `A` has mass `9/10` and none has more; at every setting with minimum one and width
one on the cycle some derivation from `A` has forced mass `1/2` and none has more. Here `P` is a
proper law. -/
theorem spreading_witness (hPp : start.IsProperLaw P)
    (hA : P 0 (refProduction 0) = 1 / 10) (hB : P 1 (refProduction 1) = 1 / 2) :
    ((∃ τ : start.Derivation 0, start.derivationMeasure P hPp 0 {τ} = ENNReal.ofReal (9 / 10)) ∧
      ∀ τ : start.Derivation 0, start.derivationMeasure P hPp 0 {τ} ≤ ENNReal.ofReal (9 / 10)) ∧
    ∀ σ : DecoratedSkeleton start, (∀ C, σ.minimum C = 1) → (∀ C, σ.width C = 1) →
      (∃ τ : start.Derivation 0, σ.forcedLaw P hPp 0 {τ} = ENNReal.ofReal (1 / 2)) ∧
        ∀ τ : start.Derivation 0, σ.forcedLaw P hPp 0 {τ} ≤ ENNReal.ofReal (1 / 2) := by
  have h0 : ∀ R : Fin 2, P R (refProduction R) < 1 := by
    intro R
    obtain rfl | rfl : R = 0 ∨ R = 1 := by fin_cases R <;> simp
    · rw [hA]; norm_num
    · rw [hB]; norm_num
  have hsub := isSubcriticalLaw_start hPp (h0 0) (h0 1)
  have hx : P 0 (stopProduction 0) = 9 / 10 := by
    have := sum_P_start hPp 0
    linarith
  have hy : P 1 (stopProduction 1) = 1 / 2 := by
    have := sum_P_start hPp 1
    linarith
  refine ⟨⟨⟨stopDeriv 0, ?_⟩, fun τ => ?_⟩, fun σ hmin hwid => ⟨⟨refStop, ?_⟩, fun τ => ?_⟩⟩
  · rw [RootConditioning.derivationMeasure_singleton _ hPp hsub]
    unfold stopDeriv
    have : IsEmpty (Σ T : Fin 2, Fin (start.mult 0 (stopProduction 0) T)) :=
      ⟨fun o => (Fin.cast (mult_start_one 0 o.1) o.2).elim0⟩
    rw [Derivation.prob_node, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hx]
  · rw [RootConditioning.derivationMeasure_singleton _ hPp hsub]
    refine ENNReal.ofReal_le_ofReal ?_
    cases τ with
    | node p ch =>
      rw [Derivation.prob_node]
      refine (mul_le_of_le_one_right (hPp.1 0 p) (Finset.prod_le_one
        (fun c _ => Derivation.prob_nonneg hPp.1 _)
        fun c _ => EntropyLedger.prob_le_one hPp _)).trans ?_
      rcases production_cases p with rfl | rfl
      · rw [hA]; norm_num
      · exact hx.le
  · rw [forcedLaw_refStop σ hmin hwid hPp h0, hy]
  · refine (forcedLaw_singleton_le_max hPp h0 σ hmin hwid τ).trans ?_
    rw [hB, hy, max_self]

end TwoExitRuleWitness
end Laps
end PricedGrammars
