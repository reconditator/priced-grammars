/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The image law of a law on derivations under a constraint automaton

A constraint automaton `𝒜` of a grammar `G` (a deterministic bottom-up finite tree automaton with
states `Q`) gives every derivation a state. For a law `μ` on the derivations from `s`, the *image
law* of `μ` under `𝒜` is the law of the state a derivation drawn from `μ` evaluates to:
`μ_𝒜(s, k) = μ{τ ∈ Der(s) : τ evaluates to k}`, `k ∈ Q` — the push-forward of `μ` by the
evaluation. On a skeleton every derivation has a state, so the image law of a
probability law is a probability law on the states; at the derivation law of a proper subcritical
row assignment `P` it is the vector of evaluation probabilities `P_𝒜(s, ·)`.

## Main definitions

* `Skeleton.TreeAutomaton.imageLaw` — the image law `μ_𝒜(s, ·)` of a law `μ` on `Der(s)`.

## Main results

* `Skeleton.TreeAutomaton.evalState_isSome` — on a skeleton every derivation has a
  state.
* `Skeleton.TreeAutomaton.sum_imageLaw` — the image law has the total
  mass of `μ`; `Skeleton.TreeAutomaton.sum_imageLaw_eq_one` — the image law of a probability law
  is a probability law on the states.
* `Skeleton.TreeAutomaton.sum_imageLaw_le` — the total is at most that of `μ`.
* `Skeleton.TreeAutomaton.imageLaw_derivationMeasure` — at the derivation law of proper
  subcritical rows `P` on a skeleton, the image law is `P_𝒜(s, ·)`
  (`Skeleton.TreeAutomaton.evalProb`).
* `Skeleton.TreeAutomaton.sum_evalProb_eq_one` — under the same hypotheses the evaluation
  probabilities at a rule sum to one.

## Modeling decisions

* **A law on derivations** is a measure `μ` on `G.Derivation s` (discrete σ-algebra); the image law
  is the function `k ↦ μ{τ | evalState τ = some k}` on the states, in `ℝ≥0∞`, the class masses of
  the evaluation read as a class map (as in `ClassInvariantLaw.factorLaw`). No property of `μ` is
  assumed by the definition.
* **Derivations without a state.** A derivation with no state (`evalState` is `none`)
  contributes to no entry of the image law.
* **Nothing is built on `G`.** The image law is a reading of a given law; no row, share vector or
  charge is formed from it.

## Scope

The image law of a probability law is a probability law; the bound
`Σ_k μ_𝒜(s, k) ≤ μ(Der(s))` is also stated. The identification with the evaluation probabilities
assumes proper subcritical rows. No statement about the closest law with a prescribed image law is
made here.

## Tags

tree automaton, constraint automaton, image law, push-forward, evaluation probability
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type} (𝒜 : G.TreeAutomaton Q)

/-- **The image law** `μ_𝒜(s, ·)` of a law `μ` on the derivations from `s` under the automaton
`𝒜`: the mass `μ{τ | τ evaluates to k}` of each state `k`, the law of the state a derivation drawn
from `μ` evaluates to. -/
noncomputable def imageLaw {s : V} (μ : Measure (G.Derivation s)) (k : Q) : ℝ≥0∞ :=
  μ {τ | 𝒜.evalState τ = some k}

/-- Unfolding the image law. -/
lemma imageLaw_apply {s : V} (μ : Measure (G.Derivation s)) (k : Q) :
    𝒜.imageLaw μ k = μ {τ | 𝒜.evalState τ = some k} := rfl

/-- **On a skeleton every derivation has a state.** -/
theorem evalState_isSome {R : V} (τ : G.Derivation R) :
    (𝒜.evalState τ).isSome := by
  induction τ with
  | node p ch ih =>
    simp only [evalState, dif_pos (fun x : Σ S, Fin (G.mult _ p S) => ih x.1 x.2),
      Option.isSome_some]

variable [Fintype Q]

/-- The total mass of the image law splits off the derivations without a state. -/
lemma sum_imageLaw_add {s : V} (μ : Measure (G.Derivation s)) :
    μ {τ | 𝒜.evalState τ = none} + ∑ k, 𝒜.imageLaw μ k = μ Set.univ := by
  have h := sum_measure_preimage_singleton (μ := μ) (Finset.univ : Finset (Option Q))
    (f := fun τ => 𝒜.evalState τ) fun _ _ => MeasurableSet.of_discrete
  rw [Fintype.sum_option] at h
  simpa [imageLaw, Set.preimage, Finset.coe_univ] using h

/-- **The image law has total mass at most that of the law.** -/
theorem sum_imageLaw_le {s : V} (μ : Measure (G.Derivation s)) :
    ∑ k, 𝒜.imageLaw μ k ≤ μ Set.univ :=
  (le_add_self).trans (𝒜.sum_imageLaw_add μ).le

/-- **The image law carries the whole mass of the law.** -/
theorem sum_imageLaw {s : V} (μ : Measure (G.Derivation s)) :
    ∑ k, 𝒜.imageLaw μ k = μ Set.univ := by
  have hnone : {τ : G.Derivation s | 𝒜.evalState τ = none} = ∅ :=
    Set.eq_empty_of_forall_notMem fun τ hτ => by
      have := 𝒜.evalState_isSome τ
      simp_all
  have h := 𝒜.sum_imageLaw_add μ
  rwa [hnone, measure_empty, zero_add] at h

/-- **The image law of a probability law is a probability law on the states.** -/
theorem sum_imageLaw_eq_one {s : V} (μ : Measure (G.Derivation s))
    [IsProbabilityMeasure μ] : ∑ k, 𝒜.imageLaw μ k = 1 := by
  rw [𝒜.sum_imageLaw, measure_univ]

variable [DecidableEq V] [DecidableEq Q] {P : G.ProdFun} (hP : G.IsProperLaw P)
  (hsub : G.IsSubcriticalLaw P)
include hP hsub

/-- **At the derivation law of proper subcritical rows the image law is the vector of evaluation
probabilities** `P_𝒜(s, ·)`, on a skeleton. -/
theorem imageLaw_derivationMeasure (s : V) (k : Q) :
    𝒜.imageLaw (G.derivationMeasure P hP s) k = ENNReal.ofReal (𝒜.evalProb P s k) := by
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub, ENNReal.ofReal_toReal
    (derivationMeasure_ne_top hP _ _), imageLaw_apply]

/-- **The evaluation probabilities at a rule sum to one** at proper subcritical rows on a
skeleton. -/
theorem sum_evalProb_eq_one (s : V) : ∑ k, 𝒜.evalProb P s k = 1 := by
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  have h := 𝒜.sum_imageLaw_eq_one (G.derivationMeasure P hP s)
  simp only [𝒜.imageLaw_derivationMeasure hP hsub] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => zero_le_evalProb 𝒜 P s k] at h
  exact (ENNReal.ofReal_eq_one.1 h)

end TreeAutomaton

end Skeleton

end PricedGrammars
