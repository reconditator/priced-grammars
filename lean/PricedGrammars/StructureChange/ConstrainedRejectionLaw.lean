/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.Probability.RejectionSampling
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Classical.Probability.RejectionSamplingLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Constraining by rejection draws the conditional law

Let `G` be an admissible grammar priced at a share vector, and `𝒜` a tree automaton whose
constraint is not refused. Draw derivations of `G` independently from the start and keep the first
one the automaton accepts. This file identifies the law of the kept derivation and the cost of the
procedure:

* the probability of acceptance is `Σ_{q accepting} β(s, q)`, with `β` the evaluation
  probabilities, and it is positive;
* the kept derivation `τ` has probability `P(τ) / Σ_q β(s, q)`, which is the probability, under the
  pricing of the preconditioned constrained grammar at the chart's read-off of the conditional rows
  (at any positive charge), of the derivation of the constrained grammar forgotten to `τ`;
* the expected number of draws is the inverse of the acceptance probability, and the expected
  number of generated nodes is the expected node count of one derivation divided by it.

## Main results

* `Skeleton.TreeAutomaton.derivationMeasure_isAcceptedBy` — under a proper law, the acceptance
  probability is the sum over the accepting states of the probabilities of evaluating to them.
* `Skeleton.TreeAutomaton.rejection_law_theory` — acceptance probability, the law of the kept
  derivation read through the forgetting bijection, the mean number of draws and the mean number of
  generated nodes.
* `Skeleton.TreeAutomaton.prob_eq_cond_isAcceptedBy` — the same law as a conditioning: at
  every positive charge of the preconditioned constrained grammar, priced at the chart's read-off of
  the conditional rows, a derivation has the probability of its forgotten derivation under the
  derivation law of `G` conditioned on acceptance (`ProbabilityTheory.cond`).

## Modeling decisions

* **Pricing coordinates.** The law of the kept derivation is named by the pricing of the
  constrained grammar at a share vector (the chart's read-off of the conditional rows), never by an
  edited row. Rejection reads draws and discards them; it edits no law.
* **Lower integrals.** Expected counts are lower integrals in `[0, ∞]`.

## Scope

* The laws of `G` treated are its pricing outputs at share vectors, under an admissible charge; the
  splitting of the acceptance probability (`derivationMeasure_isAcceptedBy`) holds at every proper
  law.
* The law of the kept derivation, and its reading as a conditioning, are stated pointwise, at
  every derivation of the preconditioned constrained grammar; the bijection behind them,
  forgetting the states onto the accepted derivations, is not re-proved here.

## Tags

rejection sampling, tree automaton, conditional law, constrained grammar, Wald's identity
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  (𝒜 : G.TreeAutomaton Q)

/-- **The acceptance probability splits over the accepting states**: for a proper law `P`, the
derivation law from a rule `s` gives the accepted derivations the total of its masses on the
derivations evaluating to each accepting state. -/
theorem derivationMeasure_isAcceptedBy {P : G.ProdFun} (hP : G.IsProperLaw P) (s : V) :
    G.derivationMeasure P hP s {τ | 𝒜.IsAcceptedBy τ} =
      ∑ q ∈ 𝒜.accepting, G.derivationMeasure P hP s {τ | 𝒜.evalState τ = some q} := by
  have hset : {τ : G.Derivation s | 𝒜.IsAcceptedBy τ} =
      ⋃ q ∈ 𝒜.accepting, {τ | 𝒜.evalState τ = some q} := by
    ext τ
    simp only [IsAcceptedBy, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hset, measure_biUnion_finset]
  · intro q _ q' _ hqq'
    refine Set.disjoint_left.mpr fun τ hq hq' => hqq' ?_
    exact Option.some_injective _ (hq.symm.trans hq')
  · exact fun _ _ => MeasurableSet.of_discrete

variable [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- **Constraining by rejection draws the conditional law.** Let `G` be admissible at the charge
`γ`, priced at the share vector `m`, and let the constraint of `𝒜` not be refused. Under
independent draws of derivations from the start:
* the acceptance probability is positive and equals `Σ_{q accepting} β(s, q)`;
* the first accepted derivation `τ` has the probability, under the pricing of the preconditioned
  constrained grammar at any positive charge `γ'` and at the chart's read-off of the conditional
  rows, of every derivation of the constrained grammar forgotten to `τ` (this is `P(τ) / Σ_q β(s,
  q)`, by `conditional_law_theory`);
* the expected number of draws is the inverse of the acceptance probability;
* the expected number of generated nodes is the expected node count of one derivation divided by
  the acceptance probability. -/
theorem rejection_law_theory (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ} ∧
      (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ}).toReal =
        ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q ∧
      (∀ γ' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
        (𝒜.constrainedGrammar s hrefuse).IsPositiveCharge γ' →
        ∀ (τ' : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse))
          (τ : G.Derivation s),
          𝒜.constrainedForget s hrefuse τ' = some τ →
          Measure.map (ProbabilityTheory.RejectionSampling.firstAccepted {τ | 𝒜.IsAcceptedBy τ})
              (Measure.infinitePi fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) {τ} =
            ENNReal.ofReal (τ'.prob
              ((𝒜.constrainedGrammar s hrefuse).chart γ'
                ((𝒜.constrainedGrammar s hrefuse).chartInv γ'
                  (𝒜.conditionalRows s hrefuse (G.chart γ m)))))) ∧
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit {τ | 𝒜.IsAcceptedBy τ} ω : ℝ≥0∞) + 1)
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ})⁻¹ ∧
      ∫⁻ ω, ProbabilityTheory.RejectionSampling.costUntilAccept
            (fun τ : G.Derivation s => (DerivationLaw.nodeCount τ : ℝ≥0∞))
            {τ | 𝒜.IsAcceptedBy τ} ω
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.derivationMeasure (G.chart γ m) hP s) /
          G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ} := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨-, -, -, hcond, -, -, -, hchart⟩ := 𝒜.conditional_law_theory s γ m hadm hm hrefuse
  have := isProbabilityMeasure_derivationMeasure hPr hPsub s
  set μ := G.derivationMeasure (G.chart γ m) hPr s with hμ
  set A : Set (G.Derivation s) := {τ | 𝒜.IsAcceptedBy τ} with hAdef
  set Z := ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q with hZ
  have hsum : (μ A).toReal = Z := by
    rw [hμ, hAdef, derivationMeasure_isAcceptedBy 𝒜 hPr s,
      ENNReal.toReal_sum fun q _ => derivationMeasure_ne_top hPr s _]
    exact Finset.sum_congr rfl fun q _ =>
      (𝒜.evalProb_eq_derivationMeasure hPr hPsub s q).symm
  have hZpos : 0 < Z := 𝒜.sum_evalProb_accepting_pos hPr hPsub hrefuse hPpos
  have hApos : 0 < μ A := (ENNReal.toReal_pos_iff.mp (hsum ▸ hZpos)).1
  have hAeq : μ A = ENNReal.ofReal Z := by
    rw [← hsum, ENNReal.ofReal_toReal (measure_ne_top μ A)]
  refine ⟨hPr, hApos, hsum, fun γ' hγ' τ' τ hforget => ?_,
    (ProbabilityTheory.RejectionSampling.geometric_law μ A hApos).2.2,
    ProbabilityTheory.RejectionSampling.lintegral_costUntilAccept μ A _⟩
  obtain ⟨τ₀, hτ₀, hadm₀⟩ := 𝒜.constrainedForget_isSome s hrefuse τ'
  obtain rfl : τ₀ = τ := Option.some_injective _ (hτ₀.symm.trans hforget)
  have hτA : A ∩ {τ₀} = {τ₀} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hadm₀)
  have htransfer := hcond τ' τ₀ hforget
  have hvalue : ENNReal.ofReal (τ₀.prob (G.chart γ m) / Z) =
      (ENNReal.ofReal Z)⁻¹ * ENNReal.ofReal (τ₀.prob (G.chart γ m)) := by
    rw [ENNReal.ofReal_div_of_pos hZpos, div_eq_mul_inv, mul_comm]
  rw [(ProbabilityTheory.RejectionSampling.conditional_law μ A hApos).1,
      ProbabilityTheory.cond_apply
    MeasurableSet.of_discrete, hτA, RootConditioning.derivationMeasure_singleton G hPr hPsub τ₀,
        hAeq,
    (hchart γ' hγ').2.1]
  exact hvalue.symm.trans (congrArg ENNReal.ofReal htransfer.symm)

section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- **The constrained grammar draws the base law conditioned on acceptance.** Let `G` be
admissible at the charge `γ`, priced at the share vector `m`, and let the constraint of `𝒜` not be
refused. At every positive charge `γ'` of the preconditioned constrained grammar, priced at the
chart's read-off of the conditional rows, a derivation `τ'` forgotten to the derivation `τ` of `G`
has the probability of `τ` under the derivation law of `G` conditioned on acceptance by `𝒜`. -/
theorem prob_eq_cond_isAcceptedBy (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∀ γ' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
        (𝒜.constrainedGrammar s hrefuse).IsPositiveCharge γ' →
        ∀ (τ' : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse))
          (τ : G.Derivation s),
          𝒜.constrainedForget s hrefuse τ' = some τ →
          ENNReal.ofReal (τ'.prob
              ((𝒜.constrainedGrammar s hrefuse).chart γ'
                ((𝒜.constrainedGrammar s hrefuse).chartInv γ'
                  (𝒜.conditionalRows s hrefuse (G.chart γ m))))) =
            ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
              {σ | 𝒜.IsAcceptedBy σ} {τ} := by
  obtain ⟨hP, hApos, -, hlaw, -⟩ := rejection_law_theory G s 𝒜 γ m hadm hm hrefuse
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  refine ⟨hP, fun γ' hγ' τ' τ hf => ?_⟩
  rw [← hlaw γ' hγ' τ' τ hf, (ProbabilityTheory.RejectionSampling.conditional_law _ _ hApos).1]

end

end TreeAutomaton

end Skeleton

end PricedGrammars
