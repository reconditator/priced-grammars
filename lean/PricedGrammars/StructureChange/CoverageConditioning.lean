/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.Probability.RejectionSampling
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.StructureChange.DrawLawReadings
import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.ConditioningCost
import PricedGrammars.StructureChange.ReachLabelLaw

/-!
# Conditioning on the occurrence of a rule

The coverage automaton of a rule `R₀` (`Skeleton.coverageAutomaton`) reads whether `R₀` occurs in a
derivation; the coverage automaton of a finite set `S` of rules (`Skeleton.coverageAutomatonOf`)
reads whether every rule of `S` occurs. Acceptance by these automata is exactly occurrence (proved
with the automata in `PricedGrammars.StructureChange.DrawLawReadings`). This module reads the
conditioning results for tree automata at them: on an admissible grammar priced at a charge and a
share vector, the pricing output conditioned on "`R₀` occurs" is a draw law, its relative entropy
`D` to the pricing output is `−ln P(R₀ occurs)`, rejection sampling costs `e^{D}` draws, and the
reach-label law gives occurrence at least the probability the pricing output gives it.

## Main results

* `Skeleton.exists_derivation_visitCount_pos`,
  `Skeleton.coverageAutomaton_not_isConstrainRefused` — on an admissible grammar every rule
  occurs in some derivation from the start, so the coverage automaton of a rule is never refused.
* `Skeleton.occurrence_conditioning_theory` — on an admissible grammar priced at `(γ, m)`: the
  conditional law given "`R₀` occurs" is the regular mixture of the coverage automaton at the factor
  `1`, the masked partitions are the evaluation probabilities, the relative entropy `D` of the
  conditional law to the pricing output is `−ln P(R₀ occurs)` with `P(R₀ occurs) > 0`, and the mean
  number of rejection draws is `P(R₀ occurs)⁻¹ = e^{D}`.
* `Skeleton.occurrenceOf_conditioning_theory` — the same for a finite set `S`, under the
  hypothesis that some derivation from the start uses every rule of `S`.
* `Skeleton.cond_occurrence_eq_one_and_le_reachLaw` — on an admissible grammar priced at
  `(γ, m)`, the conditional law gives "`R₀` occurs" probability one, and for every budget `K` the
  reach-label law gives it at least the probability under the pricing output.

## Modeling decisions

* "`R₀` occurs in `τ`" is `0 < τ.visitCount R₀`: the count of nodes labelled `R₀`, the root
  included.
* Acceptance is read through `TreeAutomaton.evalState`; the acceptance and refusal
  characterisations used here (`Skeleton.coverageAutomaton_isAcceptedBy_iff` and its companions in
  `PricedGrammars.StructureChange.DrawLawReadings`) take no hypothesis on `G`.
* The conditioning statements are the general conditioning results for a tree automaton
  (`TreeAutomaton.conditional_drawLaw_theory`, `TreeAutomaton.discreteRelEntropy_cond_isAcceptedBy`,
  `TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy`) at the coverage automata, with the
  event "accepted" rewritten as the occurrence event. The regular mixture at the factor `1` is by
  definition the draw law of those results.
* The laws are pricing outputs `G.chart γ m` at an admissible charge `γ` and a share vector `m`;
  the conditional law is Mathlib's `ProbabilityTheory.cond`.

## Scope

* For a set `S` the conditioning statement carries the hypothesis that some derivation from the
  start uses every rule of `S`; for one rule it holds on every admissible grammar
  (`Skeleton.exists_derivation_visitCount_pos`).
* The reach-label comparison is a one-sided bound on the probability of occurrence; that the
  reach-label law and the conditional law differ in general is shown only on a witness
  grammar (`ReachLabelWitness.reachLaw_two_ne_cond_occurrence`), not characterised.

## Tags

tree automaton, coverage, conditioning, rejection sampling, reach label
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **On an admissible grammar every rule occurs in some derivation from the start.** -/
theorem exists_derivation_visitCount_pos {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (R₀ : V) :
    ∃ τ : G.Derivation s, 0 < τ.visitCount R₀ := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos (isShareVector_equalShares (G := G))
  have hmem : R₀ ∈ Condensation.downClosure G s := by
    have h := coe_downClosure_eq_univ_of_isPreconditioned hadm.preconditioned
    exact Finset.mem_coe.1 (h ▸ Set.mem_univ R₀)
  have hv := (treeLawVisitation_pos_iff_mem_downClosure hP hpos hsub s R₀).2 hmem
  rw [treeLawVisitation_eq_expectedVisits G hP hsub] at hv
  obtain ⟨τ, hτ, -⟩ :=
    exists_prob_pos_of_derivationMeasure_pos hP hsub ((measure_visit_pos_iff hP hsub s R₀).2 hv)
  exact ⟨τ, hτ⟩

/-- **The coverage automaton of a rule is never refused on an admissible grammar.** -/
theorem coverageAutomaton_not_isConstrainRefused {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (R₀ : V) :
    ¬ (G.coverageAutomaton R₀).IsConstrainRefused s :=
  fun h => (coverageAutomaton_isConstrainRefused_iff s R₀).1 h
    (exists_derivation_visitCount_pos hadm R₀)

/-- **Conditioning on the occurrence of a rule.** Let `G` be admissible with start `s`, priced at
the charge `γ` and the share vector `m`, and let `R₀` be a rule. The law of the pricing output
conditioned on "`R₀` occurs" is the regular mixture of the coverage automaton of `R₀` at the factor
`1`, and the masked partitions of that automaton are its evaluation probabilities. The relative
entropy `D` of the conditioned law to the pricing output is `−ln P(R₀ occurs)`, with
`P(R₀ occurs) > 0`, and rejection sampling costs `P(R₀ occurs)⁻¹ = e^{D}` draws on average. -/
theorem occurrence_conditioning_theory (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (R₀ : V) :
    (∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Bool) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Bool) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Bool) s
              ((G.coverageAutomaton R₀).startLaw s (G.chart γ m) fun _ => 1)
              ((G.coverageAutomaton R₀).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Bool) s
          (LabeledCopy.rootTable G (fun _ => Bool) s
            ((G.coverageAutomaton R₀).startLaw s (G.chart γ m) fun _ => 1)
            ((G.coverageAutomaton R₀).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Bool) s
          (LabeledCopy.rootTable G (fun _ => Bool) s
            ((G.coverageAutomaton R₀).startLaw s (G.chart γ m) fun _ => 1)
            ((G.coverageAutomaton R₀).conditionalTable (G.chart γ m))) hr)),
      (G.coverageAutomaton R₀).regularMixture (fun _ => 1) (G.chart γ m) s hr hQ =
          ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 0 < τ.visitCount R₀} ∧
      ∀ (R : V) (q : Bool),
        NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Bool)
            ((G.coverageAutomaton R₀).maskedTable (G.chart γ m)) ⟨R, q⟩ =
          ENNReal.ofReal ((G.coverageAutomaton R₀).evalProb (G.chart γ m) R q)) ∧
    (∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s
        {τ | 0 < τ.visitCount R₀} ∧
      InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 0 < τ.visitCount R₀})
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal (-Real.log (G.derivationMeasure (G.chart γ m) hP s
          {τ | 0 < τ.visitCount R₀}).toReal)) ∧
    (∃ hP : G.IsProperLaw (G.chart γ m),
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit
            {τ | 0 < τ.visitCount R₀} ω : ℝ≥0∞) + 1)
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (G.derivationMeasure (G.chart γ m) hP s
          {τ | 0 < τ.visitCount R₀})⁻¹ ∧
      (G.derivationMeasure (G.chart γ m) hP s
          {τ | 0 < τ.visitCount R₀})⁻¹ =
        ENNReal.ofReal (Real.exp (InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 0 < τ.visitCount R₀})
          (G.derivationMeasure (G.chart γ m) hP s)).toReal)) := by
  have hnr := coverageAutomaton_not_isConstrainRefused hadm R₀
  have hev : {τ : G.Derivation s | (G.coverageAutomaton R₀).IsAcceptedBy τ} =
      {τ | 0 < τ.visitCount R₀} :=
    Set.ext fun τ => coverageAutomaton_isAcceptedBy_iff R₀ τ
  have h1 := TreeAutomaton.conditional_drawLaw_theory G s _ γ m hadm hm hnr
  have h2 := TreeAutomaton.discreteRelEntropy_cond_isAcceptedBy G s _ γ m hadm hm hnr
  have h3 := TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy G s _ γ m hadm hm hnr
  rw [hev] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Conditioning on the occurrence of every rule of a set.** As `occurrence_conditioning_theory`,
at the coverage automaton of a finite set `S` of rules and the event "every rule of `S` occurs",
provided some derivation from `s` uses every rule of `S`. Here `G` is admissible from `s` at the
charge `γ` and `m` is a share vector. -/
theorem occurrenceOf_conditioning_theory (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (S : Finset V)
    (hS : ∃ τ : G.Derivation s, ∀ r ∈ S, 0 < τ.visitCount r) :
    (∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => (S → Bool)) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => (S → Bool)) s).supportMask
            (LabeledCopy.rootTable G (fun _ => (S → Bool)) s
              ((G.coverageAutomatonOf S).startLaw s (G.chart γ m) fun _ => 1)
              ((G.coverageAutomatonOf S).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => (S → Bool)) s
          (LabeledCopy.rootTable G (fun _ => (S → Bool)) s
            ((G.coverageAutomatonOf S).startLaw s (G.chart γ m) fun _ => 1)
            ((G.coverageAutomatonOf S).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => (S → Bool)) s
          (LabeledCopy.rootTable G (fun _ => (S → Bool)) s
            ((G.coverageAutomatonOf S).startLaw s (G.chart γ m) fun _ => 1)
            ((G.coverageAutomatonOf S).conditionalTable (G.chart γ m))) hr)),
      (G.coverageAutomatonOf S).regularMixture (fun _ => 1) (G.chart γ m) s hr hQ =
          ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | ∀ r ∈ S, 0 < τ.visitCount r} ∧
      ∀ (R : V) (q : (S → Bool)),
        NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => (S → Bool))
            ((G.coverageAutomatonOf S).maskedTable (G.chart γ m)) ⟨R, q⟩ =
          ENNReal.ofReal ((G.coverageAutomatonOf S).evalProb (G.chart γ m) R q)) ∧
    (∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s
        {τ | ∀ r ∈ S, 0 < τ.visitCount r} ∧
      InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | ∀ r ∈ S, 0 < τ.visitCount r})
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal (-Real.log (G.derivationMeasure (G.chart γ m) hP s
          {τ | ∀ r ∈ S, 0 < τ.visitCount r}).toReal)) ∧
    (∃ hP : G.IsProperLaw (G.chart γ m),
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit
            {τ | ∀ r ∈ S, 0 < τ.visitCount r} ω : ℝ≥0∞) + 1)
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (G.derivationMeasure (G.chart γ m) hP s
          {τ | ∀ r ∈ S, 0 < τ.visitCount r})⁻¹ ∧
      (G.derivationMeasure (G.chart γ m) hP s
          {τ | ∀ r ∈ S, 0 < τ.visitCount r})⁻¹ =
        ENNReal.ofReal (Real.exp (InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | ∀ r ∈ S, 0 < τ.visitCount r})
          (G.derivationMeasure (G.chart γ m) hP s)).toReal)) := by
  have hnr : ¬ (G.coverageAutomatonOf S).IsConstrainRefused s :=
    fun h => (coverageAutomatonOf_isConstrainRefused_iff s S).1 h hS
  have hev : {τ : G.Derivation s | (G.coverageAutomatonOf S).IsAcceptedBy τ} =
      {τ | ∀ r ∈ S, 0 < τ.visitCount r} :=
    Set.ext fun τ => coverageAutomatonOf_isAcceptedBy_iff S τ
  have h1 := TreeAutomaton.conditional_drawLaw_theory G s _ γ m hadm hm hnr
  have h2 := TreeAutomaton.discreteRelEntropy_cond_isAcceptedBy G s _ γ m hadm hm hnr
  have h3 := TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy G s _ γ m hadm hm hnr
  rw [hev] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The conditional law given occurrence against the reach-label law.** Let `G` be admissible with
start `s`, priced at the charge `γ` and the share vector `m`, and let `R₀` be a rule. Under the
pricing output conditioned on "`R₀` occurs", `R₀` occurs with probability one; under the reach-label
law at every budget `K`, `R₀` occurs with probability at least its probability under the pricing
output. -/
theorem cond_occurrence_eq_one_and_le_reachLaw (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (R₀ : V) (K : ℕ) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) {τ | 0 < τ.visitCount R₀}
          {τ | 0 < τ.visitCount R₀} = 1 ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).supportMask
            (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K)) none)
        (hQ : (LabeledCopy.livePart G
            (fun _ => LabeledCopy.ReachLabel K) s
            (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) hr).IsProperLaw
          (LabeledCopy.liveRows G
            (fun _ => LabeledCopy.ReachLabel K) s
            (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) hr)),
        G.derivationMeasure (G.chart γ m) hP s {τ | 0 < τ.visitCount R₀} ≤
          LabeledCopy.reachLaw G (G.chart γ m) s R₀ K hr hQ {τ | 0 < τ.visitCount R₀} := by
  obtain ⟨hP, hpos, -⟩ := (occurrence_conditioning_theory G s γ m hadm hm R₀).2.1
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  obtain ⟨_, hr, hQ, hle⟩ := LabeledCopy.reachLaw_occurs_ge G s γ m hadm hm R₀ K
  exact ⟨hP, ProbabilityTheory.cond_apply_self hpos.ne' (measure_ne_top _ _), hr, hQ, hle⟩

end Skeleton

end PricedGrammars
