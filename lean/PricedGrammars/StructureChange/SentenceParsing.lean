/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.ConstrainedCountingBridge
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.StructureChange.YieldAutomatonInstances
public import PricedGrammars.StructureChange.YieldImages
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.DrawnUsesFlow
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.YieldConditioning

/-!
# Parsing by theorem: sentences, prefixes and token windows

Let `G` be admissible with start `s` at a charge `γ`, with bodies `β` (a yield on every
derivation), and `P` its pricing at a share vector `m`. The questions a parser asks of `P` are
answered here by the yield automata of three token checkers — the sentence checker of a word `w`,
the prefix checker of a word `u`, the token-window checker of a length window `[a, b]` — through
CONSTRAIN and the conditional draw law:

* the derivations of the constrained grammar of `w` forget exactly onto the parses of `w`, and the
  conditional draw law gives each parse `τ` its posterior mass `P(τ) / P_m(w)`;
* `w` is recognised exactly when CONSTRAIN is not refused, its surprisal `−ln P_m(w)` is the
  divergence of the posterior from `P`, and over observation data the weighted mean surprisal is
  the code length of the fit, its exponential the perplexity;
* the expected production counts under the posterior are the counting bridge of the constrained
  grammar, sentence by sentence and over a corpus (the E-step);
* token windows and prefixes are drawn by their checkers' draw laws; a prefix is viable exactly
  when CONSTRAIN is not refused, its completions form a drawable pricing, and the odds of the next
  token are a ratio of acceptance masses.

## Main results

* `TokenChecker.sentenceChecker_parses_theory` — admissible `G`, share vector `m`, `w` in the
  language of `s`: forgetting is a bijection from the constrained grammar's derivations onto the
  parses of `w`, and the conditional draw law has mass `ofReal (P τ) / P_m(w)` on each parse and
  `0` elsewhere.
* `TokenChecker.sentenceChecker_recognition_theory` — admissible `G`, share vector `m`:
  recognition iff not refused; `0 < P_m(w)` and `D(P(· | O_w) ‖ P) = ofReal (−ln P_m(w))` for `w`
  in the language; for observation data on sentences in the language, the weighted mean surprisal
  is `−ln` of the fit of the law at `m` and its exponential the reciprocal of the fit.
* `TokenChecker.sentenceChecker_countingBridge_theory` — admissible `G`, share vector `m`: the
  expected counts under the posterior of a sentence in the language are
  `TreeAutomaton.copyExpectedUses` at every positive charge of its constrained grammar, and under
  the posterior mixture of observation data they are the weighted sum of these.
* `TokenChecker.tokenWindowChecker_drawLaw_theory` — admissible `G`, share vector `m`, some
  derivation of yield length in `[a, b]`: the law of `P` given that window is the conditional draw
  law of the token-window checker.
* `TokenChecker.not_isConstrainRefused_prefixChecker` — on a grammar, CONSTRAIN
  by the prefix checker of a viable prefix is not refused, so its constrained grammar is formed.
* `TokenChecker.prefixChecker_completion_theory` — admissible `G`, share vector `m`: refusal iff
  no yield begins with `u`; for a viable `u`, the conditional draw law is `P` given the prefix, and
  the conditional rows on the constrained grammar are proper, strictly positive, subcritical and
  priced at exactly one share vector at every positive charge.
* `TokenChecker.prefixChecker_nextToken_theory` — admissible `G`, share vector `m`: the accepted
  sets of the prefix checkers are the prefix events, and the conditional probability of the prefix
  `u ++ [t]` given `u` is the ratio of their masses.

## Modeling decisions

* A sentence is a list of tokens; "in the language of `s`" is `β.InLanguage s w`, its parses the
  string observation `β.stringObs s w`, and `P_m(w)` is `β.stringProb γ m s w`, the mass of the
  parses under the derivation measure of `G.chart γ m`.
* The posterior and every conditional law are Mathlib's `ProbabilityTheory.cond` of the
  derivation measure; the conditional draw law is `LabeledCopy.drawLaw` of the automaton's start
  law (`startLaw` at the factor `1`) and conditional table on the rooted labelled copy, as
  `TokenChecker.yieldAutomaton_conditional_drawLaw_theory` states it.
* Surprisals are read in `ℝ` (`−Real.log` of the `toReal` of `P_m(w)`) and carried to `[0, ∞]` by
  `ENNReal.ofReal` where they meet a divergence; the fit of observation data is
  `ObservationData.observationLikelihood` of the law at `m`, `G.repricedMeasure γ m s`.
* The counting bridge is stated at an arbitrary decision procedure for equality of the pairs
  `⟨R', p'⟩` (an implicit argument) through `TreeAutomaton.copyExpectedUses`.
* The next-token odds are a ratio in `[0, ∞]`: when the prefix `u` is not viable both sides are
  `0`.
* Beside the formed live part, each statement that asserts a conditional draw law states that
  every copy the root reaches through productions of positive weight of the conditional table has
  a nonzero tree total (`CountFlow.UsedReaches` along the table's support).

## Scope

Every statement about a law is on the pricing's own arm (the derivation measure of `G.chart γ m`),
not on the cut arm. Parses are derivations: an ambiguous sentence has several parses, each with its
own posterior mass, and a string without derivations has no posterior here. The enumeration of the
parses by posterior mass is in `PricedGrammars.StructureChange.PosteriorForest`, the escort and
geometric-mixture commutation in `PricedGrammars.StructureChange.ForestTempering`, both for any
automaton with a nonempty accepted set; the arithmetic average of two posteriors is in
`PricedGrammars.StructureChange.PosteriorAverageMasses`. A sentence with marked constituents has no
checker here.

## Tags

parsing, posterior, surprisal, perplexity, prefix, token window, counting bridge, E-step
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace TokenChecker

open Skeleton

variable {T : Type*} {V : Type} [Fintype V] [DecidableEq V]

/-- **The exact parses of a sentence and their posterior odds.** Let `G` be admissible with start
`s` at the charge `γ`, with bodies, `P` its pricing at the share vector `m`, and `w` a sentence in
the language of `s`, `P_m(w)` the probability of its parses under `P`. The derivations of the
constrained grammar of the sentence's yield automaton from its fresh start are, through forgetting,
exactly the parses of `w`: forgetting is defined on each and lands on a parse, it is injective, and
it reaches every parse. The conditional draw law of the automaton gives every parse `τ` the mass
`P(τ) / P_m(w)` and every other derivation the mass `0`. -/
theorem sentenceChecker_parses_theory [DecidableEq T] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) (w : List T) (hw : β.InLanguage s w) :
    (∀ t : (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
        (β.not_isConstrainRefused_sentenceChecker hw)).Derivation
        (((sentenceChecker w).yieldAutomaton β).constrainedStart s
          (β.not_isConstrainRefused_sentenceChecker hw)),
      ∃ τ : G.Derivation s,
        ((sentenceChecker w).yieldAutomaton β).constrainedForget s
          (β.not_isConstrainRefused_sentenceChecker hw) t = some τ ∧
          β.yield τ = w) ∧
    (∀ (t₁ t₂ : (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
        (β.not_isConstrainRefused_sentenceChecker hw)).Derivation
        (((sentenceChecker w).yieldAutomaton β).constrainedStart s
          (β.not_isConstrainRefused_sentenceChecker hw)))
      (τ : G.Derivation s),
        ((sentenceChecker w).yieldAutomaton β).constrainedForget s
          (β.not_isConstrainRefused_sentenceChecker hw) t₁ = some τ →
        ((sentenceChecker w).yieldAutomaton β).constrainedForget s
          (β.not_isConstrainRefused_sentenceChecker hw) t₂ = some τ → t₁ = t₂) ∧
    (∀ τ : G.Derivation s, β.yield τ = w →
      ∃ t : (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
        (β.not_isConstrainRefused_sentenceChecker hw)).Derivation
        (((sentenceChecker w).yieldAutomaton β).constrainedStart s
          (β.not_isConstrainRefused_sentenceChecker hw)),
        ((sentenceChecker w).yieldAutomaton β).constrainedForget s
          (β.not_isConstrainRefused_sentenceChecker hw) t = some τ) ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Option (Fin (w.length + 1)) →
          Option (Fin (w.length + 1))) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
          (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
                Option (Fin (w.length + 1))) s
              (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) hr)),
      ∀ τ : G.Derivation s,
        LabeledCopy.drawLaw G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) hr hQ {τ} =
          if β.yield τ = w then
            ENNReal.ofReal (τ.prob (G.chart γ m)) / β.stringProb γ m s w
          else 0 := by
  have hrefuse : ¬ ((sentenceChecker w).yieldAutomaton β).IsConstrainRefused s :=
    fun h => (isConstrainRefused_sentenceChecker_iff s β w).1 h hw
  have hacc : ∀ τ : G.Derivation s,
      ((sentenceChecker w).yieldAutomaton β).IsAcceptedBy τ ↔ β.yield τ = w := fun τ =>
    isAcceptedBy_sentenceChecker_iff β w τ
  refine ⟨fun t => ?_, fun t₁ t₂ τ h₁ h₂ => ?_, fun τ hτ => ?_, ?_⟩
  · obtain ⟨τ, h, ha⟩ :=
      ((sentenceChecker w).yieldAutomaton β).constrainedForget_isSome s hrefuse t
    exact ⟨τ, h, (hacc τ).1 ha⟩
  · exact ((sentenceChecker w).yieldAutomaton β).constrainedForget_injective s _ h₁ h₂
  · exact ((sentenceChecker w).yieldAutomaton β).exists_constrainedForget_eq s τ
      ((hacc τ).2 hτ)
  · obtain ⟨hP, hlive, hr, hQ, hlaw⟩ :=
      sentenceChecker_conditional_drawLaw_theory G s γ m hadm hm β w hw
    refine ⟨hlive, hr, hQ, fun τ => ?_⟩
    have hsub := (drawnChart_safe hadm false hm).2.2
    rw [hlaw, ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ← BodyAssignment.stringProb_eq_derivationMeasure_chart G s γ m hP β w]
    split_ifs with hτ
    · have : β.stringObs s w ∩ {τ} = {τ} :=
        Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ((β.mem_stringObs).2 hτ))
      rw [this, RootConditioning.derivationMeasure_singleton _ hP hsub, ENNReal.div_eq_inv_mul]
    · have : β.stringObs s w ∩ {τ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun σ hσ =>
          hτ (Set.mem_singleton_iff.mp hσ.2 ▸ (β.mem_stringObs).1 hσ.1)
      rw [this, measure_empty, mul_zero]


/-- **Recognition, surprisal and perplexity.** Let `G` be admissible with start `s` at the charge
`γ`, with bodies, and `P` its pricing at the share vector `m`. A sentence is in the language of `s`
exactly when CONSTRAIN by its yield automaton is not refused; for a sentence `w` in the language,
the probability `P_m(w)` of its parses under `P` is positive and the relative entropy of the
posterior given its parses from `P` is `−ln P_m(w)`; and for observation data whose observations are
the string observations of sentences in the language, the weighted mean of the surprisals is `−ln`
of the observed fit of the law at `m`, and its exponential is the reciprocal of the fit. -/
theorem sentenceChecker_recognition_theory [DecidableEq T] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) :
    (∀ w : List T, ¬ ((sentenceChecker w).yieldAutomaton β).IsConstrainRefused s ↔
      β.InLanguage s w) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ w : List T, β.InLanguage s w →
        0 < β.stringProb γ m s w ∧
        InformationTheory.discreteRelEntropy
            (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (β.stringObs s w))
            (G.derivationMeasure (G.chart γ m) hP s) =
          ENNReal.ofReal (-Real.log (β.stringProb γ m s w).toReal)) ∧
      ∀ (d : G.ObservationData s) (ws : Fin d.size → List T),
        (∀ i, (d.obs i).carrier = β.stringObs s (ws i)) → (∀ i, β.InLanguage s (ws i)) →
          ∑ i, d.weight i * (-Real.log (β.stringProb γ m s (ws i)).toReal) =
              -Real.log (d.observationLikelihood (G.repricedMeasure γ m s)) ∧
          Real.exp (∑ i, d.weight i * (-Real.log (β.stringProb γ m s (ws i)).toReal)) =
            (d.observationLikelihood (G.repricedMeasure γ m s))⁻¹ := by
  have hP : G.IsProperLaw (G.chart γ m) := (drawnChart_safe hadm false hm).1
  refine ⟨fun w => (not_congr (isConstrainRefused_sentenceChecker_iff s β w)).trans
    not_not, hP, fun w hw => ?_, fun d ws hobs hws => ?_⟩
  · obtain ⟨hP', -, hpos, hdiv, -⟩ := stringObs_conditioning_cost_theory G s γ m hadm hm β w hw
    exact ⟨hpos, hdiv⟩
  · have hpos : ∀ i, 0 < (β.stringProb γ m s (ws i)).toReal := fun i => by
      obtain ⟨hP', heq, hpos, -⟩ :=
        stringObs_conditioning_cost_theory G s γ m hadm hm β (ws i) (hws i)
      refine ENNReal.toReal_pos hpos.ne' ?_
      have := isProbabilityMeasure_derivationMeasure hP' (drawnChart_safe hadm false hm).2.2 s
      rw [heq]
      exact measure_ne_top _ _
    have hlik : d.observationLikelihood (G.repricedMeasure γ m s) =
        ∏ i, (β.stringProb γ m s (ws i)).toReal ^ d.weight i := by
      rw [ObservationData.observationLikelihood_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hobs i, BodyAssignment.stringProb_eq]
    have hlog : -Real.log (d.observationLikelihood (G.repricedMeasure γ m s)) =
        ∑ i, d.weight i * (-Real.log (β.stringProb γ m s (ws i)).toReal) := by
      rw [hlik, Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne',
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_rpow (hpos i)]
      ring
    have hlikpos : 0 < d.observationLikelihood (G.repricedMeasure γ m s) := by
      rw [hlik]
      exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _
    refine ⟨hlog.symm, ?_⟩
    rw [← hlog, Real.exp_neg, Real.exp_log hlikpos]

/-- **Token-length windows by a draw law.** Let `G` be admissible with start `s` at the charge `γ`,
with bodies, and `P` its pricing at the share vector `m`. When some derivation from `s` has a yield
of length in `[a, b]`, the law of `P` given that the yield length lies in `[a, b]` is the
conditional draw law of the yield automaton of the token-window checker. -/
theorem tokenWindowChecker_drawLaw_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (β : G.BodyAssignment T)
    (a b : ℕ) (hacc : ∃ τ : G.Derivation s, a ≤ (β.yield τ).length ∧ (β.yield τ).length ≤ b) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin (b + 2) → Fin (b + 2)) s)
        (fun X e => e ∈
          (LabeledCopy.rootedCopy G (fun _ => Fin (b + 2) → Fin (b + 2)) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
              fun _ => 1)
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
              (G.chart γ m))) X) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
          (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
            fun _ => 1)
          (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
            (G.chart γ m))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin (b + 2) → Fin (b + 2)) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin (b + 2) → Fin (b + 2)) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
              (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
                fun _ => 1)
              (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
                (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Fin (b + 2) → Fin (b + 2)) s
          (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
              fun _ => 1)
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin (b + 2) → Fin (b + 2)) s
          (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
              fun _ => 1)
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
              (G.chart γ m))) hr)),
      LabeledCopy.drawLaw G (fun _ => Fin (b + 2) → Fin (b + 2)) s
          (LabeledCopy.rootTable G (fun _ => Fin (b + 2) → Fin (b + 2)) s
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).startLaw s (G.chart γ m)
              fun _ => 1)
            (((tokenWindowChecker (T := T) a b).yieldAutomaton β).conditionalTable
              (G.chart γ m))) hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | a ≤ (β.yield τ).length ∧ (β.yield τ).length ≤ b} := by
  have hset : {τ : G.Derivation s | (tokenWindowChecker (T := T) a b).Accepts (β.yield τ)} =
      {τ | a ≤ (β.yield τ).length ∧ (β.yield τ).length ≤ b} :=
    Set.ext fun τ => tokenWindowChecker_accepts_iff a b (β.yield τ)
  obtain ⟨hP, hlive, hr, hQ, hlaw⟩ := yieldAutomaton_conditional_drawLaw_theory G s γ m hadm hm
    (tokenWindowChecker a b) β
    (hacc.imp fun τ h => (tokenWindowChecker_accepts_iff a b (β.yield τ)).2 h)
  exact ⟨hP, hlive, hr, hQ, hlaw.trans (by rw [hset])⟩

/-- **A viable prefix is not refused.** On a grammar with bodies, when some derivation from `s` has
a yield beginning with `u`, CONSTRAIN by the yield automaton of the prefix checker of `u` is not
refused at `s` (the fresh start of the product skeleton derives along the kept transitions), so its
constrained grammar is formed. -/
theorem not_isConstrainRefused_prefixChecker [DecidableEq T] {G : Skeleton V}
    {s : V} (β : G.BodyAssignment T) (u : List T)
    (hv : ∃ τ : G.Derivation s, u <+: β.yield τ) :
    ¬ ((prefixChecker u).yieldAutomaton β).IsConstrainRefused s :=
  not_isConstrainRefused_yieldAutomaton (prefixChecker u) β
    (hv.imp fun _ h => (prefixChecker_accepts_iff u _).2 h)

/-- **Viable prefixes and their completions.** Let `G` be admissible with start `s` at the charge
`γ`, with bodies, and `P` its pricing at the share vector `m`. CONSTRAIN by the yield automaton of
the prefix checker of `u` is refused exactly when no derivation from `s` has a yield beginning with
`u`; when one does, the law of `P` given that the yield begins with `u` is the automaton's
conditional draw law, and the conditional rows on the constrained grammar (formed under
`not_isConstrainRefused_prefixChecker`) are proper, strictly positive and subcritical, the pricing
output there at exactly one share vector at every positive charge. -/
theorem prefixChecker_completion_theory [DecidableEq T] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) (u : List T) :
    (((prefixChecker u).yieldAutomaton β).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, u <+: β.yield τ) ∧
    ∀ hv : ∃ τ : G.Derivation s, u <+: β.yield τ,
      ∃ hP : G.IsProperLaw (G.chart γ m),
      ((∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G
            (fun _ => Option (Fin (u.length + 1)) → Option (Fin (u.length + 1))) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
                Option (Fin (u.length + 1))) s
              (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              (((prefixChecker u).yieldAutomaton β).conditionalTable (G.chart γ m))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s
            (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((prefixChecker u).yieldAutomaton β).conditionalTable (G.chart γ m))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Option (Fin (u.length + 1)) →
                Option (Fin (u.length + 1))) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
                  Option (Fin (u.length + 1))) s
                (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
                (((prefixChecker u).yieldAutomaton β).conditionalTable (G.chart γ m)))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s
            (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
                Option (Fin (u.length + 1))) s
              (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              (((prefixChecker u).yieldAutomaton β).conditionalTable
                (G.chart γ m))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s
            (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
                Option (Fin (u.length + 1))) s
              (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              (((prefixChecker u).yieldAutomaton β).conditionalTable (G.chart γ m))) hr)),
        LabeledCopy.drawLaw G (fun _ => Option (Fin (u.length + 1)) →
              Option (Fin (u.length + 1))) s
            (LabeledCopy.rootTable G (fun _ => Option (Fin (u.length + 1)) →
                Option (Fin (u.length + 1))) s
              (((prefixChecker u).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              (((prefixChecker u).yieldAutomaton β).conditionalTable (G.chart γ m)))
            hr hQ =
          ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | u <+: β.yield τ}) ∧
      (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_prefixChecker β u hv)).IsProperLaw
        (((prefixChecker u).yieldAutomaton β).conditionalRows s
          (not_isConstrainRefused_prefixChecker β u hv) (G.chart γ m)) ∧
      (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_prefixChecker β u hv)).IsPositiveLaw
        (((prefixChecker u).yieldAutomaton β).conditionalRows s
          (not_isConstrainRefused_prefixChecker β u hv) (G.chart γ m)) ∧
      (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_prefixChecker β u hv)).IsSubcriticalLaw
        (((prefixChecker u).yieldAutomaton β).conditionalRows s
          (not_isConstrainRefused_prefixChecker β u hv) (G.chart γ m)) ∧
      ∀ γ' : (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_prefixChecker β u hv)).ProdFun,
        (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_prefixChecker β u hv)).IsPositiveCharge
          γ' →
        ∃! m' : (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
            (not_isConstrainRefused_prefixChecker β u hv)).ProdFun,
          (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
            (not_isConstrainRefused_prefixChecker β u hv)).IsShareVector
            m' ∧
          (((prefixChecker u).yieldAutomaton β).constrainedGrammar s
            (not_isConstrainRefused_prefixChecker β u hv)).chart γ' m' =
            ((prefixChecker u).yieldAutomaton β).conditionalRows s
              (not_isConstrainRefused_prefixChecker β u hv) (G.chart γ m) := by
  have hacc : ∀ v : List T, (prefixChecker u).Accepts v ↔ u <+: v := prefixChecker_accepts_iff u
  refine ⟨(isConstrainRefused_yieldAutomaton_iff (prefixChecker u) β s).trans
    (not_congr (exists_congr fun τ => hacc _)), fun hv => ?_⟩
  have hv' : ∃ τ : G.Derivation s, (prefixChecker u).Accepts (β.yield τ) :=
    hv.imp fun τ h => (hacc _).2 h
  have hset : {τ : G.Derivation s | (prefixChecker u).Accepts (β.yield τ)} =
      {τ | u <+: β.yield τ} := Set.ext fun τ => hacc _
  obtain ⟨hP, hlive, hr, hQ, hlaw⟩ :=
    yieldAutomaton_conditional_drawLaw_theory G s γ m hadm hm (prefixChecker u) β hv'
  obtain ⟨-, -, h1, h2, h3, h4⟩ :=
    yieldAutomaton_conditional_law_theory G s γ m hadm hm (prefixChecker u) β hv'
  exact ⟨hP, ⟨hlive, hr, hQ, hlaw.trans (by rw [hset])⟩, h1, h2, h3, h4⟩

/-- **The probability of the next token.** Let `G` be admissible with start `s` at `γ` and `P` its
pricing at the share vector `m`. The accepted sets of the yield automata of the prefix checkers of
`u` and of `u ++ [t]` are the derivations whose yield begins with `u`, resp. `u ++ [t]`; and the
probability under `P`, given that the yield begins with `u`, that it begins with `u ++ [t]` is the
ratio of the two acceptance masses (read in `[0, ∞]`). -/
theorem prefixChecker_nextToken_theory [DecidableEq T] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) (u : List T) (t : T) :
    {τ : G.Derivation s | ((prefixChecker u).yieldAutomaton β).IsAcceptedBy τ} =
        {τ | u <+: β.yield τ} ∧
    {τ : G.Derivation s | ((prefixChecker (u ++ [t])).yieldAutomaton β).IsAcceptedBy τ} =
        {τ | u ++ [t] <+: β.yield τ} ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | ((prefixChecker u).yieldAutomaton β).IsAcceptedBy τ}
          {τ | ((prefixChecker (u ++ [t])).yieldAutomaton β).IsAcceptedBy τ} =
        G.derivationMeasure (G.chart γ m) hP s
            {τ | ((prefixChecker (u ++ [t])).yieldAutomaton β).IsAcceptedBy τ} /
          G.derivationMeasure (G.chart γ m) hP s
            {τ | ((prefixChecker u).yieldAutomaton β).IsAcceptedBy τ} := by
  have hset : ∀ v : List T,
      {τ : G.Derivation s | ((prefixChecker v).yieldAutomaton β).IsAcceptedBy τ} =
        {τ | v <+: β.yield τ} := fun v => Set.ext fun τ =>
    isAcceptedBy_prefixChecker_iff β v τ
  have hP : G.IsProperLaw (G.chart γ m) := (drawnChart_safe hadm false hm).1
  have hsub : {τ : G.Derivation s | u <+: β.yield τ} ∩ {τ | u ++ [t] <+: β.yield τ} =
      {τ | u ++ [t] <+: β.yield τ} :=
    Set.inter_eq_right.2 fun τ h => (List.prefix_append u [t]).trans h
  refine ⟨hset u, hset (u ++ [t]), hP, ?_⟩
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hset, hset, hsub,
    ENNReal.div_eq_inv_mul]

/-- **The counting bridge of a sentence and the corpus E-step.** Let `G` be admissible with start
`s` at the charge `γ`, with bodies, and `P` its pricing at the share vector `m`. For a sentence `w`
in the language of `s`, at every positive charge of the constrained grammar of its yield automaton
(formed under `BodyAssignment.not_isConstrainRefused_sentenceChecker`), the expected count of every
production under the posterior over the parses of `w` is the sum of the expected uses of its copies
there (`TreeAutomaton.copyExpectedUses`); and for observation data whose observations are the string
observations of sentences in the language, the expected counts under the posterior mixture are the
weighted sum of these sentence by sentence, each at a positive charge of its own constrained
grammar. -/
theorem sentenceChecker_countingBridge_theory [DecidableEq T] (G : Skeleton V)
    {decP : DecidableEq (Σ S : V, G.Production S)} (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (β : G.BodyAssignment T) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ (w : List T) (hw : β.InLanguage s w)
        (γ' : (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
            (β.not_isConstrainRefused_sentenceChecker hw)).ProdFun),
          (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
            (β.not_isConstrainRefused_sentenceChecker hw)).IsPositiveCharge
            γ' →
          ∀ (R : V) (p : G.Production R),
            G.expectedCountsUnder
                (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
                  (β.stringObs s w)) R p =
              ((sentenceChecker w).yieldAutomaton β).copyExpectedUses s
                (β.not_isConstrainRefused_sentenceChecker hw)
                (G.chart γ m) γ' R p) ∧
      ∀ (d : G.ObservationData s) (ws : Fin d.size → List T),
        (∀ i, (d.obs i).carrier = β.stringObs s (ws i)) → ∀ hws : ∀ i, β.InLanguage s (ws i),
        ∀ γ' : ∀ i, (((sentenceChecker (ws i)).yieldAutomaton β).constrainedGrammar s
              (β.not_isConstrainRefused_sentenceChecker (hws i))).ProdFun,
          (∀ i, (((sentenceChecker (ws i)).yieldAutomaton β).constrainedGrammar s
              (β.not_isConstrainRefused_sentenceChecker (hws i))).IsPositiveCharge
              (γ' i)) →
          ∀ (R : V) (p : G.Production R),
            G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure (G.chart γ m) hP s)) R p =
              ∑ i, d.weight i *
                ((sentenceChecker (ws i)).yieldAutomaton β).copyExpectedUses s
                  (β.not_isConstrainRefused_sentenceChecker (hws i))
                  (G.chart γ m) (γ' i) R p := by
  have hP : G.IsProperLaw (G.chart γ m) := (drawnChart_safe hadm false hm).1
  have hsub : G.IsSubcriticalLaw (G.chart γ m) := (drawnChart_safe hadm false hm).2.2
  have hone : ∀ (w : List T) (hw : β.InLanguage s w)
      (γ' : (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
            (β.not_isConstrainRefused_sentenceChecker hw)).ProdFun),
          (((sentenceChecker w).yieldAutomaton β).constrainedGrammar s
            (β.not_isConstrainRefused_sentenceChecker hw)).IsPositiveCharge
            γ' →
          ∀ (R : V) (p : G.Production R),
            G.expectedCountsUnder
                (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
                  (β.stringObs s w)) R p =
              ((sentenceChecker w).yieldAutomaton β).copyExpectedUses s
                (β.not_isConstrainRefused_sentenceChecker hw)
                (G.chart γ m) γ' R p := by
    intro w hw γ' hγ' R p
    have hrefuse : ¬ ((sentenceChecker w).yieldAutomaton β).IsConstrainRefused s :=
      fun h => (isConstrainRefused_sentenceChecker_iff s β w).1 h hw
    obtain ⟨_, hb⟩ := TreeAutomaton.expectedCountsUnder_cond_isAcceptedBy G s
      ((sentenceChecker w).yieldAutomaton β) γ m hadm hm hrefuse
    rw [← setOf_isAcceptedBy_sentenceChecker_eq_stringObs β s w]
    exact hb γ' hγ' R p
  refine ⟨hP, hone, fun d ws hobs hws γ' hγ' R p => ?_⟩
  have hbase : ∫⁻ τ, DerivationLaw.derivProductionCount G p τ
      ∂G.derivationMeasure (G.chart γ m) hP s ≠ ⊤ := by
    have h := lintegral_useCount_shareLaw hadm false hm R p
    rw [shareLaw_of_isProperLaw G false γ m s hP] at h
    change ∫⁻ τ, _ ∂G.derivationMeasure (G.drawnChart false γ m) hP s ≠ ⊤
    simp_rw [VisitationNeumann.useCount_cast] at h
    rw [h]
    exact ENNReal.ofReal_ne_top
  have hfin : ∀ i, ∫⁻ τ, DerivationLaw.derivProductionCount G p τ
      ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (d.obs i).carrier ≠ ⊤ := by
    intro i
    obtain ⟨hP', heq, hpos, -⟩ :=
      stringObs_conditioning_cost_theory G s γ m hadm hm β (ws i) (hws i)
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_)
      (ne_top_of_le_ne_top hbase (setLIntegral_le_lintegral _ _))
    rw [hobs i, ← heq]
    exact hpos.ne'
  rw [expectedCountsUnder_apply, ObservationData.posteriorMix_eq, lintegral_finsetSum_measure,
    ENNReal.toReal_sum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (d.weight_pos i).le, ← expectedCountsUnder_apply, hobs i,
      hone (ws i) (hws i) (γ' i) (hγ' i) R p]
  · rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)

end TokenChecker

end PricedGrammars
