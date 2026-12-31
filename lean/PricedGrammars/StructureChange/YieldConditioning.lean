/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Classical.Probability.RejectionSampling
public import PricedGrammars.StructureChange.ConstraintProduct
public import PricedGrammars.StructureChange.WindowAtOwnOdds
public import PricedGrammars.StructureChange.YieldAutomatonInstances
public import PricedGrammars.StructureChange.YieldAutomatonProduct
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.ConditioningCost
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedRejectionLaw
import PricedGrammars.StructureChange.LabeledCopyEntry

/-!
# Conditions on the words through the yield automaton

A token checker on the ordered yield of a derivation is a constraint automaton of the grammar, its
yield automaton (`PricedGrammars.StructureChange.YieldAutomaton`). This file states, for
that automaton, what the operations on a constraint automaton give when read in the words' terms:
refusal, the conditional share vector, the conditional law as a draw law, the cost of
conditioning, composition by the product and the window on the node count. Each statement is the
general statement for a tree automaton at the yield automaton, with its accepted set rewritten to
"the checker accepts the yield" on a grammar. The sentence checker gives the string
observation of a word and its probability.

## Main results

* `TokenChecker.isConstrainRefused_yieldAutomaton_iff` — CONSTRAIN is refused
  exactly when no derivation from the start has an accepted yield;
  `TokenChecker.isConstrainRefused_sentenceChecker_iff` — for a sentence, exactly when the word is
  not in the language of the start; `TokenChecker.not_isConstrainRefused_yieldAutomaton` —
  when some yield is accepted, CONSTRAIN is not refused, so the constrained grammar (the
  restriction of the product skeleton along the kept transitions) is formed.
* `TokenChecker.sentenceChecker_stringObs_theory` — the accepted set of the sentence checker is the
  string observation, and the probability of the word is the mass of that accepted set.
* `TokenChecker.yieldAutomaton_conditional_law_theory` — on an admissible grammar at a share
  vector, when some yield is accepted: forgetting, the conditional rows divided by the mass of the
  accepted yields, the conditional rows proper, strictly positive and subcritical, and one share
  vector per positive charge pricing to them.
* `TokenChecker.yieldAutomaton_conditional_drawLaw_theory`,
  `TokenChecker.sentenceChecker_conditional_drawLaw_theory` — the conditional law given an accepted
  yield (for a sentence, given the string observation) is the draw law of the conditional table on
  the rooted labelled copy.
* `TokenChecker.yieldAutomaton_conditioning_cost_theory`,
  `TokenChecker.stringObs_conditioning_cost_theory` — the relative entropy `D` of the conditional
  law from the pricing is `−ln P(A)`, `A` the event of an accepted yield, and rejection takes
  `1/P(A) = e^D` draws in expectation (for a sentence, the surprisal of the word).
* `TokenChecker.yieldAutomaton_prod_theory`, `TokenChecker.yieldAutomaton_prod_structure_theory` —
  two checkers compose by the product of their yield automata (states the pair of
  effects) or by the yield automaton of the product checker (states the componentwise map), and a
  checker composes with any tree automaton, acceptance and refusal read in the words' terms.
* `TokenChecker.yieldAutomaton_window_theory` — the window's regular mixture at the product of the
  yield automaton with the windowed node counter enters the labelled-copy door and gives each
  derivation with an accepted yield and a node count in the window the mass of its weight over the
  window's total.

## Modeling decisions

* **The pricing.** The law of the conditioning statements is `G.chart γ m` at an admissible charge
  `γ` (the general charge) and a share vector `m`, read on the derivations from `s` as its
  derivation measure; its properness is an existential witness. The probability of a word,
  `BodyAssignment.stringProb`, is the re-priced law of the string observation; on an admissible
  grammar it is the chart's derivation measure
  (`Skeleton.BodyAssignment.stringProb_eq_derivationMeasure_chart`, in
  `PricedGrammars.Estimation.ShareEMFit`).
* **Imported facts.** That a language of token words is regular exactly when a token checker
  accepts it, and that the accepted set of the yield automaton is the set of
  derivations with an accepted yield, are in
  `PricedGrammars.StructureChange.YieldAutomaton`
  (`TokenChecker.isRegular_iff_exists_tokenChecker`,
  `TokenChecker.setOf_isAcceptedBy_yieldAutomaton`).
* **States.** The yield automaton's states are the maps `K → K`; they are nonempty (the identity),
  an instance the refusal and product statements form inside their statement, so they and the
  conditioning-cost statement ask no `Nonempty K`; the product with a tree automaton `ℬ` takes
  `ℬ`'s states nonempty; the statements that build the
  constrained grammar or the draw law keep the `Nonempty K` of the general statements.
* **Decidability.** The window statement is elaborated with classical decidability, as the
  general window statement it reads.

## Scope

Every statement here is the general tree-automaton statement read at the yield automaton; nothing
new about the constrained grammar or the draw laws is proved. The conditioning statements need an
admissible grammar, a share vector and some derivation from `s` with an accepted yield (for a
sentence, the word in the language). The window statement needs the chart to be the size tilt of
the caller's weight table, the cap `b < J` and a derivation with an accepted yield, a node count in
`[a, b]` and positive weight. Bounds on the number of reachable effects are in
`PricedGrammars.StructureChange.YieldAutomatonBounds`.

## Tags

token checker, yield automaton, regular language, conditioning, rejection, string probability
-/

@[expose] public section

namespace PricedGrammars

namespace TokenChecker

open Skeleton MeasureTheory
open scoped ENNReal

variable {T : Type*}

section Conditioning

variable {V : Type} [Fintype V] {G : Skeleton V}

/-- **Two conditions on the words compose by the product**, on a grammar: the product
of the two yield automata evaluates a derivation to the pair of the effects of its yield, the
yield automaton of the product checker to the componentwise map of that pair, and both accept
exactly the derivations whose yield both checkers accept. -/
theorem yieldAutomaton_prod_theory (G : Skeleton V) {K₁ K₂ : Type}
    [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂]
    (𝒟₁ : TokenChecker T K₁) (𝒟₂ : TokenChecker T K₂) (β : G.BodyAssignment T) :
    (∀ u : List T, (𝒟₁.prod 𝒟₂).effect u = Prod.map (𝒟₁.effect u) (𝒟₂.effect u)) ∧
    ∀ (R : V) (τ : G.Derivation R),
      ((𝒟₁.yieldAutomaton β).prod (𝒟₂.yieldAutomaton β)).evalState τ =
        some (𝒟₁.effect (β.yield τ), 𝒟₂.effect (β.yield τ)) ∧
      ((𝒟₁.prod 𝒟₂).yieldAutomaton β).evalState τ =
        some (Prod.map (𝒟₁.effect (β.yield τ)) (𝒟₂.effect (β.yield τ))) ∧
      (((𝒟₁.yieldAutomaton β).prod (𝒟₂.yieldAutomaton β)).IsAcceptedBy τ ↔
        ((𝒟₁.prod 𝒟₂).yieldAutomaton β).IsAcceptedBy τ) ∧
      (((𝒟₁.prod 𝒟₂).yieldAutomaton β).IsAcceptedBy τ ↔
        𝒟₁.Accepts (β.yield τ) ∧ 𝒟₂.Accepts (β.yield τ)) := by
  refine ⟨𝒟₁.effect_prod 𝒟₂, fun R τ => ?_⟩
  refine ⟨?_, evalState_yieldAutomaton_prod 𝒟₁ 𝒟₂ β τ, ?_, ?_⟩
  · rw [TreeAutomaton.evalState_prod, evalState_yieldAutomaton _ β,
      evalState_yieldAutomaton _ β]
    rfl
  · rw [TreeAutomaton.isAcceptedBy_prod_iff, isAcceptedBy_yieldAutomaton_prod_iff]
  · rw [isAcceptedBy_yieldAutomaton_iff_accepts _ β, prod_accepts_iff]

variable [DecidableEq V]

/-- On a grammar, CONSTRAIN by the yield automaton is refused exactly when no
derivation from `s` has a yield the checker accepts. -/
theorem isConstrainRefused_yieldAutomaton_iff {K : Type} [Fintype K] [DecidableEq K]
    (𝒟 : TokenChecker T K) (β : G.BodyAssignment T) (s : V) :
    haveI : Nonempty (K → K) := ⟨id⟩
    (𝒟.yieldAutomaton β).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ) := by
  have : Nonempty (K → K) := ⟨id⟩
  rw [TreeAutomaton.isConstrainRefused_iff]
  simp only [𝒟.isAcceptedBy_yieldAutomaton_iff_accepts β]

/-- **CONSTRAIN by a sentence** is refused exactly when the sentence is not in the language of the
start, on a grammar. -/
theorem isConstrainRefused_sentenceChecker_iff [DecidableEq T] (s : V)
    (β : G.BodyAssignment T) (w : List T) :
    ((sentenceChecker w).yieldAutomaton β).IsConstrainRefused s ↔ ¬ β.InLanguage s w := by
  rw [isConstrainRefused_yieldAutomaton_iff _ β]
  simp only [sentenceChecker_accepts_iff, BodyAssignment.InLanguage]

/-- **CONSTRAIN by the yield automaton is not refused** when some
derivation from `s` has an accepted yield (the fresh start of the product skeleton derives along
the kept transitions), so the constrained grammar is formed. -/
theorem not_isConstrainRefused_yieldAutomaton {K : Type} [Fintype K] [DecidableEq K]
    (𝒟 : TokenChecker T K) (β : G.BodyAssignment T) {s : V}
    (hacc : ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ)) :
    haveI : Nonempty (K → K) := ⟨id⟩
    ¬ (𝒟.yieldAutomaton β).IsConstrainRefused s :=
  fun h => (isConstrainRefused_yieldAutomaton_iff 𝒟 β s).1 h hacc

/-- **The sentence instance is the string observation, with its probability**: on an admissible
grammar the derivations from `s` accepted by the yield automaton of the sentence checker of `w` are
the string observation of `w`, and `P_m(w)` is the pricing's mass of that accepted set. Here `m` is
a share vector. -/
theorem sentenceChecker_stringObs_theory [DecidableEq T] (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) (w : List T) :
    {τ : G.Derivation s | ((sentenceChecker w).yieldAutomaton β).IsAcceptedBy τ} =
        β.stringObs s w ∧
      ∃ hP : G.IsProperLaw (G.chart γ m),
        β.stringProb γ m s w =
          G.derivationMeasure (G.chart γ m) hP s
            {τ | ((sentenceChecker w).yieldAutomaton β).IsAcceptedBy τ} := by
  have hset := setOf_isAcceptedBy_sentenceChecker_eq_stringObs β s w
  have hP := (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1
  refine ⟨hset, hP, ?_⟩
  rw [hset]
  exact BodyAssignment.stringProb_eq_derivationMeasure_chart G s γ m hP β w

/-- **A condition on the words and one on the structure compose by the product**: the product of the
yield automaton with any tree automaton `ℬ` accepts exactly the derivations whose yield the
checker accepts and which `ℬ` accepts, and CONSTRAIN by it is refused exactly when no derivation
from `s` has both. -/
theorem yieldAutomaton_prod_structure_theory (G : Skeleton V) (s : V)
    {K : Type} [Fintype K] [DecidableEq K] (𝒟 : TokenChecker T K) (β : G.BodyAssignment T)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (ℬ : G.TreeAutomaton Q) :
    haveI : Nonempty (K → K) := ⟨id⟩
    (∀ (R : V) (τ : G.Derivation R),
      ((𝒟.yieldAutomaton β).prod ℬ).IsAcceptedBy τ ↔
        𝒟.Accepts (β.yield τ) ∧ ℬ.IsAcceptedBy τ) ∧
    (((𝒟.yieldAutomaton β).prod ℬ).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ) ∧ ℬ.IsAcceptedBy τ) := by
  have : Nonempty (K → K) := ⟨id⟩
  refine ⟨fun R τ => ?_, ?_⟩
  · rw [TreeAutomaton.isAcceptedBy_prod_iff, isAcceptedBy_yieldAutomaton_iff_accepts _ β]
  · rw [TreeAutomaton.isConstrainRefused_prod_iff]
    simp only [isAcceptedBy_yieldAutomaton_iff_accepts _ β]

/-- **The conditional share vector of a condition on the words**: on an admissible grammar at a
share vector, when some derivation from `s` has an accepted yield, every derivation of the
constrained grammar from its start forgets to a derivation with an accepted yield whose probability,
divided by the pricing's mass of the accepted yields, is its probability under the conditional rows;
these rows are a proper, strictly positive, subcritical law of the constrained grammar, and at every
positive charge exactly one share vector prices to them. -/
theorem yieldAutomaton_conditional_law_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {K : Type} [Fintype K]
    [DecidableEq K] [Nonempty K] (𝒟 : TokenChecker T K) (β : G.BodyAssignment T)
    (hacc : ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ)) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ τ' : ((𝒟.yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).Derivation
          ((𝒟.yieldAutomaton β).constrainedStart s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)),
        ∃ τ : G.Derivation s, (𝒟.yieldAutomaton β).constrainedForget s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc) τ' = some τ ∧
          𝒟.Accepts (β.yield τ) ∧
          τ'.prob ((𝒟.yieldAutomaton β).conditionalRows s
              (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc) (G.chart γ m)) =
            τ.prob (G.chart γ m) /
              (G.derivationMeasure (G.chart γ m) hP s
                {σ | 𝒟.Accepts (β.yield σ)}).toReal) ∧
      ((𝒟.yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).IsProperLaw
          ((𝒟.yieldAutomaton β).conditionalRows s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc) (G.chart γ m)) ∧
      ((𝒟.yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).IsPositiveLaw
          ((𝒟.yieldAutomaton β).conditionalRows s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc) (G.chart γ m)) ∧
      ((𝒟.yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).IsSubcriticalLaw
          ((𝒟.yieldAutomaton β).conditionalRows s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc) (G.chart γ m)) ∧
      ∀ γ' : ((𝒟.yieldAutomaton β).constrainedGrammar s
          (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).ProdFun,
        ((𝒟.yieldAutomaton β).constrainedGrammar s
            (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).IsPositiveCharge γ' →
          ∃! m' : ((𝒟.yieldAutomaton β).constrainedGrammar s
              (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).ProdFun,
            ((𝒟.yieldAutomaton β).constrainedGrammar s
                (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).IsShareVector
              m' ∧
            ((𝒟.yieldAutomaton β).constrainedGrammar s
                (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)).chart γ' m' =
              (𝒟.yieldAutomaton β).conditionalRows s
                (not_isConstrainRefused_yieldAutomaton 𝒟 β hacc)
                (G.chart γ m) := by
  have hset := setOf_isAcceptedBy_yieldAutomaton 𝒟 β s
  have hrefuse : ¬ (𝒟.yieldAutomaton β).IsConstrainRefused s := by
    rw [isConstrainRefused_yieldAutomaton_iff 𝒟 β s, not_not]
    exact hacc
  obtain ⟨hP, -, -, hprob, hprop, hpos, hsub, huniq⟩ :=
    TreeAutomaton.conditional_law_theory (𝒟.yieldAutomaton β) s γ m hadm hm hrefuse
  obtain ⟨_, -, hsum, -⟩ :=
    TreeAutomaton.rejection_law_theory G s (𝒟.yieldAutomaton β) γ m hadm hm hrefuse
  refine ⟨hP, fun τ' => ?_, hprop, hpos, hsub, fun γ' hγ' => ?_⟩
  · obtain ⟨τ, hτ, hτacc⟩ :=
      TreeAutomaton.constrainedForget_isSome (𝒟.yieldAutomaton β) s hrefuse τ'
    refine ⟨τ, hτ, (𝒟.isAcceptedBy_yieldAutomaton_iff_accepts β τ).1 hτacc, ?_⟩
    rw [hprob τ' τ hτ, ← hsum, hset]
  · obtain ⟨h1, h2, h3⟩ := huniq γ' hγ'
    exact ⟨_, ⟨h1, h2⟩, fun m' hm' => h3 m' hm'.1 hm'.2⟩

/-- **The conditional law given an accepted yield is a draw law**: on an admissible grammar at a
share vector, when some derivation from `s` has an accepted yield, the conditional law of the
pricing given "the yield is accepted" is the draw law of the conditional table of the yield
automaton on the rooted labelled copy, started by the start law at the factor `1`, every copy the
root reaches through productions of positive weight having a nonzero tree total, its live part
formed and its named law proper. -/
theorem yieldAutomaton_conditional_drawLaw_theory (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {K : Type}
    [Fintype K] [DecidableEq K] [Nonempty K] (𝒟 : TokenChecker T K) (β : G.BodyAssignment T)
    (hacc : ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ)) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => K → K) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => K → K) s).supportMask
          (LabeledCopy.rootTable G (fun _ => K → K) s
            ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => K → K) s
          ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
          ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => K → K) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => K → K) s).supportMask
            (LabeledCopy.rootTable G (fun _ => K → K) s
              ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
              ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => K → K) s
          (LabeledCopy.rootTable G (fun _ => K → K) s
            ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => K → K) s
          (LabeledCopy.rootTable G (fun _ => K → K) s
            ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m))) hr)),
      LabeledCopy.drawLaw G (fun _ => K → K) s
          (LabeledCopy.rootTable G (fun _ => K → K) s
            ((𝒟.yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            ((𝒟.yieldAutomaton β).conditionalTable (G.chart γ m))) hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | 𝒟.Accepts (β.yield τ)} := by
  have hrefuse : ¬ (𝒟.yieldAutomaton β).IsConstrainRefused s := by
    rw [isConstrainRefused_yieldAutomaton_iff 𝒟 β s, not_not]
    exact hacc
  obtain ⟨hP, hr, hQ, hdraw, -⟩ :=
    TreeAutomaton.conditional_drawLaw_theory G s (𝒟.yieldAutomaton β) γ m hadm hm hrefuse
  rw [setOf_isAcceptedBy_yieldAutomaton 𝒟 β s] at hdraw
  exact ⟨hP, (TreeAutomaton.conditional_liveConditions G s (𝒟.yieldAutomaton β) γ m hadm hm
    hrefuse).2.1, hr, hQ, hdraw⟩

/-- **The posterior over the parses of a sentence is a draw law**: on an admissible grammar at a
share vector, for `w` in the language of `s`, the conditional law of the pricing given the string
observation of `w` is the draw law of the conditional table of the yield automaton of the sentence
checker of `w` on the rooted labelled copy, started by the start law at the factor `1`, every copy
the root reaches through productions of positive weight having a nonzero tree total. -/
theorem sentenceChecker_conditional_drawLaw_theory [DecidableEq T] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (β : G.BodyAssignment T) (w : List T) (hw : β.InLanguage s w) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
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
            (((sentenceChecker w).yieldAutomaton β).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) hr)),
      LabeledCopy.drawLaw G (fun _ => Option (Fin (w.length + 1)) →
            Option (Fin (w.length + 1))) s
          (LabeledCopy.rootTable G (fun _ => Option (Fin (w.length + 1)) →
              Option (Fin (w.length + 1))) s
            (((sentenceChecker w).yieldAutomaton β).startLaw s (G.chart γ m) fun _ => 1)
            (((sentenceChecker w).yieldAutomaton β).conditionalTable (G.chart γ m))) hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (β.stringObs s w) := by
  obtain ⟨τ, hτ⟩ := hw
  obtain ⟨hP, hlive, hr, hQ, hdraw⟩ := yieldAutomaton_conditional_drawLaw_theory G s γ m hadm hm
    (sentenceChecker w) β ⟨τ, (sentenceChecker_accepts_iff w _).2 hτ⟩
  refine ⟨hP, hlive, hr, hQ, hdraw.trans ?_⟩
  congr 1
  ext σ
  exact sentenceChecker_accepts_iff w _

/-- **The cost of a condition on the words**: on an admissible grammar at a share vector, when some
derivation from `s` has an accepted yield, the accepted set of the yield automaton is the event `A`
"the yield is accepted"; `P(A) > 0`, the relative entropy `D` of the conditional law given `A` from
the pricing is `−ln P(A)`, and the expected number of independent draws to the first accepted one is
`1/P(A) = e^D`. -/
theorem yieldAutomaton_conditioning_cost_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) {K : Type} [Fintype K]
    [DecidableEq K] (𝒟 : TokenChecker T K) (β : G.BodyAssignment T)
    (hacc : ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ)) :
    {τ : G.Derivation s | (𝒟.yieldAutomaton β).IsAcceptedBy τ} = {τ | 𝒟.Accepts (β.yield τ)} ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s {τ | 𝒟.Accepts (β.yield τ)} ∧
      InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 𝒟.Accepts (β.yield τ)})
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal
          (-Real.log (G.derivationMeasure (G.chart γ m) hP s
            {σ | 𝒟.Accepts (β.yield σ)}).toReal) ∧
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit {τ | 𝒟.Accepts (β.yield τ)} ω : ℝ≥0∞)
          + 1) ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒟.Accepts (β.yield τ)})⁻¹ ∧
      (G.derivationMeasure (G.chart γ m) hP s {τ | 𝒟.Accepts (β.yield τ)})⁻¹ =
        ENNReal.ofReal (Real.exp (InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 𝒟.Accepts (β.yield τ)})
          (G.derivationMeasure (G.chart γ m) hP s)).toReal) := by
  have : Nonempty (K → K) := ⟨id⟩
  have hset := setOf_isAcceptedBy_yieldAutomaton 𝒟 β s
  have hrefuse : ¬ (𝒟.yieldAutomaton β).IsConstrainRefused s := by
    rw [isConstrainRefused_yieldAutomaton_iff 𝒟 β s, not_not]
    exact hacc
  obtain ⟨hP, hpos, hD⟩ :=
    TreeAutomaton.discreteRelEntropy_cond_isAcceptedBy G s _ γ m hadm hm hrefuse
  obtain ⟨_, hfirst, hexp⟩ :=
    TreeAutomaton.rejection_cost_eq_exp_discreteRelEntropy G s _ γ m hadm hm hrefuse
  rw [hset] at hpos hD hfirst hexp
  exact ⟨hset, hP, hpos, hD, hfirst, hexp⟩

/-- **The surprisal of a sentence**: on an admissible grammar at a share vector `m`, for `w` in the
language of `s`, the probability `P_m(w)` of the word is the pricing's mass of the string
observation and is positive, conditioning the pricing on the string observation costs `−ln P_m(w)`
in relative entropy, and rejection takes `1/P_m(w)` draws in expectation. -/
theorem stringObs_conditioning_cost_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (β : G.BodyAssignment T)
    (w : List T) (hw : β.InLanguage s w) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      β.stringProb γ m s w = G.derivationMeasure (G.chart γ m) hP s (β.stringObs s w) ∧
      0 < β.stringProb γ m s w ∧
      InformationTheory.discreteRelEntropy
          (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s) (β.stringObs s w))
          (G.derivationMeasure (G.chart γ m) hP s) =
        ENNReal.ofReal (-Real.log (β.stringProb γ m s w).toReal) ∧
      ∫⁻ ω, ((ProbabilityTheory.RejectionSampling.firstHit (β.stringObs s w) ω : ℝ≥0∞) + 1)
          ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure (G.chart γ m) hP s) =
        (β.stringProb γ m s w)⁻¹ := by
  classical
  obtain ⟨τ, hτ⟩ := hw
  have hev : {σ : G.Derivation s | (sentenceChecker w).Accepts (β.yield σ)} =
      β.stringObs s w := Set.ext fun σ => sentenceChecker_accepts_iff w _
  obtain ⟨-, hP, hpos, hD, hfirst, -⟩ := yieldAutomaton_conditioning_cost_theory G s γ m hadm hm
    (sentenceChecker w) β ⟨τ, (sentenceChecker_accepts_iff w _).2 hτ⟩
  rw [hev] at hpos hD hfirst
  have hstr := BodyAssignment.stringProb_eq_derivationMeasure_chart G s γ m hP β w
  rw [← hstr] at hpos hD hfirst
  exact ⟨hP, hstr, hpos, hD, hfirst⟩

open scoped Classical in
/-- **A window on the node count under a condition on the words**: in the setting of the window's
regular mixture (the pricing at `(γ, m)` is the size tilt of a weight table `ω` at `x`, the node
counter capped at `J > b`), when some derivation from `s` has an accepted yield, a node count in
`[a, b]` and positive weight, the regular mixture by the product of the yield automaton with the
windowed node counter enters the labelled-copy door (every copy reached from the root through
productions of positive weight has a nonzero tree total, and the live part is formed with a finite
size total), and it is a probability law of finite expected size giving each derivation with an
accepted yield and a node count in `[a, b]` the mass of its weight over the window's total weight of
the accepted yields, and every other derivation `0`. Here `G` is admissible from `s` at the charge
`γ` and `m` is a share vector. -/
theorem yieldAutomaton_window_theory (G : Skeleton V) (s : V) {K : Type} [Fintype K]
    [DecidableEq K] [Nonempty K] (𝒟 : TokenChecker T K) (β : G.BodyAssignment T)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, 𝒟.Accepts (β.yield τ) ∧ a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω) :
    (∑ qk, ((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
        (fun qk => windowSizeFactor J a b x qk.2) qk = 1 ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s).supportMask
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m))) T) none y →
      NamedLaw.treeTotal
        (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
          (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
            (fun qk => windowSizeFactor J a b x qk.2))
          (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
            (G.chart γ m))) y ≠ 0) ∧
    ∃ hr : (LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s).IsMaskProductive
        ((LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s).supportMask
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (LabeledCopy.liveTable G (fun _ => (K → K) × Fin J) s
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m))) hr)
        (LabeledCopy.liveStart G (fun _ => (K → K) × Fin J) s
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m))) hr) ≠ ⊤) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => (K → K) × Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
              (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s
                (G.chart γ m) (fun qk => windowSizeFactor J a b x qk.2))
              (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
                (G.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => (K → K) × Fin J) s
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => (K → K) × Fin J) s
          (LabeledCopy.rootTable G (fun _ => (K → K) × Fin J) s
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).startLaw s (G.chart γ m)
              (fun qk => windowSizeFactor J a b x qk.2))
            (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).conditionalTable
              (G.chart γ m))) hr)),
      IsProbabilityMeasure
          (((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).regularMixture
            (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ) ∧
      (∀ τ : G.Derivation s,
        ((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).regularMixture
          (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ {τ} =
          if 𝒟.Accepts (β.yield τ) ∧ a ≤ DerivationLaw.nodeCount τ ∧
              DerivationLaw.nodeCount τ ≤ b then
            ENNReal.ofReal (τ.prob ω) / G.windowTableSum s ω {σ | 𝒟.Accepts (β.yield σ)} a b
          else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂((𝒟.yieldAutomaton β).prod (G.windowedNodeCounter J a b)).regularMixture
            (fun qk => windowSizeFactor J a b x qk.2)
            (G.chart γ m) s hr hQ ≠ ⊤ := by
  have hiff := 𝒟.isAcceptedBy_yieldAutomaton_iff_accepts β (R := s)
  have hW' : ∃ τ : G.Derivation s, (𝒟.yieldAutomaton β).IsAcceptedBy τ ∧
      a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω := by
    obtain ⟨τ, h1, h2⟩ := hW
    exact ⟨τ, (hiff τ).2 h1, h2⟩
  obtain ⟨hdoor, hr, hQ, hprob, hmass, hsize⟩ :=
    regularMixture_prod_windowedNodeCounter_theory G s (𝒟.yieldAutomaton β) γ m hadm hm ω x
      hchart J a b hbJ hW'
  refine ⟨hdoor, hr, hQ, hprob, fun τ => ?_, hsize⟩
  rw [hmass τ, setOf_isAcceptedBy_yieldAutomaton 𝒟 β s]
  exact if_congr (and_congr_left' (hiff τ)) rfl rfl

end Conditioning

end TokenChecker

end PricedGrammars
