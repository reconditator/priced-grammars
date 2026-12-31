/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.ProductionCoverage
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedRejectionLaw
import PricedGrammars.StructureChange.ImageLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# What is certain or impossible at every pricing

On a finite skeleton every rule of which is productive, at a charge positive on every production and
a share vector (strictly positive by definition), the pricing output gives every derivation a
positive probability. A set of derivations from a start therefore has probability zero exactly when
it is empty and probability one exactly when it holds every derivation. For the derivations accepted
by a tree automaton the two questions are answered by the skeleton alone: the probability is zero
exactly when the constraint by the automaton is refused at the start, and one exactly when the
constraint by the complement automaton is refused. The answers are the same at every positive
charge and every share vector. A production is used with probability one exactly when no derivation
from the start avoids it.

## Main definitions

* `Skeleton.TreeAutomaton.complement` — the automaton with the same steps and the complementary set
  of accepting states.

## Main results

* `Skeleton.derivationMeasure_eq_zero_iff_eq_empty`,
  `Skeleton.derivationMeasure_eq_one_iff_eq_univ` — under a proper, strictly positive, subcritical
  law, a set of derivations has probability zero exactly when it is empty, and one exactly when it
  is the set of all derivations.
* `Skeleton.TreeAutomaton.isAcceptedBy_complement_iff` — the complement automaton accepts exactly
  the derivations the automaton does not accept.
* `Skeleton.TreeAutomaton.derivationMeasure_chart_isAcceptedBy_eq_zero_iff` — on a productive
  skeleton, at a positive charge and a share vector, the accepted derivations have probability zero
  exactly when the constraint is refused.
* `Skeleton.TreeAutomaton.derivationMeasure_chart_isAcceptedBy_eq_one_iff` — under the same
  hypotheses they have probability one exactly when the constraint by the complement automaton is
  refused.
* `Skeleton.TreeAutomaton.sum_evalProb_chart_eq_zero_iff_and_eq_one_iff` — the same two equivalences
  for the sum of the evaluation probabilities over the accepting states.
* `Skeleton.derivationMeasure_chart_eq_zero_iff_and_eq_one_iff`,
  `Skeleton.TreeAutomaton.derivationMeasure_chart_isAcceptedBy_certain_impossible` — two pricings of
  one productive skeleton, at any positive charges and any share vectors, agree on which sets of
  derivations have probability zero and which have probability one; the second states it for the
  derivations accepted by an automaton.
* `Skeleton.derivationMeasure_chart_mem_uses_eq_one_iff` — under the same hypotheses a production is
  used with probability one exactly when no derivation from the start avoids it, and exactly when
  the start does not derive once the production is masked.

## Modeling decisions

* The probability is the one of the derivation measure `Skeleton.derivationMeasure` at the pricing
  output `Skeleton.chart γ m`; the statements produce the proof that the pricing output is a proper
  law, which the measure takes as an argument.
* The hypotheses are productivity of every rule, a charge positive on every production and a share
  vector. An admissible grammar satisfies the first two (`Skeleton.IsAdmissibleGrammar.productive`,
  `Skeleton.IsAdmissibleGrammar.charge_pos`); reachability from the start is not used, so the start
  is any rule.
* "Refused" is `Skeleton.TreeAutomaton.IsConstrainRefused`. The rules and the states of an automaton
  have types in `Type`, as in `Skeleton.TreeAutomaton`; the statements that name no automaton hold
  for rules in any universe.
* The complement needs no completion of the automaton: every derivation has a state
  (`Skeleton.TreeAutomaton.evalState_isSome`).
* A production avoided by a derivation is one that is not among its uses
  (`Skeleton.Derivation.uses`); the masked reading is `Skeleton.IsMaskProductive` along the kept
  family `Skeleton.avoidKept`.

## Scope

* Finite skeletons only. Countable skeletons are not treated here.
* At a closed share vector with zeros the equivalences can fail (`ZeroShareWitness.zero_share` in
  `PricedGrammars.Witness.CertainImpossibleZeroShareWitness`); which derivations keep a positive
  probability there is not treated here.

## Tags

tree automaton, constraint, complement, probability zero, probability one, share vector
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

section Law

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Impossible means empty**: under a proper, strictly positive, subcritical law a set of
derivations has probability zero exactly when it is empty. -/
theorem derivationMeasure_eq_zero_iff_eq_empty {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (hsub : G.IsSubcriticalLaw P) {s : V} (A : Set (G.Derivation s)) :
    G.derivationMeasure P hP s A = 0 ↔ A = ∅ := by
  refine ⟨fun h => Set.eq_empty_iff_forall_notMem.2 fun τ hτ => ?_, fun h => by simp [h]⟩
  have h1 := measure_mono_null (Set.singleton_subset_iff.2 hτ) h
  rw [RootConditioning.derivationMeasure_singleton G hP hsub, ENNReal.ofReal_eq_zero] at h1
  exact absurd (RootConditioning.prob_pos hpos τ) h1.not_gt

/-- **Certain means every derivation**: under a proper, strictly positive, subcritical law a set of
derivations has probability one exactly when it holds every derivation. -/
theorem derivationMeasure_eq_one_iff_eq_univ {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (hsub : G.IsSubcriticalLaw P) {s : V} (A : Set (G.Derivation s)) :
    G.derivationMeasure P hP s A = 1 ↔ A = Set.univ := by
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  rw [← prob_compl_eq_zero_iff (MeasurableSpace.measurableSet_top (s := A)),
    derivationMeasure_eq_zero_iff_eq_empty hP hpos hsub, Set.compl_empty_iff]

/-- **Two pricings agree on what is certain and on what is impossible**: on a productive skeleton,
at any two positive charges and any two share vectors, a set of derivations has probability zero
under one pricing output exactly when it has under the other, and the same for probability one. -/
theorem derivationMeasure_chart_eq_zero_iff_and_eq_one_iff (hG : G.Productive)
    {γ₁ γ₂ m₁ m₂ : G.ProdFun} (hγ₁ : G.IsPositiveCharge γ₁) (hγ₂ : G.IsPositiveCharge γ₂)
    (hm₁ : G.IsShareVector m₁) (hm₂ : G.IsShareVector m₂) {s : V} (A : Set (G.Derivation s)) :
    ∃ (h₁ : G.IsProperLaw (G.chart γ₁ m₁)) (h₂ : G.IsProperLaw (G.chart γ₂ m₂)),
      (G.derivationMeasure _ h₁ s A = 0 ↔ G.derivationMeasure _ h₂ s A = 0) ∧
        (G.derivationMeasure _ h₁ s A = 1 ↔ G.derivationMeasure _ h₂ s A = 1) := by
  obtain ⟨h₁, p₁, b₁⟩ := ChargedChartBijection.chart_mem hG hγ₁ hm₁
  obtain ⟨h₂, p₂, b₂⟩ := ChargedChartBijection.chart_mem hG hγ₂ hm₂
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [derivationMeasure_eq_zero_iff_eq_empty h₁ p₁ b₁,
      derivationMeasure_eq_zero_iff_eq_empty h₂ p₂ b₂]
  · rw [derivationMeasure_eq_one_iff_eq_univ h₁ p₁ b₁,
      derivationMeasure_eq_one_iff_eq_univ h₂ p₂ b₂]

/-- **When a production is used for certain**: on a productive skeleton, at a positive charge and a
share vector, a derivation from `s` uses the production `p` with probability one exactly when no
derivation from `s` avoids `p`, and exactly when `s` does not derive once `p` is masked. -/
theorem derivationMeasure_chart_mem_uses_eq_one_iff (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) {R : V} (p : G.Production R) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (G.derivationMeasure _ hP s {τ | ⟨R, p⟩ ∈ τ.uses} = 1 ↔
        ¬∃ τ : G.Derivation s, ⟨R, p⟩ ∉ τ.uses) ∧
      (G.derivationMeasure _ hP s {τ | ⟨R, p⟩ ∈ τ.uses} = 1 ↔
        ¬G.IsMaskProductive (G.avoidKept {⟨R, p⟩}) s) := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG hγ hm
  have h : G.derivationMeasure _ hP s {τ | ⟨R, p⟩ ∈ τ.uses} = 1 ↔
      ¬∃ τ : G.Derivation s, ⟨R, p⟩ ∉ τ.uses := by
    rw [derivationMeasure_eq_one_iff_eq_univ hP hpos hsub, Set.eq_univ_iff_forall]
    simp
  refine ⟨hP, h, h.trans (not_congr ?_)⟩
  rw [isMaskProductive_avoidKept_iff]
  simp

end Law

namespace TreeAutomaton

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type}

/-- **What is certain and what is impossible does not depend on the pricing**: on a productive
skeleton, at any two positive charges and any two share vectors, the derivations from `s` accepted
by an automaton have probability zero under both pricing outputs or under neither, and probability
one under both or under neither. -/
theorem derivationMeasure_chart_isAcceptedBy_certain_impossible [DecidableEq V]
    (𝒜 : G.TreeAutomaton Q) (hG : G.Productive)
    {γ₁ γ₂ m₁ m₂ : G.ProdFun} (hγ₁ : G.IsPositiveCharge γ₁) (hγ₂ : G.IsPositiveCharge γ₂)
    (hm₁ : G.IsShareVector m₁) (hm₂ : G.IsShareVector m₂) (s : V) :
    ∃ (h₁ : G.IsProperLaw (G.chart γ₁ m₁)) (h₂ : G.IsProperLaw (G.chart γ₂ m₂)),
      (G.derivationMeasure _ h₁ s {τ | 𝒜.IsAcceptedBy τ} = 0 ↔
        G.derivationMeasure _ h₂ s {τ | 𝒜.IsAcceptedBy τ} = 0) ∧
      (G.derivationMeasure _ h₁ s {τ | 𝒜.IsAcceptedBy τ} = 1 ↔
        G.derivationMeasure _ h₂ s {τ | 𝒜.IsAcceptedBy τ} = 1) :=
  derivationMeasure_chart_eq_zero_iff_and_eq_one_iff hG hγ₁ hγ₂ hm₁ hm₂ _

/-- **The complement automaton**: the same steps, and the states that are not accepting as its
accepting states. -/
def complement [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q) : G.TreeAutomaton Q where
  step := 𝒜.step
  accepting := 𝒜.acceptingᶜ

variable [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

theorem evalState_complement {R : V} (τ : G.Derivation R) :
    𝒜.complement.evalState τ = 𝒜.evalState τ := by
  induction τ with
  | node p ch ih =>
    simp only [evalState, ih]
    rfl

/-- **The complement automaton accepts exactly the derivations the automaton does not.** -/
theorem isAcceptedBy_complement_iff {R : V} (τ : G.Derivation R) :
    𝒜.complement.IsAcceptedBy τ ↔ ¬𝒜.IsAcceptedBy τ := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (𝒜.evalState_isSome τ)
  simp only [IsAcceptedBy, evalState_complement, hq]
  simp [complement]

variable [DecidableEq V] [Nonempty Q]

theorem isConstrainRefused_complement_iff (s : V) :
    𝒜.complement.IsConstrainRefused s ↔ ∀ τ : G.Derivation s, 𝒜.IsAcceptedBy τ := by
  rw [isConstrainRefused_iff]
  simp [isAcceptedBy_complement_iff]

/-- **When acceptance is impossible**: on a productive skeleton, at a positive charge and a share
vector, a derivation from `s` is accepted with probability zero exactly when the constraint by the
automaton is refused at `s`. -/
theorem derivationMeasure_chart_isAcceptedBy_eq_zero_iff (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      G.derivationMeasure _ hP s {τ | 𝒜.IsAcceptedBy τ} = 0 ↔ 𝒜.IsConstrainRefused s := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG hγ hm
  refine ⟨hP, ?_⟩
  rw [derivationMeasure_eq_zero_iff_eq_empty hP hpos hsub, isConstrainRefused_iff,
    Set.eq_empty_iff_forall_notMem]
  simp

/-- **When acceptance is certain**: on a productive skeleton, at a positive charge and a share
vector, a derivation from `s` is accepted with probability one exactly when the constraint by the
complement automaton is refused at `s`. -/
theorem derivationMeasure_chart_isAcceptedBy_eq_one_iff (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      G.derivationMeasure _ hP s {τ | 𝒜.IsAcceptedBy τ} = 1 ↔
        𝒜.complement.IsConstrainRefused s := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG hγ hm
  refine ⟨hP, ?_⟩
  rw [derivationMeasure_eq_one_iff_eq_univ hP hpos hsub, isConstrainRefused_complement_iff,
    Set.eq_univ_iff_forall]
  rfl

/-- **The two answers read on the evaluation probabilities**: on a productive skeleton, at a
positive charge and a share vector, the evaluation probabilities at `s` sum over the accepting
states to zero exactly when the constraint is refused at `s`, and to one exactly when the constraint
by the complement automaton is. -/
theorem sum_evalProb_chart_eq_zero_iff_and_eq_one_iff (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (s : V) :
    (∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q = 0 ↔ 𝒜.IsConstrainRefused s) ∧
      (∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q = 1 ↔
        𝒜.complement.IsConstrainRefused s) := by
  obtain ⟨hP, h0⟩ := 𝒜.derivationMeasure_chart_isAcceptedBy_eq_zero_iff hG hγ hm s
  obtain ⟨_, h1⟩ := 𝒜.derivationMeasure_chart_isAcceptedBy_eq_one_iff hG hγ hm s
  have hsub := (ChargedChartBijection.chart_mem hG hγ hm).2.2
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  have h : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q =
      (G.derivationMeasure _ hP s {τ | 𝒜.IsAcceptedBy τ}).toReal := by
    rw [derivationMeasure_isAcceptedBy, ENNReal.toReal_sum fun q _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun q _ => 𝒜.evalProb_eq_derivationMeasure hP hsub s q
  rw [h, ← h0, ← h1, ENNReal.toReal_eq_zero_iff, ENNReal.toReal_eq_one_iff]
  exact ⟨or_iff_left (measure_ne_top _ _), Iff.rfl⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
