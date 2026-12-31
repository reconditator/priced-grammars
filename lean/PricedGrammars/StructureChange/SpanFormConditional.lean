/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.PairLabelSynchronizer
public import PricedGrammars.StructureChange.UniqueRunDrawLaw
public import PricedGrammars.StructureChange.YieldConditioning
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.UniqueRunConditional

/-!
# The span form draws the event of the checker

The pair-label kept set of a token checker `𝒟` on a grammar with bodies (a kept set of the state
synchroniser by the pairs `K × K`) has unique runs, and a derivation from `s` has a run from a
start copy `(start, f)`, `f` accepting, exactly when the checker accepts its yield. So the span
grammars at the accepting start copies draw the event the yield automaton accepts, with one
derivation set through forgetting. At a sentence `w`, the span form is productive exactly when
`w` is in the language, and then the conditional law of the pricing given the parses of `w` is the
named law of the carried pricing, read on `G` by forgetting, and the draw law of the completed
kept-label table on the rooted labelled copy. With marks, the marked span form keeps runs unique.

## Main definitions

* `TokenChecker.SpanState` — the states of the span form of a sentence: pairs of positions.

## Main results

* `Skeleton.TreeAutomaton.setOf_constrainedForget_eq` — on `G`, for a nonempty
  state type, the image of forgetting the states of the constrained grammar is the accepted set.
* `TokenChecker.pairLabelMask_runs_theory` — on `G`: unique runs of the pair-label
  kept set from every pair; a run from some accepting start copy exactly on the accepted yields,
  at one accepting state with one run; at most `|K|²` copies of each rule from every start copy
  from which the start derives.
* `TokenChecker.pairLabelMask_event_theory` — on `G`, `K` nonempty: the event of the span grammars
  is the accepted set of the yield automaton; the span grammars and the constrained grammar of the
  yield automaton have one derivation set through forgetting; the two events have one conditional
  law under every measure.
* `TokenChecker.spanForm_isMaskProductive` — on `G`, for `w` in the language of `s`: the
  start copy `(s, (0, |w|))` of the span form derives.
* `TokenChecker.spanForm_sentence_theory` — `G` admissible at `γ`, `m` a share vector, `w` a
  sentence: at most `(|w| + 1)²` copies of each rule; productive iff `w` is in the language; for
  `w` in the language, at the span grammar formed under `spanForm_isMaskProductive`, the mass
  `P(τ)/P(O_w)` of a derivation forgetting to the parse `τ`, the posterior as the draw
  law on the rooted labelled copy, and one derivation set with the constrained grammar of the
  sentence automaton.
* `TokenChecker.markedSpanForm_theory` — on `G`, with marks: unique runs, a run from `(0, |w|)`
  exactly on the parses respecting the marks, at most `(|w| + 1)²` copies of each rule when the
  start copy derives.

## Modeling decisions

* The span grammars are `Synchronizer.atStart` of the state synchroniser by `K × K` at the
  pair-label kept set; forgetting is `Synchronizer.forget` at the start copy.
* "One derivation set through forgetting" is the equality of the images of the two forgettings on
  the derivations of `G` from `s`; "one law" is the equality of the conditional measures.
* The draw law at a sentence is the draw law `LabeledCopy.drawLaw` of
  `Synchronizer.keptLabelRootTable` at the point start law of the start copy `(0, |w|)`.

## Scope

* `TokenChecker.spanForm_sentence_theory` needs an admissible `G` and a share vector, and its
  posterior clauses are stated only for `w` in the language.
* Results stated over the event of a checker are not restated for the span grammars; only the
  equality of the events and of their conditional laws is proved.

## Tags

token checker, span form, pair label, sentence, posterior, labelled-copy door, CKY item
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The image of forgetting the states is the accepted set**: on `G`, the
derivations of `G` from `s` onto which some derivation of the constrained grammar, at some proof
that the constraint is formed, forgets are the derivations the automaton accepts. -/
theorem setOf_constrainedForget_eq (s : V) :
    {τ : G.Derivation s | ∃ hs t, 𝒜.constrainedForget s hs t = some τ} =
      {τ | 𝒜.IsAcceptedBy τ} := by
  ext τ
  constructor
  · rintro ⟨hs, t, ht⟩
    obtain ⟨τ', hτ', hacc⟩ := 𝒜.constrainedForget_isSome s hs t
    rw [ht, Option.some_inj] at hτ'
    rw [← hτ'] at hacc
    exact hacc
  · intro h
    obtain ⟨t, ht⟩ := 𝒜.exists_constrainedForget_eq s τ h
    exact ⟨_, t, ht⟩

end TreeAutomaton

end Skeleton

namespace TokenChecker

open Skeleton

variable {T : Type*} {K : Type} (𝒟 : TokenChecker T K)

section PairLabel

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} [Fintype K] [DecidableEq K]
  (β : G.BodyAssignment T)

/-- **The pair-label kept set: unique runs, acceptance, size.** On `G` with bodies, for a token
checker `𝒟` with states `K`: every derivation has at most one run of the pair-label kept set from
every pair; a derivation from `s` has a run from some start copy `(start, f)`, `f` accepting,
exactly when `𝒟` accepts its yield, and the pairs `(f, run)` with `f` accepting form a subsingleton;
the synchronised grammar has at most `|K|²` copies of each rule, from every start copy from which
the start derives. -/
theorem pairLabelMask_runs_theory (s : V) :
    (∀ (R : V) (τ : G.Derivation R) (kq : K × K),
      Subsingleton ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) R τ kq)) ∧
    (∀ τ : G.Derivation s,
      ((∃ f ∈ 𝒟.accepting,
          Nonempty ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f))) ↔
        𝒟.Accepts (β.yield τ)) ∧
      Subsingleton (Σ f : {f // f ∈ 𝒟.accepting},
        (G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f.1))) ∧
    ∀ (x₀ : Σ _ : V, K × K)
      (hs : (G.stateSynchronizer (K × K)).graph.IsMaskProductive (𝒟.pairLabelMask β) x₀) (R : V),
      Nat.card {y : {x // x ∈ (G.stateSynchronizer (K × K)).graph.keptReachSet
          (𝒟.pairLabelMask β) x₀ hs} // y.1.1 = R} ≤
        Fintype.card K ^ 2 := by
  refine ⟨𝒟.run_pairLabelMask_subsingleton β, fun τ => ⟨?_,
    (𝒟.run_pairLabelMask_start_theory β τ).2⟩, fun x₀ hs R => ?_⟩
  · refine Iff.trans ?_ (𝒟.run_pairLabelMask_start_theory β τ).1
    exact ⟨fun ⟨f, hf, ⟨r⟩⟩ => ⟨⟨⟨f, hf⟩, r⟩⟩, fun ⟨⟨f, r⟩⟩ => ⟨f.1, f.2, ⟨r⟩⟩⟩
  · refine ((G.stateSynchronizer (K × K)).card_copies_le (𝒟.pairLabelMask β) x₀
      hs R).trans ?_
    rw [Fintype.card_prod, sq]

/-- **The event a span grammar draws is the checker's.** On `G` with bodies, for a
token checker `𝒟`: the derivations from `s` with a run of the pair-label kept set from some start
copy `(start, f)`, `f` accepting, are those the yield automaton accepts; the images of forgetting
at these start copies, together, are the image of forgetting the states of the constrained grammar
of the yield automaton; and the two events have one conditional law under every measure. -/
theorem pairLabelMask_event_theory [Nonempty K] (s : V) :
    {τ : G.Derivation s | ∃ f ∈ 𝒟.accepting,
        Nonempty ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f))} =
      {τ | (𝒟.yieldAutomaton β).IsAcceptedBy τ} ∧
    {τ : G.Derivation s | ∃ f ∈ 𝒟.accepting,
        ∃ hs : (G.stateSynchronizer (K × K)).graph.IsMaskProductive
          (𝒟.pairLabelMask β) ⟨s, (𝒟.start, f)⟩, ∃ t,
        (G.stateSynchronizer (K × K)).forget (𝒟.pairLabelMask β) hs
          ((G.stateSynchronizer (K × K)).graph.keptStart (𝒟.pairLabelMask β) ⟨s, (𝒟.start, f)⟩
            hs).2 t = some τ} =
      {τ | ∃ hs t, (𝒟.yieldAutomaton β).constrainedForget s hs t = some τ} ∧
    ∀ μ : Measure (G.Derivation s),
      ProbabilityTheory.cond μ {τ | ∃ f ∈ 𝒟.accepting,
          Nonempty ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f))} =
        ProbabilityTheory.cond μ {τ | (𝒟.yieldAutomaton β).IsAcceptedBy τ} := by
  have h1 : {τ : G.Derivation s | ∃ f ∈ 𝒟.accepting,
        Nonempty ((G.stateSynchronizer (K × K)).Run (𝒟.pairLabelMask β) s τ (𝒟.start, f))} =
      {τ | (𝒟.yieldAutomaton β).IsAcceptedBy τ} := Set.ext fun τ =>
    (((𝒟.pairLabelMask_runs_theory β s).2.1 τ).1).trans
      (𝒟.isAcceptedBy_yieldAutomaton_iff_accepts β τ).symm
  refine ⟨h1, ?_, fun μ => by rw [h1]⟩
  rw [(𝒟.yieldAutomaton β).setOf_constrainedForget_eq s, ← h1]
  ext τ
  refine exists_congr fun f => and_congr_right fun _ => ?_
  have key := fun hr => congrArg (τ ∈ ·)
    ((G.stateSynchronizer (K × K)).setOf_forget_eq (𝒟.pairLabelMask β) ⟨s, (𝒟.start, f)⟩ hr)
  simp only [Set.mem_ofPred_eq, eq_iff_iff] at key ⊢
  exact ⟨fun ⟨hr, ht⟩ => (key hr).1 ht, fun h =>
    ⟨((G.stateSynchronizer (K × K)).isMaskProductive_iff_exists (𝒟.pairLabelMask β)
      ⟨s, (𝒟.start, f)⟩).2 ⟨τ, h⟩, (key _).2 h⟩⟩

end PairLabel

section Span

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} [DecidableEq T]
  (β : G.BodyAssignment T) (w : List T)

/-- **The states of the span form** of a sentence `w`: pairs of positions `0, …, |w|` of the
sentence checker, each possibly the dead state. -/
abbrev SpanState : Type := Option (Fin (w.length + 1)) × Option (Fin (w.length + 1))

variable {β w} in
/-- **The start copy of the span form derives**: on `G` with bodies, the copy `(s, (0, |w|))` of the
span form of a sentence `w` derives when `w` is in the language of `s`. -/
theorem spanForm_isMaskProductive {s : V} (hw : β.InLanguage s w) :
    (G.stateSynchronizer _).graph.IsMaskProductive (spanForm β w)
      ⟨s, (some 0, some (Fin.last _))⟩ :=
  (((G.stateSynchronizer _).isMaskProductive_iff_exists (spanForm β w)
      ⟨s, (some 0, some (Fin.last _))⟩).trans
        (exists_congr fun τ => run_spanForm_start_nonempty_iff β w τ)).2 hw

/-- **The span form of a sentence.** Let `G` be admissible with start `s` at the charge `γ`, with
bodies, `m` a share vector, `P` the pricing at `(γ, m)` and `w` a sentence of `n` tokens. The span
grammar (the span form at the start copy `(s, (0, n))`) has at most `(n + 1)²` copies of each
rule; its start copy is productive exactly when `w` is in the language of `s`; and then, the span
grammar formed at the proof `spanForm_isMaskProductive` that its start derives, every derivation
of it forgets to a
parse `τ` of `w`, with mass `P(τ)/P(O_w)` under the named law of the
carried pricing; every copy the root reaches through productions of positive weight of the
completed kept-label table on the rooted labelled copy has a nonzero tree total, and its draw law
is the posterior over the parses; and the span grammar and the constrained grammar of the sentence
automaton, formed at the proof (from `isConstrainRefused_sentenceChecker_iff`) that `w` in the
language leaves the constraint unrefused, have one derivation set through forgetting. -/
theorem spanForm_sentence_theory (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) :
    (∀ (hs : (G.stateSynchronizer _).graph.IsMaskProductive (spanForm β w)
        ⟨s, (some 0, some (Fin.last _))⟩) (R : V),
      Nat.card {y : {x // x ∈ (G.stateSynchronizer _).graph.keptReachSet
          (spanForm β w) ⟨s, (some 0, some (Fin.last _))⟩ hs} //
          y.1.1 = R} ≤ (w.length + 1) ^ 2) ∧
    ((G.stateSynchronizer _).graph.IsMaskProductive (spanForm β w)
        ⟨s, (some 0, some (Fin.last _))⟩ ↔ β.InLanguage s w) ∧
    (∀ hw : β.InLanguage s w,
      ∃ hP : G.IsProperLaw (G.chart γ m),
        (∀ (t : ((G.stateSynchronizer _).atStart (spanForm β w)
              ⟨s, (some 0, some (Fin.last _))⟩
              (spanForm_isMaskProductive hw)).Derivation
            ((G.stateSynchronizer _).graph.keptStart (spanForm β w)
              ⟨s, (some 0, some (Fin.last _))⟩
              (spanForm_isMaskProductive hw)))
            (τ : G.Derivation s),
          (G.stateSynchronizer _).forget (spanForm β w)
              (spanForm_isMaskProductive hw)
              ((G.stateSynchronizer _).graph.keptStart (spanForm β w)
                ⟨s, (some 0, some (Fin.last _))⟩ (spanForm_isMaskProductive hw)).2 t =
                some τ →
            β.yield τ = w ∧
            t.prob (((G.stateSynchronizer _).atStart (spanForm β w)
                ⟨s, (some 0, some (Fin.last _))⟩
                (spanForm_isMaskProductive hw)).namedRows
                  ((G.stateSynchronizer _).carry (spanForm β w)
                    ⟨s, (some 0, some (Fin.last _))⟩
                    (spanForm_isMaskProductive hw) (G.chart γ m))) =
              τ.prob (G.chart γ m) /
                (G.derivationMeasure (G.chart γ m) hP s (β.stringObs s w)).toReal) ∧
        ((∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => SpanState w) s)
            (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => SpanState w) s).supportMask
              ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
                (some 0, some (Fin.last _)) (G.chart γ m)) T) none y →
          NamedLaw.treeTotal ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
            (some 0, some (Fin.last _)) (G.chart γ m)) y ≠ 0) ∧
        ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => SpanState w) s).IsMaskProductive
              ((LabeledCopy.rootedCopy G (fun _ => SpanState w) s).supportMask
                ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
                  (some 0, some (Fin.last _)) (G.chart γ m))) none)
          (hQ : (LabeledCopy.livePart G (fun _ => SpanState w) s
              ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
                (some 0, some (Fin.last _)) (G.chart γ m)) hr).IsProperLaw
            (LabeledCopy.liveRows G (fun _ => SpanState w) s
              ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
                (some 0, some (Fin.last _)) (G.chart γ m)) hr)),
          LabeledCopy.drawLaw G (fun _ => SpanState w) s
              ((G.stateSynchronizer _).keptLabelRootTable (spanForm β w) s
                (some 0, some (Fin.last _)) (G.chart γ m)) hr hQ =
            ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
              (β.stringObs s w)) ∧
        {τ : G.Derivation s | ∃ t, (G.stateSynchronizer _).forget (spanForm β w)
            (spanForm_isMaskProductive hw)
            ((G.stateSynchronizer _).graph.keptStart (spanForm β w)
              ⟨s, (some 0, some (Fin.last _))⟩ (spanForm_isMaskProductive hw)).2 t =
                some τ} =
          {τ | ∃ t, ((sentenceChecker w).yieldAutomaton β).constrainedForget s
            (fun h => (isConstrainRefused_sentenceChecker_iff s β w).1 h hw) t =
              some τ}) := by
  have hEeq : {τ : G.Derivation s | Nonempty ((G.stateSynchronizer (SpanState w)).Run
      (spanForm β w) s τ (some 0, some (Fin.last _)))} = β.stringObs s w := Set.ext fun τ =>
    (run_spanForm_start_nonempty_iff β w τ).trans (β.mem_stringObs).symm
  have href : (G.stateSynchronizer (SpanState w)).graph.IsMaskProductive (spanForm β w)
      ⟨s, (some 0, some (Fin.last _))⟩ ↔ β.InLanguage s w :=
    ((G.stateSynchronizer (SpanState w)).isMaskProductive_iff_exists (spanForm β w)
      ⟨s, (some 0, some (Fin.last _))⟩).trans
        (exists_congr fun τ => run_spanForm_start_nonempty_iff β w τ)
  refine ⟨fun hs => card_copies_le_sq_of_subset_spanForm β w (fun _ => subset_rfl)
    ⟨0, Fin.last _, rfl, Fin.zero_le _⟩ hs, href, fun hw => ?_⟩
  have hr := spanForm_isMaskProductive hw
  have huniq := fun τ : G.Derivation s => run_spanForm_subsingleton β w s τ
    (some 0, some (Fin.last _))
  obtain ⟨hP, -, hmass, -⟩ := (G.stateSynchronizer (SpanState w)).uniqueRun_conditional_theory
    (spanForm β w) (d := Classical.decEq _) s γ m hadm hm _ hr huniq
  obtain ⟨hlive, -, hP', hr', hQ, hdraw⟩ :=
    (G.stateSynchronizer (SpanState w)).uniqueRun_drawLaw_theory (spanForm β w) s γ m hadm hm _ hr
      huniq
  refine ⟨hP, fun t τ ht => ⟨(run_spanForm_start_nonempty_iff β w τ).1
      ((G.stateSynchronizer (SpanState w)).nonempty_run_of_forget_eq_some (spanForm β w) hr _
        t ht), by rw [← hEeq]; exact hmass t τ ht⟩, ⟨hlive, hr', hQ, by rw [hdraw, hEeq]⟩, ?_⟩
  refine ((G.stateSynchronizer (SpanState w)).setOf_forget_eq (spanForm β w)
    ⟨s, (some 0, some (Fin.last _))⟩ hr).trans ?_
  refine hEeq.trans ?_
  refine (setOf_isAcceptedBy_sentenceChecker_eq_stringObs β s w).symm.trans
    ((((sentenceChecker w).yieldAutomaton β).setOf_constrainedForget_eq s).symm.trans ?_)
  exact Set.ext fun τ => ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨_, t, ht⟩⟩

/-- **Marked constituents keep runs unique.** On `G` with bodies, for a sentence `w` of `n` tokens
and marks: the marked span form has at most one run on every derivation from every pair; a
derivation from `s` has a run from `(0, n)` exactly when it is a parse of `w` respecting the marks;
and, when the start copy `(s, (0, n))` derives, the synchronised grammar there has at most
`(n + 1)²` copies of each rule. -/
theorem markedSpanForm_theory (s : V) (marks : Finset (ℕ × ℕ)) :
    (∀ (R : V) (τ : G.Derivation R) (kq : SpanState w),
      Subsingleton ((G.stateSynchronizer _).Run (markedSpanForm β w marks) R τ kq)) ∧
    (∀ τ : G.Derivation s,
      Nonempty ((G.stateSynchronizer _).Run (markedSpanForm β w marks) s τ
          (some 0, some (Fin.last _))) ↔
        β.yield τ = w ∧ RespectsMarks β marks τ) ∧
    ∀ (hs : (G.stateSynchronizer _).graph.IsMaskProductive (markedSpanForm β w marks)
        ⟨s, (some 0, some (Fin.last _))⟩) (R : V),
      Nat.card {y : {x // x ∈ (G.stateSynchronizer _).graph.keptReachSet
          (markedSpanForm β w marks)
            ⟨s, (some 0, some (Fin.last _))⟩ hs} // y.1.1 = R} ≤ (w.length + 1) ^ 2 :=
  ⟨run_markedSpanForm_subsingleton β w marks,
    fun τ => run_markedSpanForm_nonempty_iff β w marks τ,
    fun hs => card_copies_le_sq_of_subset_spanForm β w (markedSpanForm_subset β w marks)
      ⟨0, Fin.last _, rfl, Fin.zero_le _⟩ hs⟩

end Span

end TokenChecker

end PricedGrammars
