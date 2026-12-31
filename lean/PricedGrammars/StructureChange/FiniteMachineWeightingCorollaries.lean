/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Pricing.ChargedChartBijection
public import PricedGrammars.StructureChange.FiniteMachineWeightingInstances
public import PricedGrammars.StructureChange.WindowAtOwnOdds
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.CoverageConditioning
import PricedGrammars.StructureChange.FiniteMachineWeightingImage
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.QuotaLaw
import PricedGrammars.StructureChange.RegularMixtureTheory
import PricedGrammars.StructureChange.TreeAutomatonEvaluation
import PricedGrammars.Sweep.Laps.ForcedDrawLaw
import PricedGrammars.Sweep.Laps.LapsSubcritical
import PricedGrammars.Sweep.Ramp.StageDrawLaw

/-!
# The draw laws of a grammar as images of finite-machine weightings

Let `G` be admissible with start `s` at a charge `γ`, `m` a share vector and `P = G.chart γ m` the
pricing output. Each draw law below is the draw law of the named-law table of a finite-machine
weighting (`Skeleton.FiniteMachineWeighting.image_theory`): the named law of the product table
`P·w`, completed at the root by the start law `α(q)·Z_q(s)/Z`. For a constraint automaton the named
law of the transition-masked table is the automaton's conditional table
(`Skeleton.TreeAutomaton.namedRows_maskedTable`), so the weighting's table is the table on which
the conditional law, the stage law, the quota law, the regular mixture and the window law are built,
and the identification is the existing theorem about that law read through this equality; for a
decorated skeleton and for the reach label the product table already has total one at every copy,
so it is its own named law; for a replicating annotation and for the size tilt the draw law is
identified through its masses `P(τ)·W(τ)/Z`.

## Main results

* `PricedGrammars.StructureChange.AutomatonDrawLaws`'s
  `Skeleton.TreeAutomaton.namedRows_maskedTable` — on a grammar, for `P` proper
  and subcritical and a nonempty state type, the named law of the transition-masked table is the
  conditional table.
* `Skeleton.FiniteMachineWeighting.ofAutomaton_conditional_theory` — the `0/1` weighting of a
  constraint automaton: `Z = P(A)`, `Z = 0` iff refused, and when not refused the start law is the
  automaton's start law at the factor `1` and the draw law is the law of `P` given acceptance.
* `Skeleton.FiniteMachineWeighting.coverage_theory`,
  `Skeleton.FiniteMachineWeighting.coverageOf_theory` — the coverage automaton of a rule (of a set
  of rules that some derivation from `s` uses together): `Z` is the probability that the rule
  occurs (that every rule of the set does) and the draw law is the law of `P` given that event.
* `Skeleton.FiniteMachineWeighting.nodeCounter_theory` — the node counter of cap `J ≥ 1`, every
  class accepting: `W ≡ 1`, `Z = 1`, and the draw law is the law of `P`.
* `Skeleton.FiniteMachineWeighting.nodeCounterAt_theory` — the node counter at a class factor
  `f > 0`: `W(τ) = f(min(|τ|, J))`, the total, the start law, and the draw law is the law with class
  factor `f` on the truncated size.
* `Skeleton.FiniteMachineWeighting.quota_theory` — the node counter at the quota factor: `Z = 1`,
  the draw law is the law with the quota factor, and it puts mass `q_i` on the class `i + 1`.
* `Skeleton.FiniteMachineWeighting.mixture_theory` — an unrefused automaton at a factor `w`
  positive on its accepting states: the total, the start law and the masses of the regular mixture.
* `Skeleton.FiniteMachineWeighting.window_theory` — at `P` the size tilt of a table `ω` at `x`, the
  window counter at the factor `x^{-k}` on the window: the draw law gives `τ` in the window the
  mass `ω(τ)` over the window's total and every other derivation `0`.
* `Skeleton.FiniteMachineWeighting.forced_theory` — a decorated skeleton: the product table is its
  rows, `P(τ)·W(τ)` the start law against the decoration masses, `Z = 1`, the labels alone have
  run weight one, and the draw law is the forced law.
* `Skeleton.FiniteMachineWeighting.reach_theory` — the reach label: `Z = 1` and the draw law is the
  reach-label law.
* `Skeleton.FiniteMachineWeighting.annotation_theory` — a replicating annotation with a start law
  summing to one: the replica product table, `W ≡ 1`, `Z = 1`, and the draw law is the law of `P`.
* `Skeleton.FiniteMachineWeighting.sizeTilt_theory` — one state of weight `0 < x` below the radius
  of convergence: `W(τ) = x^{|τ|}`, `Z` the size transform at `x`, and the draw law is the law of
  the size-tilt rows at `x`.

## Modeling decisions

* Every statement is at the pricing output `G.chart γ m` of an admissible grammar and a share
  vector (the general charge), which supplies the positivity, properness and subcriticality
  that the draw-law theorems used here read. A factor that may be negative (`w`, the quota
  factor, the window factor) enters the start weight through `Real.toNNReal`; on the states the
  start law reads it is nonnegative, so this changes nothing there.
* The draw laws are those of `LabeledCopy.drawLaw` at the named-law table of the weighting; the
  identifications rewrite that table into the table the identified law is defined from (the start
  law and the conditional table, the rows of the decorated skeleton, the reach table) and read the
  theorem about that law. Nothing here forms, installs or changes a law.
* Beside the formed live part, each statement that asserts a draw law states that every copy the
  root reaches through productions of positive weight of the table has a nonzero tree total
  (`CountFlow.UsedReaches` along the table's support), so the live part drops no reached copy.

## Scope

Each theorem is about one weighting of the list above and reads the hypotheses of the draw-law
theorem it rests on (a refusal condition, the window below the cap, `x` below the radius
of convergence). The coverage of a set of rules assumes some derivation from `s` uses every rule
of the set. No statement is made at a production function other than a pricing output.

## Tags

finite-machine weighting, draw law, conditional law, regular mixture, forced law, reach label,
size tilt, node counter
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open ReplicatingDuplication ReplicatingAnnotation

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

end TreeAutomaton

namespace FiniteMachineWeighting

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A formed live part of a weighting's table drops no reached copy.** For a nonnegative
production function `P`: when the live part of the named-law table of a weighting at `P`, completed
at the root by its start law, is formed, every copy the root reaches through productions of positive
weight of that table has a nonzero tree total. -/
private theorem treeTotal_ne_zero_of_usedReaches {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {G : Skeleton V} (M : G.FiniteMachineWeighting Q) {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) {s : V}
    (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none) :
    ∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) y ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ := LabeledCopy.exists_pos_of_isMaskProductive G (fun _ => Q) s _ hr
  have ha₀' : 0 < M.startLaw P s a₀ := ha₀
  have hμ := M.productTable_nonneg hP
  have hω₀ := NamedLaw.namedRows_nonneg hμ
  have hπ0 := M.startLaw_nonneg P s
  have hone : ∀ x : Σ _ : V, Q,
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ 0 ∧
        NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ ⊤ →
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q)
        ((replicateGraph G fun _ => Q).namedRows (M.productTable P)) x = 1 :=
    fun x hx => treeTotal_namedRows_eq_one hμ hx.1 hx.2
  have hIs : ∀ a, 0 < M.startLaw P s a →
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, a⟩ ≠ 0 ∧
        NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) ⟨s, a⟩ ≠ ⊤ :=
    fun a ha => ⟨(M.pos_of_startLaw_pos ha).2.1, (M.pos_of_startLaw_pos ha).2.2.1⟩
  intro y hy
  rcases LabeledCopy.reach_rootTable_mem G (fun _ => Q) s (M.startLaw P s)
    {x | NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ 0 ∧
      NamedLaw.treeTotal (G := replicateGraph G fun _ => Q) (M.productTable P) x ≠ ⊤}
    hIs (fun _ _ _ he _ hm => NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos hμ he hm)
    hy with rfl | ⟨z, hz, rfl⟩
  · rw [LabeledCopy.treeTotal_root G (fun _ => Q) s (M.startLaw P s)
      (LabeledCopy.isWeightTableOn_rootTable G (fun _ => Q) s _ hω₀ hπ0)]
    refine fun h0 => absurd ((Finset.sum_eq_zero_iff.1 h0) a₀ (Finset.mem_univ a₀)) ?_
    rw [LabeledCopy.treeTotal_rootTable_some G (fun _ => Q) s _ hω₀, hone _ (hIs a₀ ha₀'),
      mul_one]
    exact (ENNReal.ofReal_pos.2 ha₀').ne'
  · change NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
      ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) (some z) ≠ 0
    rw [LabeledCopy.treeTotal_rootTable_some G (fun _ => Q) s _ hω₀, hone z hz]
    exact one_ne_zero

/-- A statement that forms the live part of a weighting's named-law table, at a nonnegative
production function, holds together with the conclusion of `treeTotal_ne_zero_of_usedReaches`: every
copy the root reaches through productions of positive weight of that table has a nonzero tree total.
-/
private theorem usedReaches_and {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {G : Skeleton V} (M : G.FiniteMachineWeighting Q) {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) {s : V}
    {C : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
        (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P)))) none → Prop}
    (h : ∃ hr, C hr) :
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
            ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s (M.startLaw P s)
          ((replicateGraph G fun _ => Q).namedRows (M.productTable P))) y ≠ 0) ∧
    ∃ hr, C hr :=
  ⟨treeTotal_ne_zero_of_usedReaches M hP h.fst, h⟩

/-- **CONSTRAIN as a weighting.** At the `0/1` weighting of a constraint automaton and the pricing
output `P`: `Z` is the `P`-probability of acceptance; `Z = 0` exactly when the automaton is refused
at `s`; and when it is not, the start law is the automaton's start law at the factor `1` and the
draw law of the named-law table is the law of `P` given acceptance. Here `G` is admissible from `s`
at the charge `γ` and `m` is a share vector. -/
theorem ofAutomaton_conditional_theory (G : Skeleton V) (s : V) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (ofAutomaton 𝒜).total (G.chart γ m) s =
          G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.IsAcceptedBy τ} ∧
      ((ofAutomaton 𝒜).total (G.chart γ m) s = 0 ↔ 𝒜.IsConstrainRefused s) ∧
      (¬ 𝒜.IsConstrainRefused s →
        (∀ q, (ofAutomaton 𝒜).startLaw (G.chart γ m) s q =
          𝒜.startLaw s (G.chart γ m) (fun _ => 1) q) ∧
        (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
            (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Q) s
                ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Q).namedRows
                  ((ofAutomaton 𝒜).productTable (G.chart γ m)))) T) none y →
          NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s
              ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Q).namedRows
                ((ofAutomaton 𝒜).productTable (G.chart γ m)))) y ≠ 0) ∧
        ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Q) s
                ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Q).namedRows
                  ((ofAutomaton 𝒜).productTable (G.chart γ m))))) none)
          (hQ : (LabeledCopy.livePart G (fun _ => Q) s
            (LabeledCopy.rootTable G (fun _ => Q) s
              ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Q).namedRows
                ((ofAutomaton 𝒜).productTable (G.chart γ m)))) hr).IsProperLaw
            (LabeledCopy.liveRows G (fun _ => Q) s
              (LabeledCopy.rootTable G (fun _ => Q) s
                ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Q).namedRows
                  ((ofAutomaton 𝒜).productTable (G.chart γ m)))) hr)),
          LabeledCopy.drawLaw G (fun _ => Q) s
              (LabeledCopy.rootTable G (fun _ => Q) s
                ((ofAutomaton 𝒜).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Q).namedRows
                  ((ofAutomaton 𝒜).productTable (G.chart γ m)))) hr hQ =
            ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
              {τ | 𝒜.IsAcceptedBy τ}) := by
  classical
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  set P := G.chart γ m with hPdef
  have hW : ∀ τ : G.Derivation s, τ.prob P * (ofAutomaton 𝒜).runWeight τ =
      {τ | 𝒜.IsAcceptedBy τ}.indicator (fun τ => τ.prob P) τ := fun τ => by
    rw [runWeight_ofAutomaton]
    by_cases h : 𝒜.IsAcceptedBy τ
    · rw [if_pos h, mul_one, Set.indicator_of_mem (show τ ∈ {τ | 𝒜.IsAcceptedBy τ} from h)]
    · rw [if_neg h, mul_zero, Set.indicator_of_notMem (show τ ∉ {τ | 𝒜.IsAcceptedBy τ} from h)]
  have hZ : (ofAutomaton 𝒜).total P s = G.derivationMeasure P hP s {τ | 𝒜.IsAcceptedBy τ} := by
    rw [total_eq_tsum _ hP.1,
      SizeEquipartition.derivationMeasure_eq_tsum hP hsub]
    refine tsum_congr fun τ => ?_
    rw [hW τ]
    by_cases h : τ ∈ {τ | 𝒜.IsAcceptedBy τ}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
  have hiff : (ofAutomaton 𝒜).total P s = 0 ↔ 𝒜.IsConstrainRefused s := by
    rw [𝒜.isConstrainRefused_iff s, total_eq_zero_iff_forall _ hP.1]
    refine ⟨fun h ⟨τ, hτ⟩ => ?_, fun h τ => ?_⟩
    · have := h τ
      rw [hW τ, Set.indicator_of_mem (show τ ∈ {τ | 𝒜.IsAcceptedBy τ} from hτ)] at this
      exact (RootConditioning.prob_pos hpos τ).ne' this
    · rw [hW τ, Set.indicator_of_notMem (show τ ∉ {τ | 𝒜.IsAcceptedBy τ} from fun hτ => h ⟨τ, hτ⟩)]
  have hstart : (ofAutomaton 𝒜).startLaw P s = 𝒜.startLaw s P (fun _ => 1) :=
    startLaw_ofAutomatonAt 𝒜 (fun _ => 1) (fun _ => zero_le_one) hP hsub s
  have htable : (replicateGraph G fun _ => Q).namedRows ((ofAutomaton 𝒜).productTable P) =
      𝒜.conditionalTable P := by
    rw [productTable_ofAutomaton, 𝒜.namedRows_maskedTable hP hsub]
  refine ⟨hP, hZ, hiff, fun hr => ⟨fun q => congrFun hstart q, ?_⟩⟩
  refine usedReaches_and (ofAutomaton 𝒜) hP.1 ?_
  obtain ⟨_, hns', hQ', hdraw, -⟩ := TreeAutomaton.conditional_drawLaw_theory G s 𝒜 γ m hadm hm hr
  rw [hstart, htable]
  exact ⟨hns', hQ', hdraw⟩

/-- **Conditioning on the occurrence of a rule as a weighting**: at the `0/1` weighting of the
coverage automaton of `R₀`, `Z` is the probability that `R₀` occurs and the draw law is the law of
`P` given that `R₀` occurs. Here `G` is admissible from `s` at the charge `γ` and `m` is a share
vector. -/
theorem coverage_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (R₀ : V) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (ofAutomaton (G.coverageAutomaton R₀)).total (G.chart γ m) s =
          G.derivationMeasure (G.chart γ m) hP s {τ | 0 < τ.visitCount R₀} ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Bool) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Bool) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Bool) s
              ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Bool).namedRows
                ((ofAutomaton (G.coverageAutomaton R₀)).productTable (G.chart γ m)))) T)
          none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Bool) s
            ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Bool).namedRows
              ((ofAutomaton (G.coverageAutomaton R₀)).productTable (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Bool) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Bool) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Bool) s
                ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Bool).namedRows
                  ((ofAutomaton (G.coverageAutomaton R₀)).productTable (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Bool) s
            (LabeledCopy.rootTable G (fun _ => Bool) s
              ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Bool).namedRows
                ((ofAutomaton (G.coverageAutomaton R₀)).productTable
                  (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Bool) s
            (LabeledCopy.rootTable G (fun _ => Bool) s
              ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Bool).namedRows
                ((ofAutomaton (G.coverageAutomaton R₀)).productTable (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => Bool) s
            (LabeledCopy.rootTable G (fun _ => Bool) s
              ((ofAutomaton (G.coverageAutomaton R₀)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Bool).namedRows
                ((ofAutomaton (G.coverageAutomaton R₀)).productTable (G.chart γ m)))) hr hQ =
          ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | 0 < τ.visitCount R₀} := by
  obtain ⟨hP, hZ, -, h⟩ := ofAutomaton_conditional_theory G s (G.coverageAutomaton R₀) γ m hadm hm
  obtain ⟨-, hrest⟩ := h (coverageAutomaton_not_isConstrainRefused hadm R₀)
  have hset : {τ : G.Derivation s | (G.coverageAutomaton R₀).IsAcceptedBy τ} =
      {τ | 0 < τ.visitCount R₀} :=
    Set.ext fun τ => coverageAutomaton_isAcceptedBy_iff R₀ τ
  rw [hset] at hZ hrest
  exact ⟨hP, hZ, hrest⟩

/-- **Conditioning on the occurrence of every rule of a set as a weighting**, when some derivation
from `s` uses every rule of the set: `Z` is the probability of that event and the draw law is the
law of `P` given it. Here `G` is admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem coverageOf_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (S : Finset V)
    (hS : ∃ τ : G.Derivation s, ∀ r ∈ S, 0 < τ.visitCount r) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (ofAutomaton (G.coverageAutomatonOf S)).total (G.chart γ m) s =
          G.derivationMeasure (G.chart γ m) hP s {τ | ∀ r ∈ S, 0 < τ.visitCount r} ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => S → Bool) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => S → Bool) s).supportMask
            (LabeledCopy.rootTable G (fun _ => S → Bool) s
              ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => S → Bool).namedRows
                ((ofAutomaton (G.coverageAutomatonOf S)).productTable (G.chart γ m)))) T)
          none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => S → Bool) s
            ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => S → Bool).namedRows
              ((ofAutomaton (G.coverageAutomatonOf S)).productTable (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => S → Bool) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => S → Bool) s).supportMask
              (LabeledCopy.rootTable G (fun _ => S → Bool) s
                ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => S → Bool).namedRows
                  ((ofAutomaton (G.coverageAutomatonOf S)).productTable (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => S → Bool) s
            (LabeledCopy.rootTable G (fun _ => S → Bool) s
              ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => S → Bool).namedRows
                ((ofAutomaton (G.coverageAutomatonOf S)).productTable
                  (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => S → Bool) s
            (LabeledCopy.rootTable G (fun _ => S → Bool) s
              ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => S → Bool).namedRows
                ((ofAutomaton (G.coverageAutomatonOf S)).productTable (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => S → Bool) s
            (LabeledCopy.rootTable G (fun _ => S → Bool) s
              ((ofAutomaton (G.coverageAutomatonOf S)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => S → Bool).namedRows
                ((ofAutomaton (G.coverageAutomatonOf S)).productTable (G.chart γ m)))) hr hQ =
          ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
            {τ | ∀ r ∈ S, 0 < τ.visitCount r} := by
  obtain ⟨hP, hZ, -, h⟩ :=
    ofAutomaton_conditional_theory G s (G.coverageAutomatonOf S) γ m hadm hm
  obtain ⟨-, hrest⟩ := h fun hr =>
    (coverageAutomatonOf_isConstrainRefused_iff s S).1 hr hS
  have hset : {τ : G.Derivation s | (G.coverageAutomatonOf S).IsAcceptedBy τ} =
      {τ | ∀ r ∈ S, 0 < τ.visitCount r} :=
    Set.ext fun τ => coverageAutomatonOf_isAcceptedBy_iff S τ
  rw [hset] at hZ hrest
  exact ⟨hP, hZ, hrest⟩

/-- **The saturated node counter**: its `0/1` weighting (every class accepting) has run weight `1`
on every derivation from `s`, total `1`, and draw law the law of `P`. Here `G` is admissible from
`s` at the charge `γ` and `m` is a share vector. -/
theorem nodeCounter_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (J : ℕ) [NeZero J] :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ τ : G.Derivation s, (ofAutomaton (G.nodeCounter J)).runWeight τ = 1) ∧
      (ofAutomaton (G.nodeCounter J)).total (G.chart γ m) s = 1 ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin J) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m)))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Fin J) s
                ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Fin J).namedRows
                  ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomaton (G.nodeCounter J)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomaton (G.nodeCounter J)).productTable (G.chart γ m)))) hr hQ =
          G.derivationMeasure (G.chart γ m) hP s := by
  classical
  obtain ⟨hP, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨_, hZ, -, h⟩ := ofAutomaton_conditional_theory G s (G.nodeCounter J) γ m hadm hm
  obtain ⟨-, hrest⟩ := h (nodeCounter_not_isConstrainRefused (hadm.productive s) J)
  have hset : {τ : G.Derivation s | (G.nodeCounter J).IsAcceptedBy τ} = Set.univ :=
    Set.eq_univ_of_forall fun τ => nodeCounter_isAcceptedBy J τ
  have := isProbabilityMeasure_derivationMeasure hP hsub s
  rw [hset, ProbabilityTheory.cond_univ] at hrest
  rw [hset, measure_univ] at hZ
  refine ⟨hP, fun τ => ?_, hZ, hrest⟩
  rw [runWeight_ofAutomaton, if_pos (nodeCounter_isAcceptedBy J τ)]

/-- **The node counter at a class factor** `f > 0`: run weight `f(min(|τ|, J))`, total `Σ_k f(k +
1)·P_𝒜(s, k)`, start law the automaton's start law at the factor, and draw law the law of `P` with
class factor `f` on the size truncated at `J`. Here `G` is admissible from `s` at the charge `γ` and
`m` is a share vector. -/
theorem nodeCounterAt_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (J : ℕ) [NeZero J] (f : ℕ → ℝ)
    (hf : ∀ n, 0 < f n) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ τ : G.Derivation s,
        (ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
          (fun _ => (hf _).le)).runWeight τ = f (min (DerivationLaw.nodeCount τ) J)) ∧
      (ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
          (fun _ => (hf _).le)).total (G.chart γ m) s =
        ENNReal.ofReal (∑ k ∈ (G.nodeCounter J).accepting,
          f ((k : ℕ) + 1) * (G.nodeCounter J).evalProb (G.chart γ m) s k) ∧
      (ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
          (fun _ => (hf _).le)).startLaw (G.chart γ m) s =
        (G.nodeCounter J).startLaw s (G.chart γ m) (fun k => f ((k : ℕ) + 1)) ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin J) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                  (fun _ => (hf _).le)).productTable (G.chart γ m)))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
              (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                (fun _ => (hf _).le)).productTable (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Fin J) s
                ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                  (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Fin J).namedRows
                  ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                    (fun _ => (hf _).le)).productTable (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                  (fun _ => (hf _).le)).productTable (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                  (fun _ => (hf _).le)).productTable (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                (fun _ => (hf _).le)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
                  (fun _ => (hf _).le)).productTable (G.chart γ m)))) hr hQ =
          ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
            (fun c => (f c.toNat).toNNReal) := by
  obtain ⟨hP, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hstart := startLaw_ofAutomatonAt (G.nodeCounter J) (fun k => f ((k : ℕ) + 1))
    (fun _ => (hf _).le) hP hsub s
  refine ⟨hP, fun τ => ?_, total_ofAutomatonAt _ _ _ hP hsub s, hstart, ?_⟩
  · obtain ⟨k, hk, hτ⟩ := nodeCounter_isAcceptedBy J τ
    rw [runWeight_ofAutomatonAt _ _ _ hτ, if_pos hk,
      (nodeCounter_evalState_eq_some_iff J τ k).1 hτ]
  · refine usedReaches_and _ hP.1 ?_
    obtain ⟨_, hns', hQ', hdraw, -⟩ := stage_drawLaw_theory G s γ m hadm hm J f hf
    rw [hstart, productTable_ofAutomatonAt, (G.nodeCounter J).namedRows_maskedTable hP hsub]
    exact ⟨hns', hQ', hdraw⟩

/-- **The quota law as a weighting**: at the quota factor, the node counter's weighting has total
`1`, its draw law is the law of `P` with the quota factor on the truncated size, and that law puts
mass `q_i` on the class `i + 1`. Here `G` is admissible from `s` at the charge `γ`, `m` is a share
vector and `q` is a probability vector that gives mass only to classes of positive probability under
the pricing output. -/
theorem quota_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (q : Fin J → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb (G.chart γ m) s i) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (ofAutomatonAt (G.nodeCounter J)
          (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1)).toNNReal : ℝ))
          (fun _ => NNReal.coe_nonneg _)).total (G.chart γ m) s = 1 ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin J) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J)
                (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                  ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                    (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                      (G.chart γ m)))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomatonAt (G.nodeCounter J)
              (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                  (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomatonAt (G.nodeCounter J)
                (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                  ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                    (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Fin J) s
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                      (G.chart γ m) s)
                ((replicateGraph G fun _ => Fin J).namedRows
                  ((ofAutomatonAt (G.nodeCounter J)
                    (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                      ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                        (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J)
                (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                  ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                    (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                      (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J)
                (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                  ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                    (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                      (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.nodeCounter J)
                (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                  ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                    (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                      (G.chart γ m)))) hr hQ =
          ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
            (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
            (fun c => (LabeledCopy.quotaFactor G (G.chart γ m) s J q c.toNat).toNNReal) ∧
        ∀ i : Fin J,
          LabeledCopy.drawLaw G (fun _ => Fin J) s
              (LabeledCopy.rootTable G (fun _ => Fin J) s
                ((ofAutomatonAt (G.nodeCounter J)
                  (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                    ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).startLaw
                      (G.chart γ m) s)
                ((replicateGraph G fun _ => Fin J).namedRows
                  ((ofAutomatonAt (G.nodeCounter J)
                    (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q
                      ((k : ℕ) + 1)).toNNReal : ℝ)) (fun _ => NNReal.coe_nonneg _)).productTable
                        (G.chart γ m)))) hr hQ
              {τ | ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J τ =
                (((i : ℕ) + 1 : ℕ) : ℕ∞)} =
            ENNReal.ofReal (q i) := by
  obtain ⟨hP, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hqf : ∀ k : Fin J,
      ((LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1)).toNNReal : ℝ) =
        LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1) := fun k => by
    have h0 : 0 ≤ LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1) := by
      rw [LabeledCopy.quotaFactor_succ]
      exact div_nonneg (hq0 k) ((G.nodeCounter J).zero_le_evalProb _ s k)
    exact Real.coe_toNNReal _ h0
  have hg : (fun k : Fin J =>
      ((LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1)).toNNReal : ℝ)) =
      fun k : Fin J => LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1) :=
    funext hqf
  have hstart : (ofAutomatonAt (G.nodeCounter J)
      (fun k => ((LabeledCopy.quotaFactor G (G.chart γ m) s J q ((k : ℕ) + 1)).toNNReal : ℝ))
      (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s = q := by
    rw [startLaw_ofAutomatonAt _ _ _ hP hsub s, hg]
    exact LabeledCopy.startLaw_nodeCounter_quotaFactor G _ s J q hq0 hq1 hqpos
  refine ⟨hP, ?_, ?_⟩
  · rw [total_ofAutomatonAt _ _ _ hP hsub s, nodeCounter_accepting]
    simp_rw [hqf]
    rw [Finset.sum_congr rfl fun k _ => mul_comm _ _,
      LabeledCopy.sum_evalProb_mul_quotaFactor G _ s J q hq0 hqpos, hq1, ENNReal.ofReal_one]
  · refine usedReaches_and _ hP.1 ?_
    obtain ⟨_, hns', hQ', -, hlaw, hclass, -⟩ :=
      LabeledCopy.quota_drawLaw_theory G s γ m hadm hm J q hq0 hq1 hqpos
    rw [hstart, productTable_ofAutomatonAt,
      (G.nodeCounter J).namedRows_maskedTable hP hsub]
    exact ⟨hns', hQ', hlaw, hclass⟩

/-- **The factor on accepting states**: for an unrefused automaton and `w > 0` on its accepting
states, the weighting at the factor `w` has total `Σ_{q accepting} w(q)·P_𝒜(s, q)`, start law the
automaton's start law at `w`, and draw law giving `τ` evaluating to the accepting state `q` the mass
`w(q)·P(τ)/Σ_{q′} P_𝒜(s, q′)·w(q′)` and a rejected derivation `0`. Here `G` is admissible from `s`
at the charge `γ` and `m` is a share vector. -/
theorem mixture_theory (G : Skeleton V) (s : V) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hrefuse : ¬ 𝒜.IsConstrainRefused s) (w : Q → ℝ)
    (hw : ∀ q ∈ 𝒜.accepting, 0 < w q) :
    (ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
        (fun _ => NNReal.coe_nonneg _)).total (G.chart γ m) s =
      ENNReal.ofReal (∑ q ∈ 𝒜.accepting, w q * 𝒜.evalProb (G.chart γ m) s q) ∧
    (ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
        (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s = 𝒜.startLaw s (G.chart γ m) w ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Q) s
            ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Q).namedRows
              ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Q) s
          ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
            (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
          ((replicateGraph G fun _ => Q).namedRows
            ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Q) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Q) s
              ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Q).namedRows
                ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                  (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m))))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s
            ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Q).namedRows
              ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Q) s
          (LabeledCopy.rootTable G (fun _ => Q) s
            ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Q).namedRows
              ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr)),
      ∀ τ : G.Derivation s,
        LabeledCopy.drawLaw G (fun _ => Q) s
            (LabeledCopy.rootTable G (fun _ => Q) s
              ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Q).namedRows
                ((ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
                  (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr hQ {τ} =
          ∑ q ∈ 𝒜.accepting, if 𝒜.evalState τ = some q then
            ENNReal.ofReal (w q * τ.prob (G.chart γ m) /
              ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q' * w q')
          else 0 := by
  obtain ⟨hP, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hgw : ∀ q ∈ 𝒜.accepting, ((w q).toNNReal : ℝ) = w q :=
    fun q hq => Real.coe_toNNReal _ (hw q hq).le
  have hstart : (ofAutomatonAt 𝒜 (fun q => ((w q).toNNReal : ℝ))
      (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s = 𝒜.startLaw s (G.chart γ m) w := by
    rw [startLaw_ofAutomatonAt _ _ _ hP hsub s]
    exact 𝒜.startLaw_congr_accepting s hgw
  refine ⟨?_, hstart, ?_⟩
  · rw [total_ofAutomatonAt _ _ _ hP hsub s]
    exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun q hq => by rw [hgw q hq])
  · refine usedReaches_and _ hP.1 ?_
    obtain ⟨-, hns', hQ', -, hsing, -⟩ :=
      TreeAutomaton.regularMixture_theory_chart G s 𝒜 γ m hadm hm hrefuse w hw
    rw [hstart, productTable_ofAutomatonAt, 𝒜.namedRows_maskedTable hP hsub]
    exact ⟨hns', hQ', hsing⟩

/-- **A window at the caller's odds**: when the pricing output `P` is the size tilt of a table `ω`
at `x`, the window counter's weighting at the factor `x^{-k}` on the window has a draw law giving
every derivation `τ` with `a ≤ |τ| ≤ b` the mass `ω(τ)` over the window's total of `ω`, and every
other derivation `0`. Here `G` is admissible from `s` at the charge `γ`, `m` is a share vector, `P`
is the pricing output at `γ` and `m`, the counter's cap `J` exceeds `b`, and some derivation from
`s` with a node count in `[a, b]` has positive weight under `ω`.

Kept, though the proof does not read it: that the derivation in the window has positive `ω`-weight.
The law on the window is normalised by the weight of the window. That weight is positive here by the
other hypotheses: the output of the pricing is a size tilt of `ω`, so every entry of `ω` is
positive, and with it the weight of every derivation. -/
theorem window_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (ω : G.ProdFun) (x : ℝ) (hchart : G.chart γ m = G.sizeTiltRows ω x)
    (J : ℕ) [NeZero J] (a b : ℕ) (hbJ : b < J)
    (hW : ∃ τ : G.Derivation s, a ≤ DerivationLaw.nodeCount τ ∧
      DerivationLaw.nodeCount τ ≤ b ∧ 0 < τ.prob ω) :
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Fin J) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomatonAt (G.windowedNodeCounter J a b)
              (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomatonAt (G.windowedNodeCounter J a b)
                (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Fin J) s
          ((ofAutomatonAt (G.windowedNodeCounter J a b)
            (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
            (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
          ((replicateGraph G fun _ => Fin J).namedRows
            ((ofAutomatonAt (G.windowedNodeCounter J a b)
              (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Fin J) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.windowedNodeCounter J a b)
                (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.windowedNodeCounter J a b)
                  (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                  (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m))))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomatonAt (G.windowedNodeCounter J a b)
              (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomatonAt (G.windowedNodeCounter J a b)
                (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Fin J) s
          (LabeledCopy.rootTable G (fun _ => Fin J) s
            ((ofAutomatonAt (G.windowedNodeCounter J a b)
              (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
              (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Fin J).namedRows
              ((ofAutomatonAt (G.windowedNodeCounter J a b)
                (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr)),
      ∀ τ : G.Derivation s,
        LabeledCopy.drawLaw G (fun _ => Fin J) s
            (LabeledCopy.rootTable G (fun _ => Fin J) s
              ((ofAutomatonAt (G.windowedNodeCounter J a b)
                (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Fin J).namedRows
                ((ofAutomatonAt (G.windowedNodeCounter J a b)
                  (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
                  (fun _ => NNReal.coe_nonneg _)).productTable (G.chart γ m)))) hr hQ {τ} =
          if a ≤ DerivationLaw.nodeCount τ ∧ DerivationLaw.nodeCount τ ≤ b then
            ENNReal.ofReal (τ.prob ω) / G.windowTableSum s ω Set.univ a b
          else 0 := by
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have : Nonempty V := ⟨s⟩
  have hx : 0 < x := (pos_of_isPositiveLaw_sizeTiltRows (hchart ▸ hpos)).1
  have hg : (fun k : Fin J => ((windowSizeFactor J a b x k).toNNReal : ℝ)) =
      windowSizeFactor J a b x := funext fun k => Real.coe_toNNReal _ (by
        unfold windowSizeFactor
        split_ifs
        · exact (inv_pos.2 (pow_pos hx _)).le
        · exact le_rfl)
  have hstart : (ofAutomatonAt (G.windowedNodeCounter J a b)
      (fun k => ((windowSizeFactor J a b x k).toNNReal : ℝ))
      (fun _ => NNReal.coe_nonneg _)).startLaw (G.chart γ m) s =
        (G.windowedNodeCounter J a b).startLaw s (G.chart γ m) (windowSizeFactor J a b x) := by
    rw [startLaw_ofAutomatonAt _ _ _ hP hsub s, hg]
  refine usedReaches_and _ hP.1 ?_
  obtain ⟨-, hns', hQ', -, hsing, -⟩ :=
    regularMixture_windowedNodeCounter_theory G s γ m hadm hm ω x hchart J a b hbJ hW
  rw [hstart, productTable_ofAutomatonAt,
    (G.windowedNodeCounter J a b).namedRows_maskedTable hP hsub]
  exact ⟨hns', hQ', hsing⟩

/-- **The decorated skeleton as a weighting**: its product table is the decorated skeleton's rows,
`P(τ)·W(τ)` is the start law against the decoration masses, the total is `1`, the decoration labels
alone have run weight `1`, and the draw law of the named-law table is the forced law. Here `G` is
admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem forced_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (σ : Laps.DecoratedSkeleton G) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (ofDecorated σ (G.chart γ m)
          (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1.1
          s).productTable (G.chart γ m) = σ.rows (G.chart γ m) ∧
      (∀ τ : G.Derivation s, τ.prob (G.chart γ m) *
          (ofDecorated σ (G.chart γ m)
            (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1.1
            s).runWeight τ =
        ∑ v, σ.startLaw s v * σ.decorationMass (G.chart γ m) τ v) ∧
      (ofDecorated σ (G.chart γ m)
          (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1.1
          s).total (G.chart γ m) s = 1 ∧
      (∀ {R : V} (τ : G.Derivation R), (ofDecorationLabels σ s).runWeight τ = 1) ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => σ.Label) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => σ.Label) s).supportMask
            (LabeledCopy.rootTable G (fun _ => σ.Label) s
              ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => σ.Label).namedRows
                ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 s).productTable
                    (G.chart γ m)))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => σ.Label) s
            ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
              hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => σ.Label).namedRows
              ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 s).productTable
                  (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => σ.Label) s).supportMask
              (LabeledCopy.rootTable G (fun _ => σ.Label) s
                ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => σ.Label).namedRows
                  ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                    hadm.productive hadm.charge_pos hm).1.1 s).productTable
                      (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => σ.Label) s
            (LabeledCopy.rootTable G (fun _ => σ.Label) s
              ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => σ.Label).namedRows
                ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 s).productTable
                    (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => σ.Label) s
            (LabeledCopy.rootTable G (fun _ => σ.Label) s
              ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => σ.Label).namedRows
                ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 s).productTable
                    (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => σ.Label) s
            (LabeledCopy.rootTable G (fun _ => σ.Label) s
              ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 s).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => σ.Label).namedRows
                ((ofDecorated σ (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 s).productTable
                    (G.chart γ m)))) hr hQ =
          σ.forcedLaw (G.chart γ m) hP s := by
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hK : ∀ R j p, p ∈ σ.keptSet R j → ∑ k ∈ σ.keptSet R j, G.chart γ m R k ≠ 0 :=
    fun R j p hp => (Finset.sum_pos (fun k _ => hpos R k) ⟨p, hp⟩).ne'
  have htab := productTable_ofDecorated (σ := σ) (s := s) hP.1 hK
  have hrows := Laps.DecoratedSkeleton.isProperLaw_rows (σ := σ) hP.1
  have hZ : ∀ x, NamedLaw.treeTotal (G := σ.replicate) (σ.rows (G.chart γ m)) x = 1 := fun x => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
      tsum_ofReal_prob_eq_one hrows (Laps.DecoratedSkeleton.isSubcriticalLaw_rows hP hsub)]
  have hstart : (ofDecorated σ (G.chart γ m) hP.1 s).startLaw (G.chart γ m) s = σ.startLaw s :=
    (ofDecorated σ (G.chart γ m) hP.1 s).startLaw_eq_start_of_treeTotal_eq_one
      (by rw [htab]; exact hZ) (σ.sum_startLaw s)
  have hrowsEq : (replicateGraph G fun _ => σ.Label).namedRows
      ((ofDecorated σ (G.chart γ m) hP.1 s).productTable (G.chart γ m)) = σ.rows (G.chart γ m) := by
    rw [htab]
    exact NamedLaw.namedRows_eq_self_of_treeTotal_eq_one hrows.1 hZ
  refine ⟨hP, htab, fun τ => prob_mul_runWeight_ofDecorated hP.1 hK τ,
    total_ofDecorated hP hsub hK, fun τ => runWeight_ofDecorationLabels τ, ?_⟩
  refine usedReaches_and _ hP.1 ?_
  obtain ⟨_, hns', hQ', hdraw⟩ := Laps.DecoratedSkeleton.forced_drawLaw_theory G s γ m hadm hm σ
  rw [hstart, hrowsEq]
  exact ⟨hns', hQ', hdraw⟩

/-- **The reach label as a weighting**: its total is `1` and the draw law of its named-law table is
the reach-label law. Here `G` is admissible from `s` at the charge `γ` and `m` is a share vector. -/
theorem reach_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (R₀ : V) (K : ℕ) :
    (ofReach (G.chart γ m)
        (ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm).1.1
        R₀ K s).total (G.chart γ m) s = 1 ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).supportMask
          (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
            ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
              hadm.productive hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
              ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                  (G.chart γ m)))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
          ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
            hadm.productive hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
          ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
            ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
              hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                (G.chart γ m)))) y ≠ 0) ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).supportMask
          (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) T) none y →
      NamedLaw.treeTotal (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).supportMask
            (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
              ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
                ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                  hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                    (G.chart γ m))))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => LabeledCopy.ReachLabel K) s
          (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
            ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem hadm.productive
              hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
              ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                  (G.chart γ m)))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => LabeledCopy.ReachLabel K) s
          (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
            ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem hadm.productive
              hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
              ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                  (G.chart γ m)))) hr))
      (hr' : (LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => LabeledCopy.ReachLabel K) s).supportMask
            (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K)) none)
      (hQ' : (LabeledCopy.livePart G (fun _ => LabeledCopy.ReachLabel K) s
          (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) hr').IsProperLaw
        (LabeledCopy.liveRows G (fun _ => LabeledCopy.ReachLabel K) s
          (LabeledCopy.reachRootTable G (G.chart γ m) s R₀ K) hr')),
      LabeledCopy.drawLaw G (fun _ => LabeledCopy.ReachLabel K) s
          (LabeledCopy.rootTable G (fun _ => LabeledCopy.ReachLabel K) s
            ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem hadm.productive
              hadm.charge_pos hm).1.1 R₀ K s).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
              ((ofReach (G.chart γ m) (ChargedChartBijection.chart_mem
                hadm.productive hadm.charge_pos hm).1.1 R₀ K s).productTable
                  (G.chart γ m)))) hr hQ =
        LabeledCopy.reachLaw G (G.chart γ m) s R₀ K hr' hQ' := by
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hK : ∀ R p, p ∈ LabeledCopy.reachKeptSet G R₀ R →
      ∑ k ∈ LabeledCopy.reachKeptSet G R₀ R, G.chart γ m R k ≠ 0 :=
    fun R p hp => (Finset.sum_pos (fun k _ => hpos R k) ⟨p, hp⟩).ne'
  have htab := productTable_ofReach (R₀ := R₀) (K := K) (s := s) hP.1 hK
  have hZ := LabeledCopy.treeTotal_reachTable G hP hsub R₀ K
  have hstart : (ofReach (G.chart γ m) hP.1 R₀ K s).startLaw (G.chart γ m) s =
      LabeledCopy.reachStartLaw s R₀ K :=
    (ofReach (G.chart γ m) hP.1 R₀ K s).startLaw_eq_start_of_treeTotal_eq_one
      (by rw [htab]; exact hZ) (LabeledCopy.sum_reachStartLaw s R₀ K)
  have hrowsEq : (replicateGraph G fun _ => LabeledCopy.ReachLabel K).namedRows
      ((ofReach (G.chart γ m) hP.1 R₀ K s).productTable (G.chart γ m)) =
        LabeledCopy.reachTable G (G.chart γ m) R₀ K := by
    rw [htab]
    exact NamedLaw.namedRows_eq_self_of_treeTotal_eq_one
      (fun x e => (ofReach (G.chart γ m) hP.1 R₀ K s).productTable_nonneg hP.1 x e |>.trans_eq
        (congrFun (congrFun htab x) e)) hZ
  obtain ⟨hns', hQ', -⟩ := LabeledCopy.reach_drawLaw_theory G s γ m hadm hm R₀ K
  have hW := treeTotal_ne_zero_of_usedReaches (ofReach (G.chart γ m) hP.1 R₀ K s)
    hP.1 (by rw [hstart, hrowsEq]; exact hns')
  have hR := hW
  rw [hstart, hrowsEq] at hR
  refine ⟨total_ofReach hP hsub hK, hW, hR, ?_⟩
  rw [hstart, hrowsEq]
  exact ⟨hns', hQ', hns', hQ', rfl⟩

/-- **Forgetting an annotation**: for value sets `Φ` and a start law on the values of `s` summing to
one, the annotation's weighting has the replica product table `P(p|R)/n_p`, run weight `1` on every
derivation from `s`, total `1`, and draw law the law of `P`. Here `G` is admissible from `s` at the
charge `γ` and `m` is a share vector. -/
theorem annotation_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]
    [Nonempty (Σ R, Φ R)] (π : Φ s → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπ1 : ∑ j, π j = 1) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ (R : V) (j : Φ R) (p : G.Production R) (v : ValueTuple G Φ p),
        (ofAnnotation Φ s π hπ).productTable (G.chart γ m)
            ⟨R, ⟨R, j⟩⟩ ⟨p, annotationStates Φ v⟩ =
          G.chart γ m R p / Fintype.card (ValueTuple G Φ p)) ∧
      (∀ τ : G.Derivation s, (ofAnnotation Φ s π hπ).runWeight τ = 1) ∧
      (ofAnnotation Φ s π hπ).total (G.chart γ m) s = 1 ∧
      (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Σ R, Φ R) s)
          (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Σ R, Φ R) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
              ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Σ R, Φ R).namedRows
                ((ofAnnotation Φ s π hπ).productTable (G.chart γ m)))) T) none y →
        NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
            ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Σ R, Φ R).namedRows
              ((ofAnnotation Φ s π hπ).productTable (G.chart γ m)))) y ≠ 0) ∧
      ∃ (hr : (LabeledCopy.rootedCopy G (fun _ => Σ R, Φ R) s).IsMaskProductive
            ((LabeledCopy.rootedCopy G (fun _ => Σ R, Φ R) s).supportMask
              (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
                ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
                ((replicateGraph G fun _ => Σ R, Φ R).namedRows
                  ((ofAnnotation Φ s π hπ).productTable (G.chart γ m))))) none)
        (hQ : (LabeledCopy.livePart G (fun _ => Σ R, Φ R) s
            (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
              ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Σ R, Φ R).namedRows
                ((ofAnnotation Φ s π hπ).productTable (G.chart γ m)))) hr).IsProperLaw
          (LabeledCopy.liveRows G (fun _ => Σ R, Φ R) s
            (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
              ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Σ R, Φ R).namedRows
                ((ofAnnotation Φ s π hπ).productTable (G.chart γ m)))) hr)),
        LabeledCopy.drawLaw G (fun _ => Σ R, Φ R) s
            (LabeledCopy.rootTable G (fun _ => Σ R, Φ R) s
              ((ofAnnotation Φ s π hπ).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Σ R, Φ R).namedRows
                ((ofAnnotation Φ s π hπ).productTable (G.chart γ m)))) hr hQ =
          G.derivationMeasure (G.chart γ m) hP s := by
  obtain ⟨hP, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hW : ∀ τ : G.Derivation s, (ofAnnotation Φ s π hπ).runWeight τ = 1 :=
    fun τ => runWeight_ofAnnotation hπ hπ1 τ
  obtain ⟨hZ, hrest⟩ := (ofAnnotation Φ s π hπ).image_of_runWeight_eq_one hP hsub hW
  exact ⟨hP, fun R j p v => productTable_ofAnnotation_apply hπ _ j p v, hW, hZ,
    usedReaches_and _ hP.1 hrest⟩

/-- **The size tilt as a weighting**: for `0 < x` below the radius of convergence, the one-state
weighting of weight `x` has run weight `x^{|τ|}`, total the size transform at `x`, and draw law the
law of the size-tilt rows of `P` at `x`. Here `G` is admissible from `s` at the charge `γ` and `m`
is a share vector. -/
theorem sizeTilt_theory (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (x : ℝ) (hx : 0 < x) (hxP : ENNReal.ofReal x < G.sizeWall (G.chart γ m) s) :
    (∀ τ : G.Derivation s,
      (ofSizeTilt (G := G) x hx.le).runWeight τ = x ^ DerivationLaw.nodeCount τ) ∧
    (ofSizeTilt (G := G) x hx.le).total (G.chart γ m) s =
      BranchingGap.sizeTransform G (G.chart γ m) x s ∧
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy G (fun _ => Unit) s)
        (fun T e => e ∈ (LabeledCopy.rootedCopy G (fun _ => Unit) s).supportMask
          (LabeledCopy.rootTable G (fun _ => Unit) s
            ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Unit).namedRows
              ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m)))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable G (fun _ => Unit) s
          ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
          ((replicateGraph G fun _ => Unit).namedRows
            ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m)))) y ≠ 0) ∧
    ∃ (hPx : G.IsProperLaw (G.sizeTiltRows (G.chart γ m) x))
      (hr : (LabeledCopy.rootedCopy G (fun _ => Unit) s).IsMaskProductive
          ((LabeledCopy.rootedCopy G (fun _ => Unit) s).supportMask
            (LabeledCopy.rootTable G (fun _ => Unit) s
              ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
              ((replicateGraph G fun _ => Unit).namedRows
                ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m))))) none)
      (hQ : (LabeledCopy.livePart G (fun _ => Unit) s
          (LabeledCopy.rootTable G (fun _ => Unit) s
            ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Unit).namedRows
              ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m)))) hr).IsProperLaw
        (LabeledCopy.liveRows G (fun _ => Unit) s
          (LabeledCopy.rootTable G (fun _ => Unit) s
            ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Unit).namedRows
              ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m)))) hr)),
      LabeledCopy.drawLaw G (fun _ => Unit) s
          (LabeledCopy.rootTable G (fun _ => Unit) s
            ((ofSizeTilt (G := G) x hx.le).startLaw (G.chart γ m) s)
            ((replicateGraph G fun _ => Unit).namedRows
              ((ofSizeTilt (G := G) x hx.le).productTable (G.chart γ m)))) hr hQ =
        G.derivationMeasure (G.sizeTiltRows (G.chart γ m) x) hPx s := by
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  set M := ofSizeTilt (G := G) x hx.le with hMdef
  have hW : ∀ τ : G.Derivation s, M.runWeight τ = x ^ DerivationLaw.nodeCount τ :=
    fun τ => runWeight_ofSizeTilt x hx.le τ
  have hterm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.chart γ m) * M.runWeight τ) =
      ENNReal.ofReal x ^ DerivationLaw.nodeCount τ * ENNReal.ofReal (τ.prob (G.chart γ m)) :=
    fun τ => by
      rw [hW, ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ), ENNReal.ofReal_pow hx.le,
        mul_comm]
  have hZ : M.total (G.chart γ m) s = BranchingGap.sizeTransform G (G.chart γ m) x s := by
    rw [M.total_eq_tsum hP.1 s, BranchingGap.sizeTransform]
    exact tsum_congr hterm
  obtain ⟨hPx, -, hsubx, hfac, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s
    hadm.productive hadm.preconditioned _ hP hpos hsub x hx hxP
  have hcn : ClassInvariantLaw.classNormalizer (G.derivationMeasure (G.chart γ m) hP s)
      DerivationLaw.nodeCount (fun n => x.toNNReal ^ n) = M.total (G.chart γ m) s := by
    rw [ClassInvariantLaw.classNormalizer_eq, hZ, BranchingGap.sizeTransform]
    refine tsum_congr fun τ => ?_
    rw [RootConditioning.derivationMeasure_singleton G hP hsub, ENNReal.coe_pow]
    rfl
  have := isProbabilityMeasure_derivationMeasure hPx hsubx s
  have hZ0 : M.total (G.chart γ m) s ≠ 0 := by
    rw [← hcn]
    exact ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hfac
  have hsize : ∑' τ : G.Derivation s, (DerivationLaw.nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob (G.chart γ m) * M.runWeight τ) ≠ ⊤ := by
    simp_rw [hterm]
    exact tsum_nodeCount_mul_sizeTerm_ne_top hx.le hxP
  obtain ⟨hlive, hr, -, hQ, -, hsing⟩ := M.image_theory hP.1 hZ0 hsize
  refine ⟨hW, hZ, hlive, hPx, hr, hQ, Measure.ext_iff_singleton.2 fun τ => ?_⟩
  rw [hsing τ, hfac, ClassInvariantLaw.factorLaw_singleton, hcn, hterm,
    RootConditioning.derivationMeasure_singleton G hP hsub, ENNReal.coe_pow, div_eq_mul_inv,
    mul_comm]
  rfl

end FiniteMachineWeighting

end Skeleton

end PricedGrammars
