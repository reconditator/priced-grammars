/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.LabeledCopyMixture

/-!
# The entry conditions of the labelled-copy door for a completed table

Let `ω₀` be a nonnegative weight table on the replicating duplication of a grammar `G` by value
sets `Φ`, and `π` a start law on the values of the start `s`, completed at the root of the rooted
labelled copy into `LabeledCopy.rootTable`. Two conditions on such a table are read here besides
`Σ π = 1`: every copy the root reaches through productions of positive weight has a nonzero tree
total (so the live part is formed and drops no such copy,
`LabeledCopy.exists_livePart_iff_treeTotal_ne_zero`), and the live part is formed with a finite
size-weighted total of the live table from the live start (the hypothesis of
`LabeledCopy.door_liveRows`). Both follow from closure data on `ω₀`
(`LabeledCopy.liveConditions_rootTable`); this file instantiates them for the conditional
table of a tree automaton at a proper subcritical law with its start law at a positive factor, and
at the pricing output of an admissible grammar for the size-class counter and for an automaton not
refused at the start.

## Main results

* `Skeleton.TreeAutomaton.liveConditions_startLaw_conditionalTable` — `P` proper and subcritical, a
  factor `g > 0` whose normaliser `Σ_{q accepting} β(s, q)·g(q)`, `β` the evaluation probabilities
  of `P`, is positive: the start law at `g` sums to one and the conditional table completed by it
  meets the two conditions.
* `Skeleton.stage_liveConditions` — at the pricing output of an admissible grammar, a bound
  `J ≥ 1` and a class factor `f > 0`, the same three conclusions for the node counter with the
  start law at `k ↦ f(k + 1)`.
* `Skeleton.TreeAutomaton.conditional_liveConditions` — at the pricing output of an
  admissible grammar and an automaton not refused at `s`, the same three conclusions with the
  start law at the factor `1`.

## Modeling decisions

* The general entry conditions are read from `LabeledCopy.liveConditions_rootTable`, whose
  live copies are supplied as a set `I`; for an automaton it is the set of copies of positive
  evaluation probability, where the conditional table has tree total one.
* The two conditions are stated as `LabeledCopy.liveConditions_rootTable` states them: a nonzero
  tree total of the completed table at every copy the root reaches through productions of
  positive weight (`CountFlow.UsedReaches` along the support of the table), and a formation `hr`
  of the live part at which `NamedLaw.sizeTotal` of `LabeledCopy.liveTable` at
  `LabeledCopy.liveStart` is different from `⊤`.
* The pricing output enters as `G.chart γ m` at a share vector `m`; its properness, strict
  positivity and subcriticality are read off admissibility.

## Scope

The results say nothing about the draw law itself (that is `LabeledCopy.drawLaw_rootTable`).
The automaton results need a proper subcritical law, and the normaliser positive;
at the pricing output they need an admissible grammar, a share vector, and (for a general
automaton) that the automaton is not refused at the start.

## Tags

rooted labelled copy, live part, tree total, size-weighted total, tree automaton, start law
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

open ReplicatingDuplication LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The entry conditions of the labelled-copy door for an automaton's conditional table.** Let `P`
be proper and subcritical, and `g > 0` a factor whose normaliser `Σ_{q accepting} β(s, q)·g(q)`, `β`
the evaluation probabilities of `P`, is positive. The start law at `g` sums to one; the conditional
table completed by it has a nonzero tree total at every copy the root reaches through productions of
positive weight; and its live part is formed, with a finite size-weighted total of its live table
from the live start. -/
theorem liveConditions_startLaw_conditionalTable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) {g : Q → ℝ} (hg : ∀ q, 0 < g q)
    (hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * g q) :
    ∑ q, 𝒜.startLaw s P g q = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) T) none x →
      NamedLaw.treeTotal
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr)
        (liveStart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr) ≠ ⊤ := by
  have hπ : ∀ q, 0 < 𝒜.startLaw s P g q → q ∈ 𝒜.accepting ∧ 0 < 𝒜.evalProb P s q :=
    fun _ h => 𝒜.evalProb_pos_of_startLaw_pos s h
  exact ⟨𝒜.sum_startLaw s g hN.ne', liveConditions_rootTable G (fun _ => Q) s
    (𝒜.startLaw s P g) (𝒜.startLaw_nonneg (P := P) s fun q => (hg q).le)
    (𝒜.sum_startLaw s g hN.ne') (𝒜.conditionalTable_nonneg hP)
    {x | 0 < 𝒜.evalProb P x.1 x.2} (fun a ha => (hπ _ ha).2)
    (fun _ _ _ he y hy => 𝒜.evalProb_pos_of_conditionalTable_pos he hy)
    (fun x hx => by rw [𝒜.treeTotal_conditionalTable hP hsub hx]; exact one_ne_zero)
    (fun a ha => 𝒜.treeTotal_conditionalTable hP hsub (hπ _ ha).2)
    (fun a ha => 𝒜.sizeTotal_conditionalTable_ne_top hP hsub (hπ _ ha).2)⟩

/-- **The entry conditions of the labelled-copy door for the conditional law given acceptance.** Let
`G` be admissible with start `s` at the charge `γ`, `P = G.chart γ m` its pricing output at a share
vector `m`, and `𝒜` an automaton not refused at `s`. The start law at the factor `1` sums to one;
the conditional table of `𝒜` at `P` completed by it has a nonzero tree total at every copy the root
reaches through productions of positive weight; and its live part is formed, with a finite
size-weighted total of its live table from the live start. -/
theorem conditional_liveConditions (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∑ q, 𝒜.startLaw s (G.chart γ m) (fun _ => 1) q = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) T) none x →
      NamedLaw.treeTotal
        (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
          (𝒜.conditionalTable (G.chart γ m))) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr)
        (liveStart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr) ≠ ⊤ := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q * (fun _ => (1 : ℝ)) q := by
    simpa using 𝒜.sum_evalProb_accepting_pos hP hsub hrefuse hpos
  exact 𝒜.liveConditions_startLaw_conditionalTable hP hsub s (fun _ => one_pos) hN

end TreeAutomaton

open ReplicatingDuplication LabeledCopy

/-- **The entry conditions of the labelled-copy door for the stage law.** Let `G` be admissible with
start `s` at the charge `γ`, `P = G.chart γ m` its pricing output at a share vector `m`, `J ≥ 1` a
bound and `f > 0` a class factor. The node counter's start law at `k ↦ f(k + 1)` sums to one; the
counter's conditional table at `P` completed by it has a nonzero tree total at every copy the root
reaches through productions of positive weight; and its live part is formed, with a finite
size-weighted total of its live table from the live start. -/
theorem stage_liveConditions {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∑ k, (G.nodeCounter J).startLaw s (G.chart γ m) (fun k => f ((k : ℕ) + 1)) k = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Fin J) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => Fin J) s).supportMask
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) T) none x →
      NamedLaw.treeTotal
        (rootTable G (fun _ => Fin J) s
          ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
          ((G.nodeCounter J).conditionalTable (G.chart γ m))) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
        ((rootedCopy G (fun _ => Fin J) s).supportMask
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr)
        (liveStart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr) ≠ ⊤ := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hN := (G.nodeCounter J).sum_evalProb_mul_accepting_pos hP hsub hpos
    (nodeCounter_not_isConstrainRefused (hadm.productive s) J)
    (f := fun k => f ((k : ℕ) + 1)) fun k _ => hf _
  exact (G.nodeCounter J).liveConditions_startLaw_conditionalTable hP hsub s
    (fun _ => hf _) hN

end Skeleton

end PricedGrammars
