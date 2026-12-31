/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.StructureChange.RecordedChange
public import PricedGrammars.Sweep.Ramp.CounterSkeleton
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.LabeledCopyIdentification
import PricedGrammars.StructureChange.MaskOrphanRecord
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The live part of the stage table is the counter skeleton

At a bound `J ≥ 1` and a class factor `f > 0`, the stage law of an admissible grammar `G` from `s`
is the draw law of the node counter's conditional table at the pricing output `G.chart γ m`,
completed at the root by the counter's start law at `k ↦ f(k + 1)`. This file identifies the live
part of that table with the counter skeleton `G.counterSkeleton s J` by an isomorphism of skeletons
with starts, carrying the named law of the table to the law of the class factor
`G.counterLaw s J (G.chart γ m) f`, and reads the counter skeleton's share vector of the class
factor on the live part: at every positive charge of the counter skeleton it is a share vector of
the live part pricing to the named law of the table.

## Main results

* `Skeleton.stage_liveRows_skeletonIso` — for `G` admissible with start `s` at the charge
  `γ`, `m` a share vector, `J ≥ 1` and `f > 0` at every class: the isomorphism, the named law read
  as the law of the class factor, and, at every positive charge `γ′` of the counter skeleton,
  `G.counterShares s J γ′ (G.chart γ m) f` read through the isomorphism is a share vector of the
  live part whose pricing at the read charge is the named law of the table.

## Modeling decisions

* The counter skeleton is the node counter's constrained grammar restricted to its productive
  part, formed under the proof that its start derives; for an admissible `G` that proof
  is `Skeleton.nodeCounter_not_isConstrainRefused`, which the statement supplies. The isomorphism is
  `Skeleton.TreeAutomaton.supportCopySkeletonIso` at the node counter and the factor
  `k ↦ f(k + 1)`, from the live part onto the counter skeleton; the law of the class factor is
  by definition the rows with the start row of that factor, so the identification of the named
  law is
  `Skeleton.TreeAutomaton.liveRows_conditionalTable_eq` there.
* Charges and share vectors of the counter skeleton are read on the live part by
  `Skeleton.SkeletonIso.pullProdFun`.

## Scope

The statement needs an admissible grammar, a share vector, `J ≥ 1` and `f` positive at every
natural number (only the values at `1, …, J` are read). It says nothing about the draw law itself
(that is `Skeleton.stage_drawLaw_theory`) and nothing about a factor vanishing on some class.

## Tags

counter skeleton, stage law, rooted labelled copy, live part, skeleton isomorphism,
door share vector
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open ReplicatingDuplication LabeledCopy

/-- **The live part of the stage table is the counter skeleton, and its door share vector is the
counter skeleton's share vector of the class factor read on it.** Let `G` be admissible with start
`s` at the charge `γ`, `m` a share vector, `J ≥ 1` and `f > 0`. The live part is formed (the root
derives within the productions of positive weight), and an isomorphism of skeletons with
starts carries the live part of the node counter's conditional table at `G.chart γ m`, completed
by the start law at `k ↦ f(k + 1)`, onto the counter skeleton; through it the named law of the
table is the law of the class factor; and at every positive charge `γ′` of the counter skeleton,
the share vector of the class factor at `γ′`, read on the live part, is a share vector whose
pricing at the read charge is the named law of the table. -/
theorem stage_liveRows_skeletonIso {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∃ hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
        ((rootedCopy G (fun _ => Fin J) s).supportMask
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m)))) none,
    ∃ e : (livePart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).SkeletonIso
          (G.counterSkeleton s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J))
        (liveStart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr)
        (G.counterStart s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J)),
      liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr =
        e.pullProdFun (G.counterLaw s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J) (G.chart γ m) f) ∧
      ∀ γ' : (G.counterSkeleton s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J)).ProdFun,
        (G.counterSkeleton s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J)).IsPositiveCharge
            γ' →
        (livePart G (fun _ => Fin J) s
            (rootTable G (fun _ => Fin J) s
              ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
              ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).IsShareVector
          (e.pullProdFun (G.counterShares s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J) γ'
            (G.chart γ m) f)) ∧
        (livePart G (fun _ => Fin J) s
            (rootTable G (fun _ => Fin J) s
              ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
              ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).chart (e.pullProdFun γ')
          (e.pullProdFun (G.counterShares s J
          (nodeCounter_not_isConstrainRefused (hadm.productive s) J) γ'
            (G.chart γ m) f)) =
        liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hrefuse := nodeCounter_not_isConstrainRefused (hadm.productive s) J
  have hrows := (G.nodeCounter J).liveRows_conditionalTable_eq hP hsub hpos hrefuse
    (g := fun k => f ((k : ℕ) + 1)) fun _ => hf _
  refine ⟨(G.nodeCounter J).isMaskProductive_supportMask_rootTable hP hsub hpos
    hrefuse (g := fun k => f ((k : ℕ) + 1)) fun _ => hf _, _, hrows, fun γ' hγ' => ?_⟩
  obtain ⟨hQ, hQpos, hQsub⟩ := counterLaw_isProperLaw_isPositiveLaw_isSubcriticalLaw hP hsub
    hpos (hadm.productive s) J fun _ => hf _
  have hns' := (counterSkeleton_isPreconditioned_productive
    (hadm.productive s) J).1
  refine ⟨SkeletonIso.isShareVector_comp _
    (ChargedChartBijection.isShareVector_chartInv hγ' hQ hQpos hQsub), ?_⟩
  exact (SkeletonIso.chart_pullProdFun _ _ _).trans ((congrArg _
    (ChargedChartBijection.chart_chartInv hγ' hQ hQpos hQsub)).trans hrows.symm)

end Skeleton

end PricedGrammars
