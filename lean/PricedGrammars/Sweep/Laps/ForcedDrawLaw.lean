/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.LabeledCopy
public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The forced law of a setting is a draw law

Let `G` be admissible with start `s` at the charge `γ`, and `P = G.chart γ m` its pricing output at
a share vector `m`. A setting `σ` of Laps (`Laps.DecoratedSkeleton`) labels every rule with the
values `σ.Label` and carries rows `σ.rows P` on the replicating duplication by the labels; its
forced law `σ.forcedLaw P` averages, over the start label with the weights `σ.startLaw s`, the image
under forgetting the labels of the derivation law of those rows. Since the rows are proper and
subcritical, their tree total is `1` at every copy, and the draw law of the rows completed at the
root by the start law is the forced law.

## Main results

* `Laps.DecoratedSkeleton.forced_drawLaw_theory` — for `G` admissible with start `s`, any share
  vector and any setting: the draw law of `σ.rows P` completed by `σ.startLaw s` exists and equals
  `σ.forcedLaw P`.

## Modeling decisions

* The rooted labelled copy has the labels `σ.Label` as values at every rule; its weight table is
  `LabeledCopy.rootTable` of `σ.rows P` with the start law at the root.
* The equality is proved through `LabeledCopy.drawLaw_rootTable`, which asks of the rows only a
  tree total `1` and a finite size-weighted total at the start copies of positive mass (the rows'
  tree total is `1` at every copy, and their expected node count is finite).

## Scope

The statement is at the pricing output of an admissible grammar. The door share vector of the live
part's named law is not computed here, and the rooted labelled copy is not identified
with the setting's skeleton `σ.skeleton`.

## Tags

Laps, forced law, draw law, decorated skeleton, rooted labelled copy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton LabeledCopy

/-- **The forced law is a draw law.** Let `G` be admissible with start `s` at the charge `γ`,
`P = G.chart γ m` its pricing output at a share vector `m`, and `σ` a setting. The draw law of the
setting's rows at `P`, completed at the root by the start law `σ.startLaw s`, is the forced law
`σ.forcedLaw P`. -/
theorem forced_drawLaw_theory {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (σ : Laps.DecoratedSkeleton G) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
          ((rootedCopy G (fun _ => σ.Label) s).supportMask
            (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr)),
      drawLaw G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr hQ =
        σ.forcedLaw (G.chart γ m) hP s := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hrows := isProperLaw_rows (σ := σ) hP.1
  have hrsub := σ.isSubcriticalLaw_rows hP hsub
  have hZ1 : ∀ x, NamedLaw.treeTotal (σ.rows (G.chart γ m)) x = 1 := fun x => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
      tsum_ofReal_prob_eq_one hrows hrsub]
  obtain ⟨hr, hQ, -, hmass⟩ := drawLaw_rootTable G (fun _ => σ.Label) s (σ.startLaw s)
    (σ.startLaw_nonneg s) (σ.sum_startLaw s) hrows.1 (fun _ _ => hZ1 _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows hrsub _)
  refine ⟨hP, hr, hQ, Measure.ext_of_singleton fun τ => ?_⟩
  rw [hmass τ, forcedLaw_singleton hP hrsub τ]

end DecoratedSkeleton

end Laps

end PricedGrammars
