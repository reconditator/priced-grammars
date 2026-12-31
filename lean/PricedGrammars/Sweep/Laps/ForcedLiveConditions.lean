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
# The entry conditions of the labelled-copy door for the rows of a setting

Let `G` be admissible with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`,
and `σ` a setting of Laps (`Laps.DecoratedSkeleton`), whose rows `σ.rows P` live on the replicating
duplication of `G` by the labels `σ.Label`. Completed at the root of the rooted labelled copy by
the start law `σ.startLaw s`, these rows meet the hypotheses of the labelled-copy door
(`LabeledCopy.door_liveRows`): the start law sums to one, every copy the root reaches through
productions of positive weight of the completed table has a nonzero tree total, and the live part
is formed, with a finite size-weighted total of its live table from the live start.

## Main results

* `Laps.DecoratedSkeleton.forced_liveConditions` — the three conditions, for every admissible
  grammar, share vector and setting.

## Modeling decisions

* Since the rows of a setting at a proper subcritical law are proper and subcritical, their tree
  total is one at every copy, so the closure set fed to `LabeledCopy.liveConditions_rootTable`
  is the set of all copies.
* The two last conditions are stated in the form `LabeledCopy.liveConditions_rootTable` gives
  them: the reach is `CountFlow.UsedReaches` along the support of the completed table, and the
  size-weighted total is that of the live part, whose formation is the existential.

## Scope

The result is at the pricing output of an admissible grammar at a share vector; it says nothing
about the draw law itself (that is `Laps.DecoratedSkeleton.forced_drawLaw_theory`).

## Tags

Laps, setting, forced law, rooted labelled copy, live part, size-weighted total
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton LabeledCopy

/-- **The entry conditions of the labelled-copy door for the forced law.** Let `G` be admissible
with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`, and `σ` a setting. The
start law sums to one; the setting's rows at `P`, completed at the root by the start law, have a
nonzero tree total at every copy the root reaches through productions of positive weight; and the
live part is formed, with a finite size-weighted total of its live table from the live start. -/
theorem forced_liveConditions {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (σ : Laps.DecoratedSkeleton G) :
    ∑ v, σ.startLaw s v = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => σ.Label) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) T) none x →
      NamedLaw.treeTotal
        (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => σ.Label) s).IsMaskProductive
        ((rootedCopy G (fun _ => σ.Label) s).supportMask
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr)
        (liveStart G (fun _ => σ.Label) s
          (rootTable G (fun _ => σ.Label) s (σ.startLaw s) (σ.rows (G.chart γ m))) hr) ≠ ⊤ := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hrows := isProperLaw_rows (σ := σ) hP.1
  have hrsub := σ.isSubcriticalLaw_rows hP hsub
  have hZ1 : ∀ x, NamedLaw.treeTotal (σ.rows (G.chart γ m)) x = 1 := fun x => by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hrows.1,
      tsum_ofReal_prob_eq_one hrows hrsub]
  exact ⟨σ.sum_startLaw s, liveConditions_rootTable G (fun _ => σ.Label) s (σ.startLaw s)
    (σ.startLaw_nonneg s) (σ.sum_startLaw s) hrows.1 Set.univ
    (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun x _ => by rw [hZ1]; exact one_ne_zero) (fun _ _ => hZ1 _)
    (fun _ _ => tsum_nodeCount_mul_ofReal_prob_ne_top hrows hrsub _)⟩

end DecoratedSkeleton

end Laps

end PricedGrammars
