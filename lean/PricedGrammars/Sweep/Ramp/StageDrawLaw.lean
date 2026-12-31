/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.Sweep.Ramp.CounterLawDoors

/-!
# The law of a size-class factor is a draw law

Let `G` be admissible with start `s` and `P = G.chart γ m` its pricing output. Fix a frontier
`J ≥ 1` and a class factor `f > 0` on the truncated sizes `min(|τ|, J)`. The law of the factor,
`ClassInvariantLaw.factorLaw` of the derivation law of `P` at the truncated size (mass
`f(min(|τ|, J))·P(τ) / Σ_k β(s, k)·f(k + 1)`), is the draw law of the rooted labelled copy whose
values are the states of the node counter (`Skeleton.nodeCounter`), whose weight table is
the counter's conditional table at `P`, and whose start law is `β(s, k)·f(k + 1)` normalised; the
tree total of the counter's transition-masked table at `⟨R, k⟩` is the class probability
`β(R, k)`.

## Main results

* `Skeleton.stage_drawLaw_theory` — for `G` admissible with start `s`, any share vector,
  any frontier `J ≥ 1` and any factor `f > 0`: the draw law above exists and equals the law of the
  factor, and the masked table's tree totals are the class probabilities.

## Modeling decisions

* The class of a derivation is its truncated size `min(|τ|, J)`; the node counter's state `k`
  is the class `k + 1`, so the start law reads the factor at `k + 1`
  (`TreeAutomaton.startLaw` at `k ↦ f(k + 1)`), and the factor enters the law of the factor as
  `c ↦ f(c)` on `ℕ∞` through `toNat`.
* The objects are those of `TreeAutomaton.drawLaw_startLaw_conditionalTable` at the node counter,
  whose accepting states are all states.

## Scope

The factor is assumed strictly positive at every class; factors vanishing on some class are not
treated. The statement is at the pricing output of an admissible grammar. The door share vector of
the live part's named law is not computed here, and the
rooted labelled copy is not identified here with the counter skeleton.

## Tags

size class, node counter, class factor, draw law, rooted labelled copy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open LabeledCopy TreeAutomaton

/-- **The law of a size-class factor is a draw law.** Let `G` be admissible with start `s` at the
charge `γ`, `P = G.chart γ m` its pricing output at a share vector `m`, `J ≥ 1` a frontier and
`f > 0` a class factor, and write `β(R, k)` for the probability under `P` that a derivation from `R`
evaluates to `k` in the node counter. The draw law of the node counter's conditional table at `P`,
completed at the root by the start law `β(s, k)·f(k + 1)` normalised, is the law of the factor `f`
on the truncated sizes; and the tree total of the node counter's transition-masked table at `⟨R, k⟩`
is `β(R, k)`. -/
theorem stage_drawLaw_theory {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask
            (rootTable G (fun _ => Fin J) s
              ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
              ((G.nodeCounter J).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr)),
      drawLaw G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((G.nodeCounter J).startLaw s (G.chart γ m) fun k => f ((k : ℕ) + 1))
            ((G.nodeCounter J).conditionalTable (G.chart γ m))) hr hQ =
        ClassInvariantLaw.factorLaw (G.derivationMeasure (G.chart γ m) hP s)
          (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
          (fun c => (f c.toNat).toNNReal) ∧
      ∀ (R : V) (k : Fin J),
        NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Fin J)
            ((G.nodeCounter J).maskedTable (G.chart γ m)) ⟨R, k⟩ =
          ENNReal.ofReal ((G.nodeCounter J).evalProb (G.chart γ m) R k) := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hN := (G.nodeCounter J).sum_evalProb_mul_accepting_pos hP hsub hpos
    (nodeCounter_not_isConstrainRefused (hadm.productive s) J)
    (f := fun k => f ((k : ℕ) + 1)) fun k _ => hf _
  obtain ⟨hr, hQ, -, hmass⟩ := (G.nodeCounter J).drawLaw_startLaw_conditionalTable hP hsub hpos
    s (fun k => hf _) hN
  refine ⟨hP, hr, hQ, Measure.ext_of_singleton fun τ => ?_,
    fun R k => (G.nodeCounter J).treeTotal_maskedTable hP hsub R k⟩
  have hf0 : ∀ n, 0 ≤ f n := fun n => (hf n).le
  have hZ := classNormalizer_truncatedSize_eq hP hsub s J hf0
  have hprob := ClassInvariantLaw.isProbabilityMeasure_factorLaw
    (G.derivationMeasure (G.chart γ m) hP s)
    (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
    (fun c => (f c.toNat).toNNReal) (by rw [hZ]; exact (ENNReal.ofReal_pos.2 hN).ne')
    (by rw [hZ]; exact ENNReal.ofReal_ne_top)
  rw [hmass τ, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
    toReal_factorLaw_singleton hP hsub hpos s J hf0 τ]
  obtain ⟨q₀, -, hτ⟩ := nodeCounter_isAcceptedBy J τ
  have hmin := (nodeCounter_evalState_eq_some_iff J τ q₀).1 hτ
  simp only [nodeCounter_accepting]
  rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ _) fun q _ hq => if_neg fun h =>
    hq (Option.some_injective _ (h.symm.trans hτ)), if_pos hτ, hmin]

end Skeleton

end PricedGrammars
