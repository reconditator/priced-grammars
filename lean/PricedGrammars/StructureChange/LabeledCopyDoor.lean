/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.StructureChange.LabeledCopyTotals

/-!
# The labelled-copy door: the named law on the live part, and the draw law

Let `G` be a grammar, `Φ` a family of nonempty finite value sets, `s` the start, and `ω` a table
on the rooted labelled copy `LabeledCopy.rootedCopy G Φ s`. The live part of `ω` is formed when
the root derives within the productions of positive weight; it keeps the copies reached from the
root through productions of positive weight whose every child can finish.

* **The door share vector.** A formed live part is productive; when the
  size-weighted total of `ω` read there is finite at the root, the table's named law on the live
  part (`LabeledCopy.liveRows`) is proper, strictly positive and subcritical, and at every positive
  charge of the live part exactly one share vector, the door share vector, prices to it.
* **The draw law.** For a weight table `ω` with start law `π` whose tree total
  `Z_ω` at the root is nonzero and whose size-weighted total there is finite — whatever copies of
  total zero it reaches through positive weight — the live part is formed and the draw law of `ω`
  (`LabeledCopy.drawLaw`) is a probability law on the derivations of `G` from `s`; it gives a
  derivation `τ` the mass `Σ Π ω / Z_ω(root)`, the sum over the derivations of the live part from
  the root forgetting to `τ`; the tree total at the root is `Σ_a π(a)·Z_ω(⟨s, a⟩)`; and its
  expected node count is finite and one less than the expected node count of the named law on the
  live part.

## Main results

* `LabeledCopy.productive_livePart` — a formed live part is productive.
* `LabeledCopy.door_liveRows` — on a formed live part with a size-weighted total finite at its
  root: productive, and the named law proper, strictly positive, subcritical and priced
  by exactly one share vector at every positive charge of the live part.
* `LabeledCopy.drawLaw_theory` — for a weight table with a nonzero tree total
  and a finite size-weighted total at the root: the live part is formed, and the draw law is a
  probability law, with the fibre-sum masses `Π ω / Z_ω(root)`, the root identity for `Z_ω(root)`,
  a finite expected node count, and that count plus one equal to the expected node count of the
  named law on the live part.

## Modeling decisions

* The live part is the restriction of the rooted labelled copy along the support of `ω`
  (`Skeleton.productiveSupport`); its formation is the binder of the live part. A copy reached
  through positive weight from which no derivation finishes is not kept, so nothing is assumed of
  the copies the root reaches.
* The draw law's two arguments (the formation of the live part, a proper named law) are
  existentials of `drawLaw_theory`; the formation comes from `Z_ω(root) ≠ 0`
  (`Skeleton.isMaskProductive_of_treeTotal_ne_zero`), the rest from `door_liveRows`.
* The size-weighted total of `drawLaw_theory` is that of `ω` at the root of the rooted labelled
  copy; it equals the one read on the live part (`LabeledCopy.sizeTotal_liveTable_liveStart`).
* Masses and expected node counts are in `[0, ∞]`; a weight-over-total ratio is read in `ℝ` and
  sent to `[0, ∞]` by `ENNReal.ofReal`. "Expected size minus one" is stated without truncated
  subtraction, as the draw law's expected node count plus one.

## Scope

`productive_livePart` and `door_liveRows` need only the formation of the live part
(and, for the door, a finite size-weighted total on it); `drawLaw_theory` needs a
weight table on the copy (nonnegative, its root row the start law), `Z_ω(root) ≠ 0` and a finite
size-weighted total at the root. Productivity, reachability or a positive charge on `G` are not
assumed. Nothing here identifies a draw law with a law defined elsewhere.

## Tags

rooted labelled copy, named law, live part, draw law, share vector, fibre sum
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (π : Φ s → ℝ)

/-- **A formed live part is productive.** -/
theorem productive_livePart (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    (livePart G Φ s ω hr).Productive :=
  (restrictToKept_isPreconditioned_productive _ _ hr).2

/-- **The labelled-copy door: the door share vector.** On a formed live part with a size-weighted
total finite at its root: the live part is productive, the table's named law on
the live part is proper, strictly positive and subcritical, and at every positive charge of the
live part exactly one share vector, the door share vector, prices to it. -/
theorem door_liveRows (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hsize : NamedLaw.sizeTotal (G := livePart G Φ s ω hr)
      (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) ≠ ⊤) :
    (livePart G Φ s ω hr).Productive ∧
    (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr) ∧
    (livePart G Φ s ω hr).IsPositiveLaw (liveRows G Φ s ω hr) ∧
    (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr) ∧
    ∀ γ : (livePart G Φ s ω hr).ProdFun, (livePart G Φ s ω hr).IsPositiveCharge γ →
      ∃! m, (livePart G Φ s ω hr).IsShareVector m ∧
        (livePart G Φ s ω hr).chart γ m = liveRows G Φ s ω hr := by
  have hprod' := productive_livePart G Φ s ω hr
  have hpos := liveTable_pos G Φ s ω hr
  obtain ⟨-, -, hP, hposL, hsub, hγ, -⟩ := NamedLaw.door hprod' hpos
    (NamedLaw.door_of_start hprod' (isPreconditioned_livePart G Φ s ω hr) hpos hsize)
  exact ⟨hprod', hP, hposL, hsub, hγ⟩

open Classical in
/-- **The draw law of the labelled-copy door.** For a weight table `ω` with
start law `π` whose tree total at the root is nonzero and whose size-weighted total there is
finite: the live part is formed, the named law on it is proper, and the draw law is a probability
law on the derivations of `G` from `s`; it gives `τ` the sum, over the derivations of the live part
from the root forgetting to `τ`, of their weight divided by the tree total at the root; that value
is `Σ_a π(a)·Z_ω(⟨s, a⟩)`; and its expected node count is finite, and plus one is the expected
node count of the named law on the live part. -/
theorem drawLaw_theory (ω : (rootedCopy G Φ s).ProdFun)
    (hω : IsWeightTableOn G Φ s π ω) (hZ : NamedLaw.treeTotal ω none ≠ 0)
    (hsize : NamedLaw.sizeTotal ω none ≠ ⊤) :
    ∃ (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
      (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr)),
      IsProbabilityMeasure (drawLaw G Φ s ω hr hQ) ∧
      (∀ τ : G.Derivation s, drawLaw G Φ s ω hr hQ {τ} =
        ∑' t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
          if liveForget G Φ s ω hr t = τ then
            ENNReal.ofReal (t.prob (liveTable G Φ s ω hr) /
              (NamedLaw.treeTotal ω none).toReal)
          else 0) ∧
      NamedLaw.treeTotal ω none =
        ∑ a : Φ s, ENNReal.ofReal (π a) * NamedLaw.treeTotal ω (some ⟨s, a⟩) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂drawLaw G Φ s ω hr hQ ≠ ⊤ ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂drawLaw G Φ s ω hr hQ + 1 =
        ∫⁻ t, (DerivationLaw.nodeCount t : ℝ≥0∞)
          ∂(livePart G Φ s ω hr).derivationMeasure (liveRows G Φ s ω hr)
            hQ (liveStart G Φ s ω hr) := by
  have hr := (rootedCopy G Φ s).isMaskProductive_of_treeTotal_ne_zero ω hZ
  have hsizeL : NamedLaw.sizeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) ≠ ⊤ := by
    rw [sizeTotal_liveTable_liveStart G Φ s ω hω.nonneg hr]
    exact hsize
  have hZeq : NamedLaw.treeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) =
      NamedLaw.treeTotal ω none :=
    treeTotal_supportTable ω hr (liveStart G Φ s ω hr)
  obtain ⟨hprod', -⟩ := door_liveRows G Φ s ω hr hsizeL
  have hpos := liveTable_pos G Φ s ω hr
  obtain ⟨-, hprob, hP, -, hsub, -, -⟩ := NamedLaw.door hprod' hpos
    (NamedLaw.door_of_start hprod' (isPreconditioned_livePart G Φ s ω hr) hpos hsizeL)
  have hμ := isProbabilityMeasure_derivationMeasure hP hsub (liveStart G Φ s ω hr)
  set μ := (livePart G Φ s ω hr).derivationMeasure (liveRows G Φ s ω hr) hP
    (liveStart G Φ s ω hr)
  have hmap : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂drawLaw G Φ s ω hr hP
      = ∫⁻ t, (DerivationLaw.nodeCount (liveForget G Φ s ω hr t) : ℝ≥0∞) ∂μ := by
    rw [drawLaw_eq_map, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  have hplus : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂drawLaw G Φ s ω hr hP + 1
      = ∫⁻ t, (DerivationLaw.nodeCount t : ℝ≥0∞) ∂μ := by
    have h1 := lintegral_add_right (μ := μ)
      (fun t => (DerivationLaw.nodeCount (liveForget G Φ s ω hr t) : ℝ≥0∞))
      (measurable_const (a := (1 : ℝ≥0∞)))
    rw [lintegral_const, measure_univ, mul_one] at h1
    rw [hmap, ← h1]
    refine lintegral_congr fun t => ?_
    rw [nodeCount_liveForget G Φ s ω hr t]
    push_cast
    rfl
  have hfin : ∫⁻ t, (DerivationLaw.nodeCount t : ℝ≥0∞) ∂μ ≠ ⊤ := by
    rw [lintegral_nodeCount_eq_expectedCharge_unitCharge _ hP hsub]
    exact ENNReal.ofReal_ne_top
  refine ⟨hr, hP, isProbabilityMeasure_drawLaw G Φ s ω hr hP hsub, fun τ => ?_,
    treeTotal_root G Φ s π hω, fun h => hfin ?_, hplus⟩
  · rw [drawLaw_singleton G Φ s ω hr hP hsub τ]
    refine tsum_congr fun t => ?_
    split_ifs
    · rw [hprob t, hZeq]
    · rfl
  · rw [← hplus, h, top_add]

end LabeledCopy

end PricedGrammars
