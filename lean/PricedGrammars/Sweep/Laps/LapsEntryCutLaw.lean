/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.Sweep.Laps.LapsEntryCut
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The labelled law below a spent node, cut at the entries: the factorisation, and the law of the
  cut with its independent pieces

Fix a proper subcritical law `P` of a grammar `G` and a setting `σ` of the decorated skeleton.
Start the labelled derivation law of the decorated skeleton's rows (`Laps.DecoratedSkeleton.rows`)
at a copy `⟨T, j⟩` whose label is spent (count `0` at a rule of a cyclic component) or unlabelled
(bit off at a rule of an acyclic component), and forget the labels. Below such a node the derivation
follows `P` down to the next entries into cyclic components other than the parent's, and each entry
restarts the forced law (`Laps.DecoratedSkeleton.forcedLaw`) from its own entry window. The module
states this twice: derivation by derivation, as a factorisation of point masses over the entry cut
(`Condensation.entryCut`); and at the level of events, as the law of the cut together with the
independence of the pieces hanging at its holes (`Condensation.entryPieces`).

## Main results

Point masses:

* `Laps.DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass` — for a proper subcritical
  `P`, at a rule `S` of a cyclic component, the decoration sum of a derivation
  from `S` averaged over the entry window of `S` is the forced point mass of that derivation.
* `Laps.DecoratedSkeleton.map_eraseValues_singleton` — for a proper subcritical `P` and every
  root label, the image law gives a derivation its decoration sum.
* `Laps.DecoratedSkeleton.map_eraseValues_singleton_eq_nodeProd_entryCut_mul` — for a proper
  subcritical `P`, any setting, and a spent or unlabelled root label: the image law at `τ` is
  `P`'s product over the entry cut of `τ` times the product, over the holes, of the forced point
  masses of the pieces.

The cut and its pieces:

* `Laps.DecoratedSkeleton.map_eraseValues_entryCut_pieces` — for a proper subcritical `P`, any
  setting, a spent or unlabelled root label and every fragment `β`: the cut's law under the
  labelled law with labels forgotten is `P`'s, and the event "the cut is `β` and the piece at
  every hole lies in its set" has mass `P{entryCut = β}` times the product over the holes of the
  forced masses of the sets.

## Modeling decisions

* **The law below a node.** The law below a node carrying the copy `⟨T, j⟩` is the labelled
  derivation law from `⟨T, j⟩` with the labels forgotten, an image measure on the derivations of
  `G` from `T`; it is the object `Laps.DecoratedSkeleton.forcedLaw` averages over the start label.
* **Holes sit at entries.** The product over the holes is the product over the entries. That every
  hole of a fragment of the cut's kind sits at an entry is another module's lemma
  (`BlockLift.Fragment.IsRefCut.exists_rel` of `LapsEntryCut`), used here.
* **The law of the cut** is read through preimages, `ν {τ | entryCut τ = β}`; no measurable
  structure on fragments is used.
* **The joint event** "cut `β`, pieces in `A`" is the set of derivations whose cut and pieces,
  as a filled fragment, equal `⟨β, g⟩` for some family `g` with `g S s ∈ A S s`. A fragment that
  is not the entry cut of any derivation gives the empty event on both sides. The passage from
  point masses of fillings to the mass of a rectangle of pieces is another module's lemma
  (`BlockLift.Fragment.measure_fill_image` of `FragmentCut`), used here.
* **Pricing coordinates.** Everything is read off the decorated skeleton's rows of `P` and the
  forced law they name; nothing here edits a row or a law.

## Scope

Every statement is at a spent or unlabelled root label only (apart from
`map_eraseValues_singleton`, which holds at every root label); at a positive count, or under the
reach bit, nothing is claimed about the cut. Properness and subcriticality of `P` are used:
subcriticality makes the labelled law, the base law and the forced laws probability laws, so that
point masses are the decoration sums. The independence of the pieces is stated as a product formula
for product events (rectangles in the holes), not as a statement about a product measure. No
witness grammar is built.

## Tags

entry cut, forced law, decorated skeleton, decoration sum, independence, cyclic component
-/

@[expose] public section
noncomputable section EntryCutPointMass

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton BlockLift Condensation ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **The hole factor is a forced point mass**: at a rule `S` of a cyclic component, the decoration
sum of a derivation from `S` averaged over the entry window of `S` is the mass the forced law from
`S` gives that derivation. Here `P` is proper and subcritical. -/
theorem ofReal_sum_entryFactor_mul_decorationMass (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {S : V} (hS : ¬ IsAcyclicComponent G S)
    (t : G.Derivation S) :
    ENNReal.ofReal (∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P t w) =
      σ.forcedLaw P hPp S {t} := by
  have he : ∀ w, 0 ≤ σ.entryFactor S w := fun w => labelWindow_nonneg _ _ _ _
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub]
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ =>
    mul_nonneg (he w) (decorationMass_nonneg hPp.1 _ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.ofReal_mul (he v), startLaw, if_neg hS]

/-- **The labelled law with labels forgotten gives a derivation its decoration sum**: for a
proper subcritical `P` and every root label. -/
theorem map_eraseValues_singleton (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {T : V} (j : σ.Label) (τ : G.Derivation T) :
    Measure.map (fun u : σ.replicate.Derivation ⟨T, j⟩ => (eraseValues u : G.Derivation T))
        (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨T, j⟩) {τ} =
      ENNReal.ofReal (σ.decorationMass P τ j) := by
  classical
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    SizeEquipartition.derivationMeasure_eq_tsum _ (isSubcriticalLaw_rows hPp hPsub),
    ← tsum_decorations hPp.1 τ j]
  refine tsum_congr fun u => ?_
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

/-- **Below a spent or unlabelled node the law follows `P` down to the next entries**: for a
proper subcritical `P`, the labelled law from a spent copy of a cyclic rule, or an unlabelled copy
of an acyclic rule, with labels forgotten, gives a derivation `τ` the product of `P` over the
entry cut of `τ` times, at each hole, the forced point mass of the piece below it from the hole's
rule. -/
theorem map_eraseValues_singleton_eq_nodeProd_entryCut_mul (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {T : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G T ∧ j.2 = false))
    (τ : G.Derivation T) :
    Measure.map (fun u : σ.replicate.Derivation ⟨T, j⟩ => (eraseValues u : G.Derivation T))
        (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨T, j⟩) {τ} =
      ENNReal.ofReal ((entryCut τ).nodeProd P) *
        ∏ S, ∏ s : (entryCut τ).Hole S, σ.forcedLaw P hPp S {entryPieces τ S s} := by
  have hnn : ∀ S (t : G.Derivation S),
      0 ≤ ∑ w : σ.Label, σ.entryFactor S w * σ.decorationMass P t w := fun S t =>
    Finset.sum_nonneg fun w _ => mul_nonneg (show 0 ≤ σ.entryFactor S w from
      labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hPp.1 _ _)
  rw [map_eraseValues_singleton hPp hPsub, decorationMass_eq_nodeProd_entryCut_mul hPp hj,
    ENNReal.ofReal_mul (Fragment.nodeProd_nonneg hPp.1 _),
    ENNReal.ofReal_prod_of_nonneg fun S _ => Finset.prod_nonneg fun s _ => hnn S _]
  refine congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
  rw [ENNReal.ofReal_prod_of_nonneg fun s _ => hnn S _]
  refine Finset.prod_congr rfl fun s _ => ofReal_sum_entryFactor_mul_decorationMass hPp hPsub ?_ _
  obtain ⟨_, h⟩ := (isRefCut_entryCut τ).exists_rel s
  exact h.1

end DecoratedSkeleton

end Laps

end PricedGrammars

end EntryCutPointMass

noncomputable section EntryCutPieces

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton BlockLift Condensation ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **Below a spent or unlabelled node the cut follows `P` and the pieces are independent forced
draws**: for a proper subcritical `P` and a spent copy of a cyclic rule, or an unlabelled copy of
an acyclic rule, the labelled law from that copy with labels forgotten gives the event "the entry
cut is `β`" the mass `P` gives it, and the event "the entry cut is `β` and the piece at every hole
lies in its set" the mass `P{entryCut = β}` times the product over the holes of the forced masses
of the sets. -/
theorem map_eraseValues_entryCut_pieces (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P)
    {T : V} {j : σ.Label}
    (hj : (¬ IsAcyclicComponent G T ∧ (j.1 : ℕ) = 0) ∨ (IsAcyclicComponent G T ∧ j.2 = false))
    (β : Fragment G T) :
    Measure.map (fun u : σ.replicate.Derivation ⟨T, j⟩ => (eraseValues u : G.Derivation T))
        (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨T, j⟩)
        {τ | entryCut τ = β} = G.derivationMeasure P hPp T {τ | entryCut τ = β} ∧
    ∀ A : ∀ S, β.Hole S → Set (G.Derivation S),
      Measure.map (fun u : σ.replicate.Derivation ⟨T, j⟩ => (eraseValues u : G.Derivation T))
          (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨T, j⟩)
          {τ | ∃ g : ∀ S, β.Hole S → G.Derivation S, (∀ S s, g S s ∈ A S s) ∧
            (⟨entryCut τ, entryPieces τ⟩ : FragmentFilling G T) = ⟨β, g⟩} =
        G.derivationMeasure P hPp T {τ | entryCut τ = β} *
          ∏ S, ∏ s : β.Hole S, σ.forcedLaw P hPp S (A S s) := by
  classical
  set μ := Measure.map (fun u : σ.replicate.Derivation ⟨T, j⟩ =>
    (eraseValues u : G.Derivation T))
    (σ.replicate.derivationMeasure (σ.rows P) (isProperLaw_rows hPp.1) ⟨T, j⟩)
  by_cases hβ : β.IsRefCut (IsEntryRef G)
  · have hE : ∀ A : ∀ S, β.Hole S → Set (G.Derivation S),
        {τ : G.Derivation T | ∃ g : ∀ S, β.Hole S → G.Derivation S, (∀ S s, g S s ∈ A S s) ∧
          (⟨entryCut τ, entryPieces τ⟩ : FragmentFilling G T) = ⟨β, g⟩} =
          β.fill '' {g | ∀ S s, g S s ∈ A S s} := by
      intro A
      ext τ
      constructor
      · rintro ⟨g, hg, he⟩
        refine ⟨g, hg, ?_⟩
        have := congrArg FragmentFilling.toDeriv he
        exact this.symm.trans (fill_entryCut τ)
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g, hg, entryCut_fill_of_isRefCut hβ g⟩
    have hcut : {τ : G.Derivation T | entryCut τ = β} =
        β.fill '' {g | ∀ S s, g S s ∈ (Set.univ : Set (G.Derivation S))} := by
      ext τ
      constructor
      · rintro rfl
        exact ⟨entryPieces τ, fun _ _ => Set.mem_univ _, fill_entryCut τ⟩
      · rintro ⟨g, -, rfl⟩
        exact congrArg Sigma.fst (entryCut_fill_of_isRefCut hβ g)
    have hμ : ∀ g, μ {β.fill g} = ENNReal.ofReal (β.nodeProd P) *
        ∏ S, ∏ s : β.Hole S, σ.forcedLaw P hPp S {g S s} := by
      intro g
      let F : FragmentFilling G T → ℝ≥0∞ := fun x =>
        ENNReal.ofReal (x.1.nodeProd P) * ∏ S, ∏ s : x.1.Hole S, σ.forcedLaw P hPp S {x.2 S s}
      have h1 : μ {β.fill g} = F ⟨entryCut (β.fill g), entryPieces (β.fill g)⟩ :=
        map_eraseValues_singleton_eq_nodeProd_entryCut_mul hPp hPsub hj _
      rw [h1, entryCut_fill_of_isRefCut hβ g]
    have hP : ∀ g, G.derivationMeasure P hPp T {β.fill g} = ENNReal.ofReal (β.nodeProd P) *
        ∏ S, ∏ s : β.Hole S, G.derivationMeasure P hPp S {g S s} := by
      intro g
      have hnn : ∀ S (t : G.Derivation S), 0 ≤ t.prob P := fun S t =>
        Derivation.prob_nonneg hPp.1 t
      simp_rw [RootConditioning.derivationMeasure_singleton G hPp hPsub]
      rw [Fragment.prob_fill, ENNReal.ofReal_mul (Fragment.nodeProd_nonneg hPp.1 _),
        ENNReal.ofReal_prod_of_nonneg fun S _ => Finset.prod_nonneg fun s _ => hnn S _]
      exact congrArg _ (Finset.prod_congr rfl fun S _ =>
        ENNReal.ofReal_prod_of_nonneg fun s _ => hnn S _)
    have hrows := isSubcriticalLaw_rows (σ := σ) hPp hPsub
    have hone : ∀ (m : ∀ S, Measure (G.Derivation S)), (∀ S, IsProbabilityMeasure (m S)) →
        ∏ S, ∏ _s : β.Hole S, m S Set.univ = 1 := fun m hm => by
      simp [measure_univ]
    have hPcut : G.derivationMeasure P hPp T {τ | entryCut τ = β} =
        ENNReal.ofReal (β.nodeProd P) := by
      rw [hcut, Fragment.measure_fill_image _ β _ _ hP,
        hone _ fun S => isProbabilityMeasure_derivationMeasure hPp hPsub S, mul_one]
    refine ⟨?_, fun A => ?_⟩
    · rw [hPcut, hcut, Fragment.measure_fill_image μ β _ _ hμ,
        hone _ fun S => isProbabilityMeasure_forcedLaw hPp S hrows, mul_one]
    · rw [hPcut, hE, Fragment.measure_fill_image μ β _ _ hμ]
  · have hcut : {τ : G.Derivation T | entryCut τ = β} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ (h : entryCut τ = β) => hβ (h ▸ isRefCut_entryCut τ)
    refine ⟨by rw [hcut, measure_empty, measure_empty], fun A => ?_⟩
    have hE : {τ : G.Derivation T | ∃ g : ∀ S, β.Hole S → G.Derivation S,
        (∀ S s, g S s ∈ A S s) ∧
          (⟨entryCut τ, entryPieces τ⟩ : FragmentFilling G T) = ⟨β, g⟩} = ∅ :=
      Set.eq_empty_of_forall_notMem fun τ ⟨g, _, he⟩ => by
        have h1 : entryCut τ = β := congrArg Sigma.fst he
        exact hβ (h1 ▸ isRefCut_entryCut τ)
    rw [hE, hcut, measure_empty, measure_empty, zero_mul]

end DecoratedSkeleton

end Laps

end PricedGrammars

end EntryCutPieces
