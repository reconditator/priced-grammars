/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FiniteTypeExtinction
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
public import PricedGrammars.Countable.BoundedBlocks
import PricedGrammars.Classical.NonnegMatrix.LinearCertificates

/-!
# The readings of the (rule, delay) process at bounded blocks

With bounded blocks at a finite rule set `V₀` of depth at most `n₀`
(`PricedGrammars.CountableSkeleton.HasBoundedBlocks`), the holes of the pieces carry labels in the
finite set `V₀ × {0, …, n₀}` (`PricedGrammars.CountableSkeleton.RuleDelayLabel`). Every proper
law then gives a finite-type Galton–Watson process of (rule, delay) labels
(`PricedGrammars.CountableSkeleton.ruleDelayOffspringLaw`), with a real mean matrix under boundedly
many references per production (`PricedGrammars.CountableSkeleton.ruleDelayMeanMatrix`), whose
extinction vector is the vector of finishing probabilities of the law on `V₀`. The finite-type
finishing criterion and the linear certificates then read on that matrix.

## Main definitions

* `PricedGrammars.CountableSkeleton.RuleDelayLabel`,
  `PricedGrammars.CountableSkeleton.ruleDelayLabelEmbed` — the finite label set and its reading as
  pairs.
* `PricedGrammars.CountableSkeleton.ruleDelayOffspringLaw` — the offspring laws of the labels.
* `PricedGrammars.CountableSkeleton.ruleDelayMeanMatrix` — their mean matrix in `ℝ`.

## Main results

Rules of a countable type, bounded blocks at the finite `V₀`, a proper law `Q`.

* `PricedGrammars.CountableSkeleton.ruleDelay_readings_of_hasBoundedBlocks` (at most `bd` references
  per production, `V₀` nonempty) — the readings whole: the real mean matrix; the extinction vector
  is the vector of finishing probabilities; the finishing criterion in both cases below; the gap
  certificate; the subinvariance certificate at an irreducible matrix.
* `PricedGrammars.CountableSkeleton.extinctionVector_ruleDelayOffspringLaw` — the extinction
  vector at `(R, d)` is the finishing probability from `R` (no boundedly many references per
  production needed);
  `PricedGrammars.CountableSkeleton.extinctionVector_ruleDelayOffspringLaw_eq_one_iff`.
* `PricedGrammars.CountableSkeleton.forall_extinctionVector_eq_one_iff_of_not_isFinalSet`
  (boundedly many references per production; the process has no final set) and
  `PricedGrammars.CountableSkeleton.forall_extinctionVector_eq_one_iff_of_pos` (boundedly many
  references per production; every rule of `V₀` finishes with positive probability) — every rule of
  `V₀` finishes with probability one iff the spectral radius of the (rule, delay) mean matrix is at
  most one.
* `PricedGrammars.CountableSkeleton.hasMeanMatrix_ruleDelayMeanMatrix` — boundedly many references
  per production give the real mean matrix.
* `PricedGrammars.CountableSkeleton.pieceChildren_ruleDelay_eq`,
  `PricedGrammars.CountableSkeleton.ae_mem_range_ruleDelayLabelEmbed`,
  `PricedGrammars.CountableSkeleton.isProbabilityMeasure_ruleDelayOffspringLaw` — the labels do
  not depend on the root rule read at the empty address; the holes are labelled in the finite set
  almost surely; the offspring laws are probability measures.

## Modeling decisions

* The finishing criterion is the finite-type theorem of `MultitypeGaltonWatson` read through the
  bridge `MarkedGaltonWatson.extinctionVector_offspringLawComp`; it is stated for every rule of
  `V₀` at once (the finite-type theorem's form), not for the start alone.
* The parameter `s` of `ruleDelayOffspringLaw` is the root rule read by `ruleDelay` at the empty
  address, which is never a hole; the law does not depend on it
  (`PricedGrammars.CountableSkeleton.pieceChildren_ruleDelay_eq`).
* `ruleDelayMeanMatrix` reads an infinite mean as `0`; under boundedly many references per
  production no mean is infinite.

## Scope

* The criterion is stated for all rules of `V₀`; a criterion for the finishing of the start alone is
  not stated.
* The subinvariance certificate is proved at an irreducible matrix only; its per-class form, and
  the classification into safe, critical and supercritical classes, are not stated.
* The readings that name productions or rows are not treated.

## Tags

bounded blocks, delay, multitype branching process, extinction criterion, spectral radius,
linear feasibility
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The (rule, delay) labels of the delays at most `n₀` at a finite rule set `V₀`, as a finite
type. -/
abbrev RuleDelayLabel (V₀ : Finset V) (n₀ : ℕ) : Type _ := V₀ × Fin (n₀ + 1)

/-- A (rule, delay) label read as a pair. -/
def ruleDelayLabelEmbed {V₀ : Finset V} {n₀ : ℕ} (t : RuleDelayLabel V₀ n₀) : V × ℕ :=
  (t.1.1, t.2.1)

theorem ruleDelayLabelEmbed_injective {V₀ : Finset V} {n₀ : ℕ} :
    Function.Injective (ruleDelayLabelEmbed (V₀ := V₀) (n₀ := n₀)) := by
  rintro ⟨⟨R, hR⟩, ⟨d, hd⟩⟩ ⟨⟨R', hR'⟩, ⟨d', hd'⟩⟩ h
  simp only [ruleDelayLabelEmbed, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The children of a piece by (rule, delay) do not depend on the root rule read at the empty
address. -/
theorem pieceChildren_ruleDelay_eq (A : Set V) (R R' : V) :
    pieceChildren (P := G.Production) A G.mult (ruleDelay R) =
      pieceChildren A G.mult (ruleDelay R') := by
  funext w t
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨v, S, i, rfl, -⟩ := (mem_holeFinset.1 hu).2
  simp only [ruleDelay, typeAt_append]
  rfl

/-- **The (rule, delay) offspring law** of a proper law at bounded blocks: the law of the vector
counting the holes of the piece from `R` by (rule, delay), for the label `(R, d)`. -/
def ruleDelayOffspringLaw (Q : G.ProperLaw) (V₀ : Finset V) (n₀ : ℕ) (s : V) :
    RuleDelayLabel V₀ n₀ → Measure (RuleDelayLabel V₀ n₀ → ℕ) :=
  offspringLawComp (fun w : V × ℕ =>
      MarkedGaltonWatson.treeLaw (killedChildren (V₀ : Set V) G.mult) Q.productionMeasure w.1)
    ruleDelayLabelEmbed (pieceChildren (V₀ : Set V) G.mult (ruleDelay s))

/-- **The (rule, delay) mean matrix**: the mean number of holes with label `t'` of the piece of
label `t`, in `ℝ` (`0` where the mean is infinite, which boundedly many references per production
exclude). -/
def ruleDelayMeanMatrix (Q : G.ProperLaw) (V₀ : Finset V) (n₀ : ℕ) (s : V) :
    Matrix (RuleDelayLabel V₀ n₀) (RuleDelayLabel V₀ n₀) ℝ :=
  fun t t' => (MultitypeGaltonWatson.lmeanMatrix (ruleDelayOffspringLaw Q V₀ n₀ s) t t').toReal

variable [Countable V] {V₀ : Finset V} {n₀ : ℕ}

/-- **The (rule, delay) offspring laws are probability measures**: at every proper law `Q`, finite
rule set `V₀`, delay bound `n₀`, start `s` and label `t`. -/
theorem isProbabilityMeasure_ruleDelayOffspringLaw (Q : G.ProperLaw) (s : V)
    (t : RuleDelayLabel V₀ n₀) : IsProbabilityMeasure (ruleDelayOffspringLaw Q V₀ n₀ s t) := by
  have := isProbabilityMeasure_treeLaw ((measurableChildren_mult (G := G)).killedChildren
    (V₀ : Set V)) Q.productionMeasure (ruleDelayLabelEmbed t).1
  have hm : Measurable fun x : LabeledTree V G.Production =>
      (⇑(pieceChildren (V₀ : Set V) G.mult (ruleDelay s) (ruleDelayLabelEmbed t) x) :
        V × ℕ → ℕ) :=
    measurable_pi_lambda _ fun S =>
      measurableChildren_pieceChildren measurableChildren_mult _ _ S
  have : IsProbabilityMeasure (offspringLaw (pieceChildren (V₀ : Set V) G.mult (ruleDelay s))
      (fun w : V × ℕ => MarkedGaltonWatson.treeLaw (killedChildren (V₀ : Set V) G.mult)
        Q.productionMeasure w.1) (ruleDelayLabelEmbed t)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  exact Measure.isProbabilityMeasure_map
    (measurable_pi_lambda _ fun t' => measurable_pi_apply _).aemeasurable

/-- Under bounded blocks the piece of label `t` has all its holes labelled in the finite type,
almost surely. -/
theorem ae_mem_range_ruleDelayLabelEmbed (hB : G.HasBoundedBlocks (V₀ : Set V) n₀)
    (Q : G.ProperLaw) (s : V) (t : RuleDelayLabel V₀ n₀) :
    ∀ᵐ y ∂MarkedGaltonWatson.treeLaw (killedChildren (V₀ : Set V) G.mult) Q.productionMeasure
        (ruleDelayLabelEmbed t).1,
      ∀ S, pieceChildren (V₀ : Set V) G.mult (ruleDelay s) (ruleDelayLabelEmbed t) y S ≠ 0 →
        S ∈ Set.range (ruleDelayLabelEmbed (V₀ := V₀) (n₀ := n₀)) := by
  have hc' := measurableChildren_pieceChildren (A := (V₀ : Set V))
    (measurableChildren_mult (G := G)) (ruleDelay s)
  have hset : MeasurableSet {y : LabeledTree V G.Production | ∀ S,
      pieceChildren (V₀ : Set V) G.mult (ruleDelay s) (ruleDelayLabelEmbed t) y S ≠ 0 →
        S ∈ Set.range (ruleDelayLabelEmbed (V₀ := V₀) (n₀ := n₀))} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun S => ?_
    by_cases hS : S ∈ Set.range (ruleDelayLabelEmbed (V₀ := V₀) (n₀ := n₀))
    · simp [hS]
    · convert (hc' (ruleDelayLabelEmbed t) S) (measurableSet_singleton (0 : ℕ)) using 1
      ext y
      simp [hS]
  rw [MarkedGaltonWatson.treeLaw, ae_map_iff
    (measurable_tree ((measurableChildren_mult (G := G)).killedChildren _) _).aemeasurable hset]
  refine ae_of_all _ fun ω S hS => ?_
  obtain ⟨h1, h2⟩ := mem_of_mem_support_pieceChildren hB _ s _ ω (Finsupp.mem_support_iff.2 hS)
  exact ⟨(⟨S.1, h1⟩, ⟨S.2, by omega⟩), rfl⟩

/-- **The extinction vector of the (rule, delay) offspring law is the vector of finishing
probabilities**: under bounded blocks, the finite-type process of (rule, delay) labels started from
`(R, d)` dies out with the probability that a derivation from `R` finishes. -/
theorem extinctionVector_ruleDelayOffspringLaw (hB : G.HasBoundedBlocks (V₀ : Set V) n₀)
    (Q : G.ProperLaw) (s : V) (t : RuleDelayLabel V₀ n₀) :
    MultitypeGaltonWatson.extinctionVector (ruleDelayOffspringLaw Q V₀ n₀ s) t =
      (G.extinctionVector Q.rows t.1.1).toReal := by
  have hμ' : ∀ w : V × ℕ, IsProbabilityMeasure (MarkedGaltonWatson.treeLaw
      (killedChildren (V₀ : Set V) G.mult) Q.productionMeasure w.1) := fun w =>
    isProbabilityMeasure_treeLaw ((measurableChildren_mult (G := G)).killedChildren _) _ _
  rw [ruleDelayOffspringLaw, extinctionVector_offspringLawComp _ ruleDelayLabelEmbed_injective
    (measurableChildren_pieceChildren measurableChildren_mult _)
    (fun t => ae_mem_range_ruleDelayLabelEmbed hB Q s t),
    markArrayLaw_extinct_pieceChildren Q.productionMeasure measurableChildren_mult
      (κ := Prod.fst) (fst_ruleDelay_append s) _
      (ae_of_all _ fun ω u _ _ => mem_extinct_killedChildren hB _ _),
    ← productionArrayLaw_extinct]
  rfl

/-- **Boundedly many references per production give the (rule, delay) process a real mean matrix.**
Here `G` has bounded blocks at `V₀`, of depth at most `n₀`. -/
theorem hasMeanMatrix_ruleDelayMeanMatrix (hB : G.HasBoundedBlocks (V₀ : Set V) n₀) {bd : ℕ}
    (hbd : G.RefsBoundedBy bd) (Q : G.ProperLaw) (s : V) :
    MultitypeGaltonWatson.HasMeanMatrix (ruleDelayOffspringLaw Q V₀ n₀ s)
      (ruleDelayMeanMatrix Q V₀ n₀ s) := by
  have hfin : ∀ t t', MultitypeGaltonWatson.lmeanMatrix (ruleDelayOffspringLaw Q V₀ n₀ s) t t'
      ≠ ⊤ := by
    intro t t'
    rw [ruleDelayOffspringLaw, lmeanMatrix_offspringLawComp _
      (measurableChildren_pieceChildren measurableChildren_mult _), MarkedGaltonWatson.treeLaw,
      lintegral_map (f := fun x : LabeledTree V G.Production => ((pieceChildren (V₀ : Set V)
          G.mult (ruleDelay s) (ruleDelayLabelEmbed t) x (ruleDelayLabelEmbed t') : ℕ) : ℝ≥0∞))
        (g := tree (killedChildren (V₀ : Set V) G.mult) (ruleDelayLabelEmbed t).1)
        ((measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp
          (measurableChildren_pieceChildren measurableChildren_mult _ _ _))
        (measurable_tree ((measurableChildren_mult (G := G)).killedChildren _) _)]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ((∑ d ∈ Finset.range (n₀ + 2), bd ^ d : ℕ) : ℝ≥0∞)
      ∂Q.productionArrayLaw) (by simp) (lintegral_mono fun ω => ?_)
    exact Nat.cast_le.2 ((Finsupp.le_degree (ruleDelayLabelEmbed t') _).trans
      (degree_pieceChildren_le hB hbd _ (ruleDelay s) (ruleDelayLabelEmbed t) ω))
  exact ⟨fun _ _ => ENNReal.toReal_nonneg, fun t t' =>
    (ENNReal.ofReal_toReal (hfin t t')).symm⟩

/-- The (rule, delay) process dies out from every label exactly when every rule of `V₀` finishes
with probability one. Here `G` has bounded blocks at `V₀`, of depth at most `n₀`. -/
theorem extinctionVector_ruleDelayOffspringLaw_eq_one_iff
    (hB : G.HasBoundedBlocks (V₀ : Set V) n₀) (Q : G.ProperLaw) (s : V) :
    MultitypeGaltonWatson.extinctionVector (ruleDelayOffspringLaw Q V₀ n₀ s) = 1 ↔
      ∀ R ∈ V₀, G.extinctionVector Q.rows R = 1 := by
  simp only [funext_iff, Pi.one_apply, extinctionVector_ruleDelayOffspringLaw hB Q s,
    ENNReal.toReal_eq_one_iff]
  exact ⟨fun h R hR => h (⟨R, hR⟩, 0), fun h t => h t.1.1 t.1.2⟩

/-- **The finishing criterion at bounded blocks, non-singular case**: with bounded blocks at a
finite `V₀` and boundedly many references per production, if the (rule, delay) process has no final
set (no set of labels in which every piece has almost surely exactly one hole), every rule of `V₀`
finishes with probability one iff the spectral radius of the (rule, delay) mean matrix is at most
one. -/
theorem forall_extinctionVector_eq_one_iff_of_not_isFinalSet [DecidableEq V]
    (hB : G.HasBoundedBlocks (V₀ : Set V) n₀) {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) (s : V)
    (hns : ∀ C, ¬ MultitypeGaltonWatson.IsFinalSet (ruleDelayOffspringLaw Q V₀ n₀ s) C) :
    (∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
      spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) ≤ 1 := by
  have := isProbabilityMeasure_ruleDelayOffspringLaw (V₀ := V₀) (n₀ := n₀) Q s
  rw [← extinctionVector_ruleDelayOffspringLaw_eq_one_iff hB Q s]
  exact (hasMeanMatrix_ruleDelayMeanMatrix hB hbd Q s).extinctionVector_eq_one_iff hns

/-- **The finishing criterion at bounded blocks, when every core rule can finish**: with bounded
blocks at a finite `V₀` and boundedly many references per production, if every rule of `V₀` finishes
with positive probability, every rule of `V₀` finishes with probability one iff the spectral radius
of the (rule, delay) mean matrix is at most one. -/
theorem forall_extinctionVector_eq_one_iff_of_pos [DecidableEq V]
    (hB : G.HasBoundedBlocks (V₀ : Set V) n₀) {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) (s : V) (hpos : ∀ R ∈ V₀, 0 < G.extinctionVector Q.rows R) :
    (∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
      spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) ≤ 1 := by
  have := isProbabilityMeasure_ruleDelayOffspringLaw (V₀ := V₀) (n₀ := n₀) Q s
  have hM := hasMeanMatrix_ruleDelayMeanMatrix hB hbd Q s
  rw [← extinctionVector_ruleDelayOffspringLaw_eq_one_iff hB Q s,
    MultitypeGaltonWatson.extinctionVector_eq_one_iff_of_pos hM.hasMeanMatrixWhereFinite
      fun t => ?_]
  · refine ⟨fun h => h.2, fun h => ⟨fun a b hab => ?_, h⟩⟩
    rw [hM.lmeanMatrix_eq_map] at hab
    exact absurd hab ENNReal.ofReal_ne_top
  · rw [extinctionVector_ruleDelayOffspringLaw hB Q s]
    exact ENNReal.toReal_pos (hpos _ t.1.2).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (G.extinctionVector_le_one _ _))

/-- **The readings of the (rule, delay) process at bounded blocks**: with bounded blocks at a
finite `V₀`, at most `bd` references per production and a proper law `Q`: the finite-type process of
(rule, delay) labels has the real mean matrix `ruleDelayMeanMatrix` and dies out from `(R, d)`
with the probability that a derivation from `R` finishes; every rule of `V₀` finishes with
probability one iff the spectral radius of that matrix is at most one, both when the process has
no final set and when every rule of `V₀` can finish; the radius is below one iff the gap system
`{y ≥ 0, y − M y ≥ 𝟙}` is feasible, and at an irreducible matrix it is at most one iff the
subinvariance system `{y ≥ 𝟙, M y ≤ y}` is. -/
theorem ruleDelay_readings_of_hasBoundedBlocks [DecidableEq V] [Nonempty V₀]
    (hB : G.HasBoundedBlocks (V₀ : Set V) n₀) {bd : ℕ} (hbd : G.RefsBoundedBy bd)
    (Q : G.ProperLaw) (s : V) :
    MultitypeGaltonWatson.HasMeanMatrix (ruleDelayOffspringLaw Q V₀ n₀ s)
        (ruleDelayMeanMatrix Q V₀ n₀ s) ∧
      (∀ t, MultitypeGaltonWatson.extinctionVector (ruleDelayOffspringLaw Q V₀ n₀ s) t =
        (G.extinctionVector Q.rows t.1.1).toReal) ∧
      ((∀ C, ¬ MultitypeGaltonWatson.IsFinalSet (ruleDelayOffspringLaw Q V₀ n₀ s) C) →
        ((∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
          spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) ≤ 1)) ∧
      ((∀ R ∈ V₀, 0 < G.extinctionVector Q.rows R) →
        ((∀ R ∈ V₀, G.extinctionVector Q.rows R = 1) ↔
          spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) ≤ 1)) ∧
      (spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) < 1 ↔
        ∃ y : RuleDelayLabel V₀ n₀ → ℝ, (∀ i, 0 ≤ y i) ∧
          ∀ i, 1 ≤ y i - (ruleDelayMeanMatrix Q V₀ n₀ s).mulVec y i) ∧
      ((ruleDelayMeanMatrix Q V₀ n₀ s).IsIrreducible →
        (spectralRadius ℂ ((ruleDelayMeanMatrix Q V₀ n₀ s).map Complex.ofReal) ≤ 1 ↔
          ∃ y : RuleDelayLabel V₀ n₀ → ℝ, (∀ i, 1 ≤ y i) ∧
            ∀ i, (ruleDelayMeanMatrix Q V₀ n₀ s).mulVec y i ≤ y i)) :=
  ⟨hasMeanMatrix_ruleDelayMeanMatrix hB hbd Q s, extinctionVector_ruleDelayOffspringLaw hB Q s,
    forall_extinctionVector_eq_one_iff_of_not_isFinalSet hB hbd Q s,
    forall_extinctionVector_eq_one_iff_of_pos hB hbd Q s,
    Matrix.spectralRadius_lt_one_iff_exists_gap fun _ _ => ENNReal.toReal_nonneg,
    Matrix.spectralRadius_le_one_iff_exists_subinvariant fun _ _ => ENNReal.toReal_nonneg⟩

end CountableSkeleton

end PricedGrammars
