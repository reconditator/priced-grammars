/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.Classical.InformationTheory.ClassInvariantSizeUniform

/-!
# A base uniform within every size makes every stage law of the ramp uniform within every size

A law `Q` on a set of outcomes with a size map `sz` is *uniform within every size* when any two
outcomes of the same size carry the same point mass: `sz τ = sz τ' → Q{τ} = Q{τ'}`. For laws on
the derivations of a grammar, with the node count as the size, these are the laws under which, at
every size, every derivation of that size is equally likely (the flat laws).

Every stage law of the ramp lies in the closure of the size-invariant family of its base: it is
the law `Q{τ} = Z_f⁻¹·f(c(τ))·P{τ}` of a class factor `f`, the class `c(τ)` read off the size of
`τ` (the size itself, or the size truncated at a level), or it is the base itself (the junk value
of a projection that does not exist). Within a size every such law is the base times one constant,
so a base uniform within every size gives a stage law uniform within every size, at every stage,
for every repeat measure, budget, tolerance, clock and ratio cap.

## Main results

* `Ramp.minimizer_singleton_eq_of_sizeUniform`,
  `Ramp.leastReadingProjection_singleton_eq_of_sizeUniform`,
  `Ramp.truncatedProjection_singleton_eq_of_sizeUniform` — the ramp at a strength over such a
  class map, the least-reading projection over the size, and the truncated ramp at every level,
  are uniform within every size when the base is.
* `Ramp.stageLawStep_singleton_eq_of_sizeUniform`, `Ramp.stageLaws_singleton_eq_of_sizeUniform` —
  the stage law against every history, and every stage law of the sweep `Ramp.stageLaws`.
* `CappedRamp.stageLawStep_singleton_eq_of_sizeUniform`,
  `CappedRamp.stageLaws_singleton_eq_of_sizeUniform` — the same for the sweep at every ratio cap,
  `CappedRamp.stageLaws`.
* `Skeleton.rampStageLaws_singleton_eq_of_sizeUniform`,
  `Skeleton.cappedRampStageLaws_singleton_eq_of_sizeUniform` — on the derivations of every
  grammar from every start, with the node count as the size: for every probability base uniform
  within every size, every stage law of either sweep is uniform within every size;
  `Skeleton.rampStageLaws_sizeUniform` — the two together.

## Modeling decisions

* **The class-invariant facts.** That a law of a class factor over a class map reading only the
  size keeps uniformity within sizes is
  `ClassInvariantLaw.factorLaw_singleton_eq_of_sizeUniform`, in
  `PricedGrammars.Classical.InformationTheory.ClassInvariantSizeUniform`.

* **Uniform within every size, inline.** The property is written as the implication
  `sz τ = sz τ' → Q{τ} = Q{τ'}` on point masses, the form `Skeleton.rampFlatBase_sizeUniform_le`
  reads; no predicate is introduced. On the derivations of a grammar each size holds finitely
  many derivations, so this is the statement that the within-size law `Q(· | n)` is uniform
  wherever `Q` charges the size `n`.
* **The stage laws.** The stage laws are `Ramp.stageLaws` and
  `CappedRamp.stageLaws`, each stage the truncated ramp at its frontier and least strength, or the
  least-reading projection onto the closure of the size family; both are chosen laws with the
  base as their junk value, and the results hold through the junk branches as well.
* **Every base.** The base is any probability law on outcomes with measurable singletons; the
  grammar forms take any probability law on the derivations from the start. Safety (properness,
  positivity, subcriticality) is not read: the conclusion holds for every base uniform within
  every size, the flat laws among them.
* **Laws named, not built.** The stage laws are named by their extremal properties; nothing here
  edits a probability, and no share vector is formed.

## Scope

The statements are about point masses only; they say nothing about the size law of a stage law
(which the ramp moves) or about how the stage laws are drawn. Uniformity within sizes is carried
from the base to the stage law; a base that is not uniform within every size is not treated. The
forced laws of Laps are not stage laws of the ramp and are not covered; they need not be uniform
within every size at a base that is (the witness module
`PricedGrammars.Witness.LapsForcedSizeUniformWitness`).

## Tags

ramp, stage law, size-invariant family, uniform within every size, flat law
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] {ι κ : Type*}

/-- **The ramp at a strength keeps uniformity within sizes**: over a class map reading only the
size, the chosen minimiser (or the base, when there is none) is uniform within every size when the
probability base is. -/
theorem minimizer_singleton_eq_of_sizeUniform {P : ProbabilityMeasure T} {sz : T → ℕ}
    {cls : T → ι} (hcls : ∀ τ τ', sz τ = sz τ' → cls τ = cls τ')
    (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) {τ τ' : T}
    (h : sz τ = sz τ') :
    (minimizer P cls R F m lam : Measure T) {τ} = (minimizer P cls R F m lam : Measure T) {τ'} := by
  classical
  unfold minimizer
  split_ifs with hex
  · exact hex.choose_spec.1.singleton_eq_of_sizeUniform hcls hP h
  · exact hP τ τ' h

/-- **The least-reading projection keeps uniformity within sizes**: the chosen projection onto the
closure of the size family (or the base, when there is none) is uniform within every size when the
probability base is. -/
theorem leastReadingProjection_singleton_eq_of_sizeUniform {P : ProbabilityMeasure T}
    {sz : T → ℕ} (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) {τ τ' : T} (h : sz τ = sz τ') :
    (leastReadingProjection P sz R F m : Measure T) {τ} =
      (leastReadingProjection P sz R F m : Measure T) {τ'} := by
  classical
  unfold leastReadingProjection
  split_ifs with hex
  · exact hex.choose_spec.1.singleton_eq_of_sizeUniform (fun _ _ h => h) hP h
  · exact hP τ τ' h

/-- **The truncated ramp keeps uniformity within sizes**: at every level and every strength it is
uniform within every size when the probability base is. -/
theorem truncatedProjection_singleton_eq_of_sizeUniform {P : ProbabilityMeasure T}
    {sz : T → ℕ} (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (J : ℕ∞) (R : RepeatMeasure T) (F : DrawFamily T κ) (m : ℕ) (lam : ℝ≥0) {τ τ' : T}
    (h : sz τ = sz τ') :
    (truncatedProjection P sz J R F m lam : Measure T) {τ} =
      (truncatedProjection P sz J R F m lam : Measure T) {τ'} :=
  minimizer_singleton_eq_of_sizeUniform (fun _ _ => truncatedSize_eq_of_eq J) hP R F m lam h

end Ramp

namespace CappedRamp

open ClassInvariantLaw Occupancy

/-- **The stage law at a ratio cap against every history is uniform within every size** when the
probability base is. -/
theorem stageLawStep_singleton_eq_of_sizeUniform {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] {κ : Type*} (C : RatioCap T) {P : ProbabilityMeasure T}
    {sz : T → ℕ} (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) {τ τ' : T}
    (h : sz τ = sz τ') :
    (stageLawStep C P sz R δ η F m : Measure T) {τ} =
      (stageLawStep C P sz R δ η F m : Measure T) {τ'} := by
  classical
  unfold stageLawStep
  split_ifs
  · exact Ramp.truncatedProjection_singleton_eq_of_sizeUniform hP _ R F m _ h
  · exact Ramp.leastReadingProjection_singleton_eq_of_sizeUniform hP R F m h

/-- **Every stage law of the sweep at a ratio cap is uniform within every size when the base is**:
for every ratio cap, repeat measure, budget, tolerance and clock, at every stage. Here the base is a
probability law. -/
theorem stageLaws_singleton_eq_of_sizeUniform {T : Type} [MeasurableSpace T]
    [MeasurableSingletonClass T] (C : RatioCap.{0} T) {P : ProbabilityMeasure T} {sz : T → ℕ}
    (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) {τ τ' : T} (h : sz τ = sz τ') :
    (stageLaws C P sz R δ η N j : Measure T) {τ} =
      (stageLaws C P sz R δ η N j : Measure T) {τ'} := by
  rw [stageLaws]
  exact stageLawStep_singleton_eq_of_sizeUniform C hP R δ η _ _ h

end CappedRamp

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] {κ : Type*}

/-- **The stage law against every history is uniform within every size** when the probability base
is. -/
theorem stageLawStep_singleton_eq_of_sizeUniform {P : ProbabilityMeasure T} {sz : T → ℕ}
    (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (δ η : ℝ) (F : DrawFamily T κ) (m : ℕ) {τ τ' : T}
    (h : sz τ = sz τ') :
    (stageLawStep P sz R δ η F m : Measure T) {τ} =
      (stageLawStep P sz R δ η F m : Measure T) {τ'} :=
  CappedRamp.stageLawStep_singleton_eq_of_sizeUniform CappedRamp.RatioCap.ramp hP R δ η F m h

/-- **Every stage law of the sweep is uniform within every size when the base is**: for every repeat
measure, budget, tolerance and clock, at every stage. Here the base is a probability law. -/
theorem stageLaws_singleton_eq_of_sizeUniform {P : ProbabilityMeasure T} {sz : T → ℕ}
    (hP : ∀ τ τ', sz τ = sz τ' → (P : Measure T) {τ} = (P : Measure T) {τ'})
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) {τ τ' : T} (h : sz τ = sz τ') :
    (stageLaws P sz R δ η N j : Measure T) {τ} = (stageLaws P sz R δ η N j : Measure T) {τ'} := by
  rw [stageLaws, CappedRamp.stageLaws]
  exact stageLawStep_singleton_eq_of_sizeUniform hP R δ η _ _ h

end Ramp

namespace Skeleton

open DerivationLaw

/-- **At a base uniform within every size, every stage law of the ramp is uniform within every
size**: on the derivations of a grammar from its start, with the node count as the size, for
every probability base under which any two derivations of the same size are equally likely, every
stage law of the sweep, for every repeat measure, budget, tolerance and clock, gives any two
derivations of the same size the same mass. -/
theorem rampStageLaws_singleton_eq_of_sizeUniform {V : Type*} [Fintype V] (G : Skeleton V)
    (s : V) (P : ProbabilityMeasure (G.Derivation s))
    (hP : ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (P : Measure (G.Derivation s)) {τ} = (P : Measure (G.Derivation s)) {τ'})
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
    (τ τ' : G.Derivation s) (h : nodeCount τ = nodeCount τ') :
    (Ramp.stageLaws P nodeCount R δ η N j : Measure (G.Derivation s)) {τ} =
      (Ramp.stageLaws P nodeCount R δ η N j : Measure (G.Derivation s)) {τ'} :=
  Ramp.stageLaws_singleton_eq_of_sizeUniform hP R δ η N j h

/-- **The same at every ratio cap**: on the derivations of a grammar from its start, with the node
count as the size, every stage law of the sweep at a ratio cap is uniform within every size when the
probability base is. -/
theorem cappedRampStageLaws_singleton_eq_of_sizeUniform {V : Type} [Fintype V] (G : Skeleton V)
    (s : V) (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (P : ProbabilityMeasure (G.Derivation s))
    (hP : ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (P : Measure (G.Derivation s)) {τ} = (P : Measure (G.Derivation s)) {τ'})
    (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
    (τ τ' : G.Derivation s) (h : nodeCount τ = nodeCount τ') :
    (CappedRamp.stageLaws C P nodeCount R δ η N j : Measure (G.Derivation s)) {τ} =
      (CappedRamp.stageLaws C P nodeCount R δ η N j : Measure (G.Derivation s)) {τ'} :=
  CappedRamp.stageLaws_singleton_eq_of_sizeUniform C hP R δ η N j h

/-- **At a base uniform within every size, every stage law of the ramp is uniform within every
size**, for both sweeps: on the derivations of a grammar from its start, with the node count as
the size, for every probability base under which any two derivations of the same size are equally
likely, every stage law of `Ramp.stageLaws` (every repeat measure, budget, tolerance, clock and
stage) and every stage law of `CappedRamp.stageLaws` (every ratio cap besides) gives any two
derivations of the same size the same mass. -/
theorem rampStageLaws_sizeUniform {V : Type} [Fintype V] (G : Skeleton V) (s : V)
    (P : ProbabilityMeasure (G.Derivation s))
    (hP : ∀ τ τ' : G.Derivation s, nodeCount τ = nodeCount τ' →
      (P : Measure (G.Derivation s)) {τ} = (P : Measure (G.Derivation s)) {τ'}) :
    (∀ (R : RepeatMeasure (G.Derivation s)) (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ)
      (τ τ' : G.Derivation s), nodeCount τ = nodeCount τ' →
      (Ramp.stageLaws P nodeCount R δ η N j : Measure (G.Derivation s)) {τ} =
        (Ramp.stageLaws P nodeCount R δ η N j : Measure (G.Derivation s)) {τ'}) ∧
    ∀ (C : CappedRamp.RatioCap.{0} (G.Derivation s)) (R : RepeatMeasure (G.Derivation s))
      (δ η : ℝ) (N : ℕ → ℕ) (j : ℕ) (τ τ' : G.Derivation s), nodeCount τ = nodeCount τ' →
      (CappedRamp.stageLaws C P nodeCount R δ η N j : Measure (G.Derivation s)) {τ} =
        (CappedRamp.stageLaws C P nodeCount R δ η N j : Measure (G.Derivation s)) {τ'} :=
  ⟨rampStageLaws_singleton_eq_of_sizeUniform G s P hP,
    fun C => cappedRampStageLaws_singleton_eq_of_sizeUniform G s C P hP⟩

end Skeleton

end PricedGrammars
