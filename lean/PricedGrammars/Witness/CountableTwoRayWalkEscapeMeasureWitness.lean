/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeDirections
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import PricedGrammars.Witness.CountableTwoRayWalkBoundaryWitness
import PricedGrammars.Witness.CountableTwoRayWalkConeWitness

/-!
# The two-ray walk: the escape measure on the two boundary points

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`),
`CountableSkeleton.TwoRayWalkWitness.twoRayWalk`, the Martin boundary of the walk's mean matrix at
the point mass at `R_0` is two distinct points, the rising one with kernel `𝔥⁺` and the falling one
with kernel `𝔥⁻`, and it equals the minimal Martin boundary
(`CountableSkeleton.TwoRayWalkWitness.minimalMartinBoundary_walkLaw`,
`CountableSkeleton.TwoRayWalkWitness.martinBoundary_walkLaw`). The escape measure seen from `R_0`
(`CountableSkeleton.escapeMeasure`) of `cp·𝔥⁺ + cm·𝔥⁻` is `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.martinBoundary_escapeMeasure_walkLaw` — the point mass at
  `R_0` is a Martin reference; `𝔥⁺` and `𝔥⁻` are minimal harmonic, both one at `R_0`; two
  distinct points make up the minimal Martin boundary and the whole Martin boundary, with kernels
  `𝔥⁺` and `𝔥⁻`; the escape measure of `cp·𝔥⁺ + cm·𝔥⁻` is `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`; and the
  rules `R_n` converge to the first point as `n → +∞` and to the second as `n → −∞`.

## Modeling decisions

* The reference is the point mass `Pi.single 0 1` at `R_0`, the reference of
  `CountableSkeleton.escapeMeasure` at the rule `0`.
* The coefficients `cp, cm ≥ 0` are real numbers read by `ENNReal.ofReal`, as in
  `CountableSkeleton.TwoRayWalkWitness.minimalMartinBoundary_walkLaw`.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules; nothing here is a
result about every admissible grammar. Escape measures of functions that are not harmonic are not
treated here.

## Tags

witness, countable skeleton, walk grammar, escape measure, Martin boundary, minimal Martin boundary
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter MeasureTheory NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-- **The escape measure of the two-ray walk at `R_0`**: the point mass at `R_0` is a Martin
reference of the walk's mean matrix; `𝔥⁺` and `𝔥⁻` are minimal harmonic, both one at `R_0`; there
are two distinct points `ξ⁺, ξ⁻` that make up both the minimal Martin boundary and the whole
Martin boundary, with kernels `𝔥⁺` and `𝔥⁻`; for all `cp, cm ≥ 0` the escape measure seen from
`R_0` of `cp·𝔥⁺ + cm·𝔥⁻` is `cp·δ_{ξ⁺} + cm·δ_{ξ⁻}`; and the rules `R_n` converge to `ξ⁺` as
`n → +∞` and to `ξ⁻` as `n → −∞`. -/
theorem martinBoundary_escapeMeasure_walkLaw :
    IsMartinReference (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) ∧
      IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) risingHarmonic ∧
      IsMinimalHarmonic (twoRayWalk.meanMatrix walkLaw.rows) fallingHarmonic ∧
      risingHarmonic 0 = 1 ∧ fallingHarmonic 0 = 1 ∧
      ∃ ξp ξm, ξp ≠ ξm ∧
        minimalMartinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} ∧
        martinBoundary (twoRayWalk.meanMatrix walkLaw.rows) (Pi.single 0 1) = {ξp, ξm} ∧
        (fun x => martinKernelAt x ξp) = risingHarmonic ∧
        (fun x => martinKernelAt x ξm) = fallingHarmonic ∧
        (∀ cp cm : ℝ, twoRayWalk.escapeMeasure walkLaw.rows 0 (fun n =>
            ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n) =
          ENNReal.ofReal cp • Measure.dirac ξp + ENNReal.ofReal cm • Measure.dirac ξm) ∧
        Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
            (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
        Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix walkLaw.rows)
            (Pi.single 0 1) n) atBot (𝓝 ξm) := by
  obtain ⟨hπ, hp, hm, h0p, h0m, ξp, ξm, hne, hM, hep, hem, hrep, t1, t2⟩ :=
    minimalMartinBoundary_walkLaw
  refine ⟨hπ, hp, hm, h0p, h0m, ξp, ξm, hne, hM, martinBoundary_walkLaw.1.trans hM, hep, hem,
    fun cp cm => ?_, t1, t2⟩
  have hfin : ∀ n,
      ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n ≠ ⊤ :=
    fun n => ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp.ne_top n),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hm.ne_top n)⟩
  have hh : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic fun n =>
      ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n :=
    (isHarmonic_iff_exists_eq_combination _ hfin).2 ⟨max cp 0, max cm 0, le_max_right _ _,
      le_max_right _ _, by simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]⟩
  rw [escapeMeasure_eq_martinRepresentingMeasure hh.isExcessive hfin]
  exact hrep cp cm hh.isExcessive hfin

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
