/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SpineEscapeLaw
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Witness.CountableTwoRayWalkBoundaryWitness
import PricedGrammars.Witness.CountableTwoRayWalkConeWitness
import PricedGrammars.Witness.CountableTwoRayWalkEscapeWitness

/-!
# The two-ray walk: the escape law is two atoms

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`),
`CountableSkeleton.TwoRayWalkWitness.twoRayWalk`, at the unit charge and a fibre point
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻` (`cp, cm ≥ 0`) this module reads the general escape law of the spine
(`CountableSkeleton.IsSolvedCharge.escapeLaw_eq_withDensity`) with reference rule `R_0`. The minimal
Martin boundary at `R_0` is two points, with kernels `𝔥⁺` and `𝔥⁻`, and the escape measure of the
harmonic part `cp·𝔥⁺ + cm·𝔥⁻` is the two-atom measure on them; so from every rule `R` the escape law
is the two-atom measure with masses `cp·𝔥⁺(R)/y(R)` and `cm·𝔥⁻(R)/y(R)`. The rules converge to the
first point as the level tends to `+∞` and to the second as it tends to `−∞`, the Martin limit of an
escaping path is the limit of its embedded rules, and the level of an escaping path tends to `+∞` or
to `−∞` almost surely (`CountableSkeleton.TwoRayWalkWitness.ae_spinePathLaw_escape_level`); hence
almost surely on escape the path's limit is the first point exactly when its level tends to `+∞`,
and the probability of escaping toward an end is the mass of its atom. From `R_0` these are
`cp/(4 + cp + cm)` and `cm/(4 + cp + cm)`, the values the direct computation
`CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level` also gives.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.escapeLaw_fibreCharge` — for `cp, cm ≥ 0`: the two points
  of the minimal Martin boundary at `R_0` of the pricing output's mean matrix, their kernels,
  the convergence of the rules to them, and the escape law from every rule as two atoms.
* `CountableSkeleton.TwoRayWalkWitness.ae_martinLimit_eq_iff_escape_level` — for `cp, cm ≥ 0` and
  two distinct points that the rules approach toward `+∞` and `−∞`: almost surely on escape the
  Martin limit of the path is the first point iff the level tends to `+∞`, the second iff it
  tends to `−∞`.
* `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level_eq_escapeLaw` — under the same
  hypotheses, escaping toward an end has the probability of the escape law's atom there.
* `CountableSkeleton.TwoRayWalkWitness.escapeLaw_fibreCharge_spinePath` — the packaged
  statement, with the atoms from `R_0`: `cp/(4 + cp + cm)` and `cm/(4 + cp + cm)`.
* `CountableSkeleton.TwoRayWalkWitness.fibreCharge_frame`,
  `CountableSkeleton.TwoRayWalkWitness.exists_escapeMeasure_combination_of_eq` — the hypotheses
  of the general theorem at a fibre point, and the two points read through any rows equal to the
  law's.

## Modeling decisions

* The escape law lives on the Martin compactification of the mean matrix of the pricing output at
  the fibre point, and the two points of
  `CountableSkeleton.TwoRayWalkWitness.minimalMartinBoundary_walkLaw` on that of the law's mean
  matrix. The pricing output equals the law's rows
  (`CountableSkeleton.TwoRayWalkWitness.prices_fibreCharge`) as an equality of row functions, not
  by definition; the boundary facts are therefore stated once for every row function `Q` equal
  to the law's rows, proved by substituting the equality, and read at the pricing output.
* The reference is the point mass at `R_0`; its hypotheses (reach and a finite tree-law visitation
  from `R_0`) and the closed share profile are derived from the fibre point, so no statement carries
  them as a hypothesis.
* The two points are existential, given with their kernels; no name is given to a boundary point.
  The level of a path is `(ω n).getD 0`, the index of the rule at step `n` while it lives.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules, at its fibre
points; nothing here is a result about every admissible grammar. The general statements it reads
are those of `CountableSkeleton.IsSolvedCharge.spinePath_escape_of_treeLawVisitation_ne_top`. The
direct computation of the escape toward each end
(`CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level`) is not replaced: the
almost-sure tendency of the level to an end is taken from it, and the values are recovered here
from the escape law.

## Tags

witness, countable skeleton, walk grammar, spine, escape law, Martin boundary
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal NonnegKernel
open MeasureTheory Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

variable {cp cm : ℝ}

/-- **The frame at a fibre point**: for `cp, cm ≥ 0` the family of the law at the fibre point is a
closed share profile, the fibre point is a solved charge there, and the tree-law visitation of the
mean matrix of the pricing output from `R_0` is nonzero and finite at every rule. Here the charge is
the unit charge and the law is that of the two-ray walk. -/
theorem fibreCharge_frame (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.IsClosedShareProfile
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) ∧
      twoRayWalk.IsSolvedCharge twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) ∧
      (∀ R, (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm))).green 0 R ≠ 0) ∧
      (∀ R, (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm))).green 0 R ≠ ⊤) := by
  obtain ⟨hsp, hx, hout⟩ := prices_fibreCharge hcp hcm
  refine ⟨hsp.isClosedShareProfile, hx, fun R => ?_, fun R => ?_⟩ <;> rw [hout]
  · exact (NonnegKernel.green_apply_ne_zero_iff _ 0 R).2
      (isIrreducible_meanMatrix_walkLaw 0 R).to_reflTransGen
  · exact ne_top_of_le_ne_top (by norm_num) (treeLawVisitation_walkLaw_le 0 R)

/-- **The two points read through rows equal to the two-ray walk's law**: for every row function `Q`
equal to the law's rows, the minimal Martin boundary of `Q`'s mean matrix at `R_0` is two distinct
points with kernels `𝔥⁺` and `𝔥⁻`, the escape measure of `cp·𝔥⁺ + cm·𝔥⁻` is the two-atom measure on
them, and the rules converge to them toward `+∞` and `−∞`. Here `cp, cm ≥ 0`, and `𝔥⁺` and `𝔥⁻` are
the rising and the falling harmonic vector. -/
theorem exists_escapeMeasure_combination_of_eq {Q : ∀ R, twoRayWalk.Production R → ℝ≥0∞}
    (hQ : Q = walkLaw.rows) (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    ∃ ξp ξm : MartinCompactification (twoRayWalk.meanMatrix Q) (Pi.single 0 1), ξp ≠ ξm ∧
      minimalMartinBoundary (twoRayWalk.meanMatrix Q) (Pi.single 0 1) = {ξp, ξm} ∧
      (fun x => martinKernelAt x ξp) = risingHarmonic ∧
      (fun x => martinKernelAt x ξm) = fallingHarmonic ∧
      twoRayWalk.escapeMeasure Q 0
          (fun n => ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n) =
        ENNReal.ofReal cp • Measure.dirac ξp + ENNReal.ofReal cm • Measure.dirac ξm ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix Q)
        (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix Q)
        (Pi.single 0 1) n) atBot (𝓝 ξm) := by
  subst hQ
  obtain ⟨-, -, -, -, -, ξp, ξm, hne, hM, hep, hem, hrep, htp, htm⟩ :=
    minimalMartinBoundary_walkLaw
  have hfin : ∀ n,
      ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n ≠ ⊤ :=
    fun n => by rw [combination_eq_ofReal hcp hcm]; exact ENNReal.ofReal_ne_top
  have hh : IsHarmonic (twoRayWalk.meanMatrix walkLaw.rows) fun n =>
      ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n :=
    (isHarmonic_iff_exists_eq_combination _ hfin).2 ⟨cp, cm, hcp, hcm, rfl⟩
  refine ⟨ξp, ξm, hne, hM, hep, hem, ?_, htp, htm⟩
  rw [escapeMeasure_eq_martinRepresentingMeasure hh.isExcessive hfin]
  exact hrep cp cm hh.isExcessive hfin

/-- **The escape law at a fibre point is two atoms**: for `cp, cm ≥ 0`, the minimal Martin boundary
at `R_0` of the mean matrix of the pricing output at the fibre point is two distinct points with
kernels `𝔥⁺` and `𝔥⁻`, toward which the rules converge as the level tends to `+∞` and to `−∞`; from
every rule `R` the escape law puts mass `cp·𝔥⁺(R)/y(R)` on the first and `cm·𝔥⁻(R)/y(R)` on the
second. Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem escapeLaw_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    ∃ ξp ξm : MartinCompactification (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1), ξp ≠ ξm ∧
      minimalMartinBoundary (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1) = {ξp, ξm} ∧
      (fun x => martinKernelAt x ξp) = risingHarmonic ∧
      (fun x => martinKernelAt x ξm) = fallingHarmonic ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atBot (𝓝 ξm) ∧
      ∀ R, twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 R =
        (ENNReal.ofReal cp * risingHarmonic R / fibreCharge cp cm R) • Measure.dirac ξp +
          (ENNReal.ofReal cm * fallingHarmonic R / fibreCharge cp cm R) • Measure.dirac ξm := by
  obtain ⟨hm, hx, hs, ht⟩ := fibreCharge_frame hcp hcm
  obtain ⟨ξp, ξm, hne, hM, hep, hem, hν, htp, htm⟩ :=
    exists_escapeMeasure_combination_of_eq (prices_fibreCharge hcp hcm).2.2 hcp hcm
  refine ⟨ξp, ξm, hne, hM, hep, hem, htp, htm, fun R => ?_⟩
  have hH : twoRayWalk.harmonicPart twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) =
        fun n => ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n := by
    rw [harmonicPart_fibreCharge hcp hcm]
    exact funext fun n => (combination_eq_ofReal hcp hcm n).symm
  rw [hx.escapeLaw_eq_withDensity hm hs ht R, hH, hν, withDensity_add_measure,
    withDensity_smul_measure, withDensity_smul_measure, dirac_withDensity, dirac_withDensity,
    smul_smul, smul_smul, show martinKernelAt R ξp = risingHarmonic R from congrFun hep R,
    show martinKernelAt R ξm = fallingHarmonic R from congrFun hem R, mul_div_assoc,
    mul_div_assoc]

/-- **The escaping path goes to the rising point exactly when its level tends to `+∞`**: at a fibre
point (`cp, cm ≥ 0`), for two distinct points of the Martin compactification at `R_0` of the pricing
output's mean matrix toward which the rules converge as the level tends to `+∞` and to `−∞`, along
almost every path of the spine from `R` that never stops the Martin limit of the path is the first
point iff its level tends to `+∞`, and the second iff it tends to `−∞`. Here the charge is the unit
charge and the law is that of the two-ray walk. -/
theorem ae_martinLimit_eq_iff_escape_level (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    {ξp ξm : MartinCompactification (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1)} (hne : ξp ≠ ξm)
    (htp : Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atTop (𝓝 ξp))
    (htm : Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atBot (𝓝 ξm)) (R : ℤ) :
    ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) R, (∀ n, ω n ≠ none) →
        (martinLimit (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
            (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
            (fibreCharge cp cm))) (Pi.single 0 1) ω = ξp ↔
          Tendsto (fun n => (ω n).getD 0) atTop atTop) ∧
        (martinLimit (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
            (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
            (fibreCharge cp cm))) (Pi.single 0 1) ω = ξm ↔
          Tendsto (fun n => (ω n).getD 0) atTop atBot) := by
  obtain ⟨hm, hx, hs, ht⟩ := fibreCharge_frame hcp hcm
  filter_upwards [hx.ae_tendsto_martinLimit_spinePathLaw hm hs ht R,
    ae_spinePathLaw_escape_level hcp hcm R] with ω hlim hlev hesc
  have hy : ∀ n, ω n = some ((ω n).getD 0) := fun n => by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hesc n)
    simp [hk]
  have hL := (hlim hesc).2 _ hy
  have hup : Tendsto (fun n => (ω n).getD 0) atTop atTop → _ = ξp := fun h =>
    tendsto_nhds_unique hL (htp.comp h)
  have hdn : Tendsto (fun n => (ω n).getD 0) atTop atBot → _ = ξm := fun h =>
    tendsto_nhds_unique hL (htm.comp h)
  rcases hlev hesc with h | h
  · exact ⟨⟨fun _ => h, fun _ => hup h⟩,
      ⟨fun e => absurd ((hup h).symm.trans e) hne, fun h' => absurd h' (h.not_tendsto
        disjoint_atTop_atBot)⟩⟩
  · exact ⟨⟨fun e => absurd (e.symm.trans (hdn h)) hne, fun h' => absurd h' (h.not_tendsto
        disjoint_atBot_atTop)⟩, ⟨fun _ => h, fun _ => hdn h⟩⟩

/-- **Escaping toward an end is landing on its atom**: at a fibre point (`cp, cm ≥ 0`), for two
distinct points of the Martin compactification at `R_0` of the pricing output's mean matrix toward
which the rules converge as the level tends to `+∞` and to `−∞`, the probability that the spine from
`R` escapes with its level tending to `+∞` is the mass of the escape law from `R` at the first
point, and toward `−∞` its mass at the second. Here the charge is the unit charge and the law is
that of the two-ray walk. -/
theorem spinePathLaw_escape_level_eq_escapeLaw (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    {ξp ξm : MartinCompactification (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1)} (hne : ξp ≠ ξm)
    (htp : Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atTop (𝓝 ξp))
    (htm : Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atBot (𝓝 ξm)) (R : ℤ) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) R {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 R {ξp} ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) R {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 R {ξm} := by
  have hae := ae_martinLimit_eq_iff_escape_level hcp hcm hne htp htm R
  have hmeas := measurable_martinLimit (K := twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
    twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
      (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1)
  constructor <;>
  · rw [escapeLaw_eq_map, Measure.map_apply hmeas (measurableSet_singleton _),
      Measure.restrict_apply (hmeas (measurableSet_singleton _))]
    refine measure_congr ?_
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    · first
        | exact (hω h.1).1.2 h.2
        | exact (hω h.1).2.2 h.2
    · first
        | exact (hω h.2).1.1 h.1
        | exact (hω h.2).2.1 h.1

/-- **The escape law of the two-ray walk, read from the general theorem**: at every fibre point
(`cp, cm ≥ 0`) the minimal Martin boundary at `R_0` of the pricing output's mean matrix is two
distinct points, with kernels `𝔥⁺` and `𝔥⁻`, toward which the rules converge as the level tends to
`+∞` and `−∞`; from every rule `R` the escape law is the two-atom measure with masses
`cp·𝔥⁺(R)/y(R)` and `cm·𝔥⁻(R)/y(R)`; almost surely on escape the path's Martin limit is the first
point iff its level tends to `+∞` and the second iff it tends to `−∞`, so escaping toward an end has
the probability of its atom; from `R_0` the atoms are `cp/(4 + cp + cm)` and `cm/(4 + cp + cm)`.
Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem escapeLaw_fibreCharge_spinePath (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    ∃ ξp ξm : MartinCompactification (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1), ξp ≠ ξm ∧
      minimalMartinBoundary (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput
        twoRayWalk.unitCharge (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw
          (fibreCharge cp cm)) (fibreCharge cp cm))) (Pi.single 0 1) = {ξp, ξm} ∧
      (fun x => martinKernelAt x ξp) = risingHarmonic ∧
      (fun x => martinKernelAt x ξm) = fallingHarmonic ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atTop (𝓝 ξp) ∧
      Tendsto (fun n : ℤ => MartinCompactification.ofIndex (twoRayWalk.meanMatrix
        (twoRayWalk.pricingOutput twoRayWalk.unitCharge (twoRayWalk.lawFamily
          twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) (fibreCharge cp cm)))
        (Pi.single 0 1) n) atBot (𝓝 ξm) ∧
      (∀ R, twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 R =
        (ENNReal.ofReal cp * risingHarmonic R / fibreCharge cp cm R) • Measure.dirac ξp +
          (ENNReal.ofReal cm * fallingHarmonic R / fibreCharge cp cm R) • Measure.dirac ξm) ∧
      (∀ R, ∀ᵐ ω ∂twoRayWalk.spinePathLaw twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) R, (∀ n, ω n ≠ none) →
          (martinLimit (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
              (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
              (fibreCharge cp cm))) (Pi.single 0 1) ω = ξp ↔
            Tendsto (fun n => (ω n).getD 0) atTop atTop) ∧
          (martinLimit (twoRayWalk.meanMatrix (twoRayWalk.pricingOutput twoRayWalk.unitCharge
              (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
              (fibreCharge cp cm))) (Pi.single 0 1) ω = ξm ↔
            Tendsto (fun n => (ω n).getD 0) atTop atBot)) ∧
      (∀ R, twoRayWalk.spinePathLaw twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) R
          {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
          twoRayWalk.escapeLaw twoRayWalk.unitCharge
            (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
            (fibreCharge cp cm) 0 R {ξp} ∧
        twoRayWalk.spinePathLaw twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) R
          {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
          twoRayWalk.escapeLaw twoRayWalk.unitCharge
            (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
            (fibreCharge cp cm) 0 R {ξm}) ∧
      twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 0 {ξp} = ENNReal.ofReal (cp / (4 + cp + cm)) ∧
      twoRayWalk.escapeLaw twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0 0 {ξm} = ENNReal.ofReal (cm / (4 + cp + cm)) := by
  obtain ⟨ξp, ξm, hne, hM, hep, hem, htp, htm, hlaw⟩ := escapeLaw_fibreCharge hcp hcm
  obtain ⟨-, hzp, hzm⟩ := escapeProbability_fibreCharge_zero hcp hcm
  refine ⟨ξp, ξm, hne, hM, hep, hem, htp, htm, hlaw,
    ae_martinLimit_eq_iff_escape_level hcp hcm hne htp htm,
    spinePathLaw_escape_level_eq_escapeLaw hcp hcm hne htp htm, ?_, ?_⟩
  · rw [hlaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton ξp), Measure.dirac_apply,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne.symm), smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero, hzp]
  · rw [hlaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton ξm), Measure.dirac_apply,
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne), smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, zero_add, hzm]

/-- The witness sentence from `R_0` follows from the general theorem: the probabilities that the
spine escapes toward `+∞` and toward `−∞` are the two atoms of the escape law (a second road
beside `CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level_zero`). -/
example (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atTop} =
        ENNReal.ofReal (cp / (4 + cp + cm)) ∧
      twoRayWalk.spinePathLaw twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
      (fibreCharge cp cm) 0 {ω | (∀ n, ω n ≠ none) ∧ Tendsto (fun n => (ω n).getD 0) atTop atBot} =
        ENNReal.ofReal (cm / (4 + cp + cm)) := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, hev, hp, hm⟩ := escapeLaw_fibreCharge_spinePath hcp hcm
  exact ⟨(hev 0).1.trans hp, (hev 0).2.trans hm⟩

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
