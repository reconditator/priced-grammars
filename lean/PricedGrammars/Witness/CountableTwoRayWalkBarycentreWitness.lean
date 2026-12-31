/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoRayWalkWitness

/-!
# The two-ray walk: the profile at the origin as a barycentre of three rows

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`) at the unit charge with the law
`CountableSkeleton.TwoRayWalkWitness.walkLaw`, the harmonic part at the fibre point
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻`, `cp, cm ≥ 0`, is `cp·𝔥⁺ + cm·𝔥⁻`
(`CountableSkeleton.TwoRayWalkWitness.harmonicPart_fibreCharge`). At `R_0` the profile is the
barycentre of three rows: the exact read-off `(1/16, 15/32, 15/32)` with the stop probability
`4/(4 + cp + cm)`, the size-biased row `(0, 15/16, 1/16)` at `𝔥⁺` with the escape share
`cp/(4 + cp + cm)` along `𝔥⁺`, and its mirror `(0, 1/16, 15/16)` at `𝔥⁻` with the escape share
`cm/(4 + cp + cm)`. At `(cp, cm) = (1, 0), (0, 1), (2, 3)` the coefficients are `(4/5, 1/5, 0)`,
`(4/5, 0, 1/5)`, `(4/9, 2/9, 1/3)`.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.stop_fibreCharge_zero` — for `cp, cm ≥ 0`, the stop
  probability at `R_0` is `4/(4 + cp + cm)`.
* `CountableSkeleton.TwoRayWalkWitness.lawFamily_fibreCharge_zero_eq_barycentre` — for
  `cp, cm ≥ 0`, the profile at `R_0` is the barycentre above, production by production.
* `CountableSkeleton.TwoRayWalkWitness.barycentre_values` — the exact read-off and the two
  size-biased rows at `R_0`, the barycentre at every `cp, cm ≥ 0`, and the three coefficient
  triples at `(1, 0), (0, 1), (2, 3)`.

## Modeling decisions

* The size-biased rows are written out, `Q(p|R_0)·Σ_S c_p(S)𝔥(S)/𝔥(R_0)` at `𝔥 = 𝔥⁺, 𝔥⁻`; the
  escape shares along the two vectors are `cp·𝔥⁺(R_0)/y(R_0)` and `cm·𝔥⁻(R_0)/y(R_0)`, which add
  up to the escape probability
  (`CountableSkeleton.TwoRayWalkWitness.escapeProbability_fibreCharge_zero`).
* Every value is an exact rational, stated as `ENNReal.ofReal` of it.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules. The
decomposition is along the two given harmonic vectors. That they are the extreme rays of the
harmonic cone (`CountableSkeleton.TwoRayWalkWitness.isHarmonic_iff_combination_extreme`), and
that the escape share along `𝔥⁺` is the probability that the spine escapes toward `+∞`
(`CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level`), is not stated here.

## Tags

witness, countable skeleton, walk grammar, barycentre, size-biased row, escape probability
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

variable {cp cm : ℝ}

/-- **The stop probability at `R_0`** of the fibre point `y = 4 + cp·𝔥⁺ + cm·𝔥⁻` is
`4/(4 + cp + cm)`. Here `cp, cm ≥ 0`, the charge is the unit charge and the law is that of the
two-ray walk. -/
theorem stop_fibreCharge_zero (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) 0 = ENNReal.ofReal (4 / (4 + cp + cm)) := by
  obtain ⟨e, e1, e2⟩ := escapeProbability_fibreCharge_zero hcp hcm
  have hD : 0 < 4 + cp + cm := by positivity
  rw [e, e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  field_simp
  ring

/-- **The profile at `R_0` is a barycentre of the exact read-off and the two size-biased rows**,
with the stop probability and the escape shares along `𝔥⁺` and `𝔥⁻` as coefficients, at every fibre
point `cp, cm ≥ 0`. Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem lawFamily_fibreCharge_zero_eq_barycentre (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    ∀ p : Fin 3, twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) 0 p =
      (1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
          (fibreCharge cp cm) 0) * twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 p +
        ENNReal.ofReal cp * risingHarmonic 0 / fibreCharge cp cm 0 *
          (walkLaw.rows 0 p * (∑ S ∈ (twoRayWalk.mult 0 p).support,
            (twoRayWalk.mult 0 p S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0) +
        ENNReal.ofReal cm * fallingHarmonic 0 / fibreCharge cp cm 0 *
          (walkLaw.rows 0 p * (∑ S ∈ (twoRayWalk.mult 0 p).support,
            (twoRayWalk.mult 0 p S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0) := by
  obtain ⟨a0, a1, a2⟩ := lawFamily_fibreCharge_zero hcp hcm
  obtain ⟨-, e1, e2⟩ := escapeProbability_fibreCharge_zero hcp hcm
  obtain ⟨r0, r1, r2⟩ := chartInv_walkLaw_zero
  obtain ⟨⟨s0, s1, s2⟩, ⟨t0, t1, t2⟩⟩ := sizeBiased_zero
  have hD : 0 < 4 + cp + cm := by positivity
  rw [stop_fibreCharge_zero hcp hcm, e1, e2]
  intro p
  fin_cases p
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [a0, r0, s0, t0, mul_zero, mul_zero, add_zero, add_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [a1, r1, s1, t1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [a2, r2, s2, t2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring

/-- **The barycentre at `R_0`, with its values.** The exact read-off at `R_0` is
`(1/16, 15/32, 15/32)`; the size-biased rows at `𝔥⁺` and `𝔥⁻` are `(0, 15/16, 1/16)` and
`(0, 1/16, 15/16)`; at every fibre point `cp, cm ≥ 0` the profile at `R_0` is their barycentre with
coefficients (stop, along `𝔥⁺`, along `𝔥⁻`); and these coefficients are `(4/5, 1/5, 0)`,
`(4/5, 0, 1/5)`, `(4/9, 2/9, 1/3)` at `(cp, cm) = (1, 0), (0, 1), (2, 3)`. Here the charge is the
unit charge and the law is that of the two-ray walk. -/
theorem barycentre_values :
    (twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 0 = ENNReal.ofReal (1 / 16) ∧
      twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 1 = ENNReal.ofReal (15 / 32) ∧
      twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 2 = ENNReal.ofReal (15 / 32)) ∧
    ((walkLaw.rows 0 0 * (∑ S ∈ (twoRayWalk.mult 0 0).support,
        (twoRayWalk.mult 0 0 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 = 0 ∧
      walkLaw.rows 0 1 * (∑ S ∈ (twoRayWalk.mult 0 1).support,
        (twoRayWalk.mult 0 1 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 =
          ENNReal.ofReal (15 / 16) ∧
      walkLaw.rows 0 2 * (∑ S ∈ (twoRayWalk.mult 0 2).support,
        (twoRayWalk.mult 0 2 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 =
          ENNReal.ofReal (1 / 16)) ∧
    (walkLaw.rows 0 0 * (∑ S ∈ (twoRayWalk.mult 0 0).support,
        (twoRayWalk.mult 0 0 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 = 0 ∧
      walkLaw.rows 0 1 * (∑ S ∈ (twoRayWalk.mult 0 1).support,
        (twoRayWalk.mult 0 1 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 =
          ENNReal.ofReal (1 / 16) ∧
      walkLaw.rows 0 2 * (∑ S ∈ (twoRayWalk.mult 0 2).support,
        (twoRayWalk.mult 0 2 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 =
          ENNReal.ofReal (15 / 16))) ∧
    (∀ cp cm : ℝ, 0 ≤ cp → 0 ≤ cm → ∀ p : Fin 3,
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) 0 p =
        (1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
            (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
            (fibreCharge cp cm) 0) * twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 p +
          ENNReal.ofReal cp * risingHarmonic 0 / fibreCharge cp cm 0 *
            (walkLaw.rows 0 p * (∑ S ∈ (twoRayWalk.mult 0 p).support,
              (twoRayWalk.mult 0 p S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0) +
          ENNReal.ofReal cm * fallingHarmonic 0 / fibreCharge cp cm 0 *
            (walkLaw.rows 0 p * (∑ S ∈ (twoRayWalk.mult 0 p).support,
              (twoRayWalk.mult 0 p S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0)) ∧
    (1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
          (fibreCharge 1 0) 0 = ENNReal.ofReal (4 / 5) ∧
      ENNReal.ofReal 1 * risingHarmonic 0 / fibreCharge 1 0 0 = ENNReal.ofReal (1 / 5) ∧
      ENNReal.ofReal 0 * fallingHarmonic 0 / fibreCharge 1 0 0 = 0) ∧
    (1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1))
          (fibreCharge 0 1) 0 = ENNReal.ofReal (4 / 5) ∧
      ENNReal.ofReal 0 * risingHarmonic 0 / fibreCharge 0 1 0 = 0 ∧
      ENNReal.ofReal 1 * fallingHarmonic 0 / fibreCharge 0 1 0 = ENNReal.ofReal (1 / 5)) ∧
    (1 - twoRayWalk.escapeProbability twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3))
          (fibreCharge 2 3) 0 = ENNReal.ofReal (4 / 9) ∧
      ENNReal.ofReal 2 * risingHarmonic 0 / fibreCharge 2 3 0 = ENNReal.ofReal (2 / 9) ∧
      ENNReal.ofReal 3 * fallingHarmonic 0 / fibreCharge 2 3 0 = ENNReal.ofReal (1 / 3)) := by
  obtain ⟨-, p10, m10⟩ := escapeProbability_fibreCharge_zero (cp := 1) (cm := 0) zero_le_one le_rfl
  obtain ⟨-, p01, m01⟩ := escapeProbability_fibreCharge_zero (cp := 0) (cm := 1) le_rfl zero_le_one
  obtain ⟨-, p23, m23⟩ := escapeProbability_fibreCharge_zero (cp := 2) (cm := 3) (by norm_num)
    (by norm_num)
  refine ⟨chartInv_walkLaw_zero, sizeBiased_zero,
    fun _ _ hcp hcm => lawFamily_fibreCharge_zero_eq_barycentre hcp hcm, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [stop_fibreCharge_zero zero_le_one le_rfl]; norm_num
  · rw [p10]; norm_num
  · rw [m10]; norm_num
  · rw [stop_fibreCharge_zero le_rfl zero_le_one]; norm_num
  · rw [p01]; norm_num
  · rw [m01]; norm_num
  · rw [stop_fibreCharge_zero (by norm_num) (by norm_num)]; norm_num
  · rw [p23]; norm_num
  · rw [m23]; norm_num

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
