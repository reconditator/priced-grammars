/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import PricedGrammars.Classical.NonnegKernel.FirstPassageHarmonic
import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.SubsingletonPotential
import PricedGrammars.Countable.CoreRuleOneNodeBlocks
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.InliningMeans
import PricedGrammars.Countable.InliningShareScale

/-!
# The two-ray walk seen from a core rule set

The walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` on `ℤ` at its law
(`PricedGrammars.CountableSkeleton.TwoRayWalkWitness`) read at the core rule set `{R_0}` and at
`{R_{−1}, R_0, R_1}`. From `R_n`, `n ≠ 0`, the mean number of first visits to `R_0` is `6^{−|n|}`
(the vector `6^{−|n|}` is harmonic off `R_0` and bounded, and the mean matrix shrinks bounded
vectors by `3/4` per step), so the first-entrance mean at `R_0` is
`M^{{R_0}}(R_0, R_0) = 2·(3/8)·(1/6) = 1/8`, and the expected charge of the piece at the unit charge
is `d^{{R_0}} = 7/2` (the expected charge `4 = Σ_n 8^{−n}·d`). At every point `y = 4 + cp𝔥⁺ + cm𝔥⁻`
of the fibre, the core rule's share scale satisfies `ms·y(R_0) = 7/2 + y(R_0)/8`: `33/40` at
`(cp, cm) = (1, 0)`, `(0, 1)`, `(1/2, 1/2)` and `37/72` at `(2, 3)`. The reduced profile reads `y`
only at `R_0`, so the first three points have one reduced profile while their rows at `R_0` differ.
At the core rule set `{R_{−1}, R_0, R_1}` the productions of `R_0` reference only core rules, so the
core rule's share scale at `R_0` is one at every closed share profile with a solved charge of a
positive charge.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.evalENNReal_firstPassageSeries_walkLaw` — the first-passage
  mass from `R_n` to `R_0` is `6^{−|n|}`, `n ≠ 0`.
* `CountableSkeleton.TwoRayWalkWitness.firstEntranceKernel_walkLaw` — `M^{{R_0}}(R_0, R_0) = 1/8`.
* `CountableSkeleton.TwoRayWalkWitness.pieceExpectedCharge_walkLaw` — `d^{{R_0}}(R_0) = 7/2`.
* `CountableSkeleton.TwoRayWalkWitness.coreShareScale_fibreCharge_mul` — for `cp, cm ≥ 0`,
  `ms^{{R_0}}·(4 + cp + cm) = 7/2 + (4 + cp + cm)/8`;
  `CountableSkeleton.TwoRayWalkWitness.coreShareScale_fibreCharge_values` — the values `33/40`
  (three points) and `37/72`.
* `CountableSkeleton.TwoRayWalkWitness.reducedProfile_fibreCharge_eq` — equal `cp + cm` give equal
  reduced profiles at `{R_0}`; `CountableSkeleton.TwoRayWalkWitness.lawFamily_fibreCharge_ne` —
  the rows at `R_0` at `(1, 0)`, `(0, 1)` and `(1/2, 1/2)` are pairwise different.
* `CountableSkeleton.TwoRayWalkWitness.coreShareScale_three_eq_one` — at `{R_{−1}, R_0, R_1}`, the
  core rule's share scale at `R_0` is one, at every closed share profile with a solved charge of a
  positive charge.

## Modeling decisions

* The first-passage masses are read through
  `NonnegKernel.evalENNReal_firstPassageSeries_one_eq_of_harmonic`; the expected charge of the piece
  through `CountableSkeleton.expectedCharge_eq_potential_firstEntranceKernel` on the one-rule core
  rule set; the share-scale identity through `CountableSkeleton.coreShareScale_mul_eq`, whose
  row-mass hypothesis holds because the law finishes.

## Scope

A witness: one grammar, one law and its fibre. That every finite nonnegative harmonic vector is
a combination of `𝔥⁺` and `𝔥⁻` is not used here; it is
`CountableSkeleton.TwoRayWalkWitness.isHarmonic_iff_combination_extreme`.

## Tags

witness, walk, core rule set, first entrance, expected charge of the piece, share scale, reduced
profile
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-- The first-passage masses `6^{−|n|}` to `R_0` of the two-ray walk. -/
def hitR (n : ℤ) : ℝ := (1 / 6) ^ n.natAbs

theorem hitR_nonneg (n : ℤ) : 0 ≤ hitR n := by unfold hitR; positivity

theorem hitR_le_one (n : ℤ) : hitR n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- `6^{−|n|}` solves the walk's recurrence off `R_0`. -/
theorem upR_mul_hitR_add {n : ℤ} (hn : n ≠ 0) :
    upR n * hitR (n + 1) + downR n * hitR (n - 1) = hitR n := by
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -((j : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    have e1 : (-((j : ℤ) + 1) + 1).natAbs = j := by omega
    have e2 : (-((j : ℤ) + 1) - 1).natAbs = j + 2 := by omega
    have e3 : (-((j : ℤ) + 1)).natAbs = j + 1 := by omega
    rw [hitR, hitR, hitR, e1, e2, e3, upR_of_neg h, downR_of_neg h]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = (j : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e1 : ((j : ℤ) + 1 + 1).natAbs = j + 2 := by omega
    have e2 : ((j : ℤ) + 1 - 1).natAbs = j := by omega
    have e3 : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    rw [hitR, hitR, hitR, e1, e2, e3, upR_of_pos h, downR_of_pos h]
    ring

/-- **The first-passage masses to `R_0`**: from `R_n`, `n ≠ 0`, the mean number of first visits to
`R_0` under the two-ray walk's law is `6^{−|n|}`. -/
theorem evalENNReal_firstPassageSeries_walkLaw {n : ℤ} (hn : n ≠ 0) :
    evalENNReal ((twoRayWalk.meanMatrix walkLaw.rows).firstPassageSeries 0 n) 1 =
      ENNReal.ofReal (hitR n) := by
  set K := twoRayWalk.meanMatrix walkLaw.rows
  have hy : ∀ j : ℤ, j ≠ 0 → (K • fun n => ENNReal.ofReal (hitR n)) j = ENNReal.ofReal (hitR j) :=
    fun j hj => by
      rw [meanMatrix_walkLaw_smul_apply, ← ENNReal.ofReal_mul (upR_nonneg j),
        ← ENNReal.ofReal_mul (downR_nonneg j), ← ENNReal.ofReal_add
          (mul_nonneg (upR_nonneg j) (hitR_nonneg _)) (mul_nonneg (downR_nonneg j) (hitR_nonneg _)),
        upR_mul_hitR_add hj]
  refine NonnegKernel.evalENNReal_firstPassageSeries_one_eq_of_harmonic K
    (by simp [hitR]) hy hn ?_
  have hbound : ∀ N, (K.taboo {0} ^ N • fun n => ENNReal.ofReal (hitR n)) n ≤
      ENNReal.ofReal (3 / 4) ^ N := fun N => by
    calc (K.taboo {0} ^ N • fun n => ENNReal.ofReal (hitR n)) n
        ≤ (K ^ N • fun n => ENNReal.ofReal (hitR n)) n :=
          NonnegKernel.smul_mono_left (NonnegKernel.pow_le_pow_of_le
            (NonnegKernel.taboo_le K {0}) N) _ n
      _ ≤ (K ^ N • fun _ => (1 : ℝ≥0∞)) n :=
          NonnegKernel.smul_mono_right _ (fun j => ENNReal.ofReal_le_one.2 (hitR_le_one j)) n
      _ = ENNReal.ofReal (3 / 4) ^ N := by
          rw [meanMatrix_pow_smul_const tsum_walkLaw_mul_refCount N 1, mul_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) (fun N => zero_le) hbound
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **The first-entrance mean at `R_0`** under the two-ray walk's law is
`M^{{R_0}}(R_0, R_0) = 1/8`. -/
theorem firstEntranceKernel_walkLaw :
    (twoRayWalk.meanMatrix walkLaw.rows).firstEntranceKernel {0} ⟨0, Set.mem_singleton 0⟩
      ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (1 / 8) := by
  set K := twoRayWalk.meanMatrix walkLaw.rows
  rw [NonnegKernel.firstEntranceKernel_singleton_apply_self, NonnegKernel.firstReturnSeries,
    ← NonnegKernel.mul_smul_firstPassageVector K 0 1 0, one_mul, meanMatrix_walkLaw_smul_apply,
    NonnegKernel.firstPassageVector_of_ne K (by norm_num : (0 : ℤ) + 1 ≠ 0),
    NonnegKernel.firstPassageVector_of_ne K (by norm_num : (0 : ℤ) - 1 ≠ 0),
    evalENNReal_firstPassageSeries_walkLaw (by norm_num),
    evalENNReal_firstPassageSeries_walkLaw (by norm_num), upR_zero, downR_zero,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hitR_nonneg _))
      (mul_nonneg (by norm_num) (hitR_nonneg _))]
  congr 1
  norm_num [hitR]

/-- **The expected charge of the piece at `R_0`** is `d^{{R_0}}(R_0) = 7/2`: the expected charge `4`
is `Σ_n 8^{−n}·d`. Here the charge is the unit charge and the law is the two-ray walk's. -/
theorem pieceExpectedCharge_walkLaw :
    twoRayWalk.pieceExpectedCharge twoRayWalk.unitCharge walkLaw.rows {0} ⟨0, Set.mem_singleton 0⟩ =
      ENNReal.ofReal (7 / 2) := by
  have h := expectedCharge_eq_potential_firstEntranceKernel {0} twoRayWalk.unitCharge
    walkLaw.rows ⟨0, Set.mem_singleton 0⟩
  rw [expectedCharge_walkLaw, NonnegKernel.potential_apply_of_subsingleton,
    firstEntranceKernel_walkLaw, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num)] at h
  set d := twoRayWalk.pieceExpectedCharge twoRayWalk.unitCharge walkLaw.rows {0} ⟨0,
      Set.mem_singleton 0⟩
  calc d = ENNReal.ofReal (7 / 8) * (ENNReal.ofReal (1 - 1 / 8)⁻¹ * d) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ = ENNReal.ofReal (7 / 8) * 4 := by rw [← h]
    _ = ENNReal.ofReal (7 / 2) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **The two-ray walk's law finishes** at every rule; its expected size is `4`
(`CountableSkeleton.TwoRayWalkWitness.expectedCharge_walkLaw`). -/
theorem extinctionVector_walkLaw (n : ℤ) : twoRayWalk.extinctionVector walkLaw.rows n = 1 := by
  refine extinctionVector_eq_one_of_expectedSize_ne_top walkLaw ?_
  have hd : twoRayWalk.chargePerNode twoRayWalk.unitCharge walkLaw.rows = 1 :=
    funext chargePerNode_walkLaw
  have h := expectedCharge_walkLaw n
  rw [expectedCharge, hd] at h
  rw [expectedSize, h]
  norm_num

/-- At every set of rules the row mass of the two-ray walk's law is one. -/
theorem rowMass_walkLaw (V₀ : Set ℤ) (n : ℤ) : twoRayWalk.rowMass walkLaw.rows V₀ n = 1 :=
  le_antisymm (rowMass_le_one walkLaw V₀ n)
    (extinctionVector_walkLaw n ▸ extinctionVector_apply_le_rowMass V₀ walkLaw n)

theorem fibreCharge_zero (cp cm : ℝ) : fibreCharge cp cm 0 = ENNReal.ofReal (4 + cp + cm) := by
  simp [fibreCharge, fibreChargeR, hpR_zero, hmR_zero]

variable {cp cm : ℝ}

/-- **The core rule's share scale along the fibre**: for `cp, cm ≥ 0`, at the fibre point
`y = 4 + cp𝔥⁺ + cm𝔥⁻`, `ms^{{R_0}}·y(R_0) = 7/2 + y(R_0)/8`, with `y(R_0) = 4 + cp + cm`. Here the
charge is the unit charge and the profile is the family of the two-ray walk's law at the fibre
point; `𝔥⁺` and `𝔥⁻` are the rising and the falling harmonic vector. -/
theorem coreShareScale_fibreCharge_mul (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) {0} ⟨0, Set.mem_singleton 0⟩ * ENNReal.ofReal (4 + cp + cm) =
      ENNReal.ofReal (7 / 2) + ENNReal.ofReal (1 / 8) * ENNReal.ofReal (4 + cp + cm) := by
  obtain ⟨-, hx, hP⟩ := prices_fibreCharge hcp hcm
  have h := coreShareScale_mul_eq {0} hx (fun R => by rw [hP]; exact rowMass_walkLaw _ _)
    ⟨0, Set.mem_singleton 0⟩
  rw [hP, pieceExpectedCharge_walkLaw, NonnegKernel.smul_apply,
    tsum_eq_single ⟨0, Set.mem_singleton 0⟩ fun j hj => absurd (Subsingleton.elim j _) hj,
    firstEntranceKernel_walkLaw] at h
  rw [← fibreCharge_zero]
  exact h

/-- **The core rule's share scale in closed form**:
`ms^{{R_0}} = (7/2 + (4 + cp + cm)/8)/(4 + cp + cm)`. Here `cp, cm ≥ 0`, the charge is the unit
charge and the profile is the family of the two-ray walk's law at the fibre point of `(cp, cm)`. -/
theorem coreShareScale_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) {0} ⟨0, Set.mem_singleton 0⟩ =
      ENNReal.ofReal ((7 / 2 + (4 + cp + cm) / 8) / (4 + cp + cm)) := by
  have hs : 0 < 4 + cp + cm := by linarith
  have h := coreShareScale_fibreCharge_mul hcp hcm
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)] at h
  rw [ENNReal.ofReal_div_of_pos hs, show (7 / 2 + (4 + cp + cm) / 8 : ℝ) =
    7 / 2 + 1 / 8 * (4 + cp + cm) by ring, ← h, ENNReal.mul_div_cancel_right
    (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top]

/-- **The values**: `ms^{{R_0}} = 33/40` at `(cp, cm) = (1, 0)`, `(0, 1)`, `(1/2, 1/2)`, and `37/72`
at `(2, 3)`. Here the charge is the unit charge and the profile is the family of the two-ray walk's
law at the fibre point of `(cp, cm)`. -/
theorem coreShareScale_fibreCharge_values :
    twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
        (fibreCharge 1 0) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (33 / 40) ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1))
        (fibreCharge 0 1) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (33 / 40) ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge (1 / 2) (1 / 2)))
        (fibreCharge (1 / 2) (1 / 2)) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (33 / 40) ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3))
        (fibreCharge 2 3) {0} ⟨0, Set.mem_singleton 0⟩ = ENNReal.ofReal (37 / 72) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [coreShareScale_fibreCharge (by norm_num) (by norm_num)]
    norm_num

/-- **One reduced profile for equal `cp + cm`**: the reduced profile at `{R_0}` reads the fibre
point only at `R_0`, where it is `4 + cp + cm`, and the pricing output is the law at every point
(`CountableSkeleton.TwoRayWalkWitness.prices_fibreCharge`). Here `cp, cm, cp′, cm′ ≥ 0`, the charge
is the unit charge and the profile is the family of the two-ray walk's law at the fibre point. -/
theorem reducedProfile_fibreCharge_eq {cp' cm' : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (hcp' : 0 ≤ cp') (hcm' : 0 ≤ cm') (h : cp + cm = cp' + cm') :
    twoRayWalk.reducedProfile twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) {0} =
      twoRayWalk.reducedProfile twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp' cm'))
        (fibreCharge cp' cm') {0} := by
  obtain ⟨-, -, hP⟩ := prices_fibreCharge hcp hcm
  obtain ⟨-, -, hP'⟩ := prices_fibreCharge hcp' hcm'
  have hy : fibreCharge cp cm 0 = fibreCharge cp' cm' 0 := by
    rw [fibreCharge_zero, fibreCharge_zero, add_assoc, add_assoc, h]
  have hsum : ∀ (y : ℤ → ℝ≥0∞) {R : ℤ} (blk : twoRayWalk.Block {0} R),
      ∑' S, (twoRayWalk.blockMult {0} blk S : ℝ≥0∞) * y S =
        (twoRayWalk.blockMult {0} blk 0 : ℝ≥0∞) * y 0 := fun y R blk =>
    tsum_eq_single 0 fun S hS => by
      rw [blockMult_apply_of_notMem {0} (by simpa using hS) blk, Nat.cast_zero, zero_mul]
  funext R blk
  obtain ⟨r, hr⟩ := R
  obtain rfl : r = 0 := hr
  rw [reducedProfile, reducedProfile, hP, hP', hsum, hsum, hy]

/-- **The rows at `R_0` differ**: the share of `⟨R_1⟩` at `R_0` is `9/16`, `31/80` and `19/40` at
`(cp, cm) = (1, 0)`, `(0, 1)` and `(1/2, 1/2)`. Here the charge is the unit charge and the profile
is the family of the two-ray walk's law at the fibre point of `(cp, cm)`. -/
theorem lawFamily_fibreCharge_ne :
    twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0) 0 1 =
        ENNReal.ofReal (9 / 16) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1) 0 1 =
        ENNReal.ofReal (31 / 80) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge (1 / 2) (1 / 2)) 0 1 =
        ENNReal.ofReal (19 / 40) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [(lawFamily_fibreCharge_zero (by norm_num) (by norm_num)).2.1]
    norm_num

/-- The productions of `R_0` in the two-ray walk reference no rule outside `{R_{−1}, R_0, R_1}`. -/
theorem mult_zero_mem {p : twoRayWalk.Production 0} {S : ℤ} (h : twoRayWalk.mult 0 p S ≠ 0) :
    S ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [walk_mult_apply] at h
  fin_cases p <;> simp [shifts, Finsupp.single_apply] at h ⊢ <;> omega

/-- **On the two-ray walk at `{R_{−1}, R_0, R_1}` the core rule's share scale at `R_0` is one** at
every closed share profile with a solved charge of a positive charge: every production of `R_0`
references only core rules, so its one-node block keeps its share. -/
theorem coreShareScale_three_eq_one {γ : ∀ R, twoRayWalk.Production R → ℝ≥0}
    {m : ∀ R, twoRayWalk.Production R → ℝ≥0∞} {x : ℤ → ℝ≥0∞} (hγ : twoRayWalk.IsPositiveCharge γ)
    (hm : twoRayWalk.IsClosedShareProfile m) (hx : twoRayWalk.IsSolvedCharge γ m x) :
    twoRayWalk.coreShareScale γ m x {-1, 0, 1} ⟨0, by simp⟩ = 1 := by
  rw [coreShareScale_eq_shareScale_of_mult hγ hx _ fun p S h => mult_zero_mem h]
  exact hm 0

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
