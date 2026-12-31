/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Countable.SecantWalk
public import PricedGrammars.Witness.CountableFixedPointUniquenessWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# Witness: the row masses of a pair's secant walk need not decrease

For a nonnegative kernel that is substochastic at every rule, the row masses of its powers decrease
and tend to their infimum. The kernel of the secant walk is defined at every pair of vectors, and at
some pairs it is not substochastic: on the loop `S → ⟨S⟩` at the unit charge and the share `2`, at
the pair `(9, 9)`, its one entry is `81/50`, the row mass of its `n`-th power is `(81/50)^n`, and
the infimum over `n` is `1`, taken at `n = 0`, while the row masses increase to `∞`.

## Main results

* `NonnegKernel.antitone_and_tendsto_tsum_pow_of_isSubstochastic` — for a substochastic kernel the
  row masses of the powers are antitone and tend to the harmonic part of the constant one.
* `CountableSkeleton.SecantWalkRowMassWitness.witness_loop_secantWalkKernel_rowMass` — the witness.

## Modeling decisions

* The loop is `LocalExtinctionCertificateWitness.loop` on the one rule of `Unit`; the share is
  `FixedPointUniquenessWitness.twoShares`. The vectors of the pair are the constant `9`.
* The harmonic part of the constant one is the infimum over `n` of the row masses of the `n`-th
  powers (`NonnegKernel.harmonicPart`).

## Scope

* The witness is one grammar at one pair of vectors. At which pairs the kernel of the secant walk is
  substochastic is not treated here.

## Tags

countable skeleton, secant walk, substochastic kernel, harmonic part, witness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

/-- **The row masses of a substochastic kernel decrease to the harmonic part of one**: if every row
mass of `K` is at most one, then at every index `i` the masses `∑_j K^n(i, j)` are antitone in `n`
and tend to `K.harmonicPart 1 i`, their infimum. -/
theorem antitone_and_tendsto_tsum_pow_of_isSubstochastic {ι : Type*} {K : NonnegKernel ι}
    (hK : K.IsSubstochastic) (i : ι) :
    Antitone (fun n : ℕ => ∑' j, (K ^ n) i j) ∧
      Tendsto (fun n : ℕ => ∑' j, (K ^ n) i j) atTop (𝓝 (K.harmonicPart 1 i)) := by
  have hex : K.IsExcessive 1 := fun a => by
    simpa [NonnegKernel.smul_apply] using hK a
  have hval : ∀ n : ℕ, ∑' j, (K ^ n) i j = (K ^ n • (1 : ι → ℝ≥0∞)) i := fun n => by
    simp [NonnegKernel.smul_apply]
  have ha : Antitone (fun n : ℕ => ∑' j, (K ^ n) i j) := fun a b hab => by
    simp only [hval]
    exact hex.antitone_pow_smul hab i
  refine ⟨ha, ?_⟩
  have h := tendsto_atTop_iInf ha
  rwa [show ⨅ n, ∑' j, (K ^ n) i j = K.harmonicPart 1 i by
    rw [harmonicPart_apply]; exact iInf_congr hval] at h

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace SecantWalkRowMassWitness

open LocalExtinctionCertificateWitness FixedPointUniquenessWitness

/-- The one entry of the kernel at the pair `(9, 9)`: `2 · (9/10)² = 81/50`. Here the kernel is that
of the secant walk of the loop `S → ⟨S⟩`, at the unit charge and the share `2`. -/
theorem secantWalkKernel_loop_nine :
    loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) () () = 81 / 50 := by
  have h9 : (9 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h1 : loop.secantMap loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) () () = 81 / 50 := by
    have : loop.secantMap loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) () () =
        2 * (9 / (1 + 9)) * (9 / (1 + 9)) := by
      simp [secantMap, meanMatrix_apply, secantRow, prodCharge, twoShares, unitCharge]
    rw [this, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_add]
    norm_num
  rw [secantWalkKernel, NonnegKernel.doobTransform_apply, h1,
    ENNReal.mul_div_cancel_right (by norm_num) h9]

/-- The row mass of the `n`-th power is `(81/50)^n`. Here the kernel is that of the secant walk of
the loop `S → ⟨S⟩` at the pair `(9, 9)`, at the unit charge and the share `2`. -/
theorem tsum_secantWalkKernel_loop_nine_pow (n : ℕ) :
    ∑' S, (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) ^ n) () S =
      (81 / 50) ^ n := by
  set K := loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) with hK
  have h1 : ∀ v : Unit → ℝ≥0∞, (K • v) () = 81 / 50 * v () := fun v => by
    rw [NonnegKernel.smul_apply, tsum_fintype]
    simp [hK, secantWalkKernel_loop_nine]
  have h2 : ∀ k : ℕ, (K ^ k • (1 : Unit → ℝ≥0∞)) () = (81 / 50) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, h1, ih, pow_succ']
  rw [← h2 n]
  simp [NonnegKernel.smul_apply]

/-- **The row masses of a pair's secant walk can increase.** On the loop `S → ⟨S⟩` at the unit
charge and the share `2`, a positive charge and unnormalised shares, at the pair `(9, 9)`: the
kernel of the secant walk is not substochastic, the row mass of its `n`-th power is `(81/50)^n`,
these masses are strictly increasing in `n` and tend to `∞`, and their infimum, the harmonic part of
the constant one, is `1`. -/
theorem witness_loop_secantWalkKernel_rowMass :
    loop.IsPositiveCharge loop.unitCharge ∧ loop.IsUnnormalizedShares twoShares ∧
    ¬ (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9)).IsSubstochastic ∧
    (∀ n : ℕ, ∑' S, (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9) ^ n)
      () S = (81 / 50) ^ n) ∧
    StrictMono (fun n : ℕ => ∑' S, (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9)
      (fun _ => 9) ^ n) () S) ∧
    Tendsto (fun n : ℕ => ∑' S, (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9)
      (fun _ => 9) ^ n) () S) atTop (𝓝 ⊤) ∧
    (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9) (fun _ => 9)).harmonicPart 1 () =
      1 := by
  have hr : (1 : ℝ≥0∞) < 81 / 50 := by
    rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
    norm_num
  have hmono : StrictMono (fun n : ℕ => (81 / 50 : ℝ≥0∞) ^ n) :=
    strictMono_nat_of_lt_succ fun n => by
      have h0 : (81 / 50 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hr).ne'
      have ht : (81 / 50 : ℝ≥0∞) ^ n ≠ ⊤ :=
        ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp))
      rw [pow_succ]
      exact lt_of_le_of_ne (le_mul_of_one_le_right' hr.le) fun h => hr.ne
        ((ENNReal.mul_right_inj h0 ht).mp ((mul_one _).trans h))
  refine ⟨fun _ _ => by simp [unitCharge], fun _ _ => by simp [twoShares], fun h => ?_,
    tsum_secantWalkKernel_loop_nine_pow, ?_, ?_, ?_⟩
  · have h1 := h ()
    have h2 := tsum_secantWalkKernel_loop_nine_pow 1
    rw [pow_one, pow_one] at h2
    exact absurd h1 (by rw [h2]; exact not_le.mpr hr)
  · simpa only [tsum_secantWalkKernel_loop_nine_pow] using hmono
  · simpa only [tsum_secantWalkKernel_loop_nine_pow] using
      ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hr
  · rw [NonnegKernel.harmonicPart_apply]
    have hval : ∀ n : ℕ, (loop.secantWalkKernel loop.unitCharge twoShares (fun _ => 9)
        (fun _ => 9) ^ n • (1 : Unit → ℝ≥0∞)) () = (81 / 50) ^ n := fun n => by
      rw [← tsum_secantWalkKernel_loop_nine_pow n]
      simp [NonnegKernel.smul_apply]
    simp only [hval]
    exact le_antisymm ((iInf_le _ 0).trans_eq (pow_zero _)) (le_iInf fun n => one_le_pow₀ hr.le)

end SecantWalkRowMassWitness

end CountableSkeleton

end PricedGrammars
