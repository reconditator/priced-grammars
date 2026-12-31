/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.Lumping
public import PricedGrammars.Witness.CountableExactnessTestWitness
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.NearestNeighbourWalk
import PricedGrammars.Witness.CountableBranchingWalkWallWitness

/-!
# The walk family: no type-resolved limit, and a lumped mean above the local rate

On the walk family `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩`
(`n ∈ ℤ`) at `(1 − mw/2, (mw/2)pw², mw·pw(1−pw), (mw/2)(1−pw)²)`
(`CountableSkeleton.SurvivingOutputWitness.familyLaw`), the mean matrix is the nearest-neighbour
kernel with weights `mw·pw` up and `mw(1−pw)` down, and the global rate is `mw` at every rule.
The mean number of nodes at depth `n` at a fixed rule `S` is a vanishing fraction of
`mw^n`, while the mean size of generation `n` is exactly `mw^n`: the type-resolved generation
means have no nonzero limit direction at the global rate. The law is lumpable with one class whose
mean is `mw`; at `(mw, pw) = (3/2, 9/10)` that mean, `3/2`, exceeds the local rate `9/10`.

## Main results

* `CountableSkeleton.WalkFamilyRatesWitness.tendsto_meanMatrix_pow_apply_div_globalRate_pow` —
  `M^n(R, S)/ρ_glob(R)^n → 0` at all rules `R`, `S`, for every `mw ≤ 2`, `pw ≤ 1`.
* `CountableSkeleton.WalkFamilyRatesWitness.meanMatrix_pow_smul_one_div_globalRate_pow` —
  `(M^n 𝟙)(R)/ρ_glob(R)^n = 1` for `0 < mw ≤ 2`.
* `CountableSkeleton.WalkFamilyRatesWitness.isLumpable_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.lumpedMeanMatrix_familyLaw` — one class, mean `mw`.
* `CountableSkeleton.WalkFamilyRatesWitness.localRate_survivingLaw_lt_lumpedMeanMatrix` — at
  `(3/2, 9/10)`: `ρ_loc = 9/10 < 3/2 = M_𝔓`.
* `CountableSkeleton.WalkFamilyRatesWitness.isLumpingOf_chargeTable_familyLaw`,
  `CountableSkeleton.WalkFamilyRatesWitness.chargeTransform_familyLaw_eq` — at the unit charge the
  charge table lumps onto one binary rule whatever `pw`, so laws with equal `mw` have equal
  charge transforms `L_x`.

## Modeling decisions

* The generation means are the entries and row sums of the powers of the mean matrix
  `CountableSkeleton.meanMatrix`; the decay is
  `NonnegKernel.tendsto_pow_apply_div_pow_of_nearestNeighbour`.
* The one-class quotient is `CountableSkeleton.lumpedMeanMatrix` at the constant class map; its one
  entry is the spectral radius of the one-by-one quotient mean matrix.

## Scope

A witness on one grammar with infinitely many rules, at the laws of the family. The rate of the
decay (order `n^{−1/2}`) is not stated; the statements are on the generation means, not on the
random generations.

## Tags

witness, countable skeleton, walk family, generation means, R-null, lumpable
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkFamilyRatesWitness

open SurvivingOutputWitness BranchingWalkWallWitness

theorem mul_add_mul_one_sub {mw pw : ℝ≥0} (hpw : pw ≤ 1) : mw * pw + mw * (1 - pw) = mw := by
  rw [← mul_add, add_tsub_cancel_of_le hpw, mul_one]

/-- **The type-resolved generation means of the walk family of laws on the binary walk vanish at the
global rate**: at every `mw ≤ 2`, `pw ≤ 1` and all rules `R`, `S`, `M^n(R, S)/ρ_glob(R)^n → 0`. -/
theorem tendsto_meanMatrix_pow_apply_div_globalRate_pow {mw pw : ℝ≥0} (hmw : mw ≤ 2)
    (hpw : pw ≤ 1) (R S : ℤ) :
    Tendsto (fun n => (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows ^ n) R S /
      binaryWalk.globalRate (familyLaw mw pw hmw hpw).rows R ^ n) atTop (𝓝 0) := by
  have h := NonnegKernel.tendsto_pow_apply_div_pow_of_nearestNeighbour
    (meanMatrix_familyLaw_apply hmw hpw) R S
  rw [mul_add_mul_one_sub hpw] at h
  simpa only [globalRate_familyLaw hmw hpw R] using h

/-- **The total generation means of the walk family grow exactly at the global rate**: for
`0 < mw ≤ 2` and `pw ≤ 1`, `(M^n 𝟙)(R)/ρ_glob(R)^n = 1` at every rule `R` and every `n`. Here the
walk family is `Q_{mw,pw}` on the binary walk, `M` is its mean matrix and `ρ_glob` its global rate.
-/
theorem meanMatrix_pow_smul_one_div_globalRate_pow {mw pw : ℝ≥0} (hmw0 : 0 < mw)
    (hmw : mw ≤ 2) (hpw : pw ≤ 1) (R : ℤ) (n : ℕ) :
    (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows ^ n • fun _ => (1 : ℝ≥0∞)) R /
      binaryWalk.globalRate (familyLaw mw pw hmw hpw).rows R ^ n = 1 := by
  rw [NonnegKernel.pow_smul_one_of_nearestNeighbour (meanMatrix_familyLaw_apply hmw hpw),
    mul_add_mul_one_sub hpw, globalRate_familyLaw hmw hpw R]
  exact ENNReal.div_self (pow_ne_zero _ (ENNReal.coe_ne_zero.2 hmw0.ne'))
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)

/-- **The walk family is lumpable with one class.** Here the walk family is `Q_{mw,pw}` on the
binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem isLumpable_familyLaw {mw pw : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1) :
    binaryWalk.IsLumpable (familyLaw mw pw hmw hpw).rows (fun _ => ()) := by
  intro R R' _ c
  simp only [familyLaw_rows, Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- **The one-class mean of the walk family is `mw`.** Here the walk family is `Q_{mw,pw}` on the
binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem lumpedMeanMatrix_familyLaw {mw pw : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1) :
    binaryWalk.lumpedMeanMatrix (familyLaw mw pw hmw hpw).rows (fun _ => ()) () () = mw := by
  rw [(isLumpable_familyLaw hmw hpw).lumpedMeanMatrix_apply 0, classCountMean]
  refine (tsum_congr fun p => ?_).trans (tsum_familyLaw_mul_refCount mw pw hmw hpw 0)
  rw [mapDomain_mult, Finsupp.single_eq_same]

/-- **The lumped mean of the walk family exceeds its local rate** at `(mw, pw) = (3/2, 9/10)`: the
one-class mean is `3/2` while the local rate is `9/10` at every rule. Here the walk family is
`Q_{mw,pw}` on the binary walk. -/
theorem localRate_survivingLaw_lt_lumpedMeanMatrix (R : ℤ) :
    binaryWalk.localRate survivingLaw.rows R = 9 / 10 ∧
      binaryWalk.lumpedMeanMatrix survivingLaw.rows (fun _ => ()) () () = 3 / 2 ∧
      binaryWalk.localRate survivingLaw.rows R <
        binaryWalk.lumpedMeanMatrix survivingLaw.rows (fun _ => ()) () () := by
  have h1 := localRate_survivingLaw R
  have h2 : binaryWalk.lumpedMeanMatrix survivingLaw.rows (fun _ => ()) () () = 3 / 2 := by
    rw [survivingLaw, lumpedMeanMatrix_familyLaw, ENNReal.coe_div (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).1 (by norm_num)

/-- **The charge table of the walk family of laws on the binary walk lumps onto one binary rule**:
at the unit charge and any `x`, the table `Q(p|R)·x` lumps along the constant class map onto `S → ε
| ⟨S⟩⟨S⟩` with rows `(1 − mw/2)·x`, `(mw/2)·x`, whatever `pw`. -/
theorem isLumpingOf_chargeTable_familyLaw {mw pw : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1)
    (x : ℝ≥0∞) :
    binaryWalk.IsLumpingOf ExactnessTestWitness.binarySkeleton (fun _ => ())
      (fun R p => (familyLaw mw pw hmw hpw).rows R p * x ^ (binaryWalk.unitCharge R p : ℝ))
      (fun _ b => if b then ((mw / 2 : ℝ≥0) : ℝ≥0∞) * x else ((1 - mw / 2 : ℝ≥0) : ℝ≥0∞) * x) := by
  intro R c
  obtain ⟨k, rfl⟩ : ∃ k, c = Finsupp.single () k := ⟨c (), by ext; simp⟩
  have hbody : ∀ p : Fin 4, (binaryWalk.mult R p).mapDomain (fun _ => ()) =
      Finsupp.single () (if p = 0 then 0 else 2) := fun p => by
    rw [mapDomain_mult, refCount_shift]
  simp only [hbody, unitCharge, NNReal.coe_one, ENNReal.rpow_one, familyLaw_rows]
  rw [tsum_fintype, Fin.sum_univ_four, ExactnessTestWitness.tsum_bool]
  simp only [Fin.isValue, if_true, Fin.reduceEq, if_false, Finsupp.single_eq_single_iff,
    Bool.false_eq_true, true_and]
  have h123 := familyRow_one_add_two_add_three mw pw hpw
  have hrow0 : familyRow mw pw 0 = 1 - mw / 2 := rfl
  have h20 : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 2 := (Finsupp.single_ne_zero.2 two_ne_zero).symm
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hrow0]
  rcases eq_or_ne k 2 with rfl | hk2
  · simp only [true_or, if_true, show ¬ ((0 : ℕ) = 2) by norm_num, if_neg h20, add_zero]
    rw [if_neg (by tauto), zero_add, ← h123]
    push_cast
    ring
  · have h0k : (0 : Unit →₀ ℕ) ≠ Finsupp.single () k := (Finsupp.single_ne_zero.2 hk0).symm
    simp [Ne.symm hk0, Ne.symm hk2, h0k, hk0]

/-- **The charge transform of the walk family does not depend on `pw`**: at the unit charge, two
laws of the walk family with the same `mw` have the same charge transform `L_x` at every `x` and
every pair of rules, whatever their `pw` — so `(3/2, 9/10)` (cell 6, `isCell6_survivingLaw`) and
`(3/2, 1/2)` share `L_x`. Here the walk family is `Q_{mw,pw}` on the binary walk, with `mw ≤ 2` and
`pw ≤ 1`. -/
theorem chargeTransform_familyLaw_eq {mw pw pw' : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1)
    (hpw' : pw' ≤ 1) (x : ℝ≥0∞) (R R' : ℤ) :
    binaryWalk.chargeTransform binaryWalk.unitCharge (familyLaw mw pw hmw hpw).rows x R =
      binaryWalk.chargeTransform binaryWalk.unitCharge (familyLaw mw pw' hmw hpw').rows x R' := by
  rw [chargeTransform_eq_extinctionVector, chargeTransform_eq_extinctionVector,
    (isLumpingOf_chargeTable_familyLaw hmw hpw x).extinctionVector_eq_comp,
    (isLumpingOf_chargeTable_familyLaw hmw hpw' x).extinctionVector_eq_comp]
  rfl

end WalkFamilyRatesWitness

end CountableSkeleton

end PricedGrammars
