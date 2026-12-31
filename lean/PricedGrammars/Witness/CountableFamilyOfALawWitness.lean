/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PricedGrammars.Countable.Law
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import Mathlib.NumberTheory.ZetaValues
import PricedGrammars.Countable.FamilyOfALaw

/-!
# Witnesses: an infinite share scale along the family of a law

Along the family of a law the share scale is `ms_R(sp^y) = (d^γ_Q(R) + (M_Q y)(R))/y(R)`, infinite
exactly where the charge per node or `M_Q y` is
(`CountableSkeleton.shareScale_lawFamily_eq_top_iff`), which needs a rule with infinitely many
productions (`CountableSkeleton.shareScale_lawFamily_ne_top`). Two one-rule grammars show that both
happen.

* **An infinite charge per node.** `R → a_1 | a_2 | …` (all terminal), charge `γ(a_k) = 2^k`, law
  `Q(a_k) = 2^{−k}`: the mean matrix is zero and the charge per node is `∞`.
* **An infinite mean.** `R → ε | ⟨R⟩^k` (`k ≥ 1`) at the unit charge, law `Q(ε) = 1/2`,
  `Q(⟨R⟩^k) = 3/(π²k²)`: the charge per node is one and the mean `M_Q(R, R) = Σ_k 3/(π²k)` is `∞`.

## Main definitions

* `CountableSkeleton.FamilyOfALawWitness.doublingCharge`,
  `CountableSkeleton.FamilyOfALawWitness.halvingLaw` — the charge `2^k` and the law `2^{−k}` on
  the one-rule terminal skeleton `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`.
* `CountableSkeleton.FamilyOfALawWitness.powerSkeleton` — the one-rule skeleton `R → ε | ⟨R⟩^k`.
* `CountableSkeleton.FamilyOfALawWitness.inverseSquareLaw` — the law `Q(ε) = 1/2`,
  `Q(⟨R⟩^k) = 3/(π²k²)`.

## Main results

* `CountableSkeleton.FamilyOfALawWitness.chargePerNode_halvingLaw`,
  `CountableSkeleton.FamilyOfALawWitness.meanMatrix_halvingLaw`,
  `CountableSkeleton.FamilyOfALawWitness.shareScale_lawFamily_halvingLaw` — the charge per node is
  `∞`, the mean matrix is zero, and the share scale along the family is `∞` at every finite `y`.
* `CountableSkeleton.FamilyOfALawWitness.chargePerNode_inverseSquareLaw`,
  `CountableSkeleton.FamilyOfALawWitness.meanMatrix_inverseSquareLaw`,
  `CountableSkeleton.FamilyOfALawWitness.shareScale_lawFamily_inverseSquareLaw` — the charge per
  node at the unit charge is one, the mean is `∞`, and the share scale along the family is `∞` at
  every finite positive `y`.

## Modeling decisions

* The rule is `()`. On the terminal skeleton the production `k : ℕ` is `a_{k+1}`; on the power
  skeleton the production `k : ℕ` has `k` references to the rule, so `k = 0` is `ε`.
* The laws are given rows, read and never edited; the rows of the first are the numbers
  `CountableSkeleton.LeastFixedPointWitness.halfShares`, packaged by that profile's
  `CountableSkeleton.IsShareProfile.toPMF`.

## Scope

Witness grammars only (one rule each, with a rule with infinitely many productions); nothing general
is claimed here.

## Tags

witness, countable skeleton, family of a law, share scale, infinitely many productions
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FamilyOfALawWitness

open LeastFixedPointWitness

/-! ### An infinite charge per node -/

/-- **The charge** `γ(a_{k+1}) = 2^{k+1}` on the one-rule terminal skeleton. -/
def doublingCharge : ∀ R, terminalSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) => 2 ^ (k + 1)

/-- **The law** `Q(a_{k+1}) = 2^{−(k+1)}` on the one-rule terminal skeleton. -/
def halvingLaw : terminalSkeleton.ProperLaw := ⟨fun R => isShareProfile_halfShares.toPMF R⟩

/-- The rows of the law `Q(a_{k+1}) = 2^{−(k+1)}` on the one-rule terminal skeleton. -/
theorem halvingLaw_rows (R : Unit) (k : terminalSkeleton.Production R) :
    halvingLaw.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- **The charge per node is infinite**: `d^γ_Q(R) = Σ_k 2^{−(k+1)}·2^{k+1} = ∞`. Here the law is
`Q(a_{k+1}) = 2^{−(k+1)}` and the charge is `γ(a_{k+1}) = 2^{k+1}`, on the one-rule terminal
skeleton. -/
theorem chargePerNode_halvingLaw (R : Unit) :
    terminalSkeleton.chargePerNode doublingCharge halvingLaw.rows R = ⊤ := by
  rw [chargePerNode_apply]
  have h : ∀ k : terminalSkeleton.Production R,
      halvingLaw.rows R k * (doublingCharge R k : ℝ≥0∞) = 1 := by
    intro k
    rw [halvingLaw_rows, doublingCharge, ENNReal.coe_pow, ENNReal.coe_ofNat, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  rw [tsum_congr h, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

/-- **The mean matrix is zero**: every production is terminal. Here the law is
`Q(a_{k+1}) = 2^{−(k+1)}` on the one-rule terminal skeleton. -/
theorem meanMatrix_halvingLaw : terminalSkeleton.meanMatrix halvingLaw.rows = 0 := by
  funext R S
  simp [meanMatrix_apply]

/-- **The share scale along the family is infinite** at every `y` finite at the rule. Here the law
is `Q(a_{k+1}) = 2^{−(k+1)}` and the charge is `γ(a_{k+1}) = 2^{k+1}`, on the one-rule terminal
skeleton. -/
theorem shareScale_lawFamily_halvingLaw {y : Unit → ℝ≥0∞} (hfin : y () ≠ ⊤) (R : Unit) :
    terminalSkeleton.shareScale (terminalSkeleton.lawFamily doublingCharge halvingLaw y) R = ⊤ := by
  rw [shareScale_lawFamily, Pi.add_apply, chargePerNode_halvingLaw, top_add,
    ENNReal.top_div_of_ne_top hfin]

/-! ### An infinite mean -/

/-- **The one-rule skeleton** `R → ε | ⟨R⟩^k` (`k ≥ 1`): the rule is `()`, and its production
`k : ℕ` has `k` references to the rule (`k = 0` is `ε`). -/
abbrev powerSkeleton : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ k := Finsupp.single () k

/-- The rows `Q(k) = 3/(π²k²)` for `k ≥ 1`, plus the mass `1/2` at `k = 0` (in `ℝ`, `1/0² = 0`). -/
def inverseSquareRow (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (3 / Real.pi ^ 2 * (1 / (k : ℝ) ^ 2)) + if k = 0 then 2⁻¹ else 0

theorem tsum_inverseSquareRow : ∑' k, inverseSquareRow k = 1 := by
  have hs : HasSum (fun k : ℕ => 3 / Real.pi ^ 2 * (1 / (k : ℝ) ^ 2)) (1 / 2) := by
    have h := hasSum_zeta_two.mul_left (3 / Real.pi ^ 2)
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    rwa [show 3 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 / 2 by field_simp; norm_num] at h
  unfold inverseSquareRow
  rw [ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable,
    hs.tsum_eq, tsum_ite_eq]
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div,
    ENNReal.inv_two_add_inv_two]

/-- **The law** `Q(ε) = 1/2`, `Q(⟨R⟩^k) = 3/(π²k²)` on `R → ε | ⟨R⟩^k`. -/
def inverseSquareLaw : powerSkeleton.ProperLaw :=
  ⟨fun _ => ⟨inverseSquareRow, ENNReal.summable.hasSum_iff.mpr tsum_inverseSquareRow⟩⟩

/-- **The charge per node at the unit charge is one.** Here `Q(ε) = 1/2` and `Q(⟨R⟩^k) = 3/(π²k²)`
on `R → ε | ⟨R⟩^k`.
-/
theorem chargePerNode_inverseSquareLaw (R : Unit) :
    powerSkeleton.chargePerNode powerSkeleton.unitCharge inverseSquareLaw.rows R = 1 :=
  congrFun (chargePerNode_unitCharge inverseSquareLaw) R

/-- **The mean is infinite**: `M_Q(R, R) = Σ_k 3/(π²k) = ∞`. Here `Q(ε) = 1/2` and
`Q(⟨R⟩^k) = 3/(π²k²)` on `R → ε | ⟨R⟩^k`. -/
theorem meanMatrix_inverseSquareLaw (R S : Unit) :
    powerSkeleton.meanMatrix inverseSquareLaw.rows R S = ⊤ := by
  rw [meanMatrix_apply]
  have h : ∀ k : powerSkeleton.Production R, inverseSquareLaw.rows R k * (powerSkeleton.mult R k S :
      ℝ≥0∞) =
      ENNReal.ofReal (3 / Real.pi ^ 2 * (1 / (k : ℝ))) := by
    intro (k : ℕ)
    change inverseSquareRow k * ((Finsupp.single () k S : ℕ) : ℝ≥0∞) = _
    rw [Finsupp.single_apply, if_pos (Subsingleton.elim _ _), inverseSquareRow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [if_neg hk.ne', add_zero, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
        (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2 * (1 / (k : ℝ) ^ 2))]
      congr 1
      field_simp
  rw [tsum_congr h]
  by_contra hne
  have hsum := ENNReal.summable_toReal hne
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ 3 / Real.pi ^ 2 * (1 / (k : ℝ)) := fun k => by positivity
  simp only [ENNReal.toReal_ofReal (hnn _)] at hsum
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  exact Real.not_summable_one_div_natCast
    ((hsum.mul_left (Real.pi ^ 2 / 3)).congr fun k => by field_simp)

/-- **The share scale along the family is infinite** at the unit charge and every `y` finite and
positive at the rule. Here `Q(ε) = 1/2` and `Q(⟨R⟩^k) = 3/(π²k²)` on `R → ε | ⟨R⟩^k`. -/
theorem shareScale_lawFamily_inverseSquareLaw {y : Unit → ℝ≥0∞} (hpos : 0 < y ())
    (hfin : y () ≠ ⊤) (R : Unit) :
    powerSkeleton.shareScale (powerSkeleton.lawFamily powerSkeleton.unitCharge inverseSquareLaw y) R
        = ⊤ := by
  have hMy : (powerSkeleton.meanMatrix inverseSquareLaw.rows • y) R = ⊤ := by
    rw [NonnegKernel.smul_apply]
    refine top_le_iff.mp (le_trans ?_ (ENNReal.le_tsum (f := fun S =>
      powerSkeleton.meanMatrix inverseSquareLaw.rows R S * y S) ()))
    rw [meanMatrix_inverseSquareLaw, ENNReal.top_mul hpos.ne']
  rw [shareScale_lawFamily, Pi.add_apply, hMy, add_top, ENNReal.top_div_of_ne_top hfin]

end FamilyOfALawWitness

end CountableSkeleton

end PricedGrammars

end
