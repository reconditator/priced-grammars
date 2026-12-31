/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PhantomShare

/-!
# A phantom production: `R → a | ⟨D⟩`, `D → ⟨D⟩`

Two rules, `R` (here `false`) with productions `a` (`false`) and `⟨D⟩` (`true`), and `D` (here
`true`) with the one production `⟨D⟩`, at the unit charge and the shares `(1/2, 1/2)` at `R`. The
rule `D` has no derivation, so the skeleton is not productive and lies outside the admissible
class. Every fixed point of the charged operator has `x(D) = ∞` and `x(R) = 2`, so the least fixed
point is that vector. At it the production `⟨D⟩` is a phantom: the pricing output is `1` at `a` and
`0` at `⟨D⟩`, the phantoms' share at `R` is `1/2`, the law's expected charge at `R` is `1` and
the harmonic part at `R` is `0`: `x(R) = 2 = 1 + 1 + 0`, the second term the potential of the
phantom.

## Main definitions

* `CountableSkeleton.PhantomShareWitness.phantomSkeleton` — the two rules.
* `CountableSkeleton.PhantomShareWitness.halfShares` — the shares `(1/2, 1/2)` at `R` and `1`
  at `D`.
* `CountableSkeleton.PhantomShareWitness.phantomFixedPoint` — the vector `x(R) = 2`,
  `x(D) = ∞`.

## Main results

* `CountableSkeleton.PhantomShareWitness.not_isProductive_true` — `D` is not productive.
* `CountableSkeleton.PhantomShareWitness.chargedPhiAtShares_eq_iff` — the fixed points of the
  charged operator are exactly `phantomFixedPoint`.
* `CountableSkeleton.PhantomShareWitness.chargedLfp_eq` — the least fixed point is
  `phantomFixedPoint`.
* `CountableSkeleton.PhantomShareWitness.pricingOutput_false`,
  `CountableSkeleton.PhantomShareWitness.pricingOutput_true` — `P_x(a|R) = 1`,
  `P_x(⟨D⟩|R) = 0`.
* `CountableSkeleton.PhantomShareWitness.phantomShare_false` — `dft(R) = 1/2`.
* `CountableSkeleton.PhantomShareWitness.expectedCharge_false`,
  `CountableSkeleton.PhantomShareWitness.harmonicPart_false` — the law's expected charge at
  `R` is `1`, the harmonic part at `R` is `0`.

## Modeling decisions

* **Rules and productions are booleans.** The rule `R` is `false`, `D` is `true`; at `R` the
  production `false` is `a` and `true` is `⟨D⟩`; `D` has the one production `()`.

## Scope

This module is a witness: one hand-built skeleton, not productive; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, phantom production, phantoms' share
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PhantomShareWitness

/-- **The two rules** `R → a | ⟨D⟩` (`R = false`; production `false` is `a`, `true` is `⟨D⟩`) and
`D → ⟨D⟩` (`D = true`, one production). -/
abbrev phantomSkeleton : CountableSkeleton Bool where
  Production v := cond v Unit Bool
  countable v := by
    cases v
    · exact inferInstanceAs (Countable Bool)
    · exact inferInstanceAs (Countable Unit)
  nonempty v := by
    cases v
    · exact inferInstanceAs (Nonempty Bool)
    · exact inferInstanceAs (Nonempty Unit)
  mult v := match v with
    | false => fun (b : Bool) => if b then Finsupp.single true 1 else 0
    | true => fun _ => Finsupp.single true 1

/-- **The shares** `(1/2, 1/2)` at `R` and `1` at `D`. -/
def halfShares : ∀ R, phantomSkeleton.Production R → ℝ≥0∞ := fun v _ => cond v 1 2⁻¹

/-- **The vector** `x(R) = 2`, `x(D) = ∞`. -/
def phantomFixedPoint : Bool → ℝ≥0∞ := fun v => cond v ⊤ 2

/-- The production charge of `D`'s production at the unit charge is `1 + y(D)`. -/
theorem prodCharge_true (y : Bool → ℝ≥0∞) (p : phantomSkeleton.Production true) :
    phantomSkeleton.prodCharge phantomSkeleton.unitCharge y p = 1 + y true := by
  simp [prodCharge, unitCharge]

/-- The production charge of `a` at the unit charge is `1`. -/
theorem prodCharge_false_false (y : Bool → ℝ≥0∞) :
    phantomSkeleton.prodCharge phantomSkeleton.unitCharge y (R := false) false = 1 := by
  simp [prodCharge, unitCharge]

/-- The production charge of `⟨D⟩` at the unit charge is `1 + y(D)`. -/
theorem prodCharge_false_true (y : Bool → ℝ≥0∞) :
    phantomSkeleton.prodCharge phantomSkeleton.unitCharge y (R := false) true = 1 + y true := by
  simp [prodCharge, unitCharge]

/-- The sum over the two productions of `R`. -/
theorem tsum_false (f : phantomSkeleton.Production false → ℝ≥0∞) :
    ∑' b, f b = f false + f true := by
  change ∑' b : Bool, f b = _
  rw [tsum_fintype, add_comm]
  exact Fintype.sum_bool f

/-- **The shares are a share profile.** -/
theorem isShareProfile_halfShares : phantomSkeleton.IsShareProfile halfShares := by
  refine ⟨fun R b => ?_, fun R => ?_⟩
  · cases R <;> simp [halfShares]
  · cases R
    · rw [shareScale_apply, tsum_false]
      simp only [halfShares, cond_false]
      exact ENNReal.inv_two_add_inv_two
    · change ∑' _ : Unit, halfShares true () = 1
      simp [halfShares]

/-- The charged operator at `D`, at the unit charge and the shares `1` there, is `y ↦ 1 + y(D)`. -/
theorem chargedPhiAtShares_true (y : Bool → ℝ≥0∞) :
    phantomSkeleton.chargedPhiAtShares phantomSkeleton.unitCharge halfShares y true =
      1 + y true := by
  rw [chargedPhiAtShares_apply]
  change (∑' p : Unit, _)⁻¹ = _
  simp [halfShares, prodCharge_true]

/-- The charged operator at `R`, at the unit charge and the shares `(1/2, 1/2)` at `R`:
`(1/2 + (1/2)/(1 + y(D)))⁻¹`. -/
theorem chargedPhiAtShares_false (y : Bool → ℝ≥0∞) :
    phantomSkeleton.chargedPhiAtShares phantomSkeleton.unitCharge halfShares y false =
      (2⁻¹ + 2⁻¹ / (1 + y true))⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_false, prodCharge_false_false, prodCharge_false_true]
  simp [halfShares]

/-- **`D` is not productive**: its one production references `D` itself. -/
theorem not_isProductive_true : ¬ phantomSkeleton.IsProductive true := by
  suffices h : ∀ R, phantomSkeleton.IsProductive R → R = true → False from fun hD => h _ hD rfl
  intro R hR
  induction hR with
  | @step R p _ ih =>
    intro hRt
    subst hRt
    exact ih true (by simp) rfl

/-- **The fixed points of the charged operator at the unit charge and the shares `(1/2, 1/2)` at `R`
are exactly `phantomFixedPoint`**: `x(D) = 1 + x(D)` forces `x(D) = ∞`, and then
`x(R) = (1/2)⁻¹ = 2`. -/
theorem chargedPhiAtShares_eq_iff (y : Bool → ℝ≥0∞) :
    phantomSkeleton.chargedPhiAtShares phantomSkeleton.unitCharge halfShares y = y ↔
      y = phantomFixedPoint := by
  have hR : (2⁻¹ + 2⁻¹ / (1 + (⊤ : ℝ≥0∞)))⁻¹ = 2 := by simp
  constructor
  · intro h
    have hD : y true = ⊤ := by
      have h1 := congrFun h true
      rw [chargedPhiAtShares_true] at h1
      by_contra hne
      have : (1 : ℝ≥0∞) + y true ≠ y true := fun heq =>
        one_ne_zero ((ENNReal.add_left_inj hne).mp (heq.trans (zero_add _).symm))
      exact this h1
    funext v
    cases v
    · rw [← congrFun h false, chargedPhiAtShares_false, hD, hR]
      rfl
    · exact hD
  · rintro rfl
    funext v
    cases v
    · rw [chargedPhiAtShares_false]
      exact hR
    · rw [chargedPhiAtShares_true]
      simp [phantomFixedPoint]

/-- **The least fixed point at the unit charge and the shares `(1/2, 1/2)` at `R` is `x(R) = 2`,
`x(D) = ∞`.** -/
theorem chargedLfp_eq :
    phantomSkeleton.chargedLfp phantomSkeleton.unitCharge halfShares =
      phantomFixedPoint :=
  (chargedPhiAtShares_eq_iff _).mp (chargedPhiAtShares_chargedLfp _ _)

/-- **The pricing output at `a` is `1`**, at the unit charge, the shares `(1/2, 1/2)` at `R` and the
vector `x(R) = 2`, `x(D) = ∞`. -/
theorem pricingOutput_false :
    phantomSkeleton.pricingOutput phantomSkeleton.unitCharge halfShares phantomFixedPoint false
      false = 1 := by
  rw [pricingOutput_apply, prodCharge_false_false]
  simp [halfShares, phantomFixedPoint, ENNReal.inv_mul_cancel]

/-- **The pricing output at the phantom `⟨D⟩` is `0`**, at the unit charge, the shares `(1/2, 1/2)`
at `R` and the vector `x(R) = 2`, `x(D) = ∞`. -/
theorem pricingOutput_true :
    phantomSkeleton.pricingOutput phantomSkeleton.unitCharge halfShares phantomFixedPoint false
      true = 0 := by
  rw [pricingOutput_apply, prodCharge_false_true]
  simp [phantomFixedPoint]

/-- **The phantoms' share at `R` is `1/2`**: `⟨D⟩` is the one phantom, at the unit charge, the
shares `(1/2, 1/2)` at `R` and the vector `x(R) = 2`, `x(D) = ∞`. -/
theorem phantomShare_false :
    phantomSkeleton.phantomShare phantomSkeleton.unitCharge halfShares phantomFixedPoint
      false = 2⁻¹ := by
  rw [phantomShare, tsum_false]
  simp [IsPhantom, prodCharge_false_false, prodCharge_false_true, phantomFixedPoint, halfShares]

/-- The mean matrix of the pricing output at `phantomFixedPoint` vanishes on the row of `R`, at the
unit charge and the shares `halfShares`. -/
theorem meanMatrix_false (S : Bool) :
    phantomSkeleton.meanMatrix (phantomSkeleton.pricingOutput phantomSkeleton.unitCharge
      halfShares phantomFixedPoint) false S = 0 := by
  rw [meanMatrix_apply, tsum_false, pricingOutput_true]
  simp

/-- The powers of the mean matrix beyond the zeroth vanish on the row of `R`, for the pricing output
at the unit charge, the shares `(1/2, 1/2)` at `R` and the vector `x(R) = 2`, `x(D) = ∞`. -/
theorem pow_succ_meanMatrix_false (n : ℕ) (S : Bool) :
    (phantomSkeleton.meanMatrix (phantomSkeleton.pricingOutput phantomSkeleton.unitCharge
      halfShares phantomFixedPoint) ^ (n + 1)) false S = 0 := by
  rw [pow_succ', NonnegKernel.mul_apply]
  simp [meanMatrix_false]

/-- **The law's expected charge at `R` is `1`**, at the unit charge; the law is the pricing output
at the unit charge, the shares `(1/2, 1/2)` at `R` and the vector `x(R) = 2`, `x(D) = ∞`. -/
theorem expectedCharge_false :
    phantomSkeleton.expectedCharge phantomSkeleton.unitCharge
      (phantomSkeleton.pricingOutput phantomSkeleton.unitCharge halfShares phantomFixedPoint)
      false = 1 := by
  rw [expectedCharge_apply, tsum_eq_single 0 fun n hn => ?_]
  · rw [pow_zero, one_smul, chargePerNode_apply, tsum_false, pricingOutput_false,
      pricingOutput_true]
    simp [unitCharge]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [NonnegKernel.smul_apply]
    simp [pow_succ_meanMatrix_false]

/-- **The harmonic part at `R` is `0`**, at the unit charge, the shares `(1/2, 1/2)` at `R` and the
vector `x(R) = 2`, `x(D) = ∞`. -/
theorem harmonicPart_false :
    phantomSkeleton.harmonicPart phantomSkeleton.unitCharge halfShares phantomFixedPoint
      false = 0 := by
  rw [harmonicPart_apply]
  refine le_antisymm ((iInf_le _ 1).trans_eq ?_) zero_le
  rw [NonnegKernel.smul_apply]
  simp [pow_succ_meanMatrix_false]

end PhantomShareWitness

end CountableSkeleton

end PricedGrammars

end
