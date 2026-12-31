/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Witness.ShareScalePathWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.FiniteRuleDialCopy
import PricedGrammars.Countable.FiniteRuleShareScalePricedLaw
import PricedGrammars.Witness.ShareScalePathResolventWitness

/-!
# The critical irreducible pair on the dial's copy at share scales `5/4` and `1001/1000`

The pair `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the law `(2/5, 3/10, 3/10)`, `(6/7, 1/7)` and
the unit charge (`ShareScalePathWitness.irredPair`, critical: `ρ(M_Q) = 1`), read as a countable
skeleton. At every share scale `𝔰 > 1`, the uncapped depth-unrolled copy read at the read-off at
share scale `𝔰` has least fixed point `𝔰^{−k}Γ̄^{γ_u,𝔰}_Q(R)` at `(R, k)` (so the value at depth `k`
times `𝔰^k` is the value at depth `0`), the law's expected charge on the copy is the same, and the
copy's output rows at every depth are the law `(2/5, 3/10, 3/10)`, `(6/7, 1/7)`. At depth `0` the
value is the resolvent: `(156/37, 956/259)` at `𝔰 = 5/4` and `(1701000/1601, 10207000/11207)` at
`𝔰 = 1001/1000`.

## Main definitions

* `pairCopy`, `pairCharge`, `copyLaw` — the countable form of the pair, its unit charge, its law.

## Main results

* `copy_chargedLfp` — `𝔰 > 1`: the copy's least fixed point at `(R, k)` is
  `𝔰^{−k}Γ̄^{γ_u,𝔰}_Q(R)`, the finite resolvent read in `[0, ∞]`.
* `pow_mul_copy_chargedLfp` — the value at depth `k` times `𝔰^k` is the value at depth
  `0`.
* `copy_expectedCharge` — the law's expected charge on the copy at `(R, k)` is the same.
* `copy_pricingOutput` — the copy's output rows at every depth are the law.
* `copy_chargedLfp_five_fourths`, `copy_chargedLfp_one_thousand_one` — the
  values at depth `0`: `(156/37, 956/259)` and `(1701000/1601, 10207000/11207)`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The countable form** is `Skeleton.toCountableSkeleton` of the finite pair; the general facts are
  `CountableSkeleton.chargedLfp_depthUnrolled_shareScaleReadOff_of_isPositiveLaw`,
  `CountableSkeleton.pricingOutput_depthUnrolled_shareScaleReadOff_of_isPositiveLaw` and
  `Skeleton.discountedExpectedCharge_toCountableSkeleton`.

## Scope

This module is a witness: one finite grammar and one law; nothing here is a result about every
admissible grammar.

## Tags

witness, dial, depth unrolling, resolvent, share scale, critical law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ShareScalePathCopyWitness

open ShareScalePathWitness

/-- **The pair as a countable skeleton.** -/
abbrev pairCopy : CountableSkeleton (Fin 2) := irredPair.toCountableSkeleton

/-- **The unit charge** of the pair, on the countable form. -/
def pairCharge : ∀ R, pairCopy.Production R → ℝ≥0 :=
  irredPair.toCountableCharge irredPair.unitCharge

/-- **The law** `(2/5, 3/10, 3/10)`, `(6/7, 1/7)` on the countable form. -/
def copyLaw : pairCopy.ProperLaw :=
  irredPair.toProperLaw irredPairLaw irredPair_isProperLaw

theorem copyLaw_rows : copyLaw.rows = fun R p => ENNReal.ofReal (irredPairLaw R p) := rfl

theorem productive_pairCopy : pairCopy.Productive := by
  intro R
  fin_cases R
  · exact .step (⟨2, by decide⟩ : Fin 3) fun S hS => absurd hS (by simp)
  · exact .step (⟨1, by decide⟩ : Fin 2) fun S hS => absurd hS (by simp)

theorem hasPerRuleChargeFloor_pairCharge : pairCopy.HasPerRuleChargeFloor pairCharge :=
  (Skeleton.IsPositiveCharge.hasChargeFloor_toCountableCharge
    (fun _ _ => one_pos)).hasPerRuleChargeFloor

theorem isPositiveLaw_copyLaw : IsPositiveLaw copyLaw :=
  Skeleton.IsPositiveLaw.isPositiveLaw_toProperLaw irredPair_isProperLaw
    irredPair_isPositiveLaw

theorem copyLaw_nonneg : ∀ R p, 0 ≤ irredPairLaw R p := fun R p =>
  (irredPair_isPositiveLaw R p).le

theorem meanMatrix_copyLaw_ne_top (R S : Fin 2) : pairCopy.meanMatrix copyLaw.rows R S ≠ ⊤ := by
  rw [copyLaw_rows, Skeleton.meanMatrix_toCountableSkeleton copyLaw_nonneg]
  exact ENNReal.ofReal_ne_top

theorem chargePerNode_copyLaw_ne_top (R : Fin 2) :
    pairCopy.chargePerNode pairCharge copyLaw.rows R ≠ ⊤ := by
  rw [copyLaw_rows, pairCharge,
    Skeleton.chargePerNode_toCountableSkeleton (γ := irredPair.unitCharge)
      (fun _ _ => zero_le_one) copyLaw_nonneg]
  exact ENNReal.ofReal_ne_top

theorem realRadius_lt {s : ℝ≥0} (hs : 1 < s) :
    ENNReal.ofReal (NonnegKernel.toMatrix (pairCopy.meanMatrix copyLaw.rows)).realRadius < s := by
  rw [copyLaw_rows, Skeleton.toMatrix_meanMatrix_toCountableSkeleton
    copyLaw_nonneg, irredPair_realRadius, ENNReal.ofReal_one]
  exact_mod_cast hs

/-- **The countable discounted expected charge is the finite resolvent** at `𝔰 > 1`. Here the charge
is the unit charge and the law is the pair's law. -/
theorem discountedExpectedCharge_copyLaw {s : ℝ≥0} (hs : 1 < s) (R : Fin 2) :
    pairCopy.discountedExpectedCharge pairCharge copyLaw.rows s R =
      ENNReal.ofReal
        (irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw s R) := by
  have h := Skeleton.discountedExpectedCharge_toCountableSkeleton
    (γ := irredPair.unitCharge) (fun _ _ => zero_le_one) copyLaw_nonneg
    (s := s) (by rw [irredPair_realRadius]; exact_mod_cast hs)
  rw [ENNReal.ofReal_coe_nnreal] at h
  exact congrFun h R

/-- **The copy's least fixed point at `(R, k)`** at the read-off at `𝔰 > 1`:
`𝔰^{−k}Γ̄^{γ_u,𝔰}_Q(R)`, the finite resolvent. Here the charge is the unit charge and the law is the
pair's law. -/
theorem copy_chargedLfp {s : ℝ≥0} (hs : 1 < s) (R : Fin 2) (k : ℕ) :
    pairCopy.depthUnrolled.chargedLfp (pairCopy.depthUnrolledCharge pairCharge s)
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge s copyLaw)) (R, k) =
      ((s : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal
        (irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw s R) := by
  rw [chargedLfp_depthUnrolled_shareScaleReadOff_of_isPositiveLaw
    hasPerRuleChargeFloor_pairCharge isPositiveLaw_copyLaw meanMatrix_copyLaw_ne_top
    chargePerNode_copyLaw_ne_top
    (ne_of_gt (lt_trans one_pos hs)) (realRadius_lt hs), discountedExpectedCharge_copyLaw hs]

/-- **The copy's least fixed point at depth `k`, times `𝔰^k`, is that at depth `0`**, at the
read-off at `𝔰 > 1` of the pair's law, at the unit charge. -/
theorem pow_mul_copy_chargedLfp {s : ℝ≥0} (hs : 1 < s) (R : Fin 2) (k : ℕ) :
    (s : ℝ≥0∞) ^ k * pairCopy.depthUnrolled.chargedLfp
        (pairCopy.depthUnrolledCharge pairCharge s)
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge s copyLaw)) (R, k) =
      pairCopy.depthUnrolled.chargedLfp (pairCopy.depthUnrolledCharge pairCharge s)
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge s copyLaw)) (R, 0) := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt (lt_trans one_pos hs))
  rw [copy_chargedLfp hs, copy_chargedLfp hs, ← mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel hs0 ENNReal.coe_ne_top, one_pow, pow_zero]

/-- **The law's expected charge on the copy** at `(R, k)` is `𝔰^{−k}Γ̄^{γ_u,𝔰}_Q(R)`, for `𝔰 > 1`.
Here the charge is the unit charge and the law is the pair's law. -/
theorem copy_expectedCharge {s : ℝ≥0} (hs : 1 < s) (R : Fin 2) (k : ℕ) :
    pairCopy.depthUnrolled.expectedCharge (pairCopy.depthUnrolledCharge pairCharge s)
        (pairCopy.depthUnrolledRows copyLaw.rows) (R, k) =
      ((s : ℝ≥0∞)⁻¹) ^ k * ENNReal.ofReal
        (irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw s R) := by
  rw [expectedCharge_depthUnrolled _ (ne_of_gt (lt_trans one_pos hs)),
    discountedExpectedCharge_copyLaw hs]

/-- **The copy's output rows at every depth are the law**, at every share scale above one:
`(2/5, 3/10, 3/10)`, `(6/7, 1/7)`. Here the rows are priced at the copy's least fixed point, at the
copy's charge made from the unit charge of the pair, and at the read-off of the pair's law. -/
theorem copy_pricingOutput {s : ℝ≥0} (hs : 1 < s) (R : Fin 2) (k : ℕ)
    (p : pairCopy.Production R) :
    pairCopy.depthUnrolled.pricingOutput (pairCopy.depthUnrolledCharge pairCharge s)
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge s copyLaw))
        (pairCopy.depthUnrolled.chargedLfp (pairCopy.depthUnrolledCharge pairCharge s)
          (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge s copyLaw))) (R, k) p =
      ENNReal.ofReal (irredPairLaw R p) :=
  pricingOutput_depthUnrolled_shareScaleReadOff_of_isPositiveLaw
    hasPerRuleChargeFloor_pairCharge isPositiveLaw_copyLaw meanMatrix_copyLaw_ne_top
    chargePerNode_copyLaw_ne_top
    (ne_of_gt (lt_trans one_pos hs)) (realRadius_lt hs) R k p

/-- **At `𝔰 = 5/4`** the copy's value at depth `0` is `(156/37, 956/259)`. Here the value is the
copy's least fixed point at the read-off of the pair's law, at the unit charge. -/
theorem copy_chargedLfp_five_fourths :
    pairCopy.depthUnrolled.chargedLfp (pairCopy.depthUnrolledCharge pairCharge (5 / 4))
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge (5 / 4 : ℝ≥0) copyLaw))
        (0, 0) = ENNReal.ofReal (156 / 37) ∧
      pairCopy.depthUnrolled.chargedLfp (pairCopy.depthUnrolledCharge pairCharge (5 / 4))
        (pairCopy.depthUnrolledRows (pairCopy.shareScaleReadOff pairCharge (5 / 4 : ℝ≥0) copyLaw))
        (1, 0) = ENNReal.ofReal (956 / 259) := by
  have hs : (1 : ℝ≥0) < 5 / 4 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hc : ((5 / 4 : ℝ≥0) : ℝ) = 5 / 4 := by push_cast; norm_num
  obtain ⟨h0, h1⟩ := ShareScalePathResolventWitness.irredPair_discountedExpectedCharge_five_fourths
  rw [copy_chargedLfp hs, copy_chargedLfp hs, hc, h0, h1]
  simp

/-- **At `𝔰 = 1001/1000`** the copy's value at depth `0` is `(1701000/1601, 10207000/11207)`. Here
the value is the copy's least fixed point at the read-off of the pair's law, at the unit charge. -/
theorem copy_chargedLfp_one_thousand_one :
    pairCopy.depthUnrolled.chargedLfp
        (pairCopy.depthUnrolledCharge pairCharge (1001 / 1000))
        (pairCopy.depthUnrolledRows
          (pairCopy.shareScaleReadOff pairCharge (1001 / 1000 : ℝ≥0) copyLaw))
        (0, 0) = ENNReal.ofReal (1701000 / 1601) ∧
      pairCopy.depthUnrolled.chargedLfp
        (pairCopy.depthUnrolledCharge pairCharge (1001 / 1000))
        (pairCopy.depthUnrolledRows
          (pairCopy.shareScaleReadOff pairCharge (1001 / 1000 : ℝ≥0) copyLaw))
        (1, 0) = ENNReal.ofReal (10207000 / 11207) := by
  have hs : (1 : ℝ≥0) < 1001 / 1000 := by rw [← NNReal.coe_lt_coe]; norm_num
  have hc : ((1001 / 1000 : ℝ≥0) : ℝ) = 1001 / 1000 := by push_cast; norm_num
  obtain ⟨h0, h1⟩ := irredPair_discountedExpectedCharge
  rw [copy_chargedLfp hs, copy_chargedLfp hs, hc, h0, h1]
  simp

end ShareScalePathCopyWitness

end CountableSkeleton

end PricedGrammars

end
