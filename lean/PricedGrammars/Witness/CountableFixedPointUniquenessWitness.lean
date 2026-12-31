/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint

/-!
# The rule floor, the charge floor and the share scale are needed for one fixed point at `∞`

On finitely many rules, at a positive charge and unnormalised shares, the charged operator has one
fixed point in `[0, ∞]^V`, `∞` exactly at the rules that are not productive, when the share scale
is at most one at every rule and a charge floor holds (finitely many productions give it); the
least fixed point is `∞` at the rules that are not productive under (RF) with the share scale at
most one there. Two one-rule grammars that are not productive show what fails without them.

* **Many loops** `R → ⟨R⟩_k` (`k ≥ 0`), charge `2^{−k}`, shares `2^{−(k+1)}`: a share profile at
  a positive charge on one rule, with neither a charge floor nor (RF). The charged operator sends
  `0` to `0` (each production contributes `1/2` to the harmonic sum, which diverges) and `∞` to
  `∞`. So the least fixed point is `0`, not `∞`, at a rule that is not productive, and the fixed
  point is not unique.
* **The loop** `R → ⟨R⟩` at the unit charge and share `2`: finitely many productions, a positive
  charge, unnormalised shares, a charge floor and (RF), share scale `2` at a rule that is not
  productive. The charged operator is `x ↦ (1 + x)/2`, with fixed points `1` and `∞`: the least
  fixed point is `1`, finite at a rule that is not productive, and the fixed point is not unique.

## Main definitions

* `CountableSkeleton.FixedPointUniquenessWitness.manyLoops` — one rule with a loop production for
  every natural number.
* `CountableSkeleton.FixedPointUniquenessWitness.halvingCharge`,
  `CountableSkeleton.FixedPointUniquenessWitness.halfShares`,
  `CountableSkeleton.FixedPointUniquenessWitness.twoShares` — the data.

## Main results

* `CountableSkeleton.FixedPointUniquenessWitness.manyLoops_ruleFloor_needed` — every hypothesis of
  `CountableSkeleton.chargedLfp_eq_top_of_not_isProductive_of_finite` but (RF) holds, and the least
  fixed point at the rule, which is not productive, is `0`.
* `CountableSkeleton.FixedPointUniquenessWitness.manyLoops_chargeFloor_needed` — on one rule, at a
  positive charge and a share profile, with no charge floor, `0` and `∞` are both fixed points.
* `CountableSkeleton.FixedPointUniquenessWitness.chargedLfp_loop_twoShares` — on the loop at the
  unit charge and share `2` the least fixed point is `1`.
* `CountableSkeleton.FixedPointUniquenessWitness.loop_shareScale_needed` — on the loop with every
  hypothesis of `CountableSkeleton.eq_chargedLfp_of_isFixedPt_of_finite` but the share scale at most
  one at the rule (which is not productive): `1` and `∞` are both fixed points and the least fixed
  point is `1`.

## Modeling decisions

* The loop is `CountableSkeleton.LocalExtinctionCertificateWitness.loop`; the charge there is
  `CountableSkeleton.unitCharge`.
* `∞` as a fixed point: every production references the rule, so at `∞` each production charge is
  `∞` and the harmonic sum is `0`.

## Scope

* On countably many rules with finitely many productions the fixed point is not unique without a
  charge floor either: `PricedGrammars.Witness.CountableNonProductiveFixedPointWitness`. Neither
  witness here says anything about productive skeletons.

## Tags

witness, countable skeleton, fixed point, uniqueness, rule floor, charge floor, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FixedPointUniquenessWitness

/-- **Many loops**: one rule `R` with the productions `R → ⟨R⟩_k`, one for every `k ≥ 0`. -/
abbrev manyLoops : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := Finsupp.single () 1

/-- The charge `2^{−k}` of the `k`-th loop. -/
def halvingCharge : ∀ R, manyLoops.Production R → ℝ≥0 := fun _ k ↦ 2⁻¹ ^ k

/-- The shares `2^{−(k+1)}` of the loops: a share profile. -/
def halfShares : ∀ R, manyLoops.Production R → ℝ≥0∞ := fun _ k ↦ 2⁻¹ ^ (k + 1)

/-- The share `2` on the loop `R → ⟨R⟩`. -/
def twoShares : ∀ R, LocalExtinctionCertificateWitness.loop.Production R → ℝ≥0∞ := fun _ _ ↦ 2

theorem not_isProductive_manyLoops : ¬ manyLoops.IsProductive () := by
  have key : ∀ R, ¬ manyLoops.IsProductive R := fun R hR ↦ by
    induction hR with
    | step p _ ih => exact ih () (by simp)
  exact key ()

theorem not_isProductive_loop : ¬ LocalExtinctionCertificateWitness.loop.IsProductive () :=
  fun h ↦ LocalExtinctionCertificateWitness.not_productive_loop fun _ ↦ h

theorem prodCharge_manyLoops (γ : ∀ R, manyLoops.Production R → ℝ≥0) (x : Unit → ℝ≥0∞)
    (k : ℕ) : manyLoops.prodCharge γ x (R := ()) k = γ () k + x () := by
  simp [prodCharge]

theorem prodCharge_loop (γ : ∀ R, LocalExtinctionCertificateWitness.loop.Production R → ℝ≥0)
    (x : Unit → ℝ≥0∞) (p : Unit) :
    LocalExtinctionCertificateWitness.loop.prodCharge γ x (R := ()) p = γ () p + x () := by
  simp [prodCharge]

theorem isPositiveCharge_halvingCharge : manyLoops.IsPositiveCharge halvingCharge :=
  fun _ k ↦ pow_pos (inv_pos.mpr two_pos) k

theorem isShareProfile_halfShares : manyLoops.IsShareProfile halfShares := by
  refine ⟨fun _ k ↦ ⟨ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _,
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)⟩, fun R ↦ ?_⟩
  change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1
  simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem not_hasChargeFloor_halvingCharge : ¬ manyLoops.HasChargeFloor halvingCharge := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc (inv_lt_one_of_one_lt₀ one_lt_two :
    (2⁻¹ : ℝ≥0) < 1)
  exact (hle () k).not_gt hk

theorem halfShares_div_halvingCharge (k : ℕ) :
    halfShares () k / (halvingCharge () k : ℝ≥0∞) = 2⁻¹ := by
  simp only [halfShares, halvingCharge, ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero,
    ENNReal.coe_ofNat, pow_succ]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)), one_mul]

theorem not_hasPositiveRuleFloor : ¬ manyLoops.HasPositiveRuleFloor halvingCharge halfShares :=
  fun h ↦ h () (by
    simp only [halfShares_div_halvingCharge]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))

/-- On many loops the charged operator, at the charge `2^{−k}` and the shares `2^{−(k+1)}`, sends
`0` to `0`. -/
theorem chargedPhiAtShares_manyLoops_zero :
    manyLoops.chargedPhiAtShares halvingCharge halfShares 0 = 0 := by
  funext R
  cases R
  rw [chargedPhiAtShares_apply]
  simp only [prodCharge_manyLoops, Pi.zero_apply, add_zero, halfShares_div_halvingCharge,
    ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top),
    ENNReal.inv_top]

/-- On many loops the charged operator, at the charge `2^{−k}` and the shares `2^{−(k+1)}`, sends
`∞` to `∞`. -/
theorem chargedPhiAtShares_manyLoops_top :
    manyLoops.chargedPhiAtShares halvingCharge halfShares ⊤ = ⊤ := by
  funext R
  rw [chargedPhiAtShares_apply]
  simp [prodCharge_manyLoops]

theorem chargedPhiAtShares_loop_apply (x : Unit → ℝ≥0∞) :
    LocalExtinctionCertificateWitness.loop.chargedPhiAtShares
      LocalExtinctionCertificateWitness.loop.unitCharge twoShares x () = (2 / (1 + x ()))⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_eq_single () fun p hp ↦ absurd (Subsingleton.elim p ()) hp,
    prodCharge_loop]
  simp [twoShares, unitCharge]

/-- **The rule floor is needed for `∞` off the productive rules on finitely many rules**: on many
loops (one rule `R → ⟨R⟩_k`, `k ≥ 0`), at the charge `2^{−k}` and the shares `2^{−(k+1)}`, a
positive charge and a share profile, with no (RF), the least fixed point at the rule, which is not
productive, is `0`. -/
theorem manyLoops_ruleFloor_needed :
    manyLoops.IsPositiveCharge halvingCharge ∧ manyLoops.IsShareProfile halfShares ∧
      (∀ R, manyLoops.shareScale halfShares R ≤ 1) ∧ ¬ manyLoops.IsProductive () ∧
      ¬ manyLoops.HasPositiveRuleFloor halvingCharge halfShares ∧
      manyLoops.chargedLfp halvingCharge halfShares () = 0 :=
  ⟨isPositiveCharge_halvingCharge, isShareProfile_halfShares,
    fun R ↦ (isShareProfile_halfShares.2 R).le, not_isProductive_manyLoops,
    not_hasPositiveRuleFloor,
    le_antisymm ((chargedLfp_le_of_isSupersolution chargedPhiAtShares_manyLoops_zero.le) ())
      bot_le⟩

/-- **The charge floor is needed for one fixed point**: on many loops (one rule `R → ⟨R⟩_k`,
`k ≥ 0`), at the charge `2^{−k}` and the shares `2^{−(k+1)}`, a positive charge and a share profile
with no charge floor, `0` and `∞` are both fixed points of the charged operator. -/
theorem manyLoops_chargeFloor_needed :
    manyLoops.IsPositiveCharge halvingCharge ∧ manyLoops.IsShareProfile halfShares ∧
      ¬ manyLoops.HasChargeFloor halvingCharge ∧
      manyLoops.chargedPhiAtShares halvingCharge halfShares 0 = 0 ∧
      manyLoops.chargedPhiAtShares halvingCharge halfShares ⊤ = ⊤ ∧ (0 : Unit → ℝ≥0∞) ≠ ⊤ :=
  ⟨isPositiveCharge_halvingCharge, isShareProfile_halfShares, not_hasChargeFloor_halvingCharge,
    chargedPhiAtShares_manyLoops_zero, chargedPhiAtShares_manyLoops_top,
    fun h ↦ ENNReal.zero_ne_top (congrFun h ())⟩

/-- On the loop at the unit charge and share `2` the constant `1` is a fixed point of the charged
operator. -/
theorem chargedPhiAtShares_loop_one :
    LocalExtinctionCertificateWitness.loop.chargedPhiAtShares
      LocalExtinctionCertificateWitness.loop.unitCharge twoShares 1 = 1 := by
  funext R
  rw [chargedPhiAtShares_loop_apply]
  norm_num [ENNReal.div_self]

/-- **The least fixed point of the loop at share `2` is `1`**: at the unit charge the charged
operator is `x ↦ (1 + x)/2`, whose only finite fixed point is `1`. -/
theorem chargedLfp_loop_twoShares :
    LocalExtinctionCertificateWitness.loop.chargedLfp
      LocalExtinctionCertificateWitness.loop.unitCharge twoShares = 1 := by
  funext R
  rw [Pi.one_apply]
  have hle := chargedLfp_le_of_isSupersolution chargedPhiAtShares_loop_one.le R
  rw [Pi.one_apply] at hle
  have hfix := congrFun (chargedPhiAtShares_chargedLfp
    LocalExtinctionCertificateWitness.loop.unitCharge twoShares) R
  rw [chargedPhiAtShares_loop_apply] at hfix
  lift LocalExtinctionCertificateWitness.loop.chargedLfp
    LocalExtinctionCertificateWitness.loop.unitCharge twoShares R to ℝ≥0
    using ne_top_of_le_ne_top ENNReal.one_ne_top hle with x
  rw [ENNReal.inv_div (by simp) (by simp)] at hfix
  have h := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_div, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.coe_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.coe_toReal] at h
  have hx : (x : ℝ) = 1 := by linarith
  exact_mod_cast hx

/-- **The share scale at most one at a rule that is not productive is needed**: on the loop at the
unit charge and share `2`, with finitely many productions, a charge floor and the positive rule
floor (RF), `1` and `∞` are both fixed points, and the least fixed point at the rule, which is not
productive, is `1`. -/
theorem loop_shareScale_needed :
    LocalExtinctionCertificateWitness.loop.HasFiniteProductions ∧
      LocalExtinctionCertificateWitness.loop.IsPositiveCharge
        LocalExtinctionCertificateWitness.loop.unitCharge ∧
      LocalExtinctionCertificateWitness.loop.IsUnnormalizedShares twoShares ∧
      LocalExtinctionCertificateWitness.loop.HasChargeFloor
        LocalExtinctionCertificateWitness.loop.unitCharge ∧
      LocalExtinctionCertificateWitness.loop.HasPositiveRuleFloor
        LocalExtinctionCertificateWitness.loop.unitCharge twoShares ∧
      ¬ LocalExtinctionCertificateWitness.loop.IsProductive () ∧
      LocalExtinctionCertificateWitness.loop.shareScale twoShares () = 2 ∧
      LocalExtinctionCertificateWitness.loop.chargedPhiAtShares
        LocalExtinctionCertificateWitness.loop.unitCharge twoShares 1 = 1 ∧
      LocalExtinctionCertificateWitness.loop.chargedPhiAtShares
        LocalExtinctionCertificateWitness.loop.unitCharge twoShares ⊤ = ⊤ ∧
      LocalExtinctionCertificateWitness.loop.chargedLfp
        LocalExtinctionCertificateWitness.loop.unitCharge twoShares () = 1 := by
  refine ⟨fun _ ↦ inferInstance, isPositiveCharge_unitCharge,
    fun _ _ ↦ ⟨by simp [twoShares], by simp [twoShares]⟩,
    ⟨1, one_pos, fun _ _ ↦ le_rfl⟩, fun R ↦ ?_, not_isProductive_loop, ?_,
    chargedPhiAtShares_loop_one, ?_, congrFun chargedLfp_loop_twoShares ()⟩
  · rw [tsum_eq_single () fun p hp ↦ absurd (Subsingleton.elim p ()) hp]
    simp [twoShares, unitCharge]
  · rw [shareScale_apply, tsum_eq_single () fun p hp ↦ absurd (Subsingleton.elim p ()) hp]
    rfl
  · funext R
    rw [chargedPhiAtShares_loop_apply]
    simp

end FixedPointUniquenessWitness

end CountableSkeleton

end PricedGrammars
