/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Countable.DialDepthUnrolled
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PassStopChainTwoSolvedCharges

/-!
# Above share scale one the dial's copy has several solved charges

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, with `D_n = 2^{n+1}`, charge the pass production `1`
and the stop at `R_n` the amount `D_n(2D_n + 1)`: a charge with the floor `1`. Give the pass the
share `2` and the stop the share `1` at every rule, share scale `𝔰 = 3`. The vector `D` is a solved
charge of these shares, and the constant `1` lies above the charged operator at `1`, so the least
solved charge is at most `1` at every rule, against `D_0 = 2`.

Let `Q` be the law priced at `D`: it passes at `R_n` with probability `2D_n/(2D_n + 1)`. Its
expected charge discounted at `𝔰 = 3` is `D`, and its read-off at the share scale `3` is the
constant profile `(1/3, 2/3)`. On the depth-unrolled skeleton at the dial `3`, with that read-off,
the level-scaled vectors `3^{−k}D_n` and `3^{−k}Γ̄_n` are then two solved charges, `Γ̄` the least
one of the chain. The least fixed point of the copy at `(R_0, 0)` is at most `1` and the discounted
expected charge there is `2`. Since `(R_n, k)` references `(R_{n+1}, k + 1)` only, the copy is a
disjoint union of chains, one for each value of `n − k`, and a solved charge may be taken on each
of them on its own: one is not level-scaled.

## Main definitions

* `DialAboveOneWitness.steepCharge`, `DialAboveOneWitness.profile` — the charge and the profile
  `(1/3, 2/3)` on the chain `passStop`.
* `DialAboveOneWitness.steepLaw` — the law priced at `D` at the shares `3·(1/3, 2/3)`.

## Main results

* `DialAboveOneWitness.discountedExpectedCharge_steepLaw`,
  `DialAboveOneWitness.shareScaleReadOff_steepLaw` — at `𝔰 = 3` the law's discounted expected charge
  is `D` and its read-off is the profile.
* `DialAboveOneWitness.chargedLfp_depthUnrolled_lt` — at `(R_0, 0)` the copy's least fixed point is
  at most `1`, below the discounted expected charge `2`.
* `DialAboveOneWitness.isSolvedCharge_depthUnrolled_levelScaled` — a solved charge of the chain at
  the shares `(1, 2)`, scaled by `3^{−k}`, is one of the copy.
* `DialAboveOneWitness.exists_isSolvedCharge_depthUnrolled_not_levelScaled` — a solved charge of
  the copy that is `3^{−k}X(R_n)` for no `X`.

## Modeling decisions

* The dial is an `ℝ≥0`, the numeral `3`; the charge is an `ℝ≥0`-valued function.

## Scope

One chain at one dial. The charges are not bounded: the stop at `R_n` costs `D_n(2D_n + 1)`.
Whether the copy's solved charge is unique at bounded charges is not treated.

## Tags

countable skeleton, witness, dial, depth unrolling, share scale, least fixed point, uniqueness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace DialAboveOneWitness


/-- The solved charge `D_n = 2^{n+1}`. -/
def doubling (n : ℕ) : ℝ≥0 := 2 ^ (n + 1)

/-- **The charge**: `1` on the pass, `D_n(2D_n + 1)` on the stop at `R_n`. -/
def steepCharge : ℕ → Bool → ℝ≥0 := fun n b =>
  if b then 1 else doubling n * (2 * doubling n + 1)

/-- **The profile** `(1/3, 2/3)` at every rule. -/
def profile : ℕ → Bool → ℝ≥0∞ := fun _ b => if b then 2 / 3 else 1 / 3

theorem one_le_doubling (n : ℕ) : 1 ≤ doubling n := one_le_pow₀ one_le_two

theorem doubling_pos (n : ℕ) : 0 < doubling n := one_pos.trans_le (one_le_doubling n)

theorem doubling_succ (n : ℕ) : doubling (n + 1) = 2 * doubling n := pow_succ' _ _

theorem steepCharge_pos (n : ℕ) (b : Bool) : 0 < steepCharge n b := by
  have := doubling_pos n
  cases b <;> simp only [steepCharge, Bool.false_eq_true, if_false, if_true] <;> positivity

/-- **The charge has the floor `1`.** -/
theorem hasChargeFloor_steepCharge : passStop.HasChargeFloor steepCharge :=
  ⟨1, one_pos, fun n b => by
    cases b
    · simp only [steepCharge, Bool.false_eq_true, if_false]
      exact one_le_mul (one_le_doubling n) le_add_self
    · exact le_rfl⟩

/-- The profile at the dial `3`: the shares `(1, 2)`. -/
theorem three_smul_profile (n : ℕ) (b : Bool) :
    (((3 : ℝ≥0) : ℝ≥0∞) • profile) n b = if b then 2 else 1 := by
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := rfl
  cases b <;> simp only [Pi.smul_apply, smul_eq_mul, profile, Bool.false_eq_true, if_false,
    if_true, h3] <;> exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

theorem profile_pos_ne_top (n : ℕ) (b : Bool) : 0 < profile n b ∧ profile n b ≠ ⊤ := by
  cases b <;> simp [profile, ENNReal.div_eq_top]

/-- The profile has share scale one. -/
theorem isShareProfile_profile : passStop.IsShareProfile profile :=
  ⟨fun n b => profile_pos_ne_top n b, fun n => by
    change ∑' b : Bool, profile n b = 1
    rw [tsum_bool]
    simp only [profile, Bool.false_eq_true, if_false, if_true]
    rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩

theorem shares_pos_ne_top (n : ℕ) (b : Bool) :
    0 < (((3 : ℝ≥0) : ℝ≥0∞) • profile) n b ∧ (((3 : ℝ≥0) : ℝ≥0∞) • profile) n b ≠ ⊤ := by
  rw [three_smul_profile]
  cases b <;> simp

/-- The pricing step of the pass/stop chain at `R_n`: `1/(1/(D_n(2D_n + 1)) + 2/(1 + u))`, at the
shares `(1, 2)`, the pass charge `1` and the stop charge `D_n(2D_n + 1)`, with `D_n = 2^{n+1}` and
`u` the value at `R_{n+1}`.
-/
theorem chargedPhiAtShares_apply_eq (x : ℕ → ℝ≥0∞) (n : ℕ) :
    passStop.chargedPhiAtShares steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile) x n =
      (1 / ((doubling n * (2 * doubling n + 1) : ℝ≥0) : ℝ≥0∞) + 2 / (1 + x (n + 1)))⁻¹ := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, three_smul_profile,
    three_smul_profile]
  simp [steepCharge]

/-- **`D`, with `D_n = 2^{n+1}`, is a solved charge** of the pass/stop chain at the shares `(1, 2)`,
the pass charge `1` and the stop charge `D_n(2D_n + 1)`. -/
theorem isSolvedCharge_doubling :
    passStop.IsSolvedCharge steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile)
      fun n => (doubling n : ℝ≥0∞) where
  pos n := ENNReal.coe_pos.2 (doubling_pos n)
  ne_top _ := ENNReal.coe_ne_top
  fixed := by
    funext n
    have hD := doubling_pos n
    rw [chargedPhiAtShares_apply_eq, doubling_succ]
    have h2 : (1 : ℝ≥0∞) + ((2 * doubling n : ℝ≥0) : ℝ≥0∞) =
        ((2 * doubling n + 1 : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      rw [add_comm]
    rw [h2, show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ← ENNReal.coe_div (by positivity),
      ← ENNReal.coe_div (by positivity), ← ENNReal.coe_add,
      ← ENNReal.coe_inv (by positivity), ENNReal.coe_inj]
    field_simp
    ring

/-- **The least fixed point is at most `1`** at every rule of the pass/stop chain at the shares
`(1, 2)`, the pass charge `1` and the stop charge `D_n(2D_n + 1)`, `D_n = 2^{n+1}`: the constant `1`
is lowered by the charged operator. -/
theorem chargedLfp_le_one (n : ℕ) :
    passStop.chargedLfp steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile) n ≤ 1 := by
  refine chargedLfp_le_of_isSupersolution (y := fun _ => 1) (fun k => ?_) n
  rw [chargedPhiAtShares_apply_eq, one_add_one_eq_two, ENNReal.div_self two_ne_zero
    ENNReal.ofNat_ne_top]
  exact ENNReal.inv_le_one.2 le_add_self

/-- The least fixed point of the pass/stop chain at the shares `(1, 2)`, pass charge `1` and stop
charge `D_n(2D_n + 1)`, `D_n = 2^{n+1}`, is a solved charge. -/
theorem isSolvedCharge_chargedLfp :
    passStop.IsSolvedCharge steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile)
      (passStop.chargedLfp steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile)) :=
  isSolvedCharge_chargedLfp_passStop (fun _ => rfl) steepCharge_pos shares_pos_ne_top

/-- **The law priced at `D`**, `D_n = 2^{n+1}`, on the pass/stop chain at the shares `(1, 2)`, the
pass charge `1` and the stop charge `D_n(2D_n + 1)`. -/
def steepLaw : passStop.ProperLaw := isSolvedCharge_doubling.pricedLaw

theorem isPositiveLaw_steepLaw : IsPositiveLaw steepLaw :=
  isSolvedCharge_doubling.isPositiveLaw_pricedLaw shares_pos_ne_top

/-- The family at `D` of the law priced at `D` is the shares `(1, 2)` it is priced at. Here
`D_n = 2^{n+1}`, and the chain is the pass/stop chain at the pass charge `1` and the stop charge
`D_n(2D_n + 1)`. -/
theorem lawFamily_steepLaw :
    passStop.lawFamily steepCharge steepLaw (fun n => (doubling n : ℝ≥0∞)) =
      ((3 : ℝ≥0) : ℝ≥0∞) • profile := by
  funext n b
  have hx := isSolvedCharge_doubling
  have h0 := (prodCharge_pos (fun n => (doubling n : ℝ≥0∞))
    (steepCharge_pos n b) : 0 < passStop.prodCharge steepCharge _ b).ne'
  have ht := prodCharge_ne_top (G := passStop) steepCharge hx.ne_top b
  rw [lawFamily_apply, steepLaw, IsSolvedCharge.pricedLaw_productionLaw, pricingOutput_apply,
    ENNReal.div_mul_cancel h0 ht, ENNReal.mul_div_cancel_right (hx.pos n).ne' (hx.ne_top n)]

/-- `d + M·D = 3D` for the law priced at `D`. -/
theorem chargePerNode_add_meanMatrix_smul :
    passStop.chargePerNode steepCharge steepLaw.rows +
        passStop.meanMatrix steepLaw.rows • (fun n => (doubling n : ℝ≥0∞)) =
      (3 : ℝ≥0∞) • fun n => (doubling n : ℝ≥0∞) := by
  rw [chargePerNode_add_meanMatrix_smul_lawFamily steepLaw isSolvedCharge_doubling.pos
    isSolvedCharge_doubling.ne_top, lawFamily_steepLaw]
  funext n
  have h : passStop.shareScale (((3 : ℝ≥0) : ℝ≥0∞) • profile) n = 3 := by
    change ∑' b : Bool, (((3 : ℝ≥0) : ℝ≥0∞) • profile) n b = 3
    rw [tsum_bool, three_smul_profile, three_smul_profile]
    simp only [Bool.false_eq_true, if_false, if_true]
    norm_num
  rw [h]
  rfl

/-- **At the dial `3` the law's discounted expected charge is `D`.** Here the law is the one priced
at `D`, `D_n = 2^{n+1}`, on the pass/stop chain at the shares `(1, 2)`, the pass charge `1` and the
stop charge `D_n(2D_n + 1)`. -/
theorem discountedExpectedCharge_steepLaw :
    passStop.discountedExpectedCharge steepCharge steepLaw.rows ((3 : ℝ≥0) : ℝ≥0∞) =
      fun n => (doubling n : ℝ≥0∞) := by
  set M := passStop.meanMatrix steepLaw.rows
  set D : ℕ → ℝ≥0∞ := fun n => (doubling n : ℝ≥0∞) with hD
  have h30 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hfix : D = (3 : ℝ≥0∞)⁻¹ • passStop.chargePerNode steepCharge steepLaw.rows +
      ((3 : ℝ≥0∞)⁻¹ • M) • D := by
    rw [smul_assoc, ← smul_add, chargePerNode_add_meanMatrix_smul, smul_smul,
      ENNReal.inv_mul_cancel h30 h3t, one_smul]
  have hM : ((3 : ℝ≥0∞)⁻¹ • M) • D ≤ (2 / 3 : ℝ≥0∞) • D := fun n => by
    rw [smul_assoc, Pi.smul_apply, chain_meanMatrix_smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    have h1 : chainMean (fun _ b => b.toNat) steepLaw.rows n ≤ 1 := by
      rw [chainMean, ← steepLaw.tsum_rows n]
      exact ENNReal.tsum_le_tsum fun b => by cases b <;> simp
    calc _ ≤ (3 : ℝ≥0∞)⁻¹ * (1 * D (n + 1)) := by gcongr
      _ = 2 / 3 * D n := by
        rw [one_mul, hD]
        simp only [doubling_succ, ENNReal.coe_mul, ENNReal.coe_ofNat]
        rw [← mul_assoc, mul_comm _ (2 : ℝ≥0∞), ← div_eq_mul_inv]
  have hh : NonnegKernel.harmonicPart ((3 : ℝ≥0∞)⁻¹ • M) D = 0 := by
    funext n
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun j : ℕ => (2 / 3 : ℝ≥0∞) ^ j * D n)
      ?_ fun j => (NonnegKernel.harmonicPart_le_pow_smul _ D j n).trans
        (NonnegKernel.pow_smul_le_pow_smul_of_smul_le hM j n)) bot_le
    have h23 : (2 / 3 : ℝ≥0∞) < 1 :=
      ENNReal.div_lt_of_lt_mul (by rw [one_mul]; norm_num)
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h23)
      (Or.inr (ENNReal.coe_ne_top (r := doubling n)))
  exact ((NonnegKernel.harmonicPart_eq_zero_iff_eq_potential hfix
    fun _ => ENNReal.coe_ne_top).1 hh).symm

/-- **The read-off at the dial `3` is the profile `(1/3, 2/3)`.** Here the law is the one priced at
`D`, `D_n = 2^{n+1}`, on the pass/stop chain at the shares `(1, 2)`, the pass charge `1` and the
stop charge `D_n(2D_n + 1)`. -/
theorem shareScaleReadOff_steepLaw :
    passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞) steepLaw = profile := by
  funext n b
  rw [shareScaleReadOff, discountedExpectedCharge_steepLaw, lawFamily_steepLaw]
  change ((3 : ℝ≥0) : ℝ≥0∞) * profile n b / ((3 : ℝ≥0) : ℝ≥0∞) = _
  rw [mul_comm, ENNReal.mul_div_cancel_right (by simp) (by simp)]

/-- **Level-scaled solved charges of the copy** at the dial `3` and the read-off: any solved charge
of the chain at the shares `(1, 2)` gives one, its value at `R_n` times `3^{−k}` at `(R_n, k)`. Here
the copy is the depth-unrolled chain at the read-off, and the law is the one priced at `D`,
`D_n = 2^{n+1}`, on the pass/stop chain at the shares `(1, 2)`, the pass charge `1` and the stop
charge `D_n(2D_n + 1)`. -/
theorem isSolvedCharge_depthUnrolled_levelScaled {y : ℕ → ℝ≥0∞}
    (hy : passStop.IsSolvedCharge steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile) y) :
    passStop.depthUnrolled.IsSolvedCharge (passStop.depthUnrolledCharge steepCharge 3)
      (passStop.depthUnrolledRows (passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞)
        steepLaw))
      fun x => (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ^ x.2 * y x.1 where
  pos x := ENNReal.mul_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top))
    (hy.pos x.1).ne'
  ne_top x := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by simp)))
    (hy.ne_top x.1)
  fixed := by
    rw [shareScaleReadOff_steepLaw]
    have h := (chargedPhiAtShares_depthUnrolled_levelScaled_eq_iff (G := passStop) steepCharge
      (s := 3) (by norm_num) profile y).2 hy.fixed
    exact h

/-- **The copy's least fixed point lies below the discounted expected charge**: at the dial `3`, at
`(R_0, 0)`, it is at most `1`, and the discounted expected charge is `2`. Here the copy is the
depth-unrolled chain at the read-off, and the law is the one priced at `D`, `D_n = 2^{n+1}`, on the
pass/stop chain at the shares `(1, 2)`, the pass charge `1` and the stop charge `D_n(2D_n + 1)`. -/
theorem chargedLfp_depthUnrolled_lt :
    passStop.depthUnrolled.chargedLfp (passStop.depthUnrolledCharge steepCharge 3)
        (passStop.depthUnrolledRows (passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞)
          steepLaw)) (0, 0) ≤ 1 ∧
      passStop.discountedExpectedCharge steepCharge steepLaw.rows ((3 : ℝ≥0) : ℝ≥0∞) 0 = 2 := by
  constructor
  · refine (OrderHom.lfp_le_fixed _
      (isSolvedCharge_depthUnrolled_levelScaled isSolvedCharge_chargedLfp).fixed (0, 0)).trans ?_
    simpa using chargedLfp_le_one 0
  · rw [discountedExpectedCharge_steepLaw]
    simp [doubling]

/-- **A solved charge of the copy at the dial `3` that is not level-scaled**: the level-scaled `D`
on the diagonal `n = k`, the level-scaled least solved charge of the chain off it. Here the copy is
the depth-unrolled chain at the read-off, and the law is the one priced at `D`, `D_n = 2^{n+1}`, on
the pass/stop chain at the shares `(1, 2)`, the pass charge `1` and the stop charge `D_n(2D_n + 1)`.
-/
theorem exists_isSolvedCharge_depthUnrolled_not_levelScaled :
    ∃ x : ℕ × ℕ → ℝ≥0∞,
      passStop.depthUnrolled.IsSolvedCharge (passStop.depthUnrolledCharge steepCharge 3)
        (passStop.depthUnrolledRows (passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞)
          steepLaw)) x ∧
      ¬ ∃ X : ℕ → ℝ≥0∞, ∀ n k, x (n, k) = (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ^ k * X n := by
  classical
  set L := passStop.chargedLfp steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile)
  have hD := isSolvedCharge_depthUnrolled_levelScaled isSolvedCharge_doubling
  have hL := isSolvedCharge_depthUnrolled_levelScaled isSolvedCharge_chargedLfp
  refine ⟨fun x => if x.1 = x.2 then (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ^ x.2 * (doubling x.1 : ℝ≥0∞)
    else (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ^ x.2 * L x.1, ⟨fun x => ?_, fun x => ?_, ?_⟩, ?_⟩
  · split_ifs
    exacts [hD.pos x, hL.pos x]
  · split_ifs
    exacts [hD.ne_top x, hL.ne_top x]
  · have key : ∀ (y z : ℕ × ℕ → ℝ≥0∞) (n k : ℕ), y (n + 1, k + 1) = z (n + 1, k + 1) →
        passStop.depthUnrolled.chargedPhiAtShares (passStop.depthUnrolledCharge steepCharge 3)
          (passStop.depthUnrolledRows (passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞)
            steepLaw)) y (n, k) =
        passStop.depthUnrolled.chargedPhiAtShares (passStop.depthUnrolledCharge steepCharge 3)
          (passStop.depthUnrolledRows (passStop.shareScaleReadOff steepCharge ((3 : ℝ≥0) : ℝ≥0∞)
            steepLaw)) z (n, k) := fun y z n k h => by
      rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
      congr 1
      refine tsum_congr fun b => ?_
      congr 1
      rw [prodCharge, prodCharge]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      have : S = (n + 1, k + 1) := by
        change S ∈ ((Finsupp.single (n + 1) (Bool.toNat b)).embDomain
          (depthEmbedding (k + 1))).support at hS
        rw [Finsupp.support_embDomain, Finset.mem_map] at hS
        obtain ⟨T, hT, rfl⟩ := hS
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hT)]
        rfl
      rw [this, h]
    funext x
    obtain ⟨n, k⟩ := x
    by_cases hnk : n = k
    · exact (key _ _ n k (if_pos (congrArg (· + 1) hnk))).trans
        ((congrFun hD.fixed (n, k)).trans (if_pos hnk).symm)
    · exact (key _ _ n k (if_neg fun h => hnk (Nat.succ_injective h))).trans
        ((congrFun hL.fixed (n, k)).trans (if_neg hnk).symm)
  · rintro ⟨X, hX⟩
    have h0 := hX 0 0
    have h1 := hX 0 1
    simp only [if_true, pow_zero, one_mul, zero_ne_one, if_false, pow_one] at h0 h1
    have h3 : (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
    have h3t : (((3 : ℝ≥0) : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
    have h2 := (ENNReal.mul_right_inj h3 h3t).1 h1
    have h4 := chargedLfp_le_one 0
    rw [show passStop.chargedLfp steepCharge (((3 : ℝ≥0) : ℝ≥0∞) • profile) 0 = X 0 from h2,
      ← h0] at h4
    norm_num [doubling] at h4

end DialAboveOneWitness

end CountableSkeleton

end PricedGrammars
