/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainCoreRuleSet
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.PassStopChain
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ExactnessTest

/-!
# The missing centre of a rule with countably many productions: an ordering makes a centre; a finite
counting series

Two witnesses on rows with infinitely many productions.

* **An ordering makes a centre.** The terminal rule `R → t_k` (`γ(t_k) = k + 1`) read through its
  choice chain `R_n → a | ⟨R_{n+1}⟩` at the unit charge and equal shares `(1/2, 1/2)`: the
  constant vector `√2` is a solved charge (`1/√2 = 1/2 + 1/(2(1 + √2))`), the profile is exact
  there, and the priced law gives the path `t_k` the mass `(√2/2)(1 − √2/2)^k`, a geometric law
  in the enumeration order.
* **A finite counting series on a rule with infinitely many productions.** The descending skeleton
  `R → ⟨S_k⟩`, `S_{n+1} → ⟨S_n⟩`, `S_0 → a` at the unit charge: the root has infinitely many
  productions of charge one, yet at every `θ > 0` the counting series `Z_θ(R)` is
  finite. So the hypothesis of
  `CountableSkeleton.chargeTransform_eq_top_of_infinite` (infinitely many productions of referenced
  totals bounded below) cannot be dropped.

## Main definitions

* `CountableSkeleton.EqualShareChainWitness.halfShares`, `sqrtTwoCharge` — the equal shares of
  the pass/stop chain `CountableSkeleton.passStop`, the vector `√2`.
* `CountableSkeleton.DescendingProductionsWitness.descSkeleton` — the descending skeleton.

## Main results

* `CountableSkeleton.EqualShareChainWitness.equalShareChain_prices` — equal shares are a share
  profile; `√2` is an exact solved charge; `t_k` has charge `k + 1` and priced mass
  `(√2/2)(1 − √2/2)^k`.
* `CountableSkeleton.DescendingProductionsWitness.counterexample` — productive, a rule with
  infinitely many productions at charge one, and a finite counting series at every `θ > 0`.

## Modeling decisions

* The chain is `CountableSkeleton.passStop`; the path `t_k` from `R_0` is
  `CountableSkeleton.passStopPath 0 k`. The priced law is the law of the solved charge,
  `CountableSkeleton.IsSolvedCharge.pricedLaw`.
* The counting series at `θ` is the charge transform of the all-ones rows at `x = e^{−θ}`.

## Scope

Two witnesses. Other enumerations or choice tries of the same rule price other laws; that is not
stated here. The counting series of the descending skeleton is bounded, not computed in closed form.

## Tags

witness, countable skeleton, rule with infinitely many productions, choice chain, equal shares,
counting series
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EqualShareChainWitness


/-- **Equal shares** `(1/2, 1/2)` at every level. -/
def halfShares : ∀ n, passStop.Production n → ℝ≥0∞ := fun _ _ => 2⁻¹

/-- **The constant vector `√2`.** -/
def sqrtTwoCharge : ℕ → ℝ≥0∞ := fun _ => ENNReal.ofReal (Real.sqrt 2)

/-- Equal shares are a share profile. -/
theorem isShareProfile_halfShares : passStop.IsShareProfile halfShares := by
  refine ⟨fun _ _ => ⟨by simp [halfShares], by simp [halfShares]⟩, fun n => ?_⟩
  change ∑' b : Bool, (2⁻¹ : ℝ≥0∞) = 1
  rw [tsum_bool, ENNReal.inv_two_add_inv_two]

/-- `1/√2 = 1/2 + 1/(2(1 + √2))`: the real pricing step fixes `√2`. -/
theorem passStopStep_sqrtTwo :
    passStopStep (1 / 2) (1 / 2) 1 1 (Real.sqrt 2) = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [passStopStep]
  field_simp
  nlinarith

/-- **`x ≡ √2` is a solved charge** of the chain at the unit charge and equal shares. -/
theorem isSolvedCharge_sqrtTwoCharge :
    passStop.IsSolvedCharge passStop.unitCharge halfShares sqrtTwoCharge := by
  rw [chain_isSolvedCharge_iff]
  refine ⟨fun _ => by simp [sqrtTwoCharge], fun _ => ENNReal.ofReal_ne_top, fun n => ?_⟩
  have h := chainPricingStep_passStop_ofReal (k := fun _ b => b.toNat) (γ := passStop.unitCharge)
    (m := halfShares) (fun _ => rfl) (fun _ _ => by simp [unitCharge])
    (fun _ _ => ⟨by simp [halfShares], by simp [halfShares]⟩) n (Real.sqrt_nonneg 2)
  simp only [sqrtTwoCharge]
  rw [h]
  congr 1
  convert passStopStep_sqrtTwo using 2 <;> simp [halfShares, unitCharge]

/-- The root-choice law of equal shares finishes: each level stops with probability `1/2`. -/
theorem isFinishing_halfShares : passStop.IsFinishing halfShares := by
  funext n
  have h := chain_extinctionVector_eq_of_linear
    (⟨isShareProfile_halfShares.isClosedShareProfile.toPMF⟩ : passStop.ProperLaw)
    (fun _ b => by cases b <;> simp) n
  change passStop.extinctionVector halfShares n =
    1 - ⨅ j, ∏ i ∈ range j, chainMean (fun _ b => b.toNat) halfShares (n + i) at h
  have hmean : ∀ i, chainMean (fun _ b => b.toNat) halfShares i = 2⁻¹ := fun i => by
    rw [chainMean, tsum_bool]; simp [halfShares]
  simp_rw [hmean, prod_const, card_range] at h
  have hzero : ⨅ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j = 0 := by
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num)) fun j => iInf_le _ j) zero_le
  rw [h, hzero, tsub_zero]
  rfl

/-- **The equal-share profile `(1/2, 1/2)` of the pass/stop chain is exact at `√2`**, at the unit
charge. -/
theorem isExactAt_sqrtTwoCharge :
    passStop.IsExactAt passStop.unitCharge halfShares sqrtTwoCharge :=
  isSolvedCharge_sqrtTwoCharge.isExactAt_of_isFinishing
    isShareProfile_halfShares.isClosedShareProfile isFinishing_halfShares

/-- The priced stop probability is `√2/2` at every level, at the unit charge and equal shares. -/
theorem pricingOutput_stop (n : ℕ) :
    passStop.pricingOutput passStop.unitCharge halfShares sqrtTwoCharge n false =
      ENNReal.ofReal (Real.sqrt 2 / 2) := by
  rw [chain_pricingOutput_apply]
  simp only [halfShares, sqrtTwoCharge, unitCharge, Bool.toNat_false, Nat.cast_zero, zero_mul,
    add_zero, ENNReal.coe_one, div_one]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The priced pass probability is `1 − √2/2` at every level, at the unit charge and equal shares.
-/
theorem pricingOutput_pass (n : ℕ) :
    passStop.pricingOutput passStop.unitCharge halfShares sqrtTwoCharge n true =
      ENNReal.ofReal (1 - Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  rw [chain_pricingOutput_apply]
  simp only [halfShares, sqrtTwoCharge, unitCharge, Bool.toNat_true, Nat.cast_one, one_mul,
    ENNReal.coe_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hpos.le,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp
  nlinarith

/-- **A geometric law in enumeration order**: the priced law gives `t_k` (`k` passes, then `a`) the
mass `(√2/2)(1 − √2/2)^k`. Here the priced law is that at the unit charge and equal shares. -/
theorem derivMass_passStopPath_sqrtTwo (k : ℕ) :
    passStop.derivMass isSolvedCharge_sqrtTwoCharge.pricedLaw.rows (passStopPath 0 k) =
      ENNReal.ofReal (Real.sqrt 2 / 2 * (1 - Real.sqrt 2 / 2) ^ k) := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [IsSolvedCharge.pricedLaw_rows, derivMass_passStopPath]
  simp only [pricingOutput_pass, pricingOutput_stop, prod_const, card_range]
  rw [← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) _), mul_comm]

/-- At the unit charge the path `t_k` carries charge `k + 1`. -/
theorem accumulatedCharge_passStopPath_unitCharge (k : ℕ) :
    (passStopPath 0 k).accumulatedCharge passStop.unitCharge = k + 1 := by
  rw [accumulatedCharge_passStopPath]
  simp [unitCharge]

/-- **An ordering makes a centre.** The choice chain of the rule `R → t_k` (`γ(t_k) = k + 1`), the
pass/stop chain, at the unit charge and the equal shares `(1/2, 1/2)` has the exact solved charge
`x ≡ √2` and its priced law `Q` has `Q(t_k) = (√2/2)(1 − √2/2)^k`, `t_k` read as `k` passes, then
the stop. -/
theorem equalShareChain_prices :
    passStop.IsShareProfile halfShares ∧
      passStop.IsSolvedCharge passStop.unitCharge halfShares sqrtTwoCharge ∧
      passStop.IsExactAt passStop.unitCharge halfShares sqrtTwoCharge ∧
      (∀ k, (passStopPath 0 k).accumulatedCharge passStop.unitCharge = k + 1) ∧
      ∀ k, passStop.derivMass isSolvedCharge_sqrtTwoCharge.pricedLaw.rows (passStopPath 0 k) =
        ENNReal.ofReal (Real.sqrt 2 / 2 * (1 - Real.sqrt 2 / 2) ^ k) :=
  ⟨isShareProfile_halfShares, isSolvedCharge_sqrtTwoCharge, isExactAt_sqrtTwoCharge,
    accumulatedCharge_passStopPath_unitCharge, derivMass_passStopPath_sqrtTwo⟩

end EqualShareChainWitness

namespace DescendingProductionsWitness

/-- The productions of the descending skeleton: `ℕ` at the root `none`, one production at `some
n`. -/
def prods : Option ℕ → Type
  | none => ℕ
  | some _ => Unit

/-- Every rule of the descending skeleton has countably many productions. -/
instance (o : Option ℕ) : Countable (prods o) := by cases o <;> dsimp [prods] <;> infer_instance

/-- Every rule of the descending skeleton has a production. -/
instance (o : Option ℕ) : Nonempty (prods o) := by cases o <;> dsimp [prods] <;> infer_instance

/-- The references: the root's `k`-th production references `S_k`; `S_0 → a`; `S_{n+1} → ⟨S_n⟩`. -/
def mults : ∀ o : Option ℕ, prods o → Option ℕ →₀ ℕ
  | none, k => Finsupp.single (some (k : ℕ)) 1
  | some 0, _ => 0
  | some (n + 1), _ => Finsupp.single (some n) 1

/-- **The descending skeleton** `R → ⟨S_k⟩` (`k ≥ 0`), `S_{n+1} → ⟨S_n⟩`, `S_0 → a`, with the root
`none` and `S_n = some n`. -/
def descSkeleton : CountableSkeleton (Option ℕ) where
  Production := prods
  countable := inferInstance
  nonempty := inferInstance
  mult := mults

/-- The root has infinitely many productions. -/
instance instInfiniteRoot : Infinite (descSkeleton.Production none) := inferInstanceAs (Infinite ℕ)

/-- The unit charge is bounded by `1` on the root's row of the descending skeleton. -/
theorem unitCharge_le_one (p : descSkeleton.Production none) : descSkeleton.unitCharge none p ≤ 1
    := le_rfl

/-- **A supersolution of the counting system**: `x^{n+1}` at `S_n`, `Σ_k x^{k+2}` at the root. -/
def bound (x : ℝ≥0∞) : Option ℕ → ℝ≥0∞
  | none => ∑' k : ℕ, x ^ (k + 2)
  | some n => x ^ (n + 1)

theorem generatingMap_bound_le (x : ℝ≥0∞) :
    descSkeleton.generatingMap (fun R p => (fun _ _ => (1 : ℝ≥0∞)) R p *
      x ^ (descSkeleton.unitCharge R p : ℝ)) (bound x) ≤ bound x := by
  intro o
  rw [generatingMap_apply]
  simp only [unitCharge, NNReal.coe_one, ENNReal.rpow_one, one_mul]
  rcases o with _ | (_ | n)
  · change ∑' k : ℕ, x * (Finsupp.single (some k) 1).prod (fun S k => bound x S ^ k) ≤ _
    simp only [Finsupp.prod_single_index (h := fun S k => bound x S ^ k) (pow_zero _), pow_one]
    exact le_of_eq (tsum_congr fun k => by simp [bound, pow_succ]; ring)
  · change ∑' _ : Unit, x * (0 : Option ℕ →₀ ℕ).prod (fun S k => bound x S ^ k) ≤ _
    simp [bound]
  · change ∑' _ : Unit, x * (Finsupp.single (some n) 1).prod (fun S k => bound x S ^ k) ≤ _
    simp only [Finsupp.prod_single_index (h := fun S k => bound x S ^ k) (pow_zero _), pow_one]
    simp [bound, pow_succ]
    ring_nf
    exact le_rfl

/-- **The counting series at the root is finite** at every `x < 1`, at the unit charge. Here the
skeleton is the descending skeleton. -/
theorem chargeTransform_ne_top {x : ℝ≥0∞} (hx : x < 1) :
    descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1) x none ≠ ⊤ := by
  rw [chargeTransform_eq_extinctionVector]
  refine ne_top_of_le_ne_top ?_ (extinctionVector_le_of_generatingMap_le
    (generatingMap_bound_le x) none)
  simp only [bound, pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hx).ne')
    (ENNReal.pow_ne_top (hx.trans ENNReal.one_lt_top).ne)

/-- The descending skeleton is productive. -/
theorem productive_descSkeleton : descSkeleton.Productive := by
  have hs : ∀ n, descSkeleton.IsProductive (some n) := by
    intro n
    induction n with
    | zero =>
      refine .step (R := some 0) (show prods (some 0) from ()) fun S hS => ?_
      exact absurd rfl hS
    | succ n ih =>
      refine .step (R := some (n + 1)) (show prods (some (n + 1)) from ()) fun S hS => ?_
      change (Finsupp.single (some n) 1 : Option ℕ →₀ ℕ) S ≠ 0 at hS
      rw [Finsupp.single_apply] at hS
      split_ifs at hS with h
      · exact h ▸ ih
      · exact absurd rfl hS
  rintro (_ | n)
  · refine .step (R := none) (show prods none from (0 : ℕ)) fun S hS => ?_
    change (Finsupp.single (some 0) 1 : Option ℕ →₀ ℕ) S ≠ 0 at hS
    rw [Finsupp.single_apply] at hS
    split_ifs at hS with h
    · exact h ▸ hs 0
    · exact absurd rfl hS
  · exact hs n

/-- **A rule with infinitely many productions at a bounded charge with a finite counting series.**
The descending skeleton is productive, its root has infinitely many productions of unit charge, and
at every `θ > 0` the counting series `Z_θ(R)` is finite. -/
theorem counterexample (θ : ℝ) (hθ : 0 < θ) :
    descSkeleton.Productive ∧ Infinite (descSkeleton.Production none) ∧
      (∀ p, descSkeleton.unitCharge none p ≤ 1) ∧
      descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1)
        (ENNReal.ofReal (Real.exp (-θ))) none ≠ ⊤ :=
  ⟨productive_descSkeleton, inferInstance, unitCharge_le_one,
    chargeTransform_ne_top (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith)))⟩

end DescendingProductionsWitness

end CountableSkeleton

end PricedGrammars
