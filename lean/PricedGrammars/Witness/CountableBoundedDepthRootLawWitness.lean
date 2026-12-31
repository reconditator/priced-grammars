/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.ChargeBiasedRootLaw
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real

/-!
# A rule of bounded depth: the charge-biased root law loses its mass at global rate zero

The grammar `R → ⟨S⟩ | a`, `S → b` at the law `(1/2, 1/2)` at `R` and the unit charge. Every
derivation from `R` has depth at most two, so the mean number of nodes at depth `k ≥ 2` vanishes:
the global rate at `R` is `0`, and it is not attained (the depth-one mean `1/2` is positive). The
depth-`k` charge-biased root law at `R` is `(1/2, 1/2)` at depth `0`, `(1, 0)` at depth `1`, and
`0` from depth `2` on (the `[0, ∞]` quotient `0/0`), so it tends to the zero vector, of total mass
`0 < 1`. The read-off at share scale `𝔰` is `((𝔰 + 1)/(2𝔰 + 1), 𝔰/(2𝔰 + 1))`, which tends to the
row `(1, 0)` as `𝔰 ↓ 0`: at `⟨S⟩` it tends to `1`, not to the root law's limit `0`. Every other
hypothesis of
`CountableSkeleton.tendsto_shareScaleReadOff_of_tendsto_chargeBiasedRootLaw_of_tsum_eq_one`
holds (finitely many productions at every rule, a charge floor, a bounded charge, the global rate
not attained), so its hypothesis that the limit of the root law is a row cannot be dropped.

## Main definitions

* `CountableSkeleton.BoundedDepthRootLawWitness.stopAfterOne` — the skeleton on `Bool`
  (`false` is `R`, `true` is `S`).
* `CountableSkeleton.BoundedDepthRootLawWitness.stopLaw` — the law `(1/2, 1/2)` at `R`, `1` at `S`.

## Main results

All in `PricedGrammars.CountableSkeleton.BoundedDepthRootLawWitness`.
* `globalRate_stopLaw`, `not_isGlobalRateAttained_stopLaw` — the global rate at `R` is `0`, not
  attained.
* `tendsto_chargeBiasedRootLaw_stopLaw` — the root law at `R` tends to `0` at every production.
* `shareScaleReadOff_stopLaw_stop`, `shareScaleReadOff_stopLaw_halt` — the read-off at
  `0 < 𝔰 < ∞`.
* `tendsto_shareScaleReadOff_stopLaw_stop`, `tendsto_shareScaleReadOff_stopLaw_halt` — the read-off
  tends to `(1, 0)` as `𝔰 ↓ 0`.
* `not_tendsto_shareScaleReadOff_stopLaw` — it does not tend to the root law's limit at `⟨S⟩`.

## Modeling decisions

* The production `⟨S⟩` of `R` is `0 : Fin 2`, the terminal `a` is `1 : Fin 2`; the one production
  of `S` is terminal.

## Scope

* A witness: it shows only that the row hypothesis is needed at global rate zero.

## Tags

witness, countable skeleton, charge-biased root law, read-off, global rate zero
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundedDepthRootLawWitness

/-- The productions: two at `R` (`false`), one at `S` (`true`). -/
abbrev StopAfterOneProd : Bool → Type
  | false => Fin 2
  | true => Fin 1

/-- The reference multisets: `⟨S⟩ | a` at `R`, `b` at `S`. -/
def stopAfterOneMult : ∀ b, StopAfterOneProd b → Bool →₀ ℕ
  | false => ![Finsupp.single true 1, 0]
  | true => ![0]

/-- **The skeleton** `R → ⟨S⟩ | a`, `S → b` (`R = false`, `S = true`). -/
abbrev stopAfterOne : CountableSkeleton Bool where
  Production := StopAfterOneProd
  countable b := by cases b <;> infer_instance
  nonempty b := by cases b <;> infer_instance
  mult := stopAfterOneMult

/-- **The law** `(1/2, 1/2)` at `R` and `1` at `S`. -/
def stopLaw : stopAfterOne.ProperLaw where
  productionLaw
    | false => PMF.ofFintype ![2⁻¹, 2⁻¹] (by
        rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
    | true => PMF.ofFintype ![1] (by simp)

theorem stopLaw_rows_false (p : Fin 2) : stopLaw.rows false p = 2⁻¹ := by
  fin_cases p <;> rfl

theorem stopLaw_rows_true (p : Fin 1) : stopLaw.rows true p = 1 := by
  fin_cases p; rfl

theorem isPositiveLaw_stopLaw : IsPositiveLaw stopLaw := fun b p => by
  change 0 < stopLaw.rows b p
  cases b
  · rw [stopLaw_rows_false]; norm_num
  · rw [stopLaw_rows_true]; norm_num

theorem hasFiniteProductions_stopAfterOne : stopAfterOne.HasFiniteProductions := fun b => by
  cases b
  · exact inferInstanceAs (Finite (Fin 2))
  · exact inferInstanceAs (Finite (Fin 1))

theorem hasChargeFloor_stopAfterOne : stopAfterOne.HasChargeFloor stopAfterOne.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

theorem isBoundedCharge_stopAfterOne : stopAfterOne.IsBoundedCharge stopAfterOne.unitCharge :=
  ⟨1, fun _ _ => le_rfl⟩

/-- The mean matrix acts by `(M y)(R) = y(S)/2`, `(M y)(S) = 0`. Here `R → ⟨S⟩` has probability
`1/2`. -/
theorem meanMatrix_smul (y : Bool → ℝ≥0∞) :
    stopAfterOne.meanMatrix stopLaw.rows • y = fun b => if b then 0 else 2⁻¹ * y true := by
  funext b
  rw [NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_bool]
  cases b
  · simp only [meanMatrix_apply, tsum_fintype]
    change (∑ p : Fin 2, stopLaw.rows false p * (stopAfterOneMult false p true : ℝ≥0∞)) * y true +
      (∑ p : Fin 2, stopLaw.rows false p * (stopAfterOneMult false p false : ℝ≥0∞)) * y false = _
    simp [Fin.sum_univ_two, stopAfterOneMult]
    rfl
  · simp only [meanMatrix_apply, tsum_fintype]
    change (∑ p : Fin 1, stopLaw.rows true p * (stopAfterOneMult true p true : ℝ≥0∞)) * y true +
      (∑ p : Fin 1, stopLaw.rows true p * (stopAfterOneMult true p false : ℝ≥0∞)) * y false = _
    simp [stopAfterOneMult]

/-- From depth two on the mean matrix's powers vanish. Here `R → ⟨S⟩` has probability `1/2`. -/
theorem pow_add_two_smul (k : ℕ) (y : Bool → ℝ≥0∞) :
    stopAfterOne.meanMatrix stopLaw.rows ^ (k + 2) • y = 0 := by
  rw [pow_add, pow_two, mul_smul, mul_smul, meanMatrix_smul, meanMatrix_smul]
  have : (fun b : Bool => if b then (0 : ℝ≥0∞) else 2⁻¹ * (if true = true then 0 else
      2⁻¹ * y true)) = 0 := by
    funext b; simp
  rw [this, smul_zero]

theorem chargePerNode_stopLaw :
    stopAfterOne.chargePerNode stopAfterOne.unitCharge stopLaw.rows = fun _ => 1 := by
  funext b
  rw [chargePerNode_apply]
  simp only [unitCharge, ENNReal.coe_one, mul_one]
  exact stopLaw.tsum_rows b

/-- **The global rate at `R` is `0`.** Here `R → ⟨S⟩` has probability `1/2`. -/
theorem globalRate_stopLaw : stopAfterOne.globalRate stopLaw.rows false = 0 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  have h : (fun n : ℕ => ((stopAfterOne.meanMatrix stopLaw.rows ^ n • fun _ => (1 : ℝ≥0∞))
      false) ^ (1 / (n : ℝ))) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add_two_smul]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  rw [limsup_congr h, limsup_const]

/-- **The global rate `0` at `R` is not attained**: the depth-one mean `1/2` is positive. Here
`R → ⟨S⟩` has probability `1/2`. -/
theorem not_isGlobalRateAttained_stopLaw :
    ¬ stopAfterOne.IsGlobalRateAttained stopLaw.rows false := by
  intro h
  have hrad : PowerSeries.radiusENNReal
      ((stopAfterOne.meanMatrix stopLaw.rows).rowSumSeries false) = ⊤ := by
    rw [PowerSeries.radiusENNReal, ENNReal.inv_eq_top]
    have := globalRate_stopLaw
    rw [globalRate_eq, NonnegKernel.rowGrowthRate] at this
    simpa only [PowerSeries.coeffGrowthRate, NonnegKernel.rowSumSeries, PowerSeries.coeff_mk]
      using this
  apply h
  rw [hrad, PowerSeries.evalENNReal_apply]
  refine top_unique ((le_of_eq ?_).trans (ENNReal.le_tsum 1))
  rw [NonnegKernel.rowSumSeries, PowerSeries.coeff_mk, pow_one, meanMatrix_smul]
  simp

/-- **The root law at `R` vanishes from depth two on.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem chargeBiasedRootLaw_stopLaw_add_two (k : ℕ) (p : Fin 2) :
    stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge (k + 2) false p = 0 := by
  rw [ProperLaw.chargeBiasedRootLaw, generationChargeThrough_succ, chargePerNode_stopLaw]
  have hz : (stopAfterOne.meanMatrix stopLaw.rows ^ (k + 1) • fun _ : Bool => (1 : ℝ≥0∞))
      true = 0 := by
    rcases k with _ | k
    · rw [zero_add, pow_one, meanMatrix_smul]; simp
    · rw [pow_add_two_smul]; rfl
  have hsum : ∑ S ∈ (stopAfterOne.mult false p).support, (stopAfterOne.mult false p S : ℝ≥0∞) *
      (stopAfterOne.meanMatrix stopLaw.rows ^ (k + 1) • fun _ : Bool => (1 : ℝ≥0∞)) S = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have hS' : S = true := by
      fin_cases p <;> cases S <;> simp_all [stopAfterOneMult]
    rw [hS', hz, mul_zero]
  rw [hsum, mul_zero, ENNReal.zero_div]

/-- **The root law at `R` tends to `0` at every production.** Here `R → ⟨S⟩` has probability `1/2`
and the charge is the unit charge. -/
theorem tendsto_chargeBiasedRootLaw_stopLaw (p : Fin 2) :
    Tendsto (fun k => stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge k false p) atTop
      (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (chargeBiasedRootLaw_stopLaw_add_two j p).symm)

/-! ### The read-off -/

/-- The discounted expected charge at share scale `𝔰`: `𝔰⁻¹ + 𝔰⁻²/2` at `R`, `𝔰⁻¹` at `S`. Here
`R → ⟨S⟩` has probability `1/2` and the charge is the unit charge. -/
theorem discountedExpectedCharge_stopLaw (s : ℝ≥0∞) :
    stopAfterOne.discountedExpectedCharge stopAfterOne.unitCharge stopLaw.rows s false =
        s⁻¹ + s⁻¹ ^ 2 * 2⁻¹ ∧
      stopAfterOne.discountedExpectedCharge stopAfterOne.unitCharge stopLaw.rows s true =
        s⁻¹ := by
  have key : ∀ b, stopAfterOne.discountedExpectedCharge stopAfterOne.unitCharge stopLaw.rows s b =
      s⁻¹ + s⁻¹ ^ 2 * (stopAfterOne.meanMatrix stopLaw.rows • fun _ : Bool => (1 : ℝ≥0∞)) b := by
    intro b
    rw [discountedExpectedCharge_apply, chargePerNode_stopLaw,
      tsum_eq_sum (s := Finset.range 2) fun n hn => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by simp at hn; omega)
        rw [pow_add_two_smul]; simp]
    simp [Finset.sum_range_succ]
  refine ⟨?_, ?_⟩ <;> rw [key, meanMatrix_smul] <;> simp

/-- Real form of the read-off identity. -/
theorem ofReal_readOff_eq {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal c /
        (ENNReal.ofReal t⁻¹ + ENNReal.ofReal t⁻¹ ^ 2 * ENNReal.ofReal (1 / 2)) /
        ENNReal.ofReal t =
      ENNReal.ofReal (c * t / (2 * t + 1)) := by
  have hi : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  rw [← ENNReal.ofReal_pow hi, ← ENNReal.ofReal_mul (pow_nonneg hi 2),
    ← ENNReal.ofReal_add hi (by positivity), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos ht]
  congr 1
  field_simp

/-- **The read-off at `⟨S⟩`** at `0 < 𝔰 < ∞` is `(𝔰 + 1)/(2𝔰 + 1)`. Here `R → ⟨S⟩` has probability
`1/2` and the charge is the unit charge. -/
theorem shareScaleReadOff_stopLaw_stop {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    stopAfterOne.shareScaleReadOff stopAfterOne.unitCharge s stopLaw false (0 : Fin 2) =
      (s + 1) / (2 * s + 1) := by
  obtain ⟨hD, hS⟩ := discountedExpectedCharge_stopLaw s
  rw [shareScaleReadOff, lawFamily_apply, hD]
  change stopLaw.rows false 0 * (1 + ∑ S ∈ (stopAfterOneMult false 0).support,
    (stopAfterOneMult false 0 S : ℝ≥0∞) * stopAfterOne.discountedExpectedCharge
      stopAfterOne.unitCharge stopLaw.rows s S) / _ / s = _
  have hsupp : (stopAfterOneMult false 0).support = {true} := by
    ext b; cases b <;> simp [stopAfterOneMult]
  rw [hsupp, Finset.sum_singleton, hS, stopLaw_rows_false]
  simp only [stopAfterOneMult, Matrix.cons_val_zero, Finsupp.single_eq_same, Nat.cast_one,
    one_mul]
  set t := s.toReal
  have ht : 0 < t := ENNReal.toReal_pos hs0 hs
  have hst : s = ENNReal.ofReal t := (ENNReal.ofReal_toReal hs).symm
  rw [hst, ← ENNReal.ofReal_inv_of_pos ht, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
    ← ENNReal.ofReal_add zero_le_one (by positivity),
    ofReal_readOff_eq ht _, ← ENNReal.ofReal_add ht.le zero_le_one,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from ENNReal.ofReal_ofNat 2 |>.symm,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- **The read-off at `a`** at `0 < 𝔰 < ∞` is `𝔰/(2𝔰 + 1)`. Here `R → ⟨S⟩` has probability `1/2` and
the charge is the unit charge. -/
theorem shareScaleReadOff_stopLaw_halt {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    stopAfterOne.shareScaleReadOff stopAfterOne.unitCharge s stopLaw false (1 : Fin 2) =
      s / (2 * s + 1) := by
  obtain ⟨hD, -⟩ := discountedExpectedCharge_stopLaw s
  rw [shareScaleReadOff, lawFamily_apply, hD]
  change stopLaw.rows false 1 * (1 + ∑ S ∈ (stopAfterOneMult false 1).support,
    (stopAfterOneMult false 1 S : ℝ≥0∞) * stopAfterOne.discountedExpectedCharge
      stopAfterOne.unitCharge stopLaw.rows s S) / _ / s = _
  have hsupp : (stopAfterOneMult false 1).support = ∅ := by
    ext b; simp [stopAfterOneMult]
  rw [hsupp, Finset.sum_empty, add_zero, stopLaw_rows_false]
  set t := s.toReal
  have ht : 0 < t := ENNReal.toReal_pos hs0 hs
  have hst : s = ENNReal.ofReal t := (ENNReal.ofReal_toReal hs).symm
  rw [hst, ← ENNReal.ofReal_inv_of_pos ht, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
    ofReal_readOff_eq ht _,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from ENNReal.ofReal_ofNat 2 |>.symm,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_div_of_pos (by positivity), one_mul]

theorem eventually_ne_zero_ne_top :
    ∀ᶠ s in 𝓝[>] (0 : ℝ≥0∞), s ≠ 0 ∧ s ≠ ⊤ := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0∞) < 1 by norm_num)] with s hs
  exact ⟨hs.1.ne', ne_top_of_lt hs.2⟩

theorem tendsto_two_mul_add_one :
    Tendsto (fun s : ℝ≥0∞ => 2 * s + 1) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun s : ℝ≥0∞ => 2 * s + 1 :=
    (ENNReal.continuous_const_mul (by norm_num)).add continuous_const
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **As `𝔰 ↓ 0` the read-off at `⟨S⟩` tends to `1`.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem tendsto_shareScaleReadOff_stopLaw_stop :
    Tendsto (fun s => stopAfterOne.shareScaleReadOff stopAfterOne.unitCharge s stopLaw false
      (0 : Fin 2)) (𝓝[>] (stopAfterOne.globalRate stopLaw.rows false)) (𝓝 1) := by
  rw [globalRate_stopLaw]
  have h1 : Tendsto (fun s : ℝ≥0∞ => s + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_add_const (1 : ℝ≥0∞)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ENNReal.Tendsto.div h1 (Or.inl one_ne_zero) tendsto_two_mul_add_one
    (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_ne_top] with s hs
  exact (shareScaleReadOff_stopLaw_stop hs.1 hs.2).symm

/-- **As `𝔰 ↓ 0` the read-off at `a` tends to `0`.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem tendsto_shareScaleReadOff_stopLaw_halt :
    Tendsto (fun s => stopAfterOne.shareScaleReadOff stopAfterOne.unitCharge s stopLaw false
      (1 : Fin 2)) (𝓝[>] (stopAfterOne.globalRate stopLaw.rows false)) (𝓝 0) := by
  rw [globalRate_stopLaw]
  have h1 : Tendsto (fun s : ℝ≥0∞ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ENNReal.Tendsto.div h1 (Or.inr one_ne_zero) tendsto_two_mul_add_one
    (Or.inl ENNReal.one_ne_top)
  rw [ENNReal.zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero_ne_top] with s hs
  exact (shareScaleReadOff_stopLaw_halt hs.1 hs.2).symm

/-- **The read-off does not tend to the root law's limit**: at `⟨S⟩` the depth-`k` root law tends to
`0` and the read-off does not (it tends to `1`,
`CountableSkeleton.BoundedDepthRootLawWitness.tendsto_shareScaleReadOff_stopLaw_stop`). Here `R →
⟨S⟩` has probability `1/2` and the charge is the unit charge. -/
theorem not_tendsto_shareScaleReadOff_stopLaw :
    Tendsto (fun k => stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge k false (0 : Fin 2)) atTop
        (𝓝 0) ∧
      ¬ Tendsto (fun s => stopAfterOne.shareScaleReadOff stopAfterOne.unitCharge s stopLaw false
        (0 : Fin 2)) (𝓝[>] (stopAfterOne.globalRate stopLaw.rows false)) (𝓝 0) := by
  refine ⟨tendsto_chargeBiasedRootLaw_stopLaw 0, fun h => ?_⟩
  have h2 := tendsto_shareScaleReadOff_stopLaw_stop
  rw [globalRate_stopLaw] at h h2
  have := tendsto_nhds_unique h h2
  exact zero_ne_one this

end BoundedDepthRootLawWitness

end CountableSkeleton

end PricedGrammars

end
