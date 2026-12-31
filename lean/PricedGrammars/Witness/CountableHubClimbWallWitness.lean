/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.WallConstant
public import PricedGrammars.Witness.CountableHubClimbWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Witness.CountableHubClimbClassWitness

/-!
# A hub and a climb: the wall, pointwise but not uniformly

On the hub and the climb of `PricedGrammars.CountableSkeleton.HubClimbWitness` (`o → ⟨o⟩⟨o⟩ | ⟨C_1⟩
| a` at `(3/10, 2/5, 3/10)`, `C_k → ⟨C_{k+1}⟩ | ⟨o⟩ | a` at `(1/2, 2^{−(k+1)}, 1/2 − 2^{−(k+1)})`),
a law that is light-block at `o` and not in class D: the mean age at the local rate has the closed
form `frm_o′(1/ρ_loc) = (209 + 9√209)/320`, and at the unit charge the wall constant at `o` is
`(1881 + 127√209)/2090`. At every charge with a floor and a bound the read-off at share scale `𝔰`
converges at every rule, as `𝔰 ↓ ρ_loc`, to its limit; it does not converge uniformly over the
rules: the limit gives the stop production of every `C_k` the value zero, while at every share
scale in `(ρ_loc, 1]` some `C_k` far up the climb gives it a read-off above a fixed positive
constant (the climb's own expected charge stays bounded while the pole at the hub is reached with
mass `2^{−k}`).

## Main results

* `CountableSkeleton.HubClimbWitness.evalENNReal_derivative_firstReturnSeries` — for real
  `0 ≤ z < 4`, `frm_o′(z) = 3/5 + (2/5)(1/(1 − z/4)² − 1)`;
  `CountableSkeleton.HubClimbWitness.meanAge_hubLaw` — the mean age at the local rate is
  `(209 + 9√209)/320`.
* `CountableSkeleton.HubClimbWitness.wallConstant_unitCharge_zero`,
  `CountableSkeleton.HubClimbWitness.tendsto_sub_mul_discountedExpectedCharge_unitCharge_zero` —
  at the unit charge `(𝔰 − ρ_loc)Γ̄^{γ_u,𝔰}_Q(o) → (1881 + 127√209)/2090`.
* `CountableSkeleton.HubClimbWitness.tendsto_shareScaleReadOff_hubLaw` — at every charge with a
  floor and a bound the read-off converges at every rule as `𝔰 ↓ ρ_loc`.
* `CountableSkeleton.HubClimbWitness.discountedExpectedCharge_succ_le` — along the climb,
  `Γ̄^{γ,𝔰}_Q(C_{k+1}) ≤ 4C + 2^{−k}Γ̄^{γ,𝔰}_Q(o)` at finite `𝔰 ≥ 3/4` and charges at most `C`.
* `CountableSkeleton.HubClimbWitness.exists_le_shareScaleReadOff_stop`,
  `CountableSkeleton.HubClimbWitness.not_forall_eventually_shareScaleReadOff_le` — at every charge
  with a floor and a bound, the read-off of the stop production stays above a positive constant at
  some rule of the climb at every share scale in `(ρ_loc, 1]`, so the read-off does not converge to
  its limit uniformly over the rules (not even from above).

## Modeling decisions

* The wall constant, the mean age and the limit of the read-off are those of
  `CountableSkeleton.wallConstant`, `CountableSkeleton.meanAge` and
  `CountableSkeleton.tendsto_shareScaleReadOff_wallConstant`; the hypotheses of the latter are
  proved for this law: finitely many productions at every rule here (`hasFiniteProductions`), an
  irreducible mean matrix and light-block at `o` in
  `PricedGrammars/Witness/CountableHubClimbClassWitness.lean`.
* Values lie in `[0, ∞]`, which carries no uniform structure; the failure of uniform convergence is
  stated as the failure, for some `ε > 0`, of "eventually every read-off is at most its limit plus
  `ε`", with an explicit lower bound behind it.

## Scope

A witness at one law. The decimal tables of the read-off near the local rate and of the depth
masses along the climb are not stated. The two-sided bound on the depth masses at each rule is
`CountableSkeleton.IsLightBlock.exists_mul_pow_le_one_sub_iterate_generatingMap_zero`.

## Tags

witness, countable skeleton, hub, climb, light-block, wall constant, mean age, read-off, uniform
convergence
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HubClimbWitness

/-- Every rule of the hub and the climb has finitely many productions. -/
theorem hasFiniteProductions : hubClimb.HasFiniteProductions := fun _ => inferInstanceAs (Finite
    (Fin 3))

/-- One over the local rate at `o` of the law of the hub and the climb is the root
`z* = (17 − √209)/2`. -/
theorem inv_localRate :
    (hubClimb.localRate hubLaw.rows 0)⁻¹ = ENNReal.ofReal ((17 - √209) / 2) := by
  rw [localRate_eq, NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one
    evalENNReal_firstReturnSeries_root, inv_inv]

theorem sqrt_bounds : 14 < √209 ∧ √209 < 15 := by
  obtain ⟨h1, h2⟩ := root_bounds
  constructor <;> linarith

/-- The local rate at `o` of the law of the hub and the climb lies in `(3/4, 1)`. -/
theorem localRate_mem :
    3 < 4 * hubClimb.localRate hubLaw.rows 0 ∧ hubClimb.localRate hubLaw.rows 0 < 1 := by
  obtain ⟨h1, h2⟩ := sqrt_bounds
  rw [localRate_hubLaw]
  refine ⟨?_, ENNReal.ofReal_lt_one.2 (by linarith)⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-! ### The mean age -/

/-- **The derivative of the first-return series at `o`**: for real `0 ≤ z < 4`,
`frm_o′(z) = 3/5 + (2/5)(1/(1 − z/4)² − 1)`. Here the law is that of the hub and the climb. -/
theorem evalENNReal_derivative_firstReturnSeries {z : ℝ} (hz0 : 0 ≤ z) (hz4 : z < 4) :
    evalENNReal (derivative ℝ≥0∞ ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0))
      (ENNReal.ofReal z) = ENNReal.ofReal (3 / 5 + 2 / 5 * (1 / (1 - z / 4) ^ 2 - 1)) := by
  set w := z / 4 with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by linarith
  have hf : HasSum (fun n : ℕ => ((n : ℝ) + 1) * w ^ n) (1 / (1 - w) ^ 2) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := w)
      (by rwa [Real.norm_of_nonneg hw0])
    have h2 := hasSum_geometric_of_lt_one hw0 hw1
    rw [show 1 / (1 - w) ^ 2 = w / (1 - w) ^ 2 + (1 - w)⁻¹ by
      have : 1 - w ≠ 0 := by linarith
      field_simp
      ring]
    exact (h1.add h2).congr_fun fun n => by ring
  have hg : HasSum (fun m : ℕ => 2 / 5 * (((m : ℝ) + 2) * w ^ (m + 1)))
      (2 / 5 * (1 / (1 - w) ^ 2 - 1)) := by
    have h := (hasSum_nat_add_iff' 1).2 hf
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_add, pow_zero,
      mul_one, Nat.cast_add, Nat.cast_one] at h
    refine (h.mul_left (2 / 5)).congr_fun fun m => ?_
    ring
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable]
  have hterm : ∀ m : ℕ,
      coeff (m + 1) (derivative ℝ≥0∞ ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0)) *
        ENNReal.ofReal z ^ (m + 1) =
      ENNReal.ofReal (2 / 5 * (((m : ℝ) + 2) * w ^ (m + 1))) := fun m => by
    rw [coeff_derivative, coeff_firstReturnSeries, ← ENNReal.ofReal_pow hz0,
      show ((↑(m + 1) : ℝ≥0∞) + 1) = ENNReal.ofReal ((m : ℝ) + 2) by
        rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        push_cast; ring,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hw, div_pow, div_pow, one_pow]
    ring
  have hc1 : coeff 1 ((hubClimb.meanMatrix hubLaw.rows).firstReturnSeries 0) =
      ENNReal.ofReal (3 / 5) := coeff_firstReturnSeries 1
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hg.summable, hg.tsum_eq,
    coeff_derivative, hc1, pow_zero, mul_one, CharP.cast_eq_zero, zero_add,
    mul_one, ← ENNReal.ofReal_add (by norm_num)]
  have : 1 ≤ 1 / (1 - w) ^ 2 := by
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  linarith

/-- **The mean age at the local rate**: `frm_o′(1/ρ_loc) = (209 + 9√209)/320`. Here the law is that
of the hub and the climb. -/
theorem meanAge_hubLaw :
    hubClimb.meanAge hubLaw.rows 0 (hubClimb.localRate hubLaw.rows 0) =
      ENNReal.ofReal ((209 + 9 * √209) / 320) := by
  obtain ⟨h1, h2⟩ := sqrt_bounds
  rw [meanAge, inv_localRate, evalENNReal_derivative_firstReturnSeries (by linarith)
    (by linarith)]
  congr 1
  have hs : √209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  have hd : 1 - (17 - √209) / 2 / 4 ≠ 0 := by linarith
  have hd2 : 2 * 4 - (17 - √209) ≠ 0 := by linarith
  field_simp
  linear_combination (85 - 45 * √209) * hs

/-! ### The wall constant at the unit charge -/

/-- **The wall constant at `o` at the unit charge**:
`ρ_loc · bg_o(1/ρ_loc)/frm_o′(1/ρ_loc) = (1881 + 127√209)/2090`. Here the law is that of the hub and
the climb. -/
theorem wallConstant_unitCharge_zero :
    hubClimb.wallConstant hubClimb.unitCharge hubLaw.rows 0 0 =
      ENNReal.ofReal ((1881 + 127 * √209) / 2090) := by
  obtain ⟨h1, h2⟩ := sqrt_bounds
  rw [wallConstant, NonnegKernel.firstPassageVector_self, one_mul, blockChargeSeries_unitCharge,
    evalENNReal_tabooRowSumSeries_inv_localRate, meanAge_hubLaw, localRate_hubLaw,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs : √209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination 194600 * hs

theorem hasChargeFloor_unitCharge : hubClimb.HasChargeFloor hubClimb.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

theorem isBoundedCharge_unitCharge : hubClimb.IsBoundedCharge hubClimb.unitCharge :=
  ⟨1, fun _ _ => le_rfl⟩

/-- **The wall at the hub at the unit charge**: `(𝔰 − ρ_loc)Γ̄^{γ_u,𝔰}_Q(o) → (1881 + 127√209)/2090`
as `𝔰 ↓ ρ_loc`. Here the law is that of the hub and the climb. -/
theorem tendsto_sub_mul_discountedExpectedCharge_unitCharge_zero :
    Tendsto (fun s => (s - hubClimb.localRate hubLaw.rows 0) *
        hubClimb.discountedExpectedCharge hubClimb.unitCharge hubLaw.rows s 0)
      (𝓝[>] (hubClimb.localRate hubLaw.rows 0))
      (𝓝 (ENNReal.ofReal ((1881 + 127 * √209) / 2090))) := by
  have h := tendsto_sub_mul_discountedExpectedCharge hasFiniteProductions hasChargeFloor_unitCharge
    isBoundedCharge_unitCharge hubLaw isIrreducible_meanMatrix isLightBlock_hubLaw 0
  rwa [wallConstant_unitCharge_zero] at h

/-! ### The read-off: pointwise, not uniformly -/

/-- **The read-off converges at every rule**: at every charge with a floor and a bound, as
`𝔰 ↓ ρ_loc`, the read-off at share scale `𝔰` tends to `Q(p|R) Σ_S c_p(S)h(S)/(ρ_loc h(R))`, where
`Q` is the law of the hub and the climb, `h(S)` is the wall constant at `S` for the hub `o` and the
given charge, and `c_p(S)` is the number of references of `p` to `S`. -/
theorem tendsto_shareScaleReadOff_hubLaw {γ : ∀ R, hubClimb.Production R → ℝ≥0}
    (hfl : hubClimb.HasChargeFloor γ) (hb : hubClimb.IsBoundedCharge γ) (R : ℕ)
    (p : hubClimb.Production R) :
    Tendsto (fun s => hubClimb.shareScaleReadOff γ s hubLaw R p)
      (𝓝[>] (hubClimb.localRate hubLaw.rows 0))
      (𝓝 (hubLaw.rows R p *
        (∑ S ∈ (hubClimb.mult R p).support,
          (hubClimb.mult R p S : ℝ≥0∞) * hubClimb.wallConstant γ hubLaw.rows 0 S) /
        (hubClimb.localRate hubLaw.rows 0 * hubClimb.wallConstant γ hubLaw.rows 0 R))) :=
  tendsto_shareScaleReadOff_wallConstant hasFiniteProductions hfl hb hubLaw isIrreducible_meanMatrix
    isLightBlock_hubLaw R p

/-- **The expected charge along the climb stays bounded away from the hub**: at a finite share scale
`𝔰 ≥ 3/4` and charges at most `C`, `Γ̄^{γ,𝔰}_Q(C_{k+1}) ≤ 4C + 2^{−k}Γ̄^{γ,𝔰}_Q(o)`. Here the law is
that of the hub and the climb. -/
theorem discountedExpectedCharge_succ_le {γ : ∀ R, hubClimb.Production R → ℝ≥0} {C : ℝ≥0}
    (hC : ∀ R (p : hubClimb.Production R), γ R p ≤ C) {s : ℝ≥0∞} (hs : 3 ≤ 4 * s)
    (hst : s ≠ ⊤) (k : ℕ) :
    hubClimb.discountedExpectedCharge γ hubLaw.rows s (k + 1) ≤
      4 * C + 2⁻¹ ^ k * hubClimb.discountedExpectedCharge γ hubLaw.rows s 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  set E := hubClimb.discountedExpectedCharge γ hubLaw.rows s with hEdef
  have hE := isLeast_discountedExpectedCharge γ hubLaw.rows hs0 hst
  let z : ℕ → ℝ≥0∞ := fun n => if n = 0 then E 0 else min (E n) (4 * C + 2⁻¹ ^ (n - 1) * E 0)
  have hz0 : z 0 = E 0 := if_pos rfl
  have hzs : ∀ n, z (n + 1) = min (E (n + 1)) (4 * C + 2⁻¹ ^ n * E 0) := fun n => if_neg (by omega)
  have hzE : z ≤ E := fun n => by
    cases n with
    | zero => rw [hz0]
    | succ n => rw [hzs]; exact min_le_left _ _
  have hd : ∀ n, hubClimb.chargePerNode γ hubLaw.rows n ≤ C := fun n => by
    have h := chargePerNode_le_of_ceiling hubLaw hC n
    rwa [chargePerNode_unitCharge, Pi.one_apply, mul_one] at h
  have hsup :
      hubClimb.chargePerNode γ hubLaw.rows + hubClimb.meanMatrix hubLaw.rows • z ≤ s • z := by
    intro n
    have h1 : (hubClimb.chargePerNode γ hubLaw.rows + hubClimb.meanMatrix hubLaw.rows • z) n ≤
        s * E n := by
      have h := congrFun hE.1 n
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
      rw [← h]
      gcongr
      exact NonnegKernel.smul_mono_right _ hzE n
    rw [Pi.smul_apply, smul_eq_mul]
    cases n with
    | zero => rwa [hz0]
    | succ k =>
      rw [hzs, mul_min]
      refine le_min h1 ?_
      have hh : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
      set a := 2⁻¹ ^ (k + 2) * E 0 with ha
      have h2a : 2⁻¹ ^ (k + 1) * E 0 = 2 * a := by
        calc 2⁻¹ ^ (k + 1) * E 0 = (2 * 2⁻¹) * (2⁻¹ ^ (k + 1) * E 0) := by rw [hh, one_mul]
          _ = 2 * a := by rw [ha]; ring
      have h4a : 2⁻¹ ^ k * E 0 = 4 * a := by
        calc 2⁻¹ ^ k * E 0 = (2 * 2⁻¹) * (2 * 2⁻¹) * (2⁻¹ ^ k * E 0) := by rw [hh, one_mul, one_mul]
          _ = 4 * a := by rw [ha]; ring
      have h2 : z (k + 1 + 1) ≤ 4 * C + 2 * a := by
        rw [hzs, h2a]; exact min_le_right _ _
      rw [Pi.add_apply, meanMatrix_smul_succ, hz0, h4a]
      calc hubClimb.chargePerNode γ hubLaw.rows (k + 1) + (2⁻¹ * z (k + 1 + 1) + a)
          ≤ C + (2⁻¹ * (4 * C + 2 * a) + a) := by gcongr; exact hd _
        _ = 3 * C + 2 * a := by
          calc (C : ℝ≥0∞) + (2⁻¹ * (4 * C + 2 * a) + a) =
                C + ((2 * 2⁻¹) * (2 * C) + (2 * 2⁻¹) * a + a) := by ring
            _ = 3 * C + 2 * a := by rw [hh]; ring
        _ ≤ 3 * C + 3 * a := by gcongr; norm_num
        _ = 3 * (C + a) := by ring
        _ ≤ (4 * s) * (C + a) := by gcongr
        _ = s * (4 * C + 4 * a) := by ring
  exact ((isLeast_discountedExpectedCharge_of_le γ hubLaw.rows hs0 hst).2 hsup (k + 1)).trans
    ((hzs k).trans_le (min_le_right _ _))

/-- The read-off of the stop production of `C_{k+1}`: `Q(a|C_{k+1})γ(a)/(𝔰Γ̄^{γ,𝔰}_Q(C_{k+1}))`.
Here the law is that of the hub and the climb. -/
theorem shareScaleReadOff_stop (γ : ∀ R, hubClimb.Production R → ℝ≥0) (s : ℝ≥0∞) (k : ℕ) :
    hubClimb.shareScaleReadOff γ s hubLaw (k + 1) 2 =
      ENNReal.ofReal (hubRow (k + 1) 2) * γ (k + 1) 2 /
        hubClimb.discountedExpectedCharge γ hubLaw.rows s (k + 1) / s := by
  rw [shareScaleReadOff, lawFamily_apply, prodCharge, mult_two]
  simp only [Finsupp.support_zero, Finset.sum_empty, add_zero]
  rfl

/-- **The read-off of the stop production stays away from zero up the climb**: at every charge with
a floor and a bound there is `c > 0` such that at every share scale `𝔰 ∈ (ρ_loc, 1]` some rule
`C_{k+1}` of the climb gives its stop production a read-off at least `c`. Here the law is that of
the hub and the climb. -/
theorem exists_le_shareScaleReadOff_stop {γ : ∀ R, hubClimb.Production R → ℝ≥0}
    (hfl : hubClimb.HasChargeFloor γ) (hb : hubClimb.IsBoundedCharge γ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ s, hubClimb.localRate hubLaw.rows 0 < s → s ≤ 1 →
      ∃ k : ℕ, c ≤ hubClimb.shareScaleReadOff γ s hubLaw (k + 1) 2 := by
  obtain ⟨cf, hcf0, hcf⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  have hCpos : (0 : ℝ≥0∞) < C := ENNReal.coe_pos.2 (hcf0.trans_le ((hcf 0 0).trans (hC 0 0)))
  refine ⟨ENNReal.ofReal (1 / 4) * cf / (5 * C), ?_, ?_, fun s hs hs1 => ?_⟩
  · refine (ENNReal.div_pos (mul_ne_zero (by simp) (by simpa using hcf0.ne')) ?_).ne'
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
  · exact ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
      (mul_ne_zero (by norm_num) hCpos.ne')
  obtain ⟨hρ3, -⟩ := localRate_mem
  have hst : s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hs1
  have hs0 : s ≠ 0 := (pos_of_gt hs).ne'
  have hs3 : 3 ≤ 4 * s := hρ3.le.trans (by gcongr)
  have hE0 : hubClimb.discountedExpectedCharge γ hubLaw.rows s 0 ≠ ⊤ :=
    (discountedExpectedCharge_ne_top_iff hasFiniteProductions hubLaw ⟨cf, hcf0, hcf⟩ ⟨C, hC⟩ hs0 hst
      0).2 (Or.inl (by rwa [globalRate_hubLaw, ← localRate_hubLaw]))
  have hlim : Tendsto (fun k : ℕ => 2⁻¹ ^ k * hubClimb.discountedExpectedCharge γ hubLaw.rows s 0)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)) (Or.inr hE0)
    rwa [zero_mul] at h
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 C hCpos).exists
  refine ⟨k, ?_⟩
  have hE : hubClimb.discountedExpectedCharge γ hubLaw.rows s (k + 1) ≤ 5 * C :=
    (discountedExpectedCharge_succ_le hC hs3 hst k).trans (by
      rw [show (5 : ℝ≥0∞) * C = 4 * C + C by ring]; gcongr)
  rw [shareScaleReadOff_stop]
  calc ENNReal.ofReal (1 / 4) * cf / (5 * C)
      ≤ ENNReal.ofReal (hubRow (k + 1) 2) * γ (k + 1) 2 /
          hubClimb.discountedExpectedCharge γ hubLaw.rows s (k + 1) := by
        gcongr
        · exact quarter_le_hubRow_two (k + 1)
        · exact_mod_cast hcf _ _
    _ ≤ _ := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)]
        exact mul_le_of_le_one_right' hs1

/-- **No uniform convergence of the read-off**: at every charge with a floor and a bound, it is not
true that for every `ε > 0`, eventually as `𝔰 ↓ ρ_loc`, the read-off at every rule and production is
at most its limit plus `ε`. Here the law is that of the hub and the climb, `ρ_loc` is its local rate
at `o`, and `𝔰` is the share scale. -/
theorem not_forall_eventually_shareScaleReadOff_le {γ : ∀ R, hubClimb.Production R → ℝ≥0}
    (hfl : hubClimb.HasChargeFloor γ) (hb : hubClimb.IsBoundedCharge γ) :
    ¬ ∀ ε : ℝ≥0∞, ε ≠ 0 → ∀ᶠ s in 𝓝[>] (hubClimb.localRate hubLaw.rows 0),
      ∀ R (p : hubClimb.Production R), hubClimb.shareScaleReadOff γ s hubLaw R p ≤
        hubLaw.rows R p *
          (∑ S ∈ (hubClimb.mult R p).support,
            (hubClimb.mult R p S : ℝ≥0∞) * hubClimb.wallConstant γ hubLaw.rows 0 S) /
          (hubClimb.localRate hubLaw.rows 0 * hubClimb.wallConstant γ hubLaw.rows 0 R) + ε := by
  intro h
  obtain ⟨c, hc0, hctop, hc⟩ := exists_le_shareScaleReadOff_stop hfl hb
  obtain ⟨-, hρ1⟩ := localRate_mem
  have : (𝓝[>] (hubClimb.localRate hubLaw.rows 0)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hρ1⟩
  obtain ⟨s, hs, hsρ, hs1⟩ :=
    ((h (c / 2) (ENNReal.half_pos hc0).ne').and
      (Ioo_mem_nhdsGT hρ1)).exists
  obtain ⟨k, hk⟩ := hc s hsρ hs1.le
  have h1 := hk.trans (hs (k + 1) 2)
  rw [mult_two] at h1
  simp only [Finsupp.support_zero, Finset.sum_empty, mul_zero, ENNReal.zero_div, zero_add] at h1
  exact (ENNReal.half_lt_self hc0 hctop).not_ge h1

end HubClimbWitness

end CountableSkeleton

end PricedGrammars
