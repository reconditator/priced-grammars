/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.Countable.WallLimitSet
public import PricedGrammars.Witness.CountableTwoChainOscillationWitness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.Classical.Analysis.GammaAbelian
import PricedGrammars.Classical.Topology.ClusterPoint
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.OneClassShareScaleReadOff

/-!
# Two chains with a log-periodic tail: the read-off at the start has a segment of limit points

On the witness `PricedGrammars.CountableSkeleton.TwoChainOscillationWitness` (`S → ⟨A_0⟩ | ⟨B_0⟩ |
a` at `(1/3, 1/3, 1/3)`, two chains whose tails are `f_±(t) = t^{-1/2}·(1 ± (1/5)·sin(ln t))`), at
the unit charge and share scale `𝔰 = e^ε`, the discounted expected charges at the heads of the
chains are `∑_{t ≥ 1} e^{-εt}·f_±(t) = F(ε) ± G(ε)/5` with `F(ε) = ∑ e^{-εt} t^{-1/2}` and `G(ε) = ∑
e^{-εt} t^{-1/2} sin(ln t)`. The Abelian theorem at the exponents `1/2` and `1/2 + i`
(`Complex.tendsto_rpow_mul_tsum_cos_log_sub`, `Complex.tendsto_rpow_mul_tsum_sin_log_sub`) gives
`ε^{1/2}·F(ε) → √π` and `ε^{1/2}·G(ε) - ‖Γ(1/2+i)‖·sin(arg Γ(1/2+i) - ln ε) → 0`. The read-off at
`S` gives `⟨A_0⟩` the share `(1 + F + G/5)/(3 + 2F)`, which therefore oscillates around `1/2` with
amplitude `‖Γ(1/2+i)‖/(10√π) = 1/(10·√(cosh π))`, period `2π` in `ln(1/ε)`; the share of the
terminal production `a` tends to `0`. So the read-off at `S` does not converge as `𝔰 ↓ 1`, and its
set of limit points is exactly a segment.

## Main results

* `CountableSkeleton.TwoChainOscillationWitness.dialLimitSet_start` — the limit set at `S`
  along the uniform share scale (at the unit charge, as `𝔰 ↓ 1`, the global rate at `S`) is
  `{(t, 1 - t, 0) : t ∈ [(1 - (1/5)/√(cosh π))/2, (1 + (1/5)/√(cosh π))/2]}`.
* `CountableSkeleton.TwoChainOscillationWitness.not_tendsto_shareScaleReadOff_start` — the
  read-off at `S` does not converge as `𝔰 ↓ 1`: there is no dial limit at `S`.
* `CountableSkeleton.TwoChainOscillationWitness.discountedExpectedCharge_head`,
  `CountableSkeleton.TwoChainOscillationWitness.shareScaleReadOff_start` — the discounted
  expected charges at the heads as real series, and the read-off at `S` in terms of them.
* `CountableSkeleton.TwoChainOscillationWitness.tendsto_sqrt_mul_base`,
  `CountableSkeleton.TwoChainOscillationWitness.tendsto_sqrt_mul_osc_sub`,
  `CountableSkeleton.TwoChainOscillationWitness.norm_Gamma_div_eq` — the two series on the scale
  `ε^{-1/2}`, and the closed form of the amplitude.

## Modeling decisions

* The share scale approaches the threshold through `𝔰 = e^ε`, `ε ↓ 0`; the passage between
  `𝔰 ↓ 1` in `[0, ∞]` and `ε ↓ 0` is made inside the proof, in both directions, so the statement
  is about the read-off at `𝔰 ↓ 1` itself (`CountableSkeleton.dialLimitSet`, whose threshold
  is the global rate, one at `S`).
* A row at `S` is a function on the three productions `⟨A_0⟩`, `⟨B_0⟩`, `a` (indices `0, 1, 2`)
  with values in `[0, ∞]`, read in the product topology; the limit rows are written
  `p ↦ ofReal ((t, 1 - t, 0) p)`.

## Scope

* A witness: one law on one skeleton, at the unit charge only. Other charges are not treated.
* Decimal values of the ratio of the two discounted charges and of the read-off are
  not stated; the endpoints of the segment are given in closed form only.
* At the chain rules the read-off converges
  (`TwoChainOscillationWitness.tendsto_shareScaleReadOff_pass`, in the witness module); nothing
  here is about the limit set along safe laws (`CountableSkeleton.safeLawLimitSet`).

## Tags

witness, countable skeleton, chain grammar, log-periodic tail, read-off, share scale, wall,
limit set, Abelian theorem, Gamma function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Real

open Filter Topology Set

/-- The map `s ↦ ln s` on `ℝ≥0∞`, read through the real value, tends to `0` from above as `s`
tends to `1` from above. -/
theorem ENNReal.tendsto_log_toReal_nhdsGT_one :
    Tendsto (fun s : ℝ≥0∞ => Real.log s.toReal) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp
      (ENNReal.tendsto_toReal ENNReal.one_ne_top))
    rw [Real.log_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
      (by norm_num : (1 : ℝ≥0∞) < 2))] with s hs hs2
    have hst : s ≠ ⊤ := (hs2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
    have h1 : 1 < s.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hst).2 hs
      rwa [ENNReal.toReal_one] at this
    exact Real.log_pos h1

/-- The map `ε ↦ e^ε`, read in `ℝ≥0∞`, tends to `1` from above as `ε` tends to `0` from above. -/
theorem ENNReal.tendsto_ofReal_exp_nhdsGT_zero :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp ε)) (𝓝[>] 0) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto 0
    simp only [Function.comp_apply, Real.exp_zero, ENNReal.ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ENNReal.one_lt_ofReal.2 (Real.one_lt_exp_iff.2 hε)

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoChainOscillationWitness

/-! ### The discounted expected charges of the two chains as real series -/

/-- The two real series `∑_{t ≥ 1} e^{-εt} t^{-1/2}` and `∑_{t ≥ 1} e^{-εt} t^{-1/2} sin(ln t)`
converge for `ε > 0`. -/
theorem summable_base_osc {ε : ℝ} (hε : 0 < ε) :
    (Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1)))) ∧
      Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) := by
  have hexp : Summable fun n : ℕ => Real.exp (-(ε * ((n : ℝ) + 1))) := by
    refine (((Real.summable_mul_exp_neg_mul_and_tsum_le hε).1).mul_left ε⁻¹).congr fun n => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have hr : ∀ n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 := fun n =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [n.cast_nonneg (α := ℝ)]) (by norm_num)
  have hr0 : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun n =>
    Real.rpow_nonneg (by positivity) _
  refine ⟨Summable.of_norm_bounded hexp fun n => ?_, Summable.of_norm_bounded hexp fun n => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0 n) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hr n)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hr0 n),
      abs_of_pos (Real.exp_pos _)]
    have h2 := Real.abs_sin_le_one (Real.log ((n : ℝ) + 1))
    calc ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * |Real.sin (Real.log ((n : ℝ) + 1))| *
          Real.exp (-(ε * ((n : ℝ) + 1)))
        ≤ 1 * 1 * Real.exp (-(ε * ((n : ℝ) + 1))) := by
          gcongr
          exact hr n
      _ = _ := by ring

/-- The series at the head of a chain: for `ε > 0`, `∑_{t ≥ 1} e^{-εt} f_±(t)` converges and splits
as `∑ e^{-εt} t^{-1/2} ± (1/5)·∑ e^{-εt} t^{-1/2} sin(ln t)`. -/
theorem tsum_exp_mul_tail {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    Summable (fun n : ℕ => Real.exp (-(ε * ((n : ℝ) + 1))) * tail b ((n : ℝ) + 1)) ∧
      ∑' n : ℕ, Real.exp (-(ε * ((n : ℝ) + 1))) * tail b ((n : ℝ) + 1) =
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1)))) +
          sgn b * (1 / 5) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
            Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) := by
  have hterm : ∀ n : ℕ, Real.exp (-(ε * ((n : ℝ) + 1))) * tail b ((n : ℝ) + 1) =
      ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1))) +
        sgn b * (1 / 5) * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sin (Real.log ((n : ℝ) + 1)) *
          Real.exp (-(ε * ((n : ℝ) + 1)))) := fun n => by
    rw [tail]; ring
  obtain ⟨h1, h2⟩ := summable_base_osc hε
  simp_rw [hterm]
  exact ⟨h1.add (h2.mul_left _), by rw [Summable.tsum_add h1 (h2.mul_left _), tsum_mul_left]⟩

/-- The real series of the discounted expected charge at a head is nonnegative, for `ε > 0`. -/
theorem base_add_osc_nonneg {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    0 ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1)))) +
      sgn b * (1 / 5) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) := by
  rw [← (tsum_exp_mul_tail hε b).2]
  exact tsum_nonneg fun n => mul_nonneg (Real.exp_pos _).le (tail_pos b (by positivity)).le

/-- **The discounted expected charge at the head of a chain**, at share scale `𝔰 = e^ε` (`ε > 0`)
and the unit charge, is the real series
`∑_{t ≥ 1} e^{-εt} t^{-1/2} + (±1/5)·∑_{t ≥ 1} e^{-εt} t^{-1/2} sin(ln t)`. Here the law is the law
of the two chains. -/
theorem discountedExpectedCharge_head {ε : ℝ} (hε : 0 < ε) (b : Bool) :
    twoChains.discountedExpectedCharge twoChains.unitCharge law.rows
        (ENNReal.ofReal (Real.exp ε)) (some (b, 0)) =
      ENNReal.ofReal ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(ε * ((n : ℝ) + 1)))) +
        sgn b * (1 / 5) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
          Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1)))) := by
  obtain ⟨hsum, hreal⟩ := tsum_exp_mul_tail hε b
  rw [← hreal, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.exp_pos _).le
      (tail_pos b (by positivity)).le) hsum, discountedExpectedCharge_unitCharge_apply,
    PowerSeries.evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [NonnegKernel.coeff_rowSumSeries, meanMatrix_pow_smul_one_some]
  have h1 : tail b ((0 : ℕ) + 1) = 1 := by simpa using tail_one b
  rw [h1, div_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (tail_pos b (by positivity)).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1
  rw [show (((0 : ℕ) : ℝ) + n + 1) = (n : ℝ) + 1 by push_cast; ring, mul_left_comm,
    ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- **The read-off at the start** at share scale `𝔰 = e^ε` (`ε` real), at the unit charge, given the
discounted expected charges `a`, `b` at the heads `A_0`, `B_0`: the shares of `⟨A_0⟩`, `⟨B_0⟩` and
`a` are `(1+a)/(3+a+b)`, `(1+b)/(3+a+b)` and `1/(3+a+b)`. Here the law is the law of the two chains.
-/
theorem shareScaleReadOff_start {ε : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : twoChains.discountedExpectedCharge twoChains.unitCharge law.rows
      (ENNReal.ofReal (Real.exp ε)) (some (true, 0)) = ENNReal.ofReal a)
    (hB : twoChains.discountedExpectedCharge twoChains.unitCharge law.rows
      (ENNReal.ofReal (Real.exp ε)) (some (false, 0)) = ENNReal.ofReal b) :
    twoChains.shareScaleReadOff twoChains.unitCharge (ENNReal.ofReal (Real.exp ε)) law none =
      fun p => ENNReal.ofReal (![(1 + a) / (3 + a + b), (1 + b) / (3 + a + b),
        1 / (3 + a + b)] p) := by
  set s := ENNReal.ofReal (Real.exp ε)
  have hs0 : s ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos ε)).ne'
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  set y := twoChains.discountedExpectedCharge twoChains.unitCharge law.rows s
  have heq := congrFun (smul_discountedExpectedCharge_eq twoChains.unitCharge law.rows hs0 hst)
    none
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, chargePerNode_unitCharge, Pi.one_apply,
    meanMatrix_smul_none] at heq
  change s * y none = 1 + (ENNReal.ofReal (1 / 3) * y (some (true, 0)) +
    ENNReal.ofReal (1 / 3) * y (some (false, 0))) at heq
  rw [hA, hB] at heq
  have hD : (1 : ℝ≥0∞) + (ENNReal.ofReal (1 / 3) * ENNReal.ofReal a +
      ENNReal.ofReal (1 / 3) * ENNReal.ofReal b) = ENNReal.ofReal (1 + a / 3 + b / 3) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    ring_nf
  have hyS : twoChains.discountedExpectedCharge twoChains.unitCharge law.rows s none =
      ENNReal.ofReal (1 + a / 3 + b / 3) / s :=
    (ENNReal.eq_div_iff hs0 hst).2 (heq.trans hD)
  have hDpos : 0 < 1 + a / 3 + b / 3 := by positivity
  have hcancel : ∀ x c : ℝ≥0∞, x / (c / s) / s = x / c := fun x c => by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by simpa))
      (Or.inr (by simpa)), inv_inv, mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hs0 hst,
      mul_one, div_eq_mul_inv]
  have key : ∀ (p : ChainProduction none) (P : ℝ), 0 ≤ P →
      twoChains.prodCharge twoChains.unitCharge y (R := none) p = ENNReal.ofReal P →
      twoChains.shareScaleReadOff twoChains.unitCharge s law none p =
        ENNReal.ofReal (P / (3 + a + b)) := by
    intro p P hP hpc
    rw [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply, law_rows, hpc, hyS,
      hcancel, ← ENNReal.ofReal_mul (by simp [realRow]),
      ← ENNReal.ofReal_div_of_pos hDpos]
    congr 1
    simp only [realRow]
    field_simp
  funext p
  fin_cases p
  · refine (key 0 (1 + a) (by positivity) ?_).trans rfl
    rw [prodCharge]
    change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (mult none 0).support,
      ((mult none 0 S : ℕ) : ℝ≥0∞) * y S = _
    simp [mult, hA, ENNReal.ofReal_add, ha]
  · refine (key 1 (1 + b) (by positivity) ?_).trans rfl
    rw [prodCharge]
    change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (mult none 1).support,
      ((mult none 1 S : ℕ) : ℝ≥0∞) * y S = _
    simp [mult, hB, ENNReal.ofReal_add, hb]
  · refine (key 2 1 zero_le_one ?_).trans rfl
    rw [prodCharge]
    change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (mult none 2).support,
      ((mult none 2 S : ℕ) : ℝ≥0∞) * y S = _
    simp [mult]

/-! ### The asymptotics of the two series as `ε ↓ 0` -/

/-- `ε^{1/2}·∑_{t ≥ 1} e^{-εt} t^{-1/2} → Γ(1/2) = √π` as `ε ↓ 0`. -/
theorem tendsto_sqrt_mul_base :
    Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(ε * ((n : ℝ) + 1)))) (𝓝[>] 0) (𝓝 (√π)) := by
  have h := Complex.tendsto_rpow_mul_tsum_cos_log_sub (σ := 1 / 2) (τ := 0) (by norm_num)
    (by norm_num)
  have hG : ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)‖ *
      Real.cos (Complex.arg (Complex.Gamma (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) =
      √π := by
    rw [Complex.norm_mul_cos_arg, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.Gamma_ofReal, Complex.ofReal_re, Real.Gamma_one_half_eq]
  simp only [zero_mul, Real.cos_zero, mul_one, sub_zero, hG] at h
  have h2 := h.add_const (√π)
  rw [zero_add] at h2
  refine h2.congr fun ε => ?_
  simp only [sub_add_cancel]
  congr 2
  funext n
  norm_num

/-- `ε^{1/2}·∑_{t ≥ 1} e^{-εt} t^{-1/2} sin(ln t) - ‖Γ(1/2+i)‖·sin(arg Γ(1/2+i) - ln ε) → 0`
as `ε ↓ 0`. -/
theorem tendsto_sqrt_mul_osc_sub :
    Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
      Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1)))) -
        ‖Complex.Gamma (1 / 2 + Complex.I)‖ *
          Real.sin (Complex.arg (Complex.Gamma (1 / 2 + Complex.I)) - Real.log ε))
      (𝓝[>] 0) (𝓝 0) := by
  have h := Complex.tendsto_rpow_mul_tsum_sin_log_sub (σ := 1 / 2) (τ := 1) (by norm_num)
    (by norm_num)
  have hs : ((1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I = 1 / 2 + Complex.I := by
    push_cast; ring
  simp only [hs, one_mul] at h
  refine h.congr fun ε => ?_
  congr 3
  funext n
  norm_num

/-- The amplitude of the read-off's oscillation: `‖Γ(1/2 + i)‖/(10√π) = 1/(10·√(cosh π))`. -/
theorem norm_Gamma_div_eq :
    ‖Complex.Gamma (1 / 2 + Complex.I)‖ / (10 * √π) = 1 / (10 * √(Real.cosh π)) := by
  have h := Complex.norm_Gamma_one_half_add_mul_I_sq 1
  rw [Complex.ofReal_one, one_mul, mul_one] at h
  have hr : ‖Complex.Gamma (1 / 2 + Complex.I)‖ = √π / √(Real.cosh π) := by
    rw [← Real.sqrt_div' _ (Real.cosh_pos π).le, ← h, Real.sqrt_sq (norm_nonneg _)]
  have hc : 0 < √(Real.cosh π) := Real.sqrt_pos.2 (Real.cosh_pos π)
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [hr]
  field_simp

/-- The read-off arithmetic on the scale `ε^{-1/2}`: if `ε^{1/2}·F(ε) → c > 0` and
`ε^{1/2}·G(ε) - r·sin(θ - log ε) → 0`, with `F ≥ 0`, then
`(1 + F + G/5)/(3 + 2F) - (1/2 + (r/(10c))·sin(θ - log ε)) → 0` and `1/(3 + 2F) → 0` as `ε ↓ 0`. -/
theorem tendsto_readOff_arith {F G : ℝ → ℝ} {c r θ : ℝ} (hc : 0 < c)
    (hF0 : ∀ ε, 0 < ε → 0 ≤ F ε)
    (hF : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) * F ε) (𝓝[>] 0) (𝓝 c))
    (hG : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ) * G ε - r * Real.sin (θ - Real.log ε))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => (1 + F ε + G ε / 5) / (3 + 2 * F ε) -
        (1 / 2 + r / (10 * c) * Real.sin (θ - Real.log ε))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => 1 / (3 + 2 * F ε)) (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun ε : ℝ => ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact h.mono_left nhdsWithin_le_nhds
  set D := fun ε : ℝ => 3 * ε ^ (1 / 2 : ℝ) + 2 * (ε ^ (1 / 2 : ℝ) * F ε) with hDdef
  have hD : Tendsto D (𝓝[>] 0) (𝓝 (2 * c)) := by
    have h := (hq.const_mul 3).add (hF.const_mul 2)
    rwa [mul_zero, zero_add] at h
  have h2c : (2 * c) ≠ 0 := by positivity
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < ε ^ (1 / 2 : ℝ) := fun ε hε => Real.rpow_pos_of_pos hε _
  have hDeq : ∀ ε : ℝ, 0 < ε → D ε = ε ^ (1 / 2 : ℝ) * (3 + 2 * F ε) := fun ε _ => by
    simp only [hDdef]; ring
  constructor
  · have h1 := ((hG.div_const 5).sub (hq.div_const 2)).div hD h2c
    rw [zero_div, zero_div, sub_zero, zero_div] at h1
    have hinv : Tendsto (fun ε => 1 / D ε - 1 / (2 * c)) (𝓝[>] 0) (𝓝 0) := by
      have h := (hD.inv₀ h2c).sub_const (2 * c)⁻¹
      rw [sub_self] at h
      simpa only [one_div] using h
    have h2 : Tendsto (fun ε => r * Real.sin (θ - Real.log ε) / 5 * (1 / D ε - 1 / (2 * c)))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm (fun ε => ?_) ((hinv.norm.const_mul (|r| / 5)).trans_eq
        (by rw [norm_zero, mul_zero]))
      rw [norm_mul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have h12 := h1.add h2
    rw [zero_add] at h12
    refine h12.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : (0 : ℝ) < ε := hε
    have hq0 := hpos ε hε
    have h3 : 0 < 3 + 2 * F ε := by linarith [hF0 ε hε]
    rw [Pi.div_apply, hDeq ε hε]
    field_simp
    ring
  · have h := hq.div hD h2c
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : (0 : ℝ) < ε := hε
    have hq0 := hpos ε hε
    have h3 : 0 < 3 + 2 * F ε := by linarith [hF0 ε hε]
    rw [Pi.div_apply, hDeq ε hε]
    field_simp

/-! ### The limit set at the start -/

/-- The two real series `F(ε) = Σ (n+1)^{-1/2} e^{-ε(n+1)}` and
`G(ε) = Σ (n+1)^{-1/2} sin(ln(n+1)) e^{-ε(n+1)}` satisfy `0 ≤ F ± G/5` at every `ε > 0`. -/
private theorem zero_le_base_add_sub_osc {ε : ℝ} (hε : 0 < ε) :
    0 ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1)))) +
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sin (Real.log ((n : ℝ) + 1)) *
          Real.exp (-(ε * ((n : ℝ) + 1)))) / 5 ∧
      0 ≤ (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1)))) -
        (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sin (Real.log ((n : ℝ) + 1)) *
          Real.exp (-(ε * ((n : ℝ) + 1)))) / 5 := by
  have h1 := base_add_osc_nonneg hε true
  have h2 := base_add_osc_nonneg hε false
  simp only [sgn, if_true, Bool.false_eq_true, if_false] at h1 h2
  constructor <;> linarith

/-- **The read-off at the start at the share scale `e^ε`**, `ε > 0`: with `F` and `G` the series
`Σ (n+1)^{-1/2} e^{-ε(n+1)}` and `Σ (n+1)^{-1/2} sin(ln(n+1)) e^{-ε(n+1)}`, it is the row with
entries `u = (1 + F + G/5)/(3 + 2F)`, `1 − u − w` and `w = 1/(3 + 2F)`. Here the charge is the unit
charge and the law is the law of the two chains. -/
private theorem shareScaleReadOff_start_exp {ε : ℝ} (hε : 0 < ε) {F G : ℝ}
    (hF : F = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * ((n : ℝ) + 1))))
    (hG : G = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.sin (Real.log ((n : ℝ) + 1)) *
      Real.exp (-(ε * ((n : ℝ) + 1)))) :
    twoChains.shareScaleReadOff twoChains.unitCharge (ENNReal.ofReal (Real.exp ε)) law none =
      fun p => ENNReal.ofReal (![(1 + F + G / 5) / (3 + 2 * F),
        1 - (1 + F + G / 5) / (3 + 2 * F) - 1 / (3 + 2 * F), 1 / (3 + 2 * F)] p) := by
  have h1 : 0 ≤ F + G / 5 ∧ 0 ≤ F - G / 5 := by
    rw [hF, hG]
    exact zero_le_base_add_sub_osc hε
  have hA := (discountedExpectedCharge_head hε true :
    _ = ENNReal.ofReal (_ + sgn true * (1 / 5) * _))
  have hB := (discountedExpectedCharge_head hε false :
    _ = ENNReal.ofReal (_ + sgn false * (1 / 5) * _))
  rw [← hF, ← hG] at hA hB
  simp only [sgn, if_true, Bool.false_eq_true, if_false] at hA hB
  rw [shareScaleReadOff_start (by linarith) (by linarith) hA hB]
  have hD : 0 < 3 + 2 * F := by linarith
  have hD' : (3 : ℝ) + (F + 1 * (1 / 5) * G) + (F + -1 * (1 / 5) * G) = 3 + 2 * F := by ring
  funext p
  fin_cases p
  · change ENNReal.ofReal ((1 + (F + 1 * (1 / 5) * G)) / (3 + (F + 1 * (1 / 5) * G) +
      (F + -1 * (1 / 5) * G))) = ENNReal.ofReal ((1 + F + G / 5) / (3 + 2 * F))
    rw [hD']
    congr 1
    ring
  · change ENNReal.ofReal ((1 + (F + -1 * (1 / 5) * G)) / (3 + (F + 1 * (1 / 5) * G) +
      (F + -1 * (1 / 5) * G))) =
      ENNReal.ofReal (1 - (1 + F + G / 5) / (3 + 2 * F) - 1 / (3 + 2 * F))
    rw [hD']
    congr 1
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_one_iff_eq hD.ne']
    ring
  · change ENNReal.ofReal (1 / (3 + (F + 1 * (1 / 5) * G) + (F + -1 * (1 / 5) * G))) =
      ENNReal.ofReal (1 / (3 + 2 * F))
    rw [hD']

/-- Let `u`, `1 − u − w` and `w` be eventually nonnegative along `l` and `w → 0`. Then every cluster
point along `l` of the rows `(u, 1 − u − w, w)` in `ℝ≥0∞` is a row `(t, 1 − t, 0)` with `t` a
cluster point of `u`. -/
private theorem exists_mapClusterPt_eq_ofReal_row {α : Type*} {l : Filter α} {u w : α → ℝ}
    {L : Fin 3 → ℝ≥0∞} (hev : ∀ᶠ a in l, 0 ≤ u a ∧ 0 ≤ w a ∧ 0 ≤ 1 - u a - w a)
    (hw : Tendsto w l (𝓝 0))
    (h1 : MapClusterPt L l fun a p => ENNReal.ofReal (![u a, 1 - u a - w a, w a] p)) :
    ∃ t, MapClusterPt t l u ∧ L = fun p => ENNReal.ofReal (![t, 1 - t, 0] p) := by
  -- the first coordinate
  have hc0 : MapClusterPt (L 0) l fun a => ENNReal.ofReal (u a) :=
    h1.continuousAt_comp (f := fun x : Fin 3 → ℝ≥0∞ => x 0) (continuous_apply _).continuousAt
  have hL0 : L 0 ≤ 1 := (isClosed_le continuous_id continuous_const).mem_of_mapClusterPt hc0
    (hev.mono fun a h => ENNReal.ofReal_le_one.2 (by linarith [h.2.1, h.2.2]))
  have hL0t : L 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hL0
  set t := (L 0).toReal
  have ht1 : t ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hL0
    rwa [ENNReal.toReal_one] at this
  have ht : MapClusterPt t l u := by
    have h := hc0.tendsto_comp (ENNReal.tendsto_toReal hL0t)
    have heq : (ENNReal.toReal ∘ fun a => ENNReal.ofReal (u a)) =ᶠ[l] u :=
      hev.mono fun a h => ENNReal.toReal_ofReal h.1
    rw [MapClusterPt] at h ⊢
    rwa [map_congr heq] at h
  -- the third coordinate
  have hc2 : MapClusterPt (L 2) l fun a => ENNReal.ofReal (w a) :=
    h1.continuousAt_comp (f := fun x : Fin 3 → ℝ≥0∞ => x 2) (continuous_apply _).continuousAt
  have hL2 : L 2 = 0 := by
    have h := ENNReal.tendsto_ofReal hw
    rw [ENNReal.ofReal_zero] at h
    exact hc2.eq_of_tendsto h
  -- the second coordinate, through the sum of the row
  have hcS : MapClusterPt (L 0 + L 1 + L 2) l
      ((fun x : Fin 3 → ℝ≥0∞ => x 0 + x 1 + x 2) ∘
        fun a p => ENNReal.ofReal (![u a, 1 - u a - w a, w a] p)) :=
    h1.continuousAt_comp (f := fun x : Fin 3 → ℝ≥0∞ => x 0 + x 1 + x 2)
      (by fun_prop : Continuous fun x : Fin 3 → ℝ≥0∞ => x 0 + x 1 + x 2).continuousAt
  have hS : L 0 + L 1 + L 2 = 1 := by
    refine hcS.eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with a h
    change (1 : ℝ≥0∞) = ENNReal.ofReal (u a) + ENNReal.ofReal (1 - u a - w a) +
      ENNReal.ofReal (w a)
    rw [← ENNReal.ofReal_add h.1 h.2.2, ← ENNReal.ofReal_add (by linarith [h.1, h.2.2]) h.2.1,
      show u a + (1 - u a - w a) + w a = 1 by ring, ENNReal.ofReal_one]
  have hL1 : L 1 = ENNReal.ofReal (1 - t) := by
    have hL0' : L 0 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hL0t).symm
    rw [hL2, add_zero, hL0'] at hS
    have h2 : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add (ENNReal.toReal_nonneg : 0 ≤ t) (by linarith),
        add_sub_cancel, ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hS.trans h2.symm)
  refine ⟨t, ht, ?_⟩
  funext p
  fin_cases p
  · exact (ENNReal.ofReal_toReal hL0t).symm
  · exact hL1
  · change L 2 = ENNReal.ofReal 0
    rw [hL2, ENNReal.ofReal_zero]

/-- **The limit set of the read-off at the start is a segment** (an instance of the dial limit set
along the uniform share scale, at the unit charge): as `𝔰 ↓ 1`, the cluster points of the read-off
at `S` are exactly the rows `(t, 1 - t, 0)` with
`t ∈ [(1 - (1/5)/√(cosh π))/2, (1 + (1/5)/√(cosh π))/2]`. Here the law is the law of the two chains.
-/
theorem dialLimitSet_start :
    twoChains.dialLimitSet twoChains.unitCharge law none =
      {L | ∃ t ∈ Icc ((1 - 1 / 5 / √(Real.cosh π)) / 2) ((1 + 1 / 5 / √(Real.cosh π)) / 2),
        L = fun p => ENNReal.ofReal (![t, 1 - t, 0] p)} := by
  -- the two real series and the coordinates of the read-off
  set F : ℝ → ℝ := fun ε => ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(ε * ((n : ℝ) + 1))) with hFdef
  set G : ℝ → ℝ := fun ε => ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
    Real.sin (Real.log ((n : ℝ) + 1)) * Real.exp (-(ε * ((n : ℝ) + 1))) with hGdef
  set u : ℝ → ℝ := fun ε => (1 + F ε + G ε / 5) / (3 + 2 * F ε) with hudef
  set w : ℝ → ℝ := fun ε => 1 / (3 + 2 * F ε) with hwdef
  set θ := Complex.arg (Complex.Gamma (1 / 2 + Complex.I))
  have hab : ∀ ε, 0 < ε → 0 ≤ F ε + G ε / 5 ∧ 0 ≤ F ε - G ε / 5 := fun ε hε =>
    zero_le_base_add_sub_osc hε
  have hF0 : ∀ ε, 0 < ε → 0 ≤ F ε := fun ε hε => by linarith [hab ε hε]
  obtain ⟨hu, hw⟩ := tendsto_readOff_arith (F := F) (G := G) (θ := θ)
    (Real.sqrt_pos.2 Real.pi_pos) hF0 tendsto_sqrt_mul_base tendsto_sqrt_mul_osc_sub
  rw [norm_Gamma_div_eq] at hu
  set lo := (1 - 1 / 5 / √(Real.cosh π)) / 2
  set hi := (1 + 1 / 5 / √(Real.cosh π)) / 2
  have hcl : ∀ t, MapClusterPt t (𝓝[>] 0) u ↔ t ∈ Icc lo hi := fun t => by
    rw [mapClusterPt_iff_of_tendsto_sub hu]
    have h := Real.mapClusterPt_add_mul_sin_sub_mul_log_iff (τ := 1) one_ne_zero
      (A := 1 / (10 * √(Real.cosh π))) (by positivity) (1 / 2) θ t
    simp only [one_mul] at h
    rw [h]
    have e1 : (1 / 2 : ℝ) - 1 / (10 * √(Real.cosh π)) = lo := by simp only [lo]; ring
    have e2 : (1 / 2 : ℝ) + 1 / (10 * √(Real.cosh π)) = hi := by simp only [hi]; ring
    rw [e1, e2]
  -- the read-off along `𝔰 = e^ε`
  set Ψ : ℝ × ℝ → ChainProduction none → ℝ≥0∞ :=
    fun q p => ENNReal.ofReal (![q.1, 1 - q.1 - q.2, q.2] p) with hΨdef
  have hΨc : Continuous Ψ := by
    refine continuous_pi fun p => ENNReal.continuous_ofReal.comp ?_
    fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact continuous_fst | exact continuous_snd |
        exact (continuous_const.sub continuous_fst).sub continuous_snd
  have hRO : ∀ ε, 0 < ε → twoChains.shareScaleReadOff twoChains.unitCharge
      (ENNReal.ofReal (Real.exp ε)) law none = Ψ (u ε, w ε) := fun ε hε =>
    shareScaleReadOff_start_exp hε rfl rfl
  have hRO' : (fun ε => twoChains.shareScaleReadOff twoChains.unitCharge
      (ENNReal.ofReal (Real.exp ε)) law none) =ᶠ[𝓝[>] 0] fun ε => Ψ (u ε, w ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using hRO ε hε
  ext L
  rw [mem_dialLimitSet, globalRate_none]
  constructor
  · intro hL
    -- pull the cluster point back to `ε ↓ 0`
    have hback : (fun s => twoChains.shareScaleReadOff twoChains.unitCharge s law none) =ᶠ[𝓝[>] 1]
        (fun ε => twoChains.shareScaleReadOff twoChains.unitCharge
          (ENNReal.ofReal (Real.exp ε)) law none) ∘ fun s : ℝ≥0∞ => Real.log s.toReal := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
        (by norm_num : (1 : ℝ≥0∞) < 2))] with s hs hs2
      have hst : s ≠ ⊤ := (hs2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
      have hs0 : 0 < s.toReal := ENNReal.toReal_pos (zero_lt_one.trans hs).ne' hst
      simp only [Function.comp_apply, Real.exp_log hs0, ENNReal.ofReal_toReal hst]
    have h1 : MapClusterPt L (𝓝[>] 0) fun ε => Ψ (u ε, w ε) := by
      rw [MapClusterPt, map_congr hback, ← map_map] at hL
      have h2 := (ClusterPt.mono hL (map_mono ENNReal.tendsto_log_toReal_nhdsGT_one))
      rwa [← MapClusterPt, MapClusterPt, map_congr hRO'] at h2
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ u ε ∧ 0 ≤ w ε ∧ 0 ≤ 1 - u ε - w ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h := hab ε hε
      have hD : 0 < 3 + 2 * F ε := by linarith [hF0 ε hε]
      have e : 1 - u ε - w ε = (1 + F ε - G ε / 5) / (3 + 2 * F ε) := by
        simp only [hudef, hwdef]
        rw [eq_div_iff hD.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hD.ne',
          div_mul_cancel₀ _ hD.ne']
        ring
      refine ⟨div_nonneg (by linarith) hD.le, div_nonneg zero_le_one hD.le, ?_⟩
      rw [e]
      exact div_nonneg (by linarith) hD.le
    obtain ⟨t, ht, rfl⟩ := exists_mapClusterPt_eq_ofReal_row hev hw h1
    exact ⟨t, (hcl t).1 ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have hpair := ((hcl t).2 ht).prodMk_of_tendsto hw
    have hΨt := hpair.continuousAt_comp hΨc.continuousAt
    have e : Ψ (t, 0) = fun p => ENNReal.ofReal (![t, 1 - t, 0] p) := by
      simp only [hΨdef, sub_zero]
    rw [e] at hΨt
    refine MapClusterPt.of_comp ENNReal.tendsto_ofReal_exp_nhdsGT_zero ?_
    have e2 : ((fun s => twoChains.shareScaleReadOff twoChains.unitCharge s law none) ∘
        fun ε => ENNReal.ofReal (Real.exp ε)) =ᶠ[𝓝[>] 0] (Ψ ∘ fun a => (u a, w a)) := hRO'
    rw [MapClusterPt] at hΨt ⊢
    rw [map_congr e2]
    exact hΨt

/-- **The read-off at the start does not converge** as `𝔰 ↓ 1`, at the unit charge: its limit set is
a segment of positive length (`dialLimitSet_start`), so there is no dial limit at `S`. Here the law
is the law of the two chains. -/
theorem not_tendsto_shareScaleReadOff_start (L : ChainProduction none → ℝ≥0∞) :
    ¬ Tendsto (fun s => twoChains.shareScaleReadOff twoChains.unitCharge s law none)
      (𝓝[>] 1) (𝓝 L) := by
  intro h
  have hrate : twoChains.globalRate law.rows none ≠ ⊤ := by
    rw [globalRate_none]; exact ENNReal.one_ne_top
  have hset := (tendsto_shareScaleReadOff_iff_dialLimitSet_eq_singleton
    twoChains.unitCharge hrate L).1 (by rwa [globalRate_none])
  rw [dialLimitSet_start] at hset
  set a := 1 / 5 / √(Real.cosh π)
  have hcosh : 1 ≤ Real.cosh π := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp π, Real.add_one_le_exp (-π)]
  have hc : 1 ≤ √(Real.cosh π) := Real.one_le_sqrt.2 hcosh
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 5 := div_le_self (by norm_num) hc
  have hmem : ∀ t ∈ Icc ((1 - a) / 2) ((1 + a) / 2),
      (fun p : ChainProduction none => ENNReal.ofReal (![t, 1 - t, 0] p)) = L := by
    intro t ht
    have : (fun p : ChainProduction none => ENNReal.ofReal (![t, 1 - t, 0] p)) ∈
        ({L} : Set (ChainProduction none → ℝ≥0∞)) := by
      rw [← hset]; exact ⟨t, ht, rfl⟩
    exact this
  have hle : (1 - a) / 2 ≤ (1 + a) / 2 := by linarith
  have h1 := congrFun ((hmem _ (left_mem_Icc.2 hle)).trans (hmem _ (right_mem_Icc.2 hle)).symm)
    (0 : Fin 3)
  change ENNReal.ofReal ((1 - a) / 2) = ENNReal.ofReal ((1 + a) / 2) at h1
  rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h1
  linarith

end TwoChainOscillationWitness

end CountableSkeleton

end PricedGrammars
