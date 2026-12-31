/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PricedGrammars.Classical.Probability.Occupancy
public import PricedGrammars.Classical.SingularityAnalysis.RegularVariation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.AbelianCore

/-!
# The occupancy asymptotic at expectation grade

This file establishes the expectation-level occupancy asymptotic for i.i.d. sampling from a
countable alphabet: if the threshold counting function `ν` of the sampling law
(`ProbabilityTheory.Occupancy.nuR` of its atom masses) is regularly varying of index `γ ∈ (0,1)`,
then the
expected number of distinct values seen in `N` draws satisfies

    `𝔼[U(N)] ~ Γ(1 − γ)·ν(N)`,

stated as an eventual two-sided bracket `(Γ(1−γ) ± ε)·ν(N)` for each `ε > 0`, and, for the
binomial occupancy sum of a real mass function, also as a limit of the ratio.

## Main definitions

* `atomMass P τ` — the real-valued mass `P {τ}` of a single atom of a
  measure on a countable alphabet.

## Main results

* `exp_neg_sub_pow_le` — the absolute termwise comparison `e^{−Nq} − (1−q)^N ≤ 2q` for
  `q ∈ [0,1]` and every `N`.
* `tsum_sub_nonneg_and_le` — `0 ≤ M(N) − Φ(N) ≤ 2`, for `p` with values in `[0,1]`,
  summable, of total at most `1`.
* `tendsto_binomial_div_nuR` — `M(N)/ν(N) → Γ(1−γ)` for such `p` on a countable alphabet with
  `ν` regularly varying of index `γ ∈ (0,1)`.
* `binomial_le_and_le` — the same headline (same hypotheses) as an eventual two-sided
  `(Γ(1−γ) ± ε)·ν(N)` bracket for each `ε > 0`.
* `integral_distinctCount` — `𝔼[U(N)] = M(N)` for `N` i.i.d. draws from a probability measure
  on a countable alphabet with measurable singletons.
* `occupancy_le_and_le` — the headline in terms of `𝔼[U(N)]`, as the eventual `ε`-bracket,
  for a probability measure whose atom masses have `ν` regularly varying of index `γ ∈ (0,1)`.

## Modeling decisions

* `M(N) = ∑' τ, (1 − (1 − p τ)^N)` is the exact (binomial) occupancy sum and
  `Φ(N) = ∑' τ, (1 − e^{−N p τ})` its Poissonised form, the object of
  `ProbabilityTheory.Occupancy.tendsto_poisson_div_nuR`; the mass-table theorems take an
  arbitrary real function `p` with the stated bounds, and the occupancy theorems instantiate it with
  `atomMass P`.
* The sampling law is a `MeasureTheory.Measure` on a countable type with measurable
  singletons, and `N` draws are the product measure `Measure.pi` over `Fin N`;
  `U(N)` is `ProbabilityTheory.Occupancy.distinctCount`. Masses are real (`toReal` of the `ℝ≥0∞`
  atom measure),
  which loses nothing for a probability measure.
* `ν` is the guarded real counting function `nuR`, equal to `0` for nonpositive arguments;
  only its values at the natural numbers enter the statements.

## Scope

* Only the expectation is treated: no variance, concentration or distributional limit of
  `U(N)` is proved here.
* The index is restricted to `γ ∈ (0,1)`, and regular variation of `ν` is a hypothesis; the
  boundary indices `γ = 0` and `γ = 1` are not covered.
* The asymptotic is first-order (a ratio limit and an eventual `ε`-bracket); no rate for the
  ratio is given. The defect bound `M(N) − Φ(N) ≤ 2` is explicit and holds for every `N`.

## Implementation notes

The binomial and Poisson sums differ by at most an absolute constant, from the termwise
bounds `(1 − q)^N ≤ e^{−Nq}` and `e^{−Nq} − (1 − q)^N ≤ 2q` on `q ∈ [0,1]`; since `ν(N) → ∞`
this defect is `o(ν)`. The occupancy identity is
`ProbabilityTheory.Occupancy.lintegral_distinctCount` for the
constant law, read in `ℝ`.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17
  (1967), 373–401

## Tags

occupancy, karlin, regular variation, poissonization, binomial, asymptotics
-/

@[expose] public section

open Filter Set MeasureTheory

open scoped Topology ENNReal Asymptotics

namespace ProbabilityTheory.Occupancy

open ProbabilityTheory.Occupancy RegularVariation

variable {T : Type*} {p : T → ℝ}

/-! ### The termwise binomial–Poisson comparison -/

/-- `(1 − q)^N ≤ e^{−Nq}`: the Poissonized term dominates, for `q ≤ 1`. -/
theorem pow_le_exp_neg {q : ℝ} (hq1 : q ≤ 1) (N : ℕ) :
    (1 - q) ^ N ≤ Real.exp (-((N : ℝ) * q)) := by
  have h1 : (0 : ℝ) ≤ 1 - q := by linarith
  calc (1 - q) ^ N ≤ Real.exp (-q) ^ N := pow_le_pow_left₀ h1 (Real.one_sub_le_exp_neg q) N
    _ = Real.exp ((N : ℝ) * -q) := (Real.exp_nat_mul (-q) N).symm
    _ = Real.exp (-((N : ℝ) * q)) := by rw [mul_neg]

/-- `e^{−s} − e^{−t} ≤ e^{−s}(t − s)`, with no hypothesis on `s`, `t`. -/
theorem exp_sub_exp_le (s t : ℝ) :
    Real.exp (-s) - Real.exp (-t) ≤ Real.exp (-s) * (t - s) := by
  have h1 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 - Real.exp (-(t - s)) ≤ t - s := one_sub_exp_neg_le _
  have h3 : (0 : ℝ) < Real.exp (-s) := Real.exp_pos _
  rw [h1]; nlinarith

/-- **The absolute termwise comparison.** For every `q ∈ [0,1]` and every `N`,

    `e^{−Nq} − (1 − q)^N ≤ 2q`,

with an *absolute* constant. Summing this over the alphabet is what bounds the
binomial–Poisson defect by a constant rather than by a multiple of `ν`. -/
theorem exp_neg_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℕ) :
    Real.exp (-((N : ℝ) * q)) - (1 - q) ^ N ≤ 2 * q := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rcases le_or_gt q (1 / 2) with h | h
  · have h1q : (0 : ℝ) < 1 - q := by linarith
    -- `log(1 − q) ≥ −q/(1 − q)`, one application of `log x ≤ x − 1` at `x = 1/(1−q)`
    have hlog : -(q / (1 - q)) ≤ Real.log (1 - q) := by
      have hpos : (0 : ℝ) < 1 / (1 - q) := by positivity
      have hh := Real.log_le_sub_one_of_pos hpos
      have hkey : (1 : ℝ) / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
      rw [Real.log_div one_ne_zero (ne_of_gt h1q), Real.log_one, hkey] at hh
      linarith
    have hpow : Real.exp (-((N : ℝ) * q / (1 - q))) ≤ (1 - q) ^ N := by
      have h1 : (1 - q) ^ N = Real.exp ((N : ℝ) * Real.log (1 - q)) := by
        rw [Real.exp_nat_mul, Real.exp_log h1q]
      rw [h1]
      refine Real.exp_le_exp.2 ?_
      rw [show -((N : ℝ) * q / (1 - q)) = (N : ℝ) * -(q / (1 - q)) by ring]
      exact mul_le_mul_of_nonneg_left hlog hN0
    have hdiff := exp_sub_exp_le ((N : ℝ) * q) ((N : ℝ) * q / (1 - q))
    rw [show (N : ℝ) * q / (1 - q) - (N : ℝ) * q = (N : ℝ) * q * (q / (1 - q)) by
      field_simp; ring] at hdiff
    have hmul : (N : ℝ) * q * Real.exp (-((N : ℝ) * q)) ≤ Real.exp (-1) :=
      Real.mul_exp_neg_le_exp_neg_one _
    have hqq : (0 : ℝ) ≤ q / (1 - q) := by positivity
    have hstep : Real.exp (-((N : ℝ) * q)) * ((N : ℝ) * q * (q / (1 - q)))
        ≤ Real.exp (-1) * (q / (1 - q)) := by
      have hm := mul_le_mul_of_nonneg_right hmul hqq
      nlinarith [hm]
    have hq2 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1q]; nlinarith
    have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have he0 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
    have hfin : Real.exp (-1) * (q / (1 - q)) ≤ 2 * q := by nlinarith
    linarith
  · have h1q : (0 : ℝ) ≤ 1 - q := by linarith
    have hp : (0 : ℝ) ≤ (1 - q) ^ N := pow_nonneg h1q N
    have hNq : (0 : ℝ) ≤ (N : ℝ) * q := mul_nonneg hN0 hq0
    have he : Real.exp (-((N : ℝ) * q)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

/-- Bernoulli: `1 − (1 − q)^N ≤ Nq`, the summability comparison for the binomial family, at `q ≤ 1`.
-/
theorem one_sub_pow_le {q : ℝ} (hq1 : q ≤ 1) (N : ℕ) :
    1 - (1 - q) ^ N ≤ (N : ℝ) * q := by
  have h := one_add_mul_le_pow (a := -q) (by linarith) N
  rw [show (1 : ℝ) + -q = 1 - q by ring, mul_neg] at h
  linarith

/-! ### Summability of the two families -/

/-- Summability of the binomial occupancy terms `τ ↦ 1 − (1 − p τ)^N`, from summability of `p`, with
`0 ≤ p τ ≤ 1`. -/
theorem summable_one_sub_pow (hp0 : ∀ τ, 0 ≤ p τ) (hp1 : ∀ τ, p τ ≤ 1)
    (hsum : Summable p) (N : ℕ) : Summable fun τ => 1 - (1 - p τ) ^ N := by
  refine Summable.of_nonneg_of_le (fun τ => ?_) (fun τ => one_sub_pow_le (hp1 τ) N)
    (hsum.mul_left (N : ℝ))
  have h1 : (0 : ℝ) ≤ 1 - p τ := by linarith [hp1 τ]
  have h2 : (1 - p τ) ^ N ≤ 1 := pow_le_one₀ h1 (by linarith [hp0 τ])
  linarith

/-- Summability of the Poissonized occupancy terms `τ ↦ 1 − e^{−N·p τ}`, from summability of a
nonnegative `p`. -/
theorem summable_one_sub_exp (hp0 : ∀ τ, 0 ≤ p τ) (hsum : Summable p) (N : ℕ) :
    Summable fun τ => 1 - Real.exp (-((N : ℝ) * p τ)) :=
  Summable.of_nonneg_of_le
    (fun τ => zero_le_one_sub_exp_neg (mul_nonneg (Nat.cast_nonneg N) (hp0 τ)))
    (fun _ => one_sub_exp_neg_le _) (hsum.mul_left (N : ℝ))

/-! ### The defect is `O(1)` -/

/-- **The binomial–Poisson defect is bounded by an absolute constant.** Here `0 ≤ p τ ≤ 1`, and `p`
is summable with `∑' τ, p τ ≤ 1`. -/
theorem tsum_sub_nonneg_and_le (hp0 : ∀ τ, 0 ≤ p τ) (hp1 : ∀ τ, p τ ≤ 1)
    (hsum : Summable p) (hle : ∑' τ, p τ ≤ 1) (N : ℕ) :
    0 ≤ (∑' τ, (1 - (1 - p τ) ^ N)) - ∑' τ, (1 - Real.exp (-((N : ℝ) * p τ))) ∧
      (∑' τ, (1 - (1 - p τ) ^ N)) - (∑' τ, (1 - Real.exp (-((N : ℝ) * p τ)))) ≤ 2 := by
  have hb := summable_one_sub_pow hp0 hp1 hsum N
  have hq := summable_one_sub_exp hp0 hsum N
  have hkey : (∑' τ, (1 - (1 - p τ) ^ N)) - (∑' τ, (1 - Real.exp (-((N : ℝ) * p τ))))
      = ∑' τ, (Real.exp (-((N : ℝ) * p τ)) - (1 - p τ) ^ N) := by
    rw [← Summable.tsum_sub hb hq]
    exact tsum_congr fun τ => by ring
  have hd : Summable fun τ => Real.exp (-((N : ℝ) * p τ)) - (1 - p τ) ^ N :=
    (hb.sub hq).congr fun τ => by ring
  refine ⟨?_, ?_⟩
  · rw [hkey]
    exact tsum_nonneg fun τ => by linarith [pow_le_exp_neg (hp1 τ) N]
  · rw [hkey]
    have h1 : (∑' τ, (Real.exp (-((N : ℝ) * p τ)) - (1 - p τ) ^ N)) ≤ ∑' τ, 2 * p τ :=
      Summable.tsum_le_tsum (fun τ => exp_neg_sub_pow_le (hp0 τ) (hp1 τ) N) hd
        (hsum.mul_left 2)
    rw [tsum_mul_left] at h1
    linarith

/-! ### The headline, for a real mass function -/

/-- **The occupancy asymptotic, ratio form.** `M(N)/ν(N) → Γ(1−γ)`, where
`M(N) = ∑' τ, (1 − (1 − p τ)^N)` and `ν = nuR p`. Here `0 ≤ p τ ≤ 1`, `p` is summable with
`∑' τ, p τ ≤ 1`, and `ν` is regularly varying of index `γ ∈ (0,1)`. -/
theorem tendsto_binomial_div_nuR [Countable T] (hp0 : ∀ τ, 0 ≤ p τ) (hp1 : ∀ τ, p τ ≤ 1)
    (hsum : Summable p) (hle : ∑' τ, p τ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularlyVarying (nuR p) γ) :
    Tendsto (fun N : ℕ => (∑' τ, (1 - (1 - p τ) ^ N)) / nuR p (N : ℝ)) atTop
      (𝓝 (Real.Gamma (1 - γ))) := by
  have hνtop : Tendsto (fun N : ℕ => nuR p (N : ℝ)) atTop atTop :=
    (nuR_tendsto_atTop hγ0 hsum hRV).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => 2 / nuR p (N : ℝ)) atTop (𝓝 0) :=
    hνtop.const_div_atTop 2
  have hD : Tendsto (fun N : ℕ =>
      ((∑' τ, (1 - (1 - p τ) ^ N)) - ∑' τ, (1 - Real.exp (-((N : ℝ) * p τ))))
        / nuR p (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) hzero
    · exact div_nonneg (tsum_sub_nonneg_and_le hp0 hp1 hsum hle N).1 (nuR_nonneg p _)
    · rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (tsum_sub_nonneg_and_le hp0 hp1 hsum hle N).2
        (inv_nonneg.2 (nuR_nonneg p _))
  have h3 := (tendsto_poisson_div_nuR hp0 hsum hγ0 hγ1 hRV).add hD
  rw [add_zero] at h3
  exact h3.congr fun N => by ring

/-- **The headline, as an explicit two-sided bracket.** For each `ε > 0` and all large `N`,
`M(N) = ∑' τ, (1 − (1 − p τ)^N)` lies between `(Γ(1−γ) − ε)·ν(N)` and `(Γ(1−γ) + ε)·ν(N)`, where
`ν = nuR p`. Here `0 ≤ p τ ≤ 1`, `p` is summable with `∑' τ, p τ ≤ 1`, and `ν` is regularly varying
of index `γ ∈ (0,1)`. -/
theorem binomial_le_and_le [Countable T] (hp0 : ∀ τ, 0 ≤ p τ) (hp1 : ∀ τ, p τ ≤ 1)
    (hsum : Summable p) (hle : ∑' τ, p τ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hRV : RegularlyVarying (nuR p) γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Real.Gamma (1 - γ) - ε) * nuR p (N : ℝ) ≤ ∑' τ, (1 - (1 - p τ) ^ N) ∧
        (∑' τ, (1 - (1 - p τ) ^ N)) ≤ (Real.Gamma (1 - γ) + ε) * nuR p (N : ℝ) := by
  have h := tendsto_binomial_div_nuR hp0 hp1 hsum hle hγ0 hγ1 hRV
  have hνtop : Tendsto (fun N : ℕ => nuR p (N : ℝ)) atTop atTop :=
    (nuR_tendsto_atTop hγ0 hsum hRV).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_const_lt (show Real.Gamma (1 - γ) - ε < Real.Gamma (1 - γ) by
      linarith), h.eventually_lt_const (show Real.Gamma (1 - γ) < Real.Gamma (1 - γ) + ε by
      linarith), hνtop.eventually_gt_atTop 0] with N h1 h2 h3
  rw [lt_div_iff₀ h3] at h1
  rw [div_lt_iff₀ h3] at h2
  exact ⟨le_of_lt h1, le_of_lt h2⟩

/-! ### The occupancy wiring -/

section Occupancy

variable {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The atom masses of a measure, as reals; an atom of infinite mass reads `0`. -/
noncomputable def atomMass (P : Measure T) (τ : T) : ℝ := (P {τ}).toReal

omit [Countable T] [MeasurableSingletonClass T] in
/-- Atom masses are nonnegative. -/
theorem atomMass_nonneg (P : Measure T) (τ : T) : 0 ≤ atomMass P τ :=
  ENNReal.toReal_nonneg

omit [Countable T] [MeasurableSingletonClass T] in
/-- Each atom of a probability measure carries mass at most `1`. -/
theorem atomMass_le_one (P : Measure T) [IsProbabilityMeasure P] (τ : T) :
    atomMass P τ ≤ 1 := by
  have h : (P {τ}).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  rwa [ENNReal.toReal_one] at h

/-- The atoms of a probability measure on a countable alphabet carry the whole
mass. -/
theorem tsum_measure_singleton (P : Measure T) [IsProbabilityMeasure P] :
    ∑' τ : T, P {τ} = 1 := by
  have h := MeasureTheory.measure_iUnion (μ := P) (f := fun τ : T => ({τ} : Set T))
    (fun a b hab => Set.disjoint_singleton.2 hab) fun τ => measurableSet_singleton τ
  rw [Set.iUnion_of_singleton, measure_univ] at h
  exact h.symm

/-- The atom masses of a probability measure on a countable alphabet
are summable. -/
theorem summable_atomMass (P : Measure T) [IsProbabilityMeasure P] :
    Summable (atomMass P) := by
  refine ENNReal.summable_toReal ?_
  rw [tsum_measure_singleton P]
  exact ENNReal.one_ne_top

/-- The atom masses of a probability measure on a countable alphabet
sum to `1`. -/
theorem tsum_atomMass (P : Measure T) [IsProbabilityMeasure P] :
    ∑' τ, atomMass P τ = 1 := by
  simp only [atomMass]
  rw [← ENNReal.tsum_toReal_eq fun τ => measure_ne_top P _, tsum_measure_singleton P,
    ENNReal.toReal_one]

/-- **The occupancy identity, in real form.** For `N` i.i.d. draws from `P`, the
expected number of distinct values is exactly the binomial occupancy sum. -/
theorem integral_distinctCount (P : Measure T) [IsProbabilityMeasure P] (N : ℕ) :
    ∫ ω, ((Occupancy.distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      = ∑' τ, (1 - (1 - atomMass P τ) ^ N) := by
  have hE : ∫ ω, ((Occupancy.distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      = (∫⁻ ω, (Occupancy.distinctCount ω : ℝ≥0∞) ∂(Measure.pi fun _ : Fin N => P)).toReal := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)
      Occupancy.measurable_distinctCount.aestronglyMeasurable]
    simp
  rw [hE, Occupancy.lintegral_distinctCount fun _ : Fin N => P]
  have hprod : ∀ τ : T, (∏ _i : Fin N, (1 - P {τ})) = (1 - P {τ}) ^ N := by
    intro τ; simp
  simp only [hprod]
  have hne : ∀ τ : T, (1 : ℝ≥0∞) - (1 - P {τ}) ^ N ≠ ⊤ := fun τ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun τ => ?_
  have h2 : ((1 : ℝ≥0∞) - P {τ}) ^ N ≤ 1 := pow_le_one₀ (by simp) tsub_le_self
  rw [ENNReal.toReal_sub_of_le h2 ENNReal.one_ne_top, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, atomMass]

/-- **The occupancy asymptotic, as an explicit two-sided bracket.** For each `ε > 0` and all large
`N`, the mean number of distinct values among `N` independent draws from `P` lies between
`(Γ(1−γ) − ε)·ν(N)` and `(Γ(1−γ) + ε)·ν(N)`. Here `P` is a probability law and
`ν = nuR (atomMass P)` is regularly varying of index `γ ∈ (0,1)`. -/
theorem occupancy_le_and_le (P : Measure T) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hRV : RegularlyVarying (nuR (atomMass P)) γ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (Real.Gamma (1 - γ) - ε) * nuR (atomMass P) (N : ℝ)
          ≤ ∫ ω, ((Occupancy.distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) ∧
        (∫ ω, ((Occupancy.distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
          ≤ (Real.Gamma (1 - γ) + ε) * nuR (atomMass P) (N : ℝ) := by
  filter_upwards [binomial_le_and_le (atomMass_nonneg P) (atomMass_le_one P)
    (summable_atomMass P) (le_of_eq (tsum_atomMass P)) hγ0 hγ1 hRV hε] with N hN
  rw [integral_distinctCount P N]
  exact hN

end Occupancy

end ProbabilityTheory.Occupancy
