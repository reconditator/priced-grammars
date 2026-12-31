/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.SampleMaximum
public import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability -- shake: keep
public import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Classical.Analysis.PowerScales
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# The largest of `N` independent derivations, for any critical classes

Draw `N` independent derivations from a rule `R` of a proper law, each conditioned on finishing, and
keep the size of the largest. Let `k` be the critical height of `R`: the greatest number of critical
classes that finish surely met by one downward path of a derivation of positive probability. If
`k ≥ 1` the largest size is of order `N^{2^k}`, and over `N^{2^k}` it converges in law to a Fréchet
law of shape `2^{−k}` whose constant is `c_R / Γ(1 − 2^{−k})`, with `c_R` the size constant. If
`k = 0` the largest size is at most a multiple of `ln N`, almost surely from some `N` on.

## Main definitions

* `PricedGrammars.Skeleton.conditionedDerivPMF` — the law of a derivation from a rule with
  `q_R > 0`, conditioned on finishing.

## Main results

* `PricedGrammars.Skeleton.conditionedDerivPMF_eq_derivPMFOfConsistent` — where every rule finishes
  with probability one it is the derivation law itself.
* `PricedGrammars.Skeleton.conditionedDerivPMF_apply_of_extinctionVector_eq_one` — the same at one
  rule that finishes with probability one.
* `PricedGrammars.Skeleton.tendsto_rpow_mul_measureReal_lt_nodeCount` — its size tail at critical
  height `k ≥ 1`: `n^{2^{−k}} P(|τ| > n) → c_R / Γ(1 − 2^{−k})`.
* `PricedGrammars.Skeleton.tendsto_measureReal_sampleMax_nodeCount_le_of_criticalHeight`,
  `PricedGrammars.Skeleton.tendsto_cdf_sampleMax_nodeCount_of_criticalHeight` — the largest of `N`
  derivations over `N^{2^k}`, as a limit of probabilities and as convergence in law.
* `PricedGrammars.Skeleton.tendsto_measureReal_sampleMax_nodeCount_le_mul_log_of_criticalHeight` —
  at critical height `k ≥ 1` no multiple of `ln N` bounds the largest size.
* `PricedGrammars.Skeleton.exists_lintegral_exp_nodeCount_ne_top_of_criticalHeight_eq_zero`,
  `PricedGrammars.Skeleton.exists_ae_prefixMax_nodeCount_le_mul_log`,
  `PricedGrammars.Skeleton.exists_tendsto_measureReal_sampleMax_nodeCount_le_mul_log` — at critical
  height zero the size has an exponential moment, and some multiple of `ln N` bounds the largest
  size, both almost surely from some `N` on and with probability tending to one.

## Modeling decisions

* The one hypothesis on finishing is `q_R > 0` at the rule drawn from: without it no derivation has
  positive probability. At `k ≥ 1` it follows from the critical height. The factor `q_R` of the size
  tail cancels in the conditioning, so the constants do not contain it.
* Statements in law are on the `N`-fold product of the conditioned law; the almost sure statement is
  on its infinite product.
* `2^{−k}` is written `((2 : ℝ) ^ k)⁻¹` and the order `N^{2^k}` is a power with a natural exponent.

## Scope

* No rate of convergence is given.
* At critical height zero the multiple of `ln N` is not identified.

## Tags

extreme values, largest derivation, critical class, critical height, Fréchet law
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V]

/-! ### The derivation law conditioned on finishing -/

/-- **The law of a derivation from `R` conditioned on finishing**, at a proper law `Q` under which
the probability `q_R` that a derivation from `R` finishes is positive: the derivation `τ` has the
probability `Q(τ) / q_R`. -/
def conditionedDerivPMF (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (R : V)
    (hR : 0 < G.extinctionVector Q R) : PMF (G.Derivation R) :=
  ⟨fun τ => ENNReal.ofReal (τ.prob Q / G.extinctionVector Q R),
    tsum_ofReal_prob_div_extinctionVector hQ hR ▸ ENNReal.summable.hasSum⟩

variable {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)

/-- The conditioned law gives `τ` the probability `Q(τ) / q_R`. Here `Q` is a proper law and
`q_R > 0` is the probability that a derivation from the root rule `R` of `τ` finishes. -/
@[simp]
theorem conditionedDerivPMF_apply {R : V} (hR : 0 < G.extinctionVector Q R) (τ : G.Derivation R) :
    G.conditionedDerivPMF Q hQ R hR τ = ENNReal.ofReal (τ.prob Q / G.extinctionVector Q R) := rfl

/-- **Where every rule finishes with probability one the conditioned law is the derivation law.**
Here `Q` is a proper law. -/
theorem conditionedDerivPMF_eq_derivPMFOfConsistent
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1) {R : V}
    (hR : 0 < G.extinctionVector Q R) :
    G.conditionedDerivPMF Q hQ R hR =
      CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R := by
  ext τ
  have h1 : G.extinctionVector Q R = 1 := by
    rw [extinctionVector_eq_toReal_mass hQ, hfin R, ENNReal.toReal_one]
  rw [conditionedDerivPMF_apply, h1, div_one, CriticalSize.derivPMFOfConsistent_apply,
    weight_rowsLaw]

/-- The probability of a set of derivations under the conditioned law. Here `Q` is a proper law and
the probability that a derivation from the rule finishes is positive. -/
theorem toMeasure_conditionedDerivPMF_apply {R : V} (hR : 0 < G.extinctionVector Q R)
    (P : G.Derivation R → Prop) [DecidablePred P] :
    (G.conditionedDerivPMF Q hQ R hR).toMeasure {τ | P τ} =
      (∑' τ : G.Derivation R, if P τ then ENNReal.ofReal (τ.prob Q) else 0) /
        ENNReal.ofReal (G.extinctionVector Q R) := by
  rw [PMF.toMeasure_apply _ (MeasurableSet.of_discrete), div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  by_cases h : P τ
  · rw [Set.indicator_of_mem (by exact h), if_pos h, conditionedDerivPMF_apply,
      ENNReal.ofReal_div_of_pos hR, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem (by exact h), if_neg h, zero_mul]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- At a rule that finishes with probability one the conditioned law is the law itself: each
derivation has its own probability. Here `Q` is a proper law. -/
theorem conditionedDerivPMF_apply_of_extinctionVector_eq_one {R : V}
    (hR : G.extinctionVector Q R = 1) (τ : G.Derivation R) :
    G.conditionedDerivPMF Q hQ R (hR ▸ one_pos) τ = ENNReal.ofReal (τ.prob Q) := by
  rw [conditionedDerivPMF_apply, hR, div_one]

/-! ### At positive critical height -/

section Positive

variable {R : V} (hk : 1 ≤ G.criticalHeight Q R)
include hk

/-- **The size tail of the conditioned law.** Let the critical height `k` of `R` be positive. Then
`n^{2^{−k}} P(|τ| > n) → c_R / Γ(1 − 2^{−k})`, with `c_R > 0` the size constant
(`PricedGrammars.Skeleton.sizeConstant_pos`). Here `Q` is a proper law. -/
theorem tendsto_rpow_mul_measureReal_lt_nodeCount :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      (G.conditionedDerivPMF Q hQ R
        (extinctionVector_pos_of_one_le_criticalHeight hQ hk)).toMeasure.real
          {τ | n < DerivationLaw.nodeCount τ}) atTop
      (𝓝 (G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  have hR := extinctionVector_pos_of_one_le_criticalHeight hQ hk
  have h := (tendsto_rpow_mul_tail_nodeCount hQ hk).div_const (G.extinctionVector Q R)
  have hlim : G.extinctionVector Q R * G.sizeConstant Q hQ R /
      Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) / G.extinctionVector Q R =
        G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) := by
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  rw [hlim] at h
  refine h.congr fun n => ?_
  rw [measureReal_def, toMeasure_conditionedDerivPMF_apply hQ hR, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hR.le, mul_div_assoc]

/-- The constant of the size tail at positive critical height is positive. Here `Q` is a proper law.
-/
theorem sizeConstant_div_Gamma_pos :
    0 < G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) :=
  div_pos (sizeConstant_pos hQ R)
    (Real.Gamma_pos_of_pos (sub_pos.2 (Real.inv_two_pow_mem_Ioo hk).2))

/-- **The largest derivation at positive critical height.** Let the critical height `k` of `R` be
positive. The probability that the largest of `N` independent derivations from `R`, conditioned on
finishing, has size at most `x N^{2^k}` tends to `exp (−(c_R / Γ(1 − 2^{−k})) x^{−2^{−k}})`, for
every `x > 0`. Here `Q` is a proper law and `c_R` the size constant of `R`. -/
theorem tendsto_measureReal_sampleMax_nodeCount_le_of_criticalHeight {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R
        (extinctionVector_pos_of_one_le_criticalHeight hQ hk)).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤
            x * (N : ℝ) ^ 2 ^ G.criticalHeight Q R}) atTop
      (𝓝 (Real.exp (-(G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) *
        x ^ (-((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))))) := by
  have h := tendsto_measureReal_sampleMax_le _ _ (Real.inv_two_pow_mem_Ioo hk).1
    (tendsto_rpow_mul_measureReal_lt_nodeCount hQ hk) hx
  refine h.congr fun N => ?_
  rw [Real.rpow_one_div_inv_two_pow]

/-- **Convergence in law at positive critical height.** Let the critical height `k` of `R` be
positive. The largest size of `N` independent derivations from `R`, conditioned on finishing, over
`N^{2^k}` converges in law to the Fréchet law of shape `2^{−k}` with the constant
`c_R / Γ(1 − 2^{−k}) > 0` (`PricedGrammars.Skeleton.sizeConstant_div_Gamma_pos`). Here `Q` is a
proper law and `c_R` the size constant of `R`. -/
theorem tendsto_cdf_sampleMax_nodeCount_of_criticalHeight (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R
        (extinctionVector_pos_of_one_le_criticalHeight hQ hk)).toMeasure).map
          fun ω => (sampleMax DerivationLaw.nodeCount N ω : ℝ) /
            (N : ℝ) ^ 2 ^ G.criticalHeight Q R) x) atTop
      (𝓝 (cdf (frechetMeasure ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹
        (G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) x)) := by
  have h := tendsto_cdf_sampleMax _ _ (Real.inv_two_pow_mem_Ioo hk).1
    (sizeConstant_div_Gamma_pos hQ hk)
    (tendsto_rpow_mul_measureReal_lt_nodeCount hQ hk) x
  refine h.congr fun N => ?_
  simp only [Real.rpow_one_div_inv_two_pow]

/-- **No multiple of `ln N` bounds the largest size at positive critical height**: for every `K` the
probability that the largest of `N` independent derivations from a rule `R` of positive critical
height, conditioned on finishing, has size at most `K ln N` tends to zero. Here `Q` is a proper law.
-/
theorem tendsto_measureReal_sampleMax_nodeCount_le_mul_log_of_criticalHeight (K : ℝ) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R
        (extinctionVector_pos_of_one_le_criticalHeight hQ hk)).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ K * Real.log N}) atTop (𝓝 0) := by
  refine tendsto_measureReal_sampleMax_le_zero _ _ (Real.inv_two_pow_mem_Ioo hk).1
    (sizeConstant_div_Gamma_pos hQ hk) (tendsto_rpow_mul_measureReal_lt_nodeCount hQ hk) ?_
  have h1 : Tendsto (fun N : ℕ => Real.log N / (N : ℝ) ^ (1 / ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))
      atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop
      (one_div_pos.2 (Real.inv_two_pow_mem_Ioo hk).1)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
  simpa only [mul_div_assoc, mul_zero] using h1.const_mul K

end Positive

/-! ### At critical height zero -/

section Zero

variable {R : V} (hR : 0 < G.extinctionVector Q R) (hk : G.criticalHeight Q R = 0)
include hk

/-- **The size at critical height zero has an exponential moment**: `E[exp (t |τ|)] < ∞` for some
`t > 0`, under the conditioned law from `R`. Here `Q` is a proper law and `R` finishes with positive
probability. -/
theorem exists_lintegral_exp_nodeCount_ne_top_of_criticalHeight_eq_zero :
    ∃ t : ℝ, 0 < t ∧ ∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))
      ∂(G.conditionedDerivPMF Q hQ R hR).toMeasure ≠ ⊤ := by
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_strataSum_of_criticalHeight_eq_zero hQ
  have ht : 0 < -Real.log r / 2 := by linarith [Real.log_neg hr0 hr1]
  refine ⟨-Real.log r / 2, ht, ?_⟩
  set t := -Real.log r / 2 with htdef
  have hexp : ∀ n : ℕ, Real.exp (t * n) * r ^ n = Real.exp (-t) ^ n := fun n => by
    rw [← Real.exp_nat_mul, ← Real.exp_log (pow_pos hr0 n), ← Real.exp_add, Real.log_pow]
    congr 1
    rw [htdef]
    ring
  have hK0 : 0 ≤ K := by
    have := ENNReal.toReal_nonneg.trans (hK R hk 0)
    simpa using this
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (t * n)) * G.strataSum Q R n 1 ≤
      ENNReal.ofReal (K * Real.exp (-t) ^ n) := fun n => by
    have hne : G.strataSum Q R n 1 ≠ ⊤ := by
      rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0]
      exact ENNReal.ofReal_ne_top
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ Real.exp (t * n) * (K * r ^ n) :=
          mul_le_mul_of_nonneg_left (hK R hk n) (Real.exp_pos _).le
      _ = K * Real.exp (-t) ^ n := by rw [← hexp n]; ring
  have hsum : Summable fun n : ℕ => K * Real.exp (-t) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).mul_left K
  have hfin : ∑' n : ℕ, ENNReal.ofReal (Real.exp (t * n)) * G.strataSum Q R n 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hterm)
  have heq : ∑' n : ℕ, ENNReal.ofReal (Real.exp (t * n)) * G.strataSum Q R n 1 =
      ∑' τ : G.Derivation R, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ)) *
        ENNReal.ofReal (τ.prob Q) := by
    simp_rw [G.strataSum_eq, ENNReal.rpow_one, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [tsum_eq_single (DerivationLaw.nodeCount τ) fun n hn => by
      rw [if_neg (Ne.symm hn), mul_zero], if_pos rfl]
  rw [PMF.lintegral_toMeasure]
  have h2 : ∑' τ : G.Derivation R, G.conditionedDerivPMF Q hQ R hR τ *
      ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ)) =
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (t * n)) * G.strataSum Q R n 1) *
          (ENNReal.ofReal (G.extinctionVector Q R))⁻¹ := by
    rw [heq, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    rw [conditionedDerivPMF_apply, ENNReal.ofReal_div_of_pos hR, div_eq_mul_inv]
    ring
  refine h2.trans_ne ?_
  exact ENNReal.mul_ne_top hfin (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hR).ne')

/-- **The largest derivation at critical height zero, almost surely.** Along an infinite sequence of
independent draws from `R`, conditioned on finishing, almost surely the largest size among the first
`N` is at most `b ln N` from some `N` on, with one constant `b`. Here `Q` is a proper law and `R`
finishes with positive probability. -/
theorem exists_ae_prefixMax_nodeCount_le_mul_log :
    ∃ b : ℝ, 0 < b ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        ∀ᶠ N : ℕ in atTop,
          (prefixMax (fun i => DerivationLaw.nodeCount (ω i)) N : ℝ) ≤ b * Real.log N := by
  obtain ⟨t, ht, hK⟩ := exists_lintegral_exp_nodeCount_ne_top_of_criticalHeight_eq_zero hQ hR hk
  refine ⟨2 / t, by positivity, ?_⟩
  filter_upwards [ae_eventually_lt_mul_log _ _ ht (b := 2 / t)
    (by rw [mul_div_cancel₀ _ ht.ne']; norm_num) hK] with ω hω
  exact eventually_prefixMax_le_mul_log hω

/-- **The largest derivation at critical height zero, in probability.** For some `b` the probability
that the largest of `N` independent derivations from `R`, conditioned on finishing, has size at most
`b ln N` tends to one. Here `Q` is a proper law and `R` finishes with positive probability. -/
theorem exists_tendsto_measureReal_sampleMax_nodeCount_le_mul_log :
    ∃ b : ℝ, 0 < b ∧
      Tendsto (fun N : ℕ =>
        (Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure).real
          {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ b * Real.log N}) atTop (𝓝 1) := by
  obtain ⟨t, ht, hK⟩ := exists_lintegral_exp_nodeCount_ne_top_of_criticalHeight_eq_zero hQ hR hk
  refine ⟨2 / t, by positivity, ?_⟩
  set μ := (G.conditionedDerivPMF Q hQ R hR).toMeasure
  set M := ∫⁻ τ, ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ)) ∂μ with hM
  have htail : ∀ N : ℕ, 1 ≤ N →
      μ.real {τ | ⌊2 / t * Real.log N⌋₊ < DerivationLaw.nodeCount τ} ≤
        M.toReal * (N ^ 2 : ℝ)⁻¹ := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hy : 0 ≤ 2 / t * Real.log N :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN))
    have hsub : {τ : G.Derivation R | ⌊2 / t * Real.log N⌋₊ < DerivationLaw.nodeCount τ} ⊆
        {τ | ENNReal.ofReal ((N : ℝ) ^ 2) ≤
          ENNReal.ofReal (Real.exp (t * DerivationLaw.nodeCount τ))} := fun τ hτ => by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (Nat.floor_lt hy).1 hτ
      have h2 : 2 * Real.log N ≤ t * DerivationLaw.nodeCount τ := by
        have := mul_lt_mul_of_pos_left h1 ht
        rw [← mul_assoc, mul_div_cancel₀ _ ht.ne'] at this
        exact this.le
      calc (N : ℝ) ^ 2 = Real.exp (2 * Real.log N) := by
            rw [two_mul, Real.exp_add, Real.exp_log hN0, sq]
        _ ≤ _ := Real.exp_le_exp.2 h2
    have h3 := (measure_mono hsub).trans (meas_ge_le_lintegral_div (μ := μ)
      Measurable.of_discrete.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne'
        ENNReal.ofReal_ne_top)
    refine (ENNReal.toReal_mono (ENNReal.div_ne_top hK
      (ENNReal.ofReal_pos.2 (by positivity)).ne') h3).trans (le_of_eq ?_)
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), div_eq_mul_inv]
  have hlow : ∀ᶠ N : ℕ in atTop, 1 - M.toReal * (N : ℝ)⁻¹ ≤
      (Measure.pi fun _ : Fin N => μ).real
        {ω | (sampleMax DerivationLaw.nodeCount N ω : ℝ) ≤ 2 / t * Real.log N} := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [measureReal_sampleMax_le μ _
      (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN)))]
    set p := μ.real {τ | ⌊2 / t * Real.log N⌋₊ < DerivationLaw.nodeCount τ}
    have hp1 : p ≤ 1 := measureReal_le_one
    have h1 := one_add_mul_le_pow (a := -p) (by linarith) N
    have h2 := mul_le_mul_of_nonneg_left (htail N hN) hN0.le
    have h3 : (N : ℝ) * (M.toReal * (N ^ 2 : ℝ)⁻¹) = M.toReal * (N : ℝ)⁻¹ := by field_simp
    rw [sub_eq_add_neg 1 p]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds hlow
    (Eventually.of_forall fun N => measureReal_le_one)
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul M.toReal |>.const_sub 1

end Zero

end PricedGrammars.Skeleton

end
