/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.SingularityAnalysis.CauchyProduct
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
import Mathlib.Analysis.InnerProductSpace.Convex
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSizeLaw

/-!
# Periodic tree functions: the circle bound and the residue series

Power-series facts for a tree function whose coefficients live on one residue class modulo `d`:
the strict circle bound `‖y_R(z)‖ < τ_R` wherever two exponents of positive coefficient meet
different phases `z^m ≠ z^{m'}` (the aperiodic Daffodil lemma needs two consecutive exponents; this
is its periodic form), the rotation identity `y(ζ z) = ζ^r y(z)` for `ζ^d = 1`, and the residue
series `g(w) = ∑ₘ a_{r+dm} wᵐ`, with `y(z) = z^r g(z^d)`.

## Main results

* `MonotonePolySystem.norm_treeFunction_lt_of_ne` — the periodic strict circle bound at `ρ = 1`.
* `MonotonePolySystem.exists_local_extension_treeFunction_of_lt` — at a fixed point `ρ 𝔉(τ) = τ`,
  `ρ > 0`, `τ > 0`, with `ρ 𝔉′(τ)` irreducible of spectral radius at most one and a nonlinear
  monomial, continuation across a circle point `‖z₀‖ = ρ` where the strict bound holds.
* `Complex.tsum_mul_pow_eq_pow_mul_residueSeries`, `Complex.tsum_mul_pow_rotate` — the
  residue-series identity and the rotation identity.
* `Complex.hasFPowerSeriesOnBall_residueSeries`, `Complex.seriesCoeff_residueSeries` — the residue
  series is analytic on the unit disc with coefficients `a_{r+dm}`.
* `Complex.isEquivalent_residue_of_deltaDomain` — the one-point square-root transfer for the residue
  series turns a Δ-domain expansion into the asymptotic along the class.

## Modeling decisions

* The residue-series and rotation identities are stated for a real coefficient sequence `a` with
  `a n ≠ 0 → n % d = r`, the analyticity, coefficient and transfer results for a nonnegative
  summable `a`; the circle bound and the continuation are stated for the tree function of a monotone
  polynomial system; no grammar enters this module.
* The circle bound is at radius one, where the supersolution `τ` is arbitrary.

## Scope

* Nothing is proved about analytic continuation of `g` to a Δ-domain; that is the hypothesis of
  `Complex.isEquivalent_residue_of_deltaDomain`.
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix
open scoped Topology

noncomputable section

namespace Complex

/-- The strict triangle inequality for two positive multiples of distinct unit numbers. -/
theorem norm_ofReal_mul_add_lt {a b : ℝ} {x y : ℂ} (ha : 0 < a) (hb : 0 < b) (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) (hxy : x ≠ y) : ‖(a : ℂ) * x + b * y‖ < a + b := by
  have h : ¬ SameRay ℝ ((a : ℂ) * x) ((b : ℂ) * y) := by
    intro hs
    have h1 : SameRay ℝ x ((a : ℝ) • x) := SameRay.sameRay_pos_smul_right x ha
    have h2 : SameRay ℝ ((b : ℝ) • y) y := SameRay.sameRay_pos_smul_left y hb
    have hs' : SameRay ℝ ((a : ℝ) • x) ((b : ℝ) • y) := by
      simpa [Complex.real_smul] using hs
    have h3 : SameRay ℝ x ((b : ℝ) • y) :=
      h1.trans hs' (fun h0 => Or.inr (by
        have := smul_eq_zero.1 h0
        rcases this with h | h
        · exact absurd h ha.ne'
        · simp [h] at hx))
    have h4 : SameRay ℝ x y := h3.trans h2 (fun h0 => Or.inl (by
        have := smul_eq_zero.1 h0
        rcases this with h | h
        · exact absurd h hb.ne'
        · simp [h] at hy))
    exact hxy (SameRay.eq_of_norm_eq h4 (hx.trans hy.symm))
  have := norm_add_lt_of_not_sameRay h
  simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hx,
    hy] using this

/-- **Strict domination on the unit circle, periodic form.** A power series with nonnegative
coefficients, summable at `1`, with two positive coefficients `a m`, `a m'` at exponents on which
`z` has different phases, satisfies `‖∑ aₙ zⁿ‖ < ∑ aₙ` on `‖z‖ = 1`. -/
theorem norm_tsum_ofReal_mul_pow_lt_of_ne {a : ℕ → ℝ} {z : ℂ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) {m m' : ℕ} (hm : 0 < a m) (hm' : 0 < a m') (hne : z ^ m ≠ z ^ m')
    (hz : ‖z‖ = 1) : ‖∑' n, (a n : ℂ) * z ^ n‖ < ∑' n, a n := by
  have hnorm : ∀ n, ‖(a n : ℂ) * z ^ n‖ = a n := fun n => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha n), hz, one_pow, mul_one]
  have hf : Summable fun n => (a n : ℂ) * z ^ n :=
    Summable.of_norm (by simpa only [hnorm] using hs)
  have hmm : m ≠ m' := fun h => hne (by rw [h])
  rw [← hf.sum_add_tsum_compl (s := {m, m'}), ← hs.sum_add_tsum_compl (s := {m, m'})]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ?_ ?_)
  · rw [Finset.sum_pair hmm, Finset.sum_pair hmm]
    exact norm_ofReal_mul_add_lt hm hm' (by rw [norm_pow, hz, one_pow])
      (by rw [norm_pow, hz, one_pow]) hne
  · refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun n => hnorm n))
    exact (hs.subtype _).congr fun n => (hnorm n).symm

end Complex

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} {τ : V → ℝ}

/-- **The multitype Daffodil lemma, periodic form (radius one).** At a nonnegative `τ` with
`𝔉(τ) ≤ τ`, at a point `‖z‖ = 1` where every coordinate of the tree function has two positive
coefficients on exponents of different phase `z^m ≠ z^{m'}`, `‖y_R(z)‖ < τ_R`. -/
theorem norm_treeFunction_lt_of_ne (hτ : ∀ S, 0 ≤ τ S) (hsup : ∀ R, F.evalReal τ R ≤ τ R)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hper : ∀ R, ∃ m m', 0 < F.treeCoeff R m ∧ 0 < F.treeCoeff R m' ∧ z ^ m ≠ z ^ m') (R : V) :
    ‖F.treeFunction z R‖ < τ R := by
  obtain ⟨m, m', hm, hm', hne⟩ := hper R
  have hsup' : ∀ R, 1 * F.evalReal τ R ≤ τ R := fun R => (one_mul _).trans_le (hsup R)
  have hs := summable_treeCoeff_mul_pow zero_le_one hτ hsup' R
  simp only [one_pow, mul_one] at hs
  have h := Complex.norm_tsum_ofReal_mul_pow_lt_of_ne (F.treeCoeff_nonneg R) hs hm hm' hne hz
  have h2 := tsum_treeCoeff_mul_pow_le zero_le_one hτ hsup' R
  simp only [one_pow, mul_one] at h2
  exact h.trans_le h2

variable [DecidableEq V]

/-- **Continuation across the circle, from the strict bound.** If `‖y_R(z₀)‖ < τ_R` at a circle
point `‖z₀‖ = ρ`, the tree function continues analytically to a ball about `z₀`. Here `ρ > 0`, `τ`
is strictly positive with `ρ F(τ) = τ`, and `ρ • F.jacobian τ` is irreducible with spectral radius
at most one. Some term of `F` with positive coefficient has degree at least two. -/
theorem exists_local_extension_treeFunction_of_lt {ρ : ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible)
    (hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = ρ) (hlt : ∀ R, ‖F.treeFunction z₀ R‖ < τ R) :
    ∃ r > 0, ∃ g : ℂ → V → ℂ, AnalyticOnNhd ℂ g (Metric.ball z₀ r) ∧
      Set.EqOn F.treeFunction g (Metric.ball z₀ r ∩ Metric.ball 0 ρ) := by
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsol : ∀ z, ‖z‖ ≤ ρ → F.treeFunction z = z • F.evalComplex (F.treeFunction z) :=
    fun z hz => (treeFunction_eq_smul_evalComplex hρ.le hτ0 hsup hz).1
  obtain ⟨ψ, hψa, -, -, hψuniq⟩ := exists_analyticAt_eq_smul_evalComplex_of_norm_lt hρ hirr hrad
    hnl hz₀.le hlt (hsol z₀ hz₀.le)
  have hcont : ContinuousWithinAt F.treeFunction (closedBall 0 ρ) z₀ :=
    continuousOn_treeFunction hρ.le hτ0 hsup z₀ (mem_closedBall_zero_iff.2 hz₀.le)
  have htend : Tendsto (fun z => (z, F.treeFunction z)) (𝓝[closedBall 0 ρ] z₀)
      (𝓝 (z₀, F.treeFunction z₀)) :=
    continuousWithinAt_id.prodMk hcont
  have h1 : ∀ᶠ z in 𝓝[closedBall 0 ρ] z₀, ψ z = F.treeFunction z := by
    filter_upwards [htend.eventually hψuniq, self_mem_nhdsWithin] with z hz hzB
    exact hz (hsol z (mem_closedBall_zero_iff.1 hzB))
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hψa.eventually_analyticAt)
  exact ⟨r, hr, ψ, fun z hz => (hball z hz).2,
    fun z hz => ((hball z hz.1).1 (ball_subset_closedBall hz.2)).symm⟩

end MonotonePolySystem

namespace Complex

/-- The residue series `g(w) = ∑ₘ a_{r+dm} wᵐ` of a coefficient sequence along `r + dℤ`. JUNK VALUE:
`0` at a `w` where the series is not summable. -/
def residueSeries (a : ℕ → ℝ) (d r : ℕ) (w : ℂ) : ℂ :=
  ∑' m : ℕ, (a (r + d * m) : ℂ) * w ^ m

/-- For `0 < d` the map `m ↦ r + d m` on the natural numbers is injective. -/
theorem _root_.Nat.injective_add_mul {d : ℕ} (r : ℕ) (hd : 0 < d) :
    Function.Injective (fun m : ℕ => r + d * m) := fun m m' h => by
  have h' : d * m = d * m' := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd h'

/-- **The residue-series identity.** If `a n ≠ 0` only on the class `n % d = r` (`0 < d`), then
`∑ aₙ zⁿ = z^r g(z^d)`, with `g` the residue series of `a`. -/
theorem tsum_mul_pow_eq_pow_mul_residueSeries {a : ℕ → ℝ} {d r : ℕ} (hd : 0 < d)
    (ha : ∀ n, a n ≠ 0 → n % d = r) (z : ℂ) :
    ∑' n, (a n : ℂ) * z ^ n = z ^ r * residueSeries a d r (z ^ d) := by
  unfold residueSeries
  rw [← tsum_mul_left, ← (Nat.injective_add_mul r hd).tsum_eq (f := fun n => (a n : ℂ) * z ^ n)]
  · refine tsum_congr fun m => ?_
    rw [pow_add, pow_mul]
    ring
  · intro n hn
    have han : a n ≠ 0 := fun h0 => hn (by simp [h0])
    refine ⟨n / d, ?_⟩
    have := Nat.mod_add_div n d
    rw [ha n han] at this
    simpa using this

/-- **The rotation identity.** For `ζ^d = 1`, `y(ζ z) = ζ^r y(z)` for a series `y(z) = ∑ aₙ zⁿ`
supported on the class `n % d = r`. -/
theorem tsum_mul_pow_rotate {a : ℕ → ℝ} {d r : ℕ}
    (ha : ∀ n, a n ≠ 0 → n % d = r) {ζ : ℂ} (hζ : ζ ^ d = 1) (z : ℂ) :
    ∑' n, (a n : ℂ) * (ζ * z) ^ n = ζ ^ r * ∑' n, (a n : ℂ) * z ^ n := by
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h0 : a n = 0
  · simp [h0]
  · have hn := Nat.mod_add_div n d
    rw [ha n h0] at hn
    have : ζ ^ n = ζ ^ r := by
      rw [← hn, pow_add, pow_mul, hζ, one_pow, mul_one]
    rw [mul_pow, this]
    ring

/-- The residue series is a power series on the unit disc, with coefficients `a_{r+dm}`. Here `a` is
nonnegative and summable, and `0 < d`. -/
theorem hasFPowerSeriesOnBall_residueSeries {a : ℕ → ℝ} {d : ℕ} (r : ℕ) (hd : 0 < d)
    (ha0 : ∀ n, 0 ≤ a n) (hs : Summable a) :
    HasFPowerSeriesOnBall (residueSeries a d r)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (a (r + d * m) : ℂ)) 0
      (ENNReal.ofReal 1) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    simp only [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg (ha0 _), Real.coe_toNNReal _ zero_le_one, one_pow, mul_one]
    exact hs.comp_injective (Nat.injective_add_mul r hd)
  r_pos := by simp
  hasSum := fun {y} hy => by
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    refine (Summable.of_norm_bounded (hs.comp_injective (Nat.injective_add_mul r hd))
      (fun m => ?_)).hasSum
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha0 _)]
    exact mul_le_of_le_one_right (ha0 _) (pow_le_one₀ (norm_nonneg _) hy.le)

/-- **The coefficients of the residue series.** A function that agrees with the residue series on
the open unit disc has `m`-th coefficient `a_{r+dm}` at `0`. Here `a` is nonnegative and summable,
and `0 < d`. -/
theorem seriesCoeff_residueSeries {a : ℕ → ℝ} {d : ℕ} (r : ℕ) (hd : 0 < d)
    (ha0 : ∀ n, 0 ≤ a n) (hs : Summable a) {G : ℂ → ℂ}
    (hG : EqOn G (residueSeries a d r) (ball 0 1)) (m : ℕ) :
    seriesCoeff G 0 m = (a (r + d * m) : ℂ) := by
  have hps := (hasFPowerSeriesOnBall_residueSeries (a := a) r hd ha0 hs).hasFPowerSeriesAt
  rw [seriesCoeff_congr (Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz => hG hz) m,
    seriesCoeff_eq hps, FormalMultilinearSeries.coeff_ofScalars]

/-- **The one-point transfer for the residue series.** A Δ-domain extension of the residue series
with `G(w) = 1 - c √(1-w) + O(1-w)` at `w = 1`, `c > 0`, gives `a_{r+dm} ~ c / (2√π) · m^{-3/2}`.
Here `a` is nonnegative and summable, `0 < d`, and the Δ-domain has radius `R₂ > 1` and half-angle
`0 < θ < π/2`. -/
theorem isEquivalent_residue_of_deltaDomain {a : ℕ → ℝ} {d : ℕ} (r : ℕ) (hd : 0 < d)
    (ha0 : ∀ n, 0 ≤ a n) (hs : Summable a) {R₂ θ c : ℝ} (hR₂ : 1 < R₂) (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) (hc : 0 < c) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Complex.deltaDomain R₂ θ))
    (hGeq : EqOn G (residueSeries a d r) (ball 0 1))
    (hO : (fun w => G w - (1 - (c : ℂ) * Complex.sqrt (1 - w))) =O[𝓝[Complex.deltaDomain R₂ θ] 1]
      fun w => 1 - w) :
    IsEquivalent atTop (fun m : ℕ => a (r + d * m))
      (fun m : ℕ => c / (2 * Real.sqrt Real.pi) * (m : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have h := Complex.isEquivalent_seriesCoeff_of_isBigO_sqrt hR₂ hθ0 hθ
    (Complex.ofReal_ne_zero.2 hc.ne') hG hO
  set b : ℕ → ℝ := fun m => a (r + d * m) with hb
  set b' : ℕ → ℝ := fun m => c / (2 * Real.sqrt Real.pi) * (m : ℝ) ^ (-(3 / 2) : ℝ) with hb'
  have hC : IsEquivalent atTop (fun n => (b n : ℂ)) fun n => (b' n : ℂ) := by
    refine (h.congr_left (.of_forall fun n =>
      seriesCoeff_residueSeries r hd ha0 hs hGeq n)).congr_right (.of_forall fun n => ?_)
    simp only [hb']
    push_cast
    ring
  refine IsLittleO.isEquivalent ?_
  have h1 : (b - b') =O[atTop] ((fun n => (b n : ℂ)) - fun n => (b' n : ℂ)) :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp [← Complex.ofReal_sub])
  have h2 : (fun n => (b' n : ℂ)) =O[atTop] b' :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp)
  exact h1.trans_isLittleO (hC.isLittleO.trans_isBigO h2)

end Complex

namespace Real

/-- `(r + d m)^{-3/2} ~ d^{-3/2} m^{-3/2}`. -/
theorem isEquivalent_rpow_add_mul (r : ℕ) {d : ℕ} (hd : 0 < d) :
    IsEquivalent atTop (fun m : ℕ => (((r + d * m : ℕ) : ℝ)) ^ (-(3 / 2) : ℝ))
      (fun m : ℕ => (d : ℝ) ^ (-(3 / 2) : ℝ) * (m : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine isEquivalent_of_tendsto_one ?_
  have hlim : Tendsto (fun m : ℕ => (((r + d * m : ℕ) : ℝ)) / ((d : ℝ) * m)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (r : ℝ) / ((d : ℝ) * m)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop).const_mul_atTop hd')
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring
  have hpow : Tendsto (fun m : ℕ => ((((r + d * m : ℕ) : ℝ)) / ((d : ℝ) * m)) ^ (-(3 / 2) : ℝ))
      atTop (𝓝 1) := by
    have := (Real.continuousAt_rpow_const (1 : ℝ) (-(3 / 2) : ℝ) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at this
    exact this.comp hlim
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Pi.div_apply]
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hd'.le hm'.le]

/-- From `b_m ~ C m^{-3/2}` along `r + dm` to `b_m ~ d K (r + dm)^{-3/2}`, when
`d K d^{-3/2} = C`. -/
theorem isEquivalent_of_residue_const {b : ℕ → ℝ} (r : ℕ) {d : ℕ} (hd : 0 < d) {K C : ℝ}
    (hC : (d : ℝ) * K * (d : ℝ) ^ (-(3 / 2) : ℝ) = C)
    (hb : IsEquivalent atTop b (fun m : ℕ => C * (m : ℝ) ^ (-(3 / 2) : ℝ))) :
    IsEquivalent atTop b
      (fun m : ℕ => (d : ℝ) * (K * (((r + d * m : ℕ) : ℝ)) ^ (-(3 / 2) : ℝ))) := by
  have h := (IsEquivalent.refl (u := fun _ : ℕ => (d : ℝ) * K)).mul
    (isEquivalent_rpow_add_mul r hd)
  refine hb.trans ?_
  refine (h.symm).congr_left (.of_forall fun m => ?_) |>.congr_right (.of_forall fun m => ?_)
  · simp only [Pi.mul_apply]
    rw [← hC]
    ring
  · simp only [Pi.mul_apply]
    ring

end Real

end
