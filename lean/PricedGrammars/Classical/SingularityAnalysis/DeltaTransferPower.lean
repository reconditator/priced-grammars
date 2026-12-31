/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.SingularityAnalysis.StandardScale
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSizeLaw

/-!
# The transfer on a Δ-domain at any power below one

Let `G` be analytic on a Δ-domain at `1`, of radius above one and half-angle below `π / 2`, with
`G(w) = μ − c (1 − w)ᵃ + O(|1 − w|ᵇ)` as `w → 1` in it, where `0 < a < b ≤ 1` and `c ≠ 0`. Then
`[wⁿ] G ~ c · a / Γ(1 − a) · n^{−1−a}`. The proof differentiates: the derivative of the error term
is `O(|1 − w|^{b−1})` on a smaller Δ-domain.

## Main results

* `Complex.exists_norm_deriv_le_rpow_of_isBigO_deltaDomain` — the derivative of a function that is
  `O(|1 − z|ᵇ)` on a Δ-domain, `0 < b ≤ 1`.
* `Complex.isEquivalent_seriesCoeff_of_isBigO_rpow` — the transfer, for `0 < a < b ≤ 1`.

## Modeling decisions

* `(1 − w)ᵃ` is the principal power; on a Δ-domain of half-angle below `π / 2` the number `1 − w`
  lies in the slit plane.
* The bound on the error term is asked along `𝓝[deltaDomain R₂ θ] 1`, the form in which the gluing
  of local continuations gives it.

## Scope

* Powers `a ≥ 1`, and error exponents `b ≤ a`, are not covered.
* The statement is a first-order equivalence; no error term is stated.

## Tags

singularity analysis, transfer theorem, Δ-domain, Cauchy estimate, coefficient asymptotics
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped Topology

noncomputable section

namespace Complex

/-- A Δ-domain of radius `R₂' ≤ R₂` and half-angle `θ'`, with `0 < θ ≤ θ' < π`, lies in the Δ-domain
of radius `R₂` and half-angle `θ`. -/
theorem deltaDomain_subset_deltaDomain {R₂ R₂' θ θ' : ℝ} (hR : R₂' ≤ R₂) (hθ0 : 0 < θ)
    (hθθ' : θ ≤ θ') (hθ' : θ' < Real.pi) : deltaDomain R₂' θ' ⊆ deltaDomain R₂ θ := by
  intro z hz
  obtain ⟨h1, h2⟩ := (mem_deltaDomain_iff (hθ0.trans_le hθθ') hθ').1 hz
  refine (mem_deltaDomain_iff hθ0 (hθθ'.trans_lt hθ')).2 ⟨h1.trans_le hR, h2.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le hθ'.le hθθ')
    (norm_nonneg _)

/-- On a Δ-domain of half-angle `θ` with `0 < θ < π / 2` the number `1 - z` lies in the slit plane.
-/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain {R₂ θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ < Real.pi / 2) {z : ℂ} (hz : z ∈ deltaDomain R₂ θ) : 1 - z ∈ slitPlane := by
  have h := deltaDomain_subset_slitDisc hθ0 hθ hz
  rw [mem_slitPlane_iff]
  by_contra! hcon
  refine h.2 ⟨?_, ?_⟩
  · simpa only [sub_im, one_im, zero_sub, neg_eq_zero] using hcon.2
  · have := hcon.1
    simp only [sub_re, one_re] at this
    linarith

/-- **Cauchy's estimate near `1`.** Let `0 < b`, `0 ≤ c`, `0 < θ < θ' < π / 2`, let `f` be analytic
on `deltaDomain R₂ θ` and `‖f w‖ ≤ c ‖1 - w‖ ^ b` on the part of it within `ε` of `1`. Let `z ≠ 1`
with `(z − 1).re < ‖z − 1‖ cos θ'`, `2 ‖z − 1‖ < ε` and `‖z‖ + ‖z − 1‖ < R₂`. Then `‖f′(z)‖` is at
most an explicit constant times `‖1 - z‖ ^ (b - 1)`. -/
theorem norm_deriv_le_rpow_of_mem_notch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {R₂ θ θ' b c ε : ℝ} (hb0 : 0 < b) (hc : 0 ≤ c) (hθ0 : 0 < θ) (hθθ' : θ < θ')
    (hθ' : θ' < Real.pi / 2) (hf : AnalyticOnNhd ℂ f (deltaDomain R₂ θ))
    (hbd : ∀ w ∈ ball 1 ε ∩ deltaDomain R₂ θ, ‖f w‖ ≤ c * ‖1 - w‖ ^ b) {z : ℂ} (hz1 : z ≠ 1)
    (hz : (z - 1).re < ‖z - 1‖ * Real.cos θ') (hzε : 2 * ‖z - 1‖ < ε)
    (hzR : ‖z‖ + ‖z - 1‖ < R₂) :
    ‖deriv f z‖ ≤ c * (1 + (Real.cos θ - Real.cos θ') / 2) ^ b
      / ((Real.cos θ - Real.cos θ') / 2) * ‖1 - z‖ ^ (b - 1) := by
  have hcθ' : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hcc : Real.cos θ' < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le hθ'.le hθθ'
  have hc1 := Real.cos_le_one θ
  set δ := (Real.cos θ - Real.cos θ') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hv : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
  have hr0 : 0 < δ * ‖z - 1‖ := mul_pos hδ0 hv
  have hsub : closedBall z (δ * ‖z - 1‖) ⊆ ball 1 ε ∩ deltaDomain R₂ θ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hw1 : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by simpa using norm_add_le (w - z) (z - 1)
    have hw2 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    refine ⟨?_, (mem_deltaDomain_iff hθ0 (by linarith)).2 ⟨by nlinarith, ?_⟩⟩
    · rw [mem_ball, dist_eq_norm]
      nlinarith
    · exact re_sub_one_lt_of_norm_sub_le (hcθ'.le.trans hcc.le) hcc hz hw
  have hsph : ∀ w ∈ sphere z (δ * ‖z - 1‖), ‖f w‖ ≤ c * ((1 + δ) * ‖z - 1‖) ^ b := by
    intro w hw
    refine (hbd w (hsub (sphere_subset_closedBall hw))).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [mem_sphere, dist_eq_norm] at hw
    have hw1 : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by simpa using norm_add_le (w - z) (z - 1)
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hb0.le
    rw [norm_sub_rev]
    linarith
  have hd := norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    (hf.differentiableOn.diffContOnCl_ball (hsub.trans inter_subset_right)) hsph
  refine hd.trans (le_of_eq ?_)
  rw [norm_sub_rev 1 z, Real.mul_rpow (by linarith) hv.le, Real.rpow_sub_one hv.ne']
  field_simp

/-- **The derivative on a smaller Δ-domain.** Let `0 < b ≤ 1`, `0 < θ` and let `f` be analytic on
`deltaDomain R₂ θ` with `f(z) = O(|1 − z|ᵇ)` as `z → 1` in it. For every `θ < θ' < π/2` and every
`R₂' < R₂` there is `K ≥ 0` with `|f′(z)| ≤ K |1 − z|^{b−1}` on `deltaDomain R₂' θ'`. -/
theorem exists_norm_deriv_le_rpow_of_isBigO_deltaDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {R₂ R₂' θ θ' b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hR : R₂' < R₂)
    (hθ0 : 0 < θ) (hθθ' : θ < θ') (hθ' : θ' < Real.pi / 2)
    (hf : AnalyticOnNhd ℂ f (deltaDomain R₂ θ))
    (hO : f =O[𝓝[deltaDomain R₂ θ] 1] fun z => ‖1 - z‖ ^ b) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ deltaDomain R₂' θ', ‖deriv f z‖ ≤ K * ‖1 - z‖ ^ (b - 1) := by
  have hπ := Real.pi_pos
  have hθπ : θ < Real.pi := by linarith
  have hθ'0 : 0 < θ' := hθ0.trans hθθ'
  have hθ'π : θ' < Real.pi := by linarith
  have hcc : Real.cos θ' < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le hθ'.le hθθ'
  obtain ⟨c, hc, hcw⟩ := hO.exists_pos
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hcw.bound
  have hbd : ∀ w ∈ ball 1 ε ∩ deltaDomain R₂ θ, ‖f w‖ ≤ c * ‖1 - w‖ ^ b := by
    intro w hw
    have h := hεsub hw
    simp only [mem_ofPred_eq] at h
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h
  set η := min (ε / 2) (R₂ - R₂') with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηR : η ≤ R₂ - R₂' := min_le_right _ _
  -- the part of the closed narrower domain at distance `≥ η` from `1` is compact in the wider one
  set K := closedBall (0 : ℂ) R₂' ∩ {z | (z - 1).re ≤ ‖z - 1‖ * Real.cos θ'} ∩
    {z | η ≤ ‖z - 1‖} with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop))).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hKD : K ⊆ deltaDomain R₂ θ := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    rw [mem_closedBall_zero_iff] at hz1
    simp only [mem_ofPred_eq] at hz2 hz3
    exact (mem_deltaDomain_iff hθ0 hθπ).2
      ⟨by linarith, hz2.trans_lt (mul_lt_mul_of_pos_left hcc (by linarith))⟩
  obtain ⟨CK, hCK⟩ := hKc.exists_bound_of_continuousOn
    ((hf.deriv_of_isOpen (isOpen_deltaDomain hθ0 hθπ)).continuousOn.mono hKD)
  have hK1 : 0 ≤ c * (1 + (Real.cos θ - Real.cos θ') / 2) ^ b
      / ((Real.cos θ - Real.cos θ') / 2) :=
    div_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) (by linarith)
  refine ⟨max (c * (1 + (Real.cos θ - Real.cos θ') / 2) ^ b / ((Real.cos θ - Real.cos θ') / 2))
    (CK * (1 + R₂') ^ (1 - b)), hK1.trans (le_max_left _ _), fun z hz => ?_⟩
  obtain ⟨hzR, hzθ⟩ := (mem_deltaDomain_iff hθ'0 hθ'π).1 hz
  have hv : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz.2.1))
  have hp : 0 ≤ ‖1 - z‖ ^ (b - 1) := Real.rpow_nonneg hv.le _
  rcases lt_or_ge ‖z - 1‖ η with hnear | hfar
  · exact (norm_deriv_le_rpow_of_mem_notch hb0 hc.le hθ0 hθθ' hθ' hf hbd hz.2.1 hzθ
      (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · have hCz := hCK z ⟨⟨mem_closedBall_zero_iff.2 hzR.le, hzθ.le⟩, hfar⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
    have h1 : ‖1 - z‖ ≤ 1 + R₂' := (norm_sub_le _ _).trans (by simpa using hzR.le)
    have h2 : 1 ≤ (1 + R₂') ^ (1 - b) * ‖1 - z‖ ^ (b - 1) := by
      rw [← neg_sub 1 b, Real.rpow_neg hv.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hv _)]
      exact Real.rpow_le_rpow hv.le h1 (by linarith)
    rw [mul_assoc]
    exact hCz.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hCz) h2)

/-- **The coefficients of a function of moderate growth.** If `f` is differentiable on
`deltaDomain R₂ θ`, `1 < R₂`, `0 < θ < π/2`, and `‖f z‖ ≤ C ‖1 - z‖ ^ (-α)` there with
`0 ≤ α`, then `[zⁿ] f = O(n ^ (α - 1))`. -/
theorem isBigO_seriesCoeff_of_deltaDomain {f : ℂ → ℂ} {R₂ θ C α : ℝ} (hR₂ : 1 < R₂)
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hα : 0 ≤ α)
    (hf : DifferentiableOn ℂ f (deltaDomain R₂ θ))
    (hbd : ∀ z ∈ deltaDomain R₂ θ, ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    (fun n : ℕ => seriesCoeff f 0 n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < (1 + R₂) / 2 - 1 by linarith)
  refine IsBigO.of_bound (deltaTransferConst C α ((θ + Real.pi / 2) / 2) ((1 + R₂) / 2)) ?_
  filter_upwards [eventually_ge_atTop (N + 3)] with n hn
  have hnN : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact norm_seriesCoeff_le_of_deltaDomain (by linarith) (by linarith) hα (by omega) hθ0
    (by linarith) (by linarith) (by linarith) hf hbd

/-- A larger power of `n` beats a smaller one: `n ^ p = o(n ^ q)` along `ℕ` for `p < q`. -/
theorem _root_.Asymptotics.isLittleO_natCast_rpow_rpow {p q : ℝ} (hpq : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] fun n : ℕ => (n : ℝ) ^ q := by
  refine (isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn h
    exact absurd h (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  · refine ((tendsto_rpow_neg_atTop (sub_pos.2 hpq)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Function.comp_apply, neg_sub, Real.rpow_sub (by exact_mod_cast hn)]

/-- **Coefficients of a main term plus a smaller part.** If `H` is analytic at `0`,
`K ≠ 0`, `a < 1`, `a < b` and `[zⁿ] (H - K (1 - z) ^ (-(1 - a))) = O(n ^ (-b))`, then
`[zⁿ] H ~ K / Γ(1 - a) · n ^ (-a)`. -/
theorem isEquivalent_seriesCoeff_of_sub_standardFn {H : ℂ → ℂ} {K : ℂ} {a b : ℝ} (ha1 : a < 1)
    (hab : a < b) (hK : K ≠ 0) (hH : AnalyticAt ℂ H 0)
    (hO : (fun n : ℕ => seriesCoeff (fun z => H z - K * standardFn ((1 - a : ℝ) : ℂ) z) 0 n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-b)) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff H 0 n)
      (fun n : ℕ => K / (Real.Gamma (1 - a) : ℂ) * (((n : ℝ) ^ (-a) : ℝ) : ℂ)) := by
  have hΓ : (Real.Gamma (1 - a) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha : ∀ m : ℕ, 1 - a ≠ -(m : ℝ) := fun m h => by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  set S : ℂ → ℂ := standardFn ((1 - a : ℝ) : ℂ) with hS
  have hSa : AnalyticAt ℂ S 0 := analyticAt_standardFn _
  have hcS : AnalyticAt ℂ (fun z => K * S z) 0 := analyticAt_const.mul hSa
  have hSeq : IsEquivalent atTop (fun n : ℕ => K * seriesCoeff S 0 n)
      (fun n : ℕ => K / (Real.Gamma (1 - a) : ℂ) * (((n : ℝ) ^ (-a) : ℝ) : ℂ)) := by
    refine ((IsEquivalent.refl (u := fun _ : ℕ => K)).mul
      (seriesCoeff_standardFn_isEquivalent ha)).congr_right (.of_forall fun n => ?_)
    simp only [Pi.mul_apply]
    rw [show 1 - a - 1 = -a by ring]
    push_cast
    ring
  have hcast : (fun n : ℕ => (n : ℝ) ^ (-a)) =O[atTop]
      fun n : ℕ => K / (Real.Gamma (1 - a) : ℂ) * (((n : ℝ) ^ (-a) : ℝ) : ℂ) := by
    refine IsBigO.trans ?_ (isBigO_self_const_mul (div_ne_zero hK hΓ) _ _)
    exact IsBigO.of_bound 1 (.of_forall fun n => by simp)
  have hGo := hO.trans_isLittleO
    ((isLittleO_natCast_rpow_rpow (neg_lt_neg hab)).trans_isBigO hcast)
  refine (hSeq.add_isLittleO hGo).congr_left (.of_forall fun n => ?_)
  have hHS : AnalyticAt ℂ (fun z => H z - K * S z) 0 := hH.sub hcS
  have hfun : H = fun z => (H z - K * S z) + K * S z := by
    funext z
    ring
  have hadd : seriesCoeff H 0 n
      = seriesCoeff (fun z => H z - K * S z) 0 n + K * seriesCoeff S 0 n := by
    conv_lhs => rw [hfun]
    rw [seriesCoeff_add hHS hcS, seriesCoeff_const_mul hSa]
  simp only [Pi.add_apply]
  rw [hadd, add_comm]

/-- **The transfer at any power below one.** Let `1 < R₂`, `0 < θ < π/2`, `0 < a < b ≤ 1` and
`c ≠ 0`. If `G` is analytic on `deltaDomain R₂ θ` and `G(w) = μ − c (1 − w)ᵃ + O(|1 − w|ᵇ)` as
`w → 1` in it, then `[wⁿ] G ~ c · a / Γ(1 − a) · n^{−(1+a)}`. -/
theorem isEquivalent_seriesCoeff_of_isBigO_rpow {G : ℂ → ℂ} {R₂ θ a b : ℝ} {μ c : ℂ}
    (hR₂ : 1 < R₂) (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hc : c ≠ 0) (hG : AnalyticOnNhd ℂ G (deltaDomain R₂ θ))
    (hO : (fun w => G w - (μ - c * (1 - w) ^ (a : ℂ))) =O[𝓝[deltaDomain R₂ θ] 1]
      fun w => ‖1 - w‖ ^ b) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff G 0 n)
      (fun n : ℕ => c * ((a / Real.Gamma (1 - a) * (n : ℝ) ^ (-(1 + a)) : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  have hDo : IsOpen (deltaDomain R₂ θ) := isOpen_deltaDomain hθ0 (by linarith)
  have h0D : (0 : ℂ) ∈ deltaDomain R₂ θ :=
    ball_subset_deltaDomain hR₂.le hθ (mem_ball_self one_pos)
  have hpow : ∀ z ∈ deltaDomain R₂ θ, HasDerivAt (fun z : ℂ => (1 - z) ^ (a : ℂ))
      ((a : ℂ) * (1 - z) ^ ((a : ℂ) - 1) * (-1)) z := fun z hz =>
    ((hasDerivAt_id z).const_sub 1).cpow_const (one_sub_mem_slitPlane_of_mem_deltaDomain hθ0 hθ hz)
  set E : ℂ → ℂ := fun w => G w - (μ - c * (1 - w) ^ (a : ℂ)) with hE
  have hEa : AnalyticOnNhd ℂ E (deltaDomain R₂ θ) := fun z hz =>
    (hG z hz).sub (analyticAt_const.sub (analyticAt_const.mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (one_sub_mem_slitPlane_of_mem_deltaDomain hθ0 hθ hz))))
  obtain ⟨K, hK0, hK⟩ := exists_norm_deriv_le_rpow_of_isBigO_deltaDomain (R₂' := (1 + R₂) / 2)
    (θ' := (θ + Real.pi / 2) / 2) (ha.trans hab) hb (by linarith) hθ0 (by linarith)
    (by linarith) hEa hO
  have hDD : deltaDomain ((1 + R₂) / 2) ((θ + Real.pi / 2) / 2) ⊆ deltaDomain R₂ θ :=
    deltaDomain_subset_deltaDomain (by linarith) hθ0 (by linarith) (by linarith)
  -- the derivative of the error term is `G′ - c a (1 - z) ^ (a - 1)`
  have hEq : EqOn (fun z => deriv G z - c * a * standardFn ((1 - a : ℝ) : ℂ) z) (deriv E)
      (deltaDomain R₂ θ) := by
    intro z hz
    have hd : HasDerivAt E
        (deriv G z - (0 - c * ((a : ℂ) * (1 - z) ^ ((a : ℂ) - 1) * (-1)))) z :=
      (hG z hz).differentiableAt.hasDerivAt.sub ((hasDerivAt_const z μ).sub
        ((hpow z hz).const_mul c))
    rw [hd.deriv]
    simp only [standardFn]
    rw [show -((1 - a : ℝ) : ℂ) = (a : ℂ) - 1 by push_cast; ring]
    ring
  have hOn := isBigO_seriesCoeff_of_deltaDomain (α := 1 - b) (by linarith) (by linarith)
    (by linarith) (by linarith)
    (((hEa.deriv_of_isOpen hDo).differentiableOn.mono hDD).congr fun z hz => hEq (hDD hz))
    (fun z hz => by rw [hEq (hDD hz), neg_sub]; exact hK z hz)
  rw [show 1 - b - 1 = -b by ring] at hOn
  refine (isEquivalent_seriesCoeff_of_deriv (hG 0 h0D)
    (isEquivalent_seriesCoeff_of_sub_standardFn (hab.trans_le hb) hab
      (mul_ne_zero hc (ofReal_ne_zero.2 ha.ne')) (hG.deriv_of_isOpen hDo 0 h0D)
      hOn)).congr_right (.of_forall fun n => ?_)
  push_cast
  ring

end Complex
