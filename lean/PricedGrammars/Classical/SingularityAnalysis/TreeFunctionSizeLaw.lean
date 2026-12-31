/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.RCLike.Sqrt
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.SingularityAnalysis.TreeFunction
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.SqrtDeriv
import PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral
import PricedGrammars.Classical.SingularityAnalysis.StandardScale
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot

/-!
# The size law of a simple variety of trees

Let `Φ` be a real polynomial with nonnegative coefficients, `Φ(0) = φ₀ > 0`, aperiodic
(`Φ.support.gcd id = 1`), let `τ > 0` solve the characteristic equation `Φ(τ) = τ Φ′(τ)` and
let `ρ Φ(τ) = τ`. The coefficients `yₙ = Polynomial.treeCoeff Φ n` of the tree function
`y = z Φ(y)` satisfy

  `yₙ ~ c / (2√π) · n^{−3/2} · ρ^{−n}`,   `c = √(2 Φ(τ)/Φ″(τ))`

(Meir and Moon; Otter for binary trees). The constant agrees with the textbook form
`√(Φ(τ) / (2π Φ″(τ)))`, since `√(2A/B) / (2√π) = √(A/(2πB))`.

The input is the singular expansion of
`PricedGrammars/Classical/SingularityAnalysis/TreeFunctionSquareRoot.lean`: `z ↦ y(ρ z)` extends to
`F` analytic on a
Δ-domain with `F(z) = τ − c √(1 − z) + O(1 − z)` at `1`. The Δ-domain transfer theorems of
`PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral` take a bound
`‖f‖ ≤ C ‖1 − z‖^{−α}` with `α ≥ 0` on a whole Δ-domain, which the `O(1 − z)` remainder does not
meet; the route differentiates instead. The remainder `R = F − (τ − c √(1 − z))` is `O(1 − z)`, so
Cauchy's estimate on discs of radius proportional to `‖z − 1‖` bounds `R′` near `1` on a narrower
Δ-domain, and compactness bounds it away from `1`. Thus `F′ = (c/2)(1 − z)^{−1/2} + G` with `G`
bounded on a Δ-domain; the transfer at `α = 0` gives `[zⁿ] G = O(n⁻¹)`, the standard scale gives
`[zⁿ] (1 − z)^{−1/2} ~ n^{−1/2}/√π`, and `[zⁿ] F = [zⁿ⁻¹] F′ / n`.

## Main results

* `Polynomial.isEquivalent_treeCoeff` — **the size law**: under the standing hypotheses
  (nonnegative coefficients, `φ₀ > 0`, aperiodicity, `τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`),
  `yₙ ~ c / (2√π) · n^{−3/2} · ρ⁻¹ ^ n` along `atTop`, over `ℝ`.
* `Polynomial.isEquivalent_treeCoeff_mul_pow` — the same for the rescaled coefficients:
  `yₙ ρⁿ ~ c / (2√π) · n^{−3/2}`.
* `Complex.isEquivalent_seriesCoeff_of_isBigO_sqrt` — **the square-root transfer on a
  Δ-domain**: if `F` is analytic on `deltaDomain R₂ θ` (`R₂ > 1`, `0 < θ < π/2`) and
  `F(z) = a − c √(1 − z) + O(1 − z)` as `z → 1` in it, with `c ≠ 0`, then
  `[zⁿ] F ~ c n^{−3/2} / (2√π)`.
* `Complex.isEquivalent_seriesCoeff_of_deriv` — from the derivative back to the function: if `F`
  is analytic at `0` and `[zⁿ] F′ ~ K n^(−a)`, then `[zⁿ] F ~ K n^(−(1 + a))`.
* `Complex.exists_norm_deriv_le_of_isBigO_deltaDomain` — if `f` is analytic on `deltaDomain R₂ θ`
  with `θ > 0` and `f(z) = O(1 − z)` as `z → 1` in it, then `f′` is bounded on `deltaDomain R₂′ θ′`
  for every `R₂′ < R₂` and `θ < θ′ < π/2`.
* `Complex.re_sub_one_lt_of_norm_sub_le` — the geometry: a disc about `z` of radius
  `(cos θ − cos θ′)/2 · ‖z − 1‖` around a point of the notch condition at half-angle `θ′` lies
  wholly where the notch condition at half-angle `θ` holds (for `0 ≤ cos θ`, `cos θ′ < cos θ`).
* `seriesCoeff_deriv` — the Taylor coefficients of a derivative:
  `[(z − x)ⁿ] f′ = (n + 1) • [(z − x)ⁿ⁺¹] f` for `f` analytic at `x`, values in a complete space.

## Modeling decisions

* `Φ`, `τ`, `ρ` and the hypotheses are those of
  `PricedGrammars/Classical/SingularityAnalysis/TreeFunctionCircle.lean`
  and
  `PricedGrammars/Classical/SingularityAnalysis/TreeFunctionSquareRoot.lean`: `τ` and `ρ` are
  hypotheses with their
  defining equations (existence and uniqueness of `τ` are proved there).
* Asymptotic equivalence is Mathlib's `Asymptotics.IsEquivalent` along `atTop` on `ℕ`, with real
  sequences; `n ^ (−3/2)` is the real power `Real.rpow` (at `n = 0` it is `0`, which an
  asymptotic statement does not see), and `ρ^{−n}` is written `ρ⁻¹ ^ n`.
* The square-root transfer is stated for any analytic `F` on a Δ-domain with an `O(1 − z)`
  remainder along `𝓝[deltaDomain R₂ θ] 1`, the form in which the singular expansion is proved;
  the principal square root is Mathlib's `Complex.sqrt`.
* The derivative bound takes the `O`-hypothesis on the whole wider Δ-domain's filter at `1` and
  returns a bound on the whole narrower Δ-domain, which is the hypothesis form of
  `Complex.norm_seriesCoeff_le_of_deltaDomain` at exponent `α = 0`.

## Scope

* Polynomial `Φ` only (as in the modules this one builds on); `Φ` analytic with radius of
  convergence beyond `τ` is not covered.
* Aperiodicity is assumed; periodic `Φ` is not covered.
* The statements are first-order equivalences; no error term is stated.
* The probability reading — the size of a critical Galton–Watson tree whose offspring law has
  generating function `Φ(τ s)/Φ(τ)` — is not derived here.

## References

* A. Meir, J. W. Moon, *On the altitude of nodes in random trees*, Canad. J. Math. 30 (1978).
* R. Otter, *The number of trees*, Ann. of Math. 49 (1948).
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.6 and §VII.3.

## Tags

tree function, simple variety of trees, singularity analysis, transfer theorem, Δ-domain,
Cauchy estimate, coefficient asymptotics
-/

@[expose] public section

open Asymptotics Filter Metric Set
open scoped Topology

noncomputable section

/-- **The coefficients of a derivative.** For `f` analytic at `x`, the `n`-th Taylor coefficient
of `f′` at `x` is `(n + 1)` times the `(n + 1)`-st Taylor coefficient of `f`. -/
theorem seriesCoeff_deriv {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (n : ℕ) :
    seriesCoeff (deriv f) x n = (n + 1) • seriesCoeff f x (n + 1) := by
  obtain ⟨p, r, hp⟩ := hf
  have h1 := (ContinuousLinearMap.apply 𝕜 E (1 : 𝕜)).comp_hasFPowerSeriesOnBall hp.fderiv
  have h2 : (⇑(ContinuousLinearMap.apply 𝕜 E (1 : 𝕜)) ∘ fderiv 𝕜 f) = deriv f := by
    funext z
    rfl
  rw [h2] at h1
  rw [seriesCoeff_eq h1.hasFPowerSeriesAt, seriesCoeff_eq hp.hasFPowerSeriesAt,
    ← FormalMultilinearSeries.derivSeries_coeff_one]
  rfl

namespace Complex

/-- **A disc about a point of a narrower notch lies in a wider one.** Let `0 ≤ cos θ` and
`cos θ′ < cos θ`. If `(z − 1).re < ‖z − 1‖ cos θ′`, then every `w` with
`‖w − z‖ ≤ δ ‖z − 1‖`, `δ = (cos θ − cos θ′)/2`, satisfies `(w − 1).re < ‖w − 1‖ cos θ`. -/
theorem re_sub_one_lt_of_norm_sub_le {θ θ' : ℝ} (hc : 0 ≤ Real.cos θ)
    (hcc : Real.cos θ' < Real.cos θ) {z w : ℂ} (hz : (z - 1).re < ‖z - 1‖ * Real.cos θ')
    (hw : ‖w - z‖ ≤ (Real.cos θ - Real.cos θ') / 2 * ‖z - 1‖) :
    (w - 1).re < ‖w - 1‖ * Real.cos θ := by
  have hc1 := Real.cos_le_one θ
  have hre : (w - 1).re ≤ (z - 1).re + ‖w - z‖ := by
    have := re_le_norm (w - z)
    have he : (w - 1).re = (z - 1).re + (w - z).re := by simp
    linarith
  have hn : ‖z - 1‖ - ‖w - z‖ ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le (z - 1) (z - w)
    rw [sub_sub_sub_cancel_left, norm_sub_rev z w] at this
    linarith
  have hv := norm_nonneg (z - 1)
  nlinarith [mul_le_mul_of_nonneg_right hn hc, mul_nonneg hv (sub_nonneg.2 hc1),
    mul_nonneg (mul_nonneg hv (sub_nonneg.2 hc1)) (sub_nonneg.2 hcc.le)]

/-- **A derivative bounded on a smaller Δ-domain.** Let `f` be analytic on `deltaDomain R₂ θ`,
`θ > 0`, with `f(z) = O(1 − z)` as `z → 1` in it. For every narrower half-angle `θ < θ′ < π/2` and
every radius `R₂′ < R₂`, the derivative `f′` is bounded on `deltaDomain R₂′ θ′`: near `1` by
Cauchy's estimate on a disc of radius proportional to `‖z − 1‖`, away from `1` by compactness. -/
theorem exists_norm_deriv_le_of_isBigO_deltaDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} {R₂ R₂' θ θ' : ℝ} (hR : R₂' < R₂) (hθ0 : 0 < θ)
    (hθθ' : θ < θ') (hθ' : θ' < Real.pi / 2) (hf : AnalyticOnNhd ℂ f (deltaDomain R₂ θ))
    (hO : f =O[𝓝[deltaDomain R₂ θ] 1] fun z => 1 - z) :
    ∃ C, ∀ z ∈ deltaDomain R₂' θ', ‖deriv f z‖ ≤ C := by
  have hπ := Real.pi_pos
  have hθπ : θ < Real.pi := by linarith
  have hθ'0 : 0 < θ' := hθ0.trans hθθ'
  have hθ'π : θ' < Real.pi := by linarith
  have hcθ' : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ'⟩
  have hcc : Real.cos θ' < Real.cos θ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le hθ'.le hθθ'
  have hc1 := Real.cos_le_one θ
  set δ := (Real.cos θ - Real.cos θ') / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set D := deltaDomain R₂ θ with hD
  have hDo : IsOpen D := isOpen_deltaDomain hθ0 hθπ
  obtain ⟨c, hc, hcw⟩ := hO.exists_pos
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.1 hcw.bound
  set η := min (ε / 2) (R₂ - R₂') with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηR : η ≤ R₂ - R₂' := min_le_right _ _
  -- the part of the closed narrower domain at distance `≥ η` from `1` is a compact subset of `D`
  set K := closedBall (0 : ℂ) R₂' ∩ {z | (z - 1).re ≤ ‖z - 1‖ * Real.cos θ'} ∩
    {z | η ≤ ‖z - 1‖} with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop))).inter_right
      (isClosed_le continuous_const (by fun_prop))
  have hKD : K ⊆ D := by
    rintro z ⟨⟨hz1, hz2⟩, hz3⟩
    rw [mem_closedBall_zero_iff] at hz1
    simp only [mem_ofPred_eq] at hz2 hz3
    refine (mem_deltaDomain_iff hθ0 hθπ).2 ⟨by linarith, ?_⟩
    have : ‖z - 1‖ * Real.cos θ' < ‖z - 1‖ * Real.cos θ :=
      mul_lt_mul_of_pos_left hcc (by linarith)
    linarith
  have hdf : AnalyticOnNhd ℂ (deriv f) D := hf.deriv_of_isOpen hDo
  obtain ⟨CK, hCK⟩ := hKc.exists_bound_of_continuousOn (hdf.continuousOn.mono hKD)
  refine ⟨max (c * (1 + δ) / δ) CK, fun z hz => ?_⟩
  obtain ⟨hzR, hzθ⟩ := (mem_deltaDomain_iff hθ'0 hθ'π).1 hz
  rcases lt_or_ge ‖z - 1‖ η with hnear | hfar
  · -- near `1`: Cauchy's estimate on the disc of radius `δ ‖z − 1‖` about `z`
    have hz1 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.1)
    set r := δ * ‖z - 1‖ with hr
    have hr0 : 0 < r := mul_pos hδ0 hz1
    have hsub : closedBall z r ⊆ D ∩ ball 1 ε := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hw1 : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by
        simpa using norm_add_le (w - z) (z - 1)
      refine ⟨(mem_deltaDomain_iff hθ0 hθπ).2 ⟨?_, ?_⟩, ?_⟩
      · have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
        nlinarith
      · exact re_sub_one_lt_of_norm_sub_le (hcθ'.le.trans hcc.le) hcc hzθ hw
      · rw [mem_ball, dist_eq_norm]
        nlinarith
    have hbd : ∀ w ∈ sphere z r, ‖f w‖ ≤ c * ((1 + δ) * ‖z - 1‖) := by
      intro w hw
      have hw' := hεsub ⟨(hsub (sphere_subset_closedBall hw)).2,
        (hsub (sphere_subset_closedBall hw)).1⟩
      simp only [mem_ofPred_eq] at hw'
      refine hw'.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
      rw [mem_sphere, dist_eq_norm] at hw
      rw [norm_sub_rev]
      have : ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by simpa using norm_add_le (w - z) (z - 1)
      nlinarith
    have hd := norm_deriv_le_of_forall_mem_sphere_norm_le hr0
      (hf.differentiableOn.diffContOnCl_ball (hsub.trans inter_subset_left)) hbd
    refine (hd.trans (le_of_eq ?_)).trans (le_max_left _ _)
    rw [hr]
    field_simp
  · -- away from `1`: compactness
    refine (hCK z ⟨⟨?_, hzθ.le⟩, hfar⟩).trans (le_max_right _ _)
    rw [mem_closedBall_zero_iff]
    exact hzR.le

/-- **From the derivative back to the function.** If `F` is analytic at `0` and
`[zⁿ] F′ ~ K n ^ (-a)`, then `[zⁿ] F ~ K n ^ (-(1 + a))`. -/
theorem isEquivalent_seriesCoeff_of_deriv {F : ℂ → ℂ} {K : ℂ} {a : ℝ} (hF : AnalyticAt ℂ F 0)
    (hA : IsEquivalent atTop (fun n : ℕ => seriesCoeff (deriv F) 0 n)
      (fun n : ℕ => K * (((n : ℝ) ^ (-a) : ℝ) : ℂ))) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff F 0 n)
      (fun n : ℕ => K * (((n : ℝ) ^ (-(1 + a)) : ℝ) : ℂ)) := by
  have hB := hA.comp_tendsto (tendsto_sub_atTop_nat 1)
  have e1 : IsEquivalent atTop (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) fun n : ℕ => (n : ℝ) := by
    refine IsLittleO.isEquivalent ?_
    refine ((isLittleO_const_id_atTop (-1 : ℝ)).comp_tendsto
      tendsto_natCast_atTop_atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Pi.sub_apply, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hreal : IsEquivalent atTop (fun n : ℕ => ((n - 1 : ℕ) : ℝ) ^ (-a) * ((n : ℝ))⁻¹)
      fun n : ℕ => (n : ℝ) ^ (-(1 + a)) := by
    refine ((e1.rpow (fun n => Nat.cast_nonneg n) (r := -a)).mul
      (IsEquivalent.refl (u := fun n : ℕ => ((n : ℝ))⁻¹))).congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← Real.rpow_neg_one, ← Real.rpow_add hn']
    ring_nf
  have hfin : IsEquivalent atTop
      (fun n : ℕ => seriesCoeff (deriv F) 0 (n - 1) * ((n : ℂ))⁻¹)
      (fun n : ℕ => K * ((((n - 1 : ℕ) : ℝ) ^ (-a) * ((n : ℝ))⁻¹ : ℝ) : ℂ)) := by
    refine (hB.mul (IsEquivalent.refl (u := fun n : ℕ => ((n : ℂ))⁻¹))).congr_right
      (.of_forall fun n => ?_)
    simp only [Pi.mul_apply, Function.comp_apply]
    push_cast
    ring
  refine (hfin.trans ((IsEquivalent.refl (u := fun _ : ℕ => K)).mul hreal.ofReal)).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, seriesCoeff_deriv hF m, nsmul_eq_mul]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  push_cast at hm ⊢
  field_simp

/-- **The square-root transfer on a Δ-domain.** Let `F` be analytic on `deltaDomain R₂ θ`
(`R₂ > 1`, `0 < θ < π/2`) with `F(z) = a − c √(1 − z) + O(1 − z)` as `z → 1` in it, `c ≠ 0`.
Then `[zⁿ] F ~ c n^{−3/2} / (2√π)`, by differentiation: `F′ − (c/2)(1 − z)^{−1/2}` is bounded
on a smaller Δ-domain. -/
theorem isEquivalent_seriesCoeff_of_isBigO_sqrt {F : ℂ → ℂ} {R₂ θ : ℝ} {a c : ℂ}
    (hR₂ : 1 < R₂) (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) (hc : c ≠ 0)
    (hF : AnalyticOnNhd ℂ F (deltaDomain R₂ θ))
    (hO : (fun z => F z - (a - c * Complex.sqrt (1 - z))) =O[𝓝[deltaDomain R₂ θ] 1]
      fun z => 1 - z) :
    IsEquivalent atTop (fun n : ℕ => seriesCoeff F 0 n)
      (fun n : ℕ => c / (2 * Real.sqrt Real.pi) * (((n : ℝ) ^ (-(3 / 2) : ℝ) : ℝ) : ℂ)) := by
  have hπ := Real.pi_pos
  have hθπ : θ < Real.pi := by linarith
  set θ' := (θ + Real.pi / 2) / 2 with hθ'
  have hθθ' : θ < θ' := by rw [hθ']; linarith
  have hθ'2 : θ' < Real.pi / 2 := by rw [hθ']; linarith
  have hθ'0 : 0 < θ' := hθ0.trans hθθ'
  have hθ'π : θ' < Real.pi := by linarith
  set R₂' := (1 + R₂) / 2 with hR₂'
  have hR₂'1 : 1 < R₂' := by rw [hR₂']; linarith
  have hR₂'R₂ : R₂' < R₂ := by rw [hR₂']; linarith
  set D := deltaDomain R₂ θ with hD
  have hDo : IsOpen D := isOpen_deltaDomain hθ0 hθπ
  have h0D : (0 : ℂ) ∈ D := ball_subset_deltaDomain hR₂.le hθ (mem_ball_self one_pos)
  have hslit : ∀ z ∈ D, 1 - z ∈ slitPlane := by
    intro z hz
    have h := deltaDomain_subset_slitDisc hθ0 hθ hz
    rw [mem_slitPlane_iff]
    by_contra! hcon
    refine h.2 ⟨?_, ?_⟩
    · have := hcon.2
      simp only [sub_im, one_im, zero_sub, neg_eq_zero] at this
      exact this
    · have := hcon.1
      simp only [sub_re, one_re] at this
      linarith
  have hsq : ∀ z ∈ D, HasDerivAt (fun z => Complex.sqrt (1 - z))
      ((1 - z) ^ (-1 / 2 : ℂ) / 2 * (-1)) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    exact (hasDerivAt_sqrt (hslit z hz)).comp z h1
  -- the remainder `R = F − (a − c √(1 − z))` and the bound on its derivative
  set R : ℂ → ℂ := fun z => F z - (a - c * Complex.sqrt (1 - z)) with hRdef
  have hRa : AnalyticOnNhd ℂ R D := by
    intro z hz
    have hs : AnalyticAt ℂ (fun z => Complex.sqrt (1 - z)) z :=
      (analyticAt_sqrt (hslit z hz)).comp (analyticAt_const.sub analyticAt_id)
    exact (hF z hz).sub (analyticAt_const.sub (analyticAt_const.mul hs))
  obtain ⟨C, hC⟩ :=
    exists_norm_deriv_le_of_isBigO_deltaDomain hR₂'R₂ hθ0 hθθ' hθ'2 hRa hO
  -- `G = F′ − (c/2)(1 − z)^{−1/2}` is the derivative of the remainder
  set S : ℂ → ℂ := standardFn ((1 / 2 : ℝ) : ℂ) with hS
  set G : ℂ → ℂ := fun z => deriv F z - c / 2 * S z with hG
  have hGR : EqOn G (deriv R) D := by
    intro z hz
    have hd : HasDerivAt R (deriv F z - (0 - c * ((1 - z) ^ (-1 / 2 : ℂ) / 2 * (-1)))) z :=
      (hF z hz).differentiableAt.hasDerivAt.sub ((hasDerivAt_const z a).sub
        ((hsq z hz).const_mul c))
    rw [hd.deriv, hG, hS]
    simp only [standardFn]
    have he : (-1 / 2 : ℂ) = -((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he]
    ring
  have hDD : deltaDomain R₂' θ' ⊆ D := by
    intro z hz
    obtain ⟨h1, h2⟩ := (mem_deltaDomain_iff hθ'0 hθ'π).1 hz
    refine (mem_deltaDomain_iff hθ0 hθπ).2 ⟨by linarith, ?_⟩
    have hcc : Real.cos θ' < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le hθ'2.le hθθ'
    nlinarith [norm_nonneg (z - 1)]
  have hdR : AnalyticOnNhd ℂ (deriv R) D := hRa.deriv_of_isOpen hDo
  have hGd : DifferentiableOn ℂ G (deltaDomain R₂' θ') :=
    (hdR.differentiableOn.mono hDD).congr fun z hz => hGR (hDD hz)
  have hGb : ∀ z ∈ deltaDomain R₂' θ', ‖G z‖ ≤ C * ‖1 - z‖ ^ (-(0 : ℝ)) := by
    intro z hz
    rw [neg_zero, Real.rpow_zero, mul_one, hGR (hDD hz)]
    exact hC z hz
  -- the transfer: `[zⁿ] G = O(n⁻¹)`
  set Rr := (1 + R₂') / 2 with hRr
  have hRr1 : 1 < Rr := by rw [hRr]; linarith
  have hRrR : Rr < R₂' := by rw [hRr]; linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((hC 0 (ball_subset_deltaDomain hR₂'1.le hθ'2
    (mem_ball_self one_pos))))
  have hGO : (fun n : ℕ => seriesCoeff G 0 n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < Rr - 1 by linarith)
    refine IsBigO.of_bound (deltaTransferConst C 0 ((θ' + Real.pi / 2) / 2) Rr) ?_
    filter_upwards [eventually_ge_atTop (N + 3)] with n hn
    have hn3 : 3 ≤ n := by omega
    have hnN : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n))
    have h := norm_seriesCoeff_le_of_deltaDomain (f := G) (n := n) hRr1 hRrR le_rfl hn3
      hθ'0 (by linarith : θ' < (θ' + Real.pi / 2) / 2) (by linarith) (by linarith) hGd hGb
    rw [zero_sub] at h
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact h
  -- the singular part: `(c/2) [zⁿ] (1 − z)^{−1/2} ~ K n^{−1/2}`, `K = c/(2√π)`
  set K : ℂ := c / (2 * Real.sqrt Real.pi) with hK
  have hK0 : K ≠ 0 := div_ne_zero hc (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'))
  have ha : ∀ m : ℕ, (1 / 2 : ℝ) ≠ -(m : ℝ) := fun m h => by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hSeq : IsEquivalent atTop (fun n : ℕ => c / 2 * seriesCoeff S 0 n)
      (fun n : ℕ => K * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) := by
    refine ((IsEquivalent.refl (u := fun _ : ℕ => c / 2)).mul
      (seriesCoeff_standardFn_isEquivalent ha)).congr_right (.of_forall fun n => ?_)
    simp only [Pi.mul_apply]
    rw [Real.Gamma_one_half_eq, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, hK]
    push_cast
    ring
  -- the bounded part is negligible: `[zⁿ] G = o(n^{−1/2})`
  have hpow : (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn h
      exact absurd h (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
    · have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Function.comp_apply, ← Real.rpow_sub hn']
      norm_num
  have hcast : (fun n : ℕ => (n : ℝ) ^ (-(1 / 2) : ℝ)) =O[atTop]
      fun n : ℕ => K * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    refine IsBigO.trans ?_ (isBigO_self_const_mul hK0 _ _)
    exact IsBigO.of_bound 1 (.of_forall fun n => by simp)
  have hGo := hGO.trans_isLittleO (hpow.trans_isBigO hcast)
  -- `[zⁿ] F′ ~ K n^{−1/2}`
  have hGa : AnalyticAt ℂ G 0 :=
    (hF.deriv_of_isOpen hDo 0 h0D).sub (analyticAt_const.mul (analyticAt_standardFn _))
  have hSa : AnalyticAt ℂ S 0 := analyticAt_standardFn _
  have hAF : ∀ n, seriesCoeff (deriv F) 0 n = c / 2 * seriesCoeff S 0 n + seriesCoeff G 0 n := by
    intro n
    have hfun : deriv F = fun z => G z + c / 2 * S z := by
      funext z
      simp only [hG]
      ring
    have hcS : AnalyticAt ℂ (fun z => c / 2 * S z) 0 := analyticAt_const.mul hSa
    rw [hfun, seriesCoeff_add hGa hcS, seriesCoeff_const_mul hSa, add_comm]
  have hA : IsEquivalent atTop (fun n : ℕ => seriesCoeff (deriv F) 0 n)
      (fun n : ℕ => K * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) :=
    (hSeq.add_isLittleO hGo).congr_left (.of_forall fun n => (hAF n).symm)
  simpa only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
    isEquivalent_seriesCoeff_of_deriv (a := 1 / 2) (hF 0 h0D) hA

end Complex

namespace Polynomial

variable {Φ : ℝ[X]} {ρ τ : ℝ}

/-- **The size law, rescaled.** For aperiodic `Φ` with nonnegative coefficients and
`φ₀ > 0`, at the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), the rescaled
coefficients of the tree function satisfy `yₙ ρⁿ ~ c n^{−3/2} / (2√π)`, with
`c = √(2 Φ(τ)/Φ″(τ))`. -/
theorem isEquivalent_treeCoeff_mul_pow (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) :
    IsEquivalent atTop (fun n : ℕ => Φ.treeCoeff n * ρ ^ n)
      (fun n : ℕ => √(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) / (2 * √Real.pi) *
        (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hπ := Real.pi_pos
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
  have hρ : 0 < ρ := by
    by_contra! hρ
    nlinarith
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hchar
  have hd2 := eval_derivative_derivative_pos hΦ hm hpos hτ
  set cr := √(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) with hcr
  have hcr0 : 0 < cr := Real.sqrt_pos.2 (by positivity)
  have hθ0 : 0 < Real.pi / 4 := by positivity
  have hθ : Real.pi / 4 < Real.pi / 2 := by linarith
  obtain ⟨R₂, hR₂, F, hF, hFf, hO⟩ :=
    exists_analyticOnNhd_deltaDomain_isBigO_treeFunction hΦ h0 hgcd hτ hchar hρτ hθ0 hθ
  have h := Complex.isEquivalent_seriesCoeff_of_isBigO_sqrt hR₂ hθ0 hθ
    (Complex.ofReal_ne_zero.2 hcr0.ne') hF hO
  have hcoeff : ∀ n, seriesCoeff F 0 n = ((Φ.treeCoeff n * ρ ^ n : ℝ) : ℂ) := by
    intro n
    have hy : AnalyticAt ℂ Φ.treeFunction 0 :=
      analyticOnNhd_treeFunction hΦ hτ.le hρτ.le 0 (mem_ball_self hρ)
    rw [seriesCoeff_congr (Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hFf) n,
      seriesCoeff_comp_mul' hy, seriesCoeff_treeFunction hΦ hρ hτ.le hρτ.le]
    push_cast
    ring
  -- from the complex equivalence of real sequences to the real one
  set u : ℕ → ℝ := fun n => Φ.treeCoeff n * ρ ^ n with hu
  set v : ℕ → ℝ := fun n => cr / (2 * √Real.pi) * (n : ℝ) ^ (-(3 / 2) : ℝ) with hv
  have hC : IsEquivalent atTop (fun n => (u n : ℂ)) fun n => (v n : ℂ) := by
    refine (h.congr_left (.of_forall fun n => hcoeff n)).congr_right (.of_forall fun n => ?_)
    simp only [hv]
    push_cast
    ring
  refine IsLittleO.isEquivalent ?_
  have h1 : (u - v) =O[atTop] ((fun n => (u n : ℂ)) - fun n => (v n : ℂ)) :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp [← Complex.ofReal_sub])
  have h2 : (fun n => (v n : ℂ)) =O[atTop] v :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp)
  exact h1.trans_isLittleO (hC.isLittleO.trans_isBigO h2)

/-- **The size law of a simple variety of trees** (Meir–Moon; Otter for binary trees). For
aperiodic `Φ` with nonnegative coefficients and `φ₀ > 0`, at the characteristic point
(`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), the coefficients of the tree function `y = z Φ(y)`
satisfy `yₙ ~ c / (2√π) · n^{−3/2} · ρ^{−n}` with `c = √(2 Φ(τ)/Φ″(τ))`; the constant
`c / (2√π)` equals the textbook `√(Φ(τ) / (2π Φ″(τ)))`. -/
theorem isEquivalent_treeCoeff (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) :
    IsEquivalent atTop (fun n : ℕ => Φ.treeCoeff n)
      (fun n : ℕ => √(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) / (2 * √Real.pi) *
        (n : ℝ) ^ (-(3 / 2) : ℝ) * ρ⁻¹ ^ n) := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    linarith
  refine ((isEquivalent_treeCoeff_mul_pow hΦ h0 hgcd hτ hchar hρτ).mul
    (IsEquivalent.refl (u := fun n : ℕ => ρ⁻¹ ^ n))).congr_left (.of_forall fun n => ?_)
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ, one_pow, mul_one]

end Polynomial
