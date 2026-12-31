/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassesMatrixComparison

/-!
# The unit circle off the `D`-th roots of unity, for any number of critical classes

Let `𝔉` be a polynomial system that finishes and `D` a number such that every critical class has a
rule whose sizes have a size period dividing `D`. At a point `z₀` of the unit circle with
`z₀ᴰ ≠ 1` the matrix `1 − z₀ 𝔉′(y(z₀))` is invertible, `y` the tree function, and `y` continues
analytically across `z₀`, all coordinates at once.

## Main results

All for a system that finishes (`leastSolution = 1`), under the hypothesis on the size periods.

* `MonotonePolySystem.det_one_sub_jacobianComplex_ne_zero_of_sizePeriod_dvd` — the determinant.
* `MonotonePolySystem.exists_analyticOnNhd_eqOn_treeFunction` — the continuation of the vector `y`;
  `MonotonePolySystem.exists_analyticOnNhd_eqOn_treeFunction_apply` reads it at one rule.

## Modeling decisions

* The hypothesis on the size periods is asked at one rule of each critical class; the residue copy
  of a system at a common multiple of the size periods satisfies it
  (`MonotonePolySystem.exists_sizePeriod_dvd_of_isCriticalClass_residueCopy`).
* `D` is any natural number; for `D = 0` no `z₀` satisfies `z₀ᴰ ≠ 1`.

## Scope

* The points with `z₀ᴰ = 1` are not treated here.

## Tags

tree function, unit circle, analytic continuation, size period, critical class
-/

@[expose] public section

open Matrix Metric Set PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} (hF : F.leastSolution = 1)
include hF

/-- **Off the `D`-th roots of unity the modulus is below one.** In a system that finishes let the
size period at `R` divide `D`. At a point `z₀` of the unit circle with `z₀ᴰ ≠ 1` one has
`|y_R(z₀)| < 1`, `y` the tree function. -/
theorem norm_treeFunction_lt_one_of_sizePeriod_dvd {R : V} {D : ℕ}
    (hD : sizePeriod (F.sizes R) ∣ D) {z₀ : ℂ} (hz : ‖z₀‖ = 1) (hzD : z₀ ^ D ≠ 1) :
    ‖F.treeFunction z₀ R‖ < 1 := by
  have hz0 : z₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  obtain ⟨m, hm, m', hm', hne⟩ : ∃ m ∈ F.sizes R, ∃ m' ∈ F.sizes R, z₀ ^ m ≠ z₀ ^ m' := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, rfl⟩ := hD
    exact hzD (by rw [pow_mul, pow_period_eq_one hz0 hcon, one_pow])
  have h := Complex.norm_tsum_ofReal_mul_pow_lt_of_ne (F.treeCoeff_nonneg R)
    (summable_treeCoeff (isProbabilistic_of_leastSolution_eq_one F hF) R) hm hm' hne hz
  rwa [tsum_treeCoeff_eq_one hF R] at h

variable [DecidableEq V] {D : ℕ}
  (hD : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, sizePeriod (F.sizes R) ∣ D)
  {z₀ : ℂ} (hz : ‖z₀‖ = 1) (hzD : z₀ ^ D ≠ 1)
include hD hz hzD

/-- **The circle off the `D`-th roots of unity, for any number of critical classes.** In a system
`𝔉` that finishes let every critical class have a rule whose sizes have a size period dividing `D`.
At a point `z₀` of the unit circle with `z₀ᴰ ≠ 1` the matrix `1 − z₀ 𝔉′(y(z₀))` is invertible, `y`
the tree function. -/
theorem det_one_sub_jacobianComplex_ne_zero_of_sizePeriod_dvd :
    (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx0
  have hy1 := (treeFunction_eq_and_norm_le_one hF hz.le).2
  set J := F.jacobianComplex (F.treeFunction z₀)
  have hBJ : ∀ R S, ‖J R S‖ ≤ F.jacobian (fun T => ‖F.treeFunction z₀ T‖) R S := fun R S =>
    F.norm_jacobianComplex_le _ R S
  have hJM : ∀ R S, F.jacobian (fun T => ‖F.treeFunction z₀ T‖) R S ≤ F.meanMatrix R S :=
    fun R S => by
      rw [← jacobian_one]
      exact jacobian_le_jacobian (fun _ => norm_nonneg _) hy1 R S
  have hp : (fun R => ‖x R‖) = 0 := by
    refine eq_zero_of_le_mulVec_of_forall_lt (M := F.meanMatrix)
      (B := Matrix.of fun R S => ‖J R S‖) (fun R S => norm_nonneg (J R S))
      (fun R S => (hBJ R S).trans (hJM R S))
      (F.spectralRadius_meanMatrix_le_one_of_leastSolution_eq_one hF) (fun C hC => ?_)
      (fun _ => norm_nonneg _) fun R => ?_
    · obtain ⟨R₀, hR₀, hper⟩ := hD C hC
      obtain ⟨R, hR, S, hS, h⟩ := exists_jacobian_lt_meanMatrix hF hz.le hC hR₀
        (norm_treeFunction_lt_one_of_sizePeriod_dvd hF hper hz hzD)
      exact ⟨R, hR, S, hS, (hBJ R S).trans_lt h⟩
    · have h := congrFun hx0 R
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
      change ‖x R‖ ≤ ∑ S, ‖J R S‖ * ‖x S‖
      rw [h, norm_mul, hz, one_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => (norm_mul _ _).le)
  exact hx (funext fun R => norm_eq_zero.1 (congrFun hp R))

/-- **Continuation across the circle off the `D`-th roots of unity.** In a system that finishes let
every critical class have a rule whose sizes have a size period dividing `D`. At a point `z₀` of the
unit circle with `z₀ᴰ ≠ 1` the tree function agrees, inside the disc, with a function analytic on a
ball about `z₀`, at all rules at once. -/
theorem exists_analyticOnNhd_eqOn_treeFunction :
    ∃ r > 0, ∃ g : ℂ → V → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn F.treeFunction g (ball z₀ r ∩ ball 0 1) := by
  obtain ⟨ψ, hψ, -, -, huniq⟩ := exists_analyticAt_eq_smul_evalComplex
    (treeFunction_eq_and_norm_le_one hF hz.le).1
    (det_one_sub_jacobianComplex_ne_zero_of_sizePeriod_dvd hF hD hz hzD)
  have hcont : Filter.Tendsto (fun z => (z, F.treeFunction z)) (𝓝[closedBall 0 1] z₀)
      (𝓝 (z₀, F.treeFunction z₀)) :=
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      (continuousOn_treeFunction_closedBall_one hF z₀ (by simp [hz]))
  have hev := eventually_nhdsWithin_iff.1 (hcont.eventually huniq)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hev)
  refine ⟨r, hr, ψ, fun z hz' => (hball z hz').1, fun z hz' => ?_⟩
  have hz1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz'.2
  exact ((hball z hz'.1).2 hz1 (treeFunction_eq_and_norm_le_one hF
    (mem_closedBall_zero_iff.1 hz1)).1).symm

/-- The continuation across the circle at one rule. In a system that finishes let every critical
class have a rule whose sizes have a size period dividing `D`. At a point `z₀` of the unit circle
with `z₀ᴰ ≠ 1` the tree function at the rule agrees, inside the disc, with a function analytic on a
ball about `z₀`. -/
theorem exists_analyticOnNhd_eqOn_treeFunction_apply (R : V) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (ball z₀ r) ∧
      EqOn (fun z => F.treeFunction z R) ψ (ball z₀ r ∩ ball 0 1) := by
  obtain ⟨r, hr, g, hg, hgy⟩ := exists_analyticOnNhd_eqOn_treeFunction hF hD hz hzD
  exact ⟨r, hr, fun z => g z R, fun z hz => analyticAt_pi_iff.1 (hg z hz) R,
    fun z hz => congrFun (hgy hz) R⟩

end MonotonePolySystem
