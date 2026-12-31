/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemSimpleCriticalTransfer
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemSimpleCriticalBranch

/-!
# The size law of an irreducible positive polynomial system

Let `𝔉` be a monotone polynomial system (nonnegative coefficients) on a finite set `V` of types
and `(ρ, τ)` a characteristic point: `ρ > 0`, `τ > 0`, `ρ 𝔉(τ) = τ`, the matrix `A = ρ 𝔉′(τ)`
irreducible with strictly positive `ℓ A = ℓ` and `A v = v`, and `𝔉` nonlinear (a monomial of
degree at least two with positive coefficient). Such a point is a simple critical point with no
variable set aside, so the results at a simple critical eigenvalue apply: with
`s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])` there is a Puiseux branch `τ + u h(u)`, `h(0) = −s v`, of
`w = ρ (1 − u²) 𝔉(w)`, unique among branches continuous at `0` with that value; near `ρ` inside
the disc it is the tree function; and when every coordinate of the tree function `y` has two
consecutive positive coefficients, `z ↦ y(ρ z)` extends to a Δ-domain and
`[zⁿ] y_R ~ v_R √(ℓ·𝔉(τ) / (2π ℓ·𝔉″(τ)[v, v])) · n^{−3/2} · ρ^{−n}` for every type `R`, the
size law of Drmota, Lalley and Woods.

## Main results

Standing hypotheses (the characteristic point): `0 < ρ`, `0 < τ`, `ρ 𝔉(τ) = τ`,
`ρ 𝔉′(τ)` irreducible, strictly positive `ℓ ᵥ* (ρ 𝔉′(τ)) = ℓ` and `(ρ 𝔉′(τ)) *ᵥ v = v`, and a
monomial of total degree at least two with positive coefficient. The Δ-domain results and the size
law add aperiodicity in coefficient form: every coordinate `R` has `n` with `[zⁿ] y_R > 0` and
`[zⁿ⁺¹] y_R > 0`.

* `MonotonePolySystem.isSimpleCriticalPoint_of_isIrreducible` — the characteristic point is a
  simple critical point.
* `MonotonePolySystem.exists_puiseux_branch` — **the Puiseux branch** exists.
* `MonotonePolySystem.eventuallyEq_puiseux_branch` — **uniqueness of the Puiseux branch**.
* `MonotonePolySystem.exists_sqrt_continuation_treeFunction` — **the continuation at `ρ`**:
  `g(z) = τ + √(1 − z/ρ) h(√(1 − z/ρ))` (principal square root) is analytic on `ball ρ r'` minus
  the ray `[ρ, ∞)` and equal to the tree function on `ball ρ r' ∩ ball 0 ρ`.
* `MonotonePolySystem.exists_notch_extension_treeFunction_comp_ofReal_mul` — `z ↦ y(ρ z)`
  continues into every notched ball of one radius about `1`.
* `MonotonePolySystem.exists_analyticOnNhd_deltaDomain_isBigO_treeFunction` — **the Δ-domain**,
  with `y_R(ρ z) = τ_R − s v_R √(1 − z) + O(1 − z)` at `1`.
* `MonotonePolySystem.isEquivalent_treeCoeff_mul_pow`, `MonotonePolySystem.isEquivalent_treeCoeff`
  — **the size law**.

## Modeling decisions

* The square root is the principal `Complex.sqrt`.
* The constant `s v_R / (2√π) = v_R √(ℓ·𝔉(τ) / (2π ℓ·𝔉″(τ)[v, v]))` is invariant under
  rescaling `ℓ` and `v` separately; for one type (`ℓ = v = 1`) it is `√(Φ(τ) / (2π Φ″(τ)))`, the
  constant of `Polynomial.isEquivalent_treeCoeff`.

## Scope

* Irreducible systems only; reducible systems with one critical class are treated in
  `PricedGrammars.Classical.SingularityAnalysis.TreeSystemSimpleCriticalTransfer`. Nonlinearity
  is a hypothesis.
* The characteristic point and the Perron vectors `ℓ`, `v` are hypotheses; their existence for a
  given system, and the identification of `ρ` with the radius of convergence, are not derived
  here.
* Aperiodicity is stated through the tree function's coefficients; its derivation from a
  condition on `𝔉` is not part of this module.
* Only the first-order asymptotics is proved; the radii and the `O`-constants are not quantified.
* Polynomial systems only.

## References

* M. Drmota, *Systems of functional equations*, Random Structures Algorithms 10 (1997).
* S. P. Lalley, *Finite range random walk on free groups and homogeneous trees*, Ann. Probab. 21
  (1993).
* A. R. Woods, *Coloring rules for finite trees, and probabilities of monadic second order
  sentences*, Random Structures Algorithms 10 (1997).
* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VII.6.

## Tags

polynomial system, tree function, square-root singularity, Puiseux expansion, Δ-domain,
singularity analysis, Drmota–Lalley–Woods
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **A characteristic point of an irreducible system is a simple critical point.** At `ρ > 0`,
`τ > 0`, `ρ 𝔉(τ) = τ` with `ρ 𝔉′(τ)` irreducible, strictly positive `ℓ ᵥ* (ρ 𝔉′(τ)) = ℓ` and
`(ρ 𝔉′(τ)) *ᵥ v = v`, and `𝔉` nonlinear, the point satisfies
`MonotonePolySystem.IsSimpleCriticalPoint` with no variable set aside. -/
theorem isSimpleCriticalPoint_of_isIrreducible {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    F.IsSimpleCriticalPoint ρ τ ∅ ℓ v := by
  obtain ⟨R₀, k₀, hk₀, hdeg⟩ := hnl
  have : Nonempty V := ⟨R₀⟩
  refine ⟨hρ, hτ, hfix, ?_, by simp, ?_, by simp, fun S _ => hv S, hℓA, hAv,
    fun w hw => Matrix.eq_zero_of_sub_mulVec_add_smul_eq_zero hirr hℓ hv hℓA hAv hw, ?_, ?_, ?_⟩
  · exact (Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hirr hℓ hℓA).le
  · have h0 : (Matrix.blockOn (ρ • F.jacobian τ) (∅ : Set V)).map Complex.ofReal = 0 := by
      ext i j; simp [Matrix.blockOn]
    rw [h0, spectrum.spectralRadius_zero]; exact zero_lt_one
  · exact Finset.sum_pos'
      (fun R _ => mul_nonneg (hℓ R).le (MonotonePolySystem.hessian_nonneg hτ hv R))
      ⟨R₀, Finset.mem_univ _, mul_pos (hℓ R₀) (MonotonePolySystem.hessian_pos hτ hv hk₀ hdeg)⟩
  · refine Finset.sum_pos (fun R _ => mul_pos (hℓ R) ?_) ⟨R₀, Finset.mem_univ _⟩
    have := hfix R; have h1 := hτ R; by_contra! hle; nlinarith
  · exact (Finset.sum_pos (fun R _ => mul_pos (hℓ R) (hv R)) ⟨R₀, Finset.mem_univ _⟩).ne'

/-- **The Puiseux branch of a positive polynomial system at its characteristic point.** For
`ρ > 0`, `τ > 0` with `ρ 𝔉(τ) = τ`, `A = ρ 𝔉′(τ)` irreducible with strictly positive left and
right vectors `ℓ A = ℓ`, `A v = v`, and a monomial of degree at least two, there are `r > 0` and
`h` analytic on `ball 0 r` with `h(0) = −s v`, `s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`, such that
`w = τ + u h(u)` solves `w = ρ (1 − u²) 𝔉(w)` for `‖u‖ < r`; by a Lyapunov–Schmidt reduction to
the Perron direction `v` and the analytic implicit function theorem. -/
theorem exists_puiseux_branch {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    ∃ r > 0, ∃ h : ℂ → V → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      h 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v S : ℂ)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) r, (fun S => (τ S : ℂ)) + u • h u =
        ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h u) := by
  have hP := (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)
  exact exists_puiseux_branch_of_bordered hρ hτ hfix hℓA hAv hP.bordered hP.hessian_pos
    hP.eval_pos hP.dot_ne

/-- **Uniqueness of the Puiseux branch.** At a characteristic point (`ρ > 0`, `τ > 0`,
`ρ 𝔉(τ) = τ`, `ρ 𝔉′(τ)` irreducible with strictly positive `ℓ ᵥ* (ρ 𝔉′(τ)) = ℓ`,
`(ρ 𝔉′(τ)) *ᵥ v = v`, `𝔉` nonlinear), two functions continuous at `0`, both equal to
`−√(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v]) v` at `0`, both solving `τ + u k(u) = ρ (1 − u²) 𝔉(τ + u k(u))`
near `0`, agree near `0`. -/
theorem eventuallyEq_puiseux_branch {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) {h₁ h₂ : ℂ → V → ℂ}
    (hc₁ : ContinuousAt h₁ 0) (hc₂ : ContinuousAt h₂ 0)
    (h₁0 : h₁ 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) *
      v S : ℂ)))
    (h₂0 : h₂ 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) *
      v S : ℂ)))
    (he₁ : ∀ᶠ u in 𝓝 (0 : ℂ), (fun S => (τ S : ℂ)) + u • h₁ u =
      ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h₁ u))
    (he₂ : ∀ᶠ u in 𝓝 (0 : ℂ), (fun S => (τ S : ℂ)) + u • h₂ u =
      ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h₂ u)) :
    h₁ =ᶠ[𝓝 0] h₂ := by
  have hP := (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)
  exact eventuallyEq_puiseux_branch_of_bordered hρ hτ hfix hℓA hAv hP.bordered hP.hessian_pos
    hP.eval_pos hP.dot_ne hc₁ hc₂ h₁0 h₂0 he₁ he₂

/-- **The square-root continuation of the tree function at the characteristic point.** There are
a Puiseux branch `h` (analytic on `ball 0 r`, `h(0) = −√(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v]) v`,
`τ + u h(u)` solving `w = ρ (1 − u²) 𝔉(w)`) and `r' > 0` such that `‖√(1 − z/ρ)‖ < r` on
`ball ρ r'`, the function `g(z) = τ + √(1 − z/ρ) h(√(1 − z/ρ))` (principal square root) is
analytic on `ball ρ r'` slit along `[ρ, ∞)`, and `g` equals the tree function on the part of that
ball in the open disc `‖z‖ < ρ`. Hypotheses: the characteristic point, irreducibility, strictly
positive Perron vectors `ℓ`, `v`, nonlinearity. -/
theorem exists_sqrt_continuation_treeFunction {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible) {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S)
    (hv : ∀ S, 0 < v S) (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    ∃ r > 0, ∃ h : ℂ → V → ℂ, AnalyticOnNhd ℂ h (ball 0 r) ∧
      h 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v S : ℂ)) ∧
      (∀ u ∈ ball (0 : ℂ) r, (fun S => (τ S : ℂ)) + u • h u =
        ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h u)) ∧
      ∃ r' > 0, (∀ z ∈ ball (ρ : ℂ) r', ‖Complex.sqrt (1 - z / ρ)‖ < r) ∧
        AnalyticOnNhd ℂ
          (fun z => (fun S => (τ S : ℂ)) + Complex.sqrt (1 - z / ρ) • h (Complex.sqrt (1 - z / ρ)))
          (ball (ρ : ℂ) r' ∩ {z | 1 - z / ρ ∈ Complex.slitPlane}) ∧
        EqOn F.treeFunction
          (fun z => (fun S => (τ S : ℂ)) + Complex.sqrt (1 - z / ρ) • h (Complex.sqrt (1 - z / ρ)))
          (ball (ρ : ℂ) r' ∩ ball 0 ρ) := by
  exact exists_sqrt_continuation_treeFunction_of_bordered
    (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)

/-- **The continuation at `1` of the rescaled tree function.** At the characteristic point
(irreducible, strictly positive Perron vectors `ℓ`, `v`, nonlinear), `z ↦ y(ρ z)` continues
analytically into every notched ball `‖z − 1‖ < r`, `(z − 1).re < ‖z − 1‖ cos θ` of one radius
`r > 0`: the hypothesis at `1` of `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`.
-/
theorem exists_notch_extension_treeFunction_comp_ofReal_mul {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible) {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S)
    (hv : ∀ S, 0 < v S) (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    ∃ r > 0, ∃ g : ℂ → V → ℂ, ∀ θ : ℝ,
      AnalyticOnNhd ℂ g (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ}) ∧
      EqOn (fun z => F.treeFunction (ρ * z)) g
        (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} ∩ ball 0 1) := by
  obtain ⟨-, -, h, -, -, -, r', hr', -, hg, hfg⟩ :=
    exists_sqrt_continuation_treeFunction hρ hτ hfix hirr hℓ hv hℓA hAv hnl
  refine ⟨r' / ρ, div_pos hr' hρ, _, fun θ => Complex.notch_extension_comp_ofReal_mul hρ
    (hg.mono fun z hz => ⟨hz.1, Complex.one_sub_div_mem_slitPlane hρ hz.2⟩)
    (hfg.mono (inter_subset_inter_left _ inter_subset_left))⟩

/-- **The tree function on a Δ-domain, with its singular expansion.** At the characteristic point
(irreducible, strictly positive Perron vectors `ℓ`, `v`, nonlinear), with every coordinate of the
tree function having two consecutive positive coefficients, and for every half-angle
`0 < θ < π/2`, the rescaled tree function `z ↦ y(ρ z)` extends to a function `G` analytic on
`Complex.deltaDomain R₂ θ` for some `R₂ > 1`, with `G_R(z) = τ_R − s v_R √(1 − z) + O(1 − z)` as
`z → 1` in the Δ-domain for every `R`, where `s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`. -/
theorem exists_analyticOnNhd_deltaDomain_isBigO_treeFunction {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R)
    (hirr : (ρ • F.jacobian τ).IsIrreducible) {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S)
    (hv : ∀ S, 0 < v S) (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1)) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ G : ℂ → V → ℂ, AnalyticOnNhd ℂ G (Complex.deltaDomain R₂ θ) ∧
      EqOn G (fun z => F.treeFunction (ρ * z)) (ball 0 1) ∧
      ∀ R, (fun z => G z R - ((τ R : ℂ) -
        ((Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v R : ℝ) : ℂ) *
          Complex.sqrt (1 - z))) =O[𝓝[Complex.deltaDomain R₂ θ] 1] fun z => 1 - z := by
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hP := (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)
  have hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0 := fun z₀ hz₀ hne =>
    det_one_sub_smul_jacobianComplex_ne_zero hρ hirr hP.radius hz₀.le
      (norm_treeFunction_lt hρ hτ0 hsup haper hz₀ hne) hnl
  exact exists_analyticOnNhd_deltaDomain_isBigO_treeFunction_of_bordered hP hcirc hθ0 hθ

/-- **The size law, rescaled.** At the characteristic point (irreducible, strictly positive
Perron vectors `ℓ`, `v`, nonlinear), with every coordinate of the tree function having two
consecutive positive coefficients, `[zⁿ] y_R ρⁿ ~ s v_R / (2√π) · n^{−3/2}` for every `R`, where
`s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`. -/
theorem isEquivalent_treeCoeff_mul_pow {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1)) (R : V) :
    IsEquivalent atTop (fun n : ℕ => F.treeCoeff R n * ρ ^ n)
      (fun n : ℕ => Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v R /
        (2 * Real.sqrt Real.pi) * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hP := (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)
  have hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0 := fun z₀ hz₀ hne =>
    det_one_sub_smul_jacobianComplex_ne_zero hρ hirr hP.radius hz₀.le
      (norm_treeFunction_lt hρ hτ0 hsup haper hz₀ hne) hnl
  exact isEquivalent_treeCoeff_mul_pow_of_bordered hP hcirc (Set.notMem_empty R)

/-- **The size law of a positive polynomial system** (Drmota–Lalley–Woods). At the
characteristic point (`ρ > 0`, `τ > 0`, `ρ 𝔉(τ) = τ`, `ρ 𝔉′(τ)` irreducible with strictly
positive `ℓ ᵥ* (ρ 𝔉′(τ)) = ℓ` and `(ρ 𝔉′(τ)) *ᵥ v = v`, `𝔉` nonlinear), with every coordinate of
the tree function having two consecutive positive coefficients, for every type `R`
`[zⁿ] y_R ~ v_R √(ℓ·𝔉(τ) / (2π ℓ·𝔉″(τ)[v, v])) · n^{−3/2} · ρ^{−n}`; for one type this is the
constant `√(Φ(τ) / (2π Φ″(τ)))` of `Polynomial.isEquivalent_treeCoeff`. -/
theorem isEquivalent_treeCoeff {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    {ℓ v : V → ℝ} (hℓ : ∀ S, 0 < ℓ S) (hv : ∀ S, 0 < v S)
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (haper : ∀ R, ∃ n, 0 < F.treeCoeff R n ∧ 0 < F.treeCoeff R (n + 1)) (R : V) :
    Asymptotics.IsEquivalent Filter.atTop (fun n => F.treeCoeff R n)
      (fun n : ℕ => v R * Real.sqrt ((ℓ ⬝ᵥ F.evalReal τ) /
        (2 * Real.pi * (ℓ ⬝ᵥ F.hessian τ v))) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n) := by
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hP := (F.isSimpleCriticalPoint_of_isIrreducible hρ hτ hfix hirr hℓ hv hℓA hAv hnl)
  have hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0 := fun z₀ hz₀ hne =>
    det_one_sub_smul_jacobianComplex_ne_zero hρ hirr hP.radius hz₀.le
      (norm_treeFunction_lt hρ hτ0 hsup haper hz₀ hne) hnl
  exact isEquivalent_treeCoeff_of_bordered hP hcirc (Set.notMem_empty R)

end MonotonePolySystem
