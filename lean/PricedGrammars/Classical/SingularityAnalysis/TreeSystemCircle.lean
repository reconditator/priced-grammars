/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PricedGrammars.Classical.PolynomialSystem.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.WielandtComparison

/-!
# A polynomial system at complex points: the Jacobian on the circle and the local continuation

For a monotone polynomial system `𝔉` (nonnegative coefficients) this module evaluates `𝔉` and its
Jacobian at complex points and proves the step of the multitype square-root analysis that happens on
the circle of convergence: at a point `(z₀, y₀)` of the solution set of `Y = z 𝔉(Y)`, with
`‖z₀‖ ≤ ρ` and `‖y₀‖ < τ` coordinatewise, where `ρ > 0`, `(ρ, τ)` has an irreducible matrix
`ρ 𝔉′(τ)` of spectral radius at most `1` and `𝔉` is nonlinear, the matrix `1 − z₀ 𝔉′(y₀)` is
invertible, and the solution set is, near `(z₀, y₀)`, the graph of a function analytic at `z₀`.

## Main definitions

* `MonotonePolySystem.evalComplex` — `𝔉` evaluated at a complex point.
* `MonotonePolySystem.jacobianComplex` — the Jacobian `𝔉′(y)` at a complex point.

## Main results

* `MonotonePolySystem.norm_jacobianComplex_le` — `‖𝔉′(y)_{RS}‖ ≤ 𝔉′(‖y‖)_{RS}`.
* `MonotonePolySystem.jacobian_le_jacobian`, `MonotonePolySystem.jacobian_lt_jacobian` — the
  real Jacobian is monotone on the nonnegative orthant, and strictly increasing in the entry
  `(R, S)` under a strict coordinatewise increase when some monomial of `𝔉_R` with positive
  coefficient contains `Y_S` and has degree at least two.
* `Finset.prod_pow_lt_prod_pow_of_lt` — the strict monotonicity of a monomial.
* `MonotonePolySystem.det_one_sub_smul_jacobianComplex_ne_zero` — for `ρ > 0`, irreducible
  `ρ 𝔉′(τ)` with `ρ(ρ 𝔉′(τ)) ≤ 1`, a monomial of degree at least two with positive coefficient,
  `‖z‖ ≤ ρ` and `‖y_S‖ < τ_S` for every `S`: `det (1 − z 𝔉′(y)) ≠ 0`.
* `MonotonePolySystem.analyticAt_evalComplex`, `MonotonePolySystem.hasFDerivAt_evalComplex` —
  `𝔉` is analytic on `ℂ^V` with derivative the complex Jacobian.
* `MonotonePolySystem.exists_analyticAt_eq_smul_evalComplex` — the analytic implicit function
  theorem for `Y = z 𝔉(Y)` at a solution `(z₀, y₀)` with `det (1 − z₀ 𝔉′(y₀)) ≠ 0`: a function
  `ψ` analytic at `z₀`, `ψ z₀ = y₀`, solving the system near `z₀`, whose graph is the whole
  solution set near `(z₀, y₀)`.
* `MonotonePolySystem.exists_analyticAt_eq_smul_evalComplex_of_norm_lt` — the two together, under
  the hypotheses of the determinant bound.

## Modeling decisions

* Points of `ℂ^V` are functions `V → ℂ` with the sup norm; the derivative of `𝔉` is the
  continuous linear map of the matrix `MonotonePolySystem.jacobianComplex`, and the real
  Jacobian is the library's `MonotonePolySystem.jacobian`.
* The comparison matrix is `ρ • 𝔉′(τ)` for a real point `τ`; irreducibility and the bound
  `ρ(ρ 𝔉′(τ)) ≤ 1` are hypotheses, as is the strict bound `‖y_S‖ < τ_S`. At the characteristic
  point of a system (`τ = ρ 𝔉(τ)`, `ρ(ρ 𝔉′(τ)) = 1`) the bound `≤ 1` holds with equality.
* Nonlinearity is the existence of one monomial with positive coefficient and total degree at
  least two; it supplies the one strictly dominated entry that Wielandt's comparison
  (`Matrix.spectralRadius_lt_of_norm_lt`) needs.

## Scope

* No tree function is constructed here: the point `(z₀, y₀)` and the bound `‖y₀‖ < τ` are
  hypotheses. That the least solution of `Y = z 𝔉(Y)`, as power series in `z`, satisfies them on
  the circle `‖z‖ = ρ`, `z ≠ ρ`, under an aperiodicity hypothesis (the multitype Daffodil lemma),
  is not proved here (it is `Classical/SingularityAnalysis/TreeSystemFunction.lean`'s); the
  square-root singularity at `ρ` and the coefficient asymptotics are
  `TreeSystemIrreducibleSizeLaw.lean`'s, in the same folder.
* The determinant bound needs the strict bound `‖y_S‖ < τ_S` at every coordinate; the equality
  case of Wielandt's comparison (`Matrix.exists_apply_eq_mul_conj_of_mem_spectrum`), which would
  allow equality at some coordinates, is not used.
* The implicit function is local: no radius of analyticity is given.

## Tags

polynomial system, Jacobian, Wielandt, implicit function theorem, analytic continuation
-/

@[expose] public section

open scoped Matrix.Norms.Operator ENNReal NNReal Topology

namespace Finset

/-- A monomial is strictly increasing on the nonnegative orthant in the strict coordinatewise
order, as soon as one of its exponents is positive. -/
theorem prod_pow_lt_prod_pow_of_lt {ι : Type*} {s : Finset ι} {y τ : ι → ℝ} {m : ι → ℕ}
    (hy : ∀ T ∈ s, 0 ≤ y T) (hyτ : ∀ T ∈ s, y T < τ T) {T₀ : ι} (hT₀ : T₀ ∈ s)
    (hm : m T₀ ≠ 0) : ∏ T ∈ s, y T ^ m T < ∏ T ∈ s, τ T ^ m T := by
  classical
  rw [← Finset.mul_prod_erase s _ hT₀, ← Finset.mul_prod_erase s _ hT₀]
  have ha : y T₀ ^ m T₀ < τ T₀ ^ m T₀ := pow_lt_pow_left₀ (hyτ T₀ hT₀) (hy T₀ hT₀) hm
  have hc : 0 ≤ ∏ T ∈ s.erase T₀, y T ^ m T :=
    Finset.prod_nonneg fun T hT => pow_nonneg (hy T (Finset.mem_of_mem_erase hT)) _
  have hcd : ∏ T ∈ s.erase T₀, y T ^ m T ≤ ∏ T ∈ s.erase T₀, τ T ^ m T :=
    Finset.prod_le_prod (fun T hT => pow_nonneg (hy T (Finset.mem_of_mem_erase hT)) _)
      fun T hT => pow_le_pow_left₀ (hy T (Finset.mem_of_mem_erase hT))
        (hyτ T (Finset.mem_of_mem_erase hT)).le _
  have hd : 0 < ∏ T ∈ s.erase T₀, τ T ^ m T :=
    Finset.prod_pos fun T hT => pow_pos ((hy T (Finset.mem_of_mem_erase hT)).trans_lt
      (hyτ T (Finset.mem_of_mem_erase hT))) _
  calc y T₀ ^ m T₀ * ∏ T ∈ s.erase T₀, y T ^ m T
      ≤ y T₀ ^ m T₀ * ∏ T ∈ s.erase T₀, τ T ^ m T :=
        mul_le_mul_of_nonneg_left hcd (pow_nonneg (hy T₀ hT₀) _)
    _ < τ T₀ ^ m T₀ * ∏ T ∈ s.erase T₀, τ T ^ m T := mul_lt_mul_of_pos_right ha hd

end Finset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V)

/-- The system `𝔉` evaluated at a complex point:
`𝔉(y)_R = Σ_k coeff R k · Π_S y_S ^ exponent R k S`. -/
noncomputable def evalComplex (y : V → ℂ) (R : V) : ℂ :=
  ∑ k, (F.coeff R k : ℂ) * ∏ S, y S ^ F.exponent R k S

/-- The **Jacobian** `𝔉′(y)` at a complex point `y`, the matrix of partial derivatives
`∂𝔉_R/∂Y_S`, written as `MonotonePolySystem.jacobian` is written for real points. -/
noncomputable def jacobianComplex (y : V → ℂ) : Matrix V V ℂ :=
  Matrix.of fun R S => ∑ k, (F.coeff R k : ℂ) * ((F.exponent R k S : ℂ) *
    (y S ^ (F.exponent R k S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ F.exponent R k T))

/-- The entries of the complex Jacobian are dominated by the real Jacobian at the moduli. -/
theorem norm_jacobianComplex_le (y : V → ℂ) (R S : V) :
    ‖F.jacobianComplex y R S‖ ≤ F.jacobian (fun T => ‖y T‖) R S := by
  rw [jacobianComplex, Matrix.of_apply, jacobian_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg (F.coeff_nonneg R k), Complex.norm_natCast]
  simp_rw [norm_pow]

variable {F}

/-- The real Jacobian is monotone on the nonnegative orthant. -/
theorem jacobian_le_jacobian {y y' : V → ℝ} (hy : ∀ T, 0 ≤ y T) (hyy : ∀ T, y T ≤ y' T)
    (R S : V) : F.jacobian y R S ≤ F.jacobian y' R S := by
  rw [jacobian_apply, jacobian_apply]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (hy S) (hyy S) _)
      (Finset.prod_le_prod (fun T _ => pow_nonneg (hy T) _)
        fun T _ => pow_le_pow_left₀ (hy T) (hyy T) _)
      (Finset.prod_nonneg fun T _ => pow_nonneg (hy T) _)
      (pow_nonneg ((hy S).trans (hyy S)) _)) (Nat.cast_nonneg _)) (F.coeff_nonneg R k)

/-- **Strict increase of a Jacobian entry.** Under a strict coordinatewise increase
`0 ≤ y < τ`, the entry `(R, S)` of the real Jacobian increases strictly when a monomial of `𝔉_R`
with positive coefficient contains `Y_S` and has total degree at least two. -/
theorem jacobian_lt_jacobian {y τ : V → ℝ} (hy : ∀ T, 0 ≤ y T) (hyτ : ∀ T, y T < τ T)
    {R S : V} {k : F.Monomial R} (hk : 0 < F.coeff R k) (hS : F.exponent R k S ≠ 0)
    (hdeg : 2 ≤ ∑ T, F.exponent R k T) : F.jacobian y R S < F.jacobian τ R S := by
  have hτ : ∀ T, 0 ≤ τ T := fun T => (hy T).trans (hyτ T).le
  rw [jacobian_apply, jacobian_apply]
  refine Finset.sum_lt_sum (fun k' _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (hy S) (hyτ S).le _)
        (Finset.prod_le_prod (fun T _ => pow_nonneg (hy T) _)
          fun T _ => pow_le_pow_left₀ (hy T) (hyτ T).le _)
        (Finset.prod_nonneg fun T _ => pow_nonneg (hy T) _)
        (pow_nonneg (hτ S) _)) (Nat.cast_nonneg _)) (F.coeff_nonneg R k')
  refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_
    (by exact_mod_cast Nat.pos_of_ne_zero hS)) hk
  set e := F.exponent R k
  by_cases h2 : e S - 1 = 0
  · rw [h2, pow_zero, pow_zero, one_mul, one_mul]
    have hsum : 1 ≤ ∑ T ∈ Finset.univ.erase S, e T := by
      have := Finset.add_sum_erase Finset.univ e (Finset.mem_univ S)
      omega
    obtain ⟨T₀, hT₀, hne⟩ : ∃ T₀ ∈ Finset.univ.erase S, e T₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hsum
      omega
    exact Finset.prod_pow_lt_prod_pow_of_lt (fun T _ => hy T) (fun T _ => hyτ T) hT₀ hne
  · have ha : y S ^ (e S - 1) < τ S ^ (e S - 1) := pow_lt_pow_left₀ (hyτ S) (hy S) h2
    have hcd : ∏ T ∈ Finset.univ.erase S, y T ^ e T ≤ ∏ T ∈ Finset.univ.erase S, τ T ^ e T :=
      Finset.prod_le_prod (fun T _ => pow_nonneg (hy T) _)
        fun T _ => pow_le_pow_left₀ (hy T) (hyτ T).le _
    have hd : 0 < ∏ T ∈ Finset.univ.erase S, τ T ^ e T :=
      Finset.prod_pos fun T _ => pow_pos ((hy T).trans_lt (hyτ T)) _
    calc y S ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, y T ^ e T
        ≤ y S ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, τ T ^ e T :=
          mul_le_mul_of_nonneg_left hcd (pow_nonneg (hy S) _)
      _ < τ S ^ (e S - 1) * ∏ T ∈ Finset.univ.erase S, τ T ^ e T := mul_lt_mul_of_pos_right ha hd

/-- **The Jacobian on the circle is invertible.** For `ρ > 0` with `ρ 𝔉′(τ)` irreducible of
spectral radius at most `1`, a nonlinear `𝔉`, `‖z‖ ≤ ρ` and `‖y_S‖ < τ_S` everywhere,
`1 − z 𝔉′(y)` is invertible; by Wielandt's strict comparison with `ρ 𝔉′(τ)`. -/
theorem det_one_sub_smul_jacobianComplex_ne_zero {ρ : ℝ} {τ : V → ℝ} {y : V → ℂ} {z : ℂ}
    (hρ : 0 < ρ) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    (hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1)
    (hz : ‖z‖ ≤ ρ) (hy : ∀ S, ‖y S‖ < τ S)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    (1 - z • F.jacobianComplex y).det ≠ 0 := by
  have hy0 : ∀ T, 0 ≤ ‖y T‖ := fun T => norm_nonneg _
  have hle : ∀ R S, ‖(z • F.jacobianComplex y) R S‖ ≤ ρ * F.jacobian (fun T => ‖y T‖) R S :=
    fun R S => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul hz (F.norm_jacobianComplex_le y R S) (norm_nonneg _) hρ.le
  have hAB : ∀ R S, ‖(z • F.jacobianComplex y) R S‖ ≤ (ρ • F.jacobian τ) R S := fun R S => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (hle R S).trans (mul_le_mul_of_nonneg_left
      (jacobian_le_jacobian hy0 (fun T => (hy T).le) R S) hρ.le)
  obtain ⟨R, k, hk, hdeg⟩ := hnl
  obtain ⟨S, -, hS⟩ : ∃ S ∈ Finset.univ, F.exponent R k S ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hdeg
    omega
  have hlt : ‖(z • F.jacobianComplex y) R S‖ < (ρ • F.jacobian τ) R S := by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (hle R S).trans_lt (mul_lt_mul_of_pos_left (jacobian_lt_jacobian hy0 hy hk hS hdeg) hρ)
  have hspec := Matrix.spectralRadius_lt_of_norm_lt hirr hAB hlt
  intro hdet
  have hmem : (1 : ℂ) ∈ spectrum ℂ (z • F.jacobianComplex y) := by
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact hdet
  have h1 := (spectrum.nnnorm_le_spectralRadius hmem).trans_lt (hspec.trans_le hrad)
  simp at h1

omit [DecidableEq V] in
variable (F) in
/-- The polynomial map `𝔉` is analytic at every point of `ℂ^V`. -/
theorem analyticAt_evalComplex (y : V → ℂ) : AnalyticAt ℂ F.evalComplex y := by
  have h : ∀ R, AnalyticAt ℂ (fun Y : V → ℂ => F.evalComplex Y R) y := fun R =>
    Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun S _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : V => ℂ) S).analyticAt y).fun_pow _)
  exact analyticAt_pi_iff.mpr h

variable (F) in
/-- The derivative of `𝔉` at a complex point is its complex Jacobian. -/
theorem hasFDerivAt_evalComplex (y : V → ℂ) :
    HasFDerivAt F.evalComplex
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (F.jacobianComplex y))) y := by
  have hpi : LinearMap.toContinuousLinearMap (Matrix.toLin' (F.jacobianComplex y)) =
      ContinuousLinearMap.pi fun R => (ContinuousLinearMap.proj R).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (F.jacobianComplex y))) := by
    ext; rfl
  rw [hpi]
  refine hasFDerivAt_pi.mpr fun R => ?_
  have hR := HasFDerivAt.fun_sum (u := Finset.univ) (x := y) fun k _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (x := y) fun S _ =>
      HasFDerivAt.pow (hasFDerivAt_apply (𝕜 := ℂ) S y) (F.exponent R k S)).const_mul
      (F.coeff R k : ℂ)
  refine hR.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    jacobianComplex, Matrix.of_apply, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Local analytic continuation of a solution.** At a solution `y₀ = z₀ 𝔉(y₀)` with
`det (1 − z₀ 𝔉′(y₀)) ≠ 0` there is `ψ` analytic at `z₀` with `ψ z₀ = y₀` solving
`ψ z = z 𝔉(ψ z)` near `z₀`, and every solution `(z, y)` near `(z₀, y₀)` has `y = ψ z`. -/
theorem exists_analyticAt_eq_smul_evalComplex {z₀ : ℂ} {y₀ : V → ℂ}
    (hfix : y₀ = z₀ • F.evalComplex y₀) (hdet : (1 - z₀ • F.jacobianComplex y₀).det ≠ 0) :
    ∃ ψ : ℂ → V → ℂ, AnalyticAt ℂ ψ z₀ ∧ ψ z₀ = y₀ ∧
      (∀ᶠ z in 𝓝 z₀, ψ z = z • F.evalComplex (ψ z)) ∧
      ∀ᶠ p in 𝓝 (z₀, y₀), p.2 = p.1 • F.evalComplex p.2 → ψ p.1 = p.2 := by
  set f : ℂ × (V → ℂ) → V → ℂ := fun p => p.2 - p.1 • F.evalComplex p.2 with hf_def
  have hf : AnalyticAt ℂ f (z₀, y₀) :=
    analyticAt_snd.sub (analyticAt_fst.smul ((F.analyticAt_evalComplex y₀).fun_comp analyticAt_snd))
  set M : Matrix V V ℂ := 1 - z₀ • F.jacobianComplex y₀ with hM
  have hJ : HasFDerivAt (fun y => f ((z₀, y₀).1, y))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) (z₀, y₀).2 := by
    refine ((hasFDerivAt_id y₀).sub ((F.hasFDerivAt_evalComplex y₀).const_smul z₀)).congr_fderiv ?_
    ext h R
    simp [hM]
  have hinv : (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).IsInvertible := by
    have hM' : Invertible M := Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hdet)
    exact ⟨(M.toLinearEquiv' hM').toContinuousLinearEquiv, by ext; rfl⟩
  obtain ⟨ψ, hψ, hψ0, hsol, huniq⟩ := hf.exists_implicitFunction hJ hinv
  have hf0 : f (z₀, y₀) = 0 := sub_eq_zero.mpr hfix
  refine ⟨ψ, hψ, hψ0, hsol.mono fun z hz => ?_, huniq.mono fun p hp hp2 => ?_⟩
  · rw [hf0] at hz
    exact sub_eq_zero.mp hz
  · exact hp.mp (by rw [hf0]; exact sub_eq_zero.mpr hp2)

/-- **Local analytic continuation on the circle.** Let `ρ > 0`, `ρ 𝔉′(τ)` irreducible of spectral
radius at most `1` and `𝔉` nonlinear (a monomial of total degree at least two with positive
coefficient). A solution `y₀ = z₀ 𝔉(y₀)` with `‖z₀‖ ≤ ρ` and `‖y₀‖ < τ` coordinatewise continues
analytically and uniquely near `z₀`. -/
theorem exists_analyticAt_eq_smul_evalComplex_of_norm_lt {ρ : ℝ} {τ : V → ℝ} {z₀ : ℂ}
    {y₀ : V → ℂ} (hρ : 0 < ρ) (hirr : (ρ • F.jacobian τ).IsIrreducible)
    (hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    (hz : ‖z₀‖ ≤ ρ) (hy : ∀ S, ‖y₀ S‖ < τ S) (hfix : y₀ = z₀ • F.evalComplex y₀) :
    ∃ ψ : ℂ → V → ℂ, AnalyticAt ℂ ψ z₀ ∧ ψ z₀ = y₀ ∧
      (∀ᶠ z in 𝓝 z₀, ψ z = z • F.evalComplex (ψ z)) ∧
      ∀ᶠ p in 𝓝 (z₀, y₀), p.2 = p.1 • F.evalComplex p.2 → ψ p.1 = p.2 :=
  exists_analyticAt_eq_smul_evalComplex hfix
    (det_one_sub_smul_jacobianComplex_ne_zero hρ hirr hrad hz hy hnl)

end MonotonePolySystem
