/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.NonnegMatrix.OfRealEigenvector

/-!
# The square-root branch of a bordered equation with an analytic right-hand side

Let `A` be a real square matrix with real vectors `ℓ A = ℓ`, `A v = v`, `ℓ · v ≠ 0`, for which the
bordered map `w ↦ w − A w + (ℓ · w) v` is injective on `ℂⁿ`. The equation `ξ = A ξ + t Φ(t, ξ)` is
degenerate at `t = 0`, where every multiple of `v` solves it. If `ℓ · Φ(0, b v) = H b² / 2 − e` with
`H, e > 0`, and `Φ` is analytic at `(0, −√(2 e / H) v)`, the multiple `−√(2 e / H) v` continues to a
solution analytic in `t`.

## Main results

* `Matrix.exists_analyticAt_eq_mulVec_add_smul` — the branch through `−√(2 e / H) v`, for `Φ`
  analytic at `(0, −√(2 e / H) v)`.

## Modeling decisions

* `Φ` is a function on the product `ℂ × ℂⁿ`; it is analytic at one point only, while the quadratic
  identity on the line `b v` is asked at every complex `b`.
* The data `A`, `ℓ`, `v`, `H`, `e` are real and enter through `Complex.ofReal`; no sign of `ℓ` or
  `v` is asked.
* The equation holds for `t` near `0`; the values of the branch elsewhere are not constrained.

## Scope

* Uniqueness of the branch is not stated here.
* No polynomial system appears; the injectivity of the bordered map is a hypothesis.

## Tags

implicit function theorem, square-root singularity, Lyapunov–Schmidt reduction, bordered matrix
-/

@[expose] public section

open Filter Matrix
open scoped Topology

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The dot product of a constant vector with an analytic vector function is analytic. -/
theorem analyticAt_const_dotProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : n → ℂ) {f : E → n → ℂ} {p : E} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q => c ⬝ᵥ f q) p := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul (analyticAt_pi_iff.1 hf S)

/-- The bordered map `w ↦ w − A w + (ℓ · w) v` is a continuous linear map. -/
theorem exists_continuousLinearMap_bordered (A : Matrix n n ℂ) (ℓ v : n → ℂ) :
    ∃ L : (n → ℂ) →L[ℂ] (n → ℂ), ∀ w, L w = w - A *ᵥ w + (ℓ ⬝ᵥ w) • v := by
  classical
  refine ⟨LinearMap.toContinuousLinearMap (Matrix.toLin' (1 - A + vecMulVec v ℓ)), fun w => ?_⟩
  simp [Matrix.vecMulVec_mulVec]

/-- A continuous linear map `J` of `ℂ × E`, `E` of finite dimension, whose second component is
`(β, μ) ↦ L μ` with `L` injective, and for which `J (1, 0)` has first component nonzero, is
invertible. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_snd_eq_of_fst_ne_zero {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : E →L[ℂ] E} (hL : ∀ w, L w = 0 → w = 0)
    {J : (ℂ × E) →L[ℂ] (ℂ × E)} (hJ2 : ∀ x, (J x).2 = L x.2) (hJ1 : (J (1, 0)).1 ≠ 0) :
    J.IsInvertible := by
  have hJinj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : x.2 = 0 := hL _ (by rw [← hJ2, hx]; rfl)
    have hx' : x = x.1 • ((1 : ℂ), (0 : E)) := by ext <;> simp [h2]
    have h1 : x.1 * (J (1, 0)).1 = 0 := by
      have := congrArg Prod.fst hx
      rw [hx', map_smul] at this
      simpa using this
    have hx1 : x.1 = 0 := (mul_eq_zero.1 h1).resolve_right hJ1
    ext <;> simp [hx1, h2]
  exact ⟨(LinearEquiv.ofInjectiveEndo (J : (ℂ × E) →ₗ[ℂ] (ℂ × E)) hJinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

/-- **The reduced system.** Let `L` be an injective continuous linear map of `ℂⁿ`, `Φ` analytic at
`(0, a v)`, `ℓ · Φ(0, b v) = H b² / 2 − e` for all `b`, `H a² = 2 e` and `H a ≠ 0`. Then there is
`ψ = (b, m)` analytic at `0` with `ψ(0) = (a, 0)`, `ℓ · Φ(t, b v + m) = 0` and
`L m = t Φ(t, b v + m)` for `t` near `0`. -/
theorem exists_analyticAt_reduced_system {L : (n → ℂ) →L[ℂ] (n → ℂ)} (hL : ∀ w, L w = 0 → w = 0)
    {ℓ v : n → ℂ} {H e a : ℂ} (ha : H * a ^ 2 = 2 * e) (hHa : H * a ≠ 0)
    {Φ : ℂ × (n → ℂ) → n → ℂ} (hΦ : AnalyticAt ℂ Φ (0, a • v))
    (hquad : ∀ b : ℂ, ℓ ⬝ᵥ Φ (0, b • v) = H * b ^ 2 / 2 - e) :
    ∃ ψ : ℂ → ℂ × (n → ℂ), AnalyticAt ℂ ψ 0 ∧ ψ 0 = (a, 0) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ℓ ⬝ᵥ Φ (t, (ψ t).1 • v + (ψ t).2) = 0 ∧
        L (ψ t).2 = t • Φ (t, (ψ t).1 • v + (ψ t).2) := by
  set G : ℂ × (ℂ × (n → ℂ)) → ℂ × (n → ℂ) := fun p =>
    (ℓ ⬝ᵥ Φ (p.1, p.2.1 • v + p.2.2), L p.2.2 - p.1 • Φ (p.1, p.2.1 • v + p.2.2)) with hG
  set p₀ : ℂ × (n → ℂ) := (a, 0) with hp₀
  have hΦa : AnalyticAt ℂ (fun p : ℂ × (ℂ × (n → ℂ)) => Φ (p.1, p.2.1 • v + p.2.2)) (0, p₀) := by
    have hk : AnalyticAt ℂ (fun p : ℂ × (ℂ × (n → ℂ)) => (p.1, p.2.1 • v + p.2.2)) (0, p₀) :=
      analyticAt_fst.prod (((analyticAt_fst.comp analyticAt_snd).smul analyticAt_const).add
        (analyticAt_snd.comp analyticAt_snd))
    refine AnalyticAt.fun_comp ?_ hk
    simpa [hp₀] using hΦ
  have hGa : AnalyticAt ℂ G (0, p₀) :=
    (analyticAt_const_dotProduct ℓ hΦa).prod
      (((L.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd)).sub
        (analyticAt_fst.smul hΦa))
  have hG1 : ∀ b : ℂ, (G (0, (b, 0))).1 = H * b ^ 2 / 2 - e := fun b => by
    simp [hG, hquad]
  have hG0 : G (0, p₀) = 0 := by
    refine Prod.ext ?_ (by simp [hG, hp₀])
    rw [hp₀, hG1, ha, Prod.fst_zero]
    ring
  obtain ⟨J, hJ⟩ : ∃ J, HasFDerivAt (fun q => G (0, q)) J p₀ :=
    ⟨_, (hGa.comp (analyticAt_const.prod analyticAt_id)).differentiableAt.hasFDerivAt⟩
  have hJ2 : ∀ x, (J x).2 = L x.2 := fun x => by
    have h1 := hJ.snd
    have hfun : (fun q : ℂ × (n → ℂ) => (G (0, q)).2) = fun q => L q.2 := by
      funext q
      simp [hG]
    rw [hfun] at h1
    have h2 : HasFDerivAt (fun q : ℂ × (n → ℂ) => L q.2)
        (L.comp (ContinuousLinearMap.snd ℂ ℂ (n → ℂ))) p₀ :=
      L.hasFDerivAt.comp p₀ hasFDerivAt_snd
    simpa using congrArg (fun T => T x) (h1.unique h2)
  have hJ1 : (J (1, 0)).1 = H * a := by
    have h1 := (hJ.comp (f := fun b : ℂ => (b, (0 : n → ℂ))) a
      (hasFDerivAt_prodMk_left a (0 : n → ℂ))).fst
    have hfun : (fun b : ℂ => (((fun q => G (0, q)) ∘ fun b : ℂ => (b, (0 : n → ℂ))) b).1) =
        fun b => H * b ^ 2 / 2 - e := funext hG1
    rw [hfun] at h1
    have h2 : HasDerivAt (fun b : ℂ => H * b ^ 2 / 2 - e) (H * a) a := by
      refine ((((hasDerivAt_pow 2 a).const_mul H).div_const 2).sub_const e).congr_deriv ?_
      norm_num
      ring
    simpa using congrArg (fun T => T 1) (h1.unique h2.hasFDerivAt)
  obtain ⟨ψ, hψa, hψ0, hsol, -⟩ := hGa.exists_implicitFunction (u := ((0 : ℂ), p₀)) hJ
    (ContinuousLinearMap.isInvertible_of_snd_eq_of_fst_ne_zero hL hJ2 (hJ1 ▸ hHa))
  rw [hG0] at hsol
  exact ⟨ψ, hψa, hψ0, hsol.mono fun t ht =>
    ⟨congrArg Prod.fst ht, sub_eq_zero.1 (congrArg Prod.snd ht)⟩⟩

/-- **The square-root branch with an analytic parameter.** Let `ℓ A = ℓ`, `A v = v`, `ℓ · v ≠ 0`,
let the bordered map `w ↦ w − A w + (ℓ · w) v` be injective on `ℂⁿ`, and let `H, e > 0`. Let `Φ` be
analytic at `(0, −a v)`, `a = √(2 e / H)`, with `ℓ · Φ(0, b v) = H b² / 2 − e` for every complex
`b`. Then there is `ξ` analytic at `0` with `ξ(0) = −a v` and `ξ(t) = A ξ(t) + t Φ(t, ξ(t))` for `t`
near `0`. -/
theorem exists_analyticAt_eq_mulVec_add_smul {A : Matrix n n ℝ} {ℓ v : n → ℝ}
    (hℓA : ℓ ᵥ* A = ℓ) (hAv : A *ᵥ v = v) (hℓv : ℓ ⬝ᵥ v ≠ 0)
    (hbord : ∀ w : n → ℂ, w - A.map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0)
    {H e : ℝ} (hH : 0 < H) (he : 0 < e) {Φ : ℂ × (n → ℂ) → n → ℂ}
    (hΦ : AnalyticAt ℂ Φ (0, fun S => -(√(2 * e / H) * v S : ℂ)))
    (hquad : ∀ b : ℂ, (fun S => (ℓ S : ℂ)) ⬝ᵥ Φ (0, b • fun S => (v S : ℂ)) =
      H * b ^ 2 / 2 - e) :
    ∃ ξ : ℂ → n → ℂ, AnalyticAt ℂ ξ 0 ∧ ξ 0 = (fun S => -(√(2 * e / H) * v S : ℂ)) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ξ t = A.map Complex.ofReal *ᵥ ξ t + t • Φ (t, ξ t) := by
  set Ac := A.map Complex.ofReal with hAc
  set vc : n → ℂ := fun S => (v S : ℂ) with hvc
  set ℓc : n → ℂ := fun S => (ℓ S : ℂ) with hℓc
  set s := √(2 * e / H) with hs
  have hs2 : s ^ 2 = 2 * e / H := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hbase : (fun S => -(s * v S : ℂ)) = (-(s : ℂ)) • vc := by
    funext S
    simp [hvc]
  have ha : (H : ℂ) * (-(s : ℂ)) ^ 2 = 2 * e := by
    have : H * s ^ 2 = 2 * e := by
      rw [hs2]
      field_simp
    rw [neg_sq]
    exact_mod_cast this
  have hHa : (H : ℂ) * -(s : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hH.ne') (neg_ne_zero.2 (by exact_mod_cast hspos.ne'))
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_bordered Ac ℓc vc
  rw [hbase] at hΦ
  obtain ⟨ψ, hψa, hψ0, hsol⟩ := exists_analyticAt_reduced_system
    (fun w hw => hbord w (by rw [← hL, hw])) ha hHa hΦ hquad
  have hℓAc : ℓc ᵥ* Ac = ℓc := Matrix.ofReal_vecMul_map_eq_self hℓA
  have hAvc : Ac *ᵥ vc = vc := Matrix.map_mulVec_ofReal_eq_self hAv
  have hℓvc : ℓc ⬝ᵥ vc ≠ 0 := by
    have : ℓc ⬝ᵥ vc = ((ℓ ⬝ᵥ v : ℝ) : ℂ) := by simp [hℓc, hvc, dotProduct]
    rw [this, Complex.ofReal_ne_zero]
    exact hℓv
  refine ⟨fun t => (ψ t).1 • vc + (ψ t).2,
    ((analyticAt_fst.comp hψa).smul analyticAt_const).add (analyticAt_snd.comp hψa), ?_, ?_⟩
  · simp only [hψ0, add_zero, hbase]
  filter_upwards [hsol] with t ht
  obtain ⟨e1, e2⟩ := ht
  rw [hL] at e2
  have hℓm : ℓc ⬝ᵥ (ψ t).2 = 0 := by
    have := congrArg (fun x => ℓc ⬝ᵥ x) e2
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_mulVec, hℓAc, e1,
      smul_eq_mul, sub_self, zero_add, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hℓvc
  rw [hℓm, zero_smul, add_zero] at e2
  rw [← e2, Matrix.mulVec_add, Matrix.mulVec_smul, hAvc]
  abel

end Matrix
