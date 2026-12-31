/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
import Mathlib.Analysis.Calculus.Deriv.Pow
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.NonnegMatrix.OfRealEigenvector

/-!
# The Puiseux branch of a polynomial system at a simple critical eigenvalue

Let `𝔉` be a monotone polynomial system on a finite set `V` and `(ρ, τ)` a point with `ρ > 0`,
`τ > 0`, `ρ 𝔉(τ) = τ`. The square-root branch of `w = z 𝔉(w)` at `z = ρ` is usually built
for an irreducible `A = ρ 𝔉′(τ)` with strictly positive Perron vectors. This module builds it,
with its local uniqueness, under the weaker hypothesis that `1` is a simple eigenvalue of `A`
seen through real vectors `ℓ A = ℓ`, `A v = v` with injective bordered map
`w ↦ w − A w + (ℓ·w) v` and `ℓ·v ≠ 0`. It is aimed at a reducible `A` with one critical class, with
`ℓ`, `v` the entrance vectors of the class, zero on part of `V`; that such an `A` meets the
hypotheses is not proved here.

## Main results

* `MonotonePolySystem.exists_puiseux_branch_of_bordered` — the Puiseux branch
  `τ + u h(u) = ρ (1 − u²) 𝔉(τ + u h(u))`, `h` analytic near `0`,
  `h(0) = −√(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v]) v`, given the injective bordered map, `ℓ·v ≠ 0`,
  `ℓ·𝔉(τ) > 0` and `ℓ·𝔉″(τ)[v, v] > 0`.
* `MonotonePolySystem.eventuallyEq_puiseux_branch_of_bordered` — two branches continuous at `0`,
  both equal to `−√(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v]) v` at `0`, agree near `0`.

## Modeling decisions

* The proofs are Lyapunov–Schmidt reductions. They take as hypotheses the injectivity of the
  bordered map, `ℓ·v ≠ 0`, and the signs of `ℓ·𝔉(τ)` and `ℓ·𝔉″(τ)[v, v]`, which at an irreducible
  characteristic point follow from irreducibility, positivity and nonlinearity.
* The vectors `ℓ`, `v` are real and need no sign; signs enter only through the two scalar
  hypotheses.

## Scope

* The identification of the branch with the tree function near `ρ`, the Δ-domain and the
  coefficient asymptotics are not proved in this module.
* Nothing here mentions a grammar.

## Tags

Puiseux expansion, square-root singularity, Lyapunov–Schmidt reduction, reducible system
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}


/-- The remainder `R(u, k) = −τ − u A k + ρ (1 − u²) Q(u, k)` of the tree equation at `τ` in
Puiseux coordinates, where `A = ρ 𝔉′(τ)` and `Q` is the Taylor remainder of `𝔉` at `τ`. -/
private def puiseuxRemainder (F : MonotonePolySystem V) (ρ : ℝ) (τ : V → ℝ) (u : ℂ)
    (k : V → ℂ) : V → ℂ :=
  -(fun S => (τ S : ℂ)) - u • ((ρ • F.jacobian τ).map Complex.ofReal *ᵥ k) +
    ((ρ : ℂ) * (1 - u ^ 2)) • fun R => F.taylorRemainder τ u k R

/-- The Lyapunov–Schmidt map of the tree equation at `τ` along real vectors `ℓ`, `v`: it sends
`(u, (b, m))` to `(ℓ·R(u, bv + m), m − A m + (ℓ·m) v − u R(u, bv + m))`, where `A = ρ 𝔉′(τ)` and
`R` is `MonotonePolySystem.puiseuxRemainder`. -/
private def puiseuxReduction (F : MonotonePolySystem V) (ρ : ℝ) (τ ℓ v : V → ℝ)
    (p : ℂ × (ℂ × (V → ℂ))) : ℂ × (V → ℂ) :=
  ((fun S => (ℓ S : ℂ)) ⬝ᵥ F.puiseuxRemainder ρ τ p.1 (p.2.1 • (fun S => (v S : ℂ)) + p.2.2),
    p.2.2 - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ p.2.2 +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ p.2.2) • (fun S => (v S : ℂ)) -
      p.1 • F.puiseuxRemainder ρ τ p.1 (p.2.1 • (fun S => (v S : ℂ)) + p.2.2))

/-- The Lyapunov–Schmidt map `MonotonePolySystem.puiseuxReduction` is analytic at every point. -/
private theorem analyticAt_puiseuxReduction (ρ : ℝ) (τ ℓ v : V → ℝ)
    (p : ℂ × (ℂ × (V → ℂ))) : AnalyticAt ℂ (F.puiseuxReduction ρ τ ℓ v) p := by
  set Ac := (ρ • F.jacobian τ).map Complex.ofReal with hAc
  set vc : V → ℂ := fun S => (v S : ℂ) with hvc
  set ℓc : V → ℂ := fun S => (ℓ S : ℂ) with hℓc
  set Rf : ℂ → (V → ℂ) → V → ℂ := F.puiseuxRemainder ρ τ with hRf
  have hka : ∀ p : ℂ × (ℂ × (V → ℂ)), AnalyticAt ℂ (fun p : ℂ × (ℂ × (V → ℂ)) =>
      p.2.1 • vc + p.2.2) p := fun p =>
    ((analyticAt_fst.comp analyticAt_snd).smul analyticAt_const).add
      (analyticAt_snd.comp analyticAt_snd)
  have hAcl : ∀ x : V → ℂ, AnalyticAt ℂ (fun k : V → ℂ => Ac *ᵥ k) x := fun x =>
    (LinearMap.toContinuousLinearMap (Matrix.toLin' Ac)).analyticAt x
  have hRfa : ∀ p : ℂ × (ℂ × (V → ℂ)), AnalyticAt ℂ (fun p : ℂ × (ℂ × (V → ℂ)) =>
      Rf p.1 (p.2.1 • vc + p.2.2)) p := fun p => by
    have hQ : AnalyticAt ℂ (fun p : ℂ × (ℂ × (V → ℂ)) =>
        fun R => F.taylorRemainder τ p.1 (p.2.1 • vc + p.2.2) R) p :=
      analyticAt_pi_iff.2 fun R => (F.analyticAt_taylorRemainder τ R _).comp
        (analyticAt_fst.prod (hka p))
    exact (analyticAt_const.sub (analyticAt_fst.smul ((hAcl _).comp (hka p)))).add
      ((analyticAt_const.mul (analyticAt_const.sub (analyticAt_fst.pow 2))).smul hQ)
  have hdot : ∀ (f : ℂ × (ℂ × (V → ℂ)) → V → ℂ) p, AnalyticAt ℂ f p →
      AnalyticAt ℂ (fun p => ℓc ⬝ᵥ f p) p := fun f p hf => by
    simp only [dotProduct]
    exact Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul
      ((analyticAt_pi_iff.1 hf) S)
  refine (hdot _ p (hRfa p)).prod ?_
  have hm : AnalyticAt ℂ (fun p : ℂ × (ℂ × (V → ℂ)) => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  exact ((hm.sub ((hAcl _).comp hm)).add ((hdot _ p hm).smul analyticAt_const)).sub
    (analyticAt_fst.smul (hRfa p))

/-- For `ρ > 0`, `τ > 0` with `ρ 𝔉(τ) = τ`, real vectors `ℓ`, `v` with `ℓ·𝔉(τ) > 0` and
`ℓ·𝔉″(τ)[v, v] > 0`, and injective bordered map `w ↦ w − A w + (ℓ·w) v`, `A = ρ 𝔉′(τ)`, the
equation `MonotonePolySystem.puiseuxReduction = 0` has an implicit solution `ψ`, analytic at `0`
with `ψ 0 = (−s, 0)`, `s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`: it solves the equation for `u` near
`0`, and every zero near `(0, (−s, 0))` lies on its graph. -/
private theorem exists_implicit_puiseuxReduction {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R) {ℓ v : V → ℝ}
    (hbord : ∀ w : V → ℂ, w - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0)
    (hHpos : 0 < ℓ ⬝ᵥ F.hessian τ v) (hEpos : 0 < ℓ ⬝ᵥ F.evalReal τ) :
    ∃ ψ : ℂ → ℂ × (V → ℂ), AnalyticAt ℂ ψ 0 ∧
      ψ 0 = (-(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) : ℂ), 0) ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), F.puiseuxReduction ρ τ ℓ v (u, ψ u) = 0) ∧
      ∀ᶠ z in 𝓝 ((0 : ℂ),
          (-(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) : ℂ), (0 : V → ℂ))),
        F.puiseuxReduction ρ τ ℓ v z = 0 → ψ z.1 = z.2 := by
  have hτ0 : ∀ S, τ S ≠ 0 := fun S => (hτ S).ne'
  set Ac := (ρ • F.jacobian τ).map Complex.ofReal with hAc
  set τc : V → ℂ := fun S => (τ S : ℂ) with hτc
  set vc : V → ℂ := fun S => (v S : ℂ) with hvc
  set ℓc : V → ℂ := fun S => (ℓ S : ℂ) with hℓc
  set H := ℓ ⬝ᵥ F.hessian τ v with hH
  set E := ℓ ⬝ᵥ F.evalReal τ with hE
  set s := Real.sqrt (2 * E / H) with hs
  have hs2 : s ^ 2 = 2 * E / H := Real.sq_sqrt (by positivity)
  have hspos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hfixc : ∀ R, (τ R : ℂ) = ρ * F.evalReal τ R := fun R => by exact_mod_cast (hfix R).symm
  have hQ0 : ∀ (b : ℂ) R, F.taylorRemainder τ 0 (b • vc) R = b ^ 2 * F.hessian τ v R / 2 :=
    fun b R => taylorRemainder_zero_smul hτ0 b v R
  set G := F.puiseuxReduction ρ τ ℓ v with hG
  have hGa : ∀ p, AnalyticAt ℂ G p := F.analyticAt_puiseuxReduction ρ τ ℓ v
  have hG1line : ∀ b : ℂ, (G (0, (b, 0))).1 = ρ * (b ^ 2 * H / 2 - E) := fun b => by
    simp only [hG, puiseuxReduction, puiseuxRemainder, ← hvc, ← hℓc, ← hτc, ← hAc]
    simp only [add_zero, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, zero_mul, sub_zero, hQ0, hH, hE, hτc, hℓc, hfixc]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    ring
  set p₀ : ℂ × (V → ℂ) := (-(s : ℂ), 0) with hp₀
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
  have hG0 : G ((0 : ℂ), p₀) = 0 := by
    refine Prod.ext ?_ ?_
    · have h := hG1line (-(s : ℂ))
      have hs2c : (s : ℂ) ^ 2 = 2 * E / H := by exact_mod_cast hs2
      rw [neg_sq, hs2c] at h
      rw [Prod.fst_zero, h]
      field_simp
      ring
    · simp [hG, puiseuxReduction, hp₀]
  have hda : DifferentiableAt ℂ (fun q => G (0, q)) p₀ :=
    ((hGa _).comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  set J := fderiv ℂ (fun q => G (0, q)) p₀ with hJdef
  have hJ : HasFDerivAt (fun q => G (0, q)) J p₀ := hda.hasFDerivAt
  set L : (V → ℂ) →L[ℂ] (V → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (1 - Ac + vecMulVec vc ℓc)) with hL
  have hLapp : ∀ w, L w = w - Ac *ᵥ w + (ℓc ⬝ᵥ w) • vc := fun w => by
    simp [hL, Matrix.vecMulVec_mulVec]
  have hfun2 : (fun q : ℂ × (V → ℂ) => (G (0, q)).2) = fun q => L q.2 := by
    funext q
    rw [hLapp]
    simp [hG, puiseuxReduction, Ac, vc, ℓc]
  have hJ2 : ∀ x, (J x).2 = L x.2 := by
    have h1 := hJ.snd
    rw [hfun2] at h1
    have h2 : HasFDerivAt (fun q : ℂ × (V → ℂ) => L q.2)
        (L.comp (ContinuousLinearMap.snd ℂ ℂ (V → ℂ))) p₀ :=
      L.hasFDerivAt.comp p₀ hasFDerivAt_snd
    intro x
    have := congrArg (fun T => T x) (h1.unique h2)
    simpa using this
  have hJ1 : (J (1, 0)).1 = -((ρ : ℂ) * s * H) := by
    have h0 : HasFDerivAt (fun b : ℂ => G (0, (b, 0)))
        (J.comp (ContinuousLinearMap.inl ℂ ℂ (V → ℂ))) (-(s : ℂ)) :=
      hJ.comp (f := fun b : ℂ => (b, (0 : V → ℂ))) (-(s : ℂ))
        (hasFDerivAt_prodMk_left (-(s : ℂ)) (0 : V → ℂ))
    have h1 := h0.fst
    have hfun1 : (fun b : ℂ => (G (0, (b, 0))).1) = fun b => (ρ : ℂ) * (b ^ 2 * H / 2 - E) :=
      funext hG1line
    rw [hfun1] at h1
    have h2 : HasDerivAt (fun b : ℂ => (ρ : ℂ) * (b ^ 2 * H / 2 - E))
        (-((ρ : ℂ) * s * H)) (-(s : ℂ)) := by
      have := ((((hasDerivAt_pow 2 (-(s : ℂ))).mul_const (H : ℂ)).div_const 2).sub_const
        (E : ℂ)).const_mul (ρ : ℂ)
      refine this.congr_deriv ?_
      norm_num
      ring
    have := congrArg (fun T => T 1) (h1.unique h2.hasFDerivAt)
    simpa using this
  have hJinj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : x.2 = 0 := hbord _
      (by rw [← hLapp, ← hJ2, hx]; rfl)
    have hx' : x = x.1 • ((1 : ℂ), (0 : V → ℂ)) := by
      ext <;> simp [h2]
    have h1 : x.1 * (J (1, 0)).1 = 0 := by
      have := congrArg Prod.fst hx
      rw [hx', map_smul] at this
      simpa using this
    have hne : (J (1, 0)).1 ≠ 0 := by
      rw [hJ1, neg_ne_zero]
      have : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      exact mul_ne_zero (mul_ne_zero ‹_› ‹_›) hHc
    have hx1 : x.1 = 0 := (mul_eq_zero.1 h1).resolve_right hne
    ext <;> simp [hx1, h2]
  have hinv : J.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (J : (ℂ × (V → ℂ)) →ₗ[ℂ] (ℂ × (V → ℂ)))
      hJinj).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨ψ, hψa, hψ0, hsol, huniq⟩ :=
    (hGa ((0 : ℂ), p₀)).exists_implicitFunction (u := ((0 : ℂ), p₀)) hJ hinv
  rw [hG0] at hsol huniq
  exact ⟨ψ, hψa, hψ0, hsol, huniq.mono fun z hz h => hz.1 h⟩

/-- **The Puiseux branch at a simple critical eigenvalue.** For `ρ > 0`, `τ > 0` with
`ρ 𝔉(τ) = τ` and `A = ρ 𝔉′(τ)` with real vectors `ℓ A = ℓ`, `A v = v` such that the bordered map
`w ↦ w − A w + (ℓ·w) v` is injective on `ℂ^V`, `ℓ·v ≠ 0`, `ℓ·𝔉(τ) > 0` and `ℓ·𝔉″(τ)[v, v] > 0`,
there are `r > 0` and `h` analytic on `ball 0 r` with `h(0) = −s v`,
`s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`, such that `w = τ + u h(u)` solves `w = ρ (1 − u²) 𝔉(w)` for
`‖u‖ < r`. No irreducibility and no positivity of `ℓ`, `v` is assumed. -/
theorem exists_puiseux_branch_of_bordered {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) {ℓ v : V → ℝ}
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hbord : ∀ w : V → ℂ, w - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0)
    (hHpos : 0 < ℓ ⬝ᵥ F.hessian τ v) (hEpos : 0 < ℓ ⬝ᵥ F.evalReal τ) (hℓv : ℓ ⬝ᵥ v ≠ 0) :
    ∃ r > 0, ∃ h : ℂ → V → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 r) ∧
      h 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v S : ℂ)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) r, (fun S => (τ S : ℂ)) + u • h u =
        ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h u) := by
  have hτ0 : ∀ S, τ S ≠ 0 := fun S => (hτ S).ne'
  set Ac := (ρ • F.jacobian τ).map Complex.ofReal with hAc
  set vc : V → ℂ := fun S => (v S : ℂ) with hvc
  set ℓc : V → ℂ := fun S => (ℓ S : ℂ) with hℓc
  obtain ⟨ψ, hψa, hψ0, hsol, -⟩ :=
    exists_implicit_puiseuxReduction hρ hτ hfix hbord hHpos hEpos
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hψa.eventually_analyticAt.and hsol)
  have hℓAc : ℓc ᵥ* Ac = ℓc := Matrix.ofReal_vecMul_map_eq_self hℓA
  have hAvc : Ac *ᵥ vc = vc := Matrix.map_mulVec_ofReal_eq_self hAv
  have hℓv : ℓc ⬝ᵥ vc ≠ 0 := by
    have : ℓc ⬝ᵥ vc = ((ℓ ⬝ᵥ v : ℝ) : ℂ) := by simp [hℓc, hvc, dotProduct]
    rw [this, Complex.ofReal_ne_zero]
    exact hℓv
  refine ⟨r, hr, fun u => (ψ u).1 • vc + (ψ u).2, fun u hu => ?_, ?_, fun u hu => ?_⟩
  · have h := (hball u hu).1
    exact ((analyticAt_fst.comp h).smul analyticAt_const).add (analyticAt_snd.comp h)
  · funext S
    simp [hψ0, hvc]
  · have hGu : F.puiseuxReduction ρ τ ℓ v (u, ψ u) = 0 := (hball u hu).2
    set b := (ψ u).1 with hb
    set m := (ψ u).2 with hm
    have e1 : ℓc ⬝ᵥ F.puiseuxRemainder ρ τ u (b • vc + m) = 0 := congrArg Prod.fst hGu
    have e2 : m - Ac *ᵥ m + (ℓc ⬝ᵥ m) • vc - u • F.puiseuxRemainder ρ τ u (b • vc + m) = 0 :=
      congrArg Prod.snd hGu
    have hℓm : ℓc ⬝ᵥ m = 0 := by
      have := congrArg (fun x => ℓc ⬝ᵥ x) e2
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_mulVec, hℓAc, e1,
        smul_eq_mul, dotProduct_zero, sub_self, zero_add, mul_zero, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hℓv
    have hk : (b • vc + m) - Ac *ᵥ (b • vc + m) = u • F.puiseuxRemainder ρ τ u (b • vc + m) := by
      rw [hℓm, zero_smul, add_zero, sub_eq_zero] at e2
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAvc, ← e2]
      abel
    have hP := F.smul_evalComplex_sub_eq_puiseux hτ0 hfix u (b • vc + m)
    change _ = u • (u • F.puiseuxRemainder ρ τ u (b • vc + m) - _) at hP
    rw [← hk, sub_self, smul_zero, sub_eq_zero] at hP
    exact hP.symm

/-- **Uniqueness of the Puiseux branch at a simple critical eigenvalue.** For `ρ > 0`, `τ > 0` with
`ρ 𝔉(τ) = τ`, real vectors `ℓ A = ℓ`, `A v = v` for `A = ρ 𝔉′(τ)`, the map `w ↦ w − A w + (ℓ·w) v`
injective on `ℂ^V`, `ℓ·v ≠ 0`, `ℓ·𝔉(τ) > 0` and `ℓ·𝔉″(τ)[v, v] > 0`, two functions continuous at
`0`, both equal to `−√(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v]) v` at `0` and both solving
`τ + u k(u) = ρ (1 − u²) 𝔉(τ + u k(u))` near `0`, agree near `0`. -/
theorem eventuallyEq_puiseux_branch_of_bordered {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ) (hτ : ∀ S, 0 < τ S)
    (hfix : ∀ R, ρ * F.evalReal τ R = τ R) {ℓ v : V → ℝ}
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hbord : ∀ w : V → ℂ, w - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0)
    (hHpos : 0 < ℓ ⬝ᵥ F.hessian τ v) (hEpos : 0 < ℓ ⬝ᵥ F.evalReal τ) (hℓv : ℓ ⬝ᵥ v ≠ 0)
    {h₁ h₂ : ℂ → V → ℂ}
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
  have hτ0 : ∀ S, τ S ≠ 0 := fun S => (hτ S).ne'
  set Ac := (ρ • F.jacobian τ).map Complex.ofReal with hAc
  set τc : V → ℂ := fun S => (τ S : ℂ) with hτc
  set vc : V → ℂ := fun S => (v S : ℂ) with hvc
  set ℓc : V → ℂ := fun S => (ℓ S : ℂ) with hℓc
  set s := Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) with hs
  obtain ⟨ψ, -, hψ0, hsol, huniq⟩ :=
    exists_implicit_puiseuxReduction hρ hτ hfix hbord hHpos hEpos
  set p₀ : ℂ × (V → ℂ) := (-(s : ℂ), 0) with hp₀
  have hG0 : F.puiseuxReduction ρ τ ℓ v (0, p₀) = 0 := by
    have := hsol.self_of_nhds
    rwa [hψ0] at this
  -- every solution through `−s v` is read off the implicit function
  have hℓAc : ℓc ᵥ* Ac = ℓc := Matrix.ofReal_vecMul_map_eq_self hℓA
  have hAvc : Ac *ᵥ vc = vc := Matrix.map_mulVec_ofReal_eq_self hAv
  have hℓv : ℓc ⬝ᵥ vc ≠ 0 := by
    have : ℓc ⬝ᵥ vc = ((ℓ ⬝ᵥ v : ℝ) : ℂ) := by simp [hℓc, hvc, dotProduct]
    rw [this, Complex.ofReal_ne_zero]
    exact hℓv
  have key : ∀ k : ℂ → V → ℂ, ContinuousAt k 0 →
      k 0 = (fun S => -(s * v S : ℂ)) →
      (∀ᶠ u in 𝓝 (0 : ℂ), τc + u • k u = ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex (τc + u • k u)) →
      ∀ᶠ u in 𝓝 (0 : ℂ), k u = (ψ u).1 • vc + (ψ u).2 := by
    intro k hk hk0 hke
    set β : ℂ → ℂ := fun u => (ℓc ⬝ᵥ k u) / (ℓc ⬝ᵥ vc) with hβ
    set μ : ℂ → V → ℂ := fun u => k u - β u • vc with hμ
    have hk0' : k 0 = -(s : ℂ) • vc := by
      rw [hk0]
      funext S
      simp [hvc]
    have hβ0 : β 0 = -(s : ℂ) := by
      simp only [hβ, hk0', dotProduct_smul, smul_eq_mul]
      field_simp
    have hμ0 : μ 0 = 0 := by
      simp only [hμ, hβ0, hk0', sub_self]
    have hβc : ContinuousAt β 0 := by
      have : Continuous fun w : V → ℂ => ℓc ⬝ᵥ w := by
        simp only [dotProduct]
        fun_prop
      exact (this.continuousAt.comp hk).div_const _
    have hμc : ContinuousAt μ 0 := hk.sub (hβc.smul continuousAt_const)
    have ht : Tendsto (fun u => (u, (β u, μ u))) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ), p₀)) := by
      have := continuousAt_id.prodMk (hβc.prodMk hμc)
      rw [ContinuousAt] at this
      simpa [hβ0, hμ0, hp₀] using this
    filter_upwards [ht.eventually huniq, hke] with u hu hue
    have hkd : β u • vc + μ u = k u := by simp only [hμ]; abel
    have hℓμ : ℓc ⬝ᵥ μ u = 0 := by
      simp only [hμ, dotProduct_sub, dotProduct_smul, smul_eq_mul, hβ]
      field_simp
      ring
    have hGz : F.puiseuxReduction ρ τ ℓ v (u, (β u, μ u)) = 0 := by
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [hβ0, hμ0]
        exact hG0
      have hP := F.smul_evalComplex_sub_eq_puiseux hτ0 hfix u (k u)
      rw [← hue, sub_self] at hP
      have hR : u • F.puiseuxRemainder ρ τ u (k u) = k u - Ac *ᵥ k u := by
        have := (smul_eq_zero.1 hP.symm).resolve_left hu0
        exact sub_eq_zero.1 this
      have h1 : ℓc ⬝ᵥ F.puiseuxRemainder ρ τ u (k u) = 0 := by
        have h2 := congrArg (fun x => ℓc ⬝ᵥ x) hR
        simp only [dotProduct_smul, dotProduct_sub, dotProduct_mulVec, hℓAc, sub_self,
          smul_eq_mul] at h2
        exact (mul_eq_zero.1 h2).resolve_left hu0
      refine Prod.ext ?_ ?_
      · change ℓc ⬝ᵥ F.puiseuxRemainder ρ τ u (β u • vc + μ u) = 0
        rw [hkd, h1]
      · change μ u - Ac *ᵥ μ u + (ℓc ⬝ᵥ μ u) • vc -
          u • F.puiseuxRemainder ρ τ u (β u • vc + μ u) = 0
        rw [hkd, hR, hℓμ, zero_smul, add_zero, ← hkd, Matrix.mulVec_add, Matrix.mulVec_smul,
          hAvc]
        abel
    have := (hu hGz).symm
    rw [← hkd, ← this]
  filter_upwards [key h₁ hc₁ h₁0 he₁, key h₂ hc₂ h₂0 he₂] with u hu1 hu2
  rw [hu1, hu2]

end MonotonePolySystem
