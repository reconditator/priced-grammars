/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing
import PricedGrammars.Classical.SingularityAnalysis.DeltaGluing
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSizeLaw
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionSquareRoot
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemLocalExtension
import PricedGrammars.Classical.SingularityAnalysis.TreeSystemSimpleCriticalBranch

/-!
# The size law of a polynomial system at a simple critical eigenvalue

Let `𝔉` be a monotone polynomial system on a finite set `V` and `(ρ, τ)` a point with `ρ > 0`,
`τ > 0`, `ρ 𝔉(τ) = τ`, at which `A = ρ 𝔉′(τ)` has spectral radius at most one and `1` is a simple
eigenvalue seen through real vectors `ℓ A = ℓ`, `A v = v` (injective bordered map, `ℓ·v ≠ 0`), with
`ℓ·𝔉(τ) > 0` and `ℓ·𝔉″(τ)[v, v] > 0`. A set `N` of variables carries a block of `A` of spectral
radius below one, the monomials of positive coefficient at its variables contain only variables of
`N`, `v` vanishes on `N` and `v` is positive off `N`. This is the shape of a reducible system with
one critical class: `N` is the part that does not reach the class. Given in addition that
`1 − z 𝔉′(y(z))` is invertible at every other point of the circle `‖z‖ = ρ`, the tree function has
the square-root expansion on a Δ-domain and the coefficients of every coordinate outside `N` obey
the size law of Drmota, Lalley and Woods.

## Main definitions

* `MonotonePolySystem.IsSimpleCriticalPoint` — the hypotheses above, bundled.

## Main results

* `MonotonePolySystem.exists_sqrt_continuation_treeFunction_of_bordered` — the Puiseux branch of
  `MonotonePolySystem.exists_puiseux_branch_of_bordered` continues the tree function at `ρ`.
* `MonotonePolySystem.exists_local_extension_of_det_ne_zero` — at `ρ > 0` and `τ ≥ 0` with
  `ρ 𝔉(τ) ≤ τ`, given `1 − z 𝔉′(y(z))` invertible at every point `z ≠ ρ` of `‖z‖ = ρ`, the rescaled
  tree function continues across every point `≠ 1` of the unit circle. No critical point is read.
* `MonotonePolySystem.exists_analyticOnNhd_deltaDomain_isBigO_treeFunction_of_bordered` — the
  Δ-domain and the expansion `y_R(ρ z) = τ_R − s v_R √(1 − z) + O(1 − z)`, with
  `s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`, under the circle hypothesis.
* `MonotonePolySystem.isEquivalent_treeCoeff_mul_pow_of_bordered`,
  `MonotonePolySystem.isEquivalent_treeCoeff_of_bordered` — the size law
  `[zⁿ] y_R ~ v_R √(ℓ·𝔉(τ) / (2π ℓ·𝔉″(τ)[v, v])) · n^{−3/2} · ρ^{−n}` for `R ∉ N`, under the circle
  hypothesis.

## Modeling decisions

* The circle hypothesis is stated as invertibility of `1 − z 𝔉′(y(z))`.
* The Δ-domain and transfer proofs run from the branch of the simple critical point; the results
  for an irreducible system are the case in which no variable is set aside.

## Scope

* The circle hypothesis (invertibility of `1 − z 𝔉′(y(z))` at the other points of `‖z‖ = ρ`) is
  an assumption of the Δ-domain and size-law theorems; it is not derived here.
* No size law is proved here for the coordinates in `N` (where `v = 0`).
* Nothing here mentions a grammar.

## Tags

Drmota–Lalley–Woods, square-root singularity, reducible system, Δ-domain, singularity analysis
-/

@[expose] public section

open Asymptotics Filter Metric Set Matrix
open scoped Topology

noncomputable section

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

variable (F) in
/-- A **simple critical point** `(ρ, τ)` of `w = z 𝔉(w)` with left and right vectors `ℓ`, `v` and
a subcritical closed part `N`: `ρ > 0`, `τ > 0`, `ρ 𝔉(τ) = τ`; `A = ρ 𝔉′(τ)` has spectral radius
at most one; the monomials of positive coefficient at the variables of `N` contain only variables of
`N`, and `A` restricted to `N` has spectral radius below one; `v = 0` on `N` and `v > 0` off `N`;
`ℓ A = ℓ`, `A v = v`, the bordered map `w ↦ w − A w + (ℓ·w) v` is injective on `ℂ^V`,
`ℓ·𝔉″(τ)[v, v] > 0`, `ℓ·𝔉(τ) > 0` and `ℓ·v ≠ 0`. -/
structure IsSimpleCriticalPoint (ρ : ℝ) (τ : V → ℝ) (N : Set V) (ℓ v : V → ℝ) : Prop where
  pos : 0 < ρ
  tau_pos : ∀ S, 0 < τ S
  fix : ∀ R, ρ * F.evalReal τ R = τ R
  radius : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1
  closed : ∀ R ∈ N, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ N
  sub : spectralRadius ℂ ((Matrix.blockOn (ρ • F.jacobian τ) N).map Complex.ofReal) < 1
  v_zero : ∀ S ∈ N, v S = 0
  v_pos : ∀ S ∉ N, 0 < v S
  left : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ
  right : (ρ • F.jacobian τ) *ᵥ v = v
  bordered : ∀ w : V → ℂ, w - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0
  hessian_pos : 0 < ℓ ⬝ᵥ F.hessian τ v
  eval_pos : 0 < ℓ ⬝ᵥ F.evalReal τ
  dot_ne : ℓ ⬝ᵥ v ≠ 0

/-- **Convexity below a solution.** For real solutions `0 ≤ t ≤ w` of `Y = x 𝔉(Y)` with `x ≥ 0`,
`w − t ≤ x 𝔉′(w) (w − t)` coordinatewise. -/
theorem sub_le_mul_jacobian_mulVec_sub {x : ℝ} {t w : V → ℝ} (hx : 0 ≤ x)
    (ht0 : ∀ S, 0 ≤ t S) (htw : ∀ S, t S ≤ w S)
    (ht : ∀ R, x * F.evalReal t R = t R) (hw : ∀ R, x * F.evalReal w R = w R) (S : V) :
    (w - t) S ≤ x * (F.jacobian w *ᵥ (w - t)) S := by
  set d : V → ℝ := w - t with hd
  have hd0 : ∀ S, 0 ≤ d S := fun S => sub_nonneg.2 (htw S)
  have hder := F.hasDerivAt_evalReal_add_smul t d S
  obtain ⟨σ, hσ, h⟩ := exists_hasDerivAt_eq_slope (fun σ : ℝ => F.evalReal (t + σ • d) S)
    (fun σ => (F.jacobian (t + σ • d) *ᵥ d) S) zero_lt_one
    (fun σ _ => (hder σ).continuousAt.continuousWithinAt) (fun σ _ => hder σ)
  have htd : t + (1 : ℝ) • d = w := by simp [hd]
  rw [htd, zero_smul, add_zero, sub_zero, div_one] at h
  have hξ : ∀ T, 0 ≤ (t + σ • d) T := fun T => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (ht0 T) (mul_nonneg hσ.1.le (hd0 T))
  have hξw : ∀ T, (t + σ • d) T ≤ w T := fun T => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply]
    nlinarith [mul_nonneg (sub_nonneg.2 hσ.2.le) (sub_nonneg.2 (htw T))]
  have hJ : (F.jacobian (t + σ • d) *ᵥ d) S ≤ (F.jacobian w *ᵥ d) S :=
    Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
      (jacobian_le_jacobian hξ hξw S T) (hd0 T)
  have hdS : d S = x * (F.evalReal w S - F.evalReal t S) := by
    simp only [hd, Pi.sub_apply]
    rw [mul_sub, hw, ht]
  rw [hdS, ← h]
  exact mul_le_mul_of_nonneg_left hJ hx

/-- When the monomials of positive coefficient at the variables of `N` contain only variables of
`N`, the Jacobian has no nonzero entry from `N` to its complement. -/
theorem jacobian_eq_zero_of_closed {N : Set V}
    (hN : ∀ R ∈ N, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ N)
    (y : V → ℝ) {R S : V} (hR : R ∈ N) (hS : S ∉ N) : F.jacobian y R S = 0 := by
  rw [jacobian_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · have : F.exponent R k S = 0 := by
      by_contra hne
      exact hS (hN R hR k h S (Nat.pos_of_ne_zero hne))
    simp [this]

/-- The real Jacobian is continuous. -/
theorem continuous_jacobian : Continuous F.jacobian :=
  continuous_matrix fun R S => by
    simp only [jacobian_apply]
    fun_prop

/-- At data `(ρ, τ, ℓ, v)` satisfying the hypotheses of the uniqueness theorem
`MonotonePolySystem.eventuallyEq_puiseux_branch_of_bordered`, a branch `h` through `−s v`,
`s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`, that is continuous at `0` and solves the equation near `0`
is real at every real `x` near `0`. -/
private theorem eventually_im_puiseux_branch_eq_zero {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ : ∀ S, 0 < τ S) (hfix : ∀ R, ρ * F.evalReal τ R = τ R) {ℓ v : V → ℝ}
    (hℓA : ℓ ᵥ* (ρ • F.jacobian τ) = ℓ) (hAv : (ρ • F.jacobian τ) *ᵥ v = v)
    (hbord : ∀ w : V → ℂ, w - (ρ • F.jacobian τ).map Complex.ofReal *ᵥ w +
      ((fun S => (ℓ S : ℂ)) ⬝ᵥ w) • (fun S => (v S : ℂ)) = 0 → w = 0)
    (hHpos : 0 < ℓ ⬝ᵥ F.hessian τ v) (hEpos : 0 < ℓ ⬝ᵥ F.evalReal τ) (hℓv : ℓ ⬝ᵥ v ≠ 0)
    {h : ℂ → V → ℂ} (hhc : ContinuousAt h 0)
    (hh0 : h 0 = (fun S => -(Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) *
      v S : ℂ)))
    (he : ∀ᶠ u in 𝓝 (0 : ℂ), (fun S => (τ S : ℂ)) + u • h u =
      ((ρ : ℂ) * (1 - u ^ 2)) • F.evalComplex ((fun S => (τ S : ℂ)) + u • h u)) :
    ∀ᶠ x : ℝ in 𝓝 0, ∀ S, (h (x : ℂ) S).im = 0 := by
  set τc : V → ℂ := fun S => (τ S : ℂ) with hτc
  -- the conjugate branch is a branch through the same point
  set hb : ℂ → V → ℂ := fun u S => (starRingEnd ℂ) (h ((starRingEnd ℂ) u) S) with hhb
  have hconj : h =ᶠ[𝓝 0] hb := by
    refine eventuallyEq_puiseux_branch_of_bordered hρ hτ hfix hℓA hAv hbord hHpos hEpos hℓv hhc
      ?_ hh0 ?_ he ?_
    · refine continuousAt_pi.2 fun S => Complex.continuous_conj.continuousAt.comp ?_
      refine (continuousAt_apply S _).comp (ContinuousAt.comp_of_eq hhc
        Complex.continuous_conj.continuousAt (by simp))
    · funext S
      simp only [hhb, map_zero, hh0, map_neg, map_mul, Complex.conj_ofReal]
    · have hc0 : Tendsto (starRingEnd ℂ) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_conj.tendsto (0 : ℂ)
      filter_upwards [hc0.eventually he] with u e
      have hw : τc + u • hb u = fun S => (starRingEnd ℂ)
          ((τc + (starRingEnd ℂ) u • h ((starRingEnd ℂ) u)) S) := by
        funext S
        simp [hhb, hτc]
      rw [hw]
      funext S
      have e' := congrArg (starRingEnd ℂ) (congrFun e S)
      simp only [Pi.smul_apply, smul_eq_mul] at e' ⊢
      rw [e', evalComplex_conj]
      simp
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
  filter_upwards [ht.eventually hconj] with x hx S
  have := congrFun hx S
  simp only [hhb, Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

/-- Let `0 < x < ρ`, let `τ ≥ 0` satisfy `ρ 𝔉(τ) ≤ τ` with the spectral radius of `ρ 𝔉′(τ)` at
most one, and let `N` be a set of variables such that the monomials of positive coefficient at
the variables of `N` contain only variables of `N`. A real solution `W ≥ 0` of `W = x 𝔉(W)` with
`W ≤ τ` off `N`, whose `N` block of `x 𝔉′(W)` has spectral radius below one (asked for nonempty
`V`), is the tree function at `x`. -/
private theorem treeFunction_ofReal_eq_of_subcritical_block {ρ x : ℝ} {τ W : V → ℝ} {N : Set V}
    (hx0 : 0 < x) (hx : x < ρ) (hτ0 : ∀ S, 0 ≤ τ S) (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R)
    (hrad : spectralRadius ℂ ((ρ • F.jacobian τ).map Complex.ofReal) ≤ 1)
    (hclosed : ∀ R ∈ N, ∀ k, 0 < F.coeff R k → ∀ S, 0 < F.exponent R k S → S ∈ N)
    (hW0 : ∀ S, 0 ≤ W S) (hWeq : ∀ R, x * F.evalReal W R = W R) (hWτ : ∀ S ∉ N, W S ≤ τ S)
    (hxsp : Nonempty V →
      spectralRadius ℂ (((x • F.jacobian W).blockOn N).map Complex.ofReal) < 1) :
    F.treeFunction x = fun S => (W S : ℂ) := by
  have hρ : 0 < ρ := hx0.trans hx
  set t : V → ℝ := fun S => ∑' n, F.treeCoeff S n * x ^ n with ht
  have hyt : F.treeFunction x = fun S => (t S : ℂ) := funext fun S => by
    simp [treeFunction, ht, Complex.ofReal_tsum]
  have ht0 : ∀ S, 0 ≤ t S := fun S =>
    tsum_nonneg fun n => mul_nonneg (F.treeCoeff_nonneg S n) (pow_nonneg hx0.le n)
  have htW : ∀ S, t S ≤ W S := fun S =>
    tsum_treeCoeff_mul_pow_le hx0.le hW0 (fun R => (hWeq R).le) S
  have htτ : ∀ S, t S ≤ τ S := fun S =>
    tsum_treeCoeff_mul_pow_le hx0.le hτ0 (fun R => (mul_le_mul_of_nonneg_right hx.le
      (F.evalReal_nonneg hτ0 R)).trans (hsup R)) S
  have htfix : ∀ S, x * F.evalReal t S = t S := by
    intro S
    have h := congrFun (treeFunction_eq_smul_evalComplex hρ.le hτ0 hsup (z := x)
      ((Complex.norm_of_nonneg hx0.le).trans_le hx.le)).1 S
    rw [hyt] at h
    have he : F.evalComplex (fun S => (t S : ℂ)) S = (F.evalReal t S : ℂ) := by
      simp [evalComplex, evalReal]
    rw [Pi.smul_apply, he, smul_eq_mul] at h
    beta_reduce at h
    exact_mod_cast h.symm
  -- on the closed part `N` the branch is the tree function: the `N` block contracts
  have hWN : ∀ S ∈ N, W S = t S := by
    classical
    rcases isEmpty_or_nonempty V with hV | hV
    · exact fun S => (IsEmpty.false S).elim
    set d : V → ℝ := fun S => if S ∈ N then (W - t) S else 0 with hd
    have hd0 : ∀ S, 0 ≤ d S := fun S => by
      simp only [hd]
      split_ifs
      · exact sub_nonneg.2 (htW S)
      · exact le_rfl
    have hB : ∀ i j, 0 ≤ (x • F.jacobian W).blockOn N i j := fun i j => by
      simp only [Matrix.blockOn, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs
      · exact mul_nonneg hx0.le (F.jacobian_nonneg hW0 _ _)
      · exact le_rfl
    have hdle : ∀ S, d S ≤ ((x • F.jacobian W).blockOn N *ᵥ d) S := by
      intro S
      by_cases hS : S ∈ N
      · have hcv := sub_le_mul_jacobian_mulVec_sub hx0.le ht0 htW htfix hWeq S
        have hterm : ∀ T, (x • F.jacobian W).blockOn N S T * d T =
            x * (F.jacobian W S T * (W - t) T) := fun T => by
          by_cases hT : T ∈ N
          · rw [Matrix.blockOn_of_mem hS hT, Matrix.smul_apply, smul_eq_mul, hd]
            simp only [if_pos hT]
            ring
          · rw [Matrix.blockOn_of_notMem_right hT, jacobian_eq_zero_of_closed hclosed W hS hT]
            ring
        rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun T _ => hterm T,
          ← Finset.mul_sum]
        simpa only [hd, if_pos hS, Matrix.mulVec, dotProduct] using hcv
      · have h0 : ((x • F.jacobian W).blockOn N *ᵥ d) S = 0 :=
          Finset.sum_eq_zero fun T _ => by
            beta_reduce
            rw [Matrix.blockOn_of_notMem_left hS, zero_mul]
        rw [h0, hd]
        simp only [if_neg hS, le_refl]
    have hd' := Matrix.eq_zero_of_le_mulVec hB (hxsp hV) hd0 hdle
    intro S hS
    have := hd' S
    simp only [hd, if_pos hS, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hWτ' : ∀ S, W S ≤ τ S := fun S => by
    by_cases hS : S ∈ N
    · rw [hWN S hS]
      exact htτ S
    · exact hWτ S hS
  -- on the whole system: `W − t ≤ (x/ρ) A (W − t)` with `ρ(A) ≤ 1`
  have htW' : t = W := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact funext fun S => (IsEmpty.false S).elim
    have hB : ∀ i j, 0 ≤ (x • F.jacobian τ) i j := fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hx0.le (F.jacobian_nonneg hτ0 i j)
    have hsr : spectralRadius ℂ ((x • F.jacobian τ).map Complex.ofReal) < 1 := by
      have e : x • F.jacobian τ = (x / ρ) • (ρ • F.jacobian τ) := by
        rw [smul_smul, div_mul_cancel₀ _ hρ.ne']
      rw [e, Matrix.spectralRadius_smul (fun i j => by
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_nonneg hρ.le (F.jacobian_nonneg hτ0 i j)) (div_pos hx0 hρ)]
      calc _ ≤ ENNReal.ofReal (x / ρ) * 1 := by gcongr
        _ < 1 := by
          rw [mul_one, ENNReal.ofReal_lt_one]
          exact (div_lt_one hρ).2 hx
    have hdle : ∀ S, (W - t) S ≤ ((x • F.jacobian τ) *ᵥ (W - t)) S := fun S => by
      refine (sub_le_mul_jacobian_mulVec_sub hx0.le ht0 htW htfix hWeq S).trans ?_
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right
        (jacobian_le_jacobian hW0 hWτ' S T) (sub_nonneg.2 (htW T))) hx0.le
    have h0 := funext (Matrix.eq_zero_of_le_mulVec hB hsr
      (fun S => sub_nonneg.2 (htW S)) hdle)
    exact (sub_eq_zero.1 h0).symm
  rw [hyt, htW']

/-- **The continuation at a simple critical point.** The Puiseux branch `h` of
`MonotonePolySystem.exists_puiseux_branch_of_bordered` continues the tree function at `ρ`:
`τ + √(1 − z/ρ) h(√(1 − z/ρ))` is analytic on a slit ball about `ρ` and equals the tree function
on its part of the open disc. -/
theorem exists_sqrt_continuation_treeFunction_of_bordered {ρ : ℝ} {τ : V → ℝ} {N : Set V}
    {ℓ v : V → ℝ} (hP : F.IsSimpleCriticalPoint ρ τ N ℓ v) :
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
  obtain ⟨hρ, hτ, hfix, hrad, hclosed, hsub, hv0, hvpos, hℓA, hAv, hbord, hHpos, hEpos, hℓv⟩ :=
    id hP
  obtain ⟨r, hr, h, hha, hh0, hheq⟩ :=
    exists_puiseux_branch_of_bordered hρ hτ hfix hℓA hAv hbord hHpos hEpos hℓv
  set τc : V → ℂ := fun S => (τ S : ℂ) with hτc
  set c : ℝ := Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hhc : ContinuousAt h 0 := (hha 0 (mem_ball_self hr)).continuousAt
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, ∀ S, (h (x : ℂ) S).im = 0 :=
    eventually_im_puiseux_branch_eq_zero hρ hτ hfix hℓA hAv hbord hHpos hEpos hℓv hhc hh0
      (eventually_of_mem (ball_mem_nhds 0 hr) hheq)
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  set sq : ℂ → ℂ := fun z => Complex.sqrt (1 - z / ρ)
  set g : ℂ → V → ℂ := fun z => τc + sq z • h (sq z) with hg
  have hr' : 0 < ρ * r ^ 2 := by positivity
  have hsn : ∀ z ∈ ball (ρ : ℂ) (ρ * r ^ 2), ‖sq z‖ < r := fun z hz =>
    Complex.norm_sqrt_one_sub_div_lt hr hz
  have hgan :
      AnalyticOnNhd ℂ g (ball (ρ : ℂ) (ρ * r ^ 2) ∩ {z | 1 - z / ρ ∈ Complex.slitPlane}) :=
    fun z hz => analyticAt_const.add
      (Complex.analyticOnNhd_sqrt_smul_comp_slitBall hr hha z hz)
  refine ⟨r, hr, h, hha, hh0, hheq, ρ * r ^ 2, hr', hsn, hgan, ?_⟩
  set U := ball (ρ : ℂ) (ρ * r ^ 2) ∩ ball 0 ρ with hU
  have hUslit : U ⊆ ball (ρ : ℂ) (ρ * r ^ 2) ∩ {z | 1 - z / ρ ∈ Complex.slitPlane} := by
    intro z hz
    refine ⟨hz.1, Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
    have h1 : z.re < ρ := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz.2)
    have h2 : (1 - z / ρ).re = 1 - z.re / ρ := by simp [Complex.div_ofReal_re]
    rw [h2]
    have := (div_lt_one hρ).2 h1
    linarith
  have hyan : AnalyticOnNhd ℂ F.treeFunction U := fun z hz =>
    analyticOnNhd_treeFunction hτ0 hsup z hz.2
  have hev : ∀ᶠ x : ℝ in 𝓝[<] ρ, (x : ℂ) ∈ U ∧ g x = F.treeFunction x := by
    set u : ℝ → ℝ := fun x => √(1 - x / ρ)
    have hI : Ioo (max 0 (ρ - ρ * r ^ 2)) ρ ∈ 𝓝[<] ρ :=
      Ioo_mem_nhdsLT (max_lt hρ (by linarith))
    have hnorm : ∀ x ∈ Ioo 0 ρ, ‖(x : ℂ)‖ = x := fun x hx => by
      rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    have hupos : ∀ x ∈ Ioo 0 ρ, 0 < u x := fun x hx => Real.sqrt_pos.2 (by
      have := (div_lt_one hρ).2 hx.2
      linarith)
    have hu2 : ∀ x ∈ Ioo 0 ρ, ρ * u x ^ 2 = ρ - x := fun x hx =>
      Real.mul_sq_sqrt_one_sub_div hρ hx.2.le
    have hulim : Tendsto u (𝓝[<] ρ) (𝓝 0) :=
      (Real.tendsto_sqrt_one_sub_div hρ.ne').mono_left nhdsWithin_le_nhds
    have huC : Tendsto (fun x => ((u x : ℝ) : ℂ)) (𝓝[<] ρ) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto _).comp hulim
      rwa [Complex.ofReal_zero] at this
    have hhx : Tendsto (fun x => h (u x : ℂ)) (𝓝[<] ρ) (𝓝 (h 0)) := hhc.tendsto.comp huC
    -- off `N` the branch lies strictly below `τ`
    have hre : ∀ S, ∀ᶠ x in 𝓝[<] ρ, S ∉ N → (h (u x : ℂ) S).re < 0 := fun S => by
      by_cases hS : S ∈ N
      · exact Eventually.of_forall fun _ h' => (h' hS).elim
      have h1 := (Complex.continuous_re.tendsto _).comp (((continuous_apply S).tendsto _).comp hhx)
      have h2 : (h 0 S).re < 0 := by
        rw [hh0]
        simp only [← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
        exact mul_pos hcpos (hvpos S hS)
      exact (h1.eventually (gt_mem_nhds h2)).mono fun _ hx _ => hx
    set Wf : ℝ → V → ℝ := fun x S => τ S + u x * (h (u x : ℂ) S).re with hWf
    have hWlim : Tendsto Wf (𝓝[<] ρ) (𝓝 τ) := by
      refine tendsto_pi_nhds.2 fun S => ?_
      have h1 := (Complex.continuous_re.tendsto _).comp (((continuous_apply S).tendsto _).comp hhx)
      have h2 := tendsto_const_nhds (x := τ S) |>.add (hulim.mul h1)
      rw [zero_mul, add_zero] at h2
      exact h2
    have hpos : ∀ S, ∀ᶠ x in 𝓝[<] ρ, 0 < Wf x S := fun S =>
      (((continuous_apply S).tendsto τ).comp hWlim).eventually (lt_mem_nhds (hτ S))
    -- the `N` block of `x 𝔉′(W)` is a contraction near `ρ`
    have hbc : Continuous fun M : Matrix V V ℝ => M.blockOn N := by
      refine continuous_matrix fun i j => ?_
      by_cases hi : i ∈ N
      · by_cases hj : j ∈ N
        · simp only [Matrix.blockOn_of_mem hi hj]
          exact continuous_apply_apply i j
        · simp only [Matrix.blockOn_of_notMem_right hj]
          exact continuous_const
      · simp only [Matrix.blockOn_of_notMem_left hi]
        exact continuous_const
    have hJlim : Tendsto (fun x => (x • F.jacobian (Wf x)).blockOn N) (𝓝[<] ρ)
        (𝓝 ((ρ • F.jacobian τ).blockOn N)) :=
      (hbc.tendsto _).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).smul
        ((continuous_jacobian.tendsto τ).comp hWlim))
    have hsp : ∀ᶠ x in 𝓝[<] ρ, Nonempty V →
        spectralRadius ℂ (((x • F.jacobian (Wf x)).blockOn N).map Complex.ofReal) < 1 := by
      rcases isEmpty_or_nonempty V with hV | hV
      · exact Eventually.of_forall fun _ hne => (not_nonempty_iff.2 hV hne).elim
      · filter_upwards [((Matrix.continuous_spectralRadius_real.tendsto _).comp hJlim).eventually
          (gt_mem_nhds hsub)] with x hx _ using hx
    filter_upwards [hI, hulim.eventually hreal, eventually_all.2 hre, eventually_all.2 hpos,
      huC.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)), hsp] with x hx hxim hxre hxpos hxu
      hxsp
    have hx0 : x ∈ Ioo 0 ρ := ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [hx.2])]
      linarith [(le_max_right _ _).trans_lt hx.1]
    · rw [mem_ball_zero_iff, hnorm x hx0]
      exact hx.2
    have hsx : sq x = (u x : ℂ) := Complex.sqrt_one_sub_ofReal_div hρ hx0.2.le
    set W : V → ℝ := Wf x with hW
    have hWc : τc + (u x : ℂ) • h (u x : ℂ) = fun S => (W S : ℂ) := by
      funext S
      have : h (u x : ℂ) S = ((h (u x : ℂ) S).re : ℂ) :=
        Complex.ext (by simp) (by simp [hxim S])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hτc, hW, hWf]
      rw [this, Complex.ofReal_re]
      push_cast
      ring
    have hWeq : ∀ R, x * F.evalReal W R = W R := fun R => by
      have e := congrFun (hheq _ hxu) R
      have hx' : (ρ : ℂ) * (1 - (u x : ℂ) ^ 2) = x := by
        have : (ρ : ℂ) * (u x : ℂ) ^ 2 = ρ - x := by exact_mod_cast hu2 x hx0
        linear_combination -this
      have he : F.evalComplex (fun S => (W S : ℂ)) R = (F.evalReal W R : ℂ) := by
        simp [evalComplex, evalReal]
      rw [hWc, Pi.smul_apply, he, hx', smul_eq_mul] at e
      have e' := e.symm
      beta_reduce at e'
      exact_mod_cast e'
    have hW0 : ∀ S, 0 ≤ W S := fun S => (hxpos S).le
    have hWτ : ∀ S ∉ N, W S ≤ τ S := fun S hS => by
      have := mul_nonpos_of_nonneg_of_nonpos (hupos x hx0).le (hxre S hS).le
      simp only [hW, hWf]
      linarith
    have hyW := treeFunction_ofReal_eq_of_subcritical_block hx0.1 hx0.2 hτ0 hsup hrad hclosed
      hW0 hWeq hWτ hxsp
    simp only [hg, hsx, hWc, hyW]
  exact Complex.eqOn_ball_inter_ball_of_eventually_ofReal hyan (hgan.mono hUslit)
    (hev.mono fun x hx => hx.2.symm)

/-- **Continuation across the circle.** Let `ρ > 0` and `τ ≥ 0` with `ρ 𝔉(τ) ≤ τ`. With
`1 − z 𝔉′(y(z))` invertible at every point `z ≠ ρ` of `‖z‖ = ρ`, `z ↦ y(ρ z)` continues across every
point `≠ 1` of the unit circle. -/
theorem exists_local_extension_of_det_ne_zero {ρ : ℝ} {τ : V → ℝ} (hρ : 0 < ρ)
    (hτ0 : ∀ S, 0 ≤ τ S) (hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R)
    (hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0) :
    ∀ z₀ : ℂ, ‖z₀‖ = 1 → z₀ ≠ 1 → ∃ r > 0, ∃ g : ℂ → V → ℂ, AnalyticOnNhd ℂ g (ball z₀ r) ∧
      EqOn (fun z => F.treeFunction (ρ * z)) g (ball z₀ r ∩ ball 0 1) := by
  have hsol : ∀ z, ‖z‖ ≤ ρ → F.treeFunction z = z • F.evalComplex (F.treeFunction z) :=
    fun z hz => (treeFunction_eq_smul_evalComplex hρ.le hτ0 hsup hz).1
  refine Complex.exists_local_extension_comp_ofReal_mul hρ fun z₀ hz₀ hz₀ρ => ?_
  obtain ⟨ψ, hψa, -, -, hψuniq⟩ :=
    exists_analyticAt_eq_smul_evalComplex (hsol z₀ hz₀.le) (hcirc z₀ hz₀ hz₀ρ)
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

/-- **The tree function on a Δ-domain, with its singular expansion.** At a simple critical point
`(ρ, τ)` with `1 − z 𝔉′(y(z))` invertible at every other point of the circle `‖z‖ = ρ`, and for
every half-angle `0 < θ < π/2`, `z ↦ y(ρ z)` extends to `G` analytic on `Complex.deltaDomain R₂ θ`
for some `R₂ > 1`, with `G_R(z) = τ_R − s v_R √(1 − z) + O(1 − z)` at `1` for every `R`,
`s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`. -/
theorem exists_analyticOnNhd_deltaDomain_isBigO_treeFunction_of_bordered {ρ : ℝ} {τ : V → ℝ}
    {N : Set V} {ℓ v : V → ℝ} (hP : F.IsSimpleCriticalPoint ρ τ N ℓ v)
    (hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ G : ℂ → V → ℂ, AnalyticOnNhd ℂ G (Complex.deltaDomain R₂ θ) ∧
      EqOn G (fun z => F.treeFunction (ρ * z)) (ball 0 1) ∧
      ∀ R, (fun z => G z R - ((τ R : ℂ) -
        ((Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v R : ℝ) : ℂ) *
          Complex.sqrt (1 - z))) =O[𝓝[Complex.deltaDomain R₂ θ] 1] fun z => 1 - z := by
  obtain ⟨hρ, hτ, hfix, -, -, -, -, hvpos, -, -, -, hHpos, hEpos, -⟩ := id hP
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨r, hr, h, hha, hh0, -, r', hr', -, hg, hfg⟩ :=
    exists_sqrt_continuation_treeFunction_of_bordered hP
  set c : ℝ := Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) with hc
  set g : ℂ → V → ℂ := fun z => (fun S => (τ S : ℂ)) +
    Complex.sqrt (1 - z / ρ) • h (Complex.sqrt (1 - z / ρ)) with hgdef
  have hw : Tendsto (fun z : ℂ => 1 - z / ρ) (𝓝 (ρ : ℂ)) (𝓝 0) := by
    have hcz : Continuous fun z : ℂ => 1 - z / (ρ : ℂ) := by fun_prop
    exact hcz.tendsto' _ _ (by simp [hρC])
  have hO : ∀ R, (fun z => g z R - ((τ R : ℂ) - ((c * v R : ℝ) : ℂ) *
      Complex.sqrt (1 - z / ρ))) =O[𝓝 (ρ : ℂ)] fun z => 1 - z / ρ := fun R => by
    have hd : DifferentiableAt ℂ (fun u => h u R) 0 :=
      ((analyticAt_pi_iff.1 (hha 0 (mem_ball_self hr))) R).differentiableAt
    refine (Complex.isBigO_sqrt_mul_sub hw hd).congr' (Eventually.of_forall fun z => ?_)
      EventuallyEq.rfl
    have h0R : h 0 R = -((c : ℂ) * v R) := congrFun hh0 R
    simp only [hgdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0R]
    push_cast
    ring
  set A : Set ℂ := {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} with hA
  have hAo : IsOpen A := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨hg₁, hfg₁⟩ := Complex.notch_extension_comp_ofReal_mul (θ := θ) hρ
    (hg.mono fun z hz => ⟨hz.1, Complex.one_sub_div_mem_slitPlane hρ hz.2⟩)
    (hfg.mono (inter_subset_inter_left _ inter_subset_left))
  have hf : AnalyticOnNhd ℂ (fun z => F.treeFunction (ρ * z)) (ball 0 1) := by
    intro z hz
    refine (analyticOnNhd_treeFunction hτ0 hsup _ ?_).comp (analyticAt_const.mul analyticAt_id)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  obtain ⟨R₂, hR₂, G, hG, hGf⟩ := Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions hf
    (exists_local_extension_of_det_ne_zero hρ hτ0 hsup hcirc)
    (div_pos hr' hρ) hθ0 hθ hg₁ hfg₁
  have hθπ : θ < Real.pi := by linarith [Real.pi_pos]
  set r₀ := min (r' / ρ) (min (R₂ - 1) 1) with hr₀
  have hr₀ : 0 < r₀ := lt_min (div_pos hr' hρ) (lt_min (by linarith) one_pos)
  have hr₀R : r₀ ≤ R₂ - 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀1 : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set S := ball (1 : ℂ) r₀ ∩ A with hS
  have hSΔ : S ⊆ Complex.deltaDomain R₂ θ := by
    rintro z ⟨hz1, hz2⟩
    refine (Complex.mem_deltaDomain_iff hθ0 hθπ).2 ⟨?_, hz2⟩
    rw [mem_ball, dist_eq_norm] at hz1
    calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + 1 := by simpa using norm_add_le (z - 1) 1
      _ < R₂ := by linarith
  have hSN : S ⊆ ball 1 (r' / ρ) ∩ A :=
    inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
  have hz₀ : (1 - (r₀ / 2 : ℝ) : ℂ) ∈ S ∩ ball 0 1 := by
    have hn : ‖((r₀ / 2 : ℝ) : ℂ)‖ = r₀ / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
      linarith
    · simp only [hA, mem_ofPred_eq, sub_sub_cancel_left, norm_neg, hn, Complex.neg_re,
        Complex.ofReal_re]
      nlinarith
    · rw [mem_ball_zero_iff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hGg : EqOn G (fun z => g (ρ * z)) S := by
    refine (hG.mono hSΔ).eqOn_of_preconnected_of_eventuallyEq (hg₁.mono hSN)
      ((Complex.starConvex_ball_inter_notch hr₀ hcos.le).isPathConnected
        hz₀.1).isConnected.isPreconnected hz₀.1 ?_
    filter_upwards [(isOpen_ball.inter hAo).inter isOpen_ball |>.mem_nhds hz₀] with z hz
    rw [hGf hz.2]
    exact hfg₁ ⟨hSN hz.1, hz.2⟩
  have hk : Tendsto (fun z : ℂ => (ρ : ℂ) * z) (𝓝 1) (𝓝 (ρ : ℂ)) := by
    have hcz : Continuous fun z : ℂ => (ρ : ℂ) * z := by fun_prop
    exact hcz.tendsto' _ _ (by simp)
  have hsimp : ∀ z : ℂ, 1 - (ρ : ℂ) * z / ρ = 1 - z := fun z => by
    rw [mul_div_cancel_left₀ _ hρC]
  refine ⟨R₂, hR₂, G, hG, hGf, fun R => ?_⟩
  have hO₂ : (fun z => g (ρ * z) R - ((τ R : ℂ) - ((c * v R : ℝ) : ℂ) * Complex.sqrt (1 - z)))
      =O[𝓝 1] fun z => 1 - z :=
    ((hO R).comp_tendsto hk).congr' (Eventually.of_forall fun z => by
      simp only [Function.comp_apply, hsimp]) (Eventually.of_forall fun z => by
      simp only [Function.comp_apply, hsimp])
  refine (hO₂.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [inter_mem_nhdsWithin (Complex.deltaDomain R₂ θ) (ball_mem_nhds (1 : ℂ) hr₀)]
    with z hz
  rw [hGg ⟨hz.2, ((Complex.mem_deltaDomain_iff hθ0 hθπ).1 hz.1).2⟩]

/-- **The size law at a simple critical point, rescaled**: for `R ∉ N`,
`[zⁿ] y_R ρⁿ ~ s v_R / (2√π) · n^{−3/2}`, where `s = √(2 ℓ·𝔉(τ) / ℓ·𝔉″(τ)[v, v])`, given
`1 − z 𝔉′(y(z))` invertible at every other point of the circle `‖z‖ = ρ`. -/
theorem isEquivalent_treeCoeff_mul_pow_of_bordered {ρ : ℝ} {τ : V → ℝ} {N : Set V}
    {ℓ v : V → ℝ} (hP : F.IsSimpleCriticalPoint ρ τ N ℓ v)
    (hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0)
    {R : V} (hR : R ∉ N) :
    IsEquivalent atTop (fun n : ℕ => F.treeCoeff R n * ρ ^ n)
      (fun n : ℕ => Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v R /
        (2 * Real.sqrt Real.pi) * (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨hρ, hτ, hfix, -, -, -, -, hvpos, -, -, -, hHpos, hEpos, -⟩ := id hP
  have hτ0 : ∀ S, 0 ≤ τ S := fun S => (hτ S).le
  have hsup : ∀ R, ρ * F.evalReal τ R ≤ τ R := fun R => (hfix R).le
  set c := Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) with hc
  have hcpos : 0 < c := by
    exact Real.sqrt_pos.2 (by positivity)
  have hθ0 : 0 < Real.pi / 4 := by positivity
  have hθ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨R₂, hR₂, G, hG, hGf, hO⟩ :=
    exists_analyticOnNhd_deltaDomain_isBigO_treeFunction_of_bordered hP hcirc hθ0 hθ
  have hGR : AnalyticOnNhd ℂ (fun z => G z R) (Complex.deltaDomain R₂ (Real.pi / 4)) :=
    fun z hz => (analyticAt_pi_iff.1 (hG z hz)) R
  have h := Complex.isEquivalent_seriesCoeff_of_isBigO_sqrt hR₂ hθ0 hθ
    (Complex.ofReal_ne_zero.2 (mul_pos hcpos (hvpos R hR)).ne') hGR (hO R)
  have hcoeff : ∀ n, seriesCoeff (fun z => G z R) 0 n = ((F.treeCoeff R n * ρ ^ n : ℝ) : ℂ) := by
    intro n
    have hps := (hasFPowerSeriesOnBall_treeFunction hρ hτ0 hsup R).hasFPowerSeriesAt
    rw [seriesCoeff_congr (Filter.eventually_of_mem (ball_mem_nhds 0 one_pos)
        fun z hz => congrFun (hGf hz) R) n,
      seriesCoeff_comp_mul' hps.analyticAt, seriesCoeff_eq hps,
      FormalMultilinearSeries.coeff_ofScalars]
    push_cast
    ring
  set a : ℕ → ℝ := fun n => F.treeCoeff R n * ρ ^ n with ha
  set b : ℕ → ℝ := fun n => c * v R / (2 * √Real.pi) * (n : ℝ) ^ (-(3 / 2) : ℝ) with hb
  have hC : IsEquivalent atTop (fun n => (a n : ℂ)) fun n => (b n : ℂ) := by
    refine (h.congr_left (.of_forall fun n => hcoeff n)).congr_right (.of_forall fun n => ?_)
    simp only [hb]
    push_cast
    ring
  refine IsLittleO.isEquivalent ?_
  have h1 : (a - b) =O[atTop] ((fun n => (a n : ℂ)) - fun n => (b n : ℂ)) :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp [← Complex.ofReal_sub])
  have h2 : (fun n => (b n : ℂ)) =O[atTop] b :=
    IsBigO.of_bound 1 (.of_forall fun n => by simp)
  exact h1.trans_isLittleO (hC.isLittleO.trans_isBigO h2)

/-- **The size law at a simple critical point** (the reducible form of Drmota–Lalley–Woods): for
every `R ∉ N`, `[zⁿ] y_R ~ v_R √(ℓ·𝔉(τ) / (2π ℓ·𝔉″(τ)[v, v])) · n^{−3/2} · ρ^{−n}`, given
`1 − z 𝔉′(y(z))` invertible at every other point of the circle `‖z‖ = ρ`. -/
theorem isEquivalent_treeCoeff_of_bordered {ρ : ℝ} {τ : V → ℝ} {N : Set V} {ℓ v : V → ℝ}
    (hP : F.IsSimpleCriticalPoint ρ τ N ℓ v)
    (hcirc : ∀ z₀ : ℂ, ‖z₀‖ = ρ → z₀ ≠ ρ →
      (1 - z₀ • F.jacobianComplex (F.treeFunction z₀)).det ≠ 0)
    {R : V} (hR : R ∉ N) :
    Asymptotics.IsEquivalent Filter.atTop (fun n => F.treeCoeff R n)
      (fun n : ℕ => v R * Real.sqrt ((ℓ ⬝ᵥ F.evalReal τ) /
        (2 * Real.pi * (ℓ ⬝ᵥ F.hessian τ v))) * (n : ℝ) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ ^ n) := by
  obtain ⟨hρ, hτ, hfix, -, -, -, -, hvpos, -, -, -, hHpos, hEpos, -⟩ := id hP
  have hconst : Real.sqrt (2 * (ℓ ⬝ᵥ F.evalReal τ) / (ℓ ⬝ᵥ F.hessian τ v)) * v R /
      (2 * Real.sqrt Real.pi) = v R * Real.sqrt ((ℓ ⬝ᵥ F.evalReal τ) /
        (2 * Real.pi * (ℓ ⬝ᵥ F.hessian τ v))) := by
    have h4 : 2 * Real.sqrt Real.pi = Real.sqrt (4 * Real.pi) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4, mul_div_right_comm, ← Real.sqrt_div' _ (by positivity), mul_comm]
    congr 2
    ring
  refine ((isEquivalent_treeCoeff_mul_pow_of_bordered hP hcirc hR).mul
    (IsEquivalent.refl (u := fun n : ℕ => ρ⁻¹ ^ n))).congr_left (.of_forall fun n => ?_)
    |>.congr_right (.of_forall fun n => ?_)
  · simp only [Pi.mul_apply]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
  · simp only [Pi.mul_apply, hconst]

end MonotonePolySystem
