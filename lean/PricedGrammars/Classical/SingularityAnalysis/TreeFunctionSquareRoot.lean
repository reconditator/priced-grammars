/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.RCLike.Sqrt
public import PricedGrammars.Classical.ContourIntegral.DeltaContour
public import PricedGrammars.Classical.SingularityAnalysis.TreeFunction
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.Polynomial
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.SingularityAnalysis.DeltaGluing
import PricedGrammars.Classical.SingularityAnalysis.TreeFunctionCircle

/-!
# The square-root singularity of the tree function

Let `Φ` be a real polynomial with nonnegative coefficients and `Φ(0) = φ₀ > 0`, let `τ > 0` solve
the characteristic equation `Φ(τ) = τ Φ′(τ)`, and let `ρ Φ(τ) = τ`. At `(z, w) = (ρ, τ)` the tree
equation `w = z Φ(w)` has a vanishing first `w`-derivative, `1 − ρ Φ′(τ) = 0`, and a nonzero second
one, `Φ″(τ) > 0`: the tree function `y = Polynomial.treeFunction Φ` has a square-root singularity at
`ρ` (singular inversion). This module proves it. In the coordinates `z = ρ (1 − u²)`, `w = τ + u h`,
the tree equation divided by `ρ u²` becomes `h² q(u h) = Φ(τ + u h)`, with `q` the polynomial of the
second-order Taylor remainder of `Φ` at `τ` (`q(0) = Φ″(τ)/2`); the analytic implicit function
theorem solves it for `h(u)` near `h(0) = −√(2 Φ(τ)/Φ″(τ))`. Then
`g(z) = τ + √(1 − z/ρ) h(√(1 − z/ρ))` continues `y` into a ball about `ρ` slit along `[ρ, ∞)`; with
the circle continuations of `PricedGrammars/Classical/SingularityAnalysis/TreeFunctionCircle.lean`
and the gluing lemma `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`, the rescaled
tree function `z ↦ y(ρ z)` is, for aperiodic `Φ`, analytic on a Δ-domain, with
`y = τ − c √(1 − z/ρ) + O(1 − z/ρ)` at the singularity, `c = √(2 Φ(τ)/Φ″(τ))`.

## Main results

Standing hypotheses of the tree results: `∀ n, 0 ≤ Φ.coeff n`, `0 < Φ.coeff 0`, `0 < τ`,
`Φ.eval τ = τ * (derivative Φ).eval τ`, `ρ * Φ.eval τ = τ`; the Δ-domain results add
aperiodicity `Φ.support.gcd id = 1` and a half-angle `0 < θ < π/2`.

* `Polynomial.exists_puiseux_branch` — **the Puiseux branch**: `r > 0` and `h` analytic on
  `ball 0 r` with `h(0) = −√(2 Φ(τ)/Φ″(τ))` such that `w(u) = τ + u h(u)` solves
  `w = ρ (1 − u²) Φ(w)` for `‖u‖ < r`, and is the only solution `τ + u k` with `0 < ‖u‖ < r`,
  `‖k − h(0)‖ < r`.
* `Polynomial.exists_sqrt_continuation_treeFunction` — **the continuation**: with that `h`, the
  function `g(z) = τ + √(1 − z/ρ) h(√(1 − z/ρ))` (principal square root) is analytic on
  `ball ρ r'` minus the ray `[ρ, ∞)` (the points with `1 − z/ρ` in the slit plane) and equals
  `y` on `ball ρ r' ∩ ball 0 ρ`, for some `r' > 0`.
* `Polynomial.exists_notch_extension_treeFunction`,
  `Polynomial.exists_notch_extension_treeFunction_comp_ofReal_mul` — the same continuation on the
  notched balls `‖z − ρ‖ < r'`, `(z − ρ).re < ‖z − ρ‖ cos θ` (every `θ`), and rescaled to `1`:
  the hypothesis at `1` of `Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`.
* `Polynomial.exists_analyticOnNhd_deltaDomain_treeFunction` — **the tree function on a
  Δ-domain**: for every `0 < θ < π/2` there are `R₂ > 1` and `F` analytic on
  `Complex.deltaDomain R₂ θ` with `F = y(ρ ·)` on the open unit disc.
* `Polynomial.exists_sqrt_expansion_treeFunction`, `Polynomial.isBigO_treeFunction_sub_sqrt`,
  `Polynomial.exists_analyticOnNhd_deltaDomain_isBigO_treeFunction` — **the singular expansion**
  `τ − c √(1 − z/ρ) + O(1 − z/ρ)`: for the continuation `g` as `z → ρ`; for `y` itself as
  `z → ρ` inside `‖z‖ < ρ`; and for the Δ-domain extension `F` as `z → 1` in the Δ-domain (in
  the rescaled variable, `τ − c √(1 − z) + O(1 − z)`).
* Supporting lemmas: the second-order Taylor expansion `Polynomial.aeval_ofReal_add_eq_taylor`,
  `Polynomial.eval_add_eq_taylor` with `Polynomial.coeff_zero_divX_divX_taylor`
  (`q(0) = Φ″(t)/2`); `Polynomial.eval_pos_of_coeff_pos`,
  `Polynomial.eval_derivative_derivative_pos` (`Φ″(τ) > 0`); the tree equation in Puiseux
  coordinates `Polynomial.mul_aeval_sub_eq_puiseux`; on the principal square root
  `Complex.norm_sqrt` (`‖√w‖ = √‖w‖`), `Complex.analyticAt_sqrt` (analytic on the slit plane),
  `Complex.isBigO_sqrt_mul_sub`; on notched balls `Complex.one_sub_div_mem_slitPlane` (a notched
  ball about `ρ` misses `[ρ, ∞)`), `Complex.notch_extension_comp_ofReal_mul` (rescaling `ρ ↦ 1`)
  and `Complex.starConvex_ball_inter_notch` (a notched ball with `cos θ ≥ 0` is star-shaped); at
  the singularity `ρ`, `Complex.sqrt_one_sub_ofReal_div`, `Complex.norm_sqrt_one_sub_div_lt`,
  `Real.mul_sq_sqrt_one_sub_div`, `Real.tendsto_sqrt_one_sub_div`,
  `Complex.analyticOnNhd_sqrt_smul_comp_slitBall` (`√(1 − z/ρ) • h(√(1 − z/ρ))` is analytic on a
  slit ball) and `Complex.eqOn_ball_inter_ball_of_eventually_ofReal` (equality at the reals close
  below `ρ` gives equality on `ball ρ r ∩ ball 0 ρ`).

## Modeling decisions

* The square root is Mathlib's principal `Complex.sqrt` (`w ^ (1/2)`), analytic off the ray
  `(−∞, 0]`; `√(1 − z/ρ)` is therefore analytic off `[ρ, ∞)`, which every notched ball about `ρ`
  excludes, whatever its half-angle.
* The branch is fixed by its value `h(0) = −√(2 Φ(τ)/Φ″(τ))`, and identified with the tree
  function on the real segment below `ρ`: there `y(x) ∈ [0, τ]` and `u = √(1 − x/ρ) > 0`, so
  `k = (y(x) − τ)/u ≤ 0` solves `k² q(u k) = Φ(y(x))`, hence `k = −√(Φ(y)/q(y − τ)) → h(0)`
  as `x → ρ⁻` (continuity of `y` at `ρ`, `y(ρ) = τ`); the uniqueness clause of the implicit
  function then gives `g = y` near `ρ⁻`, and the identity theorem on the convex set
  `ball ρ r' ∩ ball 0 ρ` gives it on all of it.
* The disc part of a notched ball about `ρ` with `θ < π/2` is the disc part of the whole ball,
  so agreement is stated on `ball ρ r' ∩ ball 0 ρ`, which contains every notched disc part.
* The `O`-statements are Mathlib's `IsBigO`; the one for the continuation `g` is along the full
  neighbourhood filter of `ρ` (it is an identity of norms that also holds across the slit, where
  `g` is defined but is not the continuation); the one for `y` is along `𝓝[ball 0 ρ] ρ`, and the
  one for `F` along `𝓝[deltaDomain R₂ θ] 1`.
* As in the circle module, `τ` and `ρ` are hypotheses with their defining equations; existence
  and uniqueness of `τ` are `Polynomial.exists_eval_eq_mul_eval_derivative` and
  `Polynomial.eq_of_eval_eq_mul_eval_derivative`. Nonlinearity of `Φ` is not a hypothesis: it
  follows from the characteristic equation and `φ₀ > 0`.

## Scope

* Polynomial `Φ` only.
* The radii `r`, `r'`, `R₂` are not quantified, and the `O`-constants are not given.
* The coefficient asymptotics `[zⁿ] y ~ c ρ⁻ⁿ n^{−3/2} / (2√π)` are not derived here: the
  expansion is local at the singularity, while the Δ-domain transfer theorems of
  `PricedGrammars.Classical.SingularityAnalysis.DeltaTransferGeneral` take a bound
  `‖f z‖ ≤ C ‖1 − z‖ ^ (−α)` with `α ≥ 0` on the whole Δ-domain, which does not reach the
  `O(1 − z)` remainder.
* Aperiodicity is used only through the circle continuations (the Δ-domain results); the
  Puiseux branch, the continuation at `ρ` and the expansions inside the disc do not assume it.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.6 (singular inversion) and §VII.3.
* A. Meir, J. W. Moon, *On the altitude of nodes in random trees*, Canad. J. Math. 30 (1978).

## Tags

tree function, square-root singularity, singular inversion, Puiseux expansion, implicit function
theorem, Δ-domain, singularity analysis
-/

@[expose] public section

open Asymptotics Filter Finset Metric Set
open scoped Topology

noncomputable section

namespace Complex

/-- The modulus of the principal square root: `‖√w‖ = √‖w‖`. -/
theorem norm_sqrt (w : ℂ) : ‖Complex.sqrt w‖ = √‖w‖ := by
  rw [Complex.sqrt, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
    Real.sqrt_eq_rpow, one_div]

/-- The principal square root is analytic on the slit plane. -/
theorem analyticAt_sqrt {w : ℂ} (hw : w ∈ slitPlane) : AnalyticAt ℂ Complex.sqrt w := by
  unfold Complex.sqrt
  exact analyticAt_id.cpow analyticAt_const hw

/-- A notched set `(z − ρ).re < ‖z − ρ‖ cos θ` about `ρ > 0` misses the ray `[ρ, ∞)`, so
`1 − z/ρ` lies in the slit plane there (any `θ`). -/
theorem one_sub_div_mem_slitPlane {ρ θ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : (z - ρ).re < ‖z - ρ‖ * Real.cos θ) : 1 - z / ρ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra! h
  obtain ⟨hre, him⟩ := h
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hre' : (1 - z / ρ).re = 1 - z.re / ρ := by simp [div_ofReal_re]
  have him' : (1 - z / ρ).im = -(z.im / ρ) := by simp [div_ofReal_im]
  rw [hre'] at hre
  rw [him', neg_eq_zero, div_eq_zero_iff] at him
  have hzi : z.im = 0 := him.resolve_right hρ.ne'
  have hzr : ρ ≤ z.re := by
    have h1 : 1 ≤ z.re / ρ := by linarith
    exact (one_le_div hρ).1 h1
  have hn : ‖z - ρ‖ = (z - ρ).re := by
    have : z - ρ = ((z.re - ρ : ℝ) : ℂ) := by
      apply ext <;> simp [hzi]
    rw [this, norm_real, Real.norm_of_nonneg (by linarith), ofReal_re]
  rw [hn] at hz
  have hc := Real.cos_le_one θ
  have h0 : 0 ≤ (z - ρ).re := by simp; linarith
  nlinarith

/-- **Rescaling a notched ball.** A continuation `g` of `f` on the notched ball
`‖z − ρ‖ < r`, `(z − ρ).re < ‖z − ρ‖ cos θ` about `ρ > 0` (agreeing with `f` on its part in
`‖z‖ < ρ`) gives the continuation `z ↦ g(ρ z)` of `z ↦ f(ρ z)` on the notched ball of radius
`r / ρ` about `1`, with the same `θ` (agreeing on its part in the unit disc). -/
theorem notch_extension_comp_ofReal_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {ρ r θ : ℝ} (hρ : 0 < ρ)
    (hg : AnalyticOnNhd ℂ g (ball (ρ : ℂ) r ∩ {z | (z - ρ).re < ‖z - ρ‖ * Real.cos θ}))
    (hfg : EqOn f g (ball (ρ : ℂ) r ∩ {z | (z - ρ).re < ‖z - ρ‖ * Real.cos θ} ∩ ball 0 ρ)) :
    AnalyticOnNhd ℂ (fun z => g (ρ * z))
        (ball 1 (r / ρ) ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ}) ∧
      EqOn (fun z => f (ρ * z)) (fun z => g (ρ * z))
        (ball 1 (r / ρ) ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} ∩ ball 0 1) := by
  have hnorm : ∀ z : ℂ, ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := fun z => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
  have hsub : ∀ z : ℂ, (ρ : ℂ) * z - ρ = ρ * (z - 1) := fun z => by ring
  have hmaps : ∀ z ∈ ball 1 (r / ρ) ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ},
      (ρ : ℂ) * z ∈ ball (ρ : ℂ) r ∩ {z | (z - ρ).re < ‖z - ρ‖ * Real.cos θ} := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hsub, hnorm]
      rw [mem_ball, dist_eq_norm, lt_div_iff₀ hρ] at hz1
      linarith
    · simp only [mem_ofPred_eq] at hz2 ⊢
      rw [hsub, hnorm, re_ofReal_mul]
      nlinarith
  refine ⟨fun z hz => (hg _ (hmaps z hz)).comp (analyticAt_const.mul analyticAt_id),
    fun z hz => hfg ⟨hmaps z hz.1, ?_⟩⟩
  rw [mem_ball_zero_iff, hnorm]
  have := mem_ball_zero_iff.1 hz.2
  nlinarith

/-- A function `h` differentiable at `0`, read at the square root of a quantity `w → 0`: the
remainder `√w (h(√w) − h(0))` is `O(w)`. -/
theorem isBigO_sqrt_mul_sub {α : Type*} {l : Filter α} {w : α → ℂ} (hw : Tendsto w l (𝓝 0))
    {h : ℂ → ℂ} (hd : DifferentiableAt ℂ h 0) :
    (fun x => Complex.sqrt (w x) * (h (Complex.sqrt (w x)) - h 0)) =O[l] w := by
  have hs : Tendsto (fun x => Complex.sqrt (w x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_sqrt]
    have := (tendsto_zero_iff_norm_tendsto_zero.1 hw).sqrt
    rwa [Real.sqrt_zero] at this
  have h1 := hd.isBigO_sub.comp_tendsto hs
  have h2 := (isBigO_refl (fun x => Complex.sqrt (w x)) l).mul h1
  refine h2.trans (isBigO_of_le l fun x => ?_)
  simp only [Function.comp_apply, sub_zero, norm_mul, norm_sqrt]
  rw [Real.mul_self_sqrt (norm_nonneg _)]

/-- A notched ball `‖z − 1‖ < r`, `(z − 1).re < ‖z − 1‖ cos θ` with `r > 0` and `cos θ ≥ 0` is
star-shaped about the point `1 − r/2` of its axis. -/
theorem starConvex_ball_inter_notch {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ Real.cos θ) :
    StarConvex ℝ (1 - (r / 2 : ℝ) : ℂ)
      (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ}) := by
  rintro y ⟨hy1, hy2⟩ a b ha hb hab
  have hc1 : (1 - (r / 2 : ℝ) : ℂ) ∈ ball (1 : ℂ) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith
  refine ⟨convex_ball (1 : ℂ) r hc1 hy1 ha hb hab, ?_⟩
  simp only [mem_ofPred_eq] at hy2 ⊢
  set v := y - 1 with hv
  have hw : a • (1 - (r / 2 : ℝ) : ℂ) + b • y - 1 = (b : ℂ) * v - ((a * (r / 2) : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.real_smul, hv]
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    push_cast
    linear_combination this
  rw [hw]
  set t := a * (r / 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have hre : ((b : ℂ) * v - (t : ℂ)).re = b * v.re - t := by simp
  have hnorm : ‖(b : ℂ) * v‖ ≤ ‖(b : ℂ) * v - (t : ℂ)‖ + t := by
    have := norm_sub_norm_le ((b : ℂ) * v) ((b : ℂ) * v - (t : ℂ))
    rw [sub_sub_cancel, norm_real, Real.norm_of_nonneg ht0] at this
    linarith
  rw [norm_mul, norm_real, Real.norm_of_nonneg hb] at hnorm
  rw [hre]
  rcases hb.lt_or_eq with hb0 | hb0
  · have h1 : b * v.re < b * ‖v‖ * Real.cos θ := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hy2 hb0
    have hc1 := Real.cos_le_one θ
    nlinarith [mul_le_mul_of_nonneg_right hnorm hθ, mul_nonneg ht0 (sub_nonneg.2 hc1)]
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_mul, ofReal_zero, zero_sub, norm_neg, norm_real]
    rw [Real.norm_of_nonneg ht0]
    nlinarith [mul_nonneg ht0 hθ]

/-- `√(1 − x/ρ)` taken in `ℂ` at a real `x ≤ ρ`, `ρ > 0`, is the real square root. -/
theorem sqrt_one_sub_ofReal_div {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≤ ρ) :
    Complex.sqrt (1 - (x : ℂ) / ρ) = (√(1 - x / ρ) : ℂ) := by
  have h : 0 ≤ 1 - x / ρ := sub_nonneg.2 ((div_le_one hρ).2 hx)
  rw [show (1 : ℂ) - (x : ℂ) / ρ = ((1 - x / ρ : ℝ) : ℂ) by push_cast; rfl,
    Complex.sqrt_of_nonneg (Complex.zero_le_real.2 h), Complex.ofReal_re]

/-- On the ball `‖z − ρ‖ < ρ r²`, with `r > 0`, one has `‖√(1 − z/ρ)‖ < r`. -/
theorem norm_sqrt_one_sub_div_lt {ρ r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (ρ : ℂ) (ρ * r ^ 2)) : ‖Complex.sqrt (1 - z / ρ)‖ < r := by
  have hρ : 0 < ρ := pos_of_mul_pos_left (pos_of_mem_ball hz) (sq_nonneg r)
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : ‖1 - z / ρ‖ = ‖z - ρ‖ / ρ := by
    rw [show (1 : ℂ) - z / ρ = -((z - ρ) / ρ) by
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      field_simp; ring, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [Complex.norm_sqrt, h1, Real.sqrt_lt' hr, div_lt_iff₀ hρ, mul_comm]
  exact hz

/-- For `r > 0` and `h` analytic on `ball 0 r`, the function `z ↦ √(1 − z/ρ) • h(√(1 − z/ρ))`
(principal square root) is analytic on `ball ρ (ρ r²)` slit along `[ρ, ∞)`. -/
theorem analyticOnNhd_sqrt_smul_comp_slitBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ r : ℝ} (hr : 0 < r) {h : ℂ → E}
    (hh : AnalyticOnNhd ℂ h (ball 0 r)) :
    AnalyticOnNhd ℂ (fun z => Complex.sqrt (1 - z / ρ) • h (Complex.sqrt (1 - z / ρ)))
      (ball (ρ : ℂ) (ρ * r ^ 2) ∩ {z | 1 - z / ρ ∈ slitPlane}) := by
  intro z hz
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1 - z / (ρ : ℂ)) z := by fun_prop
  have hsa : AnalyticAt ℂ (fun z => Complex.sqrt (1 - z / (ρ : ℂ))) z :=
    AnalyticAt.comp (g := Complex.sqrt) (f := fun z : ℂ => 1 - z / (ρ : ℂ))
      (analyticAt_sqrt hz.2) hlin
  exact hsa.smul ((hh _ (mem_ball_zero_iff.2 (norm_sqrt_one_sub_div_lt hr hz.1))).comp
    (f := fun z => Complex.sqrt (1 - z / (ρ : ℂ))) hsa)

/-- Two functions analytic on `ball ρ r ∩ ball 0 ρ` that agree at every real `x` close below `ρ`
agree on the whole intersection. -/
theorem eqOn_ball_inter_ball_of_eventually_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ r : ℝ} {f g : ℂ → E}
    (hf : AnalyticOnNhd ℂ f (ball (ρ : ℂ) r ∩ ball 0 ρ))
    (hg : AnalyticOnNhd ℂ g (ball (ρ : ℂ) r ∩ ball 0 ρ))
    (hfg : ∀ᶠ x : ℝ in 𝓝[<] ρ, f x = g x) : EqOn f g (ball (ρ : ℂ) r ∩ ball 0 ρ) := by
  intro z hz
  have hr : 0 < r := pos_of_mem_ball hz.1
  have hρ : 0 < ρ := pos_of_mem_ball hz.2
  have hI : Ioo (max 0 (ρ - r)) ρ ∈ 𝓝[<] ρ := Ioo_mem_nhdsLT (max_lt hρ (by linarith))
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (Filter.inter_mem hfg hI)
  have hx₀ : (l + ρ) / 2 ∈ Ioo l ρ := by
    have := mem_Iio.1 hl
    constructor <;> linarith
  have hmem : (((l + ρ) / 2 : ℝ) : ℂ) ∈ ball (ρ : ℂ) r ∩ ball 0 ρ := by
    have h := (hlsub hx₀).2
    have h0 : 0 < (l + ρ) / 2 := (le_max_left _ _).trans_lt h.1
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith [h.2])]
      linarith [(le_max_right _ _).trans_lt h.1]
    · rw [mem_ball_zero_iff, Complex.norm_of_nonneg h0.le]
      exact h.2
  have hfreq : ∃ᶠ z in 𝓝[≠] (((l + ρ) / 2 : ℝ) : ℂ), f z = g z := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 ((l + ρ) / 2), f x = g x :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀) fun x hx => (hlsub hx).1
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] ((l + ρ) / 2)) (𝓝[≠] (((l + ρ) / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx =>
          mem_compl_singleton_iff.2 (Complex.ofReal_injective.ne (mem_compl_singleton_iff.1 hx)))
    exact h2.frequently (h1.filter_mono nhdsWithin_le_nhds).frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hmem hfreq hz

end Complex

namespace Real

/-- For `ρ > 0` and `x ≤ ρ`, `ρ · √(1 − x/ρ)² = ρ − x`. -/
theorem mul_sq_sqrt_one_sub_div {ρ x : ℝ} (hρ : 0 < ρ) (hx : x ≤ ρ) :
    ρ * √(1 - x / ρ) ^ 2 = ρ - x := by
  rw [Real.sq_sqrt (sub_nonneg.2 ((div_le_one hρ).2 hx))]
  field_simp

/-- For `ρ ≠ 0`, `√(1 − x/ρ) → 0` as `x → ρ`. -/
theorem tendsto_sqrt_one_sub_div {ρ : ℝ} (hρ : ρ ≠ 0) :
    Tendsto (fun x : ℝ => √(1 - x / ρ)) (𝓝 ρ) (𝓝 0) := by
  have : Tendsto (fun x : ℝ => √(1 - x / ρ)) (𝓝 ρ) (𝓝 (√(1 - ρ / ρ))) :=
    ((continuous_const.sub (continuous_id.div_const ρ)).sqrt).tendsto ρ
  rwa [div_self hρ, sub_self, Real.sqrt_zero] at this

end Real

namespace Polynomial

variable {Φ : ℝ[X]} {ρ τ : ℝ}

/-- The second-order Taylor expansion of a real polynomial about a real point `t`, at a complex
increment `v`: `p(t + v) = p(t) + p′(t) v + v² q(v)` with the polynomial
`q = (taylor t p).divX.divX`. -/
theorem aeval_ofReal_add_eq_taylor (p : ℝ[X]) (t : ℝ) (v : ℂ) :
    aeval ((t : ℂ) + v) p = p.eval t + (derivative p).eval t * v +
      v ^ 2 * aeval v (taylor t p).divX.divX := by
  have h1 : aeval ((t : ℂ) + v) p = aeval v (taylor t p) := by
    rw [taylor_apply, aeval_comp]
    simp [add_comm]
  have h2 := divX_mul_X_add (taylor t p)
  have h3 := divX_mul_X_add (taylor t p).divX
  rw [h1]
  conv_lhs => rw [← h2, ← h3]
  simp only [map_add, map_mul, aeval_X, aeval_C, coeff_divX, taylor_coeff_zero, zero_add,
    taylor_coeff_one, Complex.coe_algebraMap]
  ring

/-- The second-order Taylor expansion of a real polynomial about `t` at a real increment `v`:
`p(t + v) = p(t) + p′(t) v + v² q(v)` with `q = (taylor t p).divX.divX`. -/
theorem eval_add_eq_taylor (p : ℝ[X]) (t v : ℝ) :
    p.eval (t + v) = p.eval t + (derivative p).eval t * v +
      v ^ 2 * ((taylor t p).divX.divX).eval v := by
  have h1 : p.eval (t + v) = (taylor t p).eval v := by rw [taylor_eval, add_comm]
  have h2 := divX_mul_X_add (taylor t p)
  have h3 := divX_mul_X_add (taylor t p).divX
  rw [h1]
  conv_lhs => rw [← h2, ← h3]
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX, taylor_coeff_zero, zero_add,
    taylor_coeff_one]
  ring

/-- The constant coefficient of `(taylor t p).divX.divX` is half the second derivative at `t`. -/
theorem coeff_zero_divX_divX_taylor (p : ℝ[X]) (t : ℝ) :
    ((taylor t p).divX.divX).coeff 0 = (derivative (derivative p)).eval t / 2 := by
  have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := 2)) p
  simp only [LinearMap.smul_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, Function.id_def] at h
  rw [coeff_divX, coeff_divX, taylor_coeff, ← h]
  simp [Nat.factorial]

/-- A real polynomial with nonnegative coefficients and some positive coefficient is positive at
every positive point. -/
theorem eval_pos_of_coeff_pos {p : ℝ[X]} (hp : ∀ n, 0 ≤ p.coeff n) {k : ℕ} (hk : 0 < p.coeff k)
    {x : ℝ} (hx : 0 < x) : 0 < p.eval x := by
  rw [eval_eq_sum_range]
  exact sum_pos' (fun i _ => mul_nonneg (hp i) (pow_nonneg hx.le i))
    ⟨k, mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk.ne')), mul_pos hk (pow_pos hx k)⟩

/-- `Φ″(x) > 0` at every `x > 0` when `Φ` has nonnegative coefficients and some `φₘ > 0`,
`m ≥ 2`. -/
theorem eval_derivative_derivative_pos (hΦ : ∀ n, 0 ≤ Φ.coeff n) {m : ℕ} (hm : 2 ≤ m)
    (hpos : 0 < Φ.coeff m) {x : ℝ} (hx : 0 < x) : 0 < (derivative (derivative Φ)).eval x := by
  refine eval_pos_of_coeff_pos (k := m - 2) (coeff_derivative_nonneg (coeff_derivative_nonneg hΦ))
    ?_ hx
  rw [coeff_derivative, coeff_derivative, show m - 2 + 1 + 1 = m by omega]
  exact mul_pos (mul_pos hpos (by positivity)) (by positivity)

/-- The tree equation in the Puiseux coordinates `z = ρ (1 − u²)`, `w = τ + u k`, where `ρ Φ(τ) = τ`
and `ρ Φ′(τ) = 1` (as at the characteristic point):
`ρ (1 − u²) Φ(τ + u k) − (τ + u k) = ρ u² (k² q(u k) − Φ(τ + u k))` with
`q = (taylor τ Φ).divX.divX`. -/
theorem mul_aeval_sub_eq_puiseux (hρτ : ρ * Φ.eval τ = τ) (hρ1 : ρ * (derivative Φ).eval τ = 1)
    (u k : ℂ) :
    (ρ : ℂ) * (1 - u ^ 2) * aeval ((τ : ℂ) + u * k) Φ - ((τ : ℂ) + u * k) =
      ρ * u ^ 2 * (k ^ 2 * aeval (u * k) (taylor τ Φ).divX.divX - aeval ((τ : ℂ) + u * k) Φ) := by
  have hA := aeval_ofReal_add_eq_taylor Φ τ (u * k)
  have h1 : (ρ : ℂ) * ((Φ.eval τ : ℝ) : ℂ) = τ := by exact_mod_cast hρτ
  have h2 : (ρ : ℂ) * (((derivative Φ).eval τ : ℝ) : ℂ) = 1 := by exact_mod_cast hρ1
  set A := aeval ((τ : ℂ) + u * k) Φ
  set B := aeval (u * k) (taylor τ Φ).divX.divX
  linear_combination (ρ : ℂ) * hA + h1 + u * k * h2

/-- **The Puiseux branch of the tree equation at the characteristic point** (singular inversion).
Let `Φ` have nonnegative coefficients, `φ₀ > 0`, and let `τ > 0`, `Φ(τ) = τ Φ′(τ)`,
`ρ Φ(τ) = τ`. There are `r > 0` and a function `h` analytic on `ball 0 r` with
`h(0) = −√(2 Φ(τ) / Φ″(τ))` such that `w(u) = τ + u h(u)` solves `w = ρ (1 − u²) Φ(w)` for
`‖u‖ < r`; and it is the only solution of the form `τ + u k` with `u ≠ 0`, `‖u‖ < r` and
`‖k − h(0)‖ < r`. -/
theorem exists_puiseux_branch (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    ∃ r > 0, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 r) ∧
      h 0 = -((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) ∧
      (∀ u ∈ ball (0 : ℂ) r,
        (τ : ℂ) + u * h u = ρ * (1 - u ^ 2) * aeval ((τ : ℂ) + u * h u) Φ) ∧
      ∀ u ∈ ball (0 : ℂ) r, ∀ k ∈ ball (h 0) r, u ≠ 0 →
        (τ : ℂ) + u * k = ρ * (1 - u ^ 2) * aeval ((τ : ℂ) + u * k) Φ → h u = k := by
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hchar
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
  have hρ : 0 < ρ := by
    by_contra! hρ
    nlinarith
  have hρ1 := mul_eval_derivative_eq_one hτ hchar hρτ
  have hd2 := eval_derivative_derivative_pos hΦ hm hpos hτ
  set Q := (taylor τ Φ).divX.divX with hQ
  have hq₀ : Q.coeff 0 = (derivative (derivative Φ)).eval τ / 2 := coeff_zero_divX_divX_taylor Φ τ
  set d := (derivative (derivative Φ)).eval τ with hd
  set c := √(2 * Φ.eval τ / d) with hc
  have hc2 : c ^ 2 = 2 * Φ.eval τ / d := Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  set h₀ : ℂ := -(c : ℂ) with hh₀
  set F : ℂ × ℂ → ℂ := fun p => p.2 ^ 2 * aeval (p.1 * p.2) Q - aeval ((τ : ℂ) + p.1 * p.2) Φ
    with hFdef
  have hF : AnalyticAt ℂ F ((0 : ℂ), h₀) :=
    ((analyticAt_snd.pow 2).mul ((analyticAt_fst.mul analyticAt_snd).aeval_polynomial Q)).sub
      ((analyticAt_const.add (analyticAt_fst.mul analyticAt_snd)).aeval_polynomial Φ)
  have hfun : (fun k => F (0, k)) = fun k => k ^ 2 * ((d / 2 : ℝ) : ℂ) - ((Φ.eval τ : ℝ) : ℂ) := by
    funext k
    simp only [hFdef, zero_mul, add_zero, aeval_ofReal_eq_eval, ← hq₀]
    rw [← coeff_zero_eq_aeval_zero']
    rfl
  have hF0 : F (0, h₀) = 0 := by
    have := congrFun hfun h₀
    have hr : c ^ 2 * (d / 2) - Φ.eval τ = 0 := by
      rw [hc2]
      field_simp
      ring
    rw [this, hh₀, neg_sq]
    exact_mod_cast hr
  have hJ : HasFDerivAt (fun k => F (0, k))
      (ContinuousLinearMap.toSpanSingleton ℂ (2 * h₀ * ((d / 2 : ℝ) : ℂ))) h₀ := by
    rw [hfun]
    have := ((hasDerivAt_pow 2 h₀).mul_const ((d / 2 : ℝ) : ℂ)).sub_const ((Φ.eval τ : ℝ) : ℂ)
    simpa using this.hasFDerivAt
  have hne : 2 * h₀ * ((d / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have : ((d / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : d / 2 ≠ 0)
    simp_all
  have hinv : (ContinuousLinearMap.toSpanSingleton ℂ (2 * h₀ * ((d / 2 : ℝ) : ℂ))).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne), by ext; simp⟩
  obtain ⟨ψ, hψa, hψ0, hψeq, hψuniq⟩ := hF.exists_implicitFunction hJ hinv
  rw [hF0] at hψeq hψuniq
  obtain ⟨ε₁, hε₁, hball₁⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hψa.eventually_analyticAt.and hψeq)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 hψuniq
  have hkey := mul_aeval_sub_eq_puiseux hρτ hρ1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ψ, fun u hu => (hball₁ u (ball_subset_ball
    (min_le_left _ _) hu)).1, hψ0, fun u hu => ?_, fun u hu k hk hu0 hk' => ?_⟩
  · have h := (hball₁ u (ball_subset_ball (min_le_left _ _) hu)).2
    have := hkey u (ψ u)
    rw [show F (u, ψ u) = (ψ u) ^ 2 * aeval (u * ψ u) Q - aeval ((τ : ℂ) + u * ψ u) Φ from rfl]
      at h
    rw [h, mul_zero, sub_eq_zero] at this
    exact this.symm
  · have hmem : (u, k) ∈ ball ((0 : ℂ), h₀) ε₂ := by
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_right _ _) hu,
        ball_subset_ball (min_le_right _ _) (hψ0 ▸ hk)⟩
    refine ((hball₂ _ hmem).1 ?_)
    have := hkey u k
    rw [← hk', sub_self] at this
    have hρu : (ρ : ℂ) * u ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (pow_ne_zero 2 hu0)
    exact (mul_eq_zero.1 this.symm).resolve_left hρu

/-- At a real `x` in `(0, ρ)`, with `Φ` of nonnegative coefficients, `τ ≥ 0` and `ρ Φ(τ) ≤ τ`,
the tree function `y` is real, lies in `[0, τ]` and solves `y = x Φ(y)`. -/
private theorem treeFunction_ofReal_re_mem_Icc_and_eq_mul_eval (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (hτ : 0 ≤ τ) (hρτ : ρ * Φ.eval τ ≤ τ) {x : ℝ} (hx : x ∈ Ioo 0 ρ) :
    Φ.treeFunction x = ((Φ.treeFunction x).re : ℂ) ∧ (Φ.treeFunction x).re ∈ Icc 0 τ ∧
      (Φ.treeFunction x).re = x * Φ.eval (Φ.treeFunction x).re := by
  obtain ⟨t, ht, hyt⟩ := exists_treeFunction_ofReal_eq hΦ hτ hρτ hx.1.le hx.2.le
  have h := treeFunction_eq_mul_aeval hΦ hτ hρτ
    ((Complex.norm_of_nonneg hx.1.le).trans_lt hx.2).le
  rw [hyt, aeval_ofReal_eq_eval] at h
  rw [hyt, Complex.ofReal_re]
  exact ⟨rfl, ht, by exact_mod_cast h⟩

/-- At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`, with nonnegative
coefficients and `φ₀ > 0`), `(Re y(x) − τ) / √(1 − x/ρ) → −√(2 Φ(τ)/Φ″(τ))` as `x ↑ ρ` along the
reals, `y` the tree function. -/
private theorem tendsto_re_treeFunction_sub_div_sqrt (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) :
    Tendsto (fun x : ℝ => ((Φ.treeFunction x).re - τ) / √(1 - x / ρ)) (𝓝[<] ρ)
      (𝓝 (-√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ))) := by
  obtain ⟨m, hm, hpos⟩ := exists_coeff_pos_of_eval_eq_mul_eval_derivative hΦ h0 hchar
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
  have hρ : 0 < ρ := by
    by_contra! hρ
    nlinarith
  have hρ1 := mul_eval_derivative_eq_one hτ hchar hρτ
  have hd2 := eval_derivative_derivative_pos hΦ hm hpos hτ
  set Q := (taylor τ Φ).divX.divX with hQ
  set d := (derivative (derivative Φ)).eval τ with hd
  have hQ0 : Q.eval 0 = d / 2 := by
    rw [← coeff_zero_eq_eval_zero]
    exact coeff_zero_divX_divX_taylor Φ τ
  set Y : ℝ → ℝ := fun x => (Φ.treeFunction x).re with hY
  set u : ℝ → ℝ := fun x => √(1 - x / ρ) with hu
  set H : ℝ → ℝ := fun x => (Y x - τ) / u x with hH
  have hI0 : Ioo 0 ρ ∈ 𝓝[<] ρ := Ioo_mem_nhdsLT hρ
  have hYeq : ∀ x ∈ Ioo 0 ρ, Φ.treeFunction x = (Y x : ℂ) ∧ Y x ∈ Icc 0 τ := fun x hx =>
    (treeFunction_ofReal_re_mem_Icc_and_eq_mul_eval hΦ hτ.le hρτ.le hx).imp_right And.left
  have hupos : ∀ x ∈ Ioo 0 ρ, 0 < u x := fun x hx =>
    Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one hρ).2 hx.2))
  have hu2 : ∀ x ∈ Ioo 0 ρ, ρ * u x ^ 2 = ρ - x := fun x hx =>
    Real.mul_sq_sqrt_one_sub_div hρ hx.2.le
  have hYfe : ∀ x ∈ Ioo 0 ρ, Y x = x * Φ.eval (Y x) := fun x hx =>
    (treeFunction_ofReal_re_mem_Icc_and_eq_mul_eval hΦ hτ.le hρτ.le hx).2.2
  have hHeq : ∀ x ∈ Ioo 0 ρ, H x ^ 2 * Q.eval (Y x - τ) = Φ.eval (Y x) := fun x hx => by
    have hT := eval_add_eq_taylor Φ τ (Y x - τ)
    rw [add_sub_cancel] at hT
    have hv : u x * H x = Y x - τ := by
      rw [hH]
      field_simp [(hupos x hx).ne']
    have hzero : ρ * u x ^ 2 * (H x ^ 2 * Q.eval (Y x - τ) - Φ.eval (Y x)) = 0 := by
      linear_combination (ρ * Q.eval (Y x - τ) * (u x * H x + (Y x - τ))) * hv - ρ * hT -
        hρτ - (Y x - τ) * hρ1 - Φ.eval (Y x) * hu2 x hx - hYfe x hx
    have hne : ρ * u x ^ 2 ≠ 0 := by have := hupos x hx; positivity
    exact sub_eq_zero.1 ((mul_eq_zero.1 hzero).resolve_left hne)
  have hHform : ∀ x ∈ Ioo 0 ρ, H x = -√(Φ.eval (Y x) / Q.eval (Y x - τ)) := fun x hx => by
    have hYp := eval_pos_of_coeff_zero_pos hΦ h0 (hYeq x hx).2.1
    have hHn : H x ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [(hYeq x hx).2.2]) (hupos x hx).le
    have hQp : 0 < Q.eval (Y x - τ) := by
      have h1 := hHeq x hx
      by_contra! hQn
      nlinarith [sq_nonneg (H x)]
    rw [← hHeq x hx, mul_div_cancel_right₀ _ hQp.ne', Real.sqrt_sq_eq_abs, abs_of_nonpos hHn,
      neg_neg]
  have hYlim : Tendsto Y (𝓝[<] ρ) (𝓝 τ) := by
    have hc := continuousOn_treeFunction hΦ hρ.le hτ.le hρτ.le (ρ : ℂ)
      (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ.le])
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] ρ) (𝓝[closedBall 0 ρ] (ρ : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset hI0 fun x hx => by
          change (x : ℂ) ∈ closedBall 0 ρ
          rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hx.1.le]
          exact hx.2.le)
    have := (Complex.continuous_re.tendsto _).comp (hc.tendsto.comp ht)
    rwa [Function.comp_def, treeFunction_ofReal_eq hΦ h0 hτ hchar hρτ, Complex.ofReal_re]
      at this
  change Tendsto H (𝓝[<] ρ) (𝓝 (-√(2 * Φ.eval τ / d)))
  have hQlim : Tendsto (fun x => Q.eval (Y x - τ)) (𝓝[<] ρ) (𝓝 (d / 2)) := by
    rw [← hQ0]
    have h' : Tendsto (fun x => Y x - τ) (𝓝[<] ρ) (𝓝 0) := by
      simpa using hYlim.sub_const τ
    exact (Q.continuous.tendsto 0).comp h'
  have hPlim : Tendsto (fun x => Φ.eval (Y x)) (𝓝[<] ρ) (𝓝 (Φ.eval τ)) :=
    (Φ.continuous.tendsto τ).comp hYlim
  have := ((hPlim.div hQlim (by positivity)).sqrt).neg
  rw [show Φ.eval τ / (d / 2) = 2 * Φ.eval τ / d by field_simp] at this
  exact this.congr' (Filter.mem_of_superset hI0 fun x hx => (hHform x hx).symm)

/-- **The square-root continuation of the tree function at its dominant singularity.** There is
a Puiseux branch `h` as in `Polynomial.exists_puiseux_branch` (analytic on `ball 0 r`,
`h(0) = −√(2 Φ(τ)/Φ″(τ))`, `τ + u h(u)` solving the equation) and `r' > 0` such that
`‖√(1 − z/ρ)‖ < r` on `ball ρ r'`, the function `g(z) = τ + √(1 − z/ρ) h(√(1 − z/ρ))`
(principal square root) is analytic on `ball ρ r'` slit along `[ρ, ∞)`, and `g` equals the tree
function `y` on the part of that ball in the open disc `‖z‖ < ρ`. Hypotheses: nonnegative
coefficients, `φ₀ > 0`, `τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`. -/
theorem exists_sqrt_continuation_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    ∃ r > 0, ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (ball 0 r) ∧
      h 0 = -((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) ∧
      (∀ u ∈ ball (0 : ℂ) r,
        (τ : ℂ) + u * h u = ρ * (1 - u ^ 2) * aeval ((τ : ℂ) + u * h u) Φ) ∧
      ∃ r' > 0, (∀ z ∈ ball (ρ : ℂ) r', ‖Complex.sqrt (1 - z / ρ)‖ < r) ∧
        AnalyticOnNhd ℂ
          (fun z => (τ : ℂ) + Complex.sqrt (1 - z / ρ) * h (Complex.sqrt (1 - z / ρ)))
          (ball (ρ : ℂ) r' ∩ {z | 1 - z / ρ ∈ Complex.slitPlane}) ∧
        EqOn Φ.treeFunction
          (fun z => (τ : ℂ) + Complex.sqrt (1 - z / ρ) * h (Complex.sqrt (1 - z / ρ)))
          (ball (ρ : ℂ) r' ∩ ball 0 ρ) := by
  have hΦτ := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
  have hρ : 0 < ρ := by
    by_contra! hρ
    nlinarith
  obtain ⟨r, hr, h, hha, hh0, hheq, huniq⟩ := exists_puiseux_branch hΦ h0 hτ hchar hρτ
  set s : ℂ → ℂ := fun z => Complex.sqrt (1 - z / ρ) with hs
  set g : ℂ → ℂ := fun z => (τ : ℂ) + s z * h (s z) with hg
  have hr' : 0 < ρ * r ^ 2 := by positivity
  have hsn : ∀ z ∈ ball (ρ : ℂ) (ρ * r ^ 2), ‖s z‖ < r := fun z hz =>
    Complex.norm_sqrt_one_sub_div_lt hr hz
  have hgan :
      AnalyticOnNhd ℂ g (ball (ρ : ℂ) (ρ * r ^ 2) ∩ {z | 1 - z / ρ ∈ Complex.slitPlane}) :=
    fun z hz =>
      analyticAt_const.add (Complex.analyticOnNhd_sqrt_smul_comp_slitBall hr hha z hz)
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
  have hyan : AnalyticOnNhd ℂ Φ.treeFunction U := fun z hz =>
    analyticOnNhd_treeFunction hΦ hτ.le hρτ.le z hz.2
  have hev : ∀ᶠ x : ℝ in 𝓝[<] ρ, g x = Φ.treeFunction x := by
    set Y : ℝ → ℝ := fun x => (Φ.treeFunction x).re with hY
    set u : ℝ → ℝ := fun x => √(1 - x / ρ) with hu
    set H : ℝ → ℝ := fun x => (Y x - τ) / u x with hH
    have hI0 : Ioo 0 ρ ∈ 𝓝[<] ρ := Ioo_mem_nhdsLT hρ
    have hYeq : ∀ x ∈ Ioo 0 ρ, Φ.treeFunction x = (Y x : ℂ) ∧ Y x ∈ Icc 0 τ := fun x hx =>
      (treeFunction_ofReal_re_mem_Icc_and_eq_mul_eval hΦ hτ.le hρτ.le hx).imp_right And.left
    have hupos : ∀ x ∈ Ioo 0 ρ, 0 < u x := fun x hx =>
      Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one hρ).2 hx.2))
    have hu2 : ∀ x ∈ Ioo 0 ρ, ρ * u x ^ 2 = ρ - x := fun x hx =>
      Real.mul_sq_sqrt_one_sub_div hρ hx.2.le
    have hYfe : ∀ x ∈ Ioo 0 ρ, Y x = x * Φ.eval (Y x) := fun x hx =>
      (treeFunction_ofReal_re_mem_Icc_and_eq_mul_eval hΦ hτ.le hρτ.le hx).2.2
    have hHlim : Tendsto H (𝓝[<] ρ)
        (𝓝 (-√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ))) :=
      tendsto_re_treeFunction_sub_div_sqrt hΦ h0 hτ hchar hρτ
    have hulim : Tendsto u (𝓝[<] ρ) (𝓝 0) :=
      (Real.tendsto_sqrt_one_sub_div hρ.ne').mono_left nhdsWithin_le_nhds
    have hHC : Tendsto (fun x => ((H x : ℝ) : ℂ)) (𝓝[<] ρ) (𝓝 (h 0)) := by
      have := (Complex.continuous_ofReal.tendsto _).comp hHlim
      rw [Complex.ofReal_neg] at this
      rw [hh0]
      exact this
    have huC : Tendsto (fun x => ((u x : ℝ) : ℂ)) (𝓝[<] ρ) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto _).comp hulim
      rwa [Complex.ofReal_zero] at this
    filter_upwards [hI0, hHC.eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
      huC.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with x hx0 hxH hxu
    have hsx : s x = (u x : ℂ) := Complex.sqrt_one_sub_ofReal_div hρ hx0.2.le
    have hv : u x * H x = Y x - τ := by
      rw [hH]
      field_simp [(hupos x hx0).ne']
    have huC0 : ((u x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hupos x hx0).ne'
    have heqn : (τ : ℂ) + (u x : ℂ) * (H x : ℂ) =
        ρ * (1 - (u x : ℂ) ^ 2) * aeval ((τ : ℂ) + (u x : ℂ) * (H x : ℂ)) Φ := by
      have h1 : (τ : ℂ) + (u x : ℂ) * (H x : ℂ) = (Y x : ℂ) := by
        rw [← Complex.ofReal_mul, hv]
        push_cast
        ring
      have h2 : (ρ : ℂ) * (1 - (u x : ℂ) ^ 2) = x := by
        have := hu2 x hx0
        have : (ρ : ℂ) * (u x : ℂ) ^ 2 = ρ - x := by exact_mod_cast this
        linear_combination -this
      rw [h1, h2, aeval_ofReal_eq_eval]
      exact_mod_cast hYfe x hx0
    have hhu := huniq _ hxu _ hxH huC0 heqn
    simp only [hg, hsx, hhu]
    rw [(hYeq x hx0).1, ← Complex.ofReal_mul, hv]
    push_cast
    ring
  exact Complex.eqOn_ball_inter_ball_of_eventually_ofReal hyan (hgan.mono hUslit)
    (hev.mono fun x hx => hx.symm)

/-- **The continuation into a notched ball about `ρ`.** At the characteristic point (`τ > 0`,
`Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`) of `Φ` with nonnegative coefficients and `φ₀ > 0` there are `r' > 0`
and a function `g`, analytic on every notched ball `‖z − ρ‖ < r'`, `(z − ρ).re < ‖z − ρ‖ cos θ`,
equal to the tree function on the part of that notched ball in the disc `‖z‖ < ρ`. -/
theorem exists_notch_extension_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    ∃ r' > 0, ∃ g : ℂ → ℂ, ∀ θ : ℝ,
      AnalyticOnNhd ℂ g (ball (ρ : ℂ) r' ∩ {z | (z - ρ).re < ‖z - ρ‖ * Real.cos θ}) ∧
      EqOn Φ.treeFunction g
        (ball (ρ : ℂ) r' ∩ {z | (z - ρ).re < ‖z - ρ‖ * Real.cos θ} ∩ ball 0 ρ) := by
  have hρ : 0 < ρ := by
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    by_contra! hρ
    nlinarith
  obtain ⟨-, -, h, -, -, -, r', hr', -, hg, hfg⟩ :=
    exists_sqrt_continuation_treeFunction hΦ h0 hτ hchar hρτ
  refine ⟨r', hr', fun z => (τ : ℂ) + Complex.sqrt (1 - z / ρ) * h (Complex.sqrt (1 - z / ρ)),
    fun θ => ⟨hg.mono fun z hz => ⟨hz.1, ?_⟩,
      hfg.mono (inter_subset_inter_left _ inter_subset_left)⟩⟩
  exact Complex.one_sub_div_mem_slitPlane hρ hz.2

/-- **The continuation at `1` of the rescaled tree function.** At the characteristic point (`τ > 0`,
`Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`) of `Φ` with nonnegative coefficients and `φ₀ > 0`, `z ↦ y(ρ z)`
continues analytically into every notched ball `‖z − 1‖ < r`, `(z − 1).re < ‖z − 1‖ cos θ` of one
radius `r > 0`: the hypothesis at `1` of
`Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions`. -/
theorem exists_notch_extension_treeFunction_comp_ofReal_mul (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ)
    (hρτ : ρ * Φ.eval τ = τ) :
    ∃ r > 0, ∃ g : ℂ → ℂ, ∀ θ : ℝ,
      AnalyticOnNhd ℂ g (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ}) ∧
      EqOn (fun z => Φ.treeFunction (ρ * z)) g
        (ball 1 r ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} ∩ ball 0 1) := by
  have hρ : 0 < ρ := by
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    by_contra! hρ
    nlinarith
  obtain ⟨r', hr', g, hg⟩ := exists_notch_extension_treeFunction hΦ h0 hτ hchar hρτ
  exact ⟨r' / ρ, div_pos hr' hρ, fun z => g (ρ * z), fun θ =>
    Complex.notch_extension_comp_ofReal_mul hρ (hg θ).1 (hg θ).2⟩

/-- **The tree function is analytic on a Δ-domain.** For aperiodic `Φ` with nonnegative
coefficients and `φ₀ > 0`, at the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`,
`ρ Φ(τ) = τ`), and for every half-angle `0 < θ < π/2`, the rescaled tree function
`z ↦ y(ρ z)` extends to a function analytic on `Complex.deltaDomain R₂ θ` for some `R₂ > 1`. -/
theorem exists_analyticOnNhd_deltaDomain_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Complex.deltaDomain R₂ θ) ∧
      EqOn F (fun z => Φ.treeFunction (ρ * z)) (ball 0 1) := by
  have hρ : 0 < ρ := by
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    by_contra! hρ
    nlinarith
  obtain ⟨r, hr, g, hg⟩ :=
    exists_notch_extension_treeFunction_comp_ofReal_mul hΦ h0 hτ hchar hρτ
  exact Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions
    (analyticOnNhd_treeFunction_comp_ofReal_mul hΦ hρ hτ.le hρτ.le)
    (exists_local_extension_treeFunction_comp_ofReal_mul hΦ h0 hgcd hτ hchar hρτ)
    hr hθ0 hθ (hg θ).1 (hg θ).2

/-- **The singular expansion at `ρ`.** At the characteristic point (`τ > 0`, `Φ(τ) = τ Φ′(τ)`,
`ρ Φ(τ) = τ`) of `Φ` with nonnegative coefficients and `φ₀ > 0`, with `c = √(2 Φ(τ) / Φ″(τ))`, there
are `r' > 0` and a function `g`, analytic on the ball about `ρ` of radius `r'` slit along `[ρ, ∞)`
and equal to the tree function on the part of that ball in the disc `‖z‖ < ρ`, with
`g(z) = τ − c √(1 − z/ρ) + O(1 − z/ρ)` as `z → ρ`. -/
theorem exists_sqrt_expansion_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    ∃ r' > 0, ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball (ρ : ℂ) r' ∩ {z | 1 - z / ρ ∈ Complex.slitPlane}) ∧
      EqOn Φ.treeFunction g (ball (ρ : ℂ) r' ∩ ball 0 ρ) ∧
      (fun z => g z - ((τ : ℂ) -
        ((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) *
          Complex.sqrt (1 - z / ρ))) =O[𝓝 (ρ : ℂ)] fun z => 1 - z / ρ := by
  obtain ⟨r, hr, h, hha, hh0, -, r', hr', -, hg, hfg⟩ :=
    exists_sqrt_continuation_treeFunction hΦ h0 hτ hchar hρτ
  refine ⟨r', hr', _, hg, hfg, ?_⟩
  have hw : Tendsto (fun z : ℂ => 1 - z / ρ) (𝓝 (ρ : ℂ)) (𝓝 0) := by
    have hρC : (ρ : ℂ) ≠ 0 := by
      intro h'
      have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
      have hρ0 : ρ = 0 := by exact_mod_cast h'
      rw [hρ0, zero_mul] at hρτ
      linarith
    have hc : Continuous fun z : ℂ => 1 - z / (ρ : ℂ) := by fun_prop
    exact hc.tendsto' _ _ (by simp [hρC])
  refine (Complex.isBigO_sqrt_mul_sub hw (hha 0 (mem_ball_self hr)).differentiableAt).congr'
    (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  rw [hh0]
  ring

/-- **The singular expansion of the tree function** inside its disc: at the characteristic point
(`τ > 0`, `Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`) of `Φ` with nonnegative coefficients and `φ₀ > 0`,
`y(z) = τ − c √(1 − z/ρ) + O(1 − z/ρ)` as `z → ρ` with `‖z‖ < ρ`, where `c = √(2 Φ(τ) / Φ″(τ))`. -/
theorem isBigO_treeFunction_sub_sqrt (hΦ : ∀ n, 0 ≤ Φ.coeff n) (h0 : 0 < Φ.coeff 0)
    (hτ : 0 < τ) (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) :
    (fun z => Φ.treeFunction z - ((τ : ℂ) -
      ((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) *
        Complex.sqrt (1 - z / ρ))) =O[𝓝[ball 0 ρ] (ρ : ℂ)] fun z => 1 - z / ρ := by
  obtain ⟨r', hr', g, -, hfg, hO⟩ := exists_sqrt_expansion_treeFunction hΦ h0 hτ hchar hρτ
  refine (hO.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [inter_mem_nhdsWithin (ball 0 ρ) (ball_mem_nhds (ρ : ℂ) hr')] with z hz
  rw [hfg ⟨hz.2, hz.1⟩]

/-- **The tree function on a Δ-domain, with its singular expansion.** For aperiodic `Φ` with
nonnegative coefficients and `φ₀ > 0`, at the characteristic point (`τ > 0`,
`Φ(τ) = τ Φ′(τ)`, `ρ Φ(τ) = τ`), and for every half-angle `0 < θ < π/2`, the rescaled tree
function `z ↦ y(ρ z)` extends to a function `F` analytic on `Complex.deltaDomain R₂ θ` for some
`R₂ > 1`, with `F(z) = τ − c √(1 − z) + O(1 − z)` as `z → 1` in the Δ-domain, where
`c = √(2 Φ(τ) / Φ″(τ))`. -/
theorem exists_analyticOnNhd_deltaDomain_isBigO_treeFunction (hΦ : ∀ n, 0 ≤ Φ.coeff n)
    (h0 : 0 < Φ.coeff 0) (hgcd : Φ.support.gcd id = 1) (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) (hρτ : ρ * Φ.eval τ = τ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : θ < Real.pi / 2) :
    ∃ R₂ > 1, ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Complex.deltaDomain R₂ θ) ∧
      EqOn F (fun z => Φ.treeFunction (ρ * z)) (ball 0 1) ∧
      (fun z => F z - ((τ : ℂ) -
        ((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) *
          Complex.sqrt (1 - z))) =O[𝓝[Complex.deltaDomain R₂ θ] 1] fun z => 1 - z := by
  have hρ : 0 < ρ := by
    have := eval_pos_of_coeff_zero_pos hΦ h0 hτ.le
    by_contra! hρ
    nlinarith
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  obtain ⟨r', hr', g, hg, hfg, hO⟩ := exists_sqrt_expansion_treeFunction hΦ h0 hτ hchar hρτ
  set c : ℂ := ((√(2 * Φ.eval τ / (derivative (derivative Φ)).eval τ) : ℝ) : ℂ) with hc
  set A : Set ℂ := {z | (z - 1).re < ‖z - 1‖ * Real.cos θ} with hA
  have hAo : IsOpen A := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨hg₁, hfg₁⟩ := Complex.notch_extension_comp_ofReal_mul (θ := θ) hρ
    (hg.mono fun z hz => ⟨hz.1, Complex.one_sub_div_mem_slitPlane hρ hz.2⟩)
    (hfg.mono (inter_subset_inter_left _ inter_subset_left))
  obtain ⟨R₂, hR₂, F, hF, hFf⟩ := Complex.exists_analyticOnNhd_deltaDomain_of_local_extensions
    (analyticOnNhd_treeFunction_comp_ofReal_mul hΦ hρ hτ.le hρτ.le)
    (exists_local_extension_treeFunction_comp_ofReal_mul hΦ h0 hgcd hτ hchar hρτ)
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
  have hFg : EqOn F (fun z => g (ρ * z)) S := by
    refine (hF.mono hSΔ).eqOn_of_preconnected_of_eventuallyEq (hg₁.mono hSN)
      ((Complex.starConvex_ball_inter_notch hr₀ hcos.le).isPathConnected
        hz₀.1).isConnected.isPreconnected hz₀.1 ?_
    filter_upwards [(isOpen_ball.inter hAo).inter isOpen_ball |>.mem_nhds hz₀] with z hz
    rw [hFf hz.2]
    exact hfg₁ ⟨hSN hz.1, hz.2⟩
  have hk : Tendsto (fun z : ℂ => (ρ : ℂ) * z) (𝓝 1) (𝓝 (ρ : ℂ)) := by
    have hc : Continuous fun z : ℂ => (ρ : ℂ) * z := by fun_prop
    exact hc.tendsto' _ _ (by simp)
  have hO₁ := hO.comp_tendsto hk
  have hsimp : ∀ z : ℂ, 1 - (ρ : ℂ) * z / ρ = 1 - z := fun z => by
    rw [mul_div_cancel_left₀ _ hρC]
  have hO₂ : (fun z => g (ρ * z) - ((τ : ℂ) - c * Complex.sqrt (1 - z))) =O[𝓝 1]
      fun z => 1 - z :=
    hO₁.congr' (Eventually.of_forall fun z => by simp only [Function.comp_apply, hsimp])
      (Eventually.of_forall fun z => by simp only [Function.comp_apply, hsimp])
  refine ⟨R₂, hR₂, F, hF, hFf, (hO₂.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [inter_mem_nhdsWithin (Complex.deltaDomain R₂ θ) (ball_mem_nhds (1 : ℂ) hr₀)]
    with z hz
  rw [hFg ⟨hz.2, ((Complex.mem_deltaDomain_iff hθ0 hθπ).1 hz.1).2⟩]

end Polynomial
