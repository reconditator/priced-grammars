/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The analytic implicit function theorem

Let `E₁`, `E₂` and `F` be Banach spaces over `𝕜 = ℝ` or `ℂ` (any `RCLike` field), and let
`f : E₁ × E₂ → F` be analytic at `u = (u₁, u₂)`. If the partial derivative of `f` in the second
variable at `u` is a Banach space isomorphism, then the level set `f v = f u` is, near `u`, the
graph of a function `ψ : E₁ → E₂` which is analytic at `u₁`. This is the analytic counterpart of
`ContDiffAt.implicitFunction`, with which it shares its API.

## Main definitions

* `AnalyticAt.implicitFunction` — the implicit function `ψ` of an equation `f (x, y) = f u` that
  is analytic at `u` with invertible second partial derivative.

## Main results

* `AnalyticAt.analyticAt_implicitFunction` — `ψ` is analytic at `u.1`;
* `AnalyticAt.implicitFunction_apply_self` — `ψ u.1 = u.2`;
* `AnalyticAt.eventually_apply_implicitFunction` — `f (x, ψ x) = f u` for `x` near `u.1`;
* `AnalyticAt.eventually_apply_eq_iff_implicitFunction` — near `u`, `f v = f u` holds exactly when
  `ψ v.1 = v.2` (local uniqueness);
* `AnalyticAt.hasStrictFDerivAt_implicitFunction` — the derivative of `ψ` at `u.1` is
  `-(∂₂f)⁻¹ ∘ ∂₁f`;
* `AnalyticAt.exists_implicitFunction` — the existential form, with the second partial derivative
  supplied as any `J` with `HasFDerivAt (fun y ↦ f (u.1, y)) J u.2`.

All results assume `f` analytic at `u`, the three spaces complete, and the second partial
derivative at `u` invertible.

## Modeling decisions

* The invertibility hypothesis is stated in Mathlib's spelling,
  `(fderiv 𝕜 f u ∘L ContinuousLinearMap.inr 𝕜 E₁ E₂).IsInvertible`, so that the definition and its
  API match `ContDiffAt.implicitFunction` term for term. The existential form
  `AnalyticAt.exists_implicitFunction` takes instead the derivative of the frozen-slot map
  `fun y ↦ f (u.1, y)`, which equals the composite above by uniqueness of the derivative.
* The implicit function is `ContDiffAt.implicitFunction` at the analytic smoothness order `ω`: a
  function analytic at a point is `C^ω` there, and conversely, so nothing beyond the smooth theorem
  is needed.

## Scope

* Only the local theorem at one point is stated: no domain of analyticity of `ψ` is given beyond
  "analytic at `u.1`", and no radius for the neighbourhoods is quantified.
* The base field is `ℝ` or `ℂ` (`RCLike`); other complete nontrivially normed fields are not
  treated, and completeness of `E₁`, `E₂`, `F` is assumed throughout.

## References

* S. G. Krantz, H. R. Parks, *The Implicit Function Theorem: History, Theory, and Applications*,
  Birkhäuser, 2002, §2.3.
* J. Dieudonné, *Foundations of Modern Analysis*, Academic Press, 1960, (10.2.1).

## Tags

implicit function theorem, analytic, Banach space
-/

@[expose] public section

open scoped Topology ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

namespace AnalyticAt

variable {u : E₁ × E₂} {f : E₁ × E₂ → F}

/-- The implicit function `ψ` defined by `f (x, ψ x) = f u` near `u.1`, for `f` analytic at `u`
with invertible partial derivative in the second variable. -/
noncomputable def implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) : E₁ → E₂ :=
  (hf.contDiffAt (n := ω)).implicitFunction (by simp) if₂

theorem implicitFunction_def (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    hf.implicitFunction if₂ = (hf.contDiffAt (n := ω)).implicitFunction (by simp) if₂ :=
  rfl

/-- At the base point `u.1`, the implicit function evaluates to `u.2`. Here `f` is analytic at `u`
and the partial derivative of `f` in the second variable at `u` is invertible. -/
theorem implicitFunction_apply_self (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    hf.implicitFunction if₂ u.1 = u.2 :=
  ContDiffAt.implicitFunction_apply_self _ _ if₂

/-- The implicit function solves the equation: `f (x, ψ x) = f u` for `x` near `u.1`. Here `f` is
analytic at `u` and the partial derivative of `f` in the second variable at `u` is invertible. -/
theorem eventually_apply_implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∀ᶠ x in 𝓝 u.1, f (x, hf.implicitFunction if₂ x) = f u :=
  ContDiffAt.eventually_apply_implicitFunction _ _ if₂

/-- Local uniqueness: near `u`, the level set `f v = f u` is the graph of the implicit function.
Here `f` is analytic at `u` and the partial derivative of `f` in the second variable at `u` is
invertible. -/
theorem eventually_apply_eq_iff_implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∀ᶠ v in 𝓝 u, f v = f u ↔ hf.implicitFunction if₂ v.1 = v.2 :=
  ContDiffAt.eventually_apply_eq_iff_implicitFunction _ _ if₂

/-- The derivative of the implicit function at `u.1` is `-(∂₂f)⁻¹ ∘ ∂₁f`. Here `f` is analytic at
`u` and the partial derivative of `f` in the second variable at `u` is invertible. -/
theorem hasStrictFDerivAt_implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    HasStrictFDerivAt (hf.implicitFunction if₂)
      (-(fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).inverse ∘L (fderiv 𝕜 f u ∘L .inl 𝕜 E₁ E₂)) u.1 :=
  ContDiffAt.hasStrictFDerivAt_implicitFunction _ _ if₂

/-- **The analytic implicit function theorem**: the implicit function of an equation analytic at
`u` is analytic at `u.1`. -/
theorem analyticAt_implicitFunction (hf : AnalyticAt 𝕜 f u)
    (if₂ : (fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    AnalyticAt 𝕜 (hf.implicitFunction if₂) u.1 :=
  (ContDiffAt.contDiffAt_implicitFunction _ _ if₂).analyticAt

/-- **The analytic implicit function theorem, existential form.** If `f` is analytic at `u` and
the derivative `J` of `fun y ↦ f (u.1, y)` at `u.2` is invertible, there is a function `ψ`,
analytic at `u.1`, with `ψ u.1 = u.2`, solving `f (x, ψ x) = f u` near `u.1`, and whose graph is,
near `u`, exactly the level set `f v = f u`. -/
theorem exists_implicitFunction (hf : AnalyticAt 𝕜 f u) {J : E₂ →L[𝕜] F}
    (hJ : HasFDerivAt (fun y ↦ f (u.1, y)) J u.2) (hinv : J.IsInvertible) :
    ∃ ψ : E₁ → E₂, AnalyticAt 𝕜 ψ u.1 ∧ ψ u.1 = u.2 ∧
      (∀ᶠ x in 𝓝 u.1, f (x, ψ x) = f u) ∧
      (∀ᶠ v in 𝓝 u, (f v = f u ↔ ψ v.1 = v.2)) := by
  have hJ' : J = fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂ :=
    hJ.unique (hf.differentiableAt.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right u.1 u.2))
  subst hJ'
  exact ⟨hf.implicitFunction hinv, hf.analyticAt_implicitFunction hinv,
    hf.implicitFunction_apply_self hinv, hf.eventually_apply_implicitFunction hinv,
    hf.eventually_apply_eq_iff_implicitFunction hinv⟩

end AnalyticAt
