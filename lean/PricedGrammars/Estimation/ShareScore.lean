/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Covariance
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Pricing.ChartCoordinates

/-!
# Local share coordinates, the likelihood score, Fisher information and regular estimators

Shares are the parameters of a grammar: the rows a derivation is drawn from are the pricing output
at the shares, at the from-zero solve of those shares. This file names the objects the efficiency of
share estimation is stated with, at a general charge, general shares, on the full skeleton and on
the cut skeleton alike.

* **Local coordinates and drawn rows** (`PricedGrammars.Pricing.ChartCoordinates`). At
  every rule one production is the *pivot*; the coordinates `ϑ` of a share vector are its values
  at the other productions. At a charge `γ` and shares `m` the drawn rows are the pricing output
  at the from-zero solves. The derivation law at `(γ, m)` is the law of those rows.
* **Likelihood and score.** `ℓ_m(τ) = Σ_p cnt_τ(p)·ln P(p|R)`; the score `ℓ̇_m = ∂_ϑ ℓ_m` is its
  derivative in the local coordinates; the Fisher information `I(m) = 𝔼_m[ℓ̇ ℓ̇ᵀ]`; the efficient
  influence `I(m)⁻¹ ℓ̇_m`.
* **Output coordinates.** The chart differential in local coordinates `Dχ`, the output Fisher
  information `F_out = ⊕_R v_s(R)·diag(1/P(·|R))`, the gradient of the likelihood in the drawn
  rows and its second moment under the law.
* **Regular asymptotically linear estimators.** An estimator sequence (a share vector computed
  from the first `n` derivations) with an influence function that is centred, square integrable,
  expands the scaled coordinate error to `o_P(1)`, and is regular in derivative form
  (`𝔼[ψ ℓ̇ᵀ] = Id`); its limit covariance `Cov(ψ)`.
* **Pieces of the efficiency decomposition.** The derivative in the state of the share
  map at counts (in local coordinates) and the part of a vector influence function orthogonal to the
  span of the score.

## Main definitions

* `Skeleton.shareLaw` — the derivation law of the drawn rows at `(γ, m)` (the coordinates,
  the drawn rows and their tree-law visitation are in `PricedGrammars.Pricing.ChartCoordinates`).
* `Skeleton.logLik`, `Skeleton.shareLogLik`, `Skeleton.coordLogLik` — the
  log-likelihood of a derivation under rows, at shares, and at local coordinates.
* `Skeleton.score`, `Skeleton.fisherInfo`, `Skeleton.efficientInfluence`.
* `Skeleton.outputFisher`, `Skeleton.outputScore`, `Skeleton.outputLawFisher` —
  output coordinates.
* `Skeleton.IsRAL`, `Skeleton.limitCovariance`.
* `Skeleton.countShareJacobian`, `Skeleton.scoreResidual`.

## Main results

Only definitional lemmas: unfolding equations, the unfolding of the local coordinates
(`Skeleton.simplexCoords_apply`), and the two branches of the law at `(γ, m)`.

## Modeling decisions

* **Coordinates and drawn rows** are those of `PricedGrammars.Pricing.ChartCoordinates`:
  a chosen pivot per rule, the global affine chart `coordShares`, and the drawn rows of the
  priced skeleton selected by `cut : Bool` (the cut skeleton at `true`, `G` at `false`). The
  charge `γ` is a separate production function; the cost field is never read.
* **Everything is read from the pricing output and the from-zero solve.** The likelihood reads the
  drawn rows; the law is the law of the drawn rows; the tree-law visitation is the Neumann solve of
  their mean matrix on `G` (every reference of `G` counted, those leaving a component included on
  the cut arm). No row is tilted, reweighted, mixed, floored or smoothed, and no law is reweighted
  by a score.
* **The law at `(γ, m)`.** `shareLaw cut γ m s` is the sibling `derivationMeasure` of the drawn
  rows when they are a proper assignment. JUNK VALUE: the zero measure when they are not, and
  (through `derivationMeasure`) when they are not subcritical.
* **Logarithm and division conventions.** `logLik` uses `Real.log` (`log 0 = 0`,
  `log x = log |x|`); at strictly positive rows it is the log-probability of the derivation.
  `outputFisher` and `outputScore` divide by the row entry. JUNK VALUE: `0` where it vanishes.
* **Derivatives.** The score and the count-share Jacobian are Mathlib
  `fderiv` applied to a coordinate direction. JUNK VALUE: `0` where the map is not differentiable
  (the from-zero solves are differentiable in the shares at a subcritical pricing, a
  theorem, not used).
* **Expectations.** The Fisher information, the output-coordinate second moment and the
  limit covariance are Bochner integrals under `shareLaw`. JUNK VALUE: `0` where the integrand is
  not integrable, and `0` under the zero measure. The limit covariance is Mathlib's `covariance`.
* **Matrix inverse.** `efficientInfluence` and `scoreResidual` use `Matrix.inv`. JUNK VALUE: the
  zero matrix when the Fisher information is singular.
* **An estimator is a function of the sample.** It maps the first `n` derivations to shares; the
  plug-in and pooled estimators of the sibling estimator module are instances through the
  unweighted corpus of the sample. `IsRAL` is parametric in a sequence of random derivations on a
  probability space; the data model (independent draws from `shareLaw cut γ m s`) is a hypothesis
  of the statements that use it, not a field. `o_P(1)` is Mathlib's `TendstoInMeasure` to `0` in
  the sup norm of the coordinates; square integrability is coordinatewise `MemLp · 2`.
* **Output coordinates are read on row-tangent directions.** `outputScore` is the unconstrained
  gradient `cnt_τ(p)/P(p|R)` of the likelihood in the drawn rows; its second moment
  `outputLawFisher` is the Fisher information of the derivation law on directions whose row sums
  vanish (the sibling `IsGaugeFixed` directions), which is where the block form is stated
  (`Skeleton.dotProduct_outputLawFisher_mulVec`, at a share vector of an admissible grammar).

## Scope

Objects and definitional lemmas only. Nothing here proves that the coordinates are a chart of the
open share simplex, that the drawn rows are a proper subcritical law, that the likelihood is
differentiable, that the score is centred, that the Fisher information is finite, positive
definite or equal to `Dχᵀ F_out Dχ`, that the output second moment has the block form on tangent
directions, that any estimator is regular asymptotically linear, that a regular influence function
has covariance at least the inverse Fisher information, or any identity of the efficiency
decomposition.

## Tags

local coordinates, share simplex, likelihood, score, Fisher information, efficient influence,
regular asymptotically linear, limit covariance
-/

@[expose] public section

open scoped BigOperators

open MeasureTheory ProbabilityTheory Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Local coordinates -/

/-- Unfolding the local coordinates. -/
@[simp]
lemma simplexCoords_apply (m : G.ProdFun) (a : G.CoordIdx) :
    G.simplexCoords m a = m a.1.1 a.1.2 := rfl

/-! ### Likelihood of rows -/

/-- **The log-likelihood of a derivation under rows `Q`**:
`ℓ(τ) = Σ_{u ∈ τ} ln Q(p_u|R_u) = Σ_p cnt_τ(p)·ln Q(p|R)`, the sibling statistic `pathStat` of
`ln Q` (`Real.log` conventions). -/
noncomputable def logLik (Q : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  τ.pathStat fun T p => Real.log (Q T p)

/-- Unfolding the log-likelihood. -/
lemma logLik_eq (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    G.logLik Q τ = τ.pathStat fun T p => Real.log (Q T p) := rfl

/-- **The gradient of the log-likelihood in the rows** `cnt_τ(p)/Q(p|R)` at a production
`a = ⟨R, p⟩` (unconstrained output coordinates). JUNK VALUE: `0` where `Q(p|R) = 0`. -/
noncomputable def outputScore (Q : G.ProdFun) {R : V} (τ : G.Derivation R) :
    (Σ T : V, G.Production T) → ℝ :=
  fun a => (τ.useCount a : ℝ) / Q a.1 a.2

/-- Unfolding the gradient in the rows. -/
lemma outputScore_apply (Q : G.ProdFun) {R : V} (τ : G.Derivation R) (a : Σ T : V, G.Production T) :
    G.outputScore Q τ a = (τ.useCount a : ℝ) / Q a.1 a.2 := rfl

/-! ### The derivation law at a charge and shares -/

variable [DecidableEq V]

open Classical in
/-- **The derivation law at `(γ, m)`** from `s`: the derivation measure of the drawn rows.
JUNK VALUE: the zero measure when the drawn rows are not a proper assignment, and when they are
not subcritical. -/
noncomputable def shareLaw (cut : Bool) (γ m : G.ProdFun) (s : V) :
    Measure (G.Derivation s) :=
  if h : G.IsProperLaw (G.drawnChart cut γ m) then G.derivationMeasure _ h s else 0

/-- At proper drawn rows the law at `(γ, m)` is their derivation measure. -/
lemma shareLaw_of_isProperLaw (cut : Bool) (γ m : G.ProdFun) (s : V)
    (h : G.IsProperLaw (G.drawnChart cut γ m)) :
    G.shareLaw cut γ m s = G.derivationMeasure _ h s :=
  dif_pos h

/-! ### Score and Fisher information -/

/-- **The log-likelihood at shares** `ℓ_m(τ)`: the log-likelihood under the drawn rows at
`(γ, m)`. -/
noncomputable def shareLogLik (cut : Bool) (γ m : G.ProdFun) {R : V} (τ : G.Derivation R) : ℝ :=
  G.logLik (G.drawnChart cut γ m) τ

/-- Unfolding the log-likelihood at shares. -/
lemma shareLogLik_eq (cut : Bool) (γ m : G.ProdFun) {R : V} (τ : G.Derivation R) :
    G.shareLogLik cut γ m τ = G.logLik (G.drawnChart cut γ m) τ := rfl

/-- **The log-likelihood at local coordinates** `ϑ ↦ ℓ_{m(ϑ)}(τ)`, with `m(ϑ)` the shares of
the coordinates. -/
noncomputable def coordLogLik (cut : Bool) (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    (G.CoordIdx → ℝ) → ℝ :=
  fun ϑ => G.shareLogLik cut γ (G.coordShares ϑ) τ

/-- Unfolding the log-likelihood at local coordinates. -/
lemma coordLogLik_apply (cut : Bool) (γ : G.ProdFun) {R : V} (τ : G.Derivation R)
    (ϑ : G.CoordIdx → ℝ) : G.coordLogLik cut γ τ ϑ = G.shareLogLik cut γ (G.coordShares ϑ) τ :=
  rfl

/-- **The score** `ℓ̇_m(τ) = ∂_ϑ ℓ_m(τ)`: coordinate `a` is the derivative of the log-likelihood
at local coordinates, at `ϑ(m)`, along the coordinate direction of `a`. JUNK VALUE: `0` where the
log-likelihood is not differentiable at `ϑ(m)`. -/
noncomputable def score (cut : Bool) (γ m : G.ProdFun) {R : V} (τ : G.Derivation R) :
    G.CoordIdx → ℝ :=
  fun a => fderiv ℝ (G.coordLogLik cut γ τ) (G.simplexCoords m) (Pi.single a 1)

/-- Unfolding the score. -/
lemma score_apply (cut : Bool) (γ m : G.ProdFun) {R : V} (τ : G.Derivation R)
    (a : G.CoordIdx) :
    G.score cut γ m τ a = fderiv ℝ (G.coordLogLik cut γ τ) (G.simplexCoords m) (Pi.single a 1) :=
  rfl

/-- **The Fisher information** `I(m) = 𝔼_m[ℓ̇_m ℓ̇_mᵀ]` from `s`, under the law at `(γ, m)`.
JUNK VALUE: `0` at entries whose integrand is not integrable, and `0` under the zero measure. -/
noncomputable def fisherInfo (cut : Bool) (γ m : G.ProdFun) (s : V) :
    Matrix G.CoordIdx G.CoordIdx ℝ :=
  Matrix.of fun a b => ∫ τ, G.score cut γ m τ a * G.score cut γ m τ b ∂G.shareLaw cut γ m s

/-- The entries of the Fisher information. -/
lemma fisherInfo_apply (cut : Bool) (γ m : G.ProdFun) (s : V) (a b : G.CoordIdx) :
    G.fisherInfo cut γ m s a b =
      ∫ τ, G.score cut γ m τ a * G.score cut γ m τ b ∂G.shareLaw cut γ m s := rfl

/-- **The efficient influence** `I(m)⁻¹ ℓ̇_m(τ)`: the inverse of the Fisher information `I(m)` from
`s` applied to the score `ℓ̇_m(τ)`. JUNK VALUE: `0` when the Fisher information is singular
(`Matrix.inv`). -/
noncomputable def efficientInfluence (cut : Bool) (γ m : G.ProdFun) (s : V)
    (τ : G.Derivation s) : G.CoordIdx → ℝ :=
  (G.fisherInfo cut γ m s)⁻¹ *ᵥ G.score cut γ m τ

/-- Unfolding the efficient influence. -/
lemma efficientInfluence_eq (cut : Bool) (γ m : G.ProdFun) (s : V) (τ : G.Derivation s) :
    G.efficientInfluence cut γ m s τ = (G.fisherInfo cut γ m s)⁻¹ *ᵥ G.score cut γ m τ := rfl

/-! ### Output coordinates -/

open Classical in
/-- **The output Fisher information** `F_out = ⊕_R v_s(R)·diag(1/P(·|R))` from `s`: the diagonal
matrix on productions with entry `v_s(R)/P(p|R)` at `⟨R, p⟩`, the per-rule multinomial Fisher
information of the drawn row weighted by the tree-law visitation of the drawn rows. JUNK VALUE: `0`
where `P(p|R) = 0`. -/
noncomputable def outputFisher (cut : Bool) (γ m : G.ProdFun) (s : V) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.diagonal fun a => G.drawnTreeLawVisitation cut γ m s a.1 / G.drawnChart cut γ m a.1 a.2

open Classical in
/-- Unfolding the output Fisher information. -/
lemma outputFisher_eq (cut : Bool) (γ m : G.ProdFun) (s : V) :
    G.outputFisher cut γ m s =
      Matrix.diagonal fun a => G.drawnTreeLawVisitation cut γ m s a.1 / G.drawnChart cut γ m a.1 a.2
          :=
  rfl

/-- **The second moment of the gradient in the rows** under the law at `(γ, m)` from `s`:
`𝔼_m[(cnt(a)/P(a))·(cnt(b)/P(b))]`. At a share vector of an admissible grammar, on directions
summing to zero at every rule, it agrees with the output Fisher information
(`Skeleton.dotProduct_outputLawFisher_mulVec`). JUNK VALUE: `0` at entries whose integrand is not
integrable, and `0` under the zero measure. -/
noncomputable def outputLawFisher (cut : Bool) (γ m : G.ProdFun) (s : V) :
    Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ :=
  Matrix.of fun a b =>
    ∫ τ, G.outputScore (G.drawnChart cut γ m) τ a * G.outputScore (G.drawnChart cut γ m) τ b
      ∂G.shareLaw cut γ m s

/-- The entries of the second moment of the gradient in the rows. -/
lemma outputLawFisher_apply (cut : Bool) (γ m : G.ProdFun) (s : V) (a b : Σ R : V, G.Production R) :
    G.outputLawFisher cut γ m s a b =
      ∫ τ, G.outputScore (G.drawnChart cut γ m) τ a * G.outputScore (G.drawnChart cut γ m) τ b
        ∂G.shareLaw cut γ m s := rfl

/-! ### Regular asymptotically linear estimators -/

/-- An estimator sequence `est` (shares computed from the first `n` derivations) is **regular
asymptotically linear at `m`** from `s`, along a sequence of random derivations `τ` on `(Ω, P)`,
with influence function `ψ`: `ψ` is centred and square integrable under the law at `(γ, m)`,
`√n·(ϑ(T_n) − ϑ(m)) − n^{-1/2}·Σ_{i<n} ψ(τ_i) → 0` in `P`-probability, and `𝔼_m[ψ ℓ̇_mᵀ] = Id`
(regularity in derivative form), with `T_n` the value of `est` at the first `n` derivations, `ϑ` the
local coordinates and `ℓ̇_m` the score. -/
structure IsRAL {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {s : V}
    (τ : ℕ → Ω → G.Derivation s) (cut : Bool) (γ m : G.ProdFun)
    (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun)
    (ψ : G.Derivation s → G.CoordIdx → ℝ) : Prop where
  /-- Every coordinate of the influence function is square integrable under the law at `m`. -/
  memLp : ∀ a, MemLp (fun t => ψ t a) 2 (G.shareLaw cut γ m s)
  /-- Every coordinate of the influence function is centred under the law at `m`. -/
  integral_eq_zero : ∀ a, ∫ t, ψ t a ∂G.shareLaw cut γ m s = 0
  /-- The scaled coordinate error is the scaled influence sum up to a term vanishing in
  probability. -/
  expansion : TendstoInMeasure P
    (fun (n : ℕ) ω =>
      Real.sqrt n • (G.simplexCoords (est n fun i => τ i ω) - G.simplexCoords m)
        - (Real.sqrt n)⁻¹ • ∑ i : Fin n, ψ (τ i ω))
    atTop 0
  /-- Regularity in derivative form: `𝔼_m[ψ_a ℓ̇_b] = δ_{ab}`. -/
  regular : ∀ a b,
    ∫ t, ψ t a * G.score cut γ m t b ∂G.shareLaw cut γ m s = if a = b then 1 else 0

/-- **The limit covariance** `Cov_m(ψ)` of an influence function `ψ` under the law at `(γ, m)`
from `s`, Mathlib's `covariance` entrywise. It inherits the junk values of `covariance`. -/
noncomputable def limitCovariance (cut : Bool) (γ m : G.ProdFun) (s : V)
    (ψ : G.Derivation s → G.CoordIdx → ℝ) : Matrix G.CoordIdx G.CoordIdx ℝ :=
  Matrix.of fun a b => covariance (fun t => ψ t a) (fun t => ψ t b) (G.shareLaw cut γ m s)

/-- The entries of the limit covariance. -/
lemma limitCovariance_apply (cut : Bool) (γ m : G.ProdFun) (s : V)
    (ψ : G.Derivation s → G.CoordIdx → ℝ) (a b : G.CoordIdx) :
    G.limitCovariance cut γ m s ψ a b =
      covariance (fun t => ψ t a) (fun t => ψ t b) (G.shareLaw cut γ m s) := rfl

/-! ### Pieces of the efficiency decomposition -/

/-- **The derivative in the state of the share map at counts**, in local coordinates:
entry `(a, S)` is the derivative at `x` of the coordinate `a` of `𝔪_x[N]` (sibling `shareAtCounts`
at charge `γ` and base shares `m⁰`) along the direction of `S`. The priced skeleton is the one the
caller passes (`G` or the cut skeleton, same productions). JUNK VALUE: the zero matrix where the map
is not differentiable. -/
noncomputable def countShareJacobian (γ m0 N : G.ProdFun) (x : V → ℝ) :
    Matrix G.CoordIdx V ℝ :=
  Matrix.of fun a S =>
    fderiv ℝ (fun y => G.simplexCoords (G.shareAtCounts γ m0 y N)) x (Pi.single S 1) a

/-- **The part of a vector influence function orthogonal to the score**:
`ξ(τ) = φ(τ) − 𝔼_m[φ ℓ̇ᵀ]·I(m)⁻¹·ℓ̇_m(τ)`, the residual of the `L²(law at m)` projection of `φ`
on the span of the score. JUNK VALUES: those of the Fisher information and its inverse, and `0`
at entries of `𝔼_m[φ ℓ̇ᵀ]` whose integrand is not integrable. -/
noncomputable def scoreResidual (cut : Bool) (γ m : G.ProdFun) (s : V)
    (φ : G.Derivation s → V → ℝ) (τ : G.Derivation s) : V → ℝ :=
  φ τ - ((Matrix.of fun S b => ∫ t, φ t S * G.score cut γ m t b ∂G.shareLaw cut γ m s) *
    (G.fisherInfo cut γ m s)⁻¹) *ᵥ G.score cut γ m τ

/-- Unfolding the part orthogonal to the score. -/
lemma scoreResidual_eq (cut : Bool) (γ m : G.ProdFun) (s : V) (φ : G.Derivation s → V → ℝ)
    (τ : G.Derivation s) :
    G.scoreResidual cut γ m s φ τ =
      φ τ - ((Matrix.of fun S b => ∫ t, φ t S * G.score cut γ m t b ∂G.shareLaw cut γ m s) *
        (G.fisherInfo cut γ m s)⁻¹) *ᵥ G.score cut γ m τ := rfl

end Skeleton

end PricedGrammars
