/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Local alternatives and classical regularity of share estimators

Shares are the parameters of a grammar; the derivation law at a charge and shares is the pricing
output (the drawn rows at the from-zero solves). This file names the two objects in which
the classical (limit-law) notion of a regular share estimator is stated, at a general charge,
general shares, on the full skeleton and on the cut skeleton alike.

* **The local alternative.** At shares `m`, a direction `h` in local coordinates and a sample size
  `n`, the local shares are the shares whose local coordinates are `ϑ(m) + h/√n`: the share vector
  moved by `h/√n` in chart coordinates. The local `n`-sample law is the law of `n` independent
  derivations from `s`, each drawn from the law at the charge and the local shares.
* **Classical regularity.** An estimator sequence (shares computed from the first `n` derivations)
  is classically regular at `m` with limit law `L` when, for every direction `h`, the scaled
  coordinate error `√n·(ϑ(T_n) − ϑ(m)) − h`, read under the local `n`-sample law, converges in law
  to `L`: its integral of every bounded continuous test function converges to the `L`-integral.
  The limit law does not depend on `h`.

## Main definitions

* `Skeleton.localShares` — the shares with local coordinates `ϑ(m) + h/√n`.
* `Skeleton.localSampleLaw` — the law of `n` independent derivations at the local shares.
* `Skeleton.IsClassicallyRegular` — classical (limit-law) regularity with a limit law.

## Main results

* `Skeleton.simplexCoords_localShares` — the local coordinates of the local shares are
  `ϑ(m) + h/√n`, for every `m`.
* `Skeleton.localShares_zero` — in the direction `0` the local shares are `m`, when `m` sums to
  `n_R` at every rule; and `Skeleton.localSampleLaw_zero`: in the direction `0` the local `n`-sample
  law is the `n`-fold product of the law at `m`, under the same normalisation.
* `Skeleton.eventually_isShareVector_localShares` — at a share vector `m` and every direction
  `h`, the local shares are a share vector for all large `n`.
* `Skeleton.isProbabilityMeasure_localSampleLaw` — at an admissible grammar, when the local
  shares are a share vector the local `n`-sample law is a probability measure; and
  `Skeleton.eventually_isProbabilityMeasure_localSampleLaw`: at a share vector `m` this holds
  for all large `n`.

## Modeling decisions

* **The alternative moves the shares, never the law.** The local alternative is the share vector
  `coordShares (ϑ(m) + (√n)⁻¹ • h)`, a point of the global affine chart of the sibling module
  `PricedGrammars.Estimation.ShareScore`; the law there is `shareLaw` of the moved shares,
  the
  derivation law of the drawn rows that the pricing outputs at them. No row and no law is edited.
* **Both arms by one flag.** `cut : Bool` selects the priced skeleton as in `shareLaw`.
* **The sample law is a finite product.** `localSampleLaw` is Mathlib's `Measure.pi` of `n` copies
  of `shareLaw` at the local shares, on `Fin n → Derivation s`. At `n = 0` the scale `(√0)⁻¹` is
  Mathlib's `0`, and the law is the unit mass on the empty sample.
* **Junk values are carried, not hidden.** When the local shares are not a share vector (a negative
  coordinate, possible for finitely many `n` only at a share vector `m`, by
  `eventually_isShareVector_localShares`), `shareLaw` is its junk value and so is the product.
  Classical regularity is a statement about the limit `n → ∞`, which ignores finitely many `n`.
* **Convergence in law by test functions.** `IsClassicallyRegular` asks that the integral of every
  bounded continuous `g : (CoordIdx → ℝ) → ℝ` of the scaled error, under the local `n`-sample law,
  tend to `∫ g dL`; this is convergence in law (weak convergence) written for measures that are
  probability measures only eventually. The limit law is required to be a probability measure.
  The direction `h` is subtracted inside the test function: this is the classical
  `√n·(ϑ(T_n) − ϑ(m + h/√n))`, since the local coordinates of the local shares are
  `ϑ(m) + h/√n` exactly (`simplexCoords_localShares`).
* **Estimators need no measurability hypothesis.** The derivation type is countable with the
  discrete σ-algebra, so every function of a finite sample is measurable; an estimator is any
  function from `Fin n → Derivation s` to shares, as in `IsRAL`.
* **Coordinates, not shares, are compared.** The error is read in the local coordinates
  `simplexCoords`, as in `IsRAL`; the pivot shares are determined by the others.

## Scope

Definitions and elementary lemmas only. Nothing here proves local asymptotic normality of the local
sample laws, that any estimator is classically regular, that regularity in derivative form (`IsRAL`)
and classical regularity agree for any component of estimators, or any convolution or efficiency
statement about the limit law. The local alternative is defined for every `m`, `h` and `n`; the
lemmas that it is a share vector and that its sample law is a probability measure hold only
eventually in `n`, at a share vector `m`.

## Tags

local alternative, classical regularity, Hájek regularity, convergence in law, share coordinates
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The local shares** at shares `m`, a direction `h` in local coordinates and a sample size `n`:
the shares whose local coordinates are `ϑ(m) + h/√n` (the share vector moved by `h/√n` in chart
coordinates). JUNK VALUE: at `n = 0` the move `h/√n` is `0`. -/
noncomputable def localShares (m : G.ProdFun) (h : G.CoordIdx → ℝ) (n : ℕ) : G.ProdFun :=
  G.coordShares (G.simplexCoords m + (Real.sqrt n)⁻¹ • h)

/-- The local coordinates of the local shares are `ϑ(m) + h/√n`. -/
@[simp]
lemma simplexCoords_localShares (m : G.ProdFun) (h : G.CoordIdx → ℝ) (n : ℕ) :
    G.simplexCoords (G.localShares m h n) = G.simplexCoords m + (Real.sqrt n)⁻¹ • h :=
  simplexCoords_coordShares _

variable {G} in
/-- In the direction `0` the local shares are `m`, when `m` sums to `n_R` at every rule. -/
lemma localShares_zero {m : G.ProdFun} (hm : G.IsShareNormalized m) (n : ℕ) :
    G.localShares m 0 n = m := by
  simp [localShares, coordShares_simplexCoords hm]

variable {G} in
/-- At a share vector `m`, for every direction `h`, the local shares are a share vector for all
large `n`. -/
theorem eventually_isShareVector_localShares {m : G.ProdFun} (hm : G.IsShareVector m)
    (h : G.CoordIdx → ℝ) : ∀ᶠ n : ℕ in atTop, G.IsShareVector (G.localShares m h n) := by
  have hlim : Tendsto (fun n : ℕ => G.simplexCoords m + (Real.sqrt n)⁻¹ • h) atTop
      (𝓝 (G.simplexCoords m)) := by
    have h0 : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.add (h0.smul_const h)
  exact hlim.eventually (eventually_isShareVector_coordShares hm)

variable [DecidableEq V]

/-- **The local `n`-sample law** from `s` at a charge `γ`, shares `m` and a direction `h`: the law
of `n` independent derivations, each drawn from the law at `γ` and the local shares
`localShares m h n` (the pricing output at the moved share vector). JUNK VALUE: at `n ≥ 1` the zero
measure when the law at the local shares is the zero measure (`shareLaw`). -/
noncomputable def localSampleLaw (cut : Bool) (γ m : G.ProdFun) (s : V) (h : G.CoordIdx → ℝ)
    (n : ℕ) : Measure (Fin n → G.Derivation s) :=
  Measure.pi fun _ : Fin n => G.shareLaw cut γ (G.localShares m h n) s

/-- Unfolding the local `n`-sample law. -/
lemma localSampleLaw_eq (cut : Bool) (γ m : G.ProdFun) (s : V) (h : G.CoordIdx → ℝ) (n : ℕ) :
    G.localSampleLaw cut γ m s h n =
      Measure.pi fun _ : Fin n => G.shareLaw cut γ (G.localShares m h n) s := rfl

variable {G} in
/-- In the direction `0` the local `n`-sample law is the `n`-fold product of the law at `γ` and `m`,
when `m` sums to `n_R` at every rule. -/
lemma localSampleLaw_zero (cut : Bool) (γ : G.ProdFun) {m : G.ProdFun}
    (hm : G.IsShareNormalized m) (s : V) (n : ℕ) :
    G.localSampleLaw cut γ m s 0 n = Measure.pi fun _ : Fin n => G.shareLaw cut γ m s := by
  rw [localSampleLaw_eq, localShares_zero hm]

variable {G} in
/-- At an admissible grammar, when the local shares are a share vector, the local `n`-sample law is
a probability measure. -/
theorem isProbabilityMeasure_localSampleLaw {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} {h : G.CoordIdx → ℝ} {n : ℕ}
    (hn : G.IsShareVector (G.localShares m h n)) :
    IsProbabilityMeasure (G.localSampleLaw cut γ m s h n) := by
  have := isProbabilityMeasure_shareLaw hadm cut hn s
  rw [localSampleLaw_eq]
  infer_instance

variable {G} in
/-- At an admissible grammar and a share vector `m`, for every direction `h`, the local `n`-sample
law is a probability measure for all large `n`. -/
theorem eventually_isProbabilityMeasure_localSampleLaw {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (h : G.CoordIdx → ℝ) :
    ∀ᶠ n : ℕ in atTop, IsProbabilityMeasure (G.localSampleLaw cut γ m s h n) :=
  (eventually_isShareVector_localShares hm h).mono fun _ hn =>
    isProbabilityMeasure_localSampleLaw hadm cut hn

/-- An estimator sequence `est` (shares computed from the first `n` derivations) is **classically
regular at `m`** from `s`, at a charge `γ`, **with limit law `L`**: `L` is a probability law on the
local coordinates and, for every direction `h`, the scaled error `√n·(ϑ(T_n) − ϑ(m)) − h` under the
local `n`-sample law converges in law to `L` (the integral of every bounded continuous function
converges to its `L`-integral). The limit law is the same for every direction. -/
structure IsClassicallyRegular (cut : Bool) (γ m : G.ProdFun) (s : V)
    (est : ∀ n : ℕ, (Fin n → G.Derivation s) → G.ProdFun) (L : Measure (G.CoordIdx → ℝ)) :
    Prop where
  /-- The limit law is a probability law. -/
  isProbabilityMeasure : IsProbabilityMeasure L
  /-- For every direction, the scaled error under the local sample law converges in law to `L`. -/
  tendsto : ∀ (h : G.CoordIdx → ℝ) (g : BoundedContinuousFunction (G.CoordIdx → ℝ) ℝ),
    Tendsto (fun n : ℕ => ∫ x, g (Real.sqrt n •
        (G.simplexCoords (est n x) - G.simplexCoords m) - h) ∂G.localSampleLaw cut γ m s h n)
      atTop (𝓝 (∫ y, g y ∂L))

end Skeleton

end PricedGrammars
