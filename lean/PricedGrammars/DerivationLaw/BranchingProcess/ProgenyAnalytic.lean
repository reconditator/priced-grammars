/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
import PricedGrammars.Classical.Probability.PMFIntegral

/-!
# The total progeny's generating function as a measure-side integral

For a subcritical offspring law `L`, this module sets up the bridge between the library's
`ℝ≥0∞`-valued generating function of the total progeny and Mathlib's measure-side moment
generating function: it names the total progeny as a real score and the derivation law as a
probability measure, identifies the generating function with a `PMF` expectation, and proves
that the exponential score `exp (θ·|τ|)` is integrable against the derivation law wherever the
`ℝ≥0∞` generating function is finite at `exp θ`.

The two objects both called a moment generating function are:

* `PricedGrammars.DerivationLaw.mgf L z R = ∑' w, derivMass L w * z ^ nodeCount w`
  — an `ℝ≥0∞`-valued generating function in a *multiplier* `z`;
* `ProbabilityTheory.mgf X μ t = μ[fun ω ↦ exp (t * X ω)]` — a Bochner integral
  against a measure.

The bridge substitutes `z = exp θ` and converts a `tsum` in `ℝ≥0∞` into a Bochner integral.

## Main definitions

* `progeny` — the total progeny `|τ|` of a complete derivation, as a real score.
* `derivLaw` — the law of the random complete derivation from a rule, a probability measure
  (`instIsProbabilityMeasureDerivLaw`).

## Main results

* `expect_pow_nodeCount` — under subcriticality, the `PMF` expectation of `z ^ |τ|` under the
  derivation law is the generating function `mgf L z R`.
* `integrable_exp_progeny` — under subcriticality, `exp (θ·|τ|)` is integrable against the
  derivation law from `R` whenever `mgf L (exp θ) R` is finite; no sign of `θ` is assumed.
* `toReal_pow_ofReal_exp`, `ofReal_exp_mul_natCast` — the change of coordinates between
  `(e^θ)^k` in `ℝ≥0∞` and `e^{θ·k}` in `ℝ`.

## Modeling decisions

* **The law.** `derivLaw L hsub R` is the measure of the derivation law `derivPMF L hsub R` of a
  subcritical offspring law; the law `L` is supplied, not built from a pricing.
* **The hypothesis.** Integrability is read off finiteness of the `ℝ≥0∞` generating function at
  the single multiplier `exp θ`; nothing else about `L` beyond subcriticality is assumed.

## Scope

* Only the bridge and integrability at one tilt are proved: no differentiability, analyticity,
  tilted law, tilted mean or variance is derived here.
* Nothing is claimed at a tilt where the generating function is infinite, and finiteness at a
  positive tilt is not supplied here: it is a hypothesis.

## Tags

branching process, total progeny, exponential tilt, moment generating function,
integrability
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped ENNReal NNReal Topology BigOperators

open PricedGrammars
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace ProgenyAnalytic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The score and the law -/

/-- The **total progeny** of a complete derivation, as a real-valued score. This is
`|τ|`. -/
noncomputable def progeny {R : V} (w : G.Derivation R) : ℝ := (nodeCount w : ℝ)

/-- The law of the random complete derivation from `R` under a subcritical offspring law, as a
measure. -/
noncomputable def derivLaw (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    Measure (G.Derivation R) := (derivPMF L hsub R).toMeasure

/-- The derivation law is a probability measure. -/
instance instIsProbabilityMeasureDerivLaw (L : ProperLaw G)
    (hsub : IsSubcritical L) (R : V) : IsProbabilityMeasure (derivLaw L hsub R) :=
  inferInstanceAs (IsProbabilityMeasure (derivPMF L hsub R).toMeasure)

/-! ### The bridge -/

/-- The `PMF` expectation of `z ^ |τ|` is the library's generating function — a restatement of the
definition through `PMF.expect`, the form in which the integration lemmas apply. Here the offspring
law is subcritical. -/
theorem expect_pow_nodeCount (L : ProperLaw G) (hsub : IsSubcritical L)
    (z : ℝ≥0∞) (R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => z ^ (nodeCount w)) = mgf L z R :=
  tsum_congr fun w => by rw [derivPMF_apply]

/-- `(e^θ)^n` read in `ℝ≥0∞` and brought back is `e^{θ·n}`. -/
theorem toReal_pow_ofReal_exp (θ : ℝ) (k : ℕ) :
    ((ENNReal.ofReal (Real.exp θ)) ^ k).toReal = Real.exp (θ * k) := by
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg θ),
    ENNReal.toReal_ofReal (pow_nonneg (Real.exp_nonneg θ) k), mul_comm,
    Real.exp_nat_mul]

/-- `e^{t·k}` read in `ℝ≥0∞` is the `k`-th power of `e^t` read in `ℝ≥0∞`. -/
lemma ofReal_exp_mul_natCast (t : ℝ) (k : ℕ) :
    ENNReal.ofReal (Real.exp (t * (k : ℝ))) = ENNReal.ofReal (Real.exp t) ^ k := by
  rw [mul_comm, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg t)]

/-- **Integrability of the exponential score**, from finiteness of the `ℝ≥0∞` generating function
alone. Here `L` is subcritical. -/
theorem integrable_exp_progeny (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} {θ : ℝ} (hfin : mgf L (ENNReal.ofReal (Real.exp θ)) R ≠ ⊤) :
    Integrable (fun w : G.Derivation R => Real.exp (θ * progeny w))
      (derivLaw L hsub R) := by
  have h : PMF.expect (derivPMF L hsub R)
      (fun w => (ENNReal.ofReal (Real.exp θ)) ^ (nodeCount w)) ≠ ⊤ := by
    rw [expect_pow_nodeCount]; exact hfin
  have hint := PMF.integrable_toReal (derivPMF L hsub R)
    (fun w => (ENNReal.ofReal (Real.exp θ)) ^ (nodeCount w)) h
  refine hint.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [progeny]
  exact toReal_pow_ofReal_exp θ (nodeCount w)


end ProgenyAnalytic

end PricedGrammars
