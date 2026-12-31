/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.ScoreCGF
public import PricedGrammars.DerivationLaw.BranchingProcess.ProgenyAnalytic
public import PricedGrammars.DerivationLaw.Census.CriticalOrder
public import PricedGrammars.DerivationLaw.Collision.DiversityRenyiOrder
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import PricedGrammars.Classical.Probability.CumulantConvexity
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy

/-!
# The varentropy, the order-one rung as the ladder's limit, and the slope there

The ladder of effective counts reads a law on complete derivations at a real order `k`:
`eff_k = (Σ_τ P(τ)^k)^{1/(1-k)}`. Write `ζ(s) = log Σ_τ P(τ)^{1+s}`. Then `ζ` is the
cumulant generating function of the **log-probability score** `log P(τ)` under the law
itself, `ζ(0) = 0` because the law is proper, and

    `log eff_k = -ζ(k-1)/(k-1)`,

minus the chord of `ζ` from the origin. The ladder near order one is therefore read off `ζ`
at the origin: the limit of the chords is the derivative, which is minus the entropy, so the
order-one rung (defined separately, as the diversity) is the ladder's limit; and the slope of
the chord in `k` is minus half the second derivative, which is the variance of the
log-probability score — the **varentropy**.

That the origin is *interior* to the domain where `ζ` is finite needs a hypothesis. To the
right of order one the graded mass is at most one, so finiteness is automatic. To the left the
file asks for a window: some `η > 0` with finite graded mass at `1 − η`; the critical order
(`DerivationLaw.criticalOrder`) strictly below one supplies one
(`exists_window_of_criticalOrder_lt_one`).

## Main definitions

* `LadderVarentropy.logMass` — the log-probability score of a complete derivation.
* `LadderVarentropy.varentropy` — its variance under the law of the random derivation.

## Main results

Throughout, `L` is a subcritical offspring law and `R` a rule from which no complete derivation
is null (`hpos`), unless a bullet says otherwise. The results at or around the origin
(interior, moments, mean, derivatives, ladder limit and slope, Jensen) also take a window
`η > 0` with `derivMass L (1 - η) R ≠ ⊤` (`hlo`); the generating-function bridges and the chord
identity take instead finiteness of the graded mass at the exponent in question.

* `LadderVarentropy.mgf_logMass`, `LadderVarentropy.cgf_logMass` — the score's moment
  and cumulant generating functions are the graded mass at the shifted exponent `1 + s`,
  wherever that mass is finite.
* `LadderVarentropy.zero_mem_interior_integrableExpSet_logMass` — the window puts the origin
  inside the interior of the finiteness domain.
* `LadderVarentropy.memLp_two_logMass` — the score is square-integrable, so the varentropy
  is the second central moment of a square-integrable variable.
* `LadderVarentropy.integral_logMass_eq_neg_toReal_treeEntropy` — the mean of the score is
  minus the entropy of the derivation law.
* `LadderVarentropy.hasDerivAt_cgf_logMass_zero`,
  `LadderVarentropy.hasDerivAt_deriv_cgf_logMass_zero` — `ζ'(0)` is minus the entropy and
  `ζ''(0)` is the varentropy.
* `LadderVarentropy.exists_window_of_criticalOrder_lt_one` — a critical order strictly below one
  supplies a window (neither subcriticality of `L` nor `hpos` needed).
* `LadderVarentropy.log_toReal_renyiOrder_of_ne_one` — away from order one, where the graded
  mass at `k` is finite, the ladder is minus a chord of the cumulant generating function.
* `LadderVarentropy.tendsto_log_renyiOrder_one` — the order-one rung is the limit of the
  ladder, for an assignment `Q` that is nonnegative, normalised on every rule and subcritical
  (`ρ < 1`), with `hpos` and the window for the law `ResidualLedger.lawOf G Q`.
* `LadderVarentropy.hasDerivAt_log_renyiOrder_one` — under the same hypotheses, the slope of
  the ladder at order one is minus half the varentropy.
* `LadderVarentropy.exp_integral_logMass_eq_mgf_iff` — Jensen's inequality at the score is an
  equality exactly when every derivation from the rule has the same probability.

## Modeling decisions

* The law on complete derivations is the derivation law `ProgenyAnalytic.derivLaw` of an offspring
  law `L`; `derivMass L w` is the probability of the derivation `w`, and `logMass` is its real
  logarithm. The graded mass `GradedMass.derivMass L β R` is the `ℝ≥0∞` power sum
  `Σ_w P(w)^β`.
* The ladder statements are made for the law `ResidualLedger.lawOf G Q` of an assignment `Q`
  given as input (nonnegative, normalised on every rule, subcritical); they hold for any such
  `Q`, in particular for a pricing output. The file builds no row.
* The ladder statements use `DerivationLaw.renyiOrder`, whose value at order one is defined
  to be the diversity `diversity G Q R`, and never the raw rung at order one, whose defining
  exponent `1/(1-k)` is not a real number there.
* Null derivations are excluded by hypothesis (`derivMass L w ≠ 0` for every derivation from the
  rule) rather than handled almost everywhere; at a null derivation `logMass` takes the junk
  value `0` (`Real.log 0 = 0`).
* `ProbabilityTheory.tiltedLaw` appears only at tilt `0` (`tiltedLaw_zero_logMass`), where it is the
  derivation law itself; it is the exponential-family measure of the cumulant calculus, not a law
  the file proposes for generation.
* The same calculus is carried out for the total progeny in `ProgenyAnalytic`: an `ℝ≥0∞`
  total is identified with a measure-side generating function, and finiteness of the total
  becomes membership of Mathlib's `ProbabilityTheory.integrableExpSet`, so that the derivative
  theorems of `ScoreCGF` apply. The two differ in their score (the size of a derivation
  there, the logarithm of its own probability here).

## Scope

* The window hypothesis (finite graded mass at some exponent below one) is assumed by every
  result about the origin's neighbourhood (interior, moments, derivatives, the ladder's limit
  and slope); the file proves that a critical order below one gives it, not that it holds
  for every subcritical law. Whether the origin can be interior without it is not addressed.
* No null derivation is allowed from the rule in question (`hpos`); laws with null
  derivations are not covered by this file.
* Only the first-order behaviour of the ladder at order one is described (limit and
  derivative); no statement about higher derivatives of the ladder or about orders far from
  one is made, beyond the chord identity.

## Implementation notes

The one-variable analysis (L'Hôpital at the origin) is isolated in a private lemma over the
reals, so that the statements on the skeleton use a single named limit fact.

## Tags

branching process, complete derivation, cumulant generating function, varentropy, entropy,
effective number, chord, L'Hopital
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped BigOperators ENNReal Topology

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace LadderVarentropy

open GradedMass DerivationLaw ProgenyAnalytic

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The score: the log of a derivation's own probability -/

/-- The **log-probability score** of a complete derivation. This is the statistic whose
cumulant generating function the ladder of effective counts reads off; the progeny score
`ProgenyAnalytic.progeny` plays the same role for the size transform. At a null derivation
the value is `0` by the convention on the logarithm, which is why the results below carry a
positivity hypothesis on the derivation probabilities rather than reasoning almost
everywhere. -/
noncomputable def logMass (L : ProperLaw G) {R : V} (w : G.Derivation R) : ℝ :=
  Real.log (DerivationLaw.derivMass L w).toReal

omit [DecidableEq V] in
/-- At a derivation of nonzero probability, the exponential of a multiple of the score is the
corresponding real power of that probability. Positivity of the probability makes the logarithm
invertible here; finiteness comes from `derivMass L w ≤ 1`, which holds under every law. -/
theorem exp_mul_logMass (L : ProperLaw G) {R : V}
    {w : G.Derivation R} (hw : DerivationLaw.derivMass L w ≠ 0) (s : ℝ) :
    Real.exp (s * logMass L w) = ((DerivationLaw.derivMass L w) ^ s).toReal := by
  have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
  have hpos : 0 < (DerivationLaw.derivMass L w).toReal := ENNReal.toReal_pos hw hwt
  rw [← ENNReal.toReal_rpow, Real.rpow_def_of_pos hpos, logMass, mul_comm]

/-- **The power sums are expectations.** The `ℝ≥0∞` expectation of `P(τ)^s` under the derivation law
is the graded mass at exponent `1 + s`, when no derivation from `R` is null. (At a null derivation
with `1 + s < 0` the two termwise expressions differ: `0·0^s = 0` against `0^{1+s} = ⊤`.) Here `L`
is subcritical. -/
theorem expect_rpow_weight (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) (s : ℝ) :
    PMF.expect (derivPMF L hsub R) (fun w => (DerivationLaw.derivMass L w) ^ s) = derivMass L (1
        + s) R := by
  rw [GradedMass.derivMass]
  refine tsum_congr fun w => ?_
  have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
  rw [derivPMF_apply, ENNReal.rpow_add _ _ (hpos w) hwt, ENNReal.rpow_one]

/-- **Integrability of the exponential score**, from finiteness of the graded mass alone. This is
the analogue, for the log-probability score, of `ProgenyAnalytic.integrable_exp_progeny`. Here `L`
is subcritical and gives no derivation from `R` the mass zero. -/
theorem integrable_exp_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {s : ℝ}
    (hfin : derivMass L (1 + s) R ≠ ⊤) :
    Integrable (fun w : G.Derivation R => Real.exp (s * logMass L w))
      (derivLaw L hsub R) := by
  have h : PMF.expect (derivPMF L hsub R) (fun w => (DerivationLaw.derivMass L w) ^ s) ≠ ⊤ := by
    rw [expect_rpow_weight L hsub hpos]; exact hfin
  have hint := PMF.integrable_toReal (derivPMF L hsub R) (fun w => (DerivationLaw.derivMass L w) ^
      s) h
  refine hint.congr (Filter.Eventually.of_forall fun w => ?_)
  exact (exp_mul_logMass L (hpos w) s).symm

/-- **The bridge.** The measure-side moment generating function of the log-probability score is the
graded mass at the shifted exponent. Here `L` is subcritical, gives no derivation from `R` the mass
zero and has finite graded mass at `1 + s`. -/
theorem mgf_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {s : ℝ}
    (hfin : derivMass L (1 + s) R ≠ ⊤) :
    ProbabilityTheory.mgf (logMass L) (derivLaw L hsub R) s
      = (derivMass L (1 + s) R).toReal := by
  have h : PMF.expect (derivPMF L hsub R) (fun w => (DerivationLaw.derivMass L w) ^ s) ≠ ⊤ := by
    rw [expect_rpow_weight L hsub hpos]; exact hfin
  have hval := PMF.integral_toReal (derivPMF L hsub R) (fun w => (DerivationLaw.derivMass L w) ^ s)
      h
  rw [expect_rpow_weight L hsub hpos] at hval
  rw [ProbabilityTheory.mgf, derivLaw, ← hval]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    exp_mul_logMass L (hpos w) s)

/-- **The bridge, at the cumulant generating function.** Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 + s`. -/
theorem cgf_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {s : ℝ}
    (hfin : derivMass L (1 + s) R ≠ ⊤) :
    ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R) s
      = Real.log (derivMass L (1 + s) R).toReal := by
  rw [ProbabilityTheory.cgf, mgf_logMass L hsub hpos hfin]

/-- If the graded mass at the exponent `1 + s` is finite, then `s` lies in the finiteness domain of
the score. Here `L` is subcritical and no derivation from `R` has probability zero. -/
theorem mem_integrableExpSet_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {s : ℝ}
    (hfin : derivMass L (1 + s) R ≠ ⊤) :
    s ∈ ProbabilityTheory.integrableExpSet (logMass L) (derivLaw L hsub R) :=
  integrable_exp_logMass L hsub hpos hfin

/-- **The origin is interior to the finiteness domain**, from a two-sided window around exponent
one. The right half needs no hypothesis — the graded mass is at most one at every exponent at or
above one. The left half is the window `hlo`, supplied for instance by a critical order strictly
below one (`exists_window_of_criticalOrder_lt_one`). Here `L` is subcritical, no derivation from `R`
has probability zero, and the graded mass is finite at some exponent below one. -/
theorem zero_mem_interior_integrableExpSet_logMass (L : ProperLaw G)
    (hsub : IsSubcritical L) {R : V} (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : derivMass L (1 - η) R ≠ ⊤) :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (logMass L) (derivLaw L hsub R)) := by
  refine ProbabilityTheory.zero_mem_interior_integrableExpSet hη ?_ ?_
  · refine mem_integrableExpSet_logMass L hsub hpos ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one L hsub (by linarith) R)
  · refine mem_integrableExpSet_logMass L hsub hpos ?_
    rw [show (1 : ℝ) + -η = 1 - η by ring]
    exact hlo

/-- **The score is square-integrable** under the derivation law (given the window), so its variance
is the second central moment of a square-integrable variable. Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem memLp_two_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    MemLp (logMass L) 2 (derivLaw L hsub R) := by
  have h := ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_logMass L hsub hpos hη hlo) 2
  simpa using h

/-- **The score is integrable** under the derivation law. Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem integrable_logMass (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    Integrable (logMass L) (derivLaw L hsub R) := by
  have h := ProbabilityTheory.memLp_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_logMass L hsub hpos hη hlo) 1
  rw [← memLp_one_iff_integrable]
  simpa using h

/-- The **varentropy** of a rule: the variance of the log-probability score under the law of
the random complete derivation from that rule. Under the window and no-null hypotheses it is
the second derivative at the origin of the cumulant generating function of that score
(`hasDerivAt_deriv_cgf_logMass_zero`). -/
noncomputable def varentropy (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) : ℝ :=
  ProbabilityTheory.variance (logMass L) (derivLaw L hsub R)

/-- **The mean of the score is minus the entropy of the derivation law.** Termwise this is the
definition of the entropy integrand; the work is in moving between the `ℝ≥0∞` sum that defines the
entropy and the Bochner integral against the derivation law. Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem integral_logMass_eq_neg_toReal_treeEntropy (L : ProperLaw G)
    (hsub : IsSubcritical L) {R : V} (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : derivMass L (1 - η) R ≠ ⊤) :
    ∫ w, logMass L w ∂(derivLaw L hsub R)
      = -(CountableResidual.treeEntropy G (fun w : G.Derivation R => DerivationLaw.derivMass L
          w)).toReal := by
  have hint : Integrable (logMass L) (derivLaw L hsub R) :=
    integrable_logMass L hsub hpos hη hlo
  have hsum : ∫ w, logMass L w ∂(derivLaw L hsub R)
      = ∑' w : G.Derivation R, (DerivationLaw.derivMass L w).toReal * logMass L w := by
    rw [derivLaw] at hint ⊢
    rw [_root_.PMF.integral_eq_tsum _ _ hint]
    exact tsum_congr fun w => by rw [derivPMF_apply]; rfl
  have hent : (CountableResidual.treeEntropy G (fun w : G.Derivation R => DerivationLaw.derivMass L
      w)).toReal
      = ∑' w : G.Derivation R, Real.negMulLog (DerivationLaw.derivMass L w).toReal := by
    rw [CountableResidual.treeEntropy, ENNReal.tsum_toReal_eq (fun w => ENNReal.ofReal_ne_top)]
    refine tsum_congr fun w => ENNReal.toReal_ofReal ?_
    exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (by rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top
            (weight_le_one L w))
  rw [hsum, hent, ← tsum_neg]
  exact tsum_congr fun w => by rw [Real.negMulLog, logMass]; ring

/-- Tilting by the zero multiple of the score changes nothing. Here `L` is subcritical. -/
theorem tiltedLaw_zero_logMass (L : ProperLaw G) (hsub : IsSubcritical L) (R : V) :
    ProbabilityTheory.tiltedLaw (derivLaw L hsub R) (logMass L) 0 = derivLaw L hsub R := by
  rw [ProbabilityTheory.tiltedLaw]
  simp

/-- **First derivative at the origin: minus the entropy.** Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem hasDerivAt_cgf_logMass_zero (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    HasDerivAt (ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R))
      (-(CountableResidual.treeEntropy G (fun w : G.Derivation R => DerivationLaw.derivMass L
          w)).toReal) 0 := by
  have h := ProbabilityTheory.hasDerivAt_cgf_tiltedLaw
    (zero_mem_interior_integrableExpSet_logMass L hsub hpos hη hlo)
  rwa [tiltedLaw_zero_logMass L hsub R,
    integral_logMass_eq_neg_toReal_treeEntropy L hsub hpos hη hlo] at h

/-- The derivative at the origin of the cumulant generating function of the score is minus the
entropy of the derivation law from `R`. Here `L` is subcritical, no derivation from `R` has
probability zero, and the graded mass is finite at some exponent below one. -/
theorem deriv_cgf_logMass_zero (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    deriv (ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R)) 0
      = -(CountableResidual.treeEntropy G (fun w : G.Derivation R => DerivationLaw.derivMass L
          w)).toReal :=
  (hasDerivAt_cgf_logMass_zero L hsub hpos hη hlo).deriv

/-- **Second derivative at the origin: the varentropy.** Here `L` is subcritical, gives no
derivation from `R` the mass zero and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem hasDerivAt_deriv_cgf_logMass_zero (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    HasDerivAt (deriv (ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R)))
      (varentropy L hsub R) 0 := by
  have h := ProbabilityTheory.hasDerivAt_deriv_cgf_tiltedLaw
    (zero_mem_interior_integrableExpSet_logMass L hsub hpos hη hlo)
  rwa [tiltedLaw_zero_logMass L hsub R] at h

/-- The cumulant generating function is differentiable throughout a neighbourhood of the origin, not
only at the origin. Here `L` is subcritical, no derivation from `R` has probability zero, and the
graded mass is finite at some exponent below one. -/
theorem eventually_hasDerivAt_cgf_logMass (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {η : ℝ} (hη : 0 < η)
    (hlo : derivMass L (1 - η) R ≠ ⊤) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R))
        (deriv (ProbabilityTheory.cgf (logMass L) (derivLaw L hsub R)) x) x := by
  filter_upwards [isOpen_interior.mem_nhds
    (zero_mem_interior_integrableExpSet_logMass L hsub hpos hη hlo)] with x hx
  have h := ProbabilityTheory.hasDerivAt_cgf_tiltedLaw (X := logMass L) (P := derivLaw L hsub R) hx
  rw [h.deriv]
  exact h

/-- **The graded mass is strictly positive** at every exponent, once no derivation is null: a single
derivation already contributes a positive term. Here `L` is subcritical. -/
theorem derivMass_pos (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) (β : ℝ) : 0 < derivMass L β R
        := by
  obtain ⟨w⟩ := nonempty_derivation_of_isSubcritical L hsub R
  have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
  rw [GradedMass.derivMass]
  exact lt_of_lt_of_le (ENNReal.rpow_pos (p := β) (pos_iff_ne_zero.2 (hpos w)) hwt)
    (ENNReal.le_tsum w)

/-- The graded mass, read as a real number, is strictly positive wherever it is finite. Here `L` is
subcritical and no derivation from `R` has probability zero. -/
theorem toReal_derivMass_pos (L : ProperLaw G) (hsub : IsSubcritical L) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass L w ≠ 0) {β : ℝ} (hfin : derivMass L β R ≠
        ⊤) :
    0 < (derivMass L β R).toReal :=
  ENNReal.toReal_pos (derivMass_pos L hsub hpos β).ne' hfin

omit [DecidableEq V] in
/-- **The critical order strictly below one supplies the left half of the window**, from its
definition as an infimum of the exponents with finite graded mass. -/
theorem exists_window_of_criticalOrder_lt_one (L : ProperLaw G)
    {R : V} (h : criticalOrder L R < (1 : EReal)) :
    ∃ η : ℝ, 0 < η ∧ derivMass L (1 - η) R ≠ ⊤ := by
  obtain ⟨c, hc1, hc2⟩ := exists_between h
  have hcbot : c ≠ ⊥ := ne_bot_of_gt hc1
  have hctop : c ≠ ⊤ := ne_top_of_lt hc2
  refine ⟨1 - c.toReal, ?_, ?_⟩
  · have : ((c.toReal : ℝ) : EReal) < ((1 : ℝ) : EReal) := by
      rw [EReal.coe_toReal hctop hcbot]; exact_mod_cast hc2
    have h' : c.toReal < 1 := EReal.coe_lt_coe_iff.1 this
    linarith
  · have hlt : criticalOrder L R < ((c.toReal : ℝ) : EReal) := by
      rw [EReal.coe_toReal hctop hcbot]; exact hc1
    have := derivMass_ne_top_of_criticalOrder_lt L hlt
    rwa [show (1 : ℝ) - (1 - c.toReal) = c.toReal by ring]

/-- Shifting by one carries the punctured neighbourhood of one to the punctured
neighbourhood of the origin. -/
private theorem tendsto_sub_one : Tendsto (fun k : ℝ => k - 1) (𝓝[≠] 1) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun k : ℝ => k - 1) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
      (continuous_id.sub continuous_const).tendsto 1
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with k hk
    simpa [sub_eq_zero] using hk

/-- **The analytic core, stated over the reals alone.** A function that agrees, off the
point `1`, with minus the chord of `ζ` from the origin, and whose value at `1` is minus the
derivative of `ζ` at the origin, is differentiable at `1` with derivative minus half the
second derivative of `ζ` there. The proof is one application of L'Hôpital's rule to
`ζ'(0)·s - ζ(s)` over `s²`, whose derivative quotient is minus half the chord of `ζ'`. -/
private theorem hasDerivAt_of_slope_core (ζ F : ℝ → ℝ) {v : ℝ}
    (hopen : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt ζ (deriv ζ x) x)
    (hζ0 : ζ 0 = 0) (hd2 : HasDerivAt (deriv ζ) v 0)
    (hF1 : F 1 = -deriv ζ 0)
    (hF : ∀ᶠ k in 𝓝[≠] (1 : ℝ), F k = -(ζ (k - 1) / (k - 1))) :
    HasDerivAt F (-v / 2) 1 := by
  have hζc : Tendsto ζ (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto ζ (𝓝 (0 : ℝ)) (𝓝 (ζ 0)) := hopen.self_of_nhds.continuousAt
    rwa [hζ0] at h
  have hff' : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      HasDerivAt (fun s => deriv ζ 0 * s - ζ s) (deriv ζ 0 - deriv ζ x) x := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hopen] with x hx
    have h1 : HasDerivAt (fun s : ℝ => deriv ζ 0 * s) (deriv ζ 0) x := by
      simpa [mul_comm] using hasDerivAt_mul_const (c := deriv ζ 0) (x := x)
    exact h1.sub hx
  have hgg' : ∀ᶠ x in 𝓝[≠] (0 : ℝ), HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by
    filter_upwards with x
    simpa using hasDerivAt_pow 2 x
  have hg' : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 2 * x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero hx
  have hfa : Tendsto (fun s => deriv ζ 0 * s - ζ s) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => deriv ζ 0 * s - ζ s) (𝓝 (0 : ℝ))
        (𝓝 (deriv ζ 0 * 0 - 0)) :=
      Filter.Tendsto.sub ((continuous_const.mul continuous_id).tendsto 0) hζc
    simpa using h.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun s : ℝ => s ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun x : ℝ => (deriv ζ 0 - deriv ζ x) / (2 * x)) (𝓝[≠] (0 : ℝ))
      (𝓝 (-v / 2)) := by
    have h2 : Tendsto (fun x : ℝ => -(slope (deriv ζ) 0 x) / 2) (𝓝[≠] (0 : ℝ)) (𝓝 (-v / 2)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hd2).neg).div_const 2
    refine h2.congr fun x => ?_
    rw [slope_def_field]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp
      ring
  have hcore := HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg' hfa hga hdiv
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hcore.comp tendsto_sub_one).congr' ?_
  filter_upwards [hF, self_mem_nhdsWithin] with k hk hk1
  have hk1' : k - 1 ≠ 0 := sub_ne_zero.2 hk1
  simp only [Function.comp_apply, slope_def_field, hk, hF1]
  field_simp
  ring

/-! ### The ladder near the order one -/

/-- **Away from order one the ladder is a chord of the cumulant generating function.** The logarithm
of the effective count of order `k` is minus the chord of `ζ` from the origin to `k - 1`. Here `Q`
is subcritical, every derivation from `R` has positive probability and the graded mass of the law at
order `k` is finite. -/
theorem log_toReal_renyiOrder_of_ne_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {k : ℝ} (hk : k ≠ 1) (hfin : derivMass (ResidualLedger.lawOf G Q) k R ≠ ⊤) :
    Real.log (renyiOrder G Q k R).toReal
      = -(ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
          (derivLaw (ResidualLedger.lawOf G Q) hsub R) (k - 1) / (k - 1)) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.2 hk
  have hk2 : (1 : ℝ) - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
  have hmpos : 0 < (derivMass (ResidualLedger.lawOf G Q) k R).toReal :=
    toReal_derivMass_pos _ hsub hpos hfin
  have hkk : (1 : ℝ) + (k - 1) = k := by ring
  rw [renyiOrder_of_ne_one G Q hk, renyiDiversity, ← ENNReal.toReal_rpow, Real.log_rpow hmpos,
    cgf_logMass _ hsub hpos (by rw [hkk]; exact hfin), hkk]
  field_simp
  ring

/-- **At order one the ladder is the entropy.** Here `Q` is proper and subcritical. -/
theorem log_toReal_renyiOrder_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    Real.log (renyiOrder G Q 1 R).toReal
      = (CountableResidual.treeEntropy G
          (fun w : G.Derivation R => DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w)).toReal
              := by
  rw [renyiOrder_one, ENNReal.toReal_ofReal (diversity_pos G Q R).le, diversity, Real.log_exp,
    logDiversity_eq_toReal_treeEntropy G Q hQnn hQnorm hrho]

/-- The chord identity, `log eff_k = −ζ(k − 1)/(k − 1)` with `eff_k` the effective count of order
`k` and `ζ` the cumulant generating function of the score, holds throughout a punctured
neighbourhood of order one. Here the law of the assignment `Q` is subcritical, no derivation from
`R` has probability zero under it, and its graded mass is finite at some exponent below one. -/
theorem eventually_log_toReal_renyiOrder (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤) :
    ∀ᶠ k in 𝓝[≠] (1 : ℝ), Real.log (renyiOrder G Q k R).toReal
      = -(ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
          (derivLaw (ResidualLedger.lawOf G Q) hsub R) (k - 1) / (k - 1)) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (show 1 - η < 1 by linarith))]
    with k hk hk2
  refine log_toReal_renyiOrder_of_ne_one G Q hsub hpos hk ?_
  exact derivMass_ne_top_of_le _
    (le_of_lt hk2) hlo

/-- **The order-one rung is the limit of the ladder.** As the order tends to one from either side,
the logarithm of the effective count tends to the logarithm of the diversity `diversity G Q R`, the
value the ladder takes at order one: the chord of a cumulant generating function through the origin
tends to the derivative there. Here `Q` is proper and subcritical, every derivation from `R` has
positive probability, and the graded mass of the law at some order `1 − η` with `η > 0` is finite.
-/
theorem tendsto_log_renyiOrder_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤) :
    Tendsto (fun k : ℝ => Real.log (renyiOrder G Q k R).toReal) (𝓝[≠] 1)
      (𝓝 (Real.log (diversity G Q R))) := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  have hslope := hasDerivAt_iff_tendsto_slope.1
    (hasDerivAt_cgf_logMass_zero (ResidualLedger.lawOf G Q) hsub hpos hη hlo)
  have hcgf0 : ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
      (derivLaw (ResidualLedger.lawOf G Q) hsub R) 0 = 0 := ProbabilityTheory.cgf_zero
  have hlim : Tendsto (fun s : ℝ =>
      -(ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
          (derivLaw (ResidualLedger.lawOf G Q) hsub R) s / s)) (𝓝[≠] (0 : ℝ))
      (𝓝 (Real.log (diversity G Q R))) := by
    have hval : Real.log (diversity G Q R)
        = -(-(CountableResidual.treeEntropy G
            (fun w : G.Derivation R => DerivationLaw.derivMass (ResidualLedger.lawOf G Q)
                w)).toReal) := by
      rw [diversity, Real.log_exp, logDiversity_eq_toReal_treeEntropy G Q hQnn hQnorm hrho]
      ring
    rw [hval]
    refine (hslope.neg).congr fun s => ?_
    rw [slope_def_field, hcgf0]
    ring_nf
  refine (hlim.comp tendsto_sub_one).congr' ?_
  filter_upwards [eventually_log_toReal_renyiOrder G Q hsub hpos hη hlo] with k hk
  exact hk.symm

/-- **The slope of the ladder at order one is minus half the varentropy.** To first order in the
order, the logarithm of the effective count falls away from its order-one value at half the
varentropy per unit of order. Here `Q` is proper and subcritical, every derivation from `R` has
positive probability, and the graded mass of the law at some order `1 − η` with `η > 0` is finite.
-/
theorem hasDerivAt_log_renyiOrder_one (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤) :
    HasDerivAt (fun k : ℝ => Real.log (renyiOrder G Q k R).toReal)
      (-(varentropy (ResidualLedger.lawOf G Q)
          (ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho) R) / 2) 1 := by
  set hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho with hsubdef
  refine hasDerivAt_of_slope_core
    (ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
      (derivLaw (ResidualLedger.lawOf G Q) hsub R)) _
    (eventually_hasDerivAt_cgf_logMass (ResidualLedger.lawOf G Q) hsub hpos hη hlo)
    ProbabilityTheory.cgf_zero
    (hasDerivAt_deriv_cgf_logMass_zero (ResidualLedger.lawOf G Q) hsub hpos hη hlo) ?_ ?_
  · rw [log_toReal_renyiOrder_one G Q hQnn hQnorm hrho,
      deriv_cgf_logMass_zero (ResidualLedger.lawOf G Q) hsub hpos hη hlo, neg_neg]
  · exact eventually_log_toReal_renyiOrder G Q hsub hpos hη hlo

open MeasureTheory Filter Set ProbabilityTheory in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
/-- **An almost-everywhere constant score is constant.** When no derivation from the rule is null,
every derivation is an atom of positive mass under the derivation law, so a score that is almost
everywhere equal to `c` equals `c` at every derivation. Here `L` is subcritical. -/
theorem forall_logMass_eq_of_ae_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal))
    {c : ℝ}
    (hae : PricedGrammars.LadderVarentropy.logMass L
      =ᵐ[PricedGrammars.ProgenyAnalytic.derivLaw L hsub R]
        Function.const (G.Derivation R) c)
    (w : G.Derivation R) : PricedGrammars.LadderVarentropy.logMass L w = c := by
  by_contra hw
  have hzero : derivLaw L hsub R {x : G.Derivation R | ¬ logMass L x = c} = 0 := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae
    exact hae
  have hle : derivLaw L hsub R {w} ≤ 0 := by
    rw [← hzero]
    exact measure_mono (Set.singleton_subset_iff.mpr hw)
  have hval : derivLaw L hsub R {w} = DerivationLaw.derivMass L w := by
    rw [derivLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), derivPMF_apply]
  rw [hval, le_zero_iff] at hle
  exact hpos w hle

open MeasureTheory Filter Set ProbabilityTheory in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
/-- **The probability of a derivation from its score**, when no derivation is null. -/
theorem weight_eq_ofReal_exp_logMass {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal))
    (w : G.Derivation R) : PricedGrammars.DerivationLaw.derivMass L w = ENNReal.ofReal
    (Real.exp (PricedGrammars.LadderVarentropy.logMass L w)) := by
  have hne : DerivationLaw.derivMass L w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
  rw [logMass, Real.exp_log (ENNReal.toReal_pos (hpos w) hne), ENNReal.ofReal_toReal hne]

open MeasureTheory Filter Set ProbabilityTheory in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
/-- **Jensen's inequality at the log-probability score holds with equality exactly at a law that
gives every derivation from the rule the same probability** (no null derivation, window hypothesis).
Here `L` is subcritical and has finite graded mass at `1 − η` for some `η > 0`. -/
theorem exp_integral_logMass_eq_mgf_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    (L : PricedGrammars.DerivationLaw.ProperLaw G)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical L) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass L w ≠ (0 : ENNReal))
    {η : ℝ} (hη : (0 : ℝ) < η)
    (hlo : PricedGrammars.GradedMass.derivMass L ((1 : ℝ) - η) R ≠ ⊤) : Real.exp (∫ (w :
    G.Derivation R), PricedGrammars.LadderVarentropy.logMass L w
    ∂PricedGrammars.ProgenyAnalytic.derivLaw L hsub R) = ProbabilityTheory.mgf
    (PricedGrammars.LadderVarentropy.logMass L)
    (PricedGrammars.ProgenyAnalytic.derivLaw L hsub R) (1 : ℝ) ↔ ∀ (w w' : G.Derivation
    R), PricedGrammars.DerivationLaw.derivMass L w =
    PricedGrammars.DerivationLaw.derivMass L w' := by
  have hmgf : ProbabilityTheory.mgf (logMass L) (derivLaw L hsub R) 1
      = ∫ w, Real.exp (logMass L w) ∂(derivLaw L hsub R) := by
    rw [ProbabilityTheory.mgf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp)
  constructor
  · intro heq w w'
    have hfin : derivMass L (1 + 1) R ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one L hsub (by norm_num) R)
    have hint_f : Integrable (logMass L) (derivLaw L hsub R) :=
      integrable_logMass L hsub hpos hη hlo
    have hint_g : Integrable (Real.exp ∘ logMass L) (derivLaw L hsub R) := by
      have h := integrable_exp_logMass L hsub hpos (s := 1) hfin
      simpa [Function.comp_def] using h
    rcases StrictConvexOn.ae_eq_const_or_map_average_lt strictConvexOn_exp
      Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hint_f hint_g with hae | hlt
    · rw [average_eq_integral] at hae
      rw [weight_eq_ofReal_exp_logMass L hpos w,
        weight_eq_ofReal_exp_logMass L hpos w',
        forall_logMass_eq_of_ae_eq L hsub hpos hae w,
        forall_logMass_eq_of_ae_eq L hsub hpos hae w']
    · rw [average_eq_integral, average_eq_integral, ← hmgf] at hlt
      exact absurd heq (ne_of_lt hlt)
  · intro h
    obtain ⟨w₀⟩ := nonempty_derivation_of_isSubcritical L hsub R
    have hconst : logMass L = Function.const (G.Derivation R) (logMass L w₀) :=
      funext fun w => by rw [logMass, logMass, h w w₀]; rfl
    rw [hmgf, hconst]
    simp [integral_const]

end LadderVarentropy

end PricedGrammars
