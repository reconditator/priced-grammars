/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.ScoreRaySubcritical
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Moments.ChargedDerivationReward
public import PricedGrammars.DerivationLaw.Moments.VarianceReal
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.RewardFirstMoment

/-!
# The mean of a statistic of a derivation

A *statistic* is a real number `f_p` attached to each production, earned once per
application; the statistic of a derivation is its total over the nodes, `X_R`. This
file identifies the expectation of that total, for an arbitrary real statistic and an
arbitrary subcritical assignment, with the solution of a single affine system

  `φ = f̄ + M·φ`,   `f̄(R) = Σ_p Q(p∣R)·f_p`,

`M` the mean matrix of the assignment; and it proves that every moment of the total
is finite.

Standing setting: finitely many rules, each with finitely many productions. The
identification is stated at two grades. At the grade of an offspring law the
hypotheses are subcriticality, finiteness of the moments involved, and entrywise
summability of the powers of the mean matrix. At the grade of an assignment —
nonnegative, row-normalized at every rule, with mean matrix of spectral radius
below one — all of those are discharged, and the conclusion carries no side
condition.

## Main definitions

* `DerivationLaw.derivStat` — the total of a real statistic over a derivation.
* `DerivationLaw.statMean` — the expected total of a real statistic: the
  difference of the expected totals of its two parts.

## Main results

* `DerivationLaw.integral_derivStat_eq_statMean`,
  `DerivationLaw.statMean_eq_meanVector` — **the mean clause at a statistic of
  either sign**: the expectation of the total of the statistic over a random
  derivation is the mean vector of the statistic.
* `DerivationLaw.integral_derivStat_eq_meanVector_of_assign` — the same at an
  arbitrary nonnegative, row-normalized, spectrally subcritical assignment, with
  every side condition discharged.
* `DerivationLaw.integrable_pow_derivStat`,
  `DerivationLaw.integrable_pow_derivStat_of_assign` — **every moment of the
  total is finite**, the second from subcriticality of the assignment alone.
* `Skeleton.statReal_chargeStat` — the real reward of a nonnegative
  statistic is the statistic itself: the round trip through `ℝ≥0∞` changes nothing.

## Modeling decisions

* **Either sign.** A statistic may be negative, while the moment layer it is built on
  is `[0,∞]`-valued. A statistic is therefore read through its two parts
  (`chargeStat` at `f` and at `-f`, the reward reading of a real payoff reused from
  `ChargedDerivationReward`) and its expectation as the difference of their expected totals.
  That this difference is the honest expectation of the total is
  `integral_derivStat_eq_statMean`: it is the Bochner integral of `derivStat` against
  the law of a random derivation. `derivStat_eq_sub_toReal` is the same split read
  derivation by derivation.
* **Uniqueness without invertibility.** The hypothesis carried is entrywise
  summability of the powers of the mean matrix — the operational form of
  `ρ(M) < 1` — and uniqueness is the Neumann solver's. Invertibility of `I − M` is a
  consequence rather than an input. A spectral hypothesis on a nonnegative
  mean matrix supplies that summability through
  `Matrix.summable_pow_apply_of_spectralRadius_lt_one`, which is how the
  assignment-grade statements below reach it.
* **One bound carries the finiteness.** A derivation pays at most a bound on the
  statistic at each of its expansions, so its total is dominated by a constant
  multiple of its size — and every moment of the size is finite under a subcritical
  assignment. Both halves of that — the progeny bound and the polynomial-moment
  finiteness it feeds — are taken from the moment layer rather than reproved.

## Scope

* **Only the mean.** The variance and the covariance of a statistic are not treated
  here. The second-moment layer takes a mean vector as an input parameter and is
  stated at a nonnegative reward; nothing here extends it to a statistic of either
  sign, and that is a scope decision rather than an obstruction — the split used for
  the mean is linear and does not survive squaring unchanged.
* **Finiteness, not values.** For `k ≥ 2` the `k`-th moment of the total is shown to
  exist; its value is not computed here.
* **Two grades of hypothesis.** At the grade of an offspring law the finiteness inputs are
  hypotheses: finite expected totals of the two parts from every rule for the mean, and one finite
  exponential moment of the size of a derivation at some `z > 1`, at every rule, for the higher
  moments. They are discharged only for the law of a nonnegative, row-normalized, spectrally
  subcritical assignment, where such a moment exists. A law that is subcritical but whose size has
  no finite exponential moment is outside the discharged statements.
* **The conditional mean.** The per-rule algebra is available
  (`Skeleton.sum_mul_prodCharge`), but the reading of the conditional mean of the
  total given the root production, and the substitution of the mean vector into it, are
  not developed here.

## Tags

branching process, statistic, mean vector, affine system, Neumann series,
moments, subcriticality
-/

@[expose] public section

open scoped ENNReal BigOperators
open Matrix MeasureTheory

namespace PricedGrammars

namespace DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### A statistic of either sign -/

section Statistic

/-- The total of a real statistic over a derivation: the statistic of the
production applied at each node, summed over the nodes. -/
noncomputable def derivStat (f : ∀ T : V, G.Production T → ℝ) :
    ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      f R p + ∑ c : Σ U : V, Fin (G.mult R p U), derivStat f (ch c.1 c.2)

omit [DecidableEq V] in
/-- A statistic is the difference of its two parts, read over `ℝ`. -/
lemma toReal_chargeStat_sub (f : ∀ T : V, G.Production T → ℝ) (T : V) (p : G.Production T) :
    (chargeStat f T p).toReal - (chargeStat (fun T' p' => -(f T' p')) T p).toReal = f T p := by
  simp only [chargeStat, ENNReal.toReal_ofReal']
  rcases le_total 0 (f T p) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

omit [DecidableEq V] in
/-- **The total of a statistic is the difference of the totals of its two
parts**, derivation by derivation. -/
lemma derivStat_eq_sub_toReal (f : ∀ T : V, G.Production T → ℝ) {R : V} (w : G.Derivation R) :
    derivStat f w
      = (derivAccum (chargeStat f) w).toReal
        - (derivAccum (chargeStat fun T' p' => -(f T' p')) w).toReal := by
  induction w with
  | @node R' p ch ih =>
      have hstat : derivStat f (.node p ch : G.Derivation R')
          = f R' p + ∑ c : Σ U : V, Fin (G.mult R' p U), derivStat f (ch c.1 c.2) := rfl
      have hadm : ∀ g : ∀ T : V, G.Production T → ℝ,
          derivAccum (chargeStat g) (.node p ch : G.Derivation R')
            = chargeStat g R' p
              + ∑ c : Σ U : V, Fin (G.mult R' p U), derivAccum (chargeStat g) (ch c.1 c.2) :=
        fun _ => rfl
      have hfinp : ∀ c : Σ U : V, Fin (G.mult R' p U),
          derivAccum (chargeStat f) (ch c.1 c.2) ≠ ⊤ :=
        fun c => derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) (ch c.1 c.2)
      have hfinn : ∀ c : Σ U : V, Fin (G.mult R' p U),
          derivAccum (chargeStat fun T' p' => -(f T' p')) (ch c.1 c.2) ≠ ⊤ :=
        fun c => derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) (ch c.1 c.2)
      have hsum : ∑ c : Σ U : V, Fin (G.mult R' p U), derivStat f (ch c.1 c.2)
          = (∑ c : Σ U : V, Fin (G.mult R' p U),
              (derivAccum (chargeStat f) (ch c.1 c.2)).toReal)
            - ∑ c : Σ U : V, Fin (G.mult R' p U),
              (derivAccum (chargeStat fun T' p' => -(f T' p')) (ch c.1 c.2)).toReal := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => ih c.1 c.2
      rw [hstat, hsum, hadm f, hadm fun T' p' => -(f T' p'),
        ENNReal.toReal_add (show chargeStat f R' p ≠ ⊤ from ENNReal.ofReal_ne_top)
          (ENNReal.sum_lt_top.mpr fun c _ => (hfinp c).lt_top).ne,
        ENNReal.toReal_add
          (show chargeStat (fun T' p' => -(f T' p')) R' p ≠ ⊤ from ENNReal.ofReal_ne_top)
          (ENNReal.sum_lt_top.mpr fun c _ => (hfinn c).lt_top).ne,
        ENNReal.toReal_sum (fun c _ => hfinp c), ENNReal.toReal_sum (fun c _ => hfinn c)]
      have hp := toReal_chargeStat_sub f R' p
      linarith

/-- The expected total of a real statistic over a random derivation: the difference of the expected
totals of its two parts. JUNK VALUE: a part with infinite expected total enters as `0`. -/
noncomputable def statMean (L : ProperLaw G) (f : ∀ T : V, G.Production T → ℝ) : V → ℝ :=
  firstMomentReal L (chargeStat f) - firstMomentReal L (chargeStat fun T' p' => -(f T' p'))

section Mean

variable (L : ProperLaw G) (f : ∀ T : V, G.Production T → ℝ)
  (hp : ∀ T, firstMoment L (chargeStat f) T ≠ ⊤)
  (hn : ∀ T, firstMoment L (chargeStat fun T' p' => -(f T' p')) T ≠ ⊤)

include hp hn in
/-- **The mean of a statistic is the mean vector.** The expected total of a real statistic over a
random derivation is the Neumann solution of `φ = f̄ + M·φ`, the source being the per-rule mean
`f̄(R) = Σ_p Q(p∣R)·f_p` of the statistic; and, the powers of the mean matrix being summable, it is
the only solution (`Skeleton.eq_meanVector`). Here `L` is subcritical and the positive and negative
parts of `f` have finite expected totals from every rule. -/
theorem statMean_eq_meanVector (hsub : IsSubcritical L)
    (hsum : ∀ i j, Summable fun k => (G.meanMatrix (prodProb L) ^ k) i j) :
    statMean L f = G.meanVector (prodProb L) f := by
  refine G.eq_meanVector hsum ?_
  have hP := congrFun (firstMomentReal_eq_statRowMean_add_mulVec L (chargeStat f)
    (fun _ _ => ENNReal.ofReal_ne_top) hp hsub)
  have hN := congrFun (firstMomentReal_eq_statRowMean_add_mulVec L
    (chargeStat fun T' p' => -(f T' p')) (fun _ _ => ENNReal.ofReal_ne_top) hn hsub)
  funext R
  have hsrc : G.statRowMean (prodProb L) (statReal (chargeStat f)) R
      - G.statRowMean (prodProb L) (statReal (chargeStat fun T' p' => -(f T' p'))) R
      = G.statRowMean (prodProb L) f R := by
    rw [Skeleton.statRowMean, Skeleton.statRowMean, Skeleton.statRowMean,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub]
    exact congrArg _ (toReal_chargeStat_sub f R q)
  have hpR := hP R
  have hnR := hN R
  simp only [Pi.add_apply] at hpR hnR
  simp only [statMean, Pi.sub_apply, Pi.add_apply]
  rw [Matrix.mulVec_sub, Pi.sub_apply, hpR, hnR]
  linarith

end Mean

section Expectation

variable (L : ProperLaw G) (hsub : IsSubcritical L) (f : ∀ T : V, G.Production T → ℝ)
  (hp : ∀ T, firstMoment L (chargeStat f) T ≠ ⊤)
  (hn : ∀ T, firstMoment L (chargeStat fun T' p' => -(f T' p')) T ≠ ⊤)

include hp hn in
/-- **The expectation of the total of a statistic is `statMean`.** The Bochner integral of the total
against the law of a random derivation is the difference of the two parts' expected totals. Here `L`
is subcritical and both parts of the statistic have finite expected totals from every rule. -/
theorem integral_derivStat_eq_statMean (R : V) :
    ∫ w, derivStat f w ∂(derivPMF L hsub R).toMeasure = statMean L f R := by
  have hep : PMF.expect (derivPMF L hsub R) (fun w => derivAccum (chargeStat f) w) ≠ ⊤ := by
    rw [AccumulatedRewardMoments.expect_derivAccum (L := L)]
    exact hp R
  have hen : PMF.expect (derivPMF L hsub R)
      (fun w => derivAccum (chargeStat fun T' p' => -(f T' p')) w) ≠ ⊤ := by
    rw [AccumulatedRewardMoments.expect_derivAccum (L := L)]
    exact hn R
  have hfun : (fun w : G.Derivation R => derivStat f w)
      = fun w => (derivAccum (chargeStat f) w).toReal
        - (derivAccum (chargeStat fun T' p' => -(f T' p')) w).toReal :=
    funext fun w => derivStat_eq_sub_toReal f w
  rw [hfun, integral_sub (PMF.integrable_toReal _ _ hep) (PMF.integrable_toReal _ _ hen),
    PMF.integral_toReal _ _ hep, PMF.integral_toReal _ _ hen, statMean, Pi.sub_apply,
    firstMomentReal, firstMomentReal,
    AccumulatedRewardMoments.expect_derivAccum (L := L),
    AccumulatedRewardMoments.expect_derivAccum (L := L)]

end Expectation

section AllMoments

omit [DecidableEq V] in
/-- The absolute total of a statistic is at most the sum of the totals of its two
parts. -/
lemma ofReal_abs_derivStat_le (f : ∀ T : V, G.Production T → ℝ) {R : V} (w : G.Derivation R) :
    ENNReal.ofReal |derivStat f w|
      ≤ derivAccum (chargeStat f) w + derivAccum (chargeStat fun T' p' => -(f T' p')) w := by
  have ha : derivAccum (chargeStat f) w ≠ ⊤ :=
    derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) w
  have hb : derivAccum (chargeStat fun T' p' => -(f T' p')) w ≠ ⊤ :=
    derivAccum_ne_top (fun _ _ => ENNReal.ofReal_ne_top) w
  have habs : |derivStat f w|
      ≤ (derivAccum (chargeStat f) w).toReal
        + (derivAccum (chargeStat fun T' p' => -(f T' p')) w).toReal := by
    rw [derivStat_eq_sub_toReal f w]
    rcases abs_cases ((derivAccum (chargeStat f) w).toReal
        - (derivAccum (chargeStat fun T' p' => -(f T' p')) w).toReal) with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
      linarith [ENNReal.toReal_nonneg (a := derivAccum (chargeStat fun T' p' => -(f T' p')) w)]
    · rw [he]
      linarith [ENNReal.toReal_nonneg (a := derivAccum (chargeStat f) w)]
  calc ENNReal.ofReal |derivStat f w|
      ≤ ENNReal.ofReal ((derivAccum (chargeStat f) w).toReal
          + (derivAccum (chargeStat fun T' p' => -(f T' p')) w).toReal) :=
        ENNReal.ofReal_le_ofReal habs
    _ = derivAccum (chargeStat f) w + derivAccum (chargeStat fun T' p' => -(f T' p')) w := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

variable (L : ProperLaw G) (hsub : IsSubcritical L) {z : ℝ} (hz : 1 < z)
  (hmgf : ∀ T : V, mgf L (ENNReal.ofReal z) T ≠ ⊤)

include hsub hz hmgf in
/-- **Every moment of the total of a statistic is finite.** The total is dominated by a constant
multiple of the size of the derivation, whose every moment is finite. Here `L` is a subcritical
offspring law and, at one `z > 1`, the exponential moment of the size is finite at every rule. -/
theorem integrable_pow_derivStat (f : ∀ T : V, G.Production T → ℝ) (k : ℕ) (R : V) :
    Integrable (fun w => derivStat f w ^ k) (derivPMF L hsub R).toMeasure := by
  obtain ⟨C, hCtop, hC⟩ :=
    exists_bound_of_ne_top (r := chargeStat f) (fun _ _ => ENNReal.ofReal_ne_top)
  obtain ⟨D, hDtop, hD⟩ :=
    exists_bound_of_ne_top (r := chargeStat fun T' p' => -(f T' p'))
      (fun _ _ => ENNReal.ofReal_ne_top)
  have hbound : ∀ w : G.Derivation R,
      ENNReal.ofReal |derivStat f w| ≤ (C + D) * (nodeCount w : ℝ≥0∞) := by
    intro w
    refine (ofReal_abs_derivStat_le f w).trans ?_
    rw [add_mul]
    exact add_le_add (ProgenyMoments.derivAccum_le_mul_nodeCount hC w)
      (ProgenyMoments.derivAccum_le_mul_nodeCount hD w)
  have hexp := ProgenyMoments.expect_pow_ne_top_of_le_mul_nodeCount L hsub hz hmgf
    (ENNReal.add_ne_top.mpr ⟨hCtop, hDtop⟩) (fun w => ENNReal.ofReal |derivStat f w|) hbound k
  refine (PMF.integrable_toReal (derivPMF L hsub R)
    (fun w => ENNReal.ofReal |derivStat f w| ^ k) hexp).mono'
    Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg _)]

end AllMoments

/-- **The mean of a statistic at an arbitrary subcritical assignment.** For a
nonnegative, row-normalized assignment of spectral radius below one and a real
statistic, the expected total of the statistic over a random derivation is the
mean vector of the assignment — every side condition discharged from
subcriticality alone. -/
theorem integral_derivStat_eq_meanVector_of_assign (Pr : ∀ R : V, G.Production R → ℝ)
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1)
    (f : ∀ T : V, G.Production T → ℝ) (R : V) :
    ∫ w, derivStat f w ∂(derivPMF (ResidualLedger.lawOf G Pr)
        (ScoreRay.isSubcritical_lawOf hP0 hnorm hsubc) R).toMeasure
      = G.meanVector Pr f R := by
  obtain ⟨z, hz, hmgf⟩ :=
    TiltSupersolution.exists_mgf_ne_top_gt_one_assign Pr hP0 hnorm hsubc
  have hsub : IsSubcritical (ResidualLedger.lawOf G Pr) :=
    ScoreRay.isSubcritical_lawOf hP0 hnorm hsubc
  have hEP : prodProb (ResidualLedger.lawOf G Pr) = Pr :=
    funext fun T => funext fun q => ScoreRay.prodProb_lawOf hP0 hnorm q
  have hp : ∀ T, firstMoment (ResidualLedger.lawOf G Pr) (chargeStat f) T ≠ ⊤ := fun T =>
    firstMoment_ne_top_of_forall_ne_top _ hsub hz hmgf (fun _ _ => ENNReal.ofReal_ne_top) T
  have hn : ∀ T,
      firstMoment (ResidualLedger.lawOf G Pr) (chargeStat fun T' p' => -(f T' p')) T ≠ ⊤ :=
    fun T =>
      firstMoment_ne_top_of_forall_ne_top _ hsub hz hmgf (fun _ _ => ENNReal.ofReal_ne_top) T
  have hsum : ∀ i j, Summable fun k =>
      (G.meanMatrix (prodProb (ResidualLedger.lawOf G Pr)) ^ k) i j := by
    rw [ScoreRay.meanMatrix_prodProb_lawOf hP0 hnorm]
    exact Matrix.summable_pow_apply_of_spectralRadius_lt_one hsubc
  rw [integral_derivStat_eq_statMean _ hsub f hp hn R,
    congrFun (statMean_eq_meanVector _ f hp hn hsub hsum) R, hEP]

/-- **Every moment of the total of a statistic is finite at an arbitrary
subcritical assignment** — no exponential-moment hypothesis is carried: one is
produced by subcriticality. -/
theorem integrable_pow_derivStat_of_assign (Pr : ∀ R : V, G.Production R → ℝ)
    (hP0 : ∀ (R : V) (p : G.Production R), 0 ≤ Pr R p)
    (hnorm : ∀ R : V, ∑ p : G.Production R, Pr R p = 1)
    (hsubc : spectralRadius ℂ ((G.meanMatrix Pr).map Complex.ofReal) < 1)
    (f : ∀ T : V, G.Production T → ℝ) (k : ℕ) (R : V) :
    Integrable (fun w => derivStat f w ^ k)
      (derivPMF (ResidualLedger.lawOf G Pr)
        (ScoreRay.isSubcritical_lawOf hP0 hnorm hsubc) R).toMeasure := by
  obtain ⟨z, hz, hmgf⟩ :=
    TiltSupersolution.exists_mgf_ne_top_gt_one_assign Pr hP0 hnorm hsubc
  exact integrable_pow_derivStat _ (ScoreRay.isSubcritical_lawOf hP0 hnorm hsubc) hz hmgf f k R

end Statistic

end DerivationLaw

/-! ### The round trip of a nonnegative statistic through `ℝ≥0∞` -/

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The real reward of a nonnegative statistic is the statistic itself. -/
lemma statReal_chargeStat {g : G.ProdFun} (hg : ∀ (T : V) (p : G.Production T), 0 ≤ g T p) :
    DerivationLaw.statReal (DerivationLaw.chargeStat g) = g :=
  funext fun T => funext fun p => ENNReal.toReal_ofReal (hg T p)

end Skeleton

end PricedGrammars
