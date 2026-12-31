/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.Moments.Covariance

/-!
# Production counts and the moments of accumulated rewards

This file puts the production count of a derivation inside the second-moment
calculus of accumulated rewards, and identifies the derivation law's expectations of
accumulated rewards, of their products and of their squares with the first,
cross and second moments. The law on derivations is the derivation law
`derivPMF L hsub R` of a subcritical offspring law `L`, rooted at `R`.

## Main results

* `AccumulatedRewardMoments.derivTotalStat_eq_derivAccum` — on every complete derivation, the
  generation-indexed total reward (`DerivationLaw.derivTotalStat` of
  `PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment`) equals the structural
  accumulated reward
  (`DerivationLaw.derivAccum` of `PricedGrammars.DerivationLaw.Moments.Variance`), for
  every
  `ℝ≥0∞`-valued reward; no
  law is involved.
* `AccumulatedRewardMoments.derivProductionCount_eq_derivAccum` — the production count of a
  production is the accumulated single-production indicator (`DerivationLaw.productionIndicator` of
  `PricedGrammars.DerivationLaw.BranchingProcess.Corpus`).
* `AccumulatedRewardMoments.expect_derivAccum`, `AccumulatedRewardMoments.expect_derivAccum_mul` —
  under `IsSubcritical L`, the derivation law's expectation of an accumulated reward is
  its first moment (`DerivationLaw.firstMoment` of
  `PricedGrammars.DerivationLaw.Moments.Variance`), and of a product
  of two is their cross moment (`DerivationLaw.crossMoment` of
  `PricedGrammars.DerivationLaw.Moments.Covariance`).
* `Skeleton.ChargeStatistic.expect_sq_derivAccum` — under
  `IsSubcritical L`, the derivation law's expectation of the square of an accumulated
  `ℝ≥0∞` reward is its second moment (`DerivationLaw.secondMoment` of
  `PricedGrammars.DerivationLaw.Moments.Variance`), the second-order twin of
  `AccumulatedRewardMoments.expect_derivAccum`.

## Modeling decisions

* The law on derivations is the derivation law `derivPMF L hsub R` of a subcritical
  offspring law `L`; nothing in this file constructs or alters `L`.
* Rewards, counts and moments are `ℝ≥0∞`-valued, so every expectation identity
  holds without integrability hypotheses (both sides may be `⊤`).
* The moment identities are definitional unfoldings of the moments as sums over
  complete derivations weighted by the derivation law (`derivPMF_apply`).

## Scope

* Only `ℝ≥0∞`-valued rewards are treated; signed rewards, centred counts and
  covariances are not formed in this file.
* The results are exact identities; no finiteness of any moment and no limit
  theorem is proved here.

## Tags

production frequency, accumulated reward, second moment, skeleton
-/

@[expose] public section

open scoped ENNReal Matrix
open PricedGrammars MeasureTheory ProbabilityTheory
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace AccumulatedRewardMoments

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Production counts as accumulated rewards

`derivProductionCount` is a generation-indexed sum and `derivAccum` a structural
one; they agree for every reward, which puts the count inside the
second-moment machinery exactly as `derivVisits_eq_derivAccum` put the visit
count there. -/

omit [DecidableEq V] in
/-- **The generation sum and the structural sum agree.** -/
theorem derivTotalStat_eq_derivAccum (r : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (w : G.Derivation R) : derivTotalStat r w = derivAccum r w := by
  induction w with
  | @node R' p ch ih =>
      rw [derivTotalStat, tsum_eq_zero_add' ENNReal.summable]
      have hsucc : ∀ k : ℕ, nodeStat r (.node p ch : G.Derivation R') (k + 1)
          = ∑ c : Σ U : V, Fin (G.mult R' p U), nodeStat r (ch c.1 c.2) k :=
        fun k => rfl
      rw [tsum_congr hsucc, tsum_finsetSum]
      have hnode : derivAccum r (.node p ch : G.Derivation R')
          = r R' p + ∑ c : Σ U : V, Fin (G.mult R' p U), derivAccum r (ch c.1 c.2) := rfl
      have h0 : nodeStat r (.node p ch : G.Derivation R') 0 = r R' p := rfl
      rw [hnode, h0]
      exact congrArg _ (Finset.sum_congr rfl fun c _ => by
        rw [← derivTotalStat]; exact ih c.1 c.2)

/-- **The production count is the accumulated single-production indicator.** -/
theorem derivProductionCount_eq_derivAccum {T : V} (p : G.Production T) {R : V}
    (w : G.Derivation R) :
    derivProductionCount G p w = derivAccum (productionIndicator G p) w :=
  derivTotalStat_eq_derivAccum _ w

variable (L : ProperLaw G) (hsub : IsSubcritical L)

variable {L hsub}

/-! ### Expectations of accumulated rewards and of their products -/

section Cov

variable (hV2 : ∀ S T : V, PMF.expect (derivPMF L hsub S) (fun w => derivVisits G w T ^ 2) ≠ ⊤)

/-- The expected product of two accumulated rewards **is** the cross moment. Here the offspring law
is subcritical, and the expectation is taken under its derivation law. -/
theorem expect_derivAccum_mul (r r' : ∀ T : V, G.Production T → ℝ≥0∞) (S : V) :
    PMF.expect (derivPMF L hsub S) (fun w => derivAccum r w * derivAccum r' w)
      = crossMoment L r r' S := by
  rw [PMF.expect_def, crossMoment]
  exact tsum_congr fun w => by rw [derivPMF_apply]

/-- The expected accumulated reward **is** the first moment. Here the offspring law is subcritical,
and the expectation is taken under its derivation law. -/
theorem expect_derivAccum (r : ∀ T : V, G.Production T → ℝ≥0∞) (S : V) :
    PMF.expect (derivPMF L hsub S) (fun w => derivAccum r w) = firstMoment L r S := by
  rw [PMF.expect_def, firstMoment]
  exact tsum_congr fun w => by rw [derivPMF_apply]

end Cov

end AccumulatedRewardMoments

/-! ### The second moment of an accumulated reward -/

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

variable [DecidableEq V]

/-- The second moment of an accumulated reward is the derivation law's expectation of its square.
Here `L` is subcritical. -/
lemma ChargeStatistic.expect_sq_derivAccum (L : DerivationLaw.ProperLaw G)
    (hsub : DerivationLaw.IsSubcritical L) (r : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    PMF.expect (DerivationLaw.derivPMF L hsub R)
        (fun w => DerivationLaw.derivAccum r w ^ 2)
      = DerivationLaw.secondMoment L r R := by
  rw [DerivationLaw.secondMoment, PMF.expect_def]
  exact tsum_congr fun w => by rw [DerivationLaw.derivPMF_apply]

end Skeleton

end PricedGrammars
