/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Moments.Variance
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments

/-!
# Finite first moments of additive rewards from an exponential progeny moment

The moment layer of an additive reward is stated against an arbitrary `[0,∞]`-valued reward
and carries finiteness of the first moments as a hypothesis. This module derives that
finiteness for every finite-valued reward from one hypothesis — a finite exponential moment of
the total progeny at some `z > 1`, at every rule.

## Main results

* `firstMoment_ne_top_of_forall_ne_top` — for a subcritical offspring law `L`, `1 < z` and
  `mgf L z T ≠ ⊤` at every rule `T`, the expected accumulated reward `firstMoment L r R` is
  finite at every root `R`, for every reward `r` with finite values.

## Modeling decisions

* `L` is an arbitrary offspring law with `IsSubcritical L`, so that the derivation law `derivPMF`
  exists. Nothing here asks where `L` comes from.
* Rewards and moments are `ℝ≥0∞`-valued; the first moment is the expected accumulated reward
  along a complete derivation.
* The single analytic input is `1 < z` with `mgf L (ENNReal.ofReal z) T ≠ ⊤` at every rule.
  It is supplied, for instance, by `TiltSupersolution.exists_mgf_ne_top_gt_one_assign` (the
  law of a nonnegative assignment normalised at every rule with mean-matrix spectral
  radius below one) and by `Skeleton.exists_mgf_rowsLaw_ne_top` (a proper subcritical
  law).

## Scope

* The exponential-moment hypothesis is carried, not derived, in this module; the pointers
  above derive it in their own settings.
* Only the first moment's finiteness is derived; no second moment, variance identity, bound or
  asymptotic is stated in this module.

## Tags

branching process, derivation size, additive reward, moment generating function
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace PricedGrammars.DerivationLaw

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ProgenyMoments

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

section FiniteMoment

variable (L : ProperLaw G) (hsub : IsSubcritical L) {z : ℝ} (hz : 1 < z)
  (hmgf : ∀ T : V, mgf L (ENNReal.ofReal z) T ≠ ⊤)

include hsub hz hmgf in
/-- The expected accumulated reward is finite, for every finite-valued reward. Here `L` is
subcritical and, for some `z > 1`, the generating function of the size at `z` is finite from every
rule. -/
theorem firstMoment_ne_top_of_forall_ne_top {r : ∀ T : V, G.Production T → ℝ≥0∞}
    (hr : ∀ T p, r T p ≠ ⊤) (R : V) : firstMoment L r R ≠ ⊤ := by
  have h := expect_pow_derivAccum_ne_top L hsub hz hmgf hr 1 R
  simp only [pow_one] at h
  rwa [AccumulatedRewardMoments.expect_derivAccum (L := L) r R] at h

end FiniteMoment

end PricedGrammars.DerivationLaw
