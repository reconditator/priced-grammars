/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# An exponential moment of the visit counts

Under the derivation law of proper subcritical rows on a grammar, the number of
visits of a derivation to a rule has an exponential moment.

## Main results

* `Skeleton.exists_integrable_exp_derivVisits` — for every start `s` and rule `S` there is
  `t₀ > 0` with `exp(t₀·visits(S))` integrable.

## Modeling decisions

* `visits(S)` is `derivVisits G τ S`, the number of nodes of `τ` at `S`, read in `ℝ` through
  `toReal`.

## Scope

* Existence of some `t₀ > 0` only; no value or bound for `t₀` is given.

## Tags

visit count, exponential moment, derivation law
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open MeasureTheory ProbabilityTheory PricedGrammars.DerivationLaw in
open scoped ENNReal in
/-- **The visit count has an exponential moment.** Under the derivation law of proper subcritical
rows on a grammar, `exp(t₀·visits(S))` is integrable for some `t₀ > 0`. -/
theorem exists_integrable_exp_derivVisits {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s S : V) : ∃ t0, (0 : ℝ) < t0 ∧
    MeasureTheory.Integrable (fun t ↦ Real.exp (t0 *
    (PricedGrammars.DerivationLaw.derivVisits G t S).toReal)) (G.derivationMeasure Q hQ s)
        :=
    by
  obtain ⟨t0, ht0, hfin⟩ := G.exists_pos_lintegral_exp_nodeCount_ne_top Q hQ hsub
  refine ⟨t0, ht0, ?_⟩
  have hn : Integrable (fun t : G.Derivation s => Real.exp (t0 * (nodeCount t : ℝ)))
      (G.derivationMeasure Q hQ s) :=
    (lintegral_ofReal_ne_top_iff_integrable Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp (hfin s)
  refine hn.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht0.le)
  have h := ProgenyMoments.derivVisits_le_nodeCount (S := S) t
  have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
  rwa [ENNReal.toReal_natCast] at this

end PricedGrammars.Skeleton
