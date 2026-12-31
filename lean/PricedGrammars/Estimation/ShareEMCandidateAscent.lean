/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds

/-!
# The quantitative ascent of the fit toward any candidate share vector

At an admissible grammar, on either arm, with a fed share vector `m` and the posterior expected
counts `N_m` of its law, this module reads the ascent inequality for an arbitrary candidate row
assignment (`Skeleton.sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos`, in
`PricedGrammars.Estimation.ShareEMFit`) on the priced skeleton at the re-priced outputs of share
vectors: a gated closed candidate `m'` whose output is positive wherever `N_m` is satisfies
`Σ_p N_m(p)·(ln P_{m'}(p|R) − ln P_m(p|R)) ≤ ln L(m') − ln L(m)`.

## Main results

* `Skeleton.arm_repricedOutput_pos_of_expectedCountsUnder_pos` — at an admissible grammar,
  on either arm, at a fed share vector `m`: a production counted by the posterior mixture of the
  law at `m` has positive re-priced output at `m`.
* `Skeleton.sum_mul_log_sub_le_log_arm_emLikelihood_sub` — at an admissible grammar, on
  either arm, for a fed `m` and a gated closed share vector `m'` of the priced skeleton whose
  re-priced output is positive wherever the posterior counts `N_m` are: both fits are positive and
  the inequality above holds.

## Modeling decisions

* **Candidates are read through their laws.** On the priced skeleton the candidates are the
  re-priced outputs of gated closed share vectors, which are proper and subcritical
  (`Skeleton.exists_rowsMeasure_repricedOutput_eq_derivationMeasure`). Nothing here forms or
  edits a row: the output is whatever the pricing of the candidate share vector prints.
* **Positivity on the counted productions is the only link between the candidate and the data.**
  A candidate vanishing at a counted production has `Σ N(p)·ln Q'(p) = −∞`; here such a
  candidate is excluded by hypothesis, so every logarithm is of a positive number where it is
  weighted by a positive count.
* **The two arms** are read through the cond forms that the fit and the law at a share vector
  unfold to (`cutEmLikelihood` / `emLikelihood`, `cutRepricedMeasure` / `repricedMeasure`).

## Scope

The inequality is one-sided: no equality case is characterised and no rate is given. Candidates
vanishing on a counted production are not covered. Every observation must have positive mass under
the current law.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

variable {γ : G.ProdFun}

/-- **A production counted at a fed share vector has positive re-priced output there**: at an
admissible grammar, on either arm, a production with positive expected count under the posterior
mixture of the law at a fed share vector `m` has positive re-priced output at `m`. -/
theorem arm_repricedOutput_pos_of_expectedCountsUnder_pos (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) {T : V} {p : G.Production T}
    (h : 0 < G.expectedCountsUnder
      (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) T p) :
    0 < (G.cutIf cut).repricedOutput γ m T p := by
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  have h' : 0 < G.expectedCountsUnder
      (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) T p := by
    cases cut <;> exact h
  rw [hP] at h'
  exact pos_of_expectedCountsUnder_posteriorMix_pos hQ hsub d h'

/-- **The ascent toward a candidate share vector, on the priced skeleton**: at an admissible
grammar, on either arm, for a fed share vector `m` with posterior counts `N_m` and a gated closed
share vector `m'` of the priced skeleton whose re-priced output is positive wherever `N_m` is, the
fits `L(m)` and `L(m')` are positive and
`Σ_p N_m(p)·(ln P_{m'}(p|R) − ln P_m(p|R)) ≤ ln L(m') − ln L(m)`, with `P_m` the re-priced output at
`m` and the sum over the productions of all rules. -/
theorem sum_mul_log_sub_le_log_arm_emLikelihood_sub (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (d : G.ObservationData s) {m m' : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hm' : (G.cutIf cut).IsGatedClosedShare m')
    (hpos' : ∀ T (p : G.Production T), 0 < G.expectedCountsUnder
        (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) T p →
      0 < (G.cutIf cut).repricedOutput γ m' T p) :
    0 < cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ∧
      0 < cond cut (G.cutEmLikelihood γ d m') (G.emLikelihood γ d m') ∧
      ∑ T, ∑ p : G.Production T, G.expectedCountsUnder
          (d.posteriorMix (cond cut (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) T p *
          (Real.log ((G.cutIf cut).repricedOutput γ m' T p) -
            Real.log ((G.cutIf cut).repricedOutput γ m T p)) ≤
        Real.log (cond cut (G.cutEmLikelihood γ d m') (G.emLikelihood γ d m')) -
          Real.log (cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m)) := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  obtain ⟨hQ', hsub', -, hP'⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hm'
  have hobs' : ∀ i, 0 < G.derivationMeasure _ hQ s (d.obs i).carrier := fun i => by
    rw [← hP]; exact hobs i
  have hpos'' : ∀ T (p : G.Production T), 0 < G.expectedCountsUnder
      (d.posteriorMix (G.derivationMeasure _ hQ s)) T p →
      0 < (G.cutIf cut).repricedOutput γ m' T p := fun T p h => by
    rw [← hP] at h
    exact hpos' T p (by cases cut <;> exact h)
  have := isProbabilityMeasure_derivationMeasure hQ hsub s
  have := isProbabilityMeasure_derivationMeasure hQ' hsub' s
  have key : 0 < d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) ∧
      0 < d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m') s) ∧
      ∑ T, ∑ p : G.Production T, G.expectedCountsUnder
          (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) T p *
          (Real.log ((G.cutIf cut).repricedOutput γ m' T p) -
            Real.log ((G.cutIf cut).repricedOutput γ m T p)) ≤
        Real.log (d.observationLikelihood
            (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m') s)) -
          Real.log (d.observationLikelihood
            (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) := by
    rw [hP, hP']
    exact ⟨observationLikelihood_pos d hobs',
      observationLikelihood_pos d (derivationMeasure_obs_pos_of_pos hQ hsub hQ' hsub' d hobs'
        hpos''),
      sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos hQ hsub hQ' hsub' d hobs' hpos''⟩
  cases cut <;> exact key

end Skeleton

end PricedGrammars
