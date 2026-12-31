/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.HarrisBackbone
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Estimation.FinishedRecords
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The law given finishing at a supercritical irreducible law: the subcritical dual rows

Let `G` be a skeleton and `Q` a proper law on it, with finishing probabilities `q =
Skeleton.extinctionVector Q` (`q_R` is the probability that a derivation from `R` finishes). The
library reads the law of a derivation given that it finishes through the extinction-dual rows
`Skeleton.extinctionDualRows Q`, `Q_fin(p|R) = Q(p|R) Π_S q_S ^ c_p(S) / q_R`, with `c_p(S)` the
number of references of `p` to `S`. This module reads Harris's theorem on the multitype dual
(`MonotonePolySystem.spectralRadius_jacobian_extinctionProb_lt_one`) on the grammar: when the
skeleton is productive, `Q` is strictly positive, its mean matrix `M_Q` is irreducible and
supercritical (`ρ(M_Q) > 1`), the law given finishing is subcritical on the same skeleton, so it is
a proper, strictly positive, subcritical law; at every positive charge it is the pricing output of
exactly one share vector; and its derivation law is the law of `Q` given finishing.

## Main results

* `Skeleton.meanMatrix_extinctionDualRows` — **the multitype dual read on the grammar**: for
  nonnegative rows `Q`, `M_{Q_fin} = D_q⁻¹ 𝔉_Q′(q) D_q` (`Matrix.diagConj`), `𝔉_Q` the
  offspring system `Skeleton.offspringSystem` and `𝔉_Q′` its Jacobian
  (`MonotonePolySystem.jacobian`). No other hypothesis.
* `Skeleton.spectralRadius_meanMatrix_extinctionDualRows` — when `q > 0` at every rule,
  `ρ(M_{Q_fin}) = ρ(𝔉_Q′(q))`.
* `Skeleton.extinctionProb_offspringSystem` — on a skeleton, at a proper law, the
  extinction vector of `𝔉_Q` (`MonotonePolySystem.extinctionProb`) is `q`.
* `Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one` — at a proper law, at a rule with
  `q_R = 1` the rows of `Q_fin` are those of `Q`.
* `Skeleton.extinctionVector_lt_one_of_isIrreducible` — on a productive skeleton,
  at a proper, strictly positive law with irreducible `M_Q` and `ρ(M_Q) > 1`, `q_R < 1` at every
  rule.
* `Skeleton.isSubcriticalLaw_extinctionDualRows` — **the law given finishing is subcritical**:
  under the same hypotheses, `ρ(M_{Q_fin}) < 1`.
* `Skeleton.existsUnique_chart_eq_extinctionDualRows` — under the same hypotheses, at every
  positive charge `γ`, `Q_fin` is the chart image `G.chart γ m` of exactly one share vector `m`.
* `Skeleton.derivationMeasure_extinctionDualRows` — under the same hypotheses, at every start
  `s`, the derivation law of `Q_fin` (`Skeleton.derivationMeasure`) is the law `τ ↦ Q(τ) / q_s`
  of the derivations from `s` given that they finish (the subcriticality hypothesis of
  `Skeleton.finished_records` discharged).

## Modeling decisions

* **The law is read, not formed.** `Q` is the caller's law; `Q_fin` is the library's reading of
  the law of a derivation given that it finishes (`Skeleton.prob_extinctionDualRows`:
  `Q_fin(τ) = Q(τ) / q_s` for every finite derivation `τ` from `s`). Nothing here forms, edits
  or installs a law; the share vector of the last result is the chart's preimage of `Q_fin`.
* **The polynomial system.** `𝔉_Q = Skeleton.offspringSystem Q` has one monomial per production,
  the coefficient `Q(p|R)` and the exponents `c_p(S)`; its mean matrix is `M_Q` definitionally,
  and on a skeleton its real evaluation is the generating map
  `Skeleton.generatingMap Q` whose iterates from `0` define `q`. The identity
  `M_{Q_fin} = D_q⁻¹ 𝔉_Q′(q) D_q` is entrywise
  `Σ_p Q(p|R) Π_T q_T ^ c_p(T) c_p(S) / q_R = (q_S / q_R) ∂_S 𝔉_{Q,R}(q)`.
* **Supercriticality** is `1 < (G.meanMatrix Q).realRadius` (`Matrix.realRadius`), the form of
  the finishing criterion `Skeleton.forall_extinctionVector_eq_one_iff`; subcriticality of
  `Q_fin` is `Skeleton.IsSubcriticalLaw` (`ρ < 1` over `ℂ`).
* **Irreducibility** is Mathlib's `Matrix.IsIrreducible` of `M_Q` on all of `V`: every rule
  reaches every rule. With strict positivity it spreads `q_R < 1` from one rule to all, and
  productivity gives `q_R > 0` (`Skeleton.extinctionVector_pos_of_productive`); these are the
  two hypotheses `0 < q < 𝟙` of Harris's theorem.

## Scope

* This is a bridge: it reads the shipped grammar objects (`Skeleton.extinctionVector`,
  `Skeleton.extinctionDualRows`, `Skeleton.meanMatrix`, `Skeleton.chart`) and applies Harris's
  theorem for monotone polynomial systems to the law's offspring system.
* **Irreducible laws only.** A reducible supercritical law is not covered: there `Q_fin` may keep
  a critical component on which finishing is certain, and is then not subcritical (the shipped
  criterion `Skeleton.isSubcriticalLaw_precondition_extinctionDualRows_iff` reads that case on
  the conditioned skeleton). No statement is made here for it.
* Strict positivity of `Q` and productivity of `G` are assumed; a law with zeros is not read on
  its support here.
* Of critical and subcritical laws only one thing is stated: at a rule with `q_R = 1` the row of
  `Q_fin` is that of `Q` (`Skeleton.extinctionDualRows_eq_of_extinctionVector_eq_one`).
* No limit law of the derivations given finishing is stated, and no bound on `ρ(M_{Q_fin})` beyond
  `< 1`.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §I.12 and §V.

## Tags

supercritical branching, conditioning on extinction, Harris dual, finishing probability, chart
-/

@[expose] public section

open Finset

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- On a skeleton, the generating map of nonnegative rows `Q` is the real
evaluation of the offspring system `𝔉_Q`. -/
theorem generatingMap_eq_evalReal_offspringSystem (Q : G.ProdFun)
    (hQ : ∀ R p, 0 ≤ Q R p) : G.generatingMap Q = (G.offspringSystem Q hQ).evalReal := by
  funext s R
  rw [generatingMap_apply _ _ _]
  rfl

/-- **The finishing probabilities are the extinction vector of `𝔉_Q`**: at a proper
law `Q`, `MonotonePolySystem.extinctionProb (offspringSystem Q) = q`. -/
theorem extinctionProb_offspringSystem {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    (G.offspringSystem Q hQ.1).extinctionProb = G.extinctionVector Q := by
  set F := G.offspringSystem Q hQ.1
  funext R
  have hfin := F.leastSolution_ne_top (isProbabilistic_offspringSystem hQ) R
  have hmono : Monotone fun n => F.evalReal^[n] 0 R := fun a b hab => by
    have h := F.monotone_iterate hab R
    rw [F.iterate_eq_ofReal, F.iterate_eq_ofReal] at h
    exact (ENNReal.ofReal_le_ofReal_iff (F.iterate_evalReal_nonneg b R)).1 h
  have hlub := isLUB_of_tendsto_atTop hmono (F.tendsto_iterate_evalReal hfin)
  rw [extinctionVector_apply, generatingMap_eq_evalReal_offspringSystem Q hQ.1]
  exact hlub.ciSup_eq.symm

/-- At a rule that finishes with probability one the row conditioned on finishing is the row of the
law. Here the law is proper. -/
theorem extinctionDualRows_eq_of_extinctionVector_eq_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hR : G.extinctionVector Q R = 1)
    (p : G.Production R) : G.extinctionDualRows Q R p = Q R p := by
  have hle : ∀ p ∈ Finset.univ, G.extinctionDualRows Q R p ≤ Q R p := fun p _ => by
    rw [extinctionDualRows_apply, hR, div_one]
    refine mul_le_of_le_one_right (hQ.1 R p) (Finset.prod_le_one
      (fun S _ => pow_nonneg (extinctionVector_nonneg_of_isProperLaw hQ S) _) fun S _ =>
        pow_le_one₀ (extinctionVector_nonneg_of_isProperLaw hQ S) ?_)
    rw [← extinctionProb_offspringSystem hQ]
    exact (G.offspringSystem Q hQ.1).extinctionProb_le_one (isProbabilistic_offspringSystem hQ) S
  exact (Finset.sum_eq_sum_iff_of_le hle).1 ((sum_extinctionDualRows hQ
    (hR ▸ one_pos)).trans (hQ.2 R).symm) p (Finset.mem_univ p)

variable [DecidableEq V]

/-- **The multitype dual read on the grammar**: for nonnegative rows `Q`, the mean matrix of the
rows given finishing is `M_{Q_fin} = D_q⁻¹ 𝔉_Q′(q) D_q`, `q` the finishing probabilities and `𝔉_Q′`
the Jacobian of the offspring system. -/
theorem meanMatrix_extinctionDualRows (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p) :
    G.meanMatrix (G.extinctionDualRows Q) =
      ((G.offspringSystem Q hQ).jacobian (G.extinctionVector Q)).diagConj
        (G.extinctionVector Q) := by
  ext R S
  rw [Matrix.diagConj_apply, MonotonePolySystem.jacobian_apply, meanMatrix_apply, sum_mul,
    sum_div]
  refine sum_congr rfl fun p _ => ?_
  change Q R p * (∏ T, G.extinctionVector Q T ^ G.mult R p T) / G.extinctionVector Q R *
      (G.mult R p S : ℝ) = Q R p * ((G.mult R p S : ℝ) * (G.extinctionVector Q S ^
        (G.mult R p S - 1) * ∏ T ∈ univ.erase S, G.extinctionVector Q T ^ G.mult R p T)) *
      G.extinctionVector Q S / G.extinctionVector Q R
  rcases Nat.eq_zero_or_pos (G.mult R p S) with h0 | h0
  · simp [h0]
  · rw [← mul_prod_erase univ (fun T => G.extinctionVector Q T ^ G.mult R p T) (mem_univ S),
      ← pow_sub_one_mul h0.ne']
    ring

/-- When every finishing probability is positive, the mean matrix of the rows given finishing has
the spectral radius of `𝔉_Q′(q)`, the Jacobian of the offspring system at the finishing
probabilities `q`. Here the rows `Q` are nonnegative. -/
theorem spectralRadius_meanMatrix_extinctionDualRows (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (hq : ∀ R, 0 < G.extinctionVector Q R) :
    spectralRadius ℂ ((G.meanMatrix (G.extinctionDualRows Q)).map Complex.ofReal) =
      spectralRadius ℂ (((G.offspringSystem Q hQ).jacobian (G.extinctionVector Q)).map
        Complex.ofReal) := by
  rw [meanMatrix_extinctionDualRows Q hQ, Matrix.spectralRadius_diagConj _ hq]

/-- **An irreducible supercritical law fails to finish from every rule**: on a productive
skeleton, at a proper, strictly positive law with irreducible mean matrix of
spectral radius above one, `q_R < 1` at every rule. -/
theorem extinctionVector_lt_one_of_isIrreducible (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q).IsIrreducible) (hsup : 1 < (G.meanMatrix Q).realRadius) (R : V) :
    G.extinctionVector Q R < 1 := by
  by_contra h
  have hR : G.extinctionVector Q R = 1 :=
    le_antisymm (extinctionVector_mem_Icc hQ R).2 (not_lt.1 h)
  have hreach : ∀ S, G.Reach R S := fun S => by
    obtain ⟨k, hk⟩ := hirr.exists_pow_pos R S
    rcases k with _ | k
    · by_cases hRS : R = S
      · exact hRS ▸ CountFlow.UsedReaches.refl
      · simp [Matrix.one_apply_ne hRS] at hk
    · have hc := Condensation.reach_of_pow_pos G hQ.1
        (fun i j => (G.offspringSystem Q hQ.1).meanMatrix_nonneg i j) (fun _ _ => le_rfl) k R S hk
      clear hk
      induction hc with
      | single h =>
        obtain ⟨p, hp⟩ := h
        exact G.reach_of_reach_of_mult_ne_zero CountFlow.UsedReaches.refl p hp
      | tail _ h ih =>
        obtain ⟨p, hp⟩ := h
        exact G.reach_of_reach_of_mult_ne_zero ih p hp
  have hall : ∀ S, G.extinctionVector Q S = 1 := fun S =>
    extinctionVector_eq_one_of_reach hQ hpos (hreach S) hR
  exact absurd ((forall_extinctionVector_eq_one_iff hG hQ hpos).1 hall) (not_le.2 hsup)

/-- **The law of a supercritical irreducible grammar given that its derivations finish is
subcritical**: on a productive skeleton, at a proper, strictly positive law `Q`
with irreducible mean matrix of spectral radius above one, `ρ(M_{Q_fin}) < 1`. By Harris's
theorem on the dual of the offspring system. -/
theorem isSubcriticalLaw_extinctionDualRows (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q).IsIrreducible) (hsup : 1 < (G.meanMatrix Q).realRadius) :
    G.IsSubcriticalLaw (G.extinctionDualRows Q) := by
  have hq0 := extinctionVector_pos_of_productive hG hQ hpos
  have hq1 := extinctionVector_lt_one_of_isIrreducible hG hQ hpos hirr hsup
  have hq := extinctionProb_offspringSystem hQ
  have hρ : 1 < spectralRadius ℂ ((G.offspringSystem Q hQ.1).meanMatrix.map Complex.ofReal) :=
    lt_of_not_ge fun hle => absurd ((Matrix.realRadius_le_one_iff _).2 hle) (not_le.2 hsup)
  unfold IsSubcriticalLaw
  rw [spectralRadius_meanMatrix_extinctionDualRows Q hQ.1 hq0, ← hq]
  exact (G.offspringSystem Q hQ.1).spectralRadius_jacobian_extinctionProb_lt_one
    (isProbabilistic_offspringSystem hQ) hirr (hq ▸ hq0) (hq ▸ hq1) hρ

/-- **The finished derivations of a supercritical irreducible law are a point of the chart**: on a
productive skeleton, at a proper, strictly positive law with irreducible mean matrix of spectral
radius above one, and at every positive charge `γ`, the law given finishing is the pricing output of
exactly one share vector. -/
theorem existsUnique_chart_eq_extinctionDualRows (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q).IsIrreducible) (hsup : 1 < (G.meanMatrix Q).realRadius)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃! m, G.IsShareVector m ∧ G.chart γ m = G.extinctionDualRows Q :=
  existsUnique_chart_eq_of_isSubcriticalLaw hG (isProperLaw_extinctionDualRows hG hQ hpos)
    (isPositiveLaw_extinctionDualRows hG hQ hpos)
    (isSubcriticalLaw_extinctionDualRows hG hQ hpos hirr hsup) hγ

/-- **The derivation law of `Q_fin` is the law of `Q` given finishing**: on a productive skeleton,
at a proper, strictly positive law `Q` with irreducible mean matrix of spectral radius above one,
and at every start `s`, the derivation law of the rows `Q_fin` given finishing is `τ ↦ Q(τ) / q_s`
on the derivations from `s`, `q_s` the probability that a derivation from `s` finishes. -/
theorem derivationMeasure_extinctionDualRows (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q).IsIrreducible) (hsup : 1 < (G.meanMatrix Q).realRadius) (s : V) :
    G.derivationMeasure (G.extinctionDualRows Q) (isProperLaw_extinctionDualRows hG hQ hpos)
        s =
      MeasureTheory.Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • MeasureTheory.Measure.dirac τ :=
  (finished_records hG hQ hpos).2.2.2.2
    (isSubcriticalLaw_extinctionDualRows hG hQ hpos hirr hsup) _

end PricedGrammars.Skeleton
