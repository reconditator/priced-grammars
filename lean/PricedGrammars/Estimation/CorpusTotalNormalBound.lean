/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PricedGrammars.Classical.Probability.EsseenSmoothing
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Estimation.CorpusCounts
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.EsseenSharpened
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.StatisticVarianceSystem

/-!
# The distance of a corpus total to the bell curve

A corpus of `N` independent derivations drawn from a start `s` under proper subcritical rows on a
finite skeleton carries, for every real statistic `f` of a derivation, the total `Σ_{i<N} X^f(τ_i)`.
Centred at `N·φ^f(s)` and divided by `σ(s)·√N`, the total is within
`21/4·𝔼|X^f − φ^f(s)|³ / (σ(s)³·√N)` of the standard normal law in Kolmogorov distance, and so
within `21/4·√(3 + κ₄(s)/σ(s)⁴)/√N`, where `κ₄` is the fourth cumulant of the statistic. The centre
`φ^f(s)` and the variance `σ²(s)` solve the linear systems of the moment theory
(`Skeleton.statistic_moment_system`), and on a skeleton `κ₄` solves the cumulant system
`(I − M)·κ₄ = b₄` (`Skeleton.one_sub_meanMatrix_mulVec_cumulantVector`), so the second bound is read
from the pricing before any draw. The first bound needs no subcriticality: it holds at proper rows
under which the derivations from every rule finish with probability one, critical ones among them,
when the third absolute central moment is finite and the variance positive.

## Main results

* `Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le` — the first bound, for a corpus of
  independent draws with the law of the derivation, at proper subcritical rows, `N ≥ 1` and a
  strictly positive variance `σ²(s)`.
* `Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le_cumulantVector` — the second bound, same
  hypotheses.
* `Skeleton.PricedGrammar.kolmogorovDist_corpusTotal_le` — the first bound at the output of a
  priced grammar on a skeleton.
* `Skeleton.IsDataSample.kolmogorovDist_sum_le` — the first bound for a corpus drawn from any law on
  the derivations from `s`, and any real function of a derivation with positive variance and a
  finite third absolute central moment.
* `Skeleton.kolmogorovDist_corpusTotal_le_of_mass_eq_one` — the first bound for a statistic at
  proper rows under which the derivations from every rule carry total mass one, under the same two
  hypotheses.
* `Skeleton.IsDataSample.kolmogorovDist_count_le`,
  `Skeleton.kolmogorovDist_rootCount_le_of_mass_eq_one` — the number of derivations of the corpus in
  a set of probability `0 < q < 1`, or, at proper rows under which the derivations from every rule
  carry total mass one, whose root applies a production of probability `0 < q < 1`, centred at `N·q`
  and divided by `√(q(1 − q))·√N`, is within `21/4/(√(q(1 − q))·√N)` of the standard normal law: no
  moment is assumed.

## Modeling decisions

* **The corpus.** A corpus is a `Skeleton.IsDataSample`: random derivations from `s` on a
  probability space, each with the law of the derivation at the rows, mutually independent.
* **The statistic.** Any real production function `f`, read on a derivation as `pathStat f` (the
  sum of `f` over the productions used); the accumulated charge and every production count are
  instances.
* **The variance hypothesis.** `σ > 0` with `σ²` the variance at `s`: the variance vanishes when
  the statistic is constant on the derivations from `s` (for instance `f = 0`), and the bounds
  then say nothing.
* **The cumulant.** `κ₄` is the moment-defined `cumulant 4`, read at `s` as
  `Skeleton.cumulantVector`; the passage from the third absolute moment to `κ₄` is the
  Cauchy–Schwarz step `𝔼|Y|³ ≤ σ·(𝔼Y⁴)^{1/2}`
  (`PricedGrammars.integral_abs_sub_pow_three_le_cumulant_four`), so the second bound is weaker
  than the first. The third absolute moment of a statistic is finite at proper subcritical rows
  (`PricedGrammars.Skeleton.integrable_abs_sub_pathStat_pow_three`).
* **Off subcriticality** the law of a derivation is `CriticalSize.derivPMFOfConsistent`, which gives
  a derivation the product of the probabilities of its productions; `Skeleton.derivationMeasure` is
  the zero measure there. That the third absolute central moment is finite is then a hypothesis.

## Scope

* Finite skeletons only; countable skeletons are not treated here.
* The second bound is stated at subcritical rows only.
* The bounds are non-asymptotic, with the constant `21/4` of the general Berry–Esseen statement
  (`ProbabilityTheory.BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_sub_le_21_div_4`); no smaller
  constant and no lower bound is claimed.

## References

* A. C. Berry, *The accuracy of the Gaussian approximation to the sum of independent variates*
  (1941); C.-G. Esseen, *On the Liapounoff limit of error in the theory of probability* (1942).

## Tags

Berry–Esseen, corpus, normal approximation, Kolmogorov distance, derivation statistic, cumulant
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The distance of a corpus total to the bell curve.** At proper subcritical rows, for a corpus
of `N ≥ 1` independent derivations from `s` with the law of the derivation and a statistic `X` of
variance `σ² > 0` at `s`: the total, centred at `N` times the mean `φ(s)` and divided by `σ·√N`, is
within `21/4·𝔼|X − φ(s)|³/(σ³·√N)` of the standard normal law in Kolmogorov distance. -/
theorem IsDataSample.kolmogorovDist_corpusTotal_le {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ (G.derivationMeasure Q hQ s)) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (G.derivationMeasure Q hQ s) =
      σ ^ 2) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.derivationMeasure Q hQ s)) /
        (σ ^ 3 * √(N : ℝ)) := by
  set μ := G.derivationMeasure Q hQ s
  set m := G.statMean Q hQ f s
  set g : G.Derivation s → ℝ := fun t => t.pathStat f with hg_def
  have hg : Measurable g := measurable_of_countable _
  have hlaw := hdata.hasLaw
  have hind : iIndepFun (fun i ω => g (τ i ω)) P := hdata.indep.comp (fun _ => g) (fun _ => hg)
  have hid : ∀ i, IdentDistrib (fun ω => g (τ i ω)) (fun ω => g (τ 0 ω)) P P := fun i =>
    (IdentDistrib.mk (hlaw i).aemeasurable (hlaw 0).aemeasurable
      ((hlaw i).map_eq.trans (hlaw 0).map_eq.symm)).comp hg
  have hcomp : ∀ φ : ℝ → ℝ, Measurable φ →
      ∫ ω, φ (g (τ 0 ω)) ∂P = ∫ t, φ (g t) ∂μ := fun φ _ =>
    (hlaw 0).integral_comp (f := fun t => φ (g t)) (measurable_of_countable _).aestronglyMeasurable
  have h3 : Integrable (fun ω => |g (τ 0 ω) - m| ^ 3) P := by
    have hI : Integrable (fun t => |g t - m| ^ 3) μ :=
      integrable_abs_sub_pathStat_pow_three hQ hsub f s m
    rw [← (hlaw 0).map_eq] at hI
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (hlaw 0).aemeasurable).1 hI
  have h1 : ∫ ω, g (τ 0 ω) ∂P = m := hcomp id measurable_id
  have h2 : ∫ ω, (g (τ 0 ω) - m) ^ 2 ∂P = σ ^ 2 := by
    rw [hcomp (fun x => (x - m) ^ 2) (by fun_prop), ← hvar,
      variance_pathStat_eq_integral_sq hQ f s]
  have := BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_sub_le_21_div_4
    (X := fun i ω => g (τ i ω)) hσ hind hid h3 h1 h2 hN
  rwa [hcomp (fun x => |x - m| ^ 3) (by fun_prop)] at this

/-- **The distance of a corpus total to the bell curve, read from the cumulants.** At proper
subcritical rows, for a corpus of `N ≥ 1` independent derivations from `s` with the law of the
derivation and a statistic of variance `σ² > 0` at `s`: the total, centred at `N` times the mean and
divided by `σ·√N`, is within `21/4·√(3 + κ₄(s)/σ⁴)/√N` of the standard normal law in Kolmogorov
distance, where `κ₄` is the fourth cumulant of the statistic (`Skeleton.cumulantVector`). -/
theorem IsDataSample.kolmogorovDist_corpusTotal_le_cumulantVector {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) (s : V) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ (G.derivationMeasure Q hQ s)) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (G.derivationMeasure Q hQ s) =
      σ ^ 2) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      21 / 4 * √(3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) / √(N : ℝ) := by
  refine (hdata.kolmogorovDist_corpusTotal_le hQ hsub f s hσ hvar hN).trans ?_
  have : IsProbabilityMeasure (G.derivationMeasure Q hQ s) := by
    rw [← (hdata.hasLaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hdata.hasLaw 0).aemeasurable
  have hX : ∀ j ≤ 4, Integrable (fun t : G.Derivation s => t.pathStat f ^ j)
      (G.derivationMeasure Q hQ s) := fun j _ => (statistic_moment_system hQ hsub f f).1 s j
  have hv : ∫ t, (t.pathStat f - ∫ t', t'.pathStat f ∂(G.derivationMeasure Q hQ s)) ^ 2
      ∂(G.derivationMeasure Q hQ s) = σ ^ 2 := by
    rw [← hvar, variance_pathStat_eq_integral_sq hQ f s]
    rfl
  have hb := integral_abs_sub_pow_three_le_cumulant_four hX hσ hv
  have hN0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have hσ3 : 0 < σ ^ 3 := by positivity
  rw [div_le_div_iff₀ (mul_pos hσ3 hN0) hN0]
  have hb' : ∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.derivationMeasure Q hQ s) ≤
      σ ^ 3 * √(3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) := hb
  calc 21 / 4 * (∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.derivationMeasure Q hQ s)) *
        √(N : ℝ) ≤ 21 / 4 * (σ ^ 3 * √(3 + G.cumulantVector Q hQ f 4 s / σ ^ 4)) * √(N : ℝ) := by
        gcongr
    _ = 21 / 4 * √(3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) * (σ ^ 3 * √(N : ℝ)) := by ring

/-- **The distance of a corpus total to the bell curve at a priced grammar**: for a corpus of
`N ≥ 1` independent derivations from `s` with the derivation law of a priced grammar and a statistic
`X` of variance `σ² > 0` at `s`, the total, centred at `N` times the mean `φ(s)` and divided by
`σ·√N`, is within `21/4·𝔼|X − φ(s)|³/(σ³·√N)` of the standard normal law in Kolmogorov distance. -/
theorem PricedGrammar.kolmogorovDist_corpusTotal_le (P : G.PricedGrammar)
    (f : G.ProdFun) (s : V) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    [IsProbabilityMeasure Pr] {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample Pr τ (P.derivationMeasure s)) {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (P.derivationMeasure s) = σ ^ 2)
    {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (Pr.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * P.statMean f s))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - P.statMean f s| ^ 3 ∂(P.derivationMeasure s)) /
        (σ ^ 3 * √(N : ℝ)) :=
  hdata.kolmogorovDist_corpusTotal_le P.output_isProperLaw (P.isSubcriticalLaw_output)
    f s hσ hvar hN

end Skeleton

end PricedGrammars

/-! ### At a law that finishes with probability one, and at any law on the derivations -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The distance of a corpus total to the bell curve, at any law on derivations.** Let `μ` be a
law on the derivations from `s`, `X` a real function of a derivation with mean `m`, variance
`σ² > 0` and a finite third absolute central moment. For a corpus of `N ≥ 1` independent
derivations with law `μ`, the total of `X`, centred at `N·m` and divided by `σ·√N`, is within
`21/4·𝔼|X − m|³/(σ³·√N)` of the standard normal law in Kolmogorov distance. -/
theorem IsDataSample.kolmogorovDist_sum_le {s : V} {μ : Measure (G.Derivation s)}
    (X : G.Derivation s → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ μ)
    {σ : ℝ} (hσ : 0 < σ) (hvar : variance X μ = σ ^ 2)
    (h3 : Integrable (fun t => |X t - ∫ t', X t' ∂μ| ^ 3) μ) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, X (τ k ω) - N * ∫ t, X t ∂μ)) (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |X t - ∫ t', X t' ∂μ| ^ 3 ∂μ) / (σ ^ 3 * √(N : ℝ)) := by
  set m := ∫ t, X t ∂μ with hm
  have hX : Measurable X := measurable_of_countable _
  have hlaw := hdata.hasLaw
  have hind : iIndepFun (fun i ω => X (τ i ω)) P := hdata.indep.comp (fun _ => X) (fun _ => hX)
  have hid : ∀ i, IdentDistrib (fun ω => X (τ i ω)) (fun ω => X (τ 0 ω)) P P := fun i =>
    (IdentDistrib.mk (hlaw i).aemeasurable (hlaw 0).aemeasurable
      ((hlaw i).map_eq.trans (hlaw 0).map_eq.symm)).comp hX
  have hcomp : ∀ φ : ℝ → ℝ, Measurable φ →
      ∫ ω, φ (X (τ 0 ω)) ∂P = ∫ t, φ (X t) ∂μ := fun φ _ =>
    (hlaw 0).integral_comp (f := fun t => φ (X t)) (measurable_of_countable _).aestronglyMeasurable
  have h3' : Integrable (fun ω => |X (τ 0 ω) - m| ^ 3) P := by
    rw [← (hlaw 0).map_eq] at h3
    exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (hlaw 0).aemeasurable).1 h3
  have h1 : ∫ ω, X (τ 0 ω) ∂P = m := hcomp id measurable_id
  have h2 : ∫ ω, (X (τ 0 ω) - m) ^ 2 ∂P = σ ^ 2 := by
    rw [hcomp (fun x => (x - m) ^ 2) (by fun_prop), ← hvar, variance_eq_integral hX.aemeasurable]
  have := BerryEsseen.kolmogorovDist_inv_sqrt_mul_sum_sub_le_21_div_4
    (X := fun i ω => X (τ i ω)) hσ hind hid h3' h1 h2 hN
  rwa [hcomp (fun x => |x - m| ^ 3) (by fun_prop)] at this

omit [DecidableEq V] in
/-- **The distance of a corpus total to the bell curve at a law that finishes with probability
one.** At proper rows under which the derivations from every rule carry total mass one (critical
rows among them), for a statistic `f` of variance `σ² > 0` at `s` with a finite third absolute
central moment, and a corpus of `N ≥ 1` independent derivations from `s` with the law of the rows:
the total, centred at `N` times the mean and divided by `σ·√N`, is within
`21/4·𝔼|X^f − 𝔼X^f|³/(σ³·√N)` of the standard normal law in Kolmogorov distance. -/
theorem kolmogorovDist_corpusTotal_le_of_mass_eq_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (f : G.ProdFun) (s : V)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f)
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure = σ ^ 2)
    (h3 : Integrable (fun t : G.Derivation s => |t.pathStat f - ∫ t', t'.pathStat f
      ∂(CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure| ^ 3)
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    {N : ℕ} (hN : N ≠ 0) :
    let μ := (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure
    kolmogorovDist (P.map fun ω => (σ * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * ∫ t, t.pathStat f ∂μ))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - ∫ t', t'.pathStat f ∂μ| ^ 3 ∂μ) / (σ ^ 3 * √(N : ℝ)) :=
  hdata.kolmogorovDist_sum_le (fun t => t.pathStat f) hσ hvar h3 hN

omit [DecidableEq V] in
/-- **The distance of a corpus count to the bell curve.** Let `μ` be a law on the derivations from
`s` and `E` a set of derivations of probability `0 < q < 1`. For a corpus of `N ≥ 1` independent
derivations with law `μ`, the number of derivations in `E`, centred at `N·q` and divided by
`√(q(1 − q))·√N`, is within `21/4/(√(q(1 − q))·√N)` of the standard normal law in Kolmogorov
distance. -/
theorem IsDataSample.kolmogorovDist_count_le {s : V} {μ : Measure (G.Derivation s)}
    (E : Set (G.Derivation s)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ μ)
    {q : ℝ} (hq : μ.real E = q) (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (√(q * (1 - q)) * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, E.indicator 1 (τ k ω) - N * q)) (gaussianReal 0 1) ≤
      21 / 4 / (√(q * (1 - q)) * √(N : ℝ)) := by
  have hμ : IsProbabilityMeasure μ := by
    rw [← (hdata.hasLaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hdata.hasLaw 0).aemeasurable
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  set X : G.Derivation s → ℝ := E.indicator 1 with hX
  have hXm : ∫ t, X t ∂μ = q := by rw [hX, integral_indicator_one hE, hq]
  have hXi : Integrable X μ := (integrable_const (1 : ℝ)).indicator hE
  have hpq : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have hval : ∀ t, X t = 0 ∨ X t = 1 := fun t => by
    by_cases ht : t ∈ E
    · exact Or.inr (by rw [hX, Set.indicator_of_mem ht, Pi.one_apply])
    · exact Or.inl (Set.indicator_of_notMem ht _)
  have hsq : ∀ t, (X t - q) ^ 2 = (1 - 2 * q) * X t + q ^ 2 := fun t => by
    rcases hval t with h | h <;> rw [h] <;> ring
  have hsqi : Integrable (fun t => (X t - q) ^ 2) μ := by
    simp_rw [hsq]
    exact (hXi.const_mul _).add (integrable_const _)
  have hsqv : ∫ t, (X t - q) ^ 2 ∂μ = q * (1 - q) := by
    simp_rw [hsq]
    rw [integral_add (hXi.const_mul _) (integrable_const _), integral_const_mul, hXm,
      integral_const, probReal_univ, one_smul]
    ring
  have hcube : ∀ t, |X t - q| ^ 3 ≤ (X t - q) ^ 2 := fun t => by
    have h1 : |X t - q| ≤ 1 := by
      rw [abs_le]
      rcases hval t with h | h <;> rw [h] <;> constructor <;> linarith
    rw [← sq_abs (X t - q)]
    exact pow_le_pow_of_le_one (abs_nonneg _) h1 (by norm_num)
  have h3 : Integrable (fun t => |X t - q| ^ 3) μ :=
    hsqi.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hcube t)
  have hvar : variance X μ = √(q * (1 - q)) ^ 2 := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hXm, hsqv,
      Real.sq_sqrt hpq.le]
  have hσ : 0 < √(q * (1 - q)) := Real.sqrt_pos.2 hpq
  have hN0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hN)
  have h := hdata.kolmogorovDist_sum_le X hσ hvar (by rwa [hXm]) hN
  rw [hXm] at h
  refine h.trans ?_
  have hle : ∫ t, |X t - q| ^ 3 ∂μ ≤ √(q * (1 - q)) ^ 2 := by
    rw [Real.sq_sqrt hpq.le, ← hsqv]
    exact integral_mono h3 hsqi hcube
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 21 / 4 * (∫ t, |X t - q| ^ 3 ∂μ) * (√(q * (1 - q)) * √(N : ℝ))
      ≤ 21 / 4 * √(q * (1 - q)) ^ 2 * (√(q * (1 - q)) * √(N : ℝ)) := by gcongr
    _ = 21 / 4 * (√(q * (1 - q)) ^ 3 * √(N : ℝ)) := by ring

omit [DecidableEq V] in
/-- At proper rows that finish with probability one from every rule, the derivations from `s` whose
root applies the production `p` carry the probability of `p`. -/
theorem derivPMFOfConsistent_real_root {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (s : V) (p : G.Production s) :
    (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure.real
      {t | ∃ ch, t = .node p ch} = Q s p := by
  classical
  have h := DerivationLaw.tsum_root_mul_prod_pow_derivCensus_succ (G.rowsLaw Q hQ) 1 p 0
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, one_mul,
    Function.iterate_zero_apply, hcons] at h
  rw [measureReal_def, PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  have h' : ∑' t, ({t | ∃ ch, t = .node p ch} : Set (G.Derivation s)).indicator
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s) t =
      ENNReal.ofReal (Q s p) := by
    rw [← rowsLaw_productionLaw_apply G Q hQ s p, ← h]
    exact tsum_congr fun t => by simp only [Set.indicator_apply, Set.mem_ofPred_eq,
      CriticalSize.derivPMFOfConsistent_apply]
  rw [h', ENNReal.toReal_ofReal (hQ.1 s p)]

omit [DecidableEq V] in
/-- **The distance of a root count to the bell curve at a law that finishes with probability one.**
At proper rows `Q` under which the derivations from every rule carry total mass one (critical rows
among them), for a production `p` of `s` of probability `0 < Q s p < 1` and a corpus of `N ≥ 1`
independent derivations from `s` with the law of the rows: the number of derivations whose root
applies `p`, centred at `N` times the probability `q` of `p` and divided by `√(q(1 − q))·√N`, is
within `21/4/(√(q(1 − q))·√N)` of the standard normal law in Kolmogorov distance. -/
theorem kolmogorovDist_rootCount_le_of_mass_eq_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (s : V) (p : G.Production s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ
      (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons s).toMeasure)
    (h0 : 0 < Q s p) (h1 : Q s p < 1) {N : ℕ} (hN : N ≠ 0) :
    kolmogorovDist (P.map fun ω => (√(Q s p * (1 - Q s p)) * √(N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N,
          ({t | ∃ ch, t = .node p ch} : Set (G.Derivation s)).indicator 1 (τ k ω) - N * Q s p))
        (gaussianReal 0 1) ≤
      21 / 4 / (√(Q s p * (1 - Q s p)) * √(N : ℝ)) :=
  hdata.kolmogorovDist_count_le _ (derivPMFOfConsistent_real_root hQ hcons s p) h0 h1 hN

end Skeleton

end PricedGrammars
