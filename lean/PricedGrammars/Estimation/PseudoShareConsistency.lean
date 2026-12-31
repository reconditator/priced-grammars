/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PricedGrammars.Estimation.CountShareDifferentiability
public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.Classical.Probability.DeltaMethod
import PricedGrammars.Classical.Topology.MixLimit
import PricedGrammars.Estimation.EstimatorConsistencyInstances
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.WeightedPooledConsistency
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The pseudo-share estimate: consistency and limit law

The pseudo-share estimate of a corpus mixes, rule by rule, the share row of an estimate `m̂` with
the share row of a base `m⁰`, with coefficient `α_R/(cnt(R) + α_R)` on the base, where `cnt(R)`
is the corpus rule count. Under the data model (independent derivations from the law at a share
vector `m*` of an admissible grammar, on either arm) the rule count of the first `n` draws grows
linearly in `n` almost surely, so the base coefficient is `O(1/n)`. Hence the pseudo-share
estimate built on any almost surely consistent estimate is itself almost surely consistent, and
its distance to that estimate, scaled by `√n`, tends to `0` in probability. This applies in
particular to the plug-in and to the pooled estimate.

Combined with the central limit theorems of those two estimates by Slutsky's lemma, the
pseudo-share estimate built on the plug-in or on the pooled estimate, with positive masses and a
share vector `m⁰` as base, has the same Gaussian limit law as the estimate it is built on:
`√n·(m̂^ps_n − m*) ⇒ 𝒩(0, Σ)`, with `Σ` the delta-method covariance of that estimate.

## Main results

### Consistency

* `Skeleton.pseudoEstimate_limits_of_ae_tendsto` — under the data model, for positive
  masses, every base `m⁰` and every estimate map `est` on corpora whose value on the first `n`
  draws converges almost surely to `m*`: the pseudo-share estimate converges almost surely to
  `m*`, and `√n·(m̂^ps − m̂)` tends to `0` in measure at every production.
* `Skeleton.pseudoEstimate_consistency` — the same two conclusions for the plug-in
  (`pl = true`) and the pooled (`pl = false`) estimate, on either arm, with `m⁰` a share vector.

### Limit law

* `Skeleton.tendstoInDistribution_pseudoEstimate` — at an admissible grammar, on either arm,
  for a share vector `m*`, a share vector base `m⁰` and positive masses `α`, along a data sample
  under a probability measure: `√n·(m̂^ps_n − m*)` converges in distribution to
  `𝒩(0, D·C·Dᵀ)`, with `D`, `C` those of `Skeleton.tendstoInDistribution_plugInEstimate`
  for the plug-in estimate (`pl = true`) and of
  `Skeleton.tendstoInDistribution_pooledEstimate` for the pooled estimate (`pl = false`).

## Modeling decisions

* The corpus of the first `n` draws is `Corpus.ofSeq` at unit provenance weights; the pseudo-share
  estimate is `Corpus.pseudoEstimate`, whose counts are the corpus rule counts
  `Corpus.ruleCount`.
* The estimator is either an arbitrary map `est : G.Corpus s → G.ProdFun` (only its almost sure
  limit is used, and its measurability in the draws comes for free from
  `Skeleton.aestronglyMeasurable_ofSeq`), or the plug-in / pooled estimate written as
  `cond pl (cond cut … …) (cond cut … …)` on the two arms.
* Convergence in probability is `MeasureTheory.TendstoInMeasure`, coordinatewise at every
  production. Vectors over all productions are read in `EuclideanSpace ℝ (Σ R, G.Production R)`
  through
  `WithLp.toLp 2`; convergence in distribution is `MeasureTheory.TendstoInDistribution` with
  limit `multivariateGaussian 0 Σ`, exactly as in
  `Skeleton.tendstoInDistribution_pooledEstimate`.
* The covariance is the explicit derivative-covariance-derivative product of the two normality
  theorems, chosen by `if pl then … else …`; the decidable-equality instances on the index types
  are left implicit, as there.
* The linear growth of the rule count of the first `n` draws (almost surely, at every rule) is
  another module's lemma (`Skeleton.ae_tendsto_ruleCount_div` of
  `EstimatorConsistencyInstances`), used here.
* The pseudo-shares are a mixture of two share rows; no probability row is formed or edited.

## Scope

* Positivity of the masses `α` is assumed; the base `m⁰` is arbitrary in the general consistency
  statement and a share vector in the plug-in / pooled instance and in the limit law (as
  `Skeleton.ae_tendsto_plugIn` and `Skeleton.pooled_strong_consistency` ask).
* Only unweighted corpora of the first `n` draws are covered; weighted corpora are not treated.
* The limit law is stated for the plug-in and pooled estimates only; for an arbitrary consistent
  estimate only the vanishing of `√n·(m̂^ps − m̂)` is proved.
* The statements are consistency and a limit law; no rate and no estimate of the covariance is
  given.
-/

@[expose] public section
section Consistency

open MeasureTheory ProbabilityTheory Filter Topology

namespace PricedGrammars


namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **Pseudo-shares of a consistent estimate.** Under the data model at an admissible grammar and
a share vector `m*`, on either arm, for positive masses `α`, every base `m⁰` and every estimate
map `est` whose value on the first `n` unweighted draws converges almost surely to `m*`: the
pseudo-share estimate converges almost surely to `m*`, and `√n` times its distance to the estimate
tends to `0` in measure at every production. -/
theorem pseudoEstimate_limits_of_ae_tendsto (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) {α : V → ℝ}
    (hα : ∀ R, 0 < α R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (est : G.Corpus s → G.ProdFun)
    (hest : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) R p) atTop
        (𝓝 (mstar R p))) :
    (∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
        (est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n)) m0 R p) atTop
        (𝓝 (mstar R p))) ∧
    (∀ R (p : G.Production R), TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
          (est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n)) m0 R p -
        est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) R p))
      atTop (fun _ => 0)) := by
  have hboth : ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n : ℕ => Real.sqrt n *
        ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
            (est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n)) m0 R p -
          est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) R p))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
          (est (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n)) m0 R p) atTop
        (𝓝 (mstar R p)) := by
    filter_upwards [ae_tendsto_ruleCount_div hadm cut hmstar hdata, hest] with ω hk hm R p
    have ht : 0 < ∑ q, G.drawnUses cut γ mstar s R q :=
      Finset.sum_pos (fun q _ => drawnUses_pos hadm cut hmstar R q) ⟨p, Finset.mem_univ p⟩
    simp only [Corpus.pseudoEstimate_eq, pseudoShares_apply]
    exact Real.tendsto_mix_of_tendsto_div ht (hα R)
      (fun n => Corpus.ruleCount_nonneg _ R) (hk R) (hm R p)
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  have := (hdata.hasLaw 0).isFiniteMeasure_iff.2 inferInstance
  refine ⟨hboth.mono fun ω h R p => (h R p).2, fun R p => ?_⟩
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (hboth.mono fun ω h => (h R p).1)
  exact aestronglyMeasurable_ofSeq τ (fun i => (hdata.hasLaw i).aemeasurable) (fun _ => 1)
    (fun _ => one_pos) n (fun c => Real.sqrt n * (c.pseudoEstimate α (est c) m0 R p - est c R p))

/-- **Consistency of the pseudo-shares of the plug-in and of the pooled estimate.** Under the data
model at an admissible grammar and a share vector `m*`, on either arm, for positive masses `α` and
a base `m⁰` a share vector, the pseudo-share estimate of the plug-in estimate (`pl = true`) or of
the pooled estimate (`pl = false`) of the first `n` unweighted draws converges almost surely to
`m*`, and `√n` times its distance to that estimate tends to `0` in probability at every
production. -/
theorem pseudoEstimate_consistency (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0) (α : V → ℝ)
    (hα : ∀ R, 0 < α R) (pl : Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
        (cond pl
          (cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
              γ m0))
          (cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate
              γ m0))) m0 R p) atTop
        (𝓝 (mstar R p))) ∧
    (∀ R (p : G.Production R), TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
          (cond pl
            (cond cut
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
                γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
                γ m0))
            (cond cut
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
                γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate
                γ m0))) m0 R p -
        cond pl
          (cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
              γ m0))
          (cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate
              γ m0)) R p))
      atTop (fun _ => 0)) := by
  refine pseudoEstimate_limits_of_ae_tendsto hadm cut hmstar m0 hα hdata
    (fun c => cond pl (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0))
      (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0))) ?_
  cases pl
  · exact (pooled_strong_consistency G s γ hadm cut mstar m0 hmstar hm0 P τ hdata).mono
      fun ω h => h.2.2.1
  · exact ae_tendsto_plugIn G s γ hadm cut mstar m0 hmstar hm0 P τ hdata

end Skeleton

end PricedGrammars

end Consistency

section GaussianLimitLaw

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The pseudo-share estimate has the limit law of its estimate.** Under the data model at a
share vector `m*` of an admissible grammar, on either arm, with a share vector base `m⁰` and
positive masses, the pseudo-share estimate of the plug-in (`pl = true`) or of the pooled
(`pl = false`) estimate satisfies `√n·(m̂^ps_n − m*) ⇒ 𝒩(0, Σ)`, with `Σ` the delta-method
covariance of the plug-in or of the pooled estimate. By Slutsky's lemma. -/
theorem tendstoInDistribution_pseudoEstimate (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (hm0 : G.IsShareVector m0) (α : V → ℝ)
    (hα : ∀ R, 0 < α R) (pl : Bool) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    {instT : DecidableEq ((Σ R : V, G.Production R) ⊕ V)} {instS : DecidableEq (Σ R : V,
        G.Production R)} :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n •
        (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pseudoEstimate α
              (cond pl
                (cond cut
                  ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos)
                    n).cutPlugInEstimate γ m0)
                  ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos)
                    n).plugInEstimate γ m0))
                (cond cut
                  ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos)
                    n).cutPooledEstimate γ m0)
                  ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos)
                    n).pooledEstimate γ m0))) m0 a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
      atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
          G.Production R))
      (fun _ => P)
      (multivariateGaussian 0
        (if pl then
          Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
              fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2) *
            Matrix.of (fun (i j : Σ R : V, G.Production R) =>
              covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
              (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
            (Matrix.of (fun (a : Σ R : V, G.Production R) (j : Σ R : V, G.Production R) =>
              fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (@Pi.single _ (fun _ => ℝ) _ instS j 1) a.1 a.2))ᵀ
        else
          Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
              fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
                (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2) *
            Matrix.of (fun (i j : (Σ R : V, G.Production R) ⊕ V) =>
              covariance (fun τ => perTreeStats cut γ τ i)
              (fun τ => perTreeStats cut γ τ j) (G.shareLaw cut γ mstar s)) *
            (Matrix.of (fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
              fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
                (@Pi.single _ (fun _ => ℝ) _ instT j 1) a.1 a.2))ᵀ)) := by
  -- the corpus of the first `n` draws, and Slutsky's lemma for any estimate map
  set c : ℕ → Ω → G.Corpus s :=
    fun n ω => Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n
  have hslutsky : ∀ (est : G.Corpus s → G.ProdFun)
      (S : Matrix (Σ R : V, G.Production R) (Σ R : V, G.Production R) ℝ),
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt n •
          (WithLp.toLp 2 (fun a : Σ R : V, G.Production R => est (c n ω) a.1 a.2)
            - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
        atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
            G.Production R))
        (fun _ => P) (multivariateGaussian 0 S) →
      (∀ R (p : G.Production R), TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
        ((c n ω).pseudoEstimate α (est (c n ω)) m0 R p - est (c n ω) R p)) atTop (fun _ => 0)) →
      TendstoInDistribution
        (fun (n : ℕ) ω => Real.sqrt n •
          (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
              (c n ω).pseudoEstimate α (est (c n ω)) m0 a.1 a.2)
            - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
        atTop (id : EuclideanSpace ℝ (Σ R : V, G.Production R) → EuclideanSpace ℝ (Σ R : V,
            G.Production R))
        (fun _ => P) (multivariateGaussian 0 S) := by
    intro est S hX hps
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX ?_ fun n =>
      aemeasurable_of_firstDraws (fun i => (hdata.hasLaw i).aemeasurable) n
        (fun t => Real.sqrt n • (WithLp.toLp 2 (fun a : Σ R : V, G.Production R =>
            (⟨n, t, fun _ => 1, fun _ => one_pos⟩ : G.Corpus s).pseudoEstimate α
              (est ⟨n, t, fun _ => 1, fun _ => one_pos⟩) m0 a.1 a.2)
          - WithLp.toLp 2 (fun a : Σ R : V, G.Production R => mstar a.1 a.2)))
    have hpi : TendstoInMeasure P (fun (n : ℕ) ω (a : Σ R : V, G.Production R) => Real.sqrt n *
        ((c n ω).pseudoEstimate α (est (c n ω)) m0 a.1 a.2 - est (c n ω) a.1 a.2)) atTop
        (fun _ _ => 0) :=
      tendstoInMeasure_pi fun a => hps a.1 a.2
    have hlp := hpi.comp_continuousAt_const
      (g := WithLp.toLp 2 (V := (Σ R : V, G.Production R) → ℝ))
      (PiLp.continuous_toLp 2 (fun _ : Σ R : V, G.Production R => ℝ)).continuousAt
    convert hlp using 1
    · funext n ω
      ext a
      simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · funext ω
      rfl
  have hcons := (pseudoEstimate_consistency G s γ hadm cut mstar m0 hmstar hm0 α hα pl P τ
    hdata).2
  cases pl
  · exact hslutsky (fun c => cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) _
      (tendstoInDistribution_pooledEstimate hadm cut hmstar m0 hdata) hcons
  · exact hslutsky (fun c => cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) _
      (tendstoInDistribution_plugInEstimate hadm cut hmstar m0 hdata) hcons

end PricedGrammars.Skeleton

end

end GaussianLimitLaw
