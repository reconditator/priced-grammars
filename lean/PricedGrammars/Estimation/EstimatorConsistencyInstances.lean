/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Estimation.CountShareDifferentiability
public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.Probability.DeltaMethod
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Consistency of the share estimators read at counts, and their strong consistency

At an admissible grammar `G` (`IsAdmissibleGrammar`: preconditioned at the start `s`,
productive, the charge `γ` positive on every active production), on either arm (`cut : Bool`, the
priced skeleton `G.cutIf cut`: the grammar itself or its cut skeleton), let `m*` be a share
vector and `U_{m*}(p) = v_s(R)·P_{γ,m*}(p|R)` the expected uses of production `p` of rule `R` in a
derivation from `s` under the pricing output of `(γ, m*)`. Every estimator here installs shares
only: it reads a count vector into shares by the count system and the share map at counts
(`countSystemShares`: the Neumann solve of the count matrix, then the share map at counts, at any
base `m⁰`).

* **Consistency at counts.** Deterministically, the count-system shares of count vectors `N_i`
  converge to `m*` at every production whenever `N_i / a_i → U_{m*}` at every production for
  eventually positive normalisers `a_i`, along any filter. Two shells read this almost surely and
  in probability.
* **Strong consistency.** Let the derivations `τ 0, τ 1, …` be drawn i.i.d. from `s` under the law
  at `m*` (`G.IsDataSample P τ (G.shareLaw cut γ mstar s)`). A strong law for production counts
  supplies the convergence of the counts, so the shares converge to `m*` almost surely at every
  production, for the plug-in estimate, for the MAP estimate at every fixed prior strength, and for
  one EM step on the complete data of the first `n + 1` draws.

## Main results

Consistency at counts (admissible grammar, either arm, `m*` a share vector, any base):

* `Skeleton.toReal_uses_drawnChart` — the expected uses of the drawn rows at a share vector,
  read as reals, are `drawnUses` (visits × row).
* `Skeleton.toReal_uses_eq_meanPerTreeStats` — the same uses are the mean production counts
  `meanPerTreeStats`.
* `Skeleton.countShareMap_uses` — the share map at counts takes the value `m*` at the
  expected uses of `m*` and is continuous there, for every base `m⁰`.
* `Skeleton.countSystemShares_eq_countShareMap_div` — the count-system shares do not see a
  positive normaliser.
* `Skeleton.tendsto_countSystemShares_of_tendsto_uses` — **the deterministic statement**:
  along any filter, `N_i / a_i → U_{m*}` at every production with `a_i > 0` eventually gives
  count-system shares `→ m*` at every production, for every base `m⁰`.
* `Skeleton.eventually_spectralRadius_countMatrix_lt_one_of_tendsto_uses` — under the same
  convergence the count matrix of `N_i` eventually has spectral radius below one, so the Neumann
  series that defines the count-system solution converges; `Skeleton.countMatrix_div` — the count
  matrix does not see a normaliser.
* `Skeleton.ae_tendsto_countSystemShares` — almost-sure reading: the normaliser may depend on
  the draw and needs to be positive eventually, almost surely.
* `Skeleton.tendstoInMeasure_countSystemShares` — in-probability reading: with a normaliser
  not depending on the draw and eventually positive, coordinatewise convergence in measure of
  `N_n / a_n` to `U_{m*}` gives coordinatewise convergence in measure of the shares to `m*`, for
  every measure (no finiteness and no measurability asked).

Limits with zero productions (at every strictly positive charge, either arm):

* `Skeleton.tendsto_countSystemShares_of_isAnchored` — on every skeleton and for every base and root
  mass: if `N_i / a_i → N` at every production with `a_i > 0` eventually, and `N` conserves flow, is
  anchored at its root mass and has positive mass at every rule, the count-system shares of `N_i`
  converge to those of `N`, at productions of count zero too.
* `Skeleton.tendsto_countSystemShares_isGatedClosedShare` — at an admissible grammar, with a share
  vector as base shares and root mass one at `s`, the limit is a gated closed share vector whose
  drawn rows are `N(p)/N(R)`, whose expected uses from `s` are `N`, and which is positive exactly
  where `N` is.

Strong consistency (the same hypotheses, i.i.d. unweighted draws at `m*`):

* `Skeleton.ae_tendsto_count_div_uses` — the strong law for counts: the production counts of
  the first `n` draws divided by `n` converge almost surely, at every production, to the expected
  uses of the pricing at `(γ, m*)`.
* `Skeleton.ae_tendsto_plugIn_of_any_base` — the plug-in estimate of the first `n` draws
  converges almost surely to `m*` at every production, for every base `m⁰`
  (`Skeleton.ae_tendsto_plugIn` asks the base to be a share vector).
* `Skeleton.ae_tendsto_mapEstimate` — at every fixed strength `ω₀` and every base `m⁰`,
  the MAP estimate `Corpus.mapEstimate` of the first `n` draws converges almost surely to `m*` at
  every production.
* `Skeleton.ae_tendsto_emStep_ofCorpus` — with any base shares `m⁰`, one EM step on the
  singleton data of the first `n + 1` draws, from any shares `m_n` fed for those data (which may
  depend on `n` and on the draws, with no measurability asked), converges almost surely to `m*` at
  every production.
* `Skeleton.ae_tendsto_ruleCount_div` — the rule counts of the first `n` draws divided by `n`
  converge almost surely, at every rule, to `Σ_p drawnUses cut γ m* s R p`.

## Modeling decisions

* **Read at counts.** The estimator is `countSystemShares` of the priced skeleton
  (`cutIf cut`), at any production function `m⁰` as base (it is used only at rules carrying
  no count). No row is formed and no probability is edited: the shares are read off counts, and the
  pricing output enters only as the source of the expected uses `U_{m*}`.
* **The expected uses.** `U_{m*}` is `LawVisitation.uses` of the drawn rows `drawnChart cut γ m*`
  from `s`, a value in `[0, ∞]`, read through its real part; at a share vector it is finite and
  equals `drawnUses` (visits × row) and the mean production totals `meanPerTreeStats`.
* **Convergence.** Convergence is entrywise on production functions (the product topology on a
  finite index); the normaliser `a_i` stands for the number of draws, the total provenance weight,
  or any other positive scale, since the count-system shares are invariant under positive scaling.
  Convergence in probability is coordinatewise convergence in measure, read through the extended
  distance; the measure is arbitrary in the in-probability reading. No sign condition on the counts
  is asked: only their limit after normalising matters.
* **The data model** is `Skeleton.IsDataSample`: i.i.d. derivations from `s` under the law
  `G.shareLaw cut γ mstar s` at the share vector `m*`, on any measure space `(Ω, P)`; no
  probability-measure instance is needed by the statements (the data model fixes the law of each
  draw). The corpus of the first `n` draws is `Corpus.ofSeq` at unit provenance weights; its counts
  are the production counts of those draws.
* **The MAP estimate** is the count-system shares of the augmented counts `cnt^pr = cnt + ω₀·t^0_s`;
  the pseudo-counts `ω₀·t^0_s` are fixed while the counts grow, so they vanish after division by
  `n`. This holds at every real `ω₀` and every base, so neither positivity of `ω₀` nor a
  share-vector base is assumed in `Skeleton.ae_tendsto_mapEstimate`.
* **The EM step** and the fed condition are written on both arms in the form
  `cond cut (G.cutEmStep …) (G.emStep …)` and `if cut then G.IsCutFed … else G.IsFed …`; the data
  are `ObservationData.ofCorpus` of the corpus of the first `n + 1` draws, never empty, so the
  index is shifted by one.
* **The null set** may depend on `γ`, `m*`, `m⁰` and `ω₀`, which are fixed before the draws, and in
  the EM statement on the sequence of fed shares `m_n`.

## Scope

* In the consistency statements the limit is the expected uses of a share vector `m*` of the same
  grammar and charge. In the deterministic limits with zero productions every rule has positive mass
  in the limit; that this cannot be dropped is
  `CountShareLimitWitness.not_tendsto_countSystemShares`, in `Witness/CountShareLimitWitness`.
* The in-probability reading asks a normaliser that does not depend on the draw; a draw-dependent
  normaliser is covered only almost surely.
* The data-model statements cover unweighted draws only (unit provenance weights); weighted corpora
  are not treated, and the data-model statements are almost sure only (the in-probability reading
  is stated for the deterministic shell, not for a data model).
* Every convergence is pointwise at each production; no rate, no central limit statement and no
  uniformity over `m*` or over the strength is claimed.
* The grammar is admissible and `m*` is a share vector in every consistency statement. The
  EM statement puts no hypothesis on the base `m⁰`.
* The pooled estimator, which reads subtree charge as well as counts, is not covered here.

## Tags

estimator, consistency, strong law, plug-in, MAP, EM, count system, share vector
-/

@[expose] public section
section CountConsistency

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The expected uses of a pricing, read as reals.** At an admissible grammar and a share vector
`m`, on either arm, the real part of the uses of production `p` from `s` under the drawn rows is
`drawnUses` (visits × row). -/
theorem toReal_uses_drawnChart (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    (LawVisitation.uses (G.drawnChart cut γ m) s p).toReal = G.drawnUses cut γ m s R p := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [LawVisitation.uses_eq_visits_mul hQ (Skeleton.tsum_ofReal_prob_eq_one hQ hsub s) p,
    ENNReal.toReal_mul, LawVisitation.toReal_visits_eq_drawnTreeLawVisitation cut γ m hQ hsub,
    ENNReal.toReal_ofReal (hQ.1 R p), drawnUses_apply]

/-- At an admissible grammar, on either arm, the expected uses of a share vector, read as reals, are
its mean production counts. -/
theorem toReal_uses_eq_meanPerTreeStats (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m :
    G.ProdFun}
    (hm : G.IsShareVector m) (b : Σ R : V, G.Production R) :
    (LawVisitation.uses (G.drawnChart cut γ m) s b.2).toReal =
      meanPerTreeStats cut γ m s (Sum.inl b) := by
  rw [toReal_uses_drawnChart hadm cut hm, meanPerTreeStats_inl_eq_drawnUses hadm cut hm]

/-- **The share map at counts at the expected uses of a share vector**: its value there is the
share vector, and it is continuous there; at an admissible grammar, on either arm, for every base
`m⁰`. -/
theorem countShareMap_uses (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    countShareMap cut γ m0
        (fun b => (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal) = mstar ∧
      ContinuousAt (countShareMap cut γ m0)
        (fun b => (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal) := by
  obtain ⟨hval, hdiff, -⟩ := countShareMap_meanPerTreeStats hadm cut hmstar m0
  have hU : (fun b : Σ R : V, G.Production R =>
      (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal) =
      fun b => meanPerTreeStats cut γ mstar s (Sum.inl b) :=
    funext (toReal_uses_eq_meanPerTreeStats hadm cut hmstar)
  rw [hU]
  exact ⟨hval, hdiff.continuousAt⟩

/-- The count-system shares of `N` are the share map at counts of `N / c`, for every `c > 0`. -/
theorem countSystemShares_eq_countShareMap_div (cut : Bool) (m0 N : G.ProdFun) {c : ℝ}
    (hc : 0 < c) :
    (G.cutIf cut).countSystemShares γ m0 N =
      countShareMap cut γ m0 fun b => N b.1 b.2 / c := by
  rw [countShareMap, ← (G.cutIf cut).countSystemShares_const_mul γ m0 N (inv_pos.2 hc)]
  simp only [div_eq_inv_mul]

/-- **Estimator consistency, read at counts.** At an admissible grammar, a charge `γ` and a share
vector `m*`, on either arm: if count vectors `N_i`, divided by an eventually positive normaliser
`a_i`, converge at every production to the expected uses of the pricing `(γ, m*)` from `s`, then
the count-system shares of `N_i` converge to `m*` at every production, for every base `m⁰`.
Deterministic, along any filter. -/
theorem tendsto_countSystemShares_of_tendsto_uses (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {ι : Type*} {l : Filter ι} {N : ι → G.ProdFun} {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hN : ∀ R (p : G.Production R), Tendsto (fun i => N i R p / a i) l
      (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ R (p : G.Production R),
      Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (N i) R p) l
        (𝓝 (mstar R p)) := by
  have hz : Tendsto (fun i (b : Σ R : V, G.Production R) => N i b.1 b.2 / a i) l
      (𝓝 fun b => (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal) :=
    tendsto_pi_nhds.2 fun b => hN b.1 b.2
  obtain ⟨hval, hcont⟩ := countShareMap_uses hadm cut hmstar m0
  have hlim := hcont.tendsto.comp hz
  rw [hval] at hlim
  intro R p
  refine ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim R)) p).congr' ?_
  filter_upwards [ha] with i hi
  rw [countSystemShares_eq_countShareMap_div cut m0 (N i) hi]
  rfl

/-- **Almost-sure reading.** If, almost surely, a draw-dependent normaliser is eventually positive
and the normalised counts converge to the expected uses of `(γ, m*)` at every production, then
almost surely the count-system shares converge to `m*` at every production. Any measure. Here `G` is
admissible from `s` at the charge `γ` and `mstar` is a share vector. -/
theorem ae_tendsto_countSystemShares (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ → Ω → G.ProdFun} {a : ℕ → Ω → ℝ}
    (ha : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, 0 < a n ω)
    (hN : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n => N n ω R p / a n ω) atTop
      (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => (G.cutIf cut).countSystemShares γ m0 (N n ω) R p) atTop
        (𝓝 (mstar R p)) := by
  filter_upwards [ha, hN] with ω hω hNω
  exact tendsto_countSystemShares_of_tendsto_uses hadm cut hmstar m0 hω hNω

/-- **In-probability reading.** With a normaliser not depending on the draw and eventually positive:
if the normalised counts converge in measure to the expected uses of `(γ, m*)` at every production,
then the count-system shares converge in measure to `m*` at every production. Any measure; no
measurability of the counts is asked. Here `G` is admissible from `s` at the charge `γ` and `mstar`
is a share vector. -/
theorem tendstoInMeasure_countSystemShares (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ → Ω → G.ProdFun} {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hN : ∀ R (p : G.Production R), TendstoInMeasure P (fun n ω => N n ω R p / a n) atTop
      (fun _ => (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ R (p : G.Production R), TendstoInMeasure P
      (fun n ω => (G.cutIf cut).countSystemShares γ m0 (N n ω) R p) atTop
      (fun _ => mstar R p) := by
  have hz : TendstoInMeasure P (fun n ω (b : Σ R : V, G.Production R) => N n ω b.1 b.2 / a n) atTop
      fun _ b => (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal :=
    tendstoInMeasure_pi fun b => hN b.1 b.2
  obtain ⟨hval, hcont⟩ := countShareMap_uses hadm cut hmstar m0
  intro R p
  have hg : ContinuousAt (fun z => countShareMap cut γ m0 z R p)
      (fun b => (LawVisitation.uses (G.drawnChart cut γ mstar) s b.2).toReal) :=
    (continuous_apply p).continuousAt.comp ((continuous_apply R).continuousAt.comp hcont)
  have h := hz.comp_continuousAt_const hg
  rw [hval] at h
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [ha] with n hn
  exact Eventually.of_forall fun ω =>
    (congrFun (congrFun (countSystemShares_eq_countShareMap_div cut m0 (N n ω) hn) R) p).symm

omit [DecidableEq V] in
/-- The count matrix reads the counts up to a nonzero scale. -/
theorem countMatrix_div (N : G.ProdFun) {c : ℝ} (hc : c ≠ 0) :
    G.countMatrix (fun R p => N R p / c) = G.countMatrix N := by
  ext R S
  simp only [countMatrix_apply, ruleMass_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ hc _ _

/-- **The count system is solvable for all large counts.** At an admissible grammar, a charge `γ`
and a share vector `m*`, on either arm: if count vectors `N_i`, divided by an eventually positive
normaliser `a_i`, converge at every production to the expected uses of the pricing `(γ, m*)` from
`s`, then eventually the count matrix of `N_i` has spectral radius below one, so that its Neumann
series converges. Along any filter. -/
theorem eventually_spectralRadius_countMatrix_lt_one_of_tendsto_uses
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {ι : Type*} {l : Filter ι} {N : ι → G.ProdFun} {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hN : ∀ R (p : G.Production R), Tendsto (fun i => N i R p / a i) l
      (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal)) :
    ∀ᶠ i in l, spectralRadius ℂ (((G.cutIf cut).countMatrix (N i)).map Complex.ofReal) < 1 := by
  have : Nonempty V := ⟨s⟩
  obtain ⟨hv, hcnt, -⟩ := meanPerTreeStats_structure hadm cut hmstar
  set z₀ : (Σ R : V, (G.cutIf cut).Production R) → ℝ :=
    fun b => meanPerTreeStats (G := G) cut γ mstar s (Sum.inl b) with hz₀
  have hprod : (G.cutIf cut).Productive := by
    cases cut
    · exact hadm.productive
    · exact Condensation.cutGraph_productive G hadm.productive
  have hM := ((G.cutIf cut).countSystemSolution_eq_of_mean hprod hadm.charge_pos hmstar
    (N := fun R p => z₀ ⟨R, p⟩) hv hcnt).1
  have hρ : spectralRadius ℂ (((G.cutIf cut).countMatrix fun R p => z₀ ⟨R, p⟩).map
      Complex.ofReal) < 1 := by
    rw [hM]
    obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
    cases cut
    · exact hsub
    · exact (G.isSubcriticalLaw_cutGraph_iff hQ.1).2 hsub
  have hcont : ContinuousAt (fun z : (Σ R : V, (G.cutIf cut).Production R) → ℝ =>
      spectralRadius ℂ (((G.cutIf cut).countMatrix fun R p => z ⟨R, p⟩).map Complex.ofReal)) z₀ :=
    (Matrix.continuous_spectralRadius_real (V := V)).continuousAt.comp
      (continuousAt_pi.2 fun R => continuousAt_pi.2 fun S =>
        ((contDiffAt_countMatrix_countCharge (H := G.cutIf cut) (k := 0) (N0 := z₀) γ hv).1
          R S).continuousAt)
  have hz : Tendsto (fun i (b : Σ R : V, G.Production R) => N i b.1 b.2 / a i) l (𝓝 z₀) :=
    tendsto_pi_nhds.2 fun b => by
      have := hN b.1 b.2
      rwa [toReal_uses_eq_meanPerTreeStats hadm cut hmstar b] at this
  filter_upwards [(hcont.tendsto.comp hz).eventually (gt_mem_nhds hρ), ha] with i hi hai
  have h := (G.cutIf cut).countMatrix_div (N i) hai.ne'
  simp only [Function.comp] at hi
  exact h ▸ hi

end Skeleton

end PricedGrammars

end CountConsistency

section StrongConsistency

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The strong law for counts, read at the expected uses.** For independent draws from the law at
a share vector `m*` of an admissible grammar, on either arm, the production counts of the first `n`
unweighted draws, divided by `n`, converge almost surely at every production to the expected uses of
the pricing at `(γ, m*)` from `s`. -/
theorem ae_tendsto_count_div_uses (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / (n : ℝ))
      atTop (𝓝 (LawVisitation.uses (G.drawnChart cut γ mstar) s p).toReal) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  filter_upwards [ae_tendsto_ofSeq_stats hQ hL hadm.charge_pos τ hlaw hind]
    with ω ⟨hc, _, _⟩ R p
  have hv : PMF.expect (DerivationLaw.derivPMF (ResidualLedger.lawOf G
      (G.drawnChart cut γ mstar)) hL s) (fun w => DerivationLaw.derivVisits G w R) =
      LawVisitation.visits (G.drawnChart cut γ mstar) s R := by
    rw [LawVisitation.visits_eq_expVisits_lawOf hQ]
    rfl
  rw [LawVisitation.uses_eq_visits_mul hQ (Skeleton.tsum_ofReal_prob_eq_one hQ hsub s) p,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hQ.1 R p), ← hv]
  exact hc R p

/-- **Strong consistency of the plug-in estimate at every base.** For independent draws from the law
at a share vector `m*` of an admissible grammar, on either arm, the plug-in estimate of the first
`n` unweighted draws converges almost surely to `m*` at every production, whatever the base `m⁰`. -/
theorem ae_tendsto_plugIn_of_any_base (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => cond cut
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
            γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate γ m0)
          R p) atTop (𝓝 (mstar R p)) := by
  filter_upwards [ae_tendsto_count_div_uses hadm cut hmstar hdata] with ω hω R p
  refine (tendsto_countSystemShares_of_tendsto_uses hadm cut hmstar m0
    (N := fun n => (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count)
    ((eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn) hω R p).congr fun n => ?_
  rw [Corpus.plugIn_eq_shareAtCounts]
  rfl

/-- **Strong consistency of the MAP estimate.** For independent draws from the law at a share vector
`m*` of an admissible grammar, on either arm, at every fixed strength `ω₀` and every base `m⁰`, the
MAP estimate of the first `n` unweighted draws converges almost surely to `m*` at every production:
the fixed pseudo-counts vanish against the growing counts. -/
theorem ae_tendsto_mapEstimate (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (ω₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
      Tendsto (fun n => Corpus.mapEstimate
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) cut γ m0 ω₀ R p)
        atTop (𝓝 (mstar R p)) := by
  filter_upwards [ae_tendsto_count_div_uses hadm cut hmstar hdata] with ω hω
  refine tendsto_countSystemShares_of_tendsto_uses hadm cut hmstar m0
    (N := fun n => Corpus.augmentedCount
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n) cut γ m0 ω₀)
    ((eventually_gt_atTop 0).mono fun n hn => Nat.cast_pos.mpr hn) fun R p => ?_
  have h0 : Tendsto (fun n : ℕ => G.priorCounts cut γ m0 s ω₀ R p / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (hω R p).add h0
  rw [add_zero] at h
  refine h.congr fun n => ?_
  simp only [Corpus.augmentedCount_apply, add_div]

/-- **Strong consistency of one EM step on complete data.** For independent draws from the law at a
share vector `m*` of an admissible grammar, and any base shares `m⁰`, on either arm, one EM step on
the singleton data of the first `n + 1` unweighted draws, from any shares `m_n` fed for those data,
converges almost surely to `m*` at every production. The fed shares may depend on `n` and on the
draws; no measurability is asked of them. -/
theorem ae_tendsto_emStep_ofCorpus (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s))
    (m : ℕ → Ω → G.ProdFun)
    (hfed : ∀ n ω, if cut then G.IsCutFed γ (ObservationData.ofCorpus
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) (n + 1)) n.succ_pos)
          (m n ω)
        else G.IsFed γ (ObservationData.ofCorpus
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) (n + 1)) n.succ_pos)
          (m n ω)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n =>
        cond cut
          (G.cutEmStep γ m0 (ObservationData.ofCorpus
            (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) (n + 1)) n.succ_pos)
            (m n ω))
          (G.emStep γ m0 (ObservationData.ofCorpus
            (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) (n + 1)) n.succ_pos)
            (m n ω)) R p) atTop
        (𝓝 (mstar R p)) := by
  filter_upwards [ae_tendsto_plugIn_of_any_base G s γ hadm cut mstar m0 hmstar P τ hdata]
    with ω hω R p
  refine ((tendsto_add_atTop_iff_nat 1).2 (hω R p)).congr fun n => ?_
  rw [arm_emStep_ofCorpus_eq_plugInEstimate G s γ hadm cut m0 _ n.succ_pos (m n ω) (hfed n ω)]

/-- **The rule counts grow linearly.** For independent draws from the law at a share vector `m*` of
an admissible grammar, on either arm, almost surely the rule count of the first `n` unweighted draws
divided by `n` converges at every rule to the expected uses of the rule,
`Σ_p drawnUses cut γ m* s R p`. -/
theorem ae_tendsto_ruleCount_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) : ∀ᵐ (ω :
    Ω) ∂P, ∀ (R : V), Filter.Tendsto (fun n ↦ (PricedGrammars.Skeleton.Corpus.ofSeq
    (fun i ↦ τ i ω) (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) n).ruleCount R / (↑n : ℝ)) Filter.atTop
    (nhds (∑ p, G.drawnUses cut γ mstar s R p)) := by
  filter_upwards [ae_tendsto_count_div_uses hadm cut hmstar hdata] with ω hω R
  simp_rw [Corpus.ruleCount_apply, Finset.sum_div]
  exact tendsto_finsetSum _ fun p _ => toReal_uses_drawnChart hadm cut hmstar R p ▸ hω R p

end Skeleton

end PricedGrammars

end StrongConsistency

/-! ### Limits with zero productions -/

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **Convergence of the count-system shares at an anchored flow.** At a strictly positive charge,
on either arm and for every base `m⁰`: let `N` conserve flow with root mass `r`, be anchored at `r`
and have positive mass at every rule (single productions may have count zero). If count vectors
`N_i`, divided by eventually positive numbers `a_i`, converge to `N` at every production, then the
count-system shares of `N_i` converge at every production to those of `N`. -/
theorem tendsto_countSystemShares_of_isAnchored (hγ : G.IsPositiveCharge γ) (cut : Bool)
    (m0 : G.ProdFun) {N : G.ProdFun} {r : V → ℝ} (hflow : G.ConservesFlow N r)
    (hanch : G.IsAnchored N r) (hmass : ∀ R, 0 < G.ruleMass N R) {ι : Type*} {l : Filter ι}
    {K : ι → G.ProdFun} {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i)
    (hK : ∀ R (p : G.Production R), Tendsto (fun i => K i R p / a i) l (𝓝 (N R p)))
    (R : V) (p : G.Production R) :
    Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (K i) R p) l
      (𝓝 ((G.cutIf cut).countSystemShares γ m0 N R p)) := by
  set H := G.cutIf cut with hH
  have hγH : H.IsPositiveCharge γ := hγ
  have hρ := H.spectralRadius_countMatrix_lt_one_of_anchored (conservesFlow_cutIf hflow cut)
    (isAnchored_cutIf hflow hanch cut)
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hx : 0 ≤ H.countSystemSolution γ N :=
    H.countSystemSolution_nonneg hN0 fun R p => (hγH R p).le
  have hcont := (contDiffAt_countSystemShares_of_ruleMass_pos (H := H) (k := 0) γ m0
    (N0 := fun b => N b.1 b.2) hmass hρ
    (fun R => (H.sum_mul_prodChargeFun_pos hγH hx hN0 (hmass R)).ne')).continuousAt
  have hz : Tendsto (fun i (b : Σ R : V, H.Production R) => K i b.1 b.2 / a i) l
      (𝓝 fun b => N b.1 b.2) := tendsto_pi_nhds.2 fun b => hK b.1 b.2
  have hlim := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hcont.tendsto.comp hz) R) p
  refine hlim.congr' ?_
  filter_upwards [ha] with i hi
  rw [countSystemShares_eq_countShareMap_div cut m0 (K i) hi]
  rfl

/-- **The limit is a closed share vector that attains the limit counts.** At an admissible grammar,
on either arm, with base shares `m⁰` a share vector: let `N` conserve flow with root mass one at
`s`, be anchored there and have positive mass at every rule. If count vectors `N_i`, divided by
eventually positive numbers `a_i`, converge to `N` at every production, then the count-system
shares of `N_i` converge at every production to a gated closed share vector `m` whose drawn rows
are `N(p)/N(R)` and whose law from `s` has the expected production uses `N`; the share of a
production is positive in the limit exactly when its count is. -/
theorem tendsto_countSystemShares_isGatedClosedShare (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hanch : G.IsAnchored N (Pi.single s 1))
    (hmass : ∀ R, 0 < G.ruleMass N R) {ι : Type*} {l : Filter ι} {K : ι → G.ProdFun} {a : ι → ℝ}
    (ha : ∀ᶠ i in l, 0 < a i)
    (hK : ∀ R (p : G.Production R), Tendsto (fun i => K i R p / a i) l (𝓝 (N R p))) :
    ∃ m : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m ∧
      (∀ R (p : G.Production R),
        Tendsto (fun i => (G.cutIf cut).countSystemShares γ m0 (K i) R p) l (𝓝 (m R p))) ∧
      (∀ R (p : G.Production R), G.drawnChart cut γ m R p = N R p / G.ruleMass N R) ∧
      (∀ R (p : G.Production R),
        ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ENNReal) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) ∧
      ∀ R (p : G.Production R), 0 < m R p ↔ 0 < N R p := by
  obtain ⟨-, hgated, hchart, -⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanch
  refine ⟨(G.cutIf cut).countSystemShares γ m0 N, hgated,
    tendsto_countSystemShares_of_isAnchored hadm.charge_pos cut m0 hflow hanch hmass ha hK,
    fun R p => hchart R (hmass R) p,
    lintegral_useCount_countSystemShares hadm cut hm0 hflow hanch, fun R p => ?_⟩
  have hγH : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  have hN0 : ∀ R (p : (G.cutIf cut).Production R), 0 ≤ N R p := hflow.count_nonneg
  have hx := (G.cutIf cut).countSystemSolution_nonneg hN0 (γ := γ) fun R p => (hγH R p).le
  exact ((G.cutIf cut).shareAtCounts_pos_iff hγH hm0 hx hN0 R p).trans
    ⟨fun h => h (hmass R), fun h _ => h⟩

end Skeleton

end PricedGrammars
