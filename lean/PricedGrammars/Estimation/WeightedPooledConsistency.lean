/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.Probability.WeightedSLLN
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.Classical.Probability.DeltaMethod
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Consistency of the pooled estimate on weighted corpora, from the weighted strong law for a
  per-tree statistic

Corpora may carry provenance weights `ω_i > 0` fixed independently of the derivations (a
deterministic sequence). Applied to a corpus of complete derivations, the weighted strong law of
`WeightedSLLN` (under uniform negligibility at rate `1/n`) makes the weighted corpus average of one
square-integrable per-tree statistic of finite expectation converge almost surely to its expectation
— the weighted mirror of `DerivationLaw.tendsto_derivStat_ae`. For independent draws from the law at
a share vector `m_true` of an admissible grammar, on either arm, the pooled estimate of the weighted
corpus of the first `n` draws then converges to `m_true`:

* in probability when the squared-weight ratio `Σ_{i<n} ω_i²/(Σ_{i<n} ω_i)²` tends to zero (the
  weak law by Chebyshev's inequality, with the variance of a weighted sum of independent terms);
* almost surely when `ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n` (the weighted strong law under a
  negligible rate).

## Main results

### A per-tree statistic

* `WeightedPooledConsistency.Weighted.strong_law_derivStat` — for independent derivations from a
  rule, each with law `p`, a statistic `χ` of finite expectation that is square-integrable in `ℝ`,
  and positive deterministic weights satisfying `ProbabilityTheory.NegligibleRate`, the weighted
  average `Σ_{i<n} wt i · χ(W i) / Σ_{i<n} wt i` converges almost surely to `𝔼_p χ`.
* `Skeleton.tendstoInMeasure_derivStat` — the weak law for a weighted derivation statistic,
  read from the weak law for weighted averages `ProbabilityTheory.tendstoInMeasure_weightedAverage`
  of `WeightedSLLN`.

### The pooled estimate

* `Skeleton.pooled_tendsto_of_stats` — the pooled estimate converges when the normalised
  corpus statistics do, on either arm.
* `Skeleton.memLp_two_corpusStats` — second moments of the corpus statistics.
* `Skeleton.aestronglyMeasurable_ofSeq` — measurability of functionals of the first draws.
* `Skeleton.negligibleRate_of_le` — the weight condition `ω_i/Σ_{j<n} ω_j ≤ C/n` gives the
  negligible-rate condition.
* `Skeleton.pooled_weighted_consistency` — both consistency statements (in probability
  through the coordinatewise criterion `MeasureTheory.tendstoInMeasure_pi` of
  `PricedGrammars.Classical.Probability.DeltaMethod`).

## Modeling decisions

* **Objects.** A grammar is a `Skeleton`; a corpus is a sequence of complete derivations
  from a rule, independent and each with one law `p` (a probability mass function on the
  derivations). Each derivation carries a deterministic positive weight `wt i`; the normaliser is
  the pooled weight `Budget.spend wt n`.
* **Statistics are `ℝ≥0∞`-valued** and read in `ℝ`; finiteness of the expectation and the second
  moment are explicit hypotheses of the per-tree law.
* **Convergence in probability through subsequences.** The corpus statistics converge in
  probability jointly; along any subsequence a further subsequence converges almost surely, the
  deterministic limit theorem applies along it, and this characterises convergence in probability
  of the estimate.
* **Weights are data, not rows.** The weights multiply the counts and subtree charges of the
  corpus; the estimate is read through the share map at counts with the from-zero solve of the
  shares.

## Scope

* Second moments are used throughout: the strong law of `WeightedSLLN` carries a second-moment
  hypothesis, inherited here as the `MemLp … 2` premise on a statistic (for the corpus statistics of
  the pooled estimate it holds at every proper subcritical law, by
  `Skeleton.memLp_two_corpusStats`). The first-moment case is not claimed.
* The weights are deterministic, which is stronger than "independent of the tree they weigh";
  weights computed from the data are not covered.
* Consistency only: no rate and no finite-sample bound is claimed. The ratio of two general
  statistics and weighted relative frequencies are not treated beyond the pooled estimate.

## Tags

strong law of large numbers, weighted average, per-tree statistic, pooled estimate, consistency,
provenance weight, skeleton
-/

@[expose] public section
section WeightedWalkStatistic

open scoped BigOperators Topology ENNReal

open Filter MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace WeightedPooledConsistency

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The weighted strong law for per-tree statistics -/

omit [DecidableEq V] in
/-- **The weighted corpus average of one per-tree statistic.** The weighted mirror of
`tendsto_derivStat_ae`: for independent draws from a derivation law and positive deterministic
weights uniformly negligible at rate `1/n`, the weighted average of a square-integrable statistic of
finite expectation converges almost surely to its expectation. -/
theorem Weighted.strong_law_derivStat {G : Skeleton V} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {R : V}
    (p : PMF (G.Derivation R)) (W : ℕ → Ω → G.Derivation R)
    (hlaw : ∀ i, HasLaw (W i) p.toMeasure P) (hindep : iIndepFun W P)
    (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤)
    (hsq : MemLp (fun w => (χ w).toReal) 2 p.toMeasure)
    {wt : ℕ → ℝ} {C : ℝ} (hw : ∀ i, 0 < wt i)
    (hrate : ProbabilityTheory.NegligibleRate wt C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, wt i * (χ (W i ω)).toReal)
          / Budget.spend wt n)
      atTop (𝓝 (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  have hgs : AEStronglyMeasurable g p.toMeasure :=
    hgm.stronglyMeasurable.aestronglyMeasurable
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hidW : ∀ i, IdentDistrib (W i) (W 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
      by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hmem : ∀ i, MemLp (X i) 2 P := by
    intro i
    have h0 : MemLp g 2 p.toMeasure := hsq
    rw [← (hlaw i).map_eq] at h0
    exact (memLp_map_measure_iff h0.1 (hlaw i).aemeasurable).mp h0
  have hmean : ∫ ω, X 0 ω ∂P = (PMF.expect p χ).toReal := by
    rw [hX, (hlaw 0).integral_comp hgs]
    exact PMF.integral_toReal p χ hχ
  have hSL := ProbabilityTheory.ae_tendsto_weightedAverage hw hrate hmem
    (fun i j hij => (hindep.indepFun hij).comp hgm hgm)
    (fun i => (hidW i).comp hgm)
  rw [hmean] at hSL
  exact hSL

end WeightedPooledConsistency

end PricedGrammars

end WeightedWalkStatistic

section PooledConsistency

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The weak law for a weighted derivation statistic.** For independent draws from a derivation
law, a square-integrable statistic of finite expectation and positive deterministic weights, the
weighted averages converge in probability to the expectation when the squared-weight ratio tends to
zero. -/
theorem tendstoInMeasure_derivStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : V} (p : PMF (G.Derivation R))
    (W : ℕ → Ω → G.Derivation R) (hlaw : ∀ i, HasLaw (W i) p.toMeasure P)
    (hindep : iIndepFun W P) (χ : G.Derivation R → ℝ≥0∞) (hχ : PMF.expect p χ ≠ ⊤)
    (hsq : MemLp (fun w => (χ w).toReal) 2 p.toMeasure) {wt : ℕ → ℝ} (hw : ∀ i, 0 < wt i)
    (hrat : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) /
      (∑ i ∈ Finset.range n, wt i) ^ 2) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => (∑ i ∈ Finset.range n, wt i * (χ (W i ω)).toReal) /
      ∑ i ∈ Finset.range n, wt i) atTop (fun _ => (PMF.expect p χ).toReal) := by
  set g : G.Derivation R → ℝ := fun w => (χ w).toReal with hg
  have hgm : Measurable g := Measurable.of_discrete
  have hgs : AEStronglyMeasurable g p.toMeasure :=
    hgm.stronglyMeasurable.aestronglyMeasurable
  set X : ℕ → Ω → ℝ := fun i => g ∘ W i with hX
  have hidW : ∀ i, IdentDistrib (W i) (W 0) P P := fun i =>
    ⟨(hlaw i).aemeasurable, (hlaw 0).aemeasurable,
      by rw [(hlaw i).map_eq, (hlaw 0).map_eq]⟩
  have hmem : ∀ i, MemLp (X i) 2 P := by
    intro i
    have h0 : MemLp g 2 p.toMeasure := hsq
    rw [← (hlaw i).map_eq] at h0
    exact (memLp_map_measure_iff h0.1 (hlaw i).aemeasurable).mp h0
  have hmean : ∫ ω, X 0 ω ∂P = (PMF.expect p χ).toReal := by
    rw [hX, (hlaw 0).integral_comp hgs]
    exact PMF.integral_toReal p χ hχ
  have h := ProbabilityTheory.tendstoInMeasure_weightedAverage hw hrat hmem
    (fun i j hij => (hindep.indepFun hij).comp hgm hgm) (fun i => (hidW i).comp hgm)
  rw [hmean] at h
  exact h

end Skeleton

namespace Skeleton

open DerivationLaw

section Pooled

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The pooled estimate converges when the corpus statistics do.** On an admissible grammar at a
share vector `m_true`, on either arm: if along a sequence of corpora the production counts, subtree
charges and piece charges, divided by a positive normaliser, converge to `v(R)·Q(p|R)`,
`v(S)·Γ̄^γ_Q(S)` and `v(S)·Γ̄^{γ,cut}_Q(S)` with `Q` the drawn rows at `m_true` and `v > 0`, then
the pooled estimate converges to `m_true`. -/
theorem pooled_tendsto_of_stats {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {c : ℕ → G.Corpus s} {a : ℕ → ℝ} (ha : ∀ᶠ k in atTop, 0 < a k) {v : V → ℝ}
    (hv : ∀ R, 0 < v R)
    (hc : ∀ R (p : G.Production R), Tendsto (fun k => (c k).count R p / a k) atTop
      (𝓝 (v R * G.drawnChart cut γ mstar R p)))
    (hT : ∀ S, Tendsto (fun k => (c k).subtreeCharge γ S / a k) atTop
      (𝓝 (v S * G.expectedCharge γ (G.drawnChart cut γ mstar) S)))
    (hTp : ∀ S, Tendsto (fun k => (c k).pieceSubtreeCharge γ S / a k) atTop
      (𝓝 (v S * (Condensation.cutGraph G).expectedCharge γ (G.drawnChart cut γ mstar) S))) :
    ∀ R (p : G.Production R), Tendsto (fun k => cond cut ((c k).cutPooledEstimate γ m0)
      ((c k).pooledEstimate γ m0) R p) atTop (𝓝 (mstar R p)) := by
  cases cut
  · exact (G.pooled_limits hadm.productive hadm.charge_pos hmstar m0 hv
      (N := fun k => (c k).count) (T := fun k => (c k).subtreeCharge γ) ha hc hT).2.2
  · exact ((Condensation.cutGraph G).pooled_limits
      (Condensation.cutGraph_productive G hadm.productive) (γ := γ) hadm.charge_pos hmstar m0 hv
      (N := fun k => (c k).count) (T := fun k => (c k).pieceSubtreeCharge γ) ha hc hTp).2.2

omit [DecidableEq V] in
/-- A bound of a charge: every value is at most the sum of the absolute values. -/
theorem le_sum_abs_charge (γ : G.ProdFun) (T : V) (q : G.Production T) :
    γ T q ≤ ∑ T', ∑ q' : G.Production T', |γ T' q'| :=
  (le_abs_self _).trans ((Finset.single_le_sum (f := fun q' => |γ T q'|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans (Finset.single_le_sum
      (f := fun T' => ∑ q' : G.Production T', |γ T' q'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ T)))

/-- **Second moments of the corpus statistics.** Under the derivation law of a proper subcritical
assignment on a grammar, the production counts, the subtree charge and the piece charge
of a derivation are square integrable. -/
theorem memLp_two_corpusStats {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V)
    (γ : G.ProdFun) :
    (∀ R (p : G.Production R), MemLp (fun w => (derivProductionCount G p w).toReal) 2
      (derivPMF (ResidualLedger.lawOf G Q) hL s).toMeasure) ∧
    (∀ S, MemLp (fun w => (derivFringeTotal (G.accumulatedCharge γ) S w).toReal) 2
      (derivPMF (ResidualLedger.lawOf G Q) hL s).toMeasure) ∧
    (∀ S, MemLp (fun w => (derivFringeTotal (G.pieceAccumulatedCharge γ) S w).toReal) 2
      (derivPMF (ResidualLedger.lawOf G Q) hL s).toMeasure) := by
  have hsub : G.IsSubcriticalLaw Q := isSubcriticalLaw_of_isSubcritical_lawOf hQ hL
  rw [← G.derivationMeasure_eq_toMeasure_derivPMF hQ hsub s]
  have hc := le_sum_abs_charge γ
  refine ⟨fun R p => memLp_two_of_le_pow_size hQ hsub (c := 1) 1 fun w => ?_,
    fun S => memLp_two_of_le_pow_size hQ hsub (c := ∑ T', ∑ q' : G.Production T', |γ T' q'|) 2
      fun w => ?_,
    fun S => memLp_two_of_le_pow_size hQ hsub (c := ∑ T', ∑ q' : G.Production T', |γ T' q'|) 2
      fun w => ?_⟩
  · rw [ENNReal.ofReal_one, one_mul, pow_one]
    exact derivProductionCount_le_size p w
  · refine derivFringeTotal_le_sq_size hc (fun T u => ?_) S w
    rw [accumulatedCharge_eq_derivAccum]
  · exact derivFringeTotal_le_sq_size hc (pieceAccumulatedCharge_le γ) S w

omit [DecidableEq V] in
/-- **Functionals of the first `n` draws are measurable.** Any real functional of the corpus of the
first `n` draws of a sequence of almost-everywhere measurable random derivations is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_ofSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : V}
    (τ : ℕ → Ω → G.Derivation s) (hτ : ∀ i, AEMeasurable (τ i) P) (wt : ℕ → ℝ)
    (hwt : ∀ i, 0 < wt i) (n : ℕ) (F : G.Corpus s → ℝ) :
    AEStronglyMeasurable (fun ω => F (Corpus.ofSeq (fun i => τ i ω) wt hwt n)) P := by
  have h : (fun ω => F (Corpus.ofSeq (fun i => τ i ω) wt hwt n)) =
      (fun x : Fin n → G.Derivation s => F ⟨n, x, fun i => wt i, fun i => hwt i⟩) ∘
        (fun ω (i : Fin n) => τ i ω) := rfl
  rw [h]
  exact ((measurable_of_countable
    (fun x : Fin n → G.Derivation s => F ⟨n, x, fun i => wt i, fun i => hwt i⟩)).comp_aemeasurable
    (aemeasurable_pi_lambda (fun ω (i : Fin n) => τ i ω) fun i => hτ i)).aestronglyMeasurable

/-- For positive weights, the condition `ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n` gives the
negligible-rate condition with the constant `C`. -/
theorem negligibleRate_of_le {wt : ℕ → ℝ} (hwt : ∀ i, 0 < wt i) {C : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) :
    ProbabilityTheory.NegligibleRate wt C := by
  intro n i hi
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i) hi
  have hW : 0 < ∑ j ∈ Finset.range n, wt j :=
    Finset.sum_pos (fun j _ => hwt j) (Finset.nonempty_range_iff.mpr hn.ne')
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := h n hn i hi
  rw [div_le_div_iff₀ hW hnr] at this
  change (n : ℝ) * wt i ≤ C * ∑ j ∈ Finset.range n, wt j
  linarith

/-- **Consistency of the pooled estimate on weighted corpora, on either arm.** For independent draws
from the law at a share vector `m_true` of an admissible grammar, and positive provenance weights
independent of the draws (a deterministic sequence), the pooled estimates of the weighted corpora of
the first `n` draws converge to `m_true`: in probability when `Σ_{i<n} ω_i²/(Σ_{i<n} ω_i)² → 0`, and
almost surely when `ω_i/Σ_{j<n} ω_j ≤ C/n` for all `i < n`. -/
theorem pooled_weighted_consistency (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar m0 : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → G.Derivation s) (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    (Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, wt i ^ 2) / (∑ i ∈ Finset.range n, wt i) ^ 2)
        atTop (𝓝 0) →
      ∀ R (p : G.Production R), TendstoInMeasure P
        (fun n ω => cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPooledEstimate γ m0)
          ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).pooledEstimate γ m0) R p)
        atTop (fun _ => mstar R p)) ∧
    ((∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ i < n, wt i / ∑ j ∈ Finset.range n, wt j ≤ C / n) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n =>
            cond cut ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).cutPooledEstimate γ m0)
              ((Corpus.ofSeq (fun i => τ i ω) wt hwt n).pooledEstimate γ m0) R p)
          atTop (𝓝 (mstar R p))) := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  set Q := G.drawnChart cut γ mstar with hQdef
  set μ := derivPMF (ResidualLedger.lawOf G Q) hL s with hμ
  set v : V → ℝ := fun R => (PMF.expect μ (fun w => derivVisits G w R)).toReal with hv_def
  have hv : ∀ R, 0 < v R := fun R => ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ hpos hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hadm.charge_pos R p).le
  -- the expectations of the three statistics
  have e1 : ∀ R (p : G.Production R),
      (PMF.expect μ (fun w => derivProductionCount G p w)).toReal = v R * Q R p := fun R p => by
    rw [expect_derivProductionCount_eq hQ hL s p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hQ.1 R p)]
  have e2 : ∀ S, (PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w)).toReal =
      v S * G.expectedCharge γ Q S := fun S => by
    rw [expect_derivFringeTotal_accumulatedCharge hQ hL hγ0 s S, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg
          hadm.charge_pos hQ.1 S)]
  have e3 : ∀ S, (PMF.expect μ
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w)).toReal =
      v S * (Condensation.cutGraph G).expectedCharge γ Q S := fun S => by
    rw [expect_derivFringeTotal_pieceAccumulatedCharge hQ hL hγ0 s S, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg (G :=
          Condensation.cutGraph G)
        hadm.charge_pos hQ.1 S)]
  have f1 : ∀ R (p : G.Production R), PMF.expect μ (fun w => derivProductionCount G p w) ≠ ⊤ :=
    fun R p => expect_derivProductionCount_ne_top hQ hL s p
  have f2 : ∀ S, PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) ≠ ⊤ :=
    fun S => by
      rw [expect_derivFringeTotal_accumulatedCharge hQ hL hγ0 s S]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
  have f3 : ∀ S, PMF.expect μ (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) ≠ ⊤ :=
    fun S => by
      rw [expect_derivFringeTotal_pieceAccumulatedCharge hQ hL hγ0 s S]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S)
        ENNReal.ofReal_ne_top
  obtain ⟨m1, m2, m3⟩ := memLp_two_corpusStats hQ hL s γ
  -- the corpus statistics as weighted averages
  have hcnt : ∀ ω n R (p : G.Production R), (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p /
      ∑ i ∈ Finset.range n, wt i = (∑ i ∈ Finset.range n,
        wt i * (derivProductionCount G p (τ i ω)).toReal) / ∑ i ∈ Finset.range n, wt i :=
    fun ω n R p => by rw [Corpus.ofSeq_count]
  have hsubt : ∀ ω n S, (Corpus.ofSeq (fun i => τ i ω) wt hwt n).subtreeCharge γ S /
      ∑ i ∈ Finset.range n, wt i = (∑ i ∈ Finset.range n,
        wt i * (derivFringeTotal (G.accumulatedCharge γ) S (τ i ω)).toReal) /
          ∑ i ∈ Finset.range n, wt i :=
    fun ω n S => by rw [Corpus.ofSeq_subtreeCharge]
  have hpc : ∀ ω n S, (Corpus.ofSeq (fun i => τ i ω) wt hwt n).pieceSubtreeCharge γ S /
      ∑ i ∈ Finset.range n, wt i = (∑ i ∈ Finset.range n,
        wt i * (derivFringeTotal (G.pieceAccumulatedCharge γ) S (τ i ω)).toReal) /
          ∑ i ∈ Finset.range n, wt i :=
    fun ω n S => by rw [Corpus.ofSeq_pieceSubtreeCharge]
  have hWpos : ∀ n : ℕ, 0 < n → 0 < ∑ i ∈ Finset.range n, wt i := fun n hn =>
    Finset.sum_pos (fun i _ => hwt i) (Finset.nonempty_range_iff.mpr hn.ne')
  constructor
  · intro hrat R p
    rw [exists_seq_tendstoInMeasure_atTop_iff fun n => aestronglyMeasurable_ofSeq τ
      (fun i => (hlaw i).aemeasurable) wt hwt n
      (fun c => cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0) R p)]
    intro ns hns
    -- the vector of normalised corpus statistics and its limit
    let Y : ℕ → Ω → ((Σ R, G.Production R) ⊕ (V ⊕ V)) → ℝ := fun n ω =>
      Sum.elim (fun x : Σ R, G.Production R =>
          (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count x.1 x.2 / ∑ i ∈ Finset.range n, wt i)
        (Sum.elim (fun S => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).subtreeCharge γ S /
            ∑ i ∈ Finset.range n, wt i)
          (fun S => (Corpus.ofSeq (fun i => τ i ω) wt hwt n).pieceSubtreeCharge γ S /
            ∑ i ∈ Finset.range n, wt i))
    let y : ((Σ R, G.Production R) ⊕ (V ⊕ V)) → ℝ :=
      Sum.elim (fun x : Σ R, G.Production R => v x.1 * Q x.1 x.2)
        (Sum.elim (fun S => v S * G.expectedCharge γ Q S)
          (fun S => v S * (Condensation.cutGraph G).expectedCharge γ Q S))
    have hY : TendstoInMeasure P Y atTop (fun _ => y) := by
      refine tendstoInMeasure_pi fun k => ?_
      rcases k with ⟨R', p'⟩ | S | S
      · have h := tendstoInMeasure_derivStat μ τ hlaw hind
          (fun w => derivProductionCount G p' w) (f1 R' p') (m1 R' p') hwt hrat
        rw [e1 R' p'] at h
        have heq : (fun n ω => Y n ω (Sum.inl ⟨R', p'⟩)) = fun n ω =>
            (∑ i ∈ Finset.range n, wt i * (derivProductionCount G p' (τ i ω)).toReal) /
              ∑ i ∈ Finset.range n, wt i := funext fun n => funext fun ω => hcnt ω n R' p'
        rw [heq]
        exact h
      · have h := tendstoInMeasure_derivStat μ τ hlaw hind
          (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) (f2 S) (m2 S) hwt hrat
        rw [e2 S] at h
        have heq : (fun n ω => Y n ω (Sum.inr (Sum.inl S))) = fun n ω =>
            (∑ i ∈ Finset.range n,
              wt i * (derivFringeTotal (G.accumulatedCharge γ) S (τ i ω)).toReal) /
                ∑ i ∈ Finset.range n, wt i := funext fun n => funext fun ω => hsubt ω n S
        rw [heq]
        exact h
      · have h := tendstoInMeasure_derivStat μ τ hlaw hind
          (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) (f3 S) (m3 S) hwt hrat
        rw [e3 S] at h
        have heq : (fun n ω => Y n ω (Sum.inr (Sum.inr S))) = fun n ω =>
            (∑ i ∈ Finset.range n,
              wt i * (derivFringeTotal (G.pieceAccumulatedCharge γ) S (τ i ω)).toReal) /
                ∑ i ∈ Finset.range n, wt i := funext fun n => funext fun ω => hpc ω n S
        rw [heq]
        exact h
    have hsubseq : TendstoInMeasure P (fun n => Y (ns n)) atTop (fun _ => y) :=
      fun ε hε => (hY ε hε).comp hns.tendsto_atTop
    obtain ⟨ns', hns', hae⟩ := hsubseq.exists_seq_tendsto_ae
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hae] with ω hω
    have hk : ∀ k, Tendsto (fun i => Y (ns (ns' i)) ω k) atTop (𝓝 (y k)) := fun k =>
      ((continuous_apply k).tendsto _).comp hω
    have ha : ∀ᶠ i in atTop, 0 < ∑ j ∈ Finset.range (ns (ns' i)), wt j :=
      ((hns.comp hns').tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
        fun i hi => hWpos _ hi
    exact pooled_tendsto_of_stats hadm cut hmstar m0
      (c := fun i => Corpus.ofSeq (fun j => τ j ω) wt hwt (ns (ns' i))) ha hv
      (fun R' p' => hk (Sum.inl ⟨R', p'⟩)) (fun S => hk (Sum.inr (Sum.inl S)))
      (fun S => hk (Sum.inr (Sum.inr S))) R p
  · rintro ⟨C, hC⟩
    have hrate := negligibleRate_of_le hwt hC
    have a1 : ∀ R (p : G.Production R), ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
        atTop (𝓝 (v R * Q R p)) := fun R p => by
      filter_upwards [WeightedPooledConsistency.Weighted.strong_law_derivStat μ τ hlaw hind
        (fun w => derivProductionCount G p w) (f1 R p) (m1 R p) hwt hrate] with ω hω
      rw [e1] at hω
      simpa only [hcnt, Budget.spend] using hω
    have a2 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).subtreeCharge γ S / ∑ i ∈ Finset.range n, wt i)
        atTop (𝓝 (v S * G.expectedCharge γ Q S)) := fun S => by
      filter_upwards [WeightedPooledConsistency.Weighted.strong_law_derivStat μ τ hlaw hind
        (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) (f2 S) (m2 S) hwt hrate]
        with ω hω
      rw [e2] at hω
      simpa only [hsubt, Budget.spend] using hω
    have a3 : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).pieceSubtreeCharge γ S /
          ∑ i ∈ Finset.range n, wt i)
        atTop (𝓝 (v S * (Condensation.cutGraph G).expectedCharge γ Q S)) := fun S => by
      filter_upwards [WeightedPooledConsistency.Weighted.strong_law_derivStat μ τ hlaw hind
        (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) (f3 S) (m3 S) hwt hrate]
        with ω hω
      rw [e3] at hω
      simpa only [hpc, Budget.spend] using hω
    have a1' : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) wt hwt n).count R p / ∑ i ∈ Finset.range n, wt i)
        atTop (𝓝 (v R * Q R p)) := ae_all_iff.mpr fun R => ae_all_iff.mpr (a1 R)
    filter_upwards [a1', ae_all_iff.mpr a2, ae_all_iff.mpr a3] with ω h1 h2 h3
    exact pooled_tendsto_of_stats hadm cut hmstar m0
      ((eventually_gt_atTop 0).mono hWpos) hv h1 h2 h3

end Pooled

end Skeleton

end PricedGrammars

end PooledConsistency
