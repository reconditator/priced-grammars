/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ForestNodeSums
public import PricedGrammars.Countable.IndependentDrawsCountSystem
public import PricedGrammars.Countable.ReadOff
import Mathlib.Probability.Independence.Integration
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.NonnegKernel.ConvergenceNormSemicontinuity
import PricedGrammars.Classical.Probability.ReverseSupermartingaleLimit
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.IndependentDrawsPlugIn
import PricedGrammars.Countable.IndependentDrawsVisitAverages
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Countable.PooledPart

/-!
# The pooled estimate in the mean and in probability

Draw finished derivations independently from a law that finishes from the start, at a charge
positive on every production. At every visited rule of finite expected charge the pooled estimate is
consistent in probability, with no hypothesis on the references of the rule nor on the expected
charge from the start. Given the counts of the draws, the average of the pooled production charges
over the visits to the rule has a mean of at most the least solution of the count system, and the
mean of that solution is at most the expected charge. Almost surely the lower limit of the average
is at least the expected charge, and so it converges in the mean.

## Main results

* `CountableSkeleton.setLIntegral_sum_nodeSum_drawCounts` — the node sums of the draws over the
  event that they have given counts.
* `CountableSkeleton.lintegral_tsum_countFreq_mul_pooledProdCharge_le` — the average pooled
  production charge has a mean of at most that of the least solution of the count system.
* `CountableSkeleton.tendsto_lintegral_tsum_countFreq_mul_pooledProdCharge` — the average pooled
  production charge at a visited rule of finite expected charge converges in the mean to the
  expected charge.
* `CountableSkeleton.tendstoInMeasure_pooledEstimate` — the pooled estimate at such a rule converges
  in probability to the exact read-off at every production.

## Modeling decisions

* The draws are jointly independent, each with the law `CountableSkeleton.derivPMF` of `Q`; the
  corpora are the unweighted `CountableSkeleton.Corpus.ofSeq`; the charge is positive.
* The distance of two values of `[0, ∞]` is the sum of the two truncated differences.
* The average pooled production charge at a rule is the average over its visits of the pooled
  production charge, the charge of the production plus the pooled subtree charges of its
  references, as in the denominator of the pooled estimate.

## Scope

* In the two convergence statements the rule is visited from the start and has finite expected
  charge; the first two results hold at every rule.
* Almost sure convergence of the pooled estimate is not stated here.

## Tags

pooled estimate, consistency in probability, convergence in the mean, count system
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset MvPowerSeries
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open IntegerCounts

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))

variable (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

/-- **The node sums of the draws over the event that they have given counts** are a coefficient of
the node-sum series of a forest of derivations with `n` trees from the start. Here the draws are
jointly independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem setLIntegral_sum_nodeSum_drawCounts (r : ∀ R, G.Derivation R → ℝ≥0∞) (n : ℕ)
    (N : G.IntegerCounts) :
    ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) n = N}, ∑ i ∈ range n, (Y i ω).nodeSum r ∂P =
      coeff N (nodeSumSeries Q.rows r (Finsupp.single s n)) := by
  classical
  induction n generalizing N with
  | zero => simp [nodeSumSeries_zero]
  | succ n ih =>
    set A : G.IntegerCounts × G.IntegerCounts → Set Ω := fun x =>
      {ω | drawCounts (fun i => Y i ω) n = x.2} ∩ {ω | (Y n ω).useVector = x.1} with hA
    have hBm : ∀ M, MeasurableSet {ω | (Y n ω).useVector = M} := fun M =>
      hm n (Derivation.measurableSet {τ | τ.useVector = M})
    have hAm : ∀ x, MeasurableSet (A x) := fun x =>
      (measurableSet_drawCounts_eq hm n x.2).inter (hBm x.1)
    have hU : {ω | drawCounts (fun i => Y i ω) (n + 1) = N} = ⋃ x ∈ antidiagonal N, A x := by
      ext ω
      simp only [Set.mem_iUnion, hA, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_antidiagonal,
        exists_prop, drawCounts, sum_range_succ]
      constructor
      · intro h
        exact ⟨((Y n ω).useVector, ∑ i ∈ range n, (Y i ω).useVector),
          by rw [← h, add_comm], rfl, rfl⟩
      · rintro ⟨x, hx, h1, h2⟩
        rw [h1, h2, add_comm, hx]
    have hdisj : Set.PairwiseDisjoint (↑(antidiagonal N)) A := fun x _ y _ hxy =>
      Set.disjoint_left.2 fun ω h1 h2 =>
        hxy (Prod.ext (h1.2.symm.trans h2.2) (h1.1.symm.trans h2.1))
    -- a function of the first draws times a function of the next one
    have hprod : ∀ (g : (Fin n → G.Derivation s) → ℝ≥0∞) (h : G.Derivation s → ℝ≥0∞),
        ∫⁻ ω, g (fun i => Y i ω) * h (Y n ω) ∂P =
          (∫⁻ ω, g (fun i => Y i ω) ∂P) * ∫⁻ ω, h (Y n ω) ∂P := fun g h => by
      have hI := (indepFun_fin_tail hm hind n).comp (measurable_of_countable g)
        ((Measurable.of_discrete (f := h)).comp (measurable_pi_apply 0))
      exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        ((measurable_of_countable g).comp (measurable_pi_iff.2 fun i : Fin n => hm i))
        (Measurable.of_discrete.comp (hm n)) hI
    have hlast : ∀ (M : G.IntegerCounts) (h : G.Derivation s → ℝ≥0∞),
        ∫⁻ ω, (if (Y n ω).useVector = M then h (Y n ω) else 0) ∂P =
          coeff M (ENNReal.statisticSeries (fun τ : G.Derivation s => G.derivMass Q.rows τ * h τ)
            Derivation.useVector) := fun M h => by
      have h1 := (hlaw n).lintegral_comp
        (f := fun τ : G.Derivation s => if τ.useVector = M then h τ else 0)
        Measurable.of_discrete.aemeasurable
      refine h1.trans ?_
      rw [ENNReal.coeff_statisticSeries, lintegral_countable']
      refine tsum_congr fun τ => ?_
      rw [PMF.toMeasure_apply_singleton _ _ (Derivation.measurableSet _), mul_comm, mul_ite,
        mul_zero]
      rfl
    have hterm : ∀ x, ∫⁻ ω in A x, ∑ i ∈ range (n + 1), (Y i ω).nodeSum r ∂P =
        coeff x.1 (countSeries Q.rows s) *
          coeff x.2 (nodeSumSeries Q.rows r (Finsupp.single s n)) +
        coeff x.1 (nodeSumSeries Q.rows r (Finsupp.single s 1)) *
          coeff x.2 (forestSeries Q.rows (Finsupp.single s n)) := fun x => by
      have hsum : ∀ ω, ∑ i ∈ range n, (Y i ω).nodeSum r = ∑ i : Fin n, (Y i ω).nodeSum r :=
        fun ω => Finset.sum_range fun i => (Y i ω).nodeSum r
      have hD : ∀ ω, drawCounts (fun i => Y i ω) n = ∑ i : Fin n, (Y i ω).useVector :=
        fun ω => Finset.sum_range fun i => (Y i ω).useVector
      have e1 := hprod (fun u => if ∑ i, (u i).useVector = x.2 then ∑ i, (u i).nodeSum r else 0)
        (fun τ => if τ.useVector = x.1 then 1 else 0)
      have e2 := hprod (fun u => if ∑ i, (u i).useVector = x.2 then 1 else 0)
        (fun τ => if τ.useVector = x.1 then τ.nodeSum r else 0)
      have e3 : ∫⁻ ω, (if ∑ i : Fin n, (Y i ω).useVector = x.2 then
          ∑ i : Fin n, (Y i ω).nodeSum r else 0) ∂P =
            coeff x.2 (nodeSumSeries Q.rows r (Finsupp.single s n)) := by
        rw [← ih x.2, ← lintegral_indicator (measurableSet_drawCounts_eq hm n x.2)]
        exact lintegral_congr fun ω => by
          rw [← hD, ← hsum, Set.indicator_apply]
          exact if_congr Iff.rfl rfl rfl
      have e4 : ∫⁻ ω, (if ∑ i : Fin n, (Y i ω).useVector = x.2 then 1 else 0) ∂P =
            coeff x.2 (forestSeries Q.rows (Finsupp.single s n)) := by
        rw [← measure_drawCounts_eq Q hs hm hlaw hind n x.2,
          ← lintegral_indicator_one (measurableSet_drawCounts_eq hm n x.2)]
        exact lintegral_congr fun ω => by
          rw [← hD, Set.indicator_apply]
          exact if_congr Iff.rfl rfl rfl
      rw [e3, hlast x.1 fun _ => 1] at e1
      rw [e4, hlast x.1 fun τ => τ.nodeSum r] at e2
      simp only [mul_one] at e1
      rw [nodeSumSeries_single, mul_comm (coeff x.1 (countSeries Q.rows s)),
        mul_comm _ (coeff x.2 (forestSeries Q.rows _)), countSeries, ← e1, ← e2,
        ← lintegral_indicator (hAm x), ← lintegral_add_left]
      · refine lintegral_congr fun ω => ?_
        rw [Set.indicator_apply]
        simp only [hA, Set.mem_inter_iff, Set.mem_ofPred_eq, hD, sum_range_succ, hsum]
        by_cases h1 : ∑ i : Fin n, (Y i ω).useVector = x.2 <;>
          by_cases h2 : (Y n ω).useVector = x.1 <;> simp [h1, h2]
      · exact ((measurable_of_countable fun u : Fin n → G.Derivation s =>
          if ∑ i, (u i).useVector = x.2 then ∑ i, (u i).nodeSum r else 0).comp
            (measurable_pi_iff.2 fun i : Fin n => hm i)).mul
              ((Measurable.of_discrete (f := fun τ : G.Derivation s =>
                if τ.useVector = x.1 then (1 : ℝ≥0∞) else 0)).comp (hm n))
    rw [hU, lintegral_biUnion_finset hdisj fun x _ => hAm x,
      Finset.sum_congr rfl fun x _ => hterm x, add_comm n 1, Finsupp.single_add,
      nodeSumSeries_add, ← pow_one (countSeries Q.rows s),
      ← forestSeries_single Q.rows s 1, map_add,
      coeff_mul, coeff_mul, Finset.sum_add_distrib]

/-- **The average pooled production charge has a mean of at most that of the solution**: at every
rule, the average of the pooled production charges over the visits in the first `n` draws has a mean
of at most that of the least solution of the count system of these draws. Here the draws are jointly
independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem lintegral_tsum_countFreq_mul_pooledProdCharge_le (γ : ∀ R, G.Production R → ℝ≥0) (R : V)
    (n : ℕ) :
    ∫⁻ ω, ∑' p, G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p ∂P ≤
      ∫⁻ ω, G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R ∂P := by
  classical
  set T : Set G.IntegerCounts := Set.range fun u : Fin n → G.Derivation s => ∑ i, (u i).useVector
  have hT : Countable T := (Set.countable_range _).to_subtype
  have hU : (Set.univ : Set Ω) = ⋃ N : T, {ω | drawCounts (fun i => Y i ω) n = N} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨⟨_, fun i => Y i ω, rfl⟩, Finset.sum_range fun i => (Y i ω).useVector⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun N : T =>
      {ω | drawCounts (fun i => Y i ω) n = N}) := fun N M hNM =>
    Set.disjoint_left.2 fun ω h1 h2 => hNM (Subtype.ext (h1.symm.trans h2))
  rw [← setLIntegral_univ, ← setLIntegral_univ (μ := P)
    (f := fun ω => G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R), hU,
    lintegral_iUnion (fun N : T => measurableSet_drawCounts_eq hm n N) hdisj,
    lintegral_iUnion (fun N : T => measurableSet_drawCounts_eq hm n N) hdisj]
  refine ENNReal.tsum_le_tsum fun N => ?_
  obtain ⟨N', hN'⟩ := N
  change ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) n = N'}, _ ∂P ≤
    ∫⁻ ω in {ω | drawCounts (fun i => Y i ω) n = N'}, _ ∂P
  have hmeas := measurableSet_drawCounts_eq hm n N'
  set E := {ω | drawCounts (fun i => Y i ω) n = N'} with hE
  set r : V → ∀ R, G.Derivation R → ℝ≥0∞ := fun S T σ =>
    if T = S then σ.accumulatedCharge γ else 0 with hr
  -- the referenced rules are finitely many
  set F : Finset V := (N'.split R).support.biUnion fun p => (G.mult R p).support
  have hF : ∀ S ∉ F, G.countKernel N'.toCounts R S = 0 := fun S hS => by
    refine ENNReal.tsum_eq_zero.2 fun p => ?_
    by_cases hp : N' ⟨R, p⟩ = 0
    · rw [countFreq_apply]
      simp [toCounts, hp]
    · have h0 : G.mult R p S = 0 := by
        by_contra hne
        exact hS (Finset.mem_biUnion.2 ⟨p, mem_support_split.2 hp, Finsupp.mem_support_iff.2 hne⟩)
      rw [h0, Nat.cast_zero, mul_zero]
  have hval : ∀ ω ∈ E, ∑' p, G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
      (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p =
      G.chargePerNode γ (G.countFreq N'.toCounts) R + ∑ S ∈ F, G.countKernel N'.toCounts R S *
        ((N'.visits S : ℝ≥0∞)⁻¹ * ∑ i ∈ range n, (Y i ω).nodeSum (r S)) := fun ω hω => by
    have hc : (Corpus.ofSeq (fun i => Y i ω) n).count = N'.toCounts := by
      rw [← toCounts_drawCounts]
      exact congrArg toCounts hω
    rw [Corpus.tsum_countFreq_mul_pooledProdCharge, Corpus.pooledPart, tsum_univ fun S =>
      G.countKernel (Corpus.ofSeq (fun i => Y i ω) n).count R S *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ S, hc,
      tsum_eq_sum fun S hS => by rw [hF S hS, zero_mul]]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    have hv : (Corpus.ofSeq (fun i => Y i ω) n).ruleCount S = N'.visits S := by
      rw [← ruleMass_toCounts, ← hc]
      rfl
    rw [Corpus.pooledCharge, hv, Corpus.ofSeq_subtreeCharge, div_eq_mul_inv, mul_comm]
    rfl
  rw [setLIntegral_congr_fun hmeas hval, setLIntegral_congr_fun
    (f := fun ω => G.countSystemSolution γ (Corpus.ofSeq (fun i => Y i ω) n).count R)
    (g := fun _ => G.countSystemSolution γ N'.toCounts R) hmeas fun ω hω => ?_, setLIntegral_const,
    lintegral_add_left measurable_const, setLIntegral_const, lintegral_finsetSum]
  · have hS : ∀ S ∈ F, ∫⁻ ω in E, G.countKernel N'.toCounts R S * ((N'.visits S : ℝ≥0∞)⁻¹ *
        ∑ i ∈ range n, (Y i ω).nodeSum (r S)) ∂P ≤
        G.countKernel N'.toCounts R S * G.countSystemSolution γ N'.toCounts S * P E :=
      fun S _ => by
        have hYm : Measurable fun ω => ∑ i ∈ range n, (Y i ω).nodeSum (r S) :=
          Finset.measurable_sum _ fun i _ => Measurable.of_discrete.comp (hm i)
        rw [lintegral_const_mul _ (hYm.const_mul _), lintegral_const_mul _ hYm, mul_assoc,
          setLIntegral_sum_nodeSum_drawCounts Q hs hm hlaw hind]
        refine mul_le_mul_right ((mul_le_mul_right (coeff_nodeSumSeries_subtreeCharge_le
          Q.rows_ne_top γ N' (Finsupp.single s n) S) _).trans ?_) _
        rw [← measure_drawCounts_eq Q hs hm hlaw hind n N', ← mul_assoc]
        exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)
    refine (add_le_add le_rfl (Finset.sum_le_sum hS)).trans ?_
    rw [← Finset.sum_mul, ← add_mul]
    refine mul_le_mul_left ?_ _
    conv_rhs => rw [countSystemSolution, expectedCharge_eq, Pi.add_apply]
    exact add_le_add le_rfl (ENNReal.sum_le_tsum F)
  · exact fun S _ => ((Finset.measurable_sum _ fun i _ =>
      Measurable.of_discrete.comp (hm i)).const_mul _).const_mul _
  · refine (congrArg (fun N => G.countSystemSolution γ N R)
      (toCounts_drawCounts (fun i => Y i ω) n).symm).trans ?_
    exact congrArg (fun M : G.IntegerCounts => G.countSystemSolution γ M.toCounts R) hω

variable {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
include hγ hv hfin

/-- **The average pooled production charge converges in the mean at every visited rule of finite
expected charge**: the average of the pooled production charges over the visits to `R` in the first
`n` draws tends in the mean to the expected charge, with no hypothesis on the references of `R` nor
on the expected charge from the start. Here the charge is positive on every production, and the
draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes from
`s`. -/
theorem tendsto_lintegral_tsum_countFreq_mul_pooledProdCharge :
    Tendsto (fun n : ℕ => ∫⁻ ω, ((∑' p, G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p - G.expectedCharge γ Q.rows R) +
      (G.expectedCharge γ Q.rows R - ∑' p, G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
        (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p)) ∂P) atTop (𝓝 0) := by
  refine ENNReal.tendsto_lintegral_dist_of_le_liminf (fun n => measurable_ofSeq hm n fun c =>
    ∑' p, G.countFreq c.count R p * c.pooledProdCharge γ R p) hfin (fun n => ?_) ?_
  · refine (lintegral_tsum_countFreq_mul_pooledProdCharge_le Q hs hm hlaw hind γ R n).trans ?_
    simp_rw [← toCounts_drawCounts]
    exact lintegral_countSystemSolution_drawCounts_le Q hs hm hlaw hind γ hv n
  · filter_upwards [ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin] with ω h
    simp_rw [Corpus.tsum_countFreq_mul_pooledProdCharge]
    rw [expectedCharge_eq_add_tsum_meanMatrix_mul]
    refine le_trans (add_le_add h.2.1.liminf_eq.ge ?_) (ENNReal.liminf_add_liminf_le _ _)
    exact (ENNReal.tsum_le_tsum fun S : (Set.univ : Set V) =>
      (h.2.2 S).1.liminf_eq.ge).trans (ENNReal.tsum_liminf_le_liminf_tsum _)

/-- **The pooled estimate converges in probability at every visited rule of finite expected
charge**, to the exact read-off at every production, at any base shares, with no hypothesis on the
references of the rule nor on the expected charge from the start. The estimate and its limit are
read as real numbers. Here the charge is positive on every production, and the draws are jointly
independent derivations from `s`, each with the law of `Q`, which finishes from `s`. -/
theorem tendstoInMeasure_pooledEstimate (m0 : ∀ R, G.Production R → ℝ≥0∞) (p : G.Production R) :
    TendstoInMeasure P (fun n ω =>
      ((Corpus.ofSeq (fun i => Y i ω) n).pooledEstimate γ m0 R p).toReal) atTop
      fun _ => (G.chartInv γ Q R p).toReal := by
  set X : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' p,
    G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R p *
      (Corpus.ofSeq (fun i => Y i ω) n).pooledProdCharge γ R p with hX
  set g := G.expectedCharge γ Q.rows R with hg
  have hXm : ∀ n, Measurable (X n) := fun n => measurable_ofSeq hm n fun c =>
    ∑' p, G.countFreq c.count R p * c.pooledProdCharge γ R p
  have hW := tendsto_lintegral_tsum_countFreq_mul_pooledProdCharge Q hs hm hlaw hind hγ hv hfin
  have hWm : ∀ n, Measurable fun ω => (X n ω - g) + (g - X n ω) := fun n =>
    ((hXm n).sub measurable_const).add (measurable_const.sub (hXm n))
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (measurable_ofSeq hm n fun c => c.pooledEstimate γ m0 R p).ennreal_toReal.aestronglyMeasurable]
  intro ns hns
  -- along a subsequence the distances of these averages have summable means
  obtain ⟨ns', hns', hle⟩ := extraction_forall_of_eventually'
    (P := fun k m => ∫⁻ ω, ((X (ns m) ω - g) + (g - X (ns m) ω)) ∂P ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    fun k => eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (hW.comp hns.tendsto_atTop)
      ((2 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (by simp) k))
  refine ⟨ns', hns', ?_⟩
  have hsum : ∫⁻ ω, ∑' k, ((X (ns (ns' k)) ω - g) + (g - X (ns (ns' k)) ω)) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun k => (hWm _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_geometric]
    simp
  filter_upwards [ae_lt_top (Measurable.tsum fun k => hWm _) hsum,
    ae_tendsto_pooled_terms Q hs hm hlaw hind hγ hv hfin,
    ae_forall_rows_le_liminf_countFreq Q hs hm hlaw hind] with ω h1 h2 h3
  have hns2 : Tendsto (fun k => ns (ns' k)) atTop atTop :=
    hns.tendsto_atTop.comp hns'.tendsto_atTop
  have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1.ne
  have h5 : Tendsto (fun k => X (ns (ns' k)) ω) atTop (𝓝 g) := by
    have hup : Tendsto (fun k => g + ((X (ns (ns' k)) ω - g) + (g - X (ns (ns' k)) ω))) atTop
        (𝓝 g) := by simpa using tendsto_const_nhds.add h4
    have hdn : Tendsto (fun k => g - ((X (ns (ns' k)) ω - g) + (g - X (ns (ns' k)) ω))) atTop
        (𝓝 g) := by simpa using ENNReal.Tendsto.sub tendsto_const_nhds h4 (Or.inl hfin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hdn hup (fun k => ?_) fun k => ?_
    · exact tsub_le_iff_right.2 (tsub_le_iff_left.1 le_add_self)
    · exact tsub_le_iff_left.1 le_self_add
  have hpart : Tendsto (fun k => (Corpus.ofSeq (fun i => Y i ω) (ns (ns' k))).pooledPart γ R
      Set.univ) atTop (𝓝 (∑' S : (Set.univ : Set V), G.meanMatrix Q.rows R S *
        G.expectedCharge γ Q.rows S)) := by
    simp only [hX, Corpus.tsum_countFreq_mul_pooledProdCharge] at h5
    rw [hg, expectedCharge_eq_add_tsum_meanMatrix_mul, add_comm] at h5
    refine ENNReal.tendsto_left_of_tendsto_add ?_ (h5.congr fun k => add_comm _ _) ?_
      (h2.2.1.comp hns2).liminf_eq.ge
    · rw [add_comm, ← expectedCharge_eq_add_tsum_meanMatrix_mul]
      exact hfin
    · exact (ENNReal.tsum_le_tsum fun S : (Set.univ : Set V) =>
        ((h2.2.2 S).1.comp hns2).liminf_eq.ge).trans
        (ENNReal.tsum_liminf_le_liminf_tsum _)
  have h6 := (tendsto_pooledEstimate_of_pooledPart Q hγ hfin m0
    (c := fun k => Corpus.ofSeq (fun i => Y i ω) (ns (ns' k)))
    (fun p => (h2.1 p).comp hns2) (h2.2.1.comp hns2) (fun S hS => ((h2.2.2 S).2.1 hS).comp hns2)
    hpart (hns2.eventually (h3 R hv).2)).2 p
  refine (ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)).comp h6
  rw [chartInv_apply]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  have heq : ∑' p, Q.rows R p * G.prodCharge γ (G.expectedCharge γ Q.rows) p =
      G.expectedCharge γ Q.rows R := by
    rw [← expectedCharge_eq_tsum_rows_mul_prodCharge]
  exact (ENNReal.le_tsum p).trans_eq heq

end Draws

end CountableSkeleton

end PricedGrammars
