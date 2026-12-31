/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.Estimation.CountShareDifferentiability
public import PricedGrammars.Estimation.PerTreeRatioWitness
public import PricedGrammars.Witness.SpikeBlockWeightsWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import PricedGrammars.Classical.Probability.WeightedSLLN
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Visitation.VisitExpMoment
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.RecencyWeightWitness
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Estimation.WeightedPooledConsistency
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Spike-block weights: a growing effective sample size without pooled consistency

On the one-rule skeleton `A → ε | ⟨A⟩⟨A⟩` at the unit charge, with independent draws from the
law at the truth shares `m* = (0.56, 1.44)` (output `(7/10, 3/10)`), weighted corpora whose
weights are the spike-block weights of `SpikeBlockWeights` have an effective sample size that
grows faster than `ln n` (and is at most a constant times `ln(n + 2)²`), and yet the pooled
estimate of the branching production almost surely has no limit. The reason: the spike of block
`l + 1` carries a fraction of order `1/ln l` of the total weight, the accumulated subtree charge
of a derivation can grow like the square of its size, and a spine derivation with `⌈ln(l + 2)/2⌉`
branching nodes falls on the spike with probability at least `0.147/(l + 2)`, so by the second
Borel–Cantelli lemma this happens infinitely often, each time pushing the pooled share of the
branching production to at least `19/10`. The effective sample size tends to infinity, so the
estimate also converges to `1.44` in probability, hence almost surely along a subsequence, and no
other number can be its limit.

## Main results

* The exponential moment of the visit count of a rule under proper subcritical rows on a
  grammar, `Skeleton.exists_integrable_exp_derivVisits`, is in
  `PricedGrammars.DerivationLaw.Visitation.VisitExpMoment`; it is read here.
* `Skeleton.ae_eventually_spikeBlock_visits_lt` — for independent draws from the law of proper
  subcritical rows and spike-block weights at a constant `C > 0`, there is `M > 0` such that almost
  surely, for all large `l`, the draws before the spike of block `l + 1` have weighted visits to a
  rule below `M·T_l`, where `T_l` is the total weight through block `l`.
* `PooledWitness.pooledEstimate_true_ge` and `PooledWitness.pooledEstimate_true_ge_of_spike` — a
  dominant subtree charge (in particular one heavy spine derivation) puts the pooled share of the
  branching production at `19/10` or more.
* `PooledWitness.ae_frequently_spineTree` — almost surely a spine derivation of the right size
  falls on infinitely many spikes.
* `PooledWitness.ae_not_tendsto_pooledEstimate_spikeBlock` — the pooled estimate built with the
  spike-block weights at any `C > 0`, from any base, almost surely has no limit at the branching
  production.
* `PooledWitness.lintegral_exp_mul_perTreeStats_eq_top` — at every share vector the subtree
  charge summed over the nodes of a derivation has no exponential moment.
* `PooledWitness.spikeBlock_not_consistent` — the packaged witness: positive weights, effective
  sample size growing faster than `ln n` and at most `K ln(n + 2)²`, and almost surely no limit
  of the pooled estimate from equal base shares.

## Modeling decisions

* **The weights are data.** They are a deterministic sequence fixed before any draw; the corpus
  of the first `n` draws carries the first `n` weights. The estimate is the pooled share map at
  the corpus counts with the pricing equation solved again from zero.
* **The spine derivation** `PooledWitness.spineTree a` has `a` branching nodes, each with a
  terminating child; it uses the terminating production `a + 1` times, and its accumulated
  subtree charge at the unit charge is `(a + 1)² + a`, of the order of the square of its size.
* **Measurable versions.** The draws of a data sample are only almost everywhere measurable; the
  proof passes to measurable versions, which agree with the draws almost surely at every index.
* **The weight sequence by its recursion.** `PooledWitness.spikeBlock_not_consistent` takes the
  weight lists as any function satisfying the defining recursion, so that any copy of the
  definition can be fed to it.

## Scope

* The witness grammar is read at the unit charge, and the failure of consistency is shown at one
  share vector; this shows that the effective-sample-size condition alone does not give almost-sure
  consistency of the pooled estimate on a cyclic grammar. In probability the estimate does converge,
  by `Skeleton.pooled_weighted_consistency`.
* The statement is about the branching production.

## Tags

witness
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

/-- **The draws before each spike weigh a bounded multiple of their total.** For independent
measurable draws from the derivation law of proper subcritical rows on a grammar, weighted by the
spike-block weights at `C > 0`, there is `M > 0` such that almost surely, for all large `l`, the
weighted visits to a rule `S` of the draws before the spike of block `l + 1` are below `M·T_l`,
where `T_l` is the total weight through block `l`. -/
theorem ae_eventually_spikeBlock_visits_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} (S : V) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hmeas : ∀ i, Measurable (τ i)) (hlaw : ∀ i, HasLaw (τ i) (G.derivationMeasure Q hQ s) P)
    (hind : iIndepFun τ P) {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᵐ ω ∂P, ∀ᶠ l in atTop,
      ∑ i ∈ Finset.range (SpikeBlockWeights.len C l),
        SpikeBlockWeights.spikeBlockWeight C i * (derivVisits G (τ i ω) S).toReal <
          M * SpikeBlockWeights.total C l := by
  open SpikeBlockWeights in
  obtain ⟨t0, ht0, hint⟩ := exists_integrable_exp_derivVisits hQ hsub s S
  set g : G.Derivation s → ℝ := fun t => (derivVisits G t S).toReal with hg
  set m0 := ∫ t, Real.exp (t0 * g t) ∂(G.derivationMeasure Q hQ s) with hm0
  have hgm : Measurable g := Measurable.of_discrete
  have hintP : ∀ i, Integrable (fun ω => Real.exp (t0 * g (τ i ω))) P := fun i => by
    have h : Integrable (fun t => Real.exp (t0 * g t)) (P.map (τ i)) := by
      rw [(hlaw i).map_eq]; exact hint
    exact (integrable_map_measure h.aestronglyMeasurable (hmeas i).aemeasurable).mp h
  have hm0P : ∀ i, ∫ ω, Real.exp (t0 * g (τ i ω)) ∂P = m0 := fun i =>
    (hlaw i).integral_comp (f := fun t => Real.exp (t0 * g t))
      Measurable.of_discrete.aestronglyMeasurable
  have hprob : IsProbabilityMeasure (G.derivationMeasure Q hQ s) :=
    (hlaw 0).isProbabilityMeasure_iff.mp inferInstance
  have hm01 : 1 ≤ m0 := by
    have : ∫ _t, (1 : ℝ) ∂(G.derivationMeasure Q hQ s) ≤ m0 :=
      integral_mono (integrable_const 1) hint fun t =>
        Real.one_le_exp (mul_nonneg ht0.le ENNReal.toReal_nonneg)
    simpa using this
  set c := 2 * max 1 C / (t0 * C) with hc
  have hc0 : 0 < c := by positivity
  have hM : 0 < (m0 - 1) / t0 + c := by
    have : 0 ≤ (m0 - 1) / t0 := div_nonneg (by linarith) ht0.le
    linarith
  refine ⟨(m0 - 1) / t0 + c, hM, ?_⟩
  have hX : iIndepFun (fun i ω => g (τ i ω)) P := hind.comp (fun _ => g) (fun _ => hgm)
  have hbound : ∀ l, P {ω | ((m0 - 1) / t0 + c) * total C l ≤
      ∑ i ∈ Finset.range (len C l), spikeBlockWeight C i * g (τ i ω)} ≤
        ENNReal.ofReal (1 / ((l : ℝ) + 2) ^ 2) := by
    intro l
    have hL := scale_pos hC l
    have hT := total_pos hC l
    have hW : 0 < max 1 C * (total C l / scale C l) := by positivity
    have h := ProbabilityTheory.measureReal_weightedSum_ge_le_of_expMoment hX
      (fun i => hgm.comp (hmeas i)) ht0
      hintP (fun i => (hm0P i).le) (fun i => (spikeBlockWeight_pos hC i).le)
      (Finset.range (len C l)) hW (fun i hi => spikeBlockWeight_le hC (Finset.mem_range.mp hi)) c
    rw [sum_range_len hC l] at h
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans (le_of_eq ?_))
    have hexp : t0 * c / (max 1 C * (total C l / scale C l)) * total C l =
        2 * Real.log ((l : ℝ) + 2) := by
      rw [hc, scale]
      field_simp
    rw [neg_mul, hexp, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / ((l : ℝ) + 2) ^ 2)]
    congr 1
    rw [Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_pow]
    push_cast
    ring
  have hsum : ∑' l, P {ω | ((m0 - 1) / t0 + c) * total C l ≤
      ∑ i ∈ Finset.range (len C l), spikeBlockWeight C i * g (τ i ω)} ≠ ⊤ := by
    have hg' : Summable fun l : ℕ => 1 / ((l : ℝ) + 2) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
      gcongr
      push_cast
      linarith
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity) hg']
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with l hl
  simpa [not_le] using hl

end Skeleton

namespace PooledWitness

open Skeleton BranchingDivergence DerivationLaw

/-- The **spine derivation** with `a` branching nodes on `A → ε | ⟨A⟩⟨A⟩`: each branching node
has a terminating right child and the next spine node (or, at the bottom, a terminating node) as
its left child. -/
def spineTree : ℕ → treeSkeleton.Derivation ()
  | 0 => leafTree
  | a + 1 => .node (R := ()) true fun U i => match U with
    | () => if (i : ℕ) = 0 then spineTree a else leafTree

theorem prod_offspring_true {M : Type*} [CommMonoid M]
    (f : (Σ U : Unit, Fin (treeSkeleton.mult () true U)) → M) :
    ∏ c, f c = f ⟨(), ⟨0, by decide⟩⟩ * f ⟨(), ⟨1, by decide⟩⟩ := by
  rw [Fintype.prod_sigma, Fintype.prod_unique]
  exact Fin.prod_univ_two (fun i : Fin 2 => f ⟨(), i⟩)

theorem spineTree_succ (a : ℕ) :
    spineTree (a + 1) = .node (R := ()) (true : treeSkeleton.Production ()) fun U i => match U with
      | () => if (i : ℕ) = 0 then spineTree a else leafTree := rfl

theorem derivProductionCount_true_spineTree (a : ℕ) :
    derivProductionCount treeSkeleton (R := ()) (true : treeSkeleton.Production ()) (spineTree a)
        = a := by
  induction a with
  | zero => simpa [spineTree] using derivProductionCount_true_leafTree
  | succ a ih =>
    rw [spineTree_succ]
    erw [CountFlow.derivProductionCount_node]
    rw [sum_offspring_true]
    change productionIndicator treeSkeleton (R := ()) (true : treeSkeleton.Production ()) ()
        (true : treeSkeleton.Production ()) +
      (derivProductionCount treeSkeleton (R := ()) (true : treeSkeleton.Production ()) (spineTree a)
          +
        derivProductionCount treeSkeleton (R := ()) (true : treeSkeleton.Production ()) leafTree)
            = _
    have h1 : productionIndicator treeSkeleton (R := ()) (true : treeSkeleton.Production ()) ()
        (true : treeSkeleton.Production ()) = 1 := if_pos rfl
    rw [ih, derivProductionCount_true_leafTree, h1]
    push_cast
    ring

theorem derivProductionCount_false_spineTree (a : ℕ) :
    derivProductionCount treeSkeleton (R := ()) (false : treeSkeleton.Production ()) (spineTree a) =
      a + 1 := by
  induction a with
  | zero => simpa [spineTree] using derivProductionCount_false_leafTree
  | succ a ih =>
    rw [spineTree_succ]
    erw [CountFlow.derivProductionCount_node]
    rw [sum_offspring_true]
    change productionIndicator treeSkeleton (R := ()) (false : treeSkeleton.Production ()) ()
        (true : treeSkeleton.Production ()) +
      (derivProductionCount treeSkeleton (R := ()) (false : treeSkeleton.Production ()) (spineTree
          a) +
        derivProductionCount treeSkeleton (R := ()) (false : treeSkeleton.Production ()) leafTree)
            = _
    rw [ih, derivProductionCount_false_leafTree]
    have : productionIndicator treeSkeleton (R := ()) (false : treeSkeleton.Production ()) ()
        (true : treeSkeleton.Production ()) = 0 := by
      simp only [productionIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h
      injection h with _ h2
      exact Bool.false_ne_true h2.symm
    rw [this]
    push_cast
    ring

theorem accumulatedCharge_spineTree (a : ℕ) :
    treeSkeleton.accumulatedCharge treeSkeleton.unitCharge () (spineTree a) = 2 * a + 1 := by
  induction a with
  | zero => simpa [spineTree] using accumulatedCharge_leafTree
  | succ a ih =>
    have hl := accumulatedCharge_leafTree
    rw [accumulatedCharge_eq_derivAccum] at ih hl ⊢
    dsimp only at ih hl ⊢
    rw [spineTree_succ]
    change chargeStat treeSkeleton.unitCharge () (true : treeSkeleton.Production ()) +
      ∑ c, derivAccum (chargeStat treeSkeleton.unitCharge) _ = _
    rw [sum_offspring_true]
    change chargeStat treeSkeleton.unitCharge () (true : treeSkeleton.Production ()) +
      (derivAccum (chargeStat treeSkeleton.unitCharge) (spineTree a) +
        derivAccum (chargeStat treeSkeleton.unitCharge) leafTree) = _
    rw [ih, hl]
    simp only [chargeStat, unitCharge, ENNReal.ofReal_one]
    push_cast
    ring

theorem derivFringeTotal_spineTree (a : ℕ) :
    derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (spineTree a) =
      ((a + 1) ^ 2 + a : ℕ) := by
  induction a with
  | zero => simpa [spineTree] using derivFringeTotal_leafTree
  | succ a ih =>
    rw [spineTree_succ]
    erw [derivFringeTotal_node]
    rw [sum_offspring_true, if_pos rfl, ← spineTree_succ, accumulatedCharge_spineTree]
    change _ + (derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
      (spineTree a) + derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) ()
      leafTree) = _
    rw [ih, derivFringeTotal_leafTree]
    push_cast
    ring

/-- The weight of the spine derivation with `a` branching nodes under the law of proper rows `Q` on
`A → ε | ⟨A⟩⟨A⟩`: `Q(⟨A⟩⟨A⟩)^a · Q(ε)^{a+1}`. -/
theorem weight_spineTree {Q : treeSkeleton.ProdFun} (hQ : treeSkeleton.IsProperLaw Q) (a : ℕ) :
    derivMass (ResidualLedger.lawOf treeSkeleton Q) (spineTree a) =
      ENNReal.ofReal (Q () true) ^ a * ENNReal.ofReal (Q () false) ^ (a + 1) := by
  have hleaf : derivMass (ResidualLedger.lawOf treeSkeleton Q) leafTree =
      ENNReal.ofReal (Q () false) := by
    rw [leafTree]
    erw [weight_node, TiltSupersolution.productionLaw_lawOf hQ.1 hQ.2]
    rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∏ c, f c = 1 from
      fun _ => rfl), mul_one]
  induction a with
  | zero => simpa [spineTree] using hleaf
  | succ a ih =>
    rw [spineTree_succ]
    erw [weight_node, TiltSupersolution.productionLaw_lawOf hQ.1 hQ.2]
    rw [prod_offspring_true]
    change ENNReal.ofReal (Q () true) * (derivMass (ResidualLedger.lawOf treeSkeleton Q)
      (spineTree a) * derivMass (ResidualLedger.lawOf treeSkeleton Q) leafTree) = _
    rw [ih, hleaf]
    ring

/-- **The pooled share of the branching production is large when the subtree charge dominates.** For
a corpus on `A → ε | ⟨A⟩⟨A⟩` at the unit charge, if the branching production is counted `c_t > 0`
times, the two counts add up to at most `D`, the terminating count is at most `F`, the subtree
charge is at least `G`, and `19·F·D ≤ 2·c_t·G`, then the pooled estimate of the branching production
is at least `19/10`. -/
theorem pooledEstimate_true_ge (c : treeSkeleton.Corpus ()) (m0 : treeSkeleton.ProdFun)
    {D F G : ℝ} (hct : 0 < c.count () true) (hD : c.count () true + c.count () false ≤ D)
    (hF : c.count () false ≤ F) (hG : G ≤ c.subtreeCharge treeSkeleton.unitCharge ())
    (hkey : 19 * F * D ≤ 2 * c.count () true * G) :
    19 / 10 ≤ c.pooledEstimate treeSkeleton.unitCharge m0 () true := by
  have hcf := c.count_nonneg () false
  have hrule : c.ruleCount () = c.count () true + c.count () false := by
    rw [Corpus.ruleCount_apply]
    exact Fintype.sum_bool _
  have hvis : c.IsVisited () := by
    change 0 < c.ruleCount ()
    rw [hrule]; linarith
  have hD0 : 0 < D := by linarith
  have hF0 : 0 ≤ F := hcf.trans hF
  have hG0 : 0 ≤ G := by
    by_contra h
    rw [not_le] at h
    have : 2 * c.count () true * G < 0 := mul_neg_of_pos_of_neg (by linarith) h
    nlinarith [mul_nonneg hF0 hD0.le]
  have hwf : c.pooledProdCharge treeSkeleton.unitCharge () false = 1 := by
    erw [Corpus.pooledProdCharge_apply]
    simp [unitCharge]
  have hwt : c.pooledProdCharge treeSkeleton.unitCharge () true =
      1 + 2 * c.pooledCharge treeSkeleton.unitCharge () := by
    erw [Corpus.pooledProdCharge_apply]
    simp [unitCharge]
  have hW : G / D ≤ c.pooledCharge treeSkeleton.unitCharge () := by
    rw [Corpus.pooledCharge_apply, hrule]
    exact div_le_div₀ (hG0.trans hG) hG (by linarith) hD
  set X := c.count () true * (1 + 2 * c.pooledCharge treeSkeleton.unitCharge ()) with hX
  have hW0 : 0 ≤ G / D := by positivity
  have hXge : 19 * c.count () false ≤ X := by
    have h1 : 2 * c.count () true * (G / D) ≤ X := by
      rw [hX]; nlinarith
    have h2 : 19 * F ≤ 2 * c.count () true * (G / D) := by
      rw [mul_div_assoc', le_div_iff₀ hD0]; linarith
    linarith
  have hXpos : 0 < X := by rw [hX]; nlinarith
  erw [c.pooledEstimate_of_visited _ _ hvis]
  rw [treeSkeleton_n]
  change 19 / 10 ≤ 2 * c.count () true * c.pooledProdCharge treeSkeleton.unitCharge () true /
    ∑ q : Bool, c.count () q * c.pooledProdCharge treeSkeleton.unitCharge () q
  rw [Fintype.sum_bool, hwf, hwt, mul_one, mul_assoc, ← hX, le_div_iff₀ (by linarith)]
  linarith

/-- On `A → ε | ⟨A⟩⟨A⟩` the visits of the rule are the two production counts together. -/
theorem toReal_derivVisits_eq (t : treeSkeleton.Derivation ()) :
    (derivVisits treeSkeleton t ()).toReal =
      (derivProductionCount treeSkeleton (R := ()) (true : treeSkeleton.Production ()) t).toReal +
        (derivProductionCount treeSkeleton (R := ()) (false : treeSkeleton.Production ()) t).toReal
            := by
  rw [← CountFlow.sum_derivProductionCount_eq_derivVisits treeSkeleton t]
  erw [Fintype.sum_bool]
  exact ENNReal.toReal_add (CountFlow.derivProductionCount_ne_top _ _ t)
    (CountFlow.derivProductionCount_ne_top _ _ t)

/-- **One spike tree moves the pooled share.** On `A → ε | ⟨A⟩⟨A⟩` at the unit charge, with positive
weights and `T, L > 0`: if the draw at index `m` is the spine derivation with `a ≥ 1` branching
nodes and weight `T/L`, the weighted visits of the earlier draws are at most `M·T`, and
`19 (M + (a+1)/L)(M + (2a+1)/L) ≤ 2a³/L²`, then the pooled estimate of the branching production on
the first `m + 1` draws is at least `19/10`. -/
theorem pooledEstimate_true_ge_of_spike (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (t : ℕ → treeSkeleton.Derivation ()) (m : ℕ) {T L M : ℝ} {a : ℕ} (hT : 0 < T)
    (hL : 0 < L) (hspike : t m = spineTree a) (hwm : w m = T / L)
    (hbulk : ∑ i ∈ Finset.range m, w i * (derivVisits treeSkeleton (t i) ()).toReal ≤ M * T)
    (ha1 : 1 ≤ a)
    (ha : 19 * (M + (a + 1) / L) * (M + (2 * a + 1) / L) ≤ 2 * a ^ 3 / L ^ 2)
    (m0 : treeSkeleton.ProdFun) :
    19 / 10 ≤ (Corpus.ofSeq t w hw (m + 1)).pooledEstimate treeSkeleton.unitCharge m0 () true := by
  set ct : treeSkeleton.Derivation () → ℝ := fun u =>
    (derivProductionCount treeSkeleton (R := ()) (true : treeSkeleton.Production ()) u).toReal with
        hct
  set cf : treeSkeleton.Derivation () → ℝ := fun u =>
    (derivProductionCount treeSkeleton (R := ()) (false : treeSkeleton.Production ()) u).toReal with
        hcf
  set st : treeSkeleton.Derivation () → ℝ := fun u => (derivFringeTotal
    (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () u).toReal with hst
  set bt := ∑ i ∈ Finset.range m, w i * ct (t i) with hbt
  set bf := ∑ i ∈ Finset.range m, w i * cf (t i) with hbf
  set bs := ∑ i ∈ Finset.range m, w i * st (t i) with hbs
  have hbt0 : 0 ≤ bt := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ENNReal.toReal_nonneg
  have hbf0 : 0 ≤ bf := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ENNReal.toReal_nonneg
  have hbs0 : 0 ≤ bs := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ENNReal.toReal_nonneg
  have hvis : bt + bf ≤ M * T := by
    rw [hbt, hbf, ← Finset.sum_add_distrib]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hbulk
    rw [toReal_derivVisits_eq, mul_add]
  have hs : 0 < T / L := div_pos hT hL
  have hcnt_t : (Corpus.ofSeq t w hw (m + 1)).count () true = bt + T / L * a := by
    erw [Corpus.ofSeq_count]
    rw [Finset.sum_range_succ, hspike, hwm]
    erw [derivProductionCount_true_spineTree]
    simp [hbt, hct]
  have hcnt_f : (Corpus.ofSeq t w hw (m + 1)).count () false = bf + T / L * (a + 1) := by
    erw [Corpus.ofSeq_count]
    rw [Finset.sum_range_succ, hspike, hwm]
    erw [derivProductionCount_false_spineTree]
    simp [hbf, hcf, ENNReal.toReal_add]
  have hsub : (Corpus.ofSeq t w hw (m + 1)).subtreeCharge treeSkeleton.unitCharge () =
      bs + T / L * ((a + 1) ^ 2 + a) := by
    rw [Corpus.ofSeq_subtreeCharge, Finset.sum_range_succ, hspike, hwm,
      derivFringeTotal_spineTree, ENNReal.toReal_natCast]
    push_cast
    simp [hbs, hst]
  have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  refine pooledEstimate_true_ge _ m0 (D := M * T + T / L * (2 * a + 1))
    (F := M * T + T / L * (a + 1)) (G := T / L * a ^ 2) ?_ ?_ ?_ ?_ ?_
  · rw [hcnt_t]; positivity
  · rw [hcnt_t, hcnt_f]; linarith
  · rw [hcnt_f]; linarith
  · rw [hsub]; nlinarith
  · rw [hcnt_t]
    have hF : M * T + T / L * (a + 1) = T * (M + (a + 1) / L) := by field_simp
    have hD : M * T + T / L * (2 * a + 1) = T * (M + (2 * a + 1) / L) := by field_simp
    have hR : T ^ 2 * (2 * a ^ 3 / L ^ 2) = 2 * (T / L * a) * (T / L * a ^ 2) := by
      field_simp
    have hmono : 2 * (T / L * a) * (T / L * a ^ 2) ≤ 2 * (bt + T / L * a) * (T / L * a ^ 2) := by
      have : 0 ≤ T / L * a ^ 2 := by positivity
      nlinarith
    rw [hF, hD]
    calc 19 * (T * (M + (a + 1) / L)) * (T * (M + (2 * a + 1) / L))
        = T ^ 2 * (19 * (M + (a + 1) / L) * (M + (2 * a + 1) / L)) := by ring
      _ ≤ T ^ 2 * (2 * a ^ 3 / L ^ 2) := by gcongr
      _ ≤ _ := hR ▸ hmono

/-- For every `l`, the probability of the spine derivation with `⌈ln(l + 2)/2⌉` branching nodes, at
output `(7/10, 3/10)`, is at least `0.147/(l + 2)`. -/
theorem spine_prob_ge (l : ℕ) :
    147 / 1000 / ((l : ℝ) + 2) ≤
      (3 / 10 : ℝ) ^ ⌈Real.log ((l : ℝ) + 2) / 2⌉₊ *
        (7 / 10) ^ (⌈Real.log ((l : ℝ) + 2) / 2⌉₊ + 1) := by
  set x := Real.log ((l : ℝ) + 2) with hx
  set a := ⌈x / 2⌉₊ with ha
  have hx0 : 0 ≤ x := Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)
  have hal : (a : ℝ) ≤ x / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hsplit : (3 / 10 : ℝ) ^ a * (7 / 10) ^ (a + 1) = 7 / 10 * (21 / 100) ^ a := by
    rw [pow_succ, show (21 / 100 : ℝ) = 3 / 10 * (7 / 10) by norm_num, mul_pow]; ring
  have hlog : -2 ≤ Real.log (21 / 100) := by
    rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
    have he := Real.exp_one_gt_d9
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this, Real.exp_add, mul_inv]
    have h1 : (Real.exp 1)⁻¹ ≤ (2.7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    calc (Real.exp 1)⁻¹ * (Real.exp 1)⁻¹ ≤ (2.7 : ℝ)⁻¹ * (2.7 : ℝ)⁻¹ :=
          mul_le_mul h1 h1 (by positivity) (by norm_num)
      _ ≤ 21 / 100 := by norm_num
  have hpow : (21 / 100 : ℝ) / ((l : ℝ) + 2) ≤ (21 / 100 : ℝ) ^ a := by
    rw [← Real.rpow_natCast]
    have h1 : (21 / 100 : ℝ) ^ (x / 2 + 1) ≤ (21 / 100 : ℝ) ^ (a : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hal
    refine le_trans ?_ h1
    rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_def_of_pos (by norm_num),
      div_eq_mul_inv, mul_comm]
    gcongr
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (l : ℝ) + 2), ← Real.exp_neg, ← hx]
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [hsplit]
  calc 147 / 1000 / ((l : ℝ) + 2) = 7 / 10 * ((21 / 100 : ℝ) / ((l : ℝ) + 2)) := by ring
    _ ≤ 7 / 10 * (21 / 100) ^ a := by gcongr

/-- **A spine derivation sits at infinitely many spike positions.** For independent measurable draws
from the derivation law of proper subcritical rows with `Q(⟨A⟩⟨A⟩) = 3/10` and `Q(ε) = 7/10` on
`A → ε | ⟨A⟩⟨A⟩`, almost surely, for infinitely many `l`, the draw at the spike position of block
`l + 1` of the spike-block weights at any fixed `C` is the spine derivation with `⌈ln(l + 2)/2⌉`
branching nodes (second Borel–Cantelli lemma). -/
theorem ae_frequently_spineTree {Q : treeSkeleton.ProdFun} (hQ : treeSkeleton.IsProperLaw Q)
    (hsub : treeSkeleton.IsSubcriticalLaw Q) (hQt : Q () true = 3 / 10)
    (hQf : Q () false = 7 / 10) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hmeas : ∀ i, Measurable (τ i))
    (hlaw : ∀ i, HasLaw (τ i) (treeSkeleton.derivationMeasure Q hQ ()) P)
    (hind : iIndepFun τ P) (C : ℝ) :
    ∀ᵐ ω ∂P, ∃ᶠ l in atTop, τ (SpikeBlockWeights.len C l) ω =
      spineTree ⌈Real.log ((l : ℝ) + 2) / 2⌉₊ := by
  open SpikeBlockWeights in
  set E : ℕ → Set Ω := fun l =>
    τ (len C l) ⁻¹' {spineTree ⌈Real.log ((l : ℝ) + 2) / 2⌉₊} with hE
  have hmE : ∀ l, MeasurableSet (E l) := fun l => hmeas _ (measurableSet_singleton _)
  have hinj : Function.Injective (len C) :=
    (strictMono_nat_of_lt_succ fun l => by rw [len_succ]; omega).injective
  have hindE : iIndepSet E P := by
    rw [iIndepSet_iff_meas_biInter hmE]
    intro S
    exact (hind.precomp hinj).measure_inter_preimage_eq_mul S
      (sets := fun l => {spineTree ⌈Real.log ((l : ℝ) + 2) / 2⌉₊})
      (fun _ _ => measurableSet_singleton _)
  have hPE : ∀ l, P (E l) = ENNReal.ofReal ((3 / 10 : ℝ) ^ ⌈Real.log ((l : ℝ) + 2) / 2⌉₊ *
      (7 / 10) ^ (⌈Real.log ((l : ℝ) + 2) / 2⌉₊ + 1)) := fun l => by
    rw [hE]
    dsimp only
    rw [← Measure.map_apply (hmeas _) (measurableSet_singleton _), (hlaw _).map_eq,
      derivationMeasure_eq_toMeasure_derivPMF hQ hsub,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), derivPMF_apply,
      weight_spineTree hQ, hQt, hQf, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  have hsum : ∑' l, P (E l) = ⊤ := by
    by_contra h
    have hs := ENNReal.summable_toReal h
    have hs' : Summable fun l : ℕ => 1 / ((l + 2 : ℕ) : ℝ) := by
      refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
        (hs.mul_left (1000 / 147))
      rw [hPE, ENNReal.toReal_ofReal (by positivity)]
      have := spine_prob_ge l
      rw [div_le_iff₀ (by positivity)] at this
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp hs')
  have h1 := measure_limsup_eq_one hmE hindE hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup E atTop :=
    (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hmE).nullMeasurableSet).mpr
      (by rw [h1, measure_univ])
  filter_upwards [hae] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

/-- For `C > 0`, `M > 0` and all large `l`, the spine with `a = ⌈ln(l + 2)/2⌉` branching nodes at
scale `L = C ln(l + 2)` satisfies the inequality of `pooledEstimate_true_ge_of_spike`. -/
theorem eventually_spine_ineq {C M : ℝ} (hC : 0 < C) (hM : 0 < M) :
    ∀ᶠ l : ℕ in atTop, 1 ≤ ⌈Real.log ((l : ℝ) + 2) / 2⌉₊ ∧
      19 * (M + ((⌈Real.log ((l : ℝ) + 2) / 2⌉₊ : ℝ) + 1) / SpikeBlockWeights.scale C l) *
        (M + (2 * (⌈Real.log ((l : ℝ) + 2) / 2⌉₊ : ℝ) + 1) / SpikeBlockWeights.scale C l) ≤
      2 * (⌈Real.log ((l : ℝ) + 2) / 2⌉₊ : ℝ) ^ 3 / SpikeBlockWeights.scale C l ^ 2 := by
  set R0 := 19 * (M + 2 / C) * (M + 3 / C) with hR0
  have hlog : Tendsto (fun l : ℕ => Real.log ((l : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop (max 2 (4 * C ^ 2 * R0))] with l hl
  set x := Real.log ((l : ℝ) + 2) with hx
  set a := ⌈x / 2⌉₊ with ha
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hl
  have hxR : 4 * C ^ 2 * R0 ≤ x := (le_max_right _ _).trans hl
  have hax : x / 2 ≤ a := Nat.le_ceil _
  have hal : (a : ℝ) ≤ x / 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL : SpikeBlockWeights.scale C l = C * x := rfl
  have hCx : 0 < C * x := by positivity
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne', ?_⟩
  rw [hL]
  have h1 : ((a : ℝ) + 1) / (C * x) ≤ 2 / C := by
    rw [div_le_div_iff₀ hCx hC]; nlinarith
  have h2 : (2 * (a : ℝ) + 1) / (C * x) ≤ 3 / C := by
    rw [div_le_div_iff₀ hCx hC]; nlinarith
  have h0 : 0 ≤ ((a : ℝ) + 1) / (C * x) := by positivity
  have h0' : 0 ≤ (2 * (a : ℝ) + 1) / (C * x) := by positivity
  calc 19 * (M + ((a : ℝ) + 1) / (C * x)) * (M + (2 * (a : ℝ) + 1) / (C * x))
      ≤ R0 := by rw [hR0]; gcongr
    _ ≤ x / (4 * C ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
    _ = 2 * (x / 2) ^ 3 / (C * x) ^ 2 := by field_simp; ring
    _ ≤ 2 * (a : ℝ) ^ 3 / (C * x) ^ 2 := by gcongr

/-- **Spike-block weights do not make the pooled estimate consistent.** On `A → ε | ⟨A⟩⟨A⟩` at
the unit charge, for independent draws from the law at the truth shares `m* = (0.56, 1.44)` and
every constant `C > 0`, the pooled estimate of the branching production built with the
spike-block weights at `C` (from any base) almost surely has no limit. -/
theorem ae_not_tendsto_pooledEstimate_spikeBlock {C : ℝ} (hC : 0 < C) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ()))
    (m0 : treeSkeleton.ProdFun) :
    ∀ᵐ ω ∂P, ¬ ∃ L : ℝ, Tendsto (fun n => (Corpus.ofSeq (fun i => τ i ω)
        (SpikeBlockWeights.spikeBlockWeight C) (SpikeBlockWeights.spikeBlockWeight_pos hC)
          n).pooledEstimate treeSkeleton.unitCharge m0 () true) atTop (𝓝 L) := by
  open SpikeBlockWeights in
  have hadm := isAdmissibleGrammar_unitCharge
  have hm := isShareVector_truthShares
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm false hm
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm false hm hdata
  set Q := treeSkeleton.drawnChart false treeSkeleton.unitCharge truthShares with hQdef
  have hQt : Q () true = 3 / 10 := by rw [hQdef, drawnChart_false]; exact chart_truthShares.2
  have hQf : Q () false = 7 / 10 := by rw [hQdef, drawnChart_false]; exact chart_truthShares.1
  have hlawD : ∀ i, HasLaw (τ i) (treeSkeleton.derivationMeasure Q hQ ()) P := fun i => by
    rw [derivationMeasure_eq_toMeasure_derivPMF hQ hsub]; exact hlaw i
  set τ' : ℕ → Ω → treeSkeleton.Derivation () := fun i => (hlaw i).aemeasurable.mk (τ i)
    with hτ'
  have hτ'm : ∀ i, Measurable (τ' i) := fun i => (hlaw i).aemeasurable.measurable_mk
  have hτeq : ∀ i, τ i =ᵐ[P] τ' i := fun i => (hlaw i).aemeasurable.ae_eq_mk
  have hind' : iIndepFun τ' P := hind.congr hτeq
  have hlaw' : ∀ i, HasLaw (τ' i) (treeSkeleton.derivationMeasure Q hQ ()) P :=
    fun i => (hlawD i).congr (hτeq i).symm
  obtain ⟨M, hM, hbulk⟩ := ae_eventually_spikeBlock_visits_lt hQ hsub ()
    τ' hτ'm hlaw' hind' hC
  have hspike := ae_frequently_spineTree hQ hsub hQt hQf τ' hτ'm hlaw' hind' C
  -- the estimate converges to the truth in probability, hence almost surely along a subsequence
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hess : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, spikeBlockWeight C i ^ 2) /
      (∑ i ∈ Finset.range n, spikeBlockWeight C i) ^ 2) atTop (𝓝 0) := by
    refine ((tendsto_ess_div_log hC).atTop_mul_atTop₀ hlog).inv_tendsto_atTop.congr fun n => ?_
    have h2 : Real.log ((n : ℝ) + 2) ≠ 0 :=
      (Real.log_pos (by linarith [n.cast_nonneg (α := ℝ)])).ne'
    rw [Pi.inv_apply, div_mul_cancel₀ _ h2, inv_div]
  obtain ⟨ns, hns, hsub'⟩ := ((pooled_weighted_consistency treeSkeleton () treeSkeleton.unitCharge
    hadm false truthShares m0 hm (spikeBlockWeight C) (spikeBlockWeight_pos hC) P τ hdata).1 hess
    () true).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hτeq, hbulk, hspike, hsub'] with ω heq hb hs hns'
  rintro ⟨L, hL⟩
  have htend := tendsto_nhds_unique (hL.comp hns.tendsto_atTop) hns' ▸ hL
  have hlen : Tendsto (fun l => len C l + 1) atTop atTop :=
    tendsto_atTop_mono (fun l => (lt_len l).le.trans (Nat.le_succ _)) tendsto_id
  have htruth : truthShares () true < 19 / 10 := by norm_num [truthShares]
  have h1 := (htend.comp hlen).eventually (gt_mem_nhds htruth)
  obtain ⟨l, hEl, hbl, h1l, ha1, hineq⟩ :=
    (hs.and_eventually (hb.and (h1.and (eventually_spine_ineq hC hM)))).exists
  refine absurd h1l (not_lt.mpr ?_)
  refine pooledEstimate_true_ge_of_spike _ _ (fun i => τ i ω) (len C l) (total_pos hC l)
    (scale_pos hC l) (by rw [heq]; exact hEl) (spikeBlockWeight_len l) ?_ ha1 hineq m0
  simp only [heq]
  exact hbl.le

/-- **On a cyclic grammar an effective sample size of order `(ln n)²` is not enough.** Let `B` be
the list of the spike-block weights at `C > 0` (an initial weight `1`; then block `l + 1`, with
`L = C ln(l + 2)` and `T` the total weight before it, is one spike `T/L` followed by `⌈L²⌉`
equal weights adding up to `T`), given by its recursion. Then the weights are positive, their
effective sample size `(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` grows faster than `ln n` and is at most
`K ln(n + 2)²`, and yet, on `A → ε | ⟨A⟩⟨A⟩` at the unit charge with independent draws from the
law at the truth shares `m* = (0.56, 1.44)`, the pooled estimate of the branching production
built with these weights from equal base shares almost surely has no limit. -/
theorem spikeBlock_not_consistent (C : ℝ) (hC : 0 < C) (B : ℕ → List ℝ) (hB0 : B 0 = [1])
    (hBs : ∀ l : ℕ, B (l + 1) = B l ++ ((B l).sum / (C * Real.log (l + 2)) ::
      List.replicate ⌈(C * Real.log (l + 2)) ^ 2⌉₊ ((B l).sum / ⌈(C * Real.log (l + 2)) ^ 2⌉₊)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ())) :
    ∃ hwt : ∀ i, 0 < (B i).getD i 0,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (B i).getD i 0) ^ 2 /
          (∑ i ∈ Finset.range n, (B i).getD i 0 ^ 2) / Real.log (n + 2)) atTop atTop ∧
      (∃ K : ℝ, ∀ n : ℕ, (∑ i ∈ Finset.range n, (B i).getD i 0) ^ 2 /
          (∑ i ∈ Finset.range n, (B i).getD i 0 ^ 2) ≤ K * Real.log (n + 2) ^ 2) ∧
      ∀ᵐ ω ∂P, ¬ ∃ L : ℝ, Tendsto (fun n => cond false
          ((Corpus.ofSeq (fun i => τ i ω) (fun i => (B i).getD i 0) hwt n).cutPooledEstimate
            treeSkeleton.unitCharge treeSkeleton.equalShares)
          ((Corpus.ofSeq (fun i => τ i ω) (fun i => (B i).getD i 0) hwt n).pooledEstimate
            treeSkeleton.unitCharge treeSkeleton.equalShares) () true) atTop (𝓝 L) := by
  have hB : B = SpikeBlockWeights.spikeBlockList C := by
    funext l
    induction l with
    | zero => rw [hB0]; rfl
    | succ l ih => rw [hBs, ih]; rfl
  subst hB
  exact ⟨SpikeBlockWeights.spikeBlockWeight_pos hC, SpikeBlockWeights.tendsto_ess_div_log hC,
    ⟨_, SpikeBlockWeights.ess_le hC⟩,
    ae_not_tendsto_pooledEstimate_spikeBlock hC P τ hdata treeSkeleton.equalShares⟩

/-- **The pooled subtree charge has no exponential moment** on `A → ε | ⟨A⟩⟨A⟩`: under the law at
every share vector, at the unit charge, `𝔼 e^{θX} = ∞` for every `θ > 0`, with `X` the accumulated
subtree charge summed over the nodes of a derivation. The spine derivation with `a` branching nodes
has probability at least `κ^{a+1}` for some `κ > 0`, and `X` is at least `a²` on it. -/
theorem lintegral_exp_mul_perTreeStats_eq_top {m : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector m) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (θ *
        perTreeStats false treeSkeleton.unitCharge t (Sum.inr ())))
      ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge m () = ⊤ := by
  simp only [perTreeStats_inr, cond_false]
  have hadm := isAdmissibleGrammar_unitCharge
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm false hm
  rw [treeSkeleton.shareLaw_of_isProperLaw false _ m () hQ]
  set Q := treeSkeleton.drawnChart false treeSkeleton.unitCharge m
  set κ := min (Q () true) (Q () false) with hκ
  have hκ0 : 0 < κ := lt_min (hpos () true) (hpos () false)
  refine ENNReal.eq_top_of_forall_nnreal_le fun N => ?_
  obtain ⟨a, ha⟩ := exists_nat_ge (max (N : ℝ) (max 1 ((1 + 2 * |Real.log κ|) / θ)))
  have haN : (N : ℝ) ≤ a := (le_max_left _ _).trans ha
  have ha1 : (1 : ℝ) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have haθ : 1 + 2 * |Real.log κ| ≤ θ * a := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
    rw [div_le_iff₀ hθ] at this
    linarith
  have hpt : ENNReal.ofReal (κ ^ (2 * a + 1)) ≤
      treeSkeleton.derivationMeasure Q hQ () {spineTree a} := by
    rw [derivationMeasure_eq_toMeasure_derivPMF hQ hsub,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), derivPMF_apply,
      weight_spineTree hQ, ← ENNReal.ofReal_pow (hpos () true).le,
      ← ENNReal.ofReal_pow (hpos () false).le,
      ← ENNReal.ofReal_mul (pow_nonneg (hpos () true).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 2 * a + 1 = a + (a + 1) by ring, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hκ0.le (min_le_left _ _) _)
      (pow_le_pow_left₀ hκ0.le (min_le_right _ _) _) (pow_nonneg hκ0.le _)
      (pow_nonneg (hpos () true).le _)
  have hval : (N : ℝ) ≤ Real.exp (θ * (((a + 1) ^ 2 + a : ℕ) : ℝ)) * κ ^ (2 * a + 1) := by
    rw [← Real.exp_log hκ0, ← Real.exp_nat_mul, ← Real.exp_add]
    refine haN.trans (le_trans ?_ (Real.add_one_le_exp _))
    have h1 : -|Real.log κ| ≤ Real.log κ := neg_abs_le _
    have h2 : 0 ≤ |Real.log κ| := abs_nonneg _
    have h3 : (a : ℝ) * (1 + 2 * |Real.log κ|) ≤ a * (θ * a) :=
      mul_le_mul_of_nonneg_left haθ (by linarith)
    have h4 : ((2 * a + 1 : ℕ) : ℝ) * -|Real.log κ| ≤ ((2 * a + 1 : ℕ) : ℝ) * Real.log κ :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    push_cast at h4 ⊢
    nlinarith
  calc (N : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (Real.exp (θ * (((a + 1) ^ 2 + a : ℕ) : ℝ)) * κ ^ (2 * a + 1)) :=
        ENNReal.ofReal_le_ofReal hval
    _ = ENNReal.ofReal (Real.exp (θ * (((a + 1) ^ 2 + a : ℕ) : ℝ))) *
          ENNReal.ofReal (κ ^ (2 * a + 1)) := ENNReal.ofReal_mul (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (Real.exp (θ * (derivFringeTotal
          (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (spineTree a)).toReal)) *
          treeSkeleton.derivationMeasure Q hQ () {spineTree a} := by
        rw [derivFringeTotal_spineTree, ENNReal.toReal_natCast]
        gcongr
    _ = ∫⁻ t in {spineTree a}, ENNReal.ofReal (Real.exp (θ * (derivFringeTotal
          (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t).toReal))
          ∂treeSkeleton.derivationMeasure Q hQ () := by rw [lintegral_singleton]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end PooledWitness

end PricedGrammars
