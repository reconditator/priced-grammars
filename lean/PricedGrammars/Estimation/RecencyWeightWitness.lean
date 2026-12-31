/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Estimation.PerTreeRatioWitness
public import PricedGrammars.Estimation.ShareEstimators
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Recency weights: bounded effective sample size and no consistency

Recency weights at a fixed half-life `L > 0`, `ω_i = 2^{−(n−i)/L}` for the `i`-th of `n`
derivations, keep the effective sample size `(Σ ω)²/Σ ω²` bounded, and neither the pooled estimate
nor the plug-in estimate built with them is consistent. On the one-rule skeleton `A → ⟨⟩ | ⟨A⟩⟨A⟩`
at the unit charge and the shares `m_true = (0.56, 1.44)`: with probability bounded below uniformly
in `n`, the last `K` draws are one-node derivations and the older draws weigh little in total; on
that event the pooled share of the branching production is small
(`PooledWitness.pooledEstimate_true_le_of_event`), far from `1.44`, and so is the plug-in's share.

## Main results

* `Skeleton.halfLifeWeight`, `Skeleton.Corpus.halfLife` — the weights and the
  recency-weighted corpus.
* `Skeleton.sum_halfLifeWeight_le`, `Skeleton.halfLife_effectiveSize_bounded` — at a positive
  half-life, the old weights are geometrically small and the effective sample size is bounded.
* `PooledWitness.pooledEstimate_true_le`, `PooledWitness.pooledEstimate_true_le_of_event` — at the
  unit charge, the pooled share of the branching production is small when that production is rarely
  counted, and so on the bad event: the last `K` derivations are one-node derivations and the older
  ones weigh little.
* `PooledWitness.prob_recent_eq_and_old_small` — the bad event has probability bounded below
  (independence of the recent and old blocks, and Markov's inequality on the old block).
* `PooledWitness.halfLife_not_consistent` — at the unit charge and every positive half-life, for
  draws from the law at `m_true`: bounded effective sample size, and no convergence in probability
  to `m_true` of the pooled estimate from equal base shares.
* `PooledWitness.plugIn_halfLife_not_consistent` — the same for the plug-in estimate, at every base;
  `PooledWitness.not_tendstoInMeasure_plugIn_halfLife_true` — its share of the branching production
  alone does not converge in probability to its true value.
* `PooledWitness.plugInEstimate_true_le`, `PooledWitness.halfLife_count_of_event` — at the unit
  charge, the plug-in's share of the branching production is at most `14 δ / r` when the terminating
  production is counted at least `r > 0` and the branching one at most `δ ≤ r/2`; the counts on the
  bad event.

## Modeling decisions

* **The weights depend on the corpus size**, so the corpus of the first `n` draws is rebuilt at
  every `n`; its oldest weights vanish geometrically and its most recent weight is `2^{−1/L}`.
* **The base of the plug-in is any production function**: the one rule is counted at every `n ≥ 1`,
  and the plug-in reads the base only at rules of count zero.

## Scope

One skeleton, one charge, one share vector, at every positive half-life: a witness that an estimate
can fail to be consistent while the effective sample size stays bounded. No rate is given.

## Tags

witness
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

/-- **The recency weight** `2^{−(n−i)/L}` of the `i`-th of `n` derivations at half-life `L`: the
most recent derivation weighs `2^{−1/L}`, and every `L` steps into the past halve the weight. JUNK
VALUE: `1` at `L = 0`. -/
noncomputable def halfLifeWeight (L : ℝ) (n i : ℕ) : ℝ := (2 : ℝ) ^ (-((n : ℝ) - i) / L)

/-- The recency weights are positive. -/
theorem halfLifeWeight_pos (L : ℝ) (n i : ℕ) : 0 < halfLifeWeight L n i :=
  Real.rpow_pos_of_pos two_pos _

/-- **The recency-weighted corpus** of the first `n` derivations of a sequence: the `i`-th carries
the recency weight `2^{−(n−i)/L}` (a weight family that depends on the corpus size). JUNK VALUE:
every weight is `1` at `L = 0`. -/
noncomputable def Corpus.halfLife {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    (L : ℝ) (τ : ℕ → G.Derivation s) (n : ℕ) : G.Corpus s where
  size := n
  tree i := τ i
  weight i := halfLifeWeight L n i
  weight_pos _ := Real.rpow_pos_of_pos two_pos _

/-- For `i ≤ n`, the recency weight of the `i`-th of `n` derivations at half-life `L` is the power
`(2^{−1/L})^{n−i}` of the one-step ratio. -/
theorem halfLifeWeight_eq_pow (L : ℝ) {n i : ℕ} (hi : i ≤ n) :
    halfLifeWeight L n i = ((2 : ℝ) ^ (-1 / L)) ^ (n - i) := by
  rw [halfLifeWeight, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_sub hi]
  congr 1
  ring

/-- The one-step ratio `2^{−1/L}` lies strictly between `0` and `1` at a positive half-life `L`. -/
theorem halfLifeRatio_mem {L : ℝ} (hL : 0 < L) :
    0 < (2 : ℝ) ^ (-1 / L) ∧ (2 : ℝ) ^ (-1 / L) < 1 :=
  ⟨Real.rpow_pos_of_pos two_pos _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) hL)⟩

/-- **The recency weights of the oldest `m` derivations are small**: at a positive half-life `L` and
for `m ≤ n`, `Σ_{i<m} 2^{−(n−i)/L} ≤ r^{n−m+1}/(1−r)` with `r = 2^{−1/L}`. -/
theorem sum_halfLifeWeight_le {L : ℝ} (hL : 0 < L) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Finset.range m, halfLifeWeight L n i ≤
      ((2 : ℝ) ^ (-1 / L)) ^ (n - m + 1) / (1 - (2 : ℝ) ^ (-1 / L)) := by
  obtain ⟨hr0, hr1⟩ := halfLifeRatio_mem hL
  set r := (2 : ℝ) ^ (-1 / L) with hr
  have h1 : ∑ i ∈ Finset.range m, halfLifeWeight L n i =
      ∑ j ∈ Finset.range m, r ^ (n - m + 1) * r ^ j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm := Finset.mem_range.mp hj
    rw [halfLifeWeight_eq_pow L (by omega), ← pow_add]
    congr 1
    omega
  rw [h1, ← Finset.mul_sum, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le _)
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hr0.le hr1
  rwa [pow_zero, ← Finset.range_eq_Ico] at this

/-- **Bounded effective sample size.** At a positive half-life the effective sample size
`(Σ_{i<n} ω_i)²/Σ_{i<n} ω_i²` of the recency weights is bounded uniformly in `n`. -/
theorem halfLife_effectiveSize_bounded {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, ∀ n : ℕ, (∑ i ∈ Finset.range n, halfLifeWeight L n i) ^ 2 /
      ∑ i ∈ Finset.range n, halfLifeWeight L n i ^ 2 ≤ K := by
  obtain ⟨hr0, hr1⟩ := halfLifeRatio_mem hL
  set r := (2 : ℝ) ^ (-1 / L) with hr
  refine ⟨1 / (1 - r) ^ 2, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty]
    norm_num
    positivity
  have hnum : ∑ i ∈ Finset.range n, halfLifeWeight L n i ≤ r / (1 - r) := by
    have := sum_halfLifeWeight_le hL (le_refl n)
    rwa [Nat.sub_self, zero_add, pow_one] at this
  have hlast : halfLifeWeight L n (n - 1) = r := by
    rw [halfLifeWeight_eq_pow L (Nat.sub_le n 1), Nat.sub_sub_self hn, pow_one]
  have hden : r ^ 2 ≤ ∑ i ∈ Finset.range n, halfLifeWeight L n i ^ 2 := by
    rw [← hlast]
    exact Finset.single_le_sum (f := fun i => halfLifeWeight L n i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.sub_lt hn one_pos))
  have hS0 : 0 ≤ ∑ i ∈ Finset.range n, halfLifeWeight L n i :=
    Finset.sum_nonneg fun i _ => (halfLifeWeight_pos L n i).le
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  rw [div_le_iff₀ (hr2.trans_le hden)]
  calc (∑ i ∈ Finset.range n, halfLifeWeight L n i) ^ 2 ≤ (r / (1 - r)) ^ 2 :=
        pow_le_pow_left₀ hS0 hnum 2
    _ = 1 / (1 - r) ^ 2 * r ^ 2 := by field_simp
    _ ≤ 1 / (1 - r) ^ 2 * ∑ i ∈ Finset.range n, halfLifeWeight L n i ^ 2 :=
        mul_le_mul_of_nonneg_left hden (by positivity)

end Skeleton

namespace PooledWitness

open Skeleton BranchingDivergence DerivationLaw

/-- **The pooled share of the branching production is small when it is rarely counted.** For a
corpus on the one-rule skeleton at the unit charge, if the terminating production is counted at
least `r > 0`, the branching production at most `δ`, and the subtree charge is at most `M`, then the
pooled estimate of the branching production is at most `2δ(1 + 2M/r)/r`. -/
theorem pooledEstimate_true_le (c : treeSkeleton.Corpus ()) (m0 : treeSkeleton.ProdFun)
    {r δ M : ℝ} (hr : 0 < r) (h1 : r ≤ c.count () false) (h2 : c.count () true ≤ δ)
    (h3 : c.subtreeCharge treeSkeleton.unitCharge () ≤ M) :
    c.pooledEstimate treeSkeleton.unitCharge m0 () true ≤ 2 * δ * (1 + 2 * (M / r)) / r := by
  have hct := c.count_nonneg () true
  have hcf := c.count_nonneg () false
  have hrule : c.ruleCount () = c.count () true + c.count () false := by
    rw [Corpus.ruleCount_apply]
    exact Fintype.sum_bool _
  have hrr : r ≤ c.ruleCount () := by rw [hrule]; linarith
  have hvis : c.IsVisited () := hr.trans_le hrr
  have hsub0 : 0 ≤ c.subtreeCharge treeSkeleton.unitCharge () := by
    rw [Corpus.subtreeCharge_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg
  have hW : c.pooledCharge treeSkeleton.unitCharge () ≤ M / r := by
    rw [Corpus.pooledCharge_apply]
    exact div_le_div₀ (hsub0.trans h3) h3 hr hrr
  have hW0 : 0 ≤ c.pooledCharge treeSkeleton.unitCharge () := c.pooledCharge_nonneg _ ()
  have hwf : c.pooledProdCharge treeSkeleton.unitCharge () false = 1 := by
    erw [Corpus.pooledProdCharge_apply]
    simp [unitCharge]
  have hwt : c.pooledProdCharge treeSkeleton.unitCharge () true =
      1 + 2 * c.pooledCharge treeSkeleton.unitCharge () := by
    erw [Corpus.pooledProdCharge_apply]
    simp [unitCharge]
  erw [c.pooledEstimate_of_visited _ _ hvis]
  rw [treeSkeleton_n]
  change 2 * c.count () true * c.pooledProdCharge treeSkeleton.unitCharge () true /
    ∑ q : Bool, c.count () q * c.pooledProdCharge treeSkeleton.unitCharge () q ≤ _
  rw [Fintype.sum_bool, hwf, hwt]
  have hD : r ≤ c.count () true * (1 + 2 * c.pooledCharge treeSkeleton.unitCharge ()) +
      c.count () false * 1 := by nlinarith
  rw [div_le_div_iff₀ (hr.trans_le hD) hr]
  have hnum : 2 * c.count () true * (1 + 2 * c.pooledCharge treeSkeleton.unitCharge ()) ≤
      2 * δ * (1 + 2 * (M / r)) := by
    have hMr : 0 ≤ M / r := hW0.trans hW
    have := mul_le_mul h2 (by linarith : 1 + 2 * c.pooledCharge treeSkeleton.unitCharge () ≤
      1 + 2 * (M / r)) (by linarith) (hct.trans h2)
    linarith
  have hpos : 0 ≤ 2 * δ * (1 + 2 * (M / r)) :=
    (mul_nonneg (mul_nonneg zero_le_two hct) (by linarith)).trans hnum
  calc 2 * c.count () true * (1 + 2 * c.pooledCharge treeSkeleton.unitCharge ()) * r
      ≤ 2 * δ * (1 + 2 * (M / r)) * r := mul_le_mul_of_nonneg_right hnum hr.le
    _ ≤ 2 * δ * (1 + 2 * (M / r)) * (c.count () true *
        (1 + 2 * c.pooledCharge treeSkeleton.unitCharge ()) + c.count () false * 1) :=
      mul_le_mul_of_nonneg_left hD hpos

/-- The one-node derivation of the one-rule skeleton counts its terminating production once. -/
theorem derivProductionCount_false_leafTree :
    derivProductionCount treeSkeleton (R := ()) false leafTree = 1 := by
  rw [leafTree]
  erw [CountFlow.derivProductionCount_node]
  rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl), add_zero]
  simp [productionIndicator]

/-- The one-node derivation of the one-rule skeleton never counts the branching production. -/
theorem derivProductionCount_true_leafTree :
    derivProductionCount treeSkeleton (R := ()) true leafTree = 0 := by
  rw [leafTree]
  erw [CountFlow.derivProductionCount_node]
  rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl), add_zero]
  simp only [productionIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
  intro h
  injection h with _ h2
  exact Bool.false_ne_true h2

/-- At the unit charge, the subtree charge of the one-node derivation of the one-rule skeleton at
its rule is `1`. -/
theorem derivFringeTotal_leafTree :
    derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () leafTree = 1 := by
  rw [leafTree]
  erw [derivFringeTotal_node]
  rw [(show ∀ f : (Σ U : Unit, Fin (treeSkeleton.mult () false U)) → ℝ≥0∞, ∑ c, f c = 0 from
      fun _ => rfl), if_pos rfl, add_zero, ← leafTree, accumulatedCharge_leafTree]

/-- The production counts, and at the unit charge the subtree charge, of a recency-weighted corpus
of `n` derivations on the one-rule skeleton, as weighted sums over the derivations. -/
theorem halfLife_stats (L : ℝ) (τ : ℕ → treeSkeleton.Derivation ()) (n : ℕ)
    (p : treeSkeleton.Production ()) :
    (Corpus.halfLife L τ n).count () p = ∑ i ∈ Finset.range n,
        halfLifeWeight L n i * (derivProductionCount treeSkeleton p (τ i)).toReal ∧
      (Corpus.halfLife L τ n).subtreeCharge treeSkeleton.unitCharge () = ∑ i ∈ Finset.range n,
        halfLifeWeight L n i * (derivFringeTotal
          (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (τ i)).toReal := by
  constructor
  · rw [Corpus.count_apply]
    exact Fin.sum_univ_eq_sum_range
      (fun i => halfLifeWeight L n i * (derivProductionCount treeSkeleton p (τ i)).toReal) n
  · rw [Corpus.subtreeCharge_apply]
    exact Fin.sum_univ_eq_sum_range (fun i => halfLifeWeight L n i * (derivFringeTotal
      (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (τ i)).toReal) n

/-- The statistic controlled on the old draws: on the one-rule skeleton, the count of the branching
production in a derivation plus its subtree charge at the unit charge. -/
noncomputable def oldStat (t : treeSkeleton.Derivation ()) : ℝ≥0∞ :=
  derivProductionCount treeSkeleton (R := ()) true t +
    derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t

/-- **On the bad event the pooled share of the branching production is small.** On the one-rule
skeleton, at the unit charge and a positive half-life `L`: if the last `K ≥ 1` of `n ≥ K`
derivations are one-node derivations and the recency-weighted sum of `oldStat` (branching count plus
subtree charge) over the older ones is at most `δ ∈ [0,1]`, then the pooled estimate of the
branching production is at most `δ·C₀` with `C₀ = 2(1 + 2(1 + r/(1−r))/r)/r`, `r = 2^{−1/L}`. -/
theorem pooledEstimate_true_le_of_event {L : ℝ} (hL : 0 < L) (τ : ℕ → treeSkeleton.Derivation ())
    {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) (hnew : ∀ i ∈ Finset.Ico (n - K) n, τ i = leafTree)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hold : ∑ i ∈ Finset.range (n - K), ENNReal.ofReal (halfLifeWeight L n i) * oldStat (τ i) ≤
      ENNReal.ofReal δ) (m0 : treeSkeleton.ProdFun) :
    (Corpus.halfLife L τ n).pooledEstimate treeSkeleton.unitCharge m0 () true ≤
      δ * (2 * (1 + 2 * ((1 + (2 : ℝ) ^ (-1 / L) / (1 - (2 : ℝ) ^ (-1 / L))) /
        (2 : ℝ) ^ (-1 / L))) / (2 : ℝ) ^ (-1 / L)) := by
  obtain ⟨hr0, hr1⟩ := halfLifeRatio_mem hL
  set r := (2 : ℝ) ^ (-1 / L) with hr
  have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range n, f i =
      ∑ i ∈ Finset.range (n - K), f i + ∑ i ∈ Finset.Ico (n - K) n, f i := fun f =>
    (Finset.sum_range_add_sum_Ico f (Nat.sub_le n K)).symm
  have hw : ∀ i, 0 ≤ halfLifeWeight L n i := fun i => (halfLifeWeight_pos L n i).le
  -- the old part, read in the reals
  have hfin : ∀ t, oldStat t ≠ ⊤ := fun t => ENNReal.add_ne_top.mpr
    ⟨CountFlow.derivProductionCount_ne_top _ _ t, by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (CountFlow.derivVisits_ne_top _ t ())
        (derivAccum_ne_top (r := chargeStat treeSkeleton.unitCharge)
          (fun _ _ => ENNReal.ofReal_ne_top) t)) ?_
      rw [accumulatedCharge_eq_derivAccum]
      exact derivFringeTotal_le_visits_mul_derivAccum _ (fun _ _ => le_rfl) () t⟩
  have holdR : ∑ i ∈ Finset.range (n - K), halfLifeWeight L n i * (oldStat (τ i)).toReal ≤ δ := by
    have h := ENNReal.toReal_le_of_le_ofReal hδ0 hold
    rw [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i)]
  have hpc_le : ∀ t, (derivProductionCount treeSkeleton (R := ()) true t).toReal ≤
      (oldStat t).toReal := fun t =>
    ENNReal.toReal_mono (hfin t) le_self_add
  have hfr_le : ∀ t, (derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge)
      () t).toReal ≤ (oldStat t).toReal := fun t =>
    ENNReal.toReal_mono (hfin t) le_add_self
  obtain ⟨hcf, hsubt⟩ := halfLife_stats L τ n false
  obtain ⟨hct, -⟩ := halfLife_stats L τ n true
  have hn1 : n - 1 ∈ Finset.Ico (n - K) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hlast : halfLifeWeight L n (n - 1) = r := by
    rw [halfLifeWeight_eq_pow L (Nat.sub_le n 1), Nat.sub_sub_self (by omega), pow_one]
  have h1 : r ≤ (Corpus.halfLife L τ n).count () false := by
    rw [hcf]
    have hle := Finset.single_le_sum (f := fun i => halfLifeWeight L n i *
      (derivProductionCount treeSkeleton (R := ()) false (τ i)).toReal)
      (fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg)
      (Finset.mem_range.mpr (by omega : n - 1 < n))
    refine le_trans (le_of_eq ?_) hle
    rw [hnew _ hn1, derivProductionCount_false_leafTree, ENNReal.toReal_one, mul_one, hlast]
  have h2 : (Corpus.halfLife L τ n).count () true ≤ δ := by
    rw [hct, hsplit]
    have hz : ∑ i ∈ Finset.Ico (n - K) n, halfLifeWeight L n i *
        (derivProductionCount treeSkeleton (R := ()) true (τ i)).toReal = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hnew i hi, derivProductionCount_true_leafTree, ENNReal.toReal_zero, mul_zero]
    rw [hz, add_zero]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpc_le _) (hw i)).trans holdR
  have h3 : (Corpus.halfLife L τ n).subtreeCharge treeSkeleton.unitCharge () ≤
      δ + r / (1 - r) := by
    rw [hsubt, hsplit]
    have hnew' : ∑ i ∈ Finset.Ico (n - K) n, halfLifeWeight L n i * (derivFringeTotal
        (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (τ i)).toReal ≤
          r / (1 - r) := by
      calc ∑ i ∈ Finset.Ico (n - K) n, halfLifeWeight L n i * (derivFringeTotal
            (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () (τ i)).toReal
          = ∑ i ∈ Finset.Ico (n - K) n, halfLifeWeight L n i :=
            Finset.sum_congr rfl fun i hi => by
              rw [hnew i hi, derivFringeTotal_leafTree, ENNReal.toReal_one, mul_one]
        _ ≤ ∑ i ∈ Finset.range n, halfLifeWeight L n i := by
            rw [hsplit]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hw i)
        _ ≤ r / (1 - r) := by
            have := sum_halfLifeWeight_le hL (le_refl n)
            rwa [Nat.sub_self, zero_add, pow_one] at this
    exact add_le_add ((Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hfr_le _) (hw i)).trans holdR) hnew'
  refine (pooledEstimate_true_le (Corpus.halfLife L τ n) m0 hr0 h1 h2 h3).trans ?_
  have h1r : 0 < 1 - r := by linarith
  calc 2 * δ * (1 + 2 * ((δ + r / (1 - r)) / r)) / r
      ≤ 2 * δ * (1 + 2 * ((1 + r / (1 - r)) / r)) / r := by gcongr
    _ = δ * (2 * (1 + 2 * ((1 + r / (1 - r)) / r)) / r) := by ring

/-- **Recent draws of a fixed shape and small old draws, with positive probability.** For
independent draws from a derivation law `μ`, a derivation `t₀`, a statistic `X` with values in
`[0, ∞]` and nonnegative weights `w` whose total over the first `m` draws times `𝔼_μ[X]` is at most
`δ/2`, `δ > 0`: with probability at least `μ(t₀)^{n−m}/2`, the draws `m, …, n−1` all equal `t₀` and
the `w`-weighted sum of `X` over the draws `0, …, m−1` is at most `δ`. -/
theorem prob_recent_eq_and_old_small {V : Type*} [Fintype V] {G : Skeleton V} {s : V}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : PMF (G.Derivation s)) (τ : ℕ → Ω → G.Derivation s)
    (hlaw : ∀ i, HasLaw (τ i) μ.toMeasure P) (hind : iIndepFun τ P) (t0 : G.Derivation s)
    (X : G.Derivation s → ℝ≥0∞) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {δ : ℝ} (hδ : 0 < δ)
    {m n : ℕ}
    (hsmall : ENNReal.ofReal (∑ i ∈ Finset.range m, w i) * PMF.expect μ X ≤
      ENNReal.ofReal (δ / 2)) :
    μ t0 ^ (n - m) / 2 ≤ P ({ω | ∀ i ∈ Finset.Ico m n, τ i ω = t0} ∩
      {ω | ∑ i ∈ Finset.range m, ENNReal.ofReal (w i) * X (τ i ω) ≤ ENNReal.ofReal δ}) := by
  have hmeasτ : ∀ i, AEMeasurable (τ i) P := fun i => (hlaw i).aemeasurable
  have hpre : ∀ i (A : Set (G.Derivation s)), P (τ i ⁻¹' A) = μ.toMeasure A := fun i A => by
    rw [← Measure.map_apply_of_aemeasurable (hmeasτ i) (Set.to_countable A).measurableSet,
      (hlaw i).map_eq]
  -- the probability of the recent block
  have hA : P {ω | ∀ i ∈ Finset.Ico m n, τ i ω = t0} = μ t0 ^ (n - m) := by
    have h := hind.measure_inter_preimage_eq_mul (Finset.Ico m n) (sets := fun _ => {t0})
      (fun _ _ => measurableSet_singleton _)
    have hset : {ω | ∀ i ∈ Finset.Ico m n, τ i ω = t0} =
        ⋂ i ∈ Finset.Ico m n, τ i ⁻¹' {t0} := by
      ext ω
      simp
    rw [hset, h, Finset.prod_congr rfl fun i _ => by
      rw [hpre i, PMF.toMeasure_apply_singleton μ t0 (measurableSet_singleton t0)],
      Finset.prod_const, Nat.card_Ico]
  -- the probability that the old block is small
  set S : Ω → ℝ≥0∞ := fun ω => ∑ i ∈ Finset.range m, ENNReal.ofReal (w i) * X (τ i ω) with hS
  have hSm : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun i _ =>
    ((Measurable.of_discrete (f := X)).comp_aemeasurable (hmeasτ i)).const_mul _
  have hint : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (δ / 2) := by
    have hi : ∀ i, ∫⁻ ω, X (τ i ω) ∂P = PMF.expect μ X := fun i => by
      rw [← lintegral_map' (Measurable.of_discrete (f := X)).aemeasurable (hmeasτ i),
        (hlaw i).map_eq, PMF.lintegral_toMeasure]
    simp only [hS]
    rw [lintegral_finsetSum' (f := fun i ω => ENNReal.ofReal (w i) * X (τ i ω)) _ fun i _ =>
      ((Measurable.of_discrete (f := X)).comp_aemeasurable (hmeasτ i)).const_mul _]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hi]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i]
    exact hsmall
  have hBc : P {ω | S ω ≤ ENNReal.ofReal δ}ᶜ ≤ 1 / 2 := by
    have hsub : {ω | S ω ≤ ENNReal.ofReal δ}ᶜ ⊆ {ω | ENNReal.ofReal δ ≤ S ω} := fun ω hω => by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hSm
      (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top).trans ?_)
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top]
    refine hint.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [ENNReal.div_eq_inv_mul, one_div, mul_comm]
  have hB : 1 / 2 ≤ P {ω | S ω ≤ ENNReal.ofReal δ} := by
    have h1 : (1 : ℝ≥0∞) ≤ P {ω | S ω ≤ ENNReal.ofReal δ} + 1 / 2 := by
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ = P ({ω | S ω ≤ ENNReal.ofReal δ} ∪ {ω | S ω ≤ ENNReal.ofReal δ}ᶜ) := by
          rw [Set.union_compl_self]
        _ ≤ P {ω | S ω ≤ ENNReal.ofReal δ} + P {ω | S ω ≤ ENNReal.ofReal δ}ᶜ :=
          measure_union_le _ _
        _ ≤ P {ω | S ω ≤ ENNReal.ofReal δ} + 1 / 2 := add_le_add le_rfl hBc
    have h2 : (1 : ℝ≥0∞) / 2 + 1 / 2 ≤ P {ω | S ω ≤ ENNReal.ofReal δ} + 1 / 2 := by
      rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (by simp)).mp h2
  -- independence of the two blocks
  have hI := hind.indepFun_finset₀ (Finset.Ico m n) (Finset.range m)
    (Finset.disjoint_left.mpr fun i hi hi' =>
      absurd (Finset.mem_range.mp hi') (not_lt.mpr (Finset.mem_Ico.mp hi).1)) hmeasτ
  have hsetA : {ω | ∀ i ∈ Finset.Ico m n, τ i ω = t0} =
      (fun ω (i : Finset.Ico m n) => τ i ω) ⁻¹' {x | ∀ i, x i = t0} := by
    ext ω
    simp
  have hsetB : {ω | S ω ≤ ENNReal.ofReal δ} =
      (fun ω (i : Finset.range m) => τ i ω) ⁻¹'
        {x | ∑ i : Finset.range m, ENNReal.ofReal (w (i : ℕ)) * X (x i) ≤ ENNReal.ofReal δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS]
    rw [← Finset.sum_coe_sort (Finset.range m)]
  have key : μ t0 ^ (n - m) / 2 ≤ P ({ω | ∀ i ∈ Finset.Ico m n, τ i ω = t0} ∩
      {ω | S ω ≤ ENNReal.ofReal δ}) := by
    rw [hsetA, hsetB, hI.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
      (Set.to_countable _).measurableSet, ← hsetA, ← hsetB, hA, ENNReal.div_eq_inv_mul,
      mul_comm, ← one_div]
    exact mul_le_mul_right hB _
  exact key

/-- **Recency weights at a fixed half-life: bounded effective sample size, no consistency.** On the
one-rule skeleton `A → ⟨⟩ | ⟨A⟩⟨A⟩` at the unit charge, for independent draws from the law at the
truth shares `m_true = (0.56, 1.44)` and every half-life `L > 0`, the recency weights `2^{−(n−i)/L}`
have a bounded effective sample size, and the pooled estimate built with them (from equal base
shares) does not converge in probability to `m_true`: with probability bounded away from zero the
most recent draws are one-node derivations and the older ones weigh little
(`PooledWitness.prob_recent_eq_and_old_small`), and then the branching share is small
(`PooledWitness.pooledEstimate_true_le_of_event`). -/
theorem halfLife_not_consistent (L : ℝ) (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ())) :
    (∃ K : ℝ, ∀ n : ℕ, (∑ i ∈ Finset.range n, halfLifeWeight L n i) ^ 2 /
      ∑ i ∈ Finset.range n, halfLifeWeight L n i ^ 2 ≤ K) ∧
    ¬ ∀ (R : Unit) (p : treeSkeleton.Production R), TendstoInMeasure P
        (fun n ω => (Corpus.halfLife L (τ · ω) n).pooledEstimate treeSkeleton.unitCharge
          treeSkeleton.equalShares R p)
        atTop (fun _ => truthShares R p) := by
  refine ⟨halfLife_effectiveSize_bounded hL, fun H => ?_⟩
  have hT := H () true
  rw [tendstoInMeasure_iff_dist] at hT
  have h2 := hT (1 / 2) (by norm_num)
  have hadm := isAdmissibleGrammar_unitCharge
  have hm := isShareVector_truthShares
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm false hm
  have hL' := isSubcritical_lawOf_drawnChart hadm false hm
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm false hm hdata
  set μ := derivPMF (ResidualLedger.lawOf treeSkeleton
    (treeSkeleton.drawnChart false treeSkeleton.unitCharge truthShares)) hL' () with hμ
  have hq : μ leafTree ≠ 0 := by
    rw [hμ, derivPMF_apply]
    exact DerivationLaw.forall_weight_ne_zero_of_pos _ _ hpos (fun R => hQ.2 R) leafTree
  have hE : PMF.expect μ oldStat ≠ ⊤ := by
    have h := PMF.expect_add μ (fun t => derivProductionCount treeSkeleton (R := ()) true t)
      (fun t => derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t)
    change PMF.expect μ (fun t => derivProductionCount treeSkeleton (R := ()) true t +
      derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t) ≠ ⊤
    have hf2 : PMF.expect μ (fun t =>
        derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t) ≠ ⊤ := by
      rw [expect_derivFringeTotal_accumulatedCharge hQ hL' (γ := treeSkeleton.unitCharge)
        (fun _ _ => zero_le_one) () ()]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL' () ())
        ENNReal.ofReal_ne_top
    have hf1 := expect_derivProductionCount_ne_top hQ hL' () (R := ())
      (true : treeSkeleton.Production ())
    rw [h]
    exact ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩
  obtain ⟨hr0, hr1⟩ := halfLifeRatio_mem hL
  set r := (2 : ℝ) ^ (-1 / L) with hr
  set C0 := 2 * (1 + 2 * ((1 + r / (1 - r)) / r)) / r with hC0
  have h1r : 0 < 1 - r := by linarith
  have hC0pos : 0 < C0 := by positivity
  set δ := min 1 (1 / (2 * C0)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδC : δ * C0 ≤ 1 / 2 := by
    have : δ ≤ 1 / (2 * C0) := min_le_right _ _
    calc δ * C0 ≤ 1 / (2 * C0) * C0 := mul_le_mul_of_nonneg_right this hC0pos.le
      _ = 1 / 2 := by field_simp
  -- a block length making the old draws weigh little
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos (half_pos hδpos) h1r)
      (by positivity : (0 : ℝ) < (PMF.expect μ oldStat).toReal + 1)) hr1
  set K := N + 1 with hK
  have hsmall : ∀ n, K ≤ n → ENNReal.ofReal (∑ i ∈ Finset.range (n - K), halfLifeWeight L n i) *
      PMF.expect μ oldStat ≤ ENNReal.ofReal (δ / 2) := by
    intro n hn
    have hsum := sum_halfLifeWeight_le hL (Nat.sub_le n K) (n := n)
    rw [Nat.sub_sub_self hn] at hsum
    rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ =>
      (halfLifeWeight_pos L n i).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEr := ENNReal.toReal_nonneg (a := PMF.expect μ oldStat)
    have hpow : r ^ (K + 1) ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    have hlt : r ^ (K + 1) / (1 - r) ≤ δ / 2 / ((PMF.expect μ oldStat).toReal + 1) := by
      rw [div_le_iff₀ h1r]
      have := hN.le
      calc r ^ (K + 1) ≤ r ^ N := hpow
        _ ≤ δ / 2 * (1 - r) / ((PMF.expect μ oldStat).toReal + 1) := this
        _ = δ / 2 / ((PMF.expect μ oldStat).toReal + 1) * (1 - r) := by ring
    calc (∑ i ∈ Finset.range (n - K), halfLifeWeight L n i) * (PMF.expect μ oldStat).toReal
        ≤ δ / 2 / ((PMF.expect μ oldStat).toReal + 1) * (PMF.expect μ oldStat).toReal :=
          mul_le_mul_of_nonneg_right (hsum.trans hlt) hEr
      _ ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- the bad event has probability at least `μ(leaf)^K / 2` at every large size
  have hη : (0 : ℝ≥0∞) < μ leafTree ^ K / 2 :=
    ENNReal.div_pos (pow_ne_zero _ hq) ENNReal.ofNat_ne_top
  have hbad : ∀ n, K ≤ n → μ leafTree ^ K / 2 ≤ P {ω | 1 / 2 ≤ dist
      ((Corpus.halfLife L (τ · ω) n).pooledEstimate treeSkeleton.unitCharge
        treeSkeleton.equalShares () true) (truthShares () true)} := by
    intro n hn
    have hev := prob_recent_eq_and_old_small μ τ hlaw hind leafTree oldStat
      (halfLifeWeight L n) (fun i => (halfLifeWeight_pos L n i).le) hδpos (m := n - K) (n := n)
      (hsmall n hn)
    rw [Nat.sub_sub_self hn] at hev
    refine hev.trans (measure_mono fun ω ⟨hA, hB⟩ => ?_)
    have hF := pooledEstimate_true_le_of_event hL (fun i => τ i ω) (by omega : 1 ≤ K) hn
      hA hδpos.le hδ1 hB treeSkeleton.equalShares
    have htruth : truthShares () true = 1.44 := rfl
    simp only [Set.mem_ofPred_eq]
    rw [htruth, Real.dist_eq, abs_sub_comm]
    have : (Corpus.halfLife L (τ · ω) n).pooledEstimate treeSkeleton.unitCharge
        treeSkeleton.equalShares () true ≤ 1 / 2 := hF.trans hδC
    rw [abs_of_pos (by linarith)]
    linarith
  obtain ⟨n, hn1, hn2⟩ := ((h2.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop K)).exists
  exact absurd (hbad n hn2) (not_le.mpr hn1)

end PooledWitness

end PricedGrammars

namespace PricedGrammars.PooledWitness

/-! ### The plug-in under recency weights -/

open Skeleton BranchingDivergence DerivationLaw

/-- **The plug-in's share of the branching production is small when it is rarely counted.** For a
corpus on the one-rule skeleton at the unit charge, if the terminating production is counted at
least `r > 0` and the branching production at most `δ ≤ r/2`, then the plug-in's share of the
branching production is at most `14 δ / r`. -/
theorem plugInEstimate_true_le (c : treeSkeleton.Corpus ()) (m0 : treeSkeleton.ProdFun)
    {r δ : ℝ} (hr : 0 < r) (h1 : r ≤ c.count () false) (h2 : c.count () true ≤ δ)
    (hδ : δ ≤ r / 2) :
    c.plugInEstimate treeSkeleton.unitCharge m0 () true ≤ 14 * δ / r := by
  have hct := c.count_nonneg () true
  have hsol := treeSkeleton.isCountSystemSolution_countSystemSolution
    (γ := treeSkeleton.unitCharge) (c.summable_countMatrix_pow false) ()
  have hR : treeSkeleton.ruleMass c.count () = c.count () true + c.count () false := by
    rw [ruleMass_apply]
    exact Fintype.sum_bool _
  have hpos : 0 < treeSkeleton.ruleMass c.count () := by rw [hR]; linarith
  change treeSkeleton.shareAtCounts treeSkeleton.unitCharge m0
    (treeSkeleton.countSystemSolution treeSkeleton.unitCharge c.count) c.count () true ≤ _
  change 0 < treeSkeleton.ruleMass c.count () → treeSkeleton.ruleMass c.count () *
    treeSkeleton.countSystemSolution treeSkeleton.unitCharge c.count () = _ at hsol
  have hsol := hsol hpos
  set x := treeSkeleton.countSystemSolution treeSkeleton.unitCharge c.count
  have hwf : treeSkeleton.prodChargeFun treeSkeleton.unitCharge x () false = 1 := by
    erw [prodChargeFun_apply]
    simp [unitCharge, treeSkeleton]
  have hwt : treeSkeleton.prodChargeFun treeSkeleton.unitCharge x () true = 1 + 2 * x () := by
    erw [prodChargeFun_apply]
    simp [unitCharge, treeSkeleton]
  change _ = ∑ q : Bool, c.count () q * treeSkeleton.prodChargeFun treeSkeleton.unitCharge x () q
    at hsol
  rw [Fintype.sum_bool, hwf, hwt, hR] at hsol
  set a := c.count () true
  set b := c.count () false
  -- the solve `x = (a + b) / (b - a)` is at most `3`
  have hx : x () * (b - a) = a + b := by linarith
  have hba : b / 2 ≤ b - a := by linarith
  have hb : 0 < b := hr.trans_le h1
  have hx3 : x () ≤ 3 := by
    by_contra h
    nlinarith
  have hx0 : 0 ≤ x () := by
    by_contra h
    nlinarith
  rw [shareAtCounts_of_pos treeSkeleton _ m0 _ c.count hpos true]
  erw [rowShareAt_apply]
  change _ / ∑ q : Bool, c.count () q *
    treeSkeleton.prodChargeFun treeSkeleton.unitCharge x () q ≤ _
  rw [Fintype.sum_bool, hwf, hwt, treeSkeleton_n]
  have hax : 0 ≤ a * (1 + 2 * x ()) := mul_nonneg hct (by linarith)
  have hax' : a * (1 + 2 * x ()) ≤ 7 * δ := by nlinarith
  have hδ0 : 0 ≤ δ := hct.trans h2
  rw [div_le_div_iff₀ (by linarith) hr]
  push_cast
  nlinarith

/-- **The counts on the bad event.** On the one-rule skeleton, if the last `K ≥ 1` of `n ≥ K`
derivations are one-node derivations and the recency-weighted sum, at half-life `L`, of `oldStat`
(branching count plus subtree charge at the unit charge) over the older ones is at most `δ ≥ 0`,
then the terminating production is counted at least `2^{−1/L}` and the branching production at most
`δ`. -/
theorem halfLife_count_of_event {L : ℝ} (τ : ℕ → treeSkeleton.Derivation ())
    {n K : ℕ} (hK : 1 ≤ K) (hKn : K ≤ n) (hnew : ∀ i ∈ Finset.Ico (n - K) n, τ i = leafTree)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hold : ∑ i ∈ Finset.range (n - K), ENNReal.ofReal (halfLifeWeight L n i) * oldStat (τ i) ≤
      ENNReal.ofReal δ) :
    (2 : ℝ) ^ (-1 / L) ≤ (Corpus.halfLife L τ n).count () false ∧
      (Corpus.halfLife L τ n).count () true ≤ δ := by
  have hw : ∀ i, 0 ≤ halfLifeWeight L n i := fun i => (halfLifeWeight_pos L n i).le
  constructor
  · rw [(halfLife_stats L τ n false).1]
    have hlast : halfLifeWeight L n (n - 1) = (2 : ℝ) ^ (-1 / L) := by
      rw [halfLifeWeight_eq_pow L (Nat.sub_le n 1), Nat.sub_sub_self (by omega), pow_one]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => halfLifeWeight L n i *
      (derivProductionCount treeSkeleton (R := ()) false (τ i)).toReal)
      (fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg)
      (Finset.mem_range.mpr (by omega : n - 1 < n)))
    rw [hnew _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), derivProductionCount_false_leafTree,
      ENNReal.toReal_one, mul_one, hlast]
  · rw [(halfLife_stats L τ n true).1, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le n K),
      Finset.sum_eq_zero (s := Finset.Ico (n - K) n) fun i hi => by
        rw [hnew i hi, derivProductionCount_true_leafTree, ENNReal.toReal_zero, mul_zero],
      add_zero, ← ENNReal.ofReal_le_ofReal_iff hδ0]
    refine le_trans ?_ hold
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) ENNReal.toReal_nonneg]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_mul (hw i)]
    refine mul_le_mul_right ?_ _
    exact (ENNReal.ofReal_toReal (CountFlow.derivProductionCount_ne_top _ _ (τ i))).le.trans
      le_self_add

/-- **Recency weights at a fixed half-life: the plug-in's branching share is not consistent.** On
the one-rule skeleton `A → ⟨⟩ | ⟨A⟩⟨A⟩` at the unit charge, for independent draws from the law at
the truth shares `m_true = (0.56, 1.44)`, every half-life `L > 0` and every base, the plug-in's
share of the branching production, built with the weights `2^{−(n−i)/L}`, does not converge in
probability to `1.44`. -/
theorem not_tendstoInMeasure_plugIn_halfLife_true (L : ℝ) (hL : 0 < L) (m0 : treeSkeleton.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ())) :
    ¬ TendstoInMeasure P (fun n ω => (Corpus.halfLife L (τ · ω) n).plugInEstimate
      treeSkeleton.unitCharge m0 () true) atTop (fun _ => truthShares () true) := by
  intro hT
  rw [tendstoInMeasure_iff_dist] at hT
  have h2 := hT (1 / 2) (by norm_num)
  have hadm := isAdmissibleGrammar_unitCharge
  have hm := isShareVector_truthShares
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm false hm
  have hL' := isSubcritical_lawOf_drawnChart hadm false hm
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm false hm hdata
  set μ := derivPMF (ResidualLedger.lawOf treeSkeleton
    (treeSkeleton.drawnChart false treeSkeleton.unitCharge truthShares)) hL' () with hμ
  have hq : μ leafTree ≠ 0 := by
    rw [hμ, derivPMF_apply]
    exact DerivationLaw.forall_weight_ne_zero_of_pos _ _ hpos (fun R => hQ.2 R) leafTree
  have hE : PMF.expect μ oldStat ≠ ⊤ := by
    change PMF.expect μ (fun t => derivProductionCount treeSkeleton (R := ()) true t +
      derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () t) ≠ ⊤
    rw [PMF.expect_add μ]
    refine ENNReal.add_ne_top.mpr ⟨expect_derivProductionCount_ne_top hQ hL' () (R := ())
      (true : treeSkeleton.Production ()), ?_⟩
    rw [expect_derivFringeTotal_accumulatedCharge hQ hL' (γ := treeSkeleton.unitCharge)
      (fun _ _ => zero_le_one) () ()]
    exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL' () ()) ENNReal.ofReal_ne_top
  obtain ⟨hr0, hr1⟩ := halfLifeRatio_mem hL
  set r := (2 : ℝ) ^ (-1 / L)
  have h1r : 0 < 1 - r := by linarith
  set δ := r / 28 with hδ
  have hδpos : 0 < δ := by positivity
  -- a block length making the old draws weigh little
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos (half_pos hδpos) h1r)
      (by positivity : (0 : ℝ) < (PMF.expect μ oldStat).toReal + 1)) hr1
  set K := N + 1 with hK
  have hsmall : ∀ n, K ≤ n → ENNReal.ofReal (∑ i ∈ Finset.range (n - K), halfLifeWeight L n i) *
      PMF.expect μ oldStat ≤ ENNReal.ofReal (δ / 2) := by
    intro n hn
    have hsum := sum_halfLifeWeight_le hL (Nat.sub_le n K) (n := n)
    rw [Nat.sub_sub_self hn] at hsum
    rw [← ENNReal.ofReal_toReal hE, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ =>
      (halfLifeWeight_pos L n i).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEr := ENNReal.toReal_nonneg (a := PMF.expect μ oldStat)
    have hlt : r ^ (K + 1) / (1 - r) ≤ δ / 2 / ((PMF.expect μ oldStat).toReal + 1) := by
      rw [div_le_iff₀ h1r]
      calc r ^ (K + 1) ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
        _ ≤ δ / 2 * (1 - r) / ((PMF.expect μ oldStat).toReal + 1) := hN.le
        _ = δ / 2 / ((PMF.expect μ oldStat).toReal + 1) * (1 - r) := by ring
    calc (∑ i ∈ Finset.range (n - K), halfLifeWeight L n i) * (PMF.expect μ oldStat).toReal
        ≤ δ / 2 / ((PMF.expect μ oldStat).toReal + 1) * (PMF.expect μ oldStat).toReal :=
          mul_le_mul_of_nonneg_right (hsum.trans hlt) hEr
      _ ≤ δ / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  -- the bad event has probability at least `μ(leaf)^K / 2` at every large size
  have hη : (0 : ℝ≥0∞) < μ leafTree ^ K / 2 :=
    ENNReal.div_pos (pow_ne_zero _ hq) ENNReal.ofNat_ne_top
  have hbad : ∀ n, K ≤ n → μ leafTree ^ K / 2 ≤ P {ω | 1 / 2 ≤ dist
      ((Corpus.halfLife L (τ · ω) n).plugInEstimate treeSkeleton.unitCharge m0 () true)
        (truthShares () true)} := by
    intro n hn
    have hev := prob_recent_eq_and_old_small μ τ hlaw hind leafTree oldStat
      (halfLifeWeight L n) (fun i => (halfLifeWeight_pos L n i).le) hδpos (m := n - K) (n := n)
      (hsmall n hn)
    rw [Nat.sub_sub_self hn] at hev
    refine hev.trans (measure_mono fun ω ⟨hA, hB⟩ => ?_)
    obtain ⟨hc1, hc2⟩ := halfLife_count_of_event (L := L) (fun i => τ i ω)
      (by omega : 1 ≤ K) hn hA hδpos.le hB
    have hF := plugInEstimate_true_le (Corpus.halfLife L (τ · ω) n) m0 hr0 hc1 hc2
      (by rw [hδ]; linarith)
    have hhalf : 14 * δ / r = 1 / 2 := by
      rw [hδ]
      field_simp
      norm_num
    rw [hhalf] at hF
    have htruth : truthShares () true = 1.44 := rfl
    change 1 / 2 ≤ dist _ _
    rw [htruth, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  obtain ⟨n, hn1, hn2⟩ := ((h2.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop K)).exists
  exact absurd (hbad n hn2) (not_le.mpr hn1)

/-- **Recency weights at a fixed half-life: bounded effective sample size, and the plug-in is not
consistent.** On the one-rule skeleton `A → ⟨⟩ | ⟨A⟩⟨A⟩` at the unit charge, for independent draws
from the law at the truth shares `m_true = (0.56, 1.44)`, every half-life `L > 0` and every base,
the recency weights `2^{−(n−i)/L}` have a bounded effective sample size, and the plug-in estimate
built with them does not converge in probability to `m_true`. -/
theorem plugIn_halfLife_not_consistent (L : ℝ) (hL : 0 < L) (m0 : treeSkeleton.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : ℕ → Ω → treeSkeleton.Derivation ())
    (hdata : treeSkeleton.IsDataSample P τ
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge truthShares ())) :
    (∃ K : ℝ, ∀ n : ℕ, (∑ i ∈ Finset.range n, halfLifeWeight L n i) ^ 2 /
      ∑ i ∈ Finset.range n, halfLifeWeight L n i ^ 2 ≤ K) ∧
    ¬ ∀ (R : Unit) (p : treeSkeleton.Production R), TendstoInMeasure P
        (fun n ω => (Corpus.halfLife L (τ · ω) n).plugInEstimate treeSkeleton.unitCharge m0 R p)
        atTop (fun _ => truthShares R p) :=
  ⟨halfLife_effectiveSize_bounded hL, fun H =>
    not_tendstoInMeasure_plugIn_halfLife_true L hL m0 P τ hdata (H () true)⟩

end PricedGrammars.PooledWitness
