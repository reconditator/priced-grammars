/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentSurvival
public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Countable.DerivationTreeLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenGenerations
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomLaw
import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentCritical
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.Countable.ChainSurvivalBound
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.GenerationEvents

/-!
# Chain grammars in the critical case: a node at depth `n` and the size of a generation

On a chain grammar (`CountableSkeleton.chain`: every production of `R_n` references only `R_{n+1}`)
take a law with at most `bd` references per production that finishes from `R_m`. Read from `R_m`,
let `μ_n = mn_m⋯mn_{m+n−1}` be the products of the chain means and `K_n = Σ_{k<n} kv_{m+k}/μ_k`
Kersting's sum of the numbers of references, `kv_j` the second factorial moment at `R_j` over the
squared chain mean. When `1/μ_n = o(K_n)`, the probability that a derivation from `R_m` has a node
at depth `n` is asymptotic to `2/K_n`, and the number `Z_n` of nodes at depth `n`, given that there
is one, divided by `a_n = μ_n K_n/2`, tends in law to the exponential law of mean one.

## Main results

In the first five results: a proper law `Q` with at most `bd` references per production,
`μ_n K_n → ∞`, and `Q` finishes from `R_m`.

* `CountableSkeleton.chain_tendsto_one_sub_heightMass_mul_kerstingSum` — **the depth law**:
  `Q_{R_m}(a node at depth n)·K_n → 2`.
* `CountableSkeleton.chain_tendsto_integral_cond_exp_neg_card_generation_div` — **the conditional
  Laplace transform**: `𝔼_{R_m}[exp (−t Z_n/a_n) | Z_n ≠ 0] → 1/(1 + t)` for `t > 0`.
* `CountableSkeleton.chain_tendsto_integral_cond_card_generation_div` — **the exponential limit
  law**: `𝔼_{R_m}[Φ(Z_n/a_n) | Z_n ≠ 0] → ∫ Φ d(expMeasure 1)` for every bounded continuous `Φ`.
* `CountableSkeleton.chain_tendsto_cond_card_generation_div_gt` — the tail:
  `Q_{R_m}(Z_n/a_n > x | Z_n ≠ 0) → exp (−x)` for `x ≥ 0`.
* `CountableSkeleton.chain_criticalCase_limits` — the depth law and the limit law together, with the
  hypothesis in the form: no chain mean vanishes from `R_m` and `1/μ_n = o(K_n)`.
* `CountableSkeleton.chain_tendsto_prod_chainMean_mul_kerstingSum_iff` — for a law with at most `bd`
  references per production, that form is equivalent to `μ_n K_n → ∞`.
* `CountableSkeleton.integral_cond_exp_neg_card_generation_div`,
  `CountableSkeleton.tendsto_integral_cond_card_generation_div_of_laplace`,
  `CountableSkeleton.tendsto_cond_card_generation_div_gt_of_laplace` — on any countable skeleton and
  for any proper law: the conditional Laplace transform of `Z_n` through the tree system, and the
  exponential limit law and its tail from the limit `1/(1 + t)` of these transforms, where the
  scales are nonnegative and `Z_n ≠ 0` has positive probability at every `n`.

## Modeling decisions

* **A node at depth `n`** has probability `1 − heightMass Q n R_m`; `Z_n` is the number of addresses
  in `MarkedGaltonWatson.generation` of the derivation tree under
  `CountableSkeleton.ProperLaw.productionArrayLaw`, and the conditioning is Mathlib's
  `ProbabilityTheory.cond` on the event that this generation is nonempty.
* **Finishing** is used from `R_m` only: `extinctionVector Q m = 1`.
* The law of mean one is `ProbabilityTheory.expMeasure 1`; convergence in law is convergence of the
  integrals of bounded continuous functions.
* `K_n` and `μ_n` live in `[0, ∞]`; under the hypotheses both are finite, and `a_n` is read in `ℝ`.

## Scope

* The limits are stated in the critical case only, for laws that finish from `R_m`.
* At most `bd` references per production is assumed; a weaker condition on second moments is not
  treated. No rate of convergence is stated.

## Tags

countable skeleton, chain grammar, critical case, Kersting, Yaglom, exponential limit law, depth law
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset MarkedGaltonWatson

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

section Skeleton

variable {V : Type*} [Countable V] {G : CountableSkeleton V}

/-- The scaled number of nodes at depth `n` is a measurable function of the production array. -/
theorem measurable_card_generation_div (n : ℕ) (R : V) (a : ℝ) :
    Measurable fun ω : Sample G.Production => ((generation G.mult n R ω).card : ℝ) / a :=
  measurable_comp_generation n R fun s => (s.card : ℝ) / a

/-- **The conditional Laplace transform of the number of nodes at depth `n`**, on any countable
skeleton and for any proper law: for `t, a ≥ 0`, `𝔼_R[exp (−t Z_n/a) | Z_n ≠ 0]` is
`(T^n(s) − T^n(0))(R)/(1 − T^n(0)(R))` at the constant vector `s = exp (−t/a)`, `T` the tree
system of the law. -/
theorem integral_cond_exp_neg_card_generation_div (Q : G.ProperLaw) (n : ℕ) (R : V) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) :
    ∫ ω, Real.exp (-t * ((generation G.mult n R ω).card / a))
        ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}] =
      (((G.generatingMap Q.rows)^[n] (fun _ => ENNReal.ofReal (Real.exp (-t / a))) R).toReal -
        ((G.generatingMap Q.rows)^[n] 0 R).toReal) /
          (1 - ((G.generatingMap Q.rows)^[n] 0 R).toReal) := by
  have hexp : ∀ ω : Sample G.Production, Real.exp (-t * ((generation G.mult n R ω).card / a)) =
      (generationVector G.mult n R ω).prod fun _ j => Real.exp (-t / a) ^ j := fun ω => by
    rw [← prod_generation_typeAt_eq_prod_generationVector (fun _ => Real.exp (-t / a)),
      prod_const, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [hexp]
  have hs1 : Real.exp (-t / a) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ha)
  have hI := integral_cond_prod_pow_generationVector (μ := Q.productionMeasure)
    (measurableChildren_mult (G := G)) (s := fun _ => Real.exp (-t / a))
    (fun _ => (Real.exp_pos _).le) (fun _ => hs1) n R
  rwa [weightedGenFun_mult_one] at hI

variable {Q : G.ProperLaw} {R : V} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
  (hne : ∀ n, Q.productionArrayLaw {ω | generation G.mult n R ω ≠ ∅} ≠ 0)
  (hlap : ∀ t : ℝ, 0 < t → Tendsto (fun n => ∫ ω, Real.exp (-t * ((generation G.mult n R ω).card /
    a n)) ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]) atTop (𝓝 (1 / (1 + t))))

include ha hlap in
/-- If the conditional Laplace transforms of `Z_n/a_n` tend to `1/(1 + t)`, where `a_n ≥ 0`, the
conditional laws `ν n` of `Z_n/a_n` tend weakly to the exponential law `ν₀` of mean one. The number
of nodes at depth `n` from the rule `R` under the proper law `Q` is `Z_n`, and the conditioning is
on `Z_n ≠ 0`. -/
theorem tendsto_cond_card_generation_div_of_laplace (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) =
      (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).map fun ω =>
        ((generation G.mult n R ω).card : ℝ) / a n)
    (ν₀ : ProbabilityMeasure ℝ) (hν₀ : (ν₀ : Measure ℝ) = expMeasure 1) :
    Tendsto ν atTop (𝓝 ν₀) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
    (fun n => ?_) ?_ fun t ht => ?_
  · rw [hν n, ae_map_iff (measurable_card_generation_div n R (a n)).aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun ω => div_nonneg (Nat.cast_nonneg _) (ha n)
  · rw [hν₀]; exact ae_nonneg_expMeasure _
  · rw [hν₀, integral_exp_neg_mul_expMeasure one_pos ht.le]
    refine (hlap t ht).congr fun n => ?_
    rw [hν n, integral_map (measurable_card_generation_div n R (a n)).aemeasurable (by fun_prop)]

include ha hne hlap in
/-- If the conditional Laplace transforms of `Z_n/a_n` tend to `1/(1 + t)`, where `a_n ≥ 0` and
`Z_n ≠ 0` has positive probability at every `n`, then
`𝔼_R[Φ(Z_n/a_n) | Z_n ≠ 0] → ∫ Φ d(expMeasure 1)` for every bounded continuous `Φ`. The number of
nodes at depth `n` from the rule `R` under the proper law `Q` is `Z_n`. -/
theorem tendsto_integral_cond_card_generation_div_of_laplace (Φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ ω, Φ ((generation G.mult n R ω).card / a n)
        ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]) atTop
      (𝓝 (∫ x, Φ x ∂expMeasure 1)) := by
  have hP : ∀ n, IsProbabilityMeasure
      (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]) := fun n =>
    cond_isProbabilityMeasure (hne n)
  let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).map
      (fun ω => ((generation G.mult n R ω).card : ℝ) / a n),
      Measure.isProbabilityMeasure_map (measurable_card_generation_div n R (a n)).aemeasurable⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have h : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_cond_card_generation_div_of_laplace ha hlap ν (fun _ => rfl) ν₀ rfl
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h Φ).congr fun n => ?_
  change ∫ x, Φ x ∂(Measure.map _ _) = _
  rw [integral_map (measurable_card_generation_div n R (a n)).aemeasurable
    Φ.continuous.aestronglyMeasurable]

include ha hne hlap in
/-- If the conditional Laplace transforms of `Z_n/a_n` tend to `1/(1 + t)`, where `a_n ≥ 0` and
`Z_n ≠ 0` has positive probability at every `n`, then `Q_R(Z_n/a_n > x | Z_n ≠ 0) → exp (−x)` for
every `x ≥ 0`. The number of nodes at depth `n` from the rule `R` under the proper law `Q` is `Z_n`.
-/
theorem tendsto_cond_card_generation_div_gt_of_laplace {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
        {ω | x < (generation G.mult n R ω).card / a n}) atTop (𝓝 (Real.exp (-x))) := by
  have hP : ∀ n, IsProbabilityMeasure
      (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]) := fun n =>
    cond_isProbabilityMeasure (hne n)
  let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).map
      (fun ω => ((generation G.mult n R ω).card : ℝ) / a n),
      Measure.isProbabilityMeasure_map (measurable_card_generation_div n R (a n)).aemeasurable⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have h : Tendsto ν atTop (𝓝 ν₀) :=
    tendsto_cond_card_generation_div_of_laplace ha hlap ν (fun _ => rfl) ν₀ rfl
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (E := Set.Ioi x) (by rw [frontier_Ioi]; exact expMeasure_singleton 1 x)
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top (ν₀ : Measure ℝ) (Set.Ioi x))).comp h2
  have hE : ((ν₀ : Measure ℝ) (Set.Ioi x)).toReal = Real.exp (-x) := by
    change (expMeasure 1).real (Set.Ioi x) = _
    rw [measureReal_Ioi_expMeasure one_pos hx, one_mul]
  rw [hE] at h3
  refine h3.congr fun n => ?_
  change (Measure.map _ _).real (Set.Ioi x) = _
  rw [map_measureReal_apply (measurable_card_generation_div n R (a n)) measurableSet_Ioi]
  rfl

end Skeleton

variable {P : ℕ → Type u} [∀ n, Countable (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}
  {bd : ℕ}

/-- **The critical case on a chain, two forms**: for a law with at most `bd` references per
production, `μ_n K_n → ∞` from `R_m` iff no chain mean vanishes from `R_m` and `1/μ_n = o(K_n)`. -/
theorem chain_tendsto_prod_chainMean_mul_kerstingSum_iff (Q : (chain P k).ProperLaw)
    (hbd : (chain P k).RefsBoundedBy bd) (m : ℕ) :
    Tendsto (fun n => (∏ i ∈ range n, chainMean k Q.rows (m + i)) *
        VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 ⊤) ↔
      (∀ i, chainMean k Q.rows (m + i) ≠ 0) ∧
        Tendsto (fun n => (∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ /
          VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 0) := by
  simpa only [mean_chainRefCountLaw] using
    VaryingGaltonWatson.tendsto_prod_mean_mul_kerstingSum_iff (tsum_chainRefCountLaw Q)
      (chainRefCountLaw_eq_zero hbd Q.rows) m

/-- A law that finishes from `R_m` has a node at depth `n` with probability tending to zero. -/
theorem chain_tendsto_survivalProb_zero {Q : (chain P k).ProperLaw} {m : ℕ}
    (hfin : (chain P k).extinctionVector Q.rows m = 1) :
    Tendsto (VaryingGaltonWatson.survivalProb (chainRefCountLaw k Q.rows) m) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop))
    (tendsto_heightMass Q.rows m) (Or.inl ENNReal.one_ne_top)
  rw [hfin, tsub_self] at h
  exact h.congr fun n => one_sub_heightMass_chain_eq Q.rows m n

section Critical

variable (Q : (chain P k).ProperLaw) (hbd : (chain P k).RefsBoundedBy bd) {m : ℕ}
  (hcrit : Tendsto (fun n => (∏ i ∈ range n, chainMean k Q.rows (m + i)) *
    VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 ⊤))
  (hfin : (chain P k).extinctionVector Q.rows m = 1)

include hbd hcrit hfin in
/-- **The depth law of a critical chain** (Kolmogorov's estimate, Kersting's form): for a law `Q`
with at most `bd` references per production, `μ_n K_n → ∞` and finishing from `R_m`,
`Q_{R_m}(a node at depth n)·K_n → 2`. Here `μ_n` is the product of the chain means from `R_m` and
`K_n` is Kersting's sum. -/
theorem chain_tendsto_one_sub_heightMass_mul_kerstingSum :
    Tendsto (fun n => (1 - (chain P k).heightMass Q.rows n m) *
      VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 2) := by
  simp only [one_sub_heightMass_chain_eq]
  exact VaryingGaltonWatson.tendsto_survivalProb_mul_kerstingSum (tsum_chainRefCountLaw Q)
    (chainRefCountLaw_eq_zero hbd Q.rows) (by simpa only [mean_chainRefCountLaw] using hcrit)
    (chain_tendsto_survivalProb_zero hfin)

include hcrit hbd in
/-- On a chain, under a law with at most `bd` references per production and with `μ_n K_n → ∞` from
`R_m`, `μ_n` the product of the chain means and `K_n` Kersting's sum, a node at depth `n` has
positive probability. -/
theorem chain_productionArrayLaw_generation_ne_empty_ne_zero (n : ℕ) :
    Q.productionArrayLaw {ω | generation (chain P k).mult n m ω ≠ ∅} ≠ 0 := by
  rw [productionArrayLaw_generation_ne_empty, one_sub_heightMass_chain_eq]
  refine VaryingGaltonWatson.survivalProb_ne_zero (tsum_chainRefCountLaw Q)
    (chainRefCountLaw_eq_zero hbd Q.rows) (fun i => ?_) n
  exact VaryingGaltonWatson.mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum
    (by simpa only [mean_chainRefCountLaw] using hcrit) i

include hbd hcrit hfin in
/-- **The conditional Laplace transform of the number of nodes at depth `n` of a critical chain**:
for a law `Q` with at most `bd` references per production, `μ_n K_n → ∞` and finishing from `R_m`,
with `a_n = μ_n K_n/2`: `𝔼_{R_m}[exp (−t Z_n/a_n) | Z_n ≠ 0] → 1/(1 + t)` for every `t > 0`. Here
`μ_n` is the product of the chain means from `R_m`, `K_n` is Kersting's sum and `Z_n` is the number
of nodes at depth `n`. -/
theorem chain_tendsto_integral_cond_exp_neg_card_generation_div {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ∫ ω, Real.exp (-t * ((generation (chain P k).mult n m ω).card /
        ((∏ i ∈ range n, chainMean k Q.rows (m + i)) *
          VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n / 2).toReal))
        ∂Q.productionArrayLaw[|{ω | generation (chain P k).mult n m ω ≠ ∅}]) atTop
      (𝓝 (1 / (1 + t))) := by
  have hcrit' := hcrit
  simp only [← mean_chainRefCountLaw] at hcrit' ⊢
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (VaryingGaltonWatson.tendsto_one_sub_iterate_exp_div_survivalProb (tsum_chainRefCountLaw Q)
      (chainRefCountLaw_eq_zero hbd Q.rows) hcrit' (chain_tendsto_survivalProb_zero hfin) ht)
  have e : 1 - t / (1 + t) = 1 / (1 + t) := by
    have : 1 + t ≠ 0 := by positivity
    field_simp; ring
  rw [e] at h
  refine h.congr fun n => ?_
  refine Eq.trans ?_ (integral_cond_exp_neg_card_generation_div Q n m ht.le
    ENNReal.toReal_nonneg).symm
  rw [chain_generatingMap_eq]
  have hs0 := VaryingGaltonWatson.survivalProb_ne_zero (tsum_chainRefCountLaw Q)
    (chainRefCountLaw_eq_zero hbd Q.rows) (fun i =>
      VaryingGaltonWatson.mean_ne_zero_of_tendsto_prod_mean_mul_kerstingSum hcrit' i) n
  have h1 : (VaryingGaltonWatson.generatingMap (chainRefCountLaw k Q.rows))^[n] 0 m ≤ 1 :=
    VaryingGaltonWatson.iterate_generatingMap_le_one (tsum_chainRefCountLaw Q) n m
  have hS : (VaryingGaltonWatson.survivalProb (chainRefCountLaw k Q.rows) m n).toReal =
      1 - ((VaryingGaltonWatson.generatingMap (chainRefCountLaw k Q.rows))^[n] 0 m).toReal := by
    rw [VaryingGaltonWatson.survivalProb, ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hS0 : (VaryingGaltonWatson.survivalProb (chainRefCountLaw k Q.rows) m n).toReal ≠ 0 :=
    (ENNReal.toReal_pos hs0 (ne_top_of_le_ne_top ENNReal.one_ne_top
      (VaryingGaltonWatson.survivalProb_le_one m n))).ne'
  rw [hS] at hS0 ⊢
  field_simp
  ring

include hbd hcrit hfin in
/-- **The exponential limit law of a critical chain** (Yaglom's theorem, Kersting's form): for a law
`Q` with at most `bd` references per production, `μ_n K_n → ∞` and finishing from `R_m`, with
`a_n = μ_n K_n/2`: `𝔼_{R_m}[Φ(Z_n/a_n) | Z_n ≠ 0] → ∫ Φ d(expMeasure 1)` for every bounded
continuous `Φ`, `Z_n` the number of nodes at depth `n`. Here `μ_n` is the product of the chain means
from `R_m` and `K_n` is Kersting's sum. -/
theorem chain_tendsto_integral_cond_card_generation_div (Φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ ω, Φ ((generation (chain P k).mult n m ω).card /
        ((∏ i ∈ range n, chainMean k Q.rows (m + i)) *
          VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n / 2).toReal)
        ∂Q.productionArrayLaw[|{ω | generation (chain P k).mult n m ω ≠ ∅}]) atTop
      (𝓝 (∫ x, Φ x ∂expMeasure 1)) :=
  tendsto_integral_cond_card_generation_div_of_laplace (fun _ => ENNReal.toReal_nonneg)
    (chain_productionArrayLaw_generation_ne_empty_ne_zero Q hbd hcrit)
    (fun _ ht => chain_tendsto_integral_cond_exp_neg_card_generation_div Q hbd hcrit hfin ht) Φ

include hbd hcrit hfin in
/-- **The exponential tail of a critical chain**: for a law `Q` with at most `bd` references per
production, `μ_n K_n → ∞` and finishing from `R_m`, with `a_n = μ_n K_n/2`,
`Q_{R_m}(Z_n/a_n > x | Z_n ≠ 0) → exp (−x)` for every `x ≥ 0`. Here `μ_n` is the product of the
chain means from `R_m`, `K_n` is Kersting's sum and `Z_n` is the number of nodes at depth `n`. -/
theorem chain_tendsto_cond_card_generation_div_gt {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation (chain P k).mult n m ω ≠ ∅}]).real
        {ω | x < (generation (chain P k).mult n m ω).card /
          ((∏ i ∈ range n, chainMean k Q.rows (m + i)) *
            VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n / 2).toReal}) atTop
      (𝓝 (Real.exp (-x))) :=
  tendsto_cond_card_generation_div_gt_of_laplace (fun _ => ENNReal.toReal_nonneg)
    (chain_productionArrayLaw_generation_ne_empty_ne_zero Q hbd hcrit)
    (fun _ ht => chain_tendsto_integral_cond_exp_neg_card_generation_div Q hbd hcrit hfin ht) hx

end Critical

/-- **Critical chains: the depth law and the exponential limit law.** For a law with at most `bd`
references per production that finishes from `R_m`, with no chain mean vanishing from `R_m` and
`1/μ_n = o(K_n)`: `Q_{R_m}(a node at depth n)·K_n → 2`, and with `a_n = μ_n K_n/2` and `Z_n` the
number of nodes at depth `n`, `Z_n/a_n` given `Z_n ≠ 0` tends in law to the exponential law of mean
one: `𝔼_{R_m}[Φ(Z_n/a_n) | Z_n ≠ 0] → ∫ Φ d(expMeasure 1)` for every bounded continuous `Φ`. -/
theorem chain_criticalCase_limits (Q : (chain P k).ProperLaw)
    (hbd : (chain P k).RefsBoundedBy bd) {m : ℕ}
    (hfin : (chain P k).extinctionVector Q.rows m = 1)
    (hmean : ∀ i, chainMean k Q.rows (m + i) ≠ 0)
    (hcrit : Tendsto (fun n => (∏ i ∈ range n, chainMean k Q.rows (m + i))⁻¹ /
      VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - (chain P k).heightMass Q.rows n m) *
        VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n) atTop (𝓝 2) ∧
      ∀ Φ : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ ω, Φ ((generation (chain P k).mult n m ω).card /
            ((∏ i ∈ range n, chainMean k Q.rows (m + i)) *
              VaryingGaltonWatson.kerstingSum (chainRefCountLaw k Q.rows) m n / 2).toReal)
            ∂Q.productionArrayLaw[|{ω | generation (chain P k).mult n m ω ≠ ∅}]) atTop
          (𝓝 (∫ x, Φ x ∂expMeasure 1)) := by
  have h := (chain_tendsto_prod_chainMean_mul_kerstingSum_iff Q hbd m).2 ⟨hmean, hcrit⟩
  exact ⟨chain_tendsto_one_sub_heightMass_mul_kerstingSum Q hbd h hfin,
    chain_tendsto_integral_cond_card_generation_div Q hbd h hfin⟩

end CountableSkeleton

end PricedGrammars
