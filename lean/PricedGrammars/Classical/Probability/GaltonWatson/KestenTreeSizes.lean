/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Classical.Probability.GaltonWatson.Process
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Probability.GaltonWatson.KolmogorovSurvival
import PricedGrammars.Classical.Probability.GaltonWatson.RandomSum

/-!
# Kesten's tree at the level of generation sizes

For the single-type Galton–Watson process `Z` of
`PricedGrammars/Classical/Probability/GaltonWatson/Process.lean` (one ancestor, offspring law `μ` on
`ℕ` with point
masses `p`), this module proves the branching identity at a fixed generation — given `Z k = j`,
generation `n ≥ k` is the sum of `j` independent copies of `Z (n - k)` — and, at mean `1` with
finite positive variance, the size-level form of Kesten's theorem: conditioned on survival to
generation `n`, the law of `Z k` converges as `n → ∞` to the size-biased law
`j ↦ j · ℙ(Z k = j)`.

## Main results

* `GaltonWatson.setIntegral_pow_generationSize_of_le` — **the branching identity**: for every
  offspring law, `k ≤ n`, `j : ℕ` and `s ∈ [0, 1]`,
  `𝔼[s ^ Z n; Z k = j] = ℙ(Z k = j) · ((genFun p)^[n - k] s) ^ j`.
* `GaltonWatson.measureReal_generationSize_pos_and_eq` — for every offspring law and `k ≤ n`,
  `ℙ(Z n > 0, Z k = j) = ℙ(Z k = j) · (1 - (1 - survivalProb p (n - k)) ^ j)`.
* `GaltonWatson.hasSum_mul_measureReal_generationSize_eq` — under a finite mean `m`,
  `∑ j, j · ℙ(Z k = j) = m ^ k`; at `m = 1` the weights `j · ℙ(Z k = j)` form a law, the
  size-biased law of `Z k`.
* `GaltonWatson.tendsto_cond_generationSize_eq_critical` — **Kesten's limit, pointwise**: at
  mean `1` and finite variance `σ ^ 2 ≠ 0`, `ℙ(Z k = j | Z n > 0) → j · ℙ(Z k = j)` for every
  `k` and `j`.
* `GaltonWatson.tendsto_tsum_abs_cond_generationSize_eq_sub_critical` — **Kesten's limit in
  total variation**: under the same hypotheses,
  `∑ j, |ℙ(Z k = j | Z n > 0) - j · ℙ(Z k = j)| → 0`.
* `GaltonWatson.tendsto_cond_generationSize_one_eq_critical`,
  `GaltonWatson.tendsto_tsum_abs_cond_generationSize_one_sub_critical` — **the root of Kesten's
  tree**: under the same hypotheses, the number of children of the ancestor given `Z n > 0` has
  in the limit the size-biased offspring law `j ↦ j · p j`, pointwise and in `ℓ¹`.
* Supporting statements: `GaltonWatson.setIntegral_pow_generationSize_succ` (one generation on
  an event known at time `n`: `𝔼[s ^ Z (n + 1); A] = 𝔼[(genFun p s) ^ Z n; A]`),
  `GaltonWatson.measureReal_cond_generationSize_eq` (the conditional probability in closed form,
  for every offspring law), `GaltonWatson.tendsto_survivalProb_critical` (at mean `1` and finite
  variance `σ ^ 2 ≠ 0`, `survivalProb p n → 0` and `survivalProb p n / survivalProb p (n + k) → 1`),
  `GaltonWatson.measureReal_generationSize_one_eq` (`ℙ(Z 1 = j) = p j`),
  `GaltonWatson.hasSum_measureReal_setOf_eq` and `GaltonWatson.integrable_pow_of_mem_Icc` (a
  count under a probability measure has point masses summing to `1`; `s ^ N` is integrable for
  `s ∈ [0, 1]` under a finite measure).

## Modeling decisions

* The process, its sample space of offspring arrays and its filtration by generations are those
  of
  `PricedGrammars/Classical/Probability/GaltonWatson/Process.lean`; the offspring law is a
  probability measure `μ`
  on `ℕ` with `μ.real {k} = p k`, as there. The branching identity holds for every such law
  (finite or infinite mean); the limit theorems take the hypotheses of Kolmogorov's estimate
  `GaltonWatson.tendsto_mul_survivalProb_critical`: `HasSum (fun k ↦ k * p k) 1`,
  `HasSum (fun k ↦ k * (k - 1) * p k) (σ ^ 2)` and `σ ≠ 0`.
* The branching identity is stated as a set integral over the event `{Z k = j}`, which is
  `𝔼[s ^ Z n · 1{Z k = j}]`. It is proved by induction on `n - k`: one step is the random-sum
  lemma applied to row `n` and the count `Z n` restricted to the event, which is measurable for
  the rows before `n` and hence independent of row `n` (`GaltonWatson.indep_filtration_row`).
* Conditioning is Mathlib's `ProbabilityTheory.cond`, `P[|B]`, read as a real number through
  `Measure.real`. The convergence of laws is stated as convergence of every point mass and as
  convergence of the `ℓ¹` distance on `ℕ`, which is twice the total-variation distance; the
  latter follows from the former and from both sides being laws (Scheffé's argument).
* The ratio `survivalProb p n / survivalProb p (n + k) → 1` and `survivalProb p n → 0` are read
  off Kolmogorov's estimate `n · survivalProb p n → 2 / σ ^ 2`.

## Scope

* Only the generation sizes are treated. The tree-level statement — the law of the first `k`
  generations of the genealogical tree given survival converging to the size-biased tree with a
  distinguished spine — the spine decomposition, and the local limit of the tree conditioned on
  its total size are not stated: the sample space carries the offspring array but no tree, no
  spine and no local topology here.
* The limit theorems are proved only at mean `1` with finite positive variance (the hypotheses
  of Kolmogorov's estimate); the critical infinite-variance case is not covered, and in the
  subcritical and supercritical cases the conditioned limits are not stated.
* The limit law is identified for the size of a single generation `Z k`; joint laws of several
  generations given survival are not stated.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H.
  Poincaré Probab. Statist. 22 (1986).
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of `L log L` criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995), §2.
* R. Abraham, J.-F. Delmas, *Local limits of conditioned Galton–Watson trees: the infinite spine
  case*, Electron. J. Probab. 19 (2014).

## Tags

Galton–Watson process, Kesten's tree, size-biased law, critical branching, conditioning on
survival
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace GaltonWatson

open ProbabilityTheory

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

/-- For `s ∈ [0, 1]` and a measurable count `N`, `s ^ N` is integrable for a finite measure. -/
theorem integrable_pow_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : Ω → ℕ} (hN : Measurable N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω => s ^ N ω) P :=
  Integrable.of_bound (measurable_from_nat.comp hN).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]
      exact pow_le_one₀ hs.1 hs.2)

/-- **One generation on an event known at time `n`**: for `s ∈ [0, 1]`,
`𝔼[s ^ Z (n + 1); A] = 𝔼[f(s) ^ Z n; A]`, `f` the offspring generating function. -/
theorem setIntegral_pow_generationSize_succ {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} {A : Set (ℕ → ℕ → ℕ)}
    (hA : MeasurableSet[filtration n] A) :
    ∫ ω in A, s ^ generationSize (n + 1) ω ∂(offspringArrayLaw μ) =
      ∫ ω in A, genFun p s ^ generationSize n ω ∂(offspringArrayLaw μ) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  have hf := genFun_mem_Icc hp hp1 hs
  have hA' : MeasurableSet A := filtration.le n A hA
  have hNf : Measurable[filtration n] (A.indicator (generationSize n)) :=
    (measurable_generationSize_filtration n).indicator hA
  have hN : Measurable (A.indicator (generationSize n)) := hNf.mono (filtration.le n) le_rfl
  have hind : IndepFun (A.indicator (generationSize n)) (fun ω i => ω n i)
      (offspringArrayLaw μ) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_filtration_row μ n) hNf.comap_le
  have key := integral_pow_sum_range_eq_of_indepFun (X := fun i ω => ω n i)
    (fun i => (measurable_pi_apply i).comp (measurable_pi_apply n)) (iIndepFun_offspring μ n)
    hN hind hs.1 hs.2 fun i => integral_pow_offspring μ hμ hs n i
  have hX : ∀ i, Measurable fun ω : ℕ → ℕ → ℕ => ω n i := fun i =>
    (measurable_pi_apply i).comp (measurable_pi_apply n)
  have h1 := integral_add_compl hA' (integrable_pow_of_mem_Icc
    (P := offspringArrayLaw μ) (hN.sum_range_nat hX) hs)
  have h2 := integral_add_compl hA' (integrable_pow_of_mem_Icc (P := offspringArrayLaw μ) hN hf)
  have e1 : ∫ ω in A, s ^ (∑ i ∈ range (A.indicator (generationSize n) ω), ω n i)
      ∂(offspringArrayLaw μ) = ∫ ω in A, s ^ generationSize (n + 1) ω ∂(offspringArrayLaw μ) :=
    setIntegral_congr_fun hA' fun ω hω => by simp [hω, generationSize_succ]
  have e2 : ∫ ω in Aᶜ, s ^ (∑ i ∈ range (A.indicator (generationSize n) ω), ω n i)
      ∂(offspringArrayLaw μ) = ∫ ω in Aᶜ, genFun p s ^ A.indicator (generationSize n) ω
      ∂(offspringArrayLaw μ) :=
    setIntegral_congr_fun hA'.compl fun ω hω => by simp [Set.indicator_of_notMem hω]
  have e3 : ∫ ω in A, genFun p s ^ A.indicator (generationSize n) ω ∂(offspringArrayLaw μ) =
      ∫ ω in A, genFun p s ^ generationSize n ω ∂(offspringArrayLaw μ) :=
    setIntegral_congr_fun hA' fun ω hω => by simp [hω]
  linarith

/-- **The branching identity at a fixed generation**: for `k ≤ n`, `j : ℕ` and `s ∈ [0, 1]`,
`𝔼[s ^ Z n; Z k = j] = ℙ(Z k = j) · (f^[n - k](s)) ^ j`, `f` the offspring generating
function: given `Z k = j`, generation `n` is the sum of `j` independent copies of `Z (n - k)`. -/
theorem setIntegral_pow_generationSize_of_le {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) {k n : ℕ} (hkn : k ≤ n) (j : ℕ) :
    ∫ ω in {ω | generationSize k ω = j}, s ^ generationSize n ω ∂(offspringArrayLaw μ) =
      (offspringArrayLaw μ).real {ω | generationSize k ω = j} * ((genFun p)^[n - k] s) ^ j := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [Nat.add_sub_cancel_left]
  have hA : ∀ d, MeasurableSet[filtration (k + d)] {ω | generationSize k ω = j} := fun d =>
    ((measurable_generationSize_filtration k).mono (filtration.mono (Nat.le_add_right k d))
      le_rfl) (measurableSet_singleton j)
  induction d generalizing s with
  | zero =>
    rw [add_zero, setIntegral_congr_fun (filtration.le k _ (hA 0)) (g := fun _ => s ^ j)
      fun ω hω => by rw [show generationSize k ω = j from hω], setIntegral_const,
      smul_eq_mul, Function.iterate_zero_apply]
  | succ d ih =>
    rw [← add_assoc, setIntegral_pow_generationSize_succ μ hμ hs (hA d),
      ih (genFun_mem_Icc hp hp1 hs) (Nat.le_add_right k d), Function.iterate_succ_apply]

/-- **Survival to generation `n` jointly with the size of generation `k ≤ n`**:
`ℙ(Z n > 0, Z k = j) = ℙ(Z k = j) · (1 - (1 - survivalProb p (n - k)) ^ j)` — each of the `j`
individuals of generation `k` has a line surviving `n - k` further generations independently. Here
`p` is the offspring law. -/
theorem measureReal_generationSize_pos_and_eq {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k)
    {k n : ℕ} (hkn : k ≤ n) (j : ℕ) :
    (offspringArrayLaw μ).real {ω | 0 < generationSize n ω ∧ generationSize k ω = j} =
      (offspringArrayLaw μ).real {ω | generationSize k ω = j} *
        (1 - (1 - survivalProb p (n - k)) ^ j) := by
  have hB : MeasurableSet {ω | generationSize n ω = 0} :=
    measurable_generationSize n (measurableSet_singleton 0)
  have h := setIntegral_pow_generationSize_of_le μ hμ (s := 0) ⟨le_rfl, zero_le_one⟩ hkn j
  have hfun : (fun ω => (0 : ℝ) ^ generationSize n ω) =
      {ω | generationSize n ω = 0}.indicator 1 := by
    funext ω
    by_cases hω : generationSize n ω = 0 <;> simp [hω]
  rw [hfun, integral_indicator_one hB, measureReal_restrict_apply hB] at h
  have hd := measureReal_inter_add_sdiff (μ := offspringArrayLaw μ)
    (s := {ω | generationSize k ω = j}) hB
  have hset : {ω | 0 < generationSize n ω ∧ generationSize k ω = j} =
      {ω | generationSize k ω = j} \ {ω | generationSize n ω = 0} := by
    ext ω
    simp [Nat.pos_iff_ne_zero, and_comm]
  rw [hset, survivalProb, sub_sub_cancel, Set.inter_comm] at *
  rw [Set.inter_comm] at h
  linarith

/-- The point masses of a count `N` under a probability measure form a law on `ℕ`. -/
theorem hasSum_measureReal_setOf_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : Ω → ℕ} (hN : Measurable N) :
    HasSum (fun j => P.real {ω | N ω = j}) 1 := by
  have := Measure.isProbabilityMeasure_map (μ := P) hN.aemeasurable
  exact hasSum_of_measureReal_singleton_eq (μ := P.map N)
    fun j => map_measureReal_apply hN (measurableSet_singleton j)

/-- **The mean of generation `k` as a series**: under a finite mean `m`,
`∑ j, j · ℙ(Z k = j) = m ^ k`. At `m = 1` the weights `j · ℙ(Z k = j)` are the size-biased law
of `Z k`. -/
theorem hasSum_mul_measureReal_generationSize_eq {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k)
    {m : ℝ} (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (k : ℕ) :
    HasSum (fun j : ℕ => (j : ℝ) * (offspringArrayLaw μ).real {ω | generationSize k ω = j})
      (m ^ k) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hm0 : 0 ≤ m := hm.nonneg fun k => mul_nonneg k.cast_nonneg (hp k)
  have hZ := measurable_generationSize k
  have hl : ∑' j : ℕ, (j : ℝ≥0∞) * (offspringArrayLaw μ).map (generationSize k) {j} =
      ENNReal.ofReal (m ^ k) := by
    rw [← lintegral_countable', lintegral_map measurable_from_nat hZ, lintegral_generationSize,
      lintegral_natCast_eq_ofReal μ hμ hm, ENNReal.ofReal_pow hm0]
  have hne : ∀ j : ℕ, (j : ℝ≥0∞) * (offspringArrayLaw μ).map (generationSize k) {j} ≠ ∞ :=
    fun j => ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (measure_ne_top _ _)
  have hs := (ENNReal.summable_toReal (hl ▸ ENNReal.ofReal_ne_top)).hasSum
  rw [← ENNReal.tsum_toReal_eq hne, hl, ENNReal.toReal_ofReal (pow_nonneg hm0 k)] at hs
  convert hs using 2 with j
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
    map_measureReal_apply hZ (measurableSet_singleton j)]
  rfl

/-- For an offspring law `p` of mean `1` and finite variance `σ ^ 2 ≠ 0`, the survival probabilities
tend to `0`, and `survivalProb p n / survivalProb p (n + k) → 1` for every fixed shift `k`. -/
theorem tendsto_survivalProb_critical {p : ℕ → ℝ} {σ : ℝ} (hp : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (k : ℕ) :
    Tendsto (survivalProb p) atTop (𝓝 0) ∧
      Tendsto (fun n => survivalProb p n / survivalProb p (n + k)) atTop (𝓝 1) := by
  have hL : 0 < 2 / σ ^ 2 := by positivity
  have hK := tendsto_mul_survivalProb_critical hp hp1 hmean hvar hσ
  have hpos : ∀ᶠ n in atTop, 0 < survivalProb p n := by
    filter_upwards [hK.eventually (lt_mem_nhds hL)] with n hn
    exact pos_of_mul_pos_right hn n.cast_nonneg
  refine ⟨(hK.div_atTop tendsto_natCast_atTop_atTop).congr' ?_, ?_⟩
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)
  have hK' : Tendsto (fun n : ℕ => ((n + k : ℕ) : ℝ) * survivalProb p (n + k)) atTop
      (𝓝 (2 / σ ^ 2)) := (tendsto_add_atTop_iff_nat k).2 hK
  have h := (hK.div hK' hL.ne').div (tendsto_natCast_div_add_atTop (k : ℝ)) one_ne_zero
  rw [div_self hL.ne', div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0, (tendsto_add_atTop_nat k).eventually hpos] with n hn hpos'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  simp only [Pi.div_apply]
  push_cast
  field_simp

/-- The conditional probability of `Z k = j` given survival to generation `m + k`, for every
offspring law `p`:
`ℙ(Z k = j) · ∑_{i < j} (1 - survivalProb p m) ^ i · survivalProb p m / survivalProb p (m + k)`. -/
theorem measureReal_cond_generationSize_eq {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k)
    (k j m : ℕ) :
    ((offspringArrayLaw μ)[|{ω | 0 < generationSize (m + k) ω}]).real
        {ω | generationSize k ω = j} =
      (offspringArrayLaw μ).real {ω | generationSize k ω = j} *
        (∑ i ∈ range j, (1 - survivalProb p m) ^ i) *
          (survivalProb p m / survivalProb p (m + k)) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  have hB : MeasurableSet {ω | 0 < generationSize (m + k) ω} :=
    measurable_generationSize (m + k) measurableSet_Ioi
  have hS : (offspringArrayLaw μ).real {ω | 0 < generationSize (m + k) ω} =
      survivalProb p (m + k) := by
    rw [measureReal_def, measure_generationSize_pos μ hμ, ENNReal.toReal_ofReal
      (show 0 ≤ survivalProb p (m + k) from
        sub_nonneg.2 (iterate_genFun_zero_mem_Icc hp hp1 _).2)]
  have hj := measureReal_generationSize_pos_and_eq μ hμ (Nat.le_add_left k m) j
  rw [Nat.add_sub_cancel, ← mul_neg_geom_sum, sub_sub_cancel] at hj
  rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, hS]
  change (survivalProb p (m + k))⁻¹ *
    (offspringArrayLaw μ).real {ω | 0 < generationSize (m + k) ω ∧ generationSize k ω = j} = _
  rw [hj]
  ring

/-- **Kesten's tree at the level of generation sizes**: at mean `1` and finite variance
`σ ^ 2 ≠ 0`, conditioned on survival to generation `n`, the size of generation `k` has, as
`n → ∞`, the size-biased law: `ℙ(Z k = j | Z n > 0) → j · ℙ(Z k = j)`. -/
theorem tendsto_cond_generationSize_eq_critical {p : ℕ → ℝ} {σ : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (k j : ℕ) :
    Tendsto (fun n => ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real
        {ω | generationSize k ω = j}) atTop
      (𝓝 (j * (offspringArrayLaw μ).real {ω | generationSize k ω = j})) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  obtain ⟨hS0, hratio⟩ := tendsto_survivalProb_critical hp hp1 hmean hvar hσ k
  rw [← tendsto_add_atTop_iff_nat k]
  simp_rw [measureReal_cond_generationSize_eq μ hμ k j]
  have hG : Tendsto (fun m => ∑ i ∈ range j, (1 - survivalProb p m) ^ i) atTop (𝓝 j) := by
    simpa using tendsto_finsetSum (range j) fun i _ =>
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hS0).pow i
  have h := ((tendsto_const_nhds (x := (offspringArrayLaw μ).real
    {ω | generationSize k ω = j})).mul hG).mul hratio
  convert h using 2
  ring

/-- **The conditioned law of a generation converges in total variation**: at mean `1` and
finite variance `σ ^ 2 ≠ 0`, the law of `Z k` given `Z n > 0` converges, as `n → ∞`, to the
size-biased law `j ↦ j · ℙ(Z k = j)` in `ℓ¹` (twice the total-variation distance). -/
theorem tendsto_tsum_abs_cond_generationSize_eq_sub_critical {p : ℕ → ℝ} {σ : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (k : ℕ) :
    Tendsto (fun n => ∑' j : ℕ, |((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real
        {ω | generationSize k ω = j} -
          j * (offspringArrayLaw μ).real {ω | generationSize k ω = j}|) atTop (𝓝 0) := by
  have hp : ∀ k, 0 ≤ p k := fun k => hμ k ▸ measureReal_nonneg
  have hp1 : HasSum p 1 := hasSum_of_measureReal_singleton_eq hμ
  set b : ℕ → ℝ := fun j => j * (offspringArrayLaw μ).real {ω | generationSize k ω = j}
  set a : ℕ → ℕ → ℝ := fun n j =>
    ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real {ω | generationSize k ω = j}
  have hb : HasSum b 1 := by
    simpa using hasSum_mul_measureReal_generationSize_eq μ hμ hmean k
  have hb0 : ∀ j, 0 ≤ b j := fun j => mul_nonneg j.cast_nonneg measureReal_nonneg
  have hpos : ∀ᶠ n in atTop, 0 < survivalProb p n := by
    have hK := tendsto_mul_survivalProb_critical hp hp1 hmean hvar hσ
    filter_upwards [hK.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 2 / σ ^ 2))]
      with n hn
    exact pos_of_mul_pos_right hn n.cast_nonneg
  have ha : ∀ᶠ n in atTop, HasSum (a n) 1 := by
    filter_upwards [hpos] with n hn
    have hne : offspringArrayLaw μ {ω | 0 < generationSize n ω} ≠ 0 := by
      rw [measure_generationSize_pos μ hμ]
      exact (ENNReal.ofReal_pos.2 hn).ne'
    have := cond_isProbabilityMeasure (μ := offspringArrayLaw μ) hne
    exact hasSum_measureReal_setOf_eq _ (measurable_generationSize k)
  have hmax : Tendsto (fun n => ∑' j, max (b j - a n j) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n j => max (b j - a n j) 0)
      (g := fun _ => 0) hb.summable (fun j => by
        have h := ((tendsto_const_nhds (x := b j)).sub
          (tendsto_cond_generationSize_eq_critical μ hμ hmean hvar hσ k j)).max
            (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [b, a] using h)
      (Eventually.of_forall fun n j => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ measureReal_nonneg) (hb0 j))
    simpa using h
  have habs : ∀ x y : ℝ, |x - y| = x - y + 2 * max (y - x) 0 := fun x y => by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
  have h2 := hmax.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [ha] with n hn
  have hsm : Summable fun j => max (b j - a n j) 0 :=
    hb.summable.of_nonneg_of_le (fun _ => le_max_right _ _) fun j =>
      max_le (sub_le_self _ measureReal_nonneg) (hb0 j)
  have h := (hn.sub hb).add (hsm.hasSum.mul_left 2)
  rw [sub_self, zero_add] at h
  refine (h.tsum_eq.symm.trans (tsum_congr fun j => (habs _ _).symm)).symm.trans ?_ |>.symm
  rfl

/-- In the one-step case `k = 1`, `ℙ(Z 1 = j) = p j`, `p` the offspring law. -/
theorem measureReal_generationSize_one_eq {p : ℕ → ℝ} (hμ : ∀ k, μ.real {k} = p k) (j : ℕ) :
    (offspringArrayLaw μ).real {ω | generationSize 1 ω = j} = p j := by
  have hset : {ω : ℕ → ℕ → ℕ | generationSize 1 ω = j} = (fun ω => ω 0 0) ⁻¹' {j} := by
    ext ω
    simp [generationSize_succ]
  rw [hset, ← map_measureReal_apply (f := fun ω : ℕ → ℕ → ℕ => ω 0 0)
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0)) (measurableSet_singleton j),
    map_offspring, hμ]

/-- **The root of Kesten's tree**: at mean `1` and finite variance `σ ^ 2 ≠ 0`, the number of
children of the ancestor, given survival to generation `n`, has in the limit `n → ∞` the size-biased
offspring law: `ℙ(Z 1 = j | Z n > 0) → j · p j`, `p` the offspring law. -/
theorem tendsto_cond_generationSize_one_eq_critical {p : ℕ → ℝ} {σ : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) (j : ℕ) :
    Tendsto (fun n => ((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real
        {ω | generationSize 1 ω = j}) atTop (𝓝 (j * p j)) := by
  have h := tendsto_cond_generationSize_eq_critical μ hμ hmean hvar hσ 1 j
  rwa [measureReal_generationSize_one_eq μ hμ j] at h

/-- **The root of Kesten's tree, in total variation**: at mean `1` and finite variance `σ ^ 2 ≠ 0`,
the law of `Z 1` given `Z n > 0` converges in `ℓ¹` to the size-biased offspring law `j ↦ j · p j`,
`p` the offspring law. -/
theorem tendsto_tsum_abs_cond_generationSize_one_sub_critical {p : ℕ → ℝ} {σ : ℝ}
    (hμ : ∀ k, μ.real {k} = p k) (hmean : HasSum (fun k : ℕ => (k : ℝ) * p k) 1)
    (hvar : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) (σ ^ 2)) (hσ : σ ≠ 0) :
    Tendsto (fun n => ∑' j : ℕ, |((offspringArrayLaw μ)[|{ω | 0 < generationSize n ω}]).real
        {ω | generationSize 1 ω = j} - j * p j|) atTop (𝓝 0) := by
  simpa only [measureReal_generationSize_one_eq μ hμ] using
    tendsto_tsum_abs_cond_generationSize_eq_sub_critical μ hμ hmean hvar hσ 1

end GaltonWatson
