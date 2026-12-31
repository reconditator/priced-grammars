/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ConditionalProbability
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.Analysis.ProductFirstOrder
import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# Kesten's tree at the level of generation sizes, multitype

For the multitype Galton–Watson process `Z` of
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/Process.lean` (finite type set `V`,
offspring laws `μ R` on `V → ℕ`), this module proves, for every family of offspring laws, the joint
law of survival to generation `n` and the census `Z k = j` of an earlier generation, and the
conditional probability `ℙ(Z k = j | Z n ≠ 0)` in closed form; under a mean matrix with a right
eigenvector it sums the census series `∑ j, ⟨j, v⟩ · ℙ(Z k = j)`. For the offspring laws of a
critical probabilistic monotone polynomial system with an irreducible mean matrix it proves the
size-level form of Kesten's theorem: conditioned on survival to generation `n`, the law of the
census `Z k` converges as `n → ∞` to the `v`-size-biased law `j ↦ ⟨j, v⟩ · ℙ(Z k = j) / v R`,
`v` the right Perron vector, pointwise and in total variation; at `k = 1` this is the
`v`-size-biased offspring law of the ancestor.

## Main results

The branching identity itself, `𝔼[∏ S, s S ^ Z n S; Z k = j] =
ℙ(Z k = j) · ∏ S, ((genFun μ)^[n - k] s S) ^ j S` for `k ≤ n`, every start vector and `s` in
the cube, is `MultitypeGaltonWatson.setIntegral_prod_pow_generationVector_eq`; the results below
rest on it. Write `q_m = (genFun μ)^[m] 0` for the vector of extinction probabilities by
generation `m` (one ancestor of each type), so that `1 - q_m R` is the survival probability.

* `MultitypeGaltonWatson.measureReal_generationVector_ne_zero_and_eq` — for every family of
  offspring laws, every start vector and `k ≤ n`,
  `ℙ(Z n ≠ 0, Z k = j) = ℙ(Z k = j) · (1 - ∏ S, q_{n - k}(S) ^ j S)`.
* `MultitypeGaltonWatson.measureReal_cond_generationVector_eq` — from one type-`R` individual,
  for every family of offspring laws and `k ≤ n`,
  `ℙ(Z k = j | Z n ≠ 0) = ℙ(Z k = j) · (1 - ∏ S, q_{n - k}(S) ^ j S) / (1 - q_n(R))`
  (both sides `0` when survival to generation `n` has probability `0`).
* `MultitypeGaltonWatson.hasSum_dotProduct_mul_measureReal_generationVector_eq` — under a real
  mean matrix `M` and `M *ᵥ v = ρ • v` (no sign condition), from every start vector `z₀`,
  `∑ j, ⟨j, v⟩ · ℙ(Z k = j) = ρ ^ k · ⟨z₀, v⟩`;
  `MultitypeGaltonWatson.hasSum_dotProduct_mul_measureReal_generationVector_single` — at
  `ρ = 1` from one type-`R` individual the sum is `v R`, so for `v > 0` the weights
  `⟨j, v⟩ · ℙ(Z k = j) / v R` form a law, the `v`-size-biased law of `Z k`.
* `MultitypeGaltonWatson.tendsto_cond_generationVector_eq_critical` — **Kesten's limit, pointwise**:
  for the offspring laws `F.offspringMeasure` of a monotone polynomial system `F` whose offspring
  measures are probability measures, at an irreducible mean matrix with positive left and right
  eigenvectors `u`, `v` for the eigenvalue `1`, `u ⬝ᵥ v = 1`, and a monomial of positive coefficient
  and degree at least two (the hypotheses of Kolmogorov's estimate
  `MonotonePolySystem.tendsto_mul_one_sub_iterate_evalReal`), from one type-`R` individual,
  `ℙ(Z k = j | Z n ≠ 0) → ⟨j, v⟩ · ℙ(Z k = j) / v R` for every `k` and `j`.
* `MultitypeGaltonWatson.tendsto_tsum_abs_cond_generationVector_eq_sub_critical` — **Kesten's
  limit in total variation**: under the same hypotheses,
  `∑ j, |ℙ(Z k = j | Z n ≠ 0) - ⟨j, v⟩ · ℙ(Z k = j) / v R| → 0`, the sum over `V → ℕ`.
* `MultitypeGaltonWatson.tendsto_cond_generationVector_one_eq_critical`,
  `MultitypeGaltonWatson.tendsto_tsum_abs_cond_generationVector_one_sub_critical` — **the root
  of Kesten's tree**: under the same hypotheses, the offspring vector of the type-`R` ancestor
  given `Z n ≠ 0` has in the limit the `v`-size-biased offspring law
  `j ↦ ⟨j, v⟩ · μ_R{j} / v R`, pointwise and in `ℓ¹`.
* Supporting statements: `MultitypeGaltonWatson.measureReal_generationVector_one_eq_single`
  (from one type-`R` individual, `ℙ(Z 1 = j) = μ_R{j}`, every family of offspring laws),
  `MultitypeGaltonWatson.exists_pos_tendsto_smul_one_sub_iterate_genFun` (under the hypotheses
  of Kolmogorov's estimate, `n • (𝟙 - q_n) → c • v` for some `c > 0`), and
  `tendsto_natCast_mul_one_sub_prod_pow` (if `n • y n → w`, then
  `n · (1 - ∏ i, (1 - y n i) ^ c i) → ∑ i, c i · w i`).

## Modeling decisions

* The process, its sample space of offspring arrays, the law `offspringArrayLaw μ` and the
  filtration are those of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/Process.lean`; the start from one
  type-`R` individual is the start vector `Pi.single R 1`. The identities hold for every family of
  offspring laws (finite or infinite support, finite or infinite means).
* A census is a vector `j : V → ℕ`; the pairing `⟨j, v⟩` is written
  `(fun S => (j S : ℝ)) ⬝ᵥ v`. The orientation is that of
  `MultitypeGaltonWatson.HasMeanMatrix`: `M R S` is the mean number of type-`S` children of a
  type-`R` individual, so the size bias uses the right eigenvector `M *ᵥ v = v`, the vector of
  the Perron martingale `⟨Z n, v⟩`.
* Conditioning is Mathlib's `ProbabilityTheory.cond`, `P[|B]`, read as a real number through
  `Measure.real`. The convergence of laws on the countable set `V → ℕ` is stated as
  convergence of every point mass and of the `ℓ¹` distance, twice the total-variation
  distance; the latter follows from the former since both sides are laws (Scheffé's argument).
* The limit theorems take the offspring laws of a monotone polynomial system through
  `MonotonePolySystem.offspringMeasure`, with probability-measure offspring laws as an
  instance argument (equivalent to the system being probabilistic,
  `MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff`), and exactly the hypotheses
  of Kolmogorov's estimate, from which `n (𝟙 - q_n) → c v` with `c > 0` gives
  `(1 - q_{n - k})_S / (1 - q_n)_R → v S / v R` and
  `1 - ∏ S, q_{n - k}(S) ^ j S = ⟨j, 𝟙 - q_{n - k}⟩ + O(|𝟙 - q_{n - k}| ^ 2)`.
* The normalisation `u ⬝ᵥ v = 1` only fixes Kolmogorov's constant; the limit law
  `⟨j, v⟩ · ℙ(Z k = j) / v R` does not change when `v` is scaled.

## Scope

* Only generation sizes (censuses) are treated: no genealogical tree, no spine, no
  size-biased tree and no local topology are constructed, and the tree-level form of Kesten's
  theorem is not stated.
* The limit theorems are proved only for finitely many offspring vectors per type (monotone
  polynomial systems), because Kolmogorov's estimate is available only there; for general
  offspring laws with finite second moments they are not proved.
* The limit theorems take an irreducible mean matrix of spectral radius `1` with a nonlinear
  monomial; reducible mean matrices, and the subcritical and supercritical cases, are not
  covered.
* The limit law is identified for the census of a single generation `Z k` from one ancestor;
  joint laws of several generations given survival, and starts from several ancestors, are not
  stated in the limit.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H.
  Poincaré Probab. Statist. 22 (1986).
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of `L log L` criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995), §2.
* T. Kurtz, R. Lyons, R. Pemantle, Y. Peres, *A conceptual proof of the Kesten–Stigum theorem
  for multi-type branching processes*, in *Classical and Modern Branching Processes*, IMA Vol.
  Math. Appl. 84, Springer, 1997.

## Tags

multitype Galton–Watson process, Kesten's tree, size-biased law, critical branching,
conditioning on survival, total variation
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Matrix

/-- If `n • y n → w`, then for every exponent vector `c`,
`n · (1 - ∏ i, (1 - y n i) ^ c i) → ∑ i, c i · w i`. At survival probabilities `y n i` of single
lines this reads: the probability that one of `c i` independent lines of each type `i` survives is,
to first order, the sum of their survival probabilities. -/
theorem tendsto_natCast_mul_one_sub_prod_pow {ι : Type*} [Fintype ι] {y : ℕ → ι → ℝ}
    {w : ι → ℝ} (hw : Tendsto (fun n : ℕ => (n : ℝ) • y n) atTop (𝓝 w)) (c : ι → ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - ∏ i, (1 - y n i) ^ c i)) atTop
      (𝓝 (∑ i, (c i : ℝ) * w i)) := by
  have hw' := tendsto_pi_nhds.1 hw
  simp only [Pi.smul_apply, smul_eq_mul] at hw'
  have hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 0) := fun i =>
    ((hw' i).div_atTop tendsto_natCast_atTop_atTop).congr' <| by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)
  refine (Finset.univ.tendsto_one_sub_prod_pow_div (s := fun n : ℕ => (n : ℝ)⁻¹) c
    (fun i _ _ => by simpa using (hy i).const_sub 1)
    fun i _ _ => (hw' i).congr fun n => ?_).congr fun n => ?_
  · rw [sub_sub_cancel, div_inv_eq_mul, mul_comm]
  · rw [div_inv_eq_mul, mul_comm]

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*} [Fintype V]

section Identities

variable (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **Survival to generation `n` jointly with the census of generation `k ≤ n`**: from every
start vector, `ℙ(Z n ≠ 0, Z k = j) = ℙ(Z k = j) · (1 - ∏ S, q_{n-k}(S) ^ j S)`, where
`q_m = (genFun μ)^[m] 0` is the vector of extinction probabilities by generation `m` — each of
the `j S` type-`S` individuals of generation `k` has a line surviving `n - k` further generations
independently. -/
theorem measureReal_generationVector_ne_zero_and_eq (z₀ : V → ℕ) {k n : ℕ} (hkn : k ≤ n)
    (j : V → ℕ) :
    (offspringArrayLaw μ).real
        {ω | generationVector z₀ n ω ≠ 0 ∧ generationVector z₀ k ω = j} =
      (offspringArrayLaw μ).real {ω | generationVector z₀ k ω = j} *
        (1 - ∏ S, ((genFun μ)^[n - k] 0 S) ^ j S) := by
  have hB : MeasurableSet {ω | generationVector z₀ n ω = 0} :=
    measurable_generationVector z₀ n (measurableSet_singleton 0)
  have h := setIntegral_prod_pow_generationVector_eq μ z₀ (s := 0) ⟨le_rfl, zero_le_one⟩ hkn j
  have hfun : (fun ω => ∏ S, (0 : V → ℝ) S ^ generationVector z₀ n ω S) =
      {ω | generationVector z₀ n ω = 0}.indicator 1 := by
    funext ω
    rw [Set.indicator_apply]
    simp only [Pi.zero_apply, Fintype.prod_zero_pow_eq_ite, Set.mem_ofPred_eq, Pi.one_apply]
  rw [hfun, integral_indicator_one hB, measureReal_restrict_apply hB] at h
  have hd := measureReal_inter_add_sdiff (μ := offspringArrayLaw μ)
    (s := {ω | generationVector z₀ k ω = j}) hB
  have hset : {ω | generationVector z₀ n ω ≠ 0 ∧ generationVector z₀ k ω = j} =
      {ω | generationVector z₀ k ω = j} \ {ω | generationVector z₀ n ω = 0} := by
    ext ω
    simp [and_comm]
  rw [hset]
  rw [Set.inter_comm] at h
  linarith

variable [DecidableEq V]

/-- **The conditional law of a census given survival, in closed form**: from one type-`R`
individual, for every offspring law and `k ≤ n`,
`ℙ(Z k = j | Z n ≠ 0) = ℙ(Z k = j) · (1 - ∏ S, q_{n-k}(S) ^ j S) / (1 - q_n(R))`, where
`q_m = (genFun μ)^[m] 0`. When `ℙ(Z n ≠ 0) = 0` both sides are `0`. -/
theorem measureReal_cond_generationVector_eq (R : V) {k n : ℕ} (hkn : k ≤ n) (j : V → ℕ) :
    ((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} =
      (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) k ω = j} *
        (1 - ∏ S, ((genFun μ)^[n - k] 0 S) ^ j S) / (1 - (genFun μ)^[n] 0 R) := by
  have hB : MeasurableSet {ω | generationVector (Pi.single R 1) n ω ≠ 0} :=
    (measurable_generationVector _ n (measurableSet_singleton 0)).compl
  rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ← measureReal_def, measureReal_generationVector_ne_zero_single]
  change (1 - (genFun μ)^[n] 0 R)⁻¹ * (offspringArrayLaw μ).real
    {ω | generationVector (Pi.single R 1) n ω ≠ 0 ∧
      generationVector (Pi.single R 1) k ω = j} = _
  rw [measureReal_generationVector_ne_zero_and_eq μ _ hkn j, div_eq_inv_mul, mul_comm]

/-- **The root census**: from one type-`R` individual, the census of generation `1` is the
offspring vector of the ancestor, `ℙ(Z 1 = j) = μ R {j}`. -/
theorem measureReal_generationVector_one_eq_single (R : V) (j : V → ℕ) :
    (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) 1 ω = j} =
      (μ R).real {j} := by
  have hZ : ∀ ω : ℕ → V × ℕ → V → ℕ, generationVector (Pi.single R 1) 1 ω = ω 0 (R, 0) :=
    fun ω => by
      funext S
      rw [generationVector_succ, Fintype.sum_eq_single R fun R' hR' => by simp [hR']]
      simp
  have hset : {ω : ℕ → V × ℕ → V → ℕ | generationVector (Pi.single R 1) 1 ω = j} =
      (fun ω => ω 0 (R, 0)) ⁻¹' {j} := by
    ext ω
    simp [hZ]
  rw [hset, ← map_measureReal_apply (f := fun ω : ℕ → V × ℕ → V → ℕ => ω 0 (R, 0))
    ((measurable_pi_apply (R, 0)).comp (measurable_pi_apply 0)) (measurableSet_singleton j),
    map_offspring]

end Identities

section Mean

variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- **The census series of `⟨Z k, v⟩`**: under a real mean matrix `M` and a right eigenvector
`M *ᵥ v = ρ • v` (no sign condition), from every start vector `z₀`,
`∑ j, ⟨j, v⟩ · ℙ(Z k = j) = ρ ^ k · ⟨z₀, v⟩`. -/
theorem hasSum_dotProduct_mul_measureReal_generationVector_eq (hM : HasMeanMatrix μ M)
    (z₀ : V → ℕ) {v : V → ℝ} {ρ : ℝ} (hv : M *ᵥ v = ρ • v) (k : ℕ) :
    HasSum (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
        (offspringArrayLaw μ).real {ω | generationVector z₀ k ω = j})
      (ρ ^ k * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v)) := by
  classical
  have hs : ∀ j : V → ℕ, MeasurableSet {ω | generationVector z₀ k ω = j} := fun j =>
    measurable_generationVector z₀ k (measurableSet_singleton j)
  have hd : Pairwise (Function.onFun Disjoint fun j : V → ℕ => {ω | generationVector z₀ k ω = j}) :=
    fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  have hU : (⋃ j : V → ℕ, {ω | generationVector z₀ k ω = j}) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector z₀ k ω, rfl⟩
  have h := hasSum_integral_iUnion (μ := offspringArrayLaw μ) hs hd
    (f := fun ω => (fun S => (generationVector z₀ k ω S : ℝ)) ⬝ᵥ v)
    (by rw [hU]; exact (integrable_dotProduct_generationVector hM z₀ k v).integrableOn)
  rw [hU, Measure.restrict_univ] at h
  have hpow : (M ^ k) *ᵥ v = ρ ^ k • v := funext fun i =>
    Matrix.pow_mulVec_eq_of_mulVec_eq (fun i => by rw [hv]; rfl) k i
  have hval : ∫ ω, (fun S => (generationVector z₀ k ω S : ℝ)) ⬝ᵥ v ∂(offspringArrayLaw μ) =
      ρ ^ k * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun S _ => (integrable_generationVector hM z₀ k S).mul_const _]
    simp_rw [integral_mul_const, integral_generationVector hM]
    rw [← dotProduct, ← Matrix.dotProduct_mulVec, hpow, dotProduct_smul, smul_eq_mul, dotProduct]
  rw [hval] at h
  have he : (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
      (offspringArrayLaw μ).real {ω | generationVector z₀ k ω = j}) = fun j =>
        ∫ ω in {ω | generationVector z₀ k ω = j},
          (fun S => (generationVector z₀ k ω S : ℝ)) ⬝ᵥ v ∂(offspringArrayLaw μ) := by
    funext j
    rw [setIntegral_congr_fun (hs j) (g := fun _ => (fun S => (j S : ℝ)) ⬝ᵥ v)
      fun ω (hω : generationVector z₀ k ω = j) => by rw [hω], setIntegral_const, smul_eq_mul,
      mul_comm]
  rw [he]
  exact h

/-- **The size-biased census is a law**: under a real mean matrix `M` and a right eigenvector
`M *ᵥ v = v` for the eigenvalue `1`, from one type-`R` individual,
`∑ j, ⟨j, v⟩ · ℙ(Z k = j) = v R`. For `v > 0` the weights `⟨j, v⟩ · ℙ(Z k = j) / v R` are the
`v`-size-biased law of `Z k`. -/
theorem hasSum_dotProduct_mul_measureReal_generationVector_single [DecidableEq V]
    (hM : HasMeanMatrix μ M) (R : V) {v : V → ℝ} (hv : M *ᵥ v = v) (k : ℕ) :
    HasSum (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
        (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) k ω = j}) (v R) := by
  have h := hasSum_dotProduct_mul_measureReal_generationVector_eq hM (Pi.single R 1)
    (ρ := 1) (by rw [one_smul]; exact hv) k
  have he : (fun S => ((Pi.single R 1 : V → ℕ) S : ℝ)) ⬝ᵥ v = v R := by
    simp [dotProduct, Pi.single_apply]
  rwa [he, one_pow, one_mul] at h

end Mean

section Kesten

variable [DecidableEq V] {F : MonotonePolySystem V}
  [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

omit [DecidableEq V] in
/-- Under the hypotheses of Kolmogorov's estimate, the survival probabilities `y n = 𝟙 - 𝔉^[n](0)`
satisfy `n • y n → c • v` with `c > 0`. Here every offspring law of `F` is a probability law and
`F.meanMatrix` is irreducible, `u` and `v` are strictly positive left and right fixed vectors of it
with `u · v = 1`, and some term of `F` with positive coefficient has degree at least two. -/
theorem exists_pos_tendsto_smul_one_sub_iterate_genFun (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => (n : ℝ) • (1 - (genFun F.offspringMeasure)^[n] 0))
      atTop (𝓝 (c • v)) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hB : 0 < u ⬝ᵥ F.hessianOne v := by
    obtain ⟨R, k, hk, h2⟩ := hnl
    exact Finset.sum_pos' (fun S _ => mul_nonneg (hu S).le
      (F.hessianOne_nonneg (fun T => (hv T).le) S))
      ⟨R, Finset.mem_univ R, mul_pos (hu R) (F.hessianOne_pos hv hk h2)⟩
  refine ⟨(u ⬝ᵥ F.hessianOne v / 2)⁻¹, by positivity, ?_⟩
  rw [hg]
  exact F.tendsto_mul_one_sub_iterate_evalReal hF hM hu hv hum hvm huv hnl

/-- **Kesten's tree at the level of generation sizes, multitype**: for the offspring laws of a
probabilistic monotone polynomial system `F` (finitely many offspring vectors per type) at an
irreducible mean matrix with positive left and right eigenvectors `u`, `v` for the eigenvalue `1`
(`u ⬝ᵥ v = 1`) and a monomial of positive coefficient and degree at least two, from one type-`R`
individual, the census of generation `k` given survival to generation `n` has, as `n → ∞`, the
`v`-size-biased law: `ℙ(Z k = j | Z n ≠ 0) → ⟨j, v⟩ · ℙ(Z k = j) / v R`. -/
theorem tendsto_cond_generationVector_eq_critical (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) (k : ℕ) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) k ω = j} / v R)) := by
  obtain ⟨c, hc, hK⟩ := exists_pos_tendsto_smul_one_sub_iterate_genFun hM hu hv hum hvm huv hnl
  set G := genFun F.offspringMeasure
  set p := (offspringArrayLaw F.offspringMeasure).real
    {ω | generationVector (Pi.single R 1) k ω = j}
  have hx := fun n => iterate_genFun_mem_Icc (μ := F.offspringMeasure)
    (s := 0) ⟨le_rfl, zero_le_one⟩ n
  have hnum := tendsto_natCast_mul_one_sub_prod_pow (y := fun n => 1 - G^[n] 0) hK j
  simp only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel] at hnum
  have hKR : Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ) * (1 - G^[m + k] 0 R)) atTop
      (𝓝 (c * v R)) := by
    have h := (tendsto_add_atTop_iff_nat k).2 (tendsto_pi_nhds.1 hK R)
    simpa using h
  have hden : Tendsto (fun m : ℕ => (m : ℝ) * (1 - G^[m + k] 0 R)) atTop (𝓝 (c * v R)) := by
    have h := hKR.mul (tendsto_natCast_div_add_atTop (k : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hmk : (m : ℝ) + k ≠ 0 := by positivity
    push_cast
    field_simp
  have hcv : c * v R ≠ 0 := (mul_pos hc (hv R)).ne'
  have h := ((tendsto_const_nhds (x := p)).mul hnum).div hden hcv
  have hlim : (p * ∑ S, (j S : ℝ) * (c • v) S) / (c * v R) =
      ((fun S => (j S : ℝ)) ⬝ᵥ v) * p / v R := by
    have hsum : ∑ S, (j S : ℝ) * (c • v) S = c * ((fun S => (j S : ℝ)) ⬝ᵥ v) := by
      rw [dotProduct, mul_sum]
      exact sum_congr rfl fun S _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hvR := (hv R).ne'
    rw [hsum]
    field_simp
  rw [← hlim, ← tendsto_add_atTop_iff_nat k]
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have e : ∀ a b d : ℝ, a * (m * b) / (m * d) = a * b / d := fun a b d => by
    rw [mul_left_comm, mul_div_mul_left _ _ hm']
  simp only [Pi.div_apply]
  rw [measureReal_cond_generationVector_eq _ R (Nat.le_add_left k m) j, Nat.add_sub_cancel, e]

/-- **Kesten's limit in total variation, multitype**: for a probabilistic monotone polynomial system
`F` at an irreducible mean matrix with positive left and right eigenvectors `u`, `v` for the
eigenvalue `1` (`u ⬝ᵥ v = 1`) and a monomial of positive coefficient and degree at least two, from
one type-`R` individual, the law of the census `Z k` given `Z n ≠ 0` converges, as `n → ∞`, to the
`v`-size-biased law `j ↦ ⟨j, v⟩ · ℙ(Z k = j) / v R` in `ℓ¹` over `V → ℕ` (twice the total-variation
distance). -/
theorem tendsto_tsum_abs_cond_generationVector_eq_sub_critical (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) (k : ℕ) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ v) * (offspringArrayLaw F.offspringMeasure).real
            {ω | generationVector (Pi.single R 1) k ω = j} / v R|) atTop (𝓝 0) := by
  set P := offspringArrayLaw F.offspringMeasure
  set b : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
    P.real {ω | generationVector (Pi.single R 1) k ω = j} / v R
  set a : ℕ → (V → ℕ) → ℝ := fun n j =>
    (P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
      {ω | generationVector (Pi.single R 1) k ω = j}
  have hb : HasSum b 1 := by
    have h := (hasSum_dotProduct_mul_measureReal_generationVector_single
      (MonotonePolySystem.hasMeanMatrix_offspringMeasure F) R hvm k).div_const (v R)
    rwa [div_self (hv R).ne'] at h
  have hb0 : ∀ j, 0 ≤ b j := fun j => div_nonneg (mul_nonneg
    (sum_nonneg fun S _ => mul_nonneg (j S).cast_nonneg (hv S).le) measureReal_nonneg) (hv R).le
  have hpos : ∀ᶠ n in atTop,
      P {ω | generationVector (Pi.single R 1) n ω ≠ 0} ≠ 0 := by
    obtain ⟨c, hc, hK⟩ := exists_pos_tendsto_smul_one_sub_iterate_genFun hM hu hv hum hvm huv hnl
    have hKR := tendsto_pi_nhds.1 hK R
    filter_upwards [hKR.eventually (lt_mem_nhds (by simpa using mul_pos hc (hv R)))] with n hn
    have hy : 0 < 1 - (genFun F.offspringMeasure)^[n] 0 R := by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at hn
      exact pos_of_mul_pos_right hn n.cast_nonneg
    intro h0
    have := measureReal_generationVector_ne_zero_single F.offspringMeasure R n
    rw [measureReal_def, h0, ENNReal.toReal_zero] at this
    linarith
  have ha : ∀ᶠ n in atTop, HasSum (a n) 1 := by
    filter_upwards [hpos] with n hn
    have := cond_isProbabilityMeasure (μ := P) hn
    have hs : ∀ j : V → ℕ, MeasurableSet {ω | generationVector (Pi.single R 1) k ω = j} :=
      fun j => measurable_generationVector _ k (measurableSet_singleton j)
    have hd : Pairwise (Function.onFun Disjoint
        fun j : V → ℕ => {ω | generationVector (Pi.single R 1) k ω = j}) :=
      fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
    have hU : (⋃ j : V → ℕ, {ω | generationVector (Pi.single R 1) k ω = j}) = Set.univ :=
      Set.iUnion_eq_univ_iff.2 fun ω => ⟨generationVector (Pi.single R 1) k ω, rfl⟩
    have h := hasSum_integral_iUnion (μ := P[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}])
      hs hd (f := fun _ => (1 : ℝ)) (integrable_const _).integrableOn
    simp only [hU, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact h
  have hmax : Tendsto (fun n => ∑' j, max (b j - a n j) 0) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := fun n j => max (b j - a n j) 0)
      (g := fun _ => 0) hb.summable (fun j => by
        have h := ((tendsto_const_nhds (x := b j)).sub
          (tendsto_cond_generationVector_eq_critical hM hu hv hum hvm huv hnl R k j)).max
            (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [b, a, P] using h)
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

/-- **The root of Kesten's tree, multitype**: for a probabilistic monotone polynomial system `F` at
an irreducible mean matrix with positive left and right eigenvectors `u`, `v` for the eigenvalue `1`
(`u ⬝ᵥ v = 1`) and a monomial of positive coefficient and degree at least two, the offspring vector
of the type-`R` ancestor given survival to generation `n` has, as `n → ∞`, the `v`-size-biased
offspring law of type `R`: `ℙ(Z 1 = j | Z n ≠ 0) → ⟨j, v⟩ · μ_R{j} / v R`. -/
theorem tendsto_cond_generationVector_one_eq_critical (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) (j : V → ℕ) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j}) atTop
      (𝓝 (((fun S => (j S : ℝ)) ⬝ᵥ v) * (F.offspringMeasure R).real {j} / v R)) := by
  have h := tendsto_cond_generationVector_eq_critical hM hu hv hum hvm huv hnl R 1 j
  rwa [measureReal_generationVector_one_eq_single] at h

/-- **The root of Kesten's tree in total variation, multitype**: for a probabilistic monotone
polynomial system `F` at an irreducible mean matrix with positive left and right eigenvectors `u`,
`v` for the eigenvalue `1` (`u ⬝ᵥ v = 1`) and a monomial of positive coefficient and degree at least
two, the law of the offspring vector of the type-`R` ancestor given `Z n ≠ 0` converges in `ℓ¹` over
`V → ℕ` to the `v`-size-biased offspring law `j ↦ ⟨j, v⟩ · μ_R{j} / v R`. -/
theorem tendsto_tsum_abs_cond_generationVector_one_sub_critical
    (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R : V) :
    Tendsto (fun n => ∑' j : V → ℕ, |((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) 1 ω = j} -
          ((fun S => (j S : ℝ)) ⬝ᵥ v) * (F.offspringMeasure R).real {j} / v R|) atTop
      (𝓝 0) := by
  simpa only [measureReal_generationVector_one_eq_single] using
    tendsto_tsum_abs_cond_generationVector_eq_sub_critical hM hu hv hum hvm huv hnl R 1

end Kesten

end MultitypeGaltonWatson
