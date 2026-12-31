/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum
import PricedGrammars.Classical.Probability.GaltonWatson.RandomSum

/-!
# The multitype Galton–Watson process

The multitype Galton–Watson process with a finite set `V` of types and offspring laws `μ R` on
`V → ℕ`, built as random variables on the canonical sample space of offspring arrays
`ω : ℕ → V × ℕ → V → ℕ` (`ω n (R, i)` is the offspring vector of the `i`-th type-`R`
individual of generation `n`), under the law making all entries independent, the entry
`ω n (R, i)` with law `μ R`. The generation vectors from a start vector `z₀` are `Z 0 = z₀` and
`Z (n + 1) S = ∑ R, ∑_{i < Z n R} ω n (R, i) S`. The statements on the offspring generating
function `MultitypeGaltonWatson.genFun` become statements about this process:
`𝔼[∏ S, s S ^ Z n S] = ∏ R, ((genFun μ)^[n] s R) ^ z₀ R`, the branching property on an event of
a fixed generation, the extinction probabilities, the means `z₀ ᵥ* M ^ n`, the conditional mean
`Z n ᵥ* M`, the Perron martingale `⟨Z n, v⟩ / ρ ^ n` and its almost sure convergence. Each step
of an induction is a product or sum over a random finite index set
(`ProbabilityTheory.integral_mul_prod_finset_eq_of_indep`,
`ProbabilityTheory.lintegral_mul_sum_finset_eq_of_indep`) applied to row `n` and the set of
individuals of generation `n`, which is independent of it. The last section gives the joint law of
the first generations: a product of one-step probabilities, and its generating function.

## Main definitions

* `MultitypeGaltonWatson.offspringArrayLaw` — the law of the offspring array: all entries
  independent, the entry of a type-`R` individual with law `μ R`.
* `MultitypeGaltonWatson.generationVector` — the generation vectors `Z n` from a start vector.
* `MultitypeGaltonWatson.filtration` — the filtration by generations: time `n` knows the rows
  `m < n`.
* `MultitypeGaltonWatson.stepProb` — `stepProb μ z z'`, the probability that a population `z` has
  the children `z'`, counted by type.
* `MultitypeGaltonWatson.nestedIterate` — `s₀ · F(s₁ · F(⋯ F(s_n · t)))` for an operator `F` on real
  vectors.

## Main results

The results listed below take a finite type set `V` and a probability measure `μ R` on `V → ℕ`
for every type `R`, and hold for every start vector `z₀ : V → ℕ` unless the start is one
type-`R₀` individual (`Pi.single R₀ 1`, the theorems ending in `_single`). The
generating-function statements take `s` in the cube `[0, 1]^V`. The real mean statements take a
real mean matrix, `HasMeanMatrix μ M`.

* `MultitypeGaltonWatson.iIndepFun_offspring`, `MultitypeGaltonWatson.map_offspring`,
  `MultitypeGaltonWatson.indep_filtration_row` — the offspring vectors of a row are independent,
  a type-`R` entry has law `μ R`, and row `n` is independent of the rows before it.
* `MultitypeGaltonWatson.measurable_generationVector_filtration`,
  `MultitypeGaltonWatson.stronglyAdapted_generationVector` — `Z n` is measurable with respect to
  the rows before `n`.
* `MultitypeGaltonWatson.measurableSet_forall_exists_generationVector_ne_zero` — the arrays in
  which every generation `n` holds a type `S` with `P n S` form a measurable set, for any `P`.
* `MultitypeGaltonWatson.integral_prod_pow_generationVector` (and `_single`) —
  `𝔼[∏ S, s S ^ Z n S] = ∏ R, ((genFun μ)^[n] s R) ^ z₀ R`, from one type-`R₀` individual
  `(genFun μ)^[n] s R₀`.
* `MultitypeGaltonWatson.setIntegral_prod_pow_generationVector_succ`,
  `MultitypeGaltonWatson.setIntegral_prod_pow_generationVector_add`,
  `MultitypeGaltonWatson.setIntegral_prod_pow_generationVector_eq` — the branching property: on
  an event `A` known at time `k`, `𝔼[∏ S, s S ^ Z (k + m) S; A]` is
  `𝔼[∏ S, ((genFun μ)^[m] s S) ^ Z k S; A]`; on `{Z k = j}`, for `k ≤ n`, it is
  `ℙ(Z k = j) · ∏ S, ((genFun μ)^[n - k] s S) ^ j S`.
* `MultitypeGaltonWatson.measure_generationVector_eq_zero`,
  `MultitypeGaltonWatson.measure_exists_generationVector_eq_zero` (and `_single`),
  `MultitypeGaltonWatson.measureReal_generationVector_ne_zero_single` —
  `ℙ(Z n = 0) = ∏ R, ((genFun μ)^[n] 0 R) ^ z₀ R`, the extinction probability is
  `∏ R, (extinctionVector μ R) ^ z₀ R`, and from one type-`R₀` individual
  `ℙ(Z n ≠ 0) = 1 - (genFun μ)^[n] 0 R₀`.
* `MultitypeGaltonWatson.lintegral_generationVector` — for every family of offspring laws (no
  moment hypothesis), `𝔼[Z n S] = (z₀ ᵥ* (lmeanMatrix μ) ^ n) S` in `ℝ≥0∞`.
* `MultitypeGaltonWatson.integral_generationVector` (and `_single`),
  `MultitypeGaltonWatson.integrable_generationVector` — under `HasMeanMatrix μ M`, every `Z n S`
  is integrable with `𝔼[Z n S] = (z₀ ᵥ* M ^ n) S`, from one type-`R₀` individual `(M ^ n) R₀ S`.
* `MultitypeGaltonWatson.condExp_generationVector_succ` — under `HasMeanMatrix μ M`,
  `𝔼[Z (n + 1) S | filtration n] = (Z n ᵥ* M) S` almost surely.
* `MultitypeGaltonWatson.martingale_dotProduct_div`,
  `MultitypeGaltonWatson.integral_dotProduct_div` — under `HasMeanMatrix μ M`, for a right
  eigenvector `M *ᵥ v = ρ • v` with `ρ ≠ 0` (no sign condition on `v`), `⟨Z n, v⟩ / ρ ^ n` is a
  martingale for `filtration`, of constant mean `⟨z₀, v⟩`.
* `MultitypeGaltonWatson.ae_tendsto_dotProduct_div` — under `HasMeanMatrix μ M`, for
  `M *ᵥ v = ρ • v` with `v ≥ 0` and `ρ > 0`, `⟨Z n, v⟩ / ρ ^ n` converges almost surely to the
  martingale's `Filtration.limitProcess`, by Doob's theorem.
* `MultitypeGaltonWatson.tendsto_mul_measureReal_generationVector_ne_zero` — **Kolmogorov's
  estimate as a probability**, for the offspring laws of a probabilistic monotone polynomial
  system `F` only (finite support): at an irreducible mean matrix with positive left and right
  eigenvectors `u`, `v` for the eigenvalue `1`, `u ⬝ᵥ v = 1`, and a monomial of degree at least
  two, from one type-`R₀` individual `n · ℙ(Z n ≠ 0) → v R₀ / (u ⬝ᵥ F.hessianOne v / 2)`.
* `MultitypeGaltonWatson.natCast_single`, `MultitypeGaltonWatson.natCast_single_dotProduct`,
  `MultitypeGaltonWatson.natCast_single_vecMul_dotProduct` — the start vector `Pi.single R 1` of
  one type-`R` individual read in `ℝ`: it is `Pi.single R 1`, its pairing with `v` is `v R`, and
  `⟨e_R ᵥ* A, w⟩ = Σ_T A R T · w T` for every real matrix `A`.
* `MultitypeGaltonWatson.measure_forall_le_generationVector_eq` — **the joint law of the first
  generations**: the probability that generations `0, …, n` are `j 0, …, j n` is
  `∏_{k < n} stepProb μ (j k) (j (k + 1))` when `j 0 = z₀`, and `0` otherwise;
  `MultitypeGaltonWatson.measure_forall_le_succ_generationVector_eq` — one more generation
  multiplies by one step probability (the Markov property).
* `MultitypeGaltonWatson.integral_prod_prod_pow_generationVector` — the generating function of the
  generations `0, …, n` together, a nested iterate of `genFun μ`; it rests on
  `MultitypeGaltonWatson.integral_mul_prod_pow_generationVector_succ` and
  `MultitypeGaltonWatson.nestedIterate_succ_last`.
* `MultitypeGaltonWatson.measure_ext_of_forall_le` — a finite measure on sequences of count
  vectors and a measure that agrees with it on the events fixing the first entries are equal.

## Modeling decisions

* The offspring laws are probability measures `μ R` on `V → ℕ`, of finite or infinite support;
  `V` is a finite type (a countably infinite type set is not covered: `V → ℕ` is then
  uncountable). A monotone polynomial system enters through
  `MonotonePolySystem.offspringMeasure`; the Kolmogorov statement takes the offspring measures
  to be probability measures, which is equivalent to the system being probabilistic
  (`MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff`).
* The sample space is the canonical one, `ℕ → V × ℕ → V → ℕ` with the product σ-algebra, and
  the probability is `offspringArrayLaw μ`, a product (`Measure.infinitePi`) over generations of
  products over the individuals `(R, i)` of a generation. Individuals of each generation are
  indexed by the flat set `V × ℕ` rather than by `V → ℕ → ·`, so that a row is one independent
  family over `V × ℕ`, the index set of the random-finite-set lemmas. Generation `n + 1` reads
  the first `Z n R` entries of type `R` of row `n`; the other entries are never read. Any process
  with the same offspring laws has the same finite-dimensional laws of `(Z n)`, but that transfer
  is not stated here.
* The process starts from an arbitrary vector `z₀` of individuals; the start from one
  individual of type `R₀` is the start vector `Pi.single R₀ 1`, used directly in the `_single`
  statements.
* The filtration is generated by the rows `m < n`, which is larger than the natural filtration
  of `(Z n)`; the conditional-mean and martingale statements are for this filtration.
* The orientation is that of `MultitypeGaltonWatson.HasMeanMatrix`: `M R S` is the mean number
  of type-`S` children of a type-`R` individual, so means propagate as `z₀ ᵥ* M ^ n` and the
  martingale uses a right eigenvector `M *ᵥ v = ρ • v`.
* Moments enter only as the hypothesis `HasMeanMatrix μ M`; the `ℝ≥0∞` statements and the
  generating-function statements need no moment hypothesis.

## Scope

* No limit theorem is proved beyond the almost sure convergence of the Perron martingale and
  Kolmogorov's estimate; the limit is named only as `Filtration.limitProcess`, and nothing is
  said about its mean, its positivity or the event `{limit > 0}`.
* No second moments, no `L²` or `L log L` statement, no conditional limit law (Yaglom) and no
  type-direction limit `Z n / ρ ^ n` are proved here.
* Kolmogorov's estimate is proved for finitely supported offspring laws (monotone polynomial
  systems) only; for general offspring laws of finite variance it is not proved.
* No genealogical tree, spine or size-biased process is constructed; the process is the
  sequence of generation vectors.
* Countably infinite type sets are not covered.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, chapter II.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, chapter V.

## Tags

multitype Galton–Watson process, branching process, generating function, extinction
probability, mean matrix, martingale
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Matrix

namespace Fintype

variable {ι : Type*} [Fintype ι]

/-- `∏ i, 0 ^ x i` is `1` at `x = 0` and `0` elsewhere. -/
theorem prod_zero_pow_eq_ite {M₀ : Type*} [CommMonoidWithZero M₀] (x : ι → ℕ) :
    ∏ i, (0 : M₀) ^ x i = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · simp [hx]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

/-- A product of powers with exponent vector `Pi.single i₀ 1` is the `i₀`-th factor. -/
theorem prod_pow_pi_single_one [DecidableEq ι] {M : Type*} [CommMonoid M] (a : ι → M)
    (i₀ : ι) : ∏ i, a i ^ (Pi.single i₀ 1 : ι → ℕ) i = a i₀ := by
  rw [Fintype.prod_eq_single i₀ fun i hi => by simp [hi]]
  simp

end Fintype

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*}

section Process

variable (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

/-- The law of the offspring array of a multitype Galton–Watson process with offspring laws `μ`:
the entry `ω n (R, i)` is the offspring vector of the `i`-th type-`R` individual of generation
`n`, and all entries are independent, the entry `ω n (R, i)` with law `μ R`. -/
def offspringArrayLaw : Measure (ℕ → V × ℕ → V → ℕ) :=
  Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun j : V × ℕ => μ j.1

/-- The law of the offspring array is a probability measure. -/
instance isProbabilityMeasure_offspringArrayLaw :
    IsProbabilityMeasure (offspringArrayLaw μ) := by
  unfold offspringArrayLaw; infer_instance

/-- The filtration of the offspring array by generations: `filtration n` is generated by the
rows `ω m` with `m < n`. -/
def filtration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → V × ℕ → V → ℕ)) where
  seq n := ⨆ m ∈ Set.Iio n,
    MeasurableSpace.comap (fun ω : ℕ → V × ℕ → V → ℕ => ω m) inferInstance
  mono' _ _ h := biSup_mono fun _ hm => lt_of_lt_of_le hm h
  le' _ := iSup₂_le fun m _ => (measurable_pi_apply m).comap_le

variable {μ}

/-- Row `m` of the offspring array is known at every time `n > m`. -/
theorem measurable_filtration_apply {m n : ℕ} (h : m < n) :
    Measurable[filtration n] fun ω : ℕ → V × ℕ → V → ℕ => ω m :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun m (_ : m ∈ Set.Iio n) =>
    MeasurableSpace.comap (fun ω : ℕ → V × ℕ → V → ℕ => ω m) inferInstance) m h)

variable (μ)

/-- The rows of the offspring array are independent. -/
theorem iIndepFun_row :
    iIndepFun (fun n (ω : ℕ → V × ℕ → V → ℕ) => ω n) (offspringArrayLaw μ) :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

/-- The entries of each row of the offspring array are independent. -/
theorem iIndepFun_offspring (n : ℕ) :
    iIndepFun (fun (j : V × ℕ) (ω : ℕ → V × ℕ → V → ℕ) => ω n j) (offspringArrayLaw μ) :=
  (iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (j : V × ℕ) => μ j.1) (X := fun _ _ => id)
    fun _ _ => measurable_id).precomp (g := fun j => (n, j)) fun _ _ h => (Prod.mk.inj h).2

/-- Row `n` of the offspring array is independent of the rows before it. -/
theorem indep_filtration_row (n : ℕ) :
    Indep (filtration n)
      (MeasurableSpace.comap (fun ω : ℕ → V × ℕ → V → ℕ => ω n) inferInstance)
      (offspringArrayLaw μ) := by
  have h := indep_iSup_of_disjoint (fun m => (measurable_pi_apply m).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_row μ)) (S := Set.Iio n) (T := {n})
    (Set.disjoint_singleton_right.2 (lt_irrefl n))
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h
  exact h

/-- The offspring vector of the `i`-th type-`R` individual of generation `n` has law `μ R`. -/
theorem map_offspring (n : ℕ) (R : V) (i : ℕ) :
    (offspringArrayLaw μ).map (fun ω => ω n (R, i)) = μ R := by
  rw [show (fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i)) =
      (fun f : V × ℕ → V → ℕ => f (R, i)) ∘ (fun ω => ω n) from rfl,
    ← Measure.map_map (measurable_pi_apply (R, i)) (measurable_pi_apply n)]
  unfold offspringArrayLaw
  rw [(measurePreserving_eval_infinitePi
    (fun _ : ℕ => Measure.infinitePi fun j : V × ℕ => μ j.1) n).map_eq,
    (measurePreserving_eval_infinitePi (fun j : V × ℕ => μ j.1) (R, i)).map_eq]

end Process

section Generations

variable [Fintype V]

/-- The **generation vector** of the multitype Galton–Watson process driven by the offspring
array `ω`, started from `z₀ R` individuals of each type `R`: `generationVector z₀ n ω S` is the
number of type-`S` individuals of generation `n`, and generation `n + 1` collects the children of
the first `generationVector z₀ n ω R` type-`R` individuals of row `n`, for every type `R`. -/
def generationVector (z₀ : V → ℕ) : ℕ → (ℕ → V × ℕ → V → ℕ) → V → ℕ
  | 0, _ => z₀
  | n + 1, ω => fun S => ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), ω n (R, i) S

@[simp] theorem generationVector_zero (z₀ : V → ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    generationVector z₀ 0 ω = z₀ := rfl

theorem generationVector_succ (z₀ : V → ℕ) (n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) (S : V) :
    generationVector z₀ (n + 1) ω S =
      ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), ω n (R, i) S := rfl

/-- Generation `n + 1` as a sum over the random finite set of individuals `(R, i)`,
`i < generationVector z₀ n ω R`, of generation `n`. -/
theorem generationVector_succ_eq_sum_biUnion [DecidableEq V] (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (S : V) :
    generationVector z₀ (n + 1) ω S = ∑ j ∈ (univ : Finset V).biUnion
      (fun R => {R} ×ˢ range (generationVector z₀ n ω R)), ω n j S := by
  rw [Finset.sum_biUnion_singleton_product]
  rfl

/-- An empty generation stays empty. -/
theorem generationVector_succ_eq_zero {z₀ : V → ℕ} {n : ℕ} {ω : ℕ → V × ℕ → V → ℕ}
    (h : generationVector z₀ n ω = 0) : generationVector z₀ (n + 1) ω = 0 := by
  funext S
  simp [generationVector_succ, h]

/-- The events `{Z n = 0}` increase with `n`. -/
theorem monotone_setOf_generationVector_eq_zero (z₀ : V → ℕ) :
    Monotone fun n => {ω : ℕ → V × ℕ → V → ℕ | generationVector z₀ n ω = 0} :=
  monotone_nat_of_le_succ fun _ _ h => generationVector_succ_eq_zero h

/-- **Measurability**: the generation vector `Z n` is a measurable function of the rows `ω m`,
`m < n`. -/
theorem measurable_generationVector_filtration (z₀ : V → ℕ) (n : ℕ) :
    Measurable[filtration n] (generationVector z₀ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine @measurable_pi_lambda _ _ _ (filtration (n + 1)) _ _ fun S => ?_
    have hrow := measurable_filtration_apply (V := V) n.lt_succ_self
    exact Finset.measurable_sum _ fun R _ => Measurable.sum_range_nat
      ((measurable_pi_apply R).comp (ih.mono (filtration.mono n.le_succ) le_rfl))
      fun i => (measurable_pi_apply S).comp ((measurable_pi_apply (R, i)).comp hrow)

theorem measurable_generationVector (z₀ : V → ℕ) (n : ℕ) :
    Measurable (generationVector z₀ n) :=
  (measurable_generationVector_filtration z₀ n).mono (filtration.le n) le_rfl

/-- Each coordinate of the generation vector is adapted to the filtration by generations. -/
theorem stronglyAdapted_generationVector (z₀ : V → ℕ) (S : V) :
    StronglyAdapted filtration fun n ω => (generationVector z₀ n ω S : ℝ) := fun n =>
  (measurable_from_nat.comp ((measurable_pi_apply S).comp
    (measurable_generationVector_filtration z₀ n))).stronglyMeasurable

/-- The set of offspring arrays in which every generation `n` holds a type `S` with `P n S` is
measurable, for any `P`. -/
theorem measurableSet_forall_exists_generationVector_ne_zero (z₀ : V → ℕ) (P : ℕ → V → Prop) :
    MeasurableSet {ω : ℕ → V × ℕ → V → ℕ |
      ∀ n, ∃ S, P n S ∧ generationVector z₀ n ω S ≠ 0} := by
  have e : {ω : ℕ → V × ℕ → V → ℕ | ∀ n, ∃ S, P n S ∧ generationVector z₀ n ω S ≠ 0} =
      ⋂ n, ⋃ S, ⋃ (_ : P n S), {ω | generationVector z₀ n ω S ≠ 0} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ =>
    ((measurable_pi_apply S).comp (measurable_generationVector z₀ n))
      (measurableSet_singleton 0).compl

end Generations

section GenFun

variable [Fintype V] (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

/-- Every offspring vector of a type-`R` individual has generating function `genFun μ · R`. -/
theorem integral_prod_pow_offspring {s : V → ℝ} (n : ℕ) (R : V) (i : ℕ) :
    ∫ ω, ∏ S, s S ^ ω n (R, i) S ∂(offspringArrayLaw μ) = genFun μ s R := by
  rw [← integral_map (φ := fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i))
    (f := fun x : V → ℕ => ∏ S, s S ^ x S)
    ((measurable_pi_apply (R, i)).comp (measurable_pi_apply n)).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, map_offspring]
  rfl

/-- **One generation of the generating function, on an event known at time `n`**: for `s` in
the cube `[0, 1]^V` and `A` measurable for `filtration n`,
`𝔼[∏ S, s S ^ Z (n + 1) S; A] = 𝔼[∏ R, (genFun μ s R) ^ Z n R; A]`. -/
theorem setIntegral_prod_pow_generationVector_succ (z₀ : V → ℕ) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) {n : ℕ} {A : Set (ℕ → V × ℕ → V → ℕ)}
    (hA : MeasurableSet[filtration n] A) :
    ∫ ω in A, ∏ S, s S ^ generationVector z₀ (n + 1) ω S ∂(offspringArrayLaw μ) =
      ∫ ω in A, ∏ R, genFun μ s R ^ generationVector z₀ n ω R ∂(offspringArrayLaw μ) := by
  classical
  have hA' : MeasurableSet A := filtration.le n A hA
  have key := integral_mul_prod_finset_eq_of_indep (𝓖 := filtration n) (filtration.le n)
    (X := fun (j : V × ℕ) (ω : ℕ → V × ℕ → V → ℕ) => ω n j)
    (fun j => (measurable_pi_apply j).comp (measurable_pi_apply n)) (iIndepFun_offspring μ n)
    (indep_filtration_row μ n)
    (measurableSet_biUnion_singleton_product_range_eq fun R =>
      (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))
    (g := A.indicator 1) (measurable_const.indicator hA)
    ((integrable_const (1 : ℝ)).indicator hA') (f := fun _ x => ∏ S, s S ^ x S)
    (fun _ => Measurable.of_discrete) (fun _ x => (prod_pow_mem_Icc hs x).1)
    (fun _ x => (prod_pow_mem_Icc hs x).2) (c := fun j => genFun μ s j.1)
    fun j => integral_prod_pow_offspring μ n j.1 j.2
  have e1 : ∀ ω, A.indicator (fun ω => ∏ S, s S ^ generationVector z₀ (n + 1) ω S) ω =
      A.indicator 1 ω * ∏ j ∈ (univ : Finset V).biUnion
        (fun R => {R} ×ˢ range (generationVector z₀ n ω R)), ∏ S, s S ^ ω n j S := fun ω => by
    rw [Finset.prod_comm]
    simp_rw [prod_pow_eq_pow_sum, ← generationVector_succ_eq_sum_biUnion]
    by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : ∀ ω, A.indicator (fun ω => ∏ R, genFun μ s R ^ generationVector z₀ n ω R) ω =
      A.indicator 1 ω * ∏ j ∈ (univ : Finset V).biUnion
        (fun R => {R} ×ˢ range (generationVector z₀ n ω R)), genFun μ s j.1 := fun ω => by
    rw [prod_biUnion_singleton_product]
    simp_rw [prod_const, card_range]
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← integral_indicator hA', ← integral_indicator hA', integral_congr_ae (ae_of_all _ e1),
    integral_congr_ae (ae_of_all _ e2)]
  exact key

/-- **The generating function of generation `n`**: for `s` in the cube `[0, 1]^V`, the
expectation of `∏ S, s S ^ Z n S` from the start vector `z₀` is
`∏ R, ((genFun μ)^[n] s R) ^ z₀ R`. -/
theorem integral_prod_pow_generationVector (z₀ : V → ℕ) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (n : ℕ) :
    ∫ ω, ∏ S, s S ^ generationVector z₀ n ω S ∂(offspringArrayLaw μ) =
      ∏ R, ((genFun μ)^[n] s R) ^ z₀ R := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have h := setIntegral_prod_pow_generationVector_succ μ z₀ hs (n := n) MeasurableSet.univ
    rw [Measure.restrict_univ] at h
    rw [h, ih (genFun_mem_Icc hs), Function.iterate_succ_apply]

/-- **The generating function of generation `n` from one type-`R₀` individual**: for `s` in
the cube, `𝔼[∏ S, s S ^ Z n S] = (genFun μ)^[n] s R₀`. -/
theorem integral_prod_pow_generationVector_single [DecidableEq V] (R₀ : V) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) (n : ℕ) :
    ∫ ω, ∏ S, s S ^ generationVector (Pi.single R₀ 1) n ω S ∂(offspringArrayLaw μ) =
      (genFun μ)^[n] s R₀ := by
  rw [integral_prod_pow_generationVector μ _ hs, Fintype.prod_pow_pi_single_one]

/-- **The branching property in generating-function form**: on an event `A` known at time `k`,
`𝔼[∏ S, s S ^ Z (k + m) S; A] = 𝔼[∏ S, ((genFun μ)^[m] s S) ^ Z k S; A]` for `s` in the
cube. -/
theorem setIntegral_prod_pow_generationVector_add (z₀ : V → ℕ) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) {k : ℕ} {A : Set (ℕ → V × ℕ → V → ℕ)}
    (hA : MeasurableSet[filtration k] A) (m : ℕ) :
    ∫ ω in A, ∏ S, s S ^ generationVector z₀ (k + m) ω S ∂(offspringArrayLaw μ) =
      ∫ ω in A, ∏ S, ((genFun μ)^[m] s S) ^ generationVector z₀ k ω S
        ∂(offspringArrayLaw μ) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, setIntegral_prod_pow_generationVector_succ μ z₀ hs
      (filtration.mono (Nat.le_add_right k m) A hA), ih (genFun_mem_Icc hs),
      Function.iterate_succ_apply]

/-- **The branching identity at a fixed generation**: for `k ≤ n`, `j : V → ℕ` and `s` in the
cube, `𝔼[∏ S, s S ^ Z n S; Z k = j] = ℙ(Z k = j) · ∏ S, ((genFun μ)^[n - k] s S) ^ j S`. -/
theorem setIntegral_prod_pow_generationVector_eq (z₀ : V → ℕ) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) {k n : ℕ} (hkn : k ≤ n) (j : V → ℕ) :
    ∫ ω in {ω | generationVector z₀ k ω = j}, ∏ S, s S ^ generationVector z₀ n ω S
        ∂(offspringArrayLaw μ) =
      (offspringArrayLaw μ).real {ω | generationVector z₀ k ω = j} *
        ∏ S, ((genFun μ)^[n - k] s S) ^ j S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hA : MeasurableSet[filtration k] {ω | generationVector z₀ k ω = j} :=
    measurable_generationVector_filtration z₀ k (measurableSet_singleton j)
  rw [Nat.add_sub_cancel_left, setIntegral_prod_pow_generationVector_add μ z₀ hs hA m,
    setIntegral_congr_fun (filtration.le k _ hA) fun ω (hω : generationVector z₀ k ω = j) => by
      rw [hω], setIntegral_const, smul_eq_mul]

/-- **Extinction by generation `n`**: from the start vector `z₀`,
`ℙ(Z n = 0) = ∏ R, ((genFun μ)^[n] 0 R) ^ z₀ R`. -/
theorem measure_generationVector_eq_zero (z₀ : V → ℕ) (n : ℕ) :
    offspringArrayLaw μ {ω | generationVector z₀ n ω = 0} =
      ENNReal.ofReal (∏ R, ((genFun μ)^[n] 0 R) ^ z₀ R) := by
  have h := integral_prod_pow_generationVector μ z₀ (s := 0) ⟨le_rfl, zero_le_one⟩ n
  have hfun : (fun ω => ∏ S, (0 : V → ℝ) S ^ generationVector z₀ n ω S) =
      {ω | generationVector z₀ n ω = 0}.indicator 1 := by
    funext ω
    rw [Set.indicator_apply]
    simp only [Pi.zero_apply, Fintype.prod_zero_pow_eq_ite, Set.mem_ofPred_eq, Pi.one_apply]
  have hmeas : MeasurableSet {ω | generationVector z₀ n ω = 0} :=
    measurable_generationVector z₀ n (measurableSet_singleton 0)
  rw [hfun, integral_indicator_one hmeas] at h
  rw [← h, ofReal_measureReal]

/-- **The extinction probability**: from the start vector `z₀`, the process dies out with
probability `∏ R, (extinctionVector μ R) ^ z₀ R`. -/
theorem measure_exists_generationVector_eq_zero (z₀ : V → ℕ) :
    offspringArrayLaw μ {ω | ∃ n, generationVector z₀ n ω = 0} =
      ENNReal.ofReal (∏ R, extinctionVector μ R ^ z₀ R) := by
  have h1 := tendsto_measure_iUnion_atTop (μ := offspringArrayLaw μ)
    (monotone_setOf_generationVector_eq_zero z₀)
  have hc : Continuous fun x : V → ℝ => ∏ R, x R ^ z₀ R :=
    continuous_finsetProd _ fun R _ => (continuous_apply R).pow _
  have h2 : Tendsto (fun n => offspringArrayLaw μ {ω | generationVector z₀ n ω = 0}) atTop
      (𝓝 (ENNReal.ofReal (∏ R, extinctionVector μ R ^ z₀ R))) := by
    simp_rw [measure_generationVector_eq_zero μ]
    exact ENNReal.tendsto_ofReal ((hc.tendsto _).comp tendsto_iterate_genFun_zero)
  rw [show {ω | ∃ n, generationVector z₀ n ω = 0} =
      ⋃ n, {ω | generationVector z₀ n ω = 0} by ext; simp]
  exact tendsto_nhds_unique h1 h2

/-- **Extinction by generation `n`** from one type-`R₀` individual:
`ℙ(Z n = 0) = (genFun μ)^[n] 0 R₀`. -/
theorem measure_generationVector_eq_zero_single [DecidableEq V] (R₀ : V) (n : ℕ) :
    offspringArrayLaw μ {ω | generationVector (Pi.single R₀ 1) n ω = 0} =
      ENNReal.ofReal ((genFun μ)^[n] 0 R₀) := by
  rw [measure_generationVector_eq_zero, Fintype.prod_pow_pi_single_one]

/-- **Survival to generation `n`** from one type-`R₀` individual:
`ℙ(Z n ≠ 0) = 1 - (genFun μ)^[n] 0 R₀`. -/
theorem measureReal_generationVector_ne_zero_single [DecidableEq V] (R₀ : V) (n : ℕ) :
    (offspringArrayLaw μ).real {ω | generationVector (Pi.single R₀ 1) n ω ≠ 0} =
      1 - (genFun μ)^[n] 0 R₀ := by
  have hmeas : MeasurableSet {ω | generationVector (Pi.single R₀ 1) n ω = 0} :=
    measurable_generationVector _ n (measurableSet_singleton 0)
  rw [show {ω | generationVector (Pi.single R₀ 1) n ω ≠ 0} =
      {ω | generationVector (Pi.single R₀ 1) n ω = 0}ᶜ from rfl,
    probReal_compl_eq_one_sub hmeas, measureReal_def, measure_generationVector_eq_zero,
    Fintype.prod_pow_pi_single_one, ENNReal.toReal_ofReal
      ((iterate_genFun_mem_Icc ⟨le_rfl, zero_le_one⟩ n).1 R₀)]

/-- **The extinction probability** from one type-`R₀` individual is `extinctionVector μ R₀`. -/
theorem measure_exists_generationVector_eq_zero_single [DecidableEq V] (R₀ : V) :
    offspringArrayLaw μ {ω | ∃ n, generationVector (Pi.single R₀ 1) n ω = 0} =
      ENNReal.ofReal (extinctionVector μ R₀) := by
  rw [measure_exists_generationVector_eq_zero, Fintype.prod_pow_pi_single_one]

end GenFun

section Mean

variable [Fintype V] (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

omit [Fintype V] in
/-- Every offspring vector of a type-`R` individual has `S`-coordinate of mean `lmeanMatrix μ R S`.
-/
theorem lintegral_offspring [Finite V] (n : ℕ) (R : V) (i : ℕ) (S : V) :
    ∫⁻ ω, (ω n (R, i) S : ℝ≥0∞) ∂(offspringArrayLaw μ) = lmeanMatrix μ R S := by
  rw [lmeanMatrix_apply, ← lintegral_map (f := fun x : V → ℕ => (x S : ℝ≥0∞))
    Measurable.of_discrete ((measurable_pi_apply (R, i)).comp (measurable_pi_apply n)),
    map_offspring]

/-- One generation of the mean in `ℝ≥0∞`, on an event `A` known at time `n`, for every family
of offspring laws (finite means or not): the vector `S ↦ 𝔼[Z (n + 1) S; A]` is the vector
`R ↦ 𝔼[Z n R; A]` times the mean matrix `lmeanMatrix μ`. -/
theorem setLIntegral_generationVector_succ (z₀ : V → ℕ) {n : ℕ}
    {A : Set (ℕ → V × ℕ → V → ℕ)} (hA : MeasurableSet[filtration n] A) (S : V) :
    ∫⁻ ω in A, (generationVector z₀ (n + 1) ω S : ℝ≥0∞) ∂(offspringArrayLaw μ) =
      ((fun R => ∫⁻ ω in A, (generationVector z₀ n ω R : ℝ≥0∞) ∂(offspringArrayLaw μ)) ᵥ*
        lmeanMatrix μ) S := by
  classical
  have hA' : MeasurableSet A := filtration.le n A hA
  have hZ : ∀ R, Measurable fun ω : ℕ → V × ℕ → V → ℕ => (generationVector z₀ n ω R : ℝ≥0∞) :=
    fun R => measurable_from_nat.comp ((measurable_pi_apply R).comp
      (measurable_generationVector z₀ n))
  have key := lintegral_mul_sum_finset_eq_of_indep (𝓖 := filtration n) (filtration.le n)
    (X := fun (j : V × ℕ) (ω : ℕ → V × ℕ → V → ℕ) => ω n j)
    (fun j => (measurable_pi_apply j).comp (measurable_pi_apply n))
    (indep_filtration_row μ n)
    (measurableSet_biUnion_singleton_product_range_eq fun R =>
      (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))
    (g := A.indicator 1) (measurable_const.indicator hA)
    (f := fun _ x => (x S : ℝ≥0∞)) (fun _ => Measurable.of_discrete)
    (c := fun j => lmeanMatrix μ j.1 S) fun j => lintegral_offspring μ n j.1 j.2 S
  simp only [Function.comp_apply] at key
  have e1 : ∀ ω, A.indicator (fun ω => (generationVector z₀ (n + 1) ω S : ℝ≥0∞)) ω =
      A.indicator 1 ω * ∑ j ∈ (univ : Finset V).biUnion
        (fun R => {R} ×ˢ range (generationVector z₀ n ω R)), (ω n j S : ℝ≥0∞) := fun ω => by
    simp_rw [generationVector_succ_eq_sum_biUnion, Nat.cast_sum]
    by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : ∀ ω, A.indicator 1 ω * ∑ j ∈ (univ : Finset V).biUnion
        (fun R => {R} ×ˢ range (generationVector z₀ n ω R)), lmeanMatrix μ j.1 S =
      ∑ R, A.indicator (fun ω => (generationVector z₀ n ω R : ℝ≥0∞)) ω * lmeanMatrix μ R S :=
    fun ω => by
      rw [sum_biUnion_singleton_product]
      simp_rw [sum_const, card_range, nsmul_eq_mul]
      by_cases hω : ω ∈ A <;> simp [hω]
  rw [← lintegral_indicator hA', lintegral_congr e1, key, lintegral_congr e2,
    lintegral_finsetSum _ fun R _ => ((hZ R).indicator hA').mul_const _]
  simp_rw [lintegral_mul_const _ ((hZ _).indicator hA'), lintegral_indicator hA']
  rfl

/-- **The mean of generation `n`** in `ℝ≥0∞`, for every family of offspring laws (finite means
or not): from the start vector `z₀`, `𝔼[Z n S] = (z₀ ᵥ* (lmeanMatrix μ) ^ n) S`. -/
theorem lintegral_generationVector [DecidableEq V] (z₀ : V → ℕ) (n : ℕ) (S : V) :
    ∫⁻ ω, (generationVector z₀ n ω S : ℝ≥0∞) ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ≥0∞)) ᵥ* lmeanMatrix μ ^ n) S := by
  suffices h : (fun S => ∫⁻ ω, (generationVector z₀ n ω S : ℝ≥0∞) ∂(offspringArrayLaw μ)) =
      (fun R => (z₀ R : ℝ≥0∞)) ᵥ* lmeanMatrix μ ^ n from congrFun h S
  induction n with
  | zero => funext S; simp
  | succ n ih =>
    funext S
    have h := setLIntegral_generationVector_succ μ z₀ (n := n) MeasurableSet.univ S
    simp only [Measure.restrict_univ] at h
    rw [h, ih, Matrix.vecMul_vecMul, pow_succ]

variable {μ} {M : Matrix V V ℝ}

/-- Under a real mean matrix every generation has finite mean in each type. -/
theorem lintegral_generationVector_ne_top (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ)
    (S : V) : ∫⁻ ω, (generationVector z₀ n ω S : ℝ≥0∞) ∂(offspringArrayLaw μ) ≠ ⊤ := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    have h := setLIntegral_generationVector_succ μ z₀ (n := n) MeasurableSet.univ S
    simp only [Measure.restrict_univ] at h
    rw [h, Matrix.vecMul, dotProduct]
    exact ENNReal.sum_ne_top.2 fun R _ => ENNReal.mul_ne_top (ih R)
      (by rw [hM.lmeanMatrix_eq_map]; exact ENNReal.ofReal_ne_top)

/-- Under a real mean matrix every coordinate of every generation is integrable. -/
theorem integrable_generationVector (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ) (S : V) :
    Integrable (fun ω => (generationVector z₀ n ω S : ℝ)) (offspringArrayLaw μ) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector z₀ n))).aemeasurable
    (f := fun ω => (generationVector z₀ n ω S : ℝ≥0∞)) (μ := offspringArrayLaw μ)
    (lintegral_generationVector_ne_top hM z₀ n S)
  simpa using h

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The set integral of a coordinate of a generation is the real part of its lower integral. -/
theorem setIntegral_generationVector (z₀ : V → ℕ) (n : ℕ)
    (A : Set (ℕ → V × ℕ → V → ℕ)) (S : V) :
    ∫ ω in A, (generationVector z₀ n ω S : ℝ) ∂(offspringArrayLaw μ) =
      (∫⁻ ω in A, (generationVector z₀ n ω S : ℝ≥0∞) ∂(offspringArrayLaw μ)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => (generationVector z₀ n ω S : ℝ))
    (Eventually.of_forall fun ω => Nat.cast_nonneg _)
    (measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector z₀ n))).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

/-- One generation of the mean on an event `A` known at time `n`, under a real mean matrix `M`:
`S ↦ 𝔼[Z (n + 1) S; A]` is `(R ↦ 𝔼[Z n R; A]) ᵥ* M`. -/
theorem setIntegral_generationVector_succ (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) {n : ℕ}
    {A : Set (ℕ → V × ℕ → V → ℕ)} (hA : MeasurableSet[filtration n] A) (S : V) :
    ∫ ω in A, (generationVector z₀ (n + 1) ω S : ℝ) ∂(offspringArrayLaw μ) =
      ((fun R => ∫ ω in A, (generationVector z₀ n ω R : ℝ) ∂(offspringArrayLaw μ)) ᵥ* M)
        S := by
  have hfin : ∀ R, ∫⁻ ω in A, (generationVector z₀ n ω R : ℝ≥0∞) ∂(offspringArrayLaw μ) ≠ ⊤ :=
    fun R => ne_top_of_le_ne_top (lintegral_generationVector_ne_top hM z₀ n R)
      (setLIntegral_le_lintegral A _)
  rw [setIntegral_generationVector, setLIntegral_generationVector_succ μ z₀ hA,
    hM.lmeanMatrix_eq_map]
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
  rw [ENNReal.toReal_sum fun R _ => ENNReal.mul_ne_top (hfin R) ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun R _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM.nonneg R S), setIntegral_generationVector]

/-- **The mean of generation `n`** under a real mean matrix `M`: from the start vector `z₀`,
`𝔼[Z n S] = (z₀ ᵥ* M ^ n) S`. -/
theorem integral_generationVector [DecidableEq V] (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ)
    (S : V) :
    ∫ ω, (generationVector z₀ n ω S : ℝ) ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) S := by
  suffices h : (fun S => ∫ ω, (generationVector z₀ n ω S : ℝ) ∂(offspringArrayLaw μ)) =
      (fun R => (z₀ R : ℝ)) ᵥ* M ^ n from congrFun h S
  induction n with
  | zero => funext S; simp
  | succ n ih =>
    funext S
    have h := setIntegral_generationVector_succ hM z₀ (n := n) MeasurableSet.univ S
    simp only [Measure.restrict_univ] at h
    rw [h, ih, Matrix.vecMul_vecMul, pow_succ]

/-- **The mean of generation `n` from one type-`R₀` individual** under a real mean matrix `M`:
`𝔼[Z n S] = (M ^ n) R₀ S`. -/
theorem integral_generationVector_single [DecidableEq V] (hM : HasMeanMatrix μ M) (R₀ : V)
    (n : ℕ) (S : V) :
    ∫ ω, (generationVector (Pi.single R₀ 1) n ω S : ℝ) ∂(offspringArrayLaw μ) =
      (M ^ n) R₀ S := by
  rw [integral_generationVector hM]
  have h : (fun R => ((Pi.single R₀ 1 : V → ℕ) R : ℝ)) = Pi.single R₀ 1 := by
    funext R
    by_cases hR : R = R₀
    · subst hR; simp
    · simp [hR]
  rw [h, Matrix.single_one_vecMul, Matrix.row_apply]

end Mean

section Martingale

variable [Fintype V] {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
  {M : Matrix V V ℝ}

/-- **One step of the conditional mean**: under a real mean matrix `M`, given the first `n` rows
of the offspring array, the conditional expectation of `Z (n + 1) S` is `(Z n ᵥ* M) S`. -/
theorem condExp_generationVector_succ (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ) (S : V) :
    (offspringArrayLaw μ)[fun ω => (generationVector z₀ (n + 1) ω S : ℝ) | filtration n]
      =ᵐ[offspringArrayLaw μ] fun ω => ((fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S := by
  have hint := integrable_generationVector hM z₀ n
  refine (ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n)
    (integrable_generationVector hM z₀ (n + 1) S)
    (fun A _ _ => (integrable_finsetSum _ fun R _ => (hint R).mul_const _).integrableOn)
    (fun A hA _ => ?_) ?_).symm
  · rw [setIntegral_generationVector_succ hM z₀ hA, integral_finsetSum _ fun R _ =>
      ((hint R).mul_const _).integrableOn]
    simp only [Matrix.vecMul, dotProduct, integral_mul_const]
  · exact (Finset.measurable_sum _ fun R _ => ((measurable_from_nat.comp
      ((measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))).mul_const
        _)).stronglyMeasurable.aestronglyMeasurable

/-- Under a real mean matrix, `⟨Z n, v⟩` is integrable for every real vector `v`. -/
theorem integrable_dotProduct_generationVector (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ)
    (v : V → ℝ) :
    Integrable (fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v)
      (offspringArrayLaw μ) := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun R _ => (integrable_generationVector hM z₀ n R).mul_const _

/-- One generation of `⟨Z n, v⟩` on an event `A` known at time `n`, under a real mean matrix
`M`: `𝔼[⟨Z (n + 1), v⟩; A] = ⟨R ↦ 𝔼[Z n R; A], M *ᵥ v⟩`. -/
theorem setIntegral_dotProduct_generationVector_succ (hM : HasMeanMatrix μ M) (z₀ : V → ℕ)
    {n : ℕ} {A : Set (ℕ → V × ℕ → V → ℕ)} (hA : MeasurableSet[filtration n] A) (v : V → ℝ) :
    ∫ ω in A, (fun R => (generationVector z₀ (n + 1) ω R : ℝ)) ⬝ᵥ v ∂(offspringArrayLaw μ) =
      (fun R => ∫ ω in A, (generationVector z₀ n ω R : ℝ) ∂(offspringArrayLaw μ)) ⬝ᵥ
        (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec]
  simp only [dotProduct]
  rw [integral_finsetSum _ fun S _ =>
    ((integrable_generationVector hM z₀ (n + 1) S).mul_const _).integrableOn]
  simp only [integral_mul_const, setIntegral_generationVector_succ hM z₀ hA]

/-- **The Perron martingale**: under a real mean matrix `M`, for a right eigenvector
`M *ᵥ v = ρ • v` with `ρ ≠ 0`, `⟨Z n, v⟩ / ρ ^ n` is a martingale for the filtration by
generations. No sign condition on `v` is needed. -/
theorem martingale_dotProduct_div (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) {v : V → ℝ} {ρ : ℝ}
    (hv : M *ᵥ v = ρ • v) (hρ : ρ ≠ 0) :
    Martingale (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) filtration
      (offspringArrayLaw μ) := by
  have hmeas : ∀ n, Measurable[filtration n]
      fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n := fun n => by
    simp only [dotProduct]
    exact (Finset.measurable_sum _ fun R _ => ((measurable_from_nat.comp
      ((measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))).mul_const
        _)).div_const _
  refine martingale_nat (fun n => (hmeas n).stronglyMeasurable)
    (fun n => (integrable_dotProduct_generationVector hM z₀ n v).div_const _) fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n)
    ((integrable_dotProduct_generationVector hM z₀ (n + 1) v).div_const _)
    (fun A _ _ => ((integrable_dotProduct_generationVector hM z₀ n v).div_const _).integrableOn)
    (fun A hA _ => ?_) (hmeas n).stronglyMeasurable.aestronglyMeasurable
  rw [integral_div, integral_div, setIntegral_dotProduct_generationVector_succ hM z₀ hA, hv,
    dotProduct_smul, smul_eq_mul, pow_succ]
  simp only [dotProduct]
  rw [integral_finsetSum _ fun S _ =>
    ((integrable_generationVector hM z₀ n S).mul_const _).integrableOn]
  simp only [integral_mul_const]
  field_simp

/-- Under a real mean matrix `M` and a right eigenvector `M *ᵥ v = ρ • v` with `ρ ≠ 0`, the Perron
martingale `⟨Z n, v⟩ / ρ ^ n` has constant mean `⟨z₀, v⟩`, `z₀` the start vector. -/
theorem integral_dotProduct_div (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) {v : V → ℝ} {ρ : ℝ}
    (hv : M *ᵥ v = ρ • v) (hρ : ρ ≠ 0) (n : ℕ) :
    ∫ ω, (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n ∂(offspringArrayLaw μ) =
      (fun R => (z₀ R : ℝ)) ⬝ᵥ v := by
  have h := (martingale_dotProduct_div hM z₀ hv hρ).setIntegral_eq (Nat.zero_le n)
    MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [← h]
  simp

/-- **Convergence of the Perron martingale** (Doob): under a real mean matrix `M`, for a
nonnegative right eigenvector `M *ᵥ v = ρ • v` with `ρ > 0`, `⟨Z n, v⟩ / ρ ^ n` converges almost
surely, to the limit process of the martingale. -/
theorem ae_tendsto_dotProduct_div (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) {v : V → ℝ} {ρ : ℝ}
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) :
    ∀ᵐ ω ∂(offspringArrayLaw μ), Tendsto
      (fun n => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω)) := by
  refine (martingale_dotProduct_div hM z₀ hv hρ.ne').submartingale.ae_tendsto_limitProcess
    (R := Real.toNNReal ((fun R => (z₀ R : ℝ)) ⬝ᵥ v)) fun n => ?_
  have hnn : ∀ ω, 0 ≤ (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n := fun ω =>
    div_nonneg (dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _) hv0)
      (pow_nonneg hρ.le n)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_of_nonneg (hnn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_dotProduct_generationVector hM z₀ n v).div_const _) (Eventually.of_forall hnn),
    integral_dotProduct_div hM z₀ hv hρ.ne']
  rfl

end Martingale

section Kolmogorov

variable [Fintype V] [DecidableEq V]

/-- **Kolmogorov's estimate as a probability**, for the offspring laws of a probabilistic
monotone polynomial system `F` (equivalently, `F.offspringMeasure R` a probability measure for
every type): at an irreducible mean matrix with positive left and right eigenvectors `u`, `v`
for the eigenvalue `1` (`u ⬝ᵥ v = 1`) and a monomial of degree at least two, the process from one
type-`R₀` individual satisfies `n · ℙ(Z n ≠ 0) → v R₀ / (u ⬝ᵥ F.hessianOne v / 2)`. -/
theorem tendsto_mul_measureReal_generationVector_ne_zero {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (hM : F.meanMatrix.IsIrreducible)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V) :
    Tendsto (fun n : ℕ => n * (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}) atTop
      (𝓝 (((u ⬝ᵥ F.hessianOne v / 2)⁻¹ • v) R₀)) := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have h := tendsto_pi_nhds.1
    (F.tendsto_mul_one_sub_iterate_evalReal hF hM hu hv hum hvm huv hnl) R₀
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  simp_rw [measureReal_generationVector_ne_zero_single, hg]
  simpa using h

end Kolmogorov

section SingleStart

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The real cast of the one-individual start vector `Pi.single R 1` is `Pi.single R 1`. -/
theorem natCast_single (R : V) :
    (fun S ↦ ((Pi.single R 1 : V → ℕ) S : ℝ)) = Pi.single R 1 := by
  funext S
  by_cases hS : S = R
  · subst hS; simp
  · simp [hS]

/-- The start vector of one `R`-individual paired with `v` is `v_R`. -/
theorem natCast_single_dotProduct (R : V) (v : V → ℝ) :
    (fun S ↦ ((Pi.single R 1 : V → ℕ) S : ℝ)) ⬝ᵥ v = v R := by
  rw [natCast_single, single_dotProduct, one_mul]

/-- `e_R ᵥ* A ⬝ᵥ w = Σ_T A_{RT} w_T` for the start vector `e_R` of one `R`-individual. -/
theorem natCast_single_vecMul_dotProduct (R : V) (A : Matrix V V ℝ) (w : V → ℝ) :
    (fun S ↦ ((Pi.single R 1 : V → ℕ) S : ℝ)) ᵥ* A ⬝ᵥ w = ∑ T, A R T * w T := by
  rw [natCast_single, Matrix.single_one_vecMul]
  rfl

end SingleStart

end MultitypeGaltonWatson

namespace MultitypeGaltonWatson

/-! ### The joint law of the first generations -/

section FirstGenerations

open ProbabilityTheory
open scoped ENNReal

/-- A finite measure `μ` on sequences of count vectors and a measure `ν` that agrees with it on
every event fixing the first `n + 1` entries, for every `n`, are equal. -/
theorem measure_ext_of_forall_le {I : Type*} [Finite I] (μ ν : Measure (ℕ → I → ℕ))
    [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (j : ℕ → I → ℕ), μ {x | ∀ k ≤ n, x k = j k} = ν {x | ∀ k ≤ n, x k = j k}) :
    μ = ν := by
  refine IsProjectiveLimit.unique (P := fun J => μ.map J.restrict) (fun _ => rfl) fun J => ?_
  obtain ⟨n, hn⟩ : ∃ n, ∀ k ∈ J, k ≤ n := ⟨J.sup id, fun k hk => Finset.le_sup (f := id) hk⟩
  set r : (ℕ → I → ℕ) → Fin (n + 1) → I → ℕ := fun x k => x k
  have hr : Measurable r := measurable_pi_lambda _ fun k => measurable_pi_apply _
  set g : (Fin (n + 1) → I → ℕ) → J → I → ℕ := fun y i =>
    y ⟨i.1, Nat.lt_succ_of_le (hn i.1 i.2)⟩
  have hg : Measurable g := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hfac : (J.restrict : (ℕ → I → ℕ) → J → I → ℕ) = g ∘ r := rfl
  have key : ν.map r = μ.map r := by
    refine Measure.ext_iff_singleton.2 fun y => ?_
    set j : ℕ → I → ℕ := fun k => if hk : k < n + 1 then y ⟨k, hk⟩ else 0
    have hpre : r ⁻¹' {y} = {x | ∀ k ≤ n, x k = j k} := by
      ext x
      constructor
      · rintro rfl k hk
        simp only [j, r, dif_pos (show k < n + 1 by omega)]
      · intro hx
        refine funext fun k => ?_
        exact (hx k (Nat.lt_succ_iff.1 k.2)).trans (dif_pos k.2)
    rw [Measure.map_apply hr (measurableSet_singleton _),
      Measure.map_apply hr (measurableSet_singleton _), hpre, h]
  beta_reduce
  rw [hfac, ← Measure.map_map hg hr, ← Measure.map_map hg hr, key]

/-- **The nested iterate** of an operator `F` on real vectors along marks `s₀, s₁, …` from a last
vector `t`: `s₀ · t` at `n = 0`, and `s₀ · F(·)` of the nested iterate along `s₁, s₂, …` at
`n + 1`. -/
def nestedIterate {V : Type*} (F : (V → ℝ) → V → ℝ) : ℕ → (ℕ → V → ℝ) → (V → ℝ) → V → ℝ
  | 0, s, t => s 0 * t
  | n + 1, s, t => s 0 * F (nestedIterate F n (fun k => s (k + 1)) t)

/-- The nested iterate read from its last mark. -/
theorem nestedIterate_succ_last {V : Type*} (F : (V → ℝ) → V → ℝ) (n : ℕ) (s : ℕ → V → ℝ)
    (t : V → ℝ) :
    nestedIterate F (n + 1) s t = nestedIterate F n s (F (s (n + 1) * t)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [nestedIterate, ih]
    rfl

variable {V : Type*} [Fintype V] (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **One generation of the generating function, against a weight known at time `n`**: for `s` in
the cube and an integrable `g` measurable for the first `n` rows of the offspring array,
`𝔼[g ∏_S s_S ^ Z_{n+1}(S)] = 𝔼[g ∏_R G(s)_R ^ Z_n(R)]`, `G` the offspring generating function. -/
theorem integral_mul_prod_pow_generationVector_succ (z₀ : V → ℕ) {s : V → ℝ}
    (hs : s ∈ Set.Icc (0 : V → ℝ) 1) {n : ℕ} {g : (ℕ → V × ℕ → V → ℕ) → ℝ}
    (hg : Measurable[filtration n] g) (hgi : Integrable g (offspringArrayLaw μ)) :
    ∫ ω, g ω * ∏ S, s S ^ generationVector z₀ (n + 1) ω S ∂(offspringArrayLaw μ) =
      ∫ ω, g ω * ∏ R, genFun μ s R ^ generationVector z₀ n ω R ∂(offspringArrayLaw μ) := by
  classical
  have key := integral_mul_prod_finset_eq_of_indep (𝓖 := filtration n) (filtration.le n)
    (X := fun (j : V × ℕ) (ω : ℕ → V × ℕ → V → ℕ) => ω n j)
    (fun j => (measurable_pi_apply j).comp (measurable_pi_apply n)) (iIndepFun_offspring μ n)
    (indep_filtration_row μ n)
    (measurableSet_biUnion_singleton_product_range_eq fun R =>
      (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))
    hg hgi (f := fun _ x => ∏ S, s S ^ x S)
    (fun _ => Measurable.of_discrete) (fun _ x => (prod_pow_mem_Icc hs x).1)
    (fun _ x => (prod_pow_mem_Icc hs x).2) (c := fun j => genFun μ s j.1)
    fun j => integral_prod_pow_offspring μ n j.1 j.2
  simp only [Function.comp_apply] at key
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (key.trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  · beta_reduce
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow_eq_pow_sum, ← generationVector_succ_eq_sum_biUnion]
  · beta_reduce
    rw [Finset.prod_biUnion_singleton_product]
    simp_rw [Finset.prod_const, Finset.card_range]

/-- **The generating function of the first generations of the process**: for marks `s₀, …, s_n` and
`t` in the cube, `𝔼[∏_{k ≤ n} ∏_S s_k(S) ^ Z_k(S) · ∏_S t_S ^ Z_n(S)]` from the start vector `z₀` is
`∏_S (nested iterate of the offspring generating function)_S ^ z₀(S)`. -/
theorem integral_prod_prod_pow_generationVector (z₀ : V → ℕ) {s : ℕ → V → ℝ}
    (hs : ∀ k, s k ∈ Set.Icc (0 : V → ℝ) 1) (n : ℕ) {t : V → ℝ}
    (ht : t ∈ Set.Icc (0 : V → ℝ) 1) :
    ∫ ω, (∏ k ∈ Finset.range (n + 1), ∏ S, s k S ^ generationVector z₀ k ω S) *
        ∏ S, t S ^ generationVector z₀ n ω S ∂(offspringArrayLaw μ) =
      ∏ S, nestedIterate (genFun μ) n s t S ^ z₀ S := by
  induction n generalizing t with
  | zero => simp [nestedIterate, mul_pow, Finset.prod_mul_distrib]
  | succ n ih =>
    have hr : s (n + 1) * t ∈ Set.Icc (0 : V → ℝ) 1 :=
      ⟨mul_nonneg (hs _).1 ht.1, mul_le_one₀ (hs _).2 ht.1 ht.2⟩
    rw [nestedIterate_succ_last, ← ih (genFun_mem_Icc hr)]
    have hmeas : Measurable[filtration n] fun ω : ℕ → V × ℕ → V → ℕ =>
        ∏ k ∈ Finset.range (n + 1), ∏ S, s k S ^ generationVector z₀ k ω S := by
      refine Finset.measurable_prod _ fun k hk => ?_
      exact (Measurable.of_discrete (f := fun x : V → ℕ => ∏ S, s k S ^ x S)).comp
        ((measurable_generationVector_filtration z₀ k).mono
          (filtration.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) le_rfl)
    have hint : Integrable (fun ω : ℕ → V × ℕ → V → ℕ =>
        ∏ k ∈ Finset.range (n + 1), ∏ S, s k S ^ generationVector z₀ k ω S)
        (offspringArrayLaw μ) := by
      refine Integrable.of_bound (hmeas.mono (filtration.le n) le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => (prod_pow_mem_Icc (hs k) _).1)]
      exact Finset.prod_le_one (fun k _ => (prod_pow_mem_Icc (hs k) _).1)
        fun k _ => (prod_pow_mem_Icc (hs k) _).2
    rw [← integral_mul_prod_pow_generationVector_succ μ z₀ hr hmeas hint]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [Finset.prod_range_succ, mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [Pi.mul_apply, mul_pow]

/-- **The one-step probabilities of the process**: `stepProb μ z z'` is the probability that the
population `z` (with `z R` individuals of each type `R`) has `z'` children, counted by type: the
law of the sum of independent offspring vectors, one per individual, a type-`R` individual drawing
from `μ R`. -/
def stepProb (z z' : V → ℕ) : ℝ≥0∞ :=
  offspringArrayLaw μ {ω | (fun S => ∑ R, ∑ i ∈ Finset.range (z R), ω 0 (R, i) S) = z'}

/-- **The Markov property of the branching process**: the probability that generations `0, …, n + 1`
are `j 0, …, j (n + 1)` is the probability that generations `0, …, n` are `j 0, …, j n`, times the
one-step probability from `j n` to `j (n + 1)`. -/
theorem measure_forall_le_succ_generationVector_eq (z₀ : V → ℕ) (n : ℕ) (j : ℕ → V → ℕ) :
    offspringArrayLaw μ {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = j k} =
      offspringArrayLaw μ {ω | ∀ k ≤ n, generationVector z₀ k ω = j k} *
        stepProb μ (j n) (j (n + 1)) := by
  classical
  set A : Set (ℕ → V × ℕ → V → ℕ) := {ω | ∀ k ≤ n, generationVector z₀ k ω = j k}
  set B : Set (V × ℕ → V → ℕ) :=
    {x | (fun S => ∑ R, ∑ i ∈ Finset.range (j n R), x (R, i) S) = j (n + 1)}
  have hB : MeasurableSet B := by
    refine measurableSet_eq_fun (measurable_pi_lambda _ fun S => ?_) measurable_const
    exact Finset.measurable_sum _ fun R _ => Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply S).comp (measurable_pi_apply (R, i))
  have hA : MeasurableSet[filtration n] A := by
    have : A = ⋂ k ∈ Set.Iic n, {ω | generationVector z₀ k ω = j k} := by
      ext ω
      simp [A]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun k hk => ?_
    exact filtration.mono hk _
      (measurable_generationVector_filtration z₀ k (measurableSet_singleton (j k)))
  have hrow : (offspringArrayLaw μ) ((fun ω => ω n) ⁻¹' B) = stepProb μ (j n) (j (n + 1)) := by
    have hlaw : ∀ m : ℕ, (offspringArrayLaw μ).map (fun ω => ω m) =
        Measure.infinitePi fun j : V × ℕ => μ j.1 := fun m =>
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ => Measure.infinitePi fun j : V × ℕ => μ j.1) m).map_eq
    rw [← Measure.map_apply (measurable_pi_apply n) hB, hlaw n, ← hlaw 0,
      Measure.map_apply (measurable_pi_apply 0) hB]
    rfl
  have hset : {ω | ∀ k ≤ n + 1, generationVector z₀ k ω = j k} = A ∩ (fun ω => ω n) ⁻¹' B := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, A, B]
    constructor
    · intro h
      refine ⟨fun k hk => h k (hk.trans n.le_succ), ?_⟩
      rw [← h (n + 1) le_rfl, ← h n n.le_succ]
      rfl
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact h1 k (Nat.lt_succ_iff.1 hk)
      · rw [← h2, ← h1 n le_rfl]
        rfl
  rw [hset, (Indep_iff _ _ _).1 (indep_filtration_row μ n) A _ hA ⟨B, hB, rfl⟩, hrow]

open scoped Classical in
/-- **The joint law of the first generations of the branching process**: from the start vector `z₀`,
the probability that generations `0, …, n` are `j 0, …, j n` is `0` unless `j 0 = z₀`, and then the
product of the one-step probabilities from `j k` to `j (k + 1)`, `k < n`. -/
theorem measure_forall_le_generationVector_eq (z₀ : V → ℕ) (n : ℕ) (j : ℕ → V → ℕ) :
    offspringArrayLaw μ {ω | ∀ k ≤ n, generationVector z₀ k ω = j k} =
      (if j 0 = z₀ then 1 else 0) *
        ∏ k ∈ Finset.range n, stepProb μ (j k) (j (k + 1)) := by
  induction n with
  | zero =>
    have : {ω : ℕ → V × ℕ → V → ℕ | ∀ k ≤ 0, generationVector z₀ k ω = j k} =
        {_ω | j 0 = z₀} := by
      ext ω
      simp [eq_comm]
    rw [this]
    by_cases h : j 0 = z₀ <;> simp [h]
  | succ n ih =>
    rw [measure_forall_le_succ_generationVector_eq, ih, Finset.prod_range_succ, mul_assoc]

end FirstGenerations

end MultitypeGaltonWatson
