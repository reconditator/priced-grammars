/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The type direction of the multitype Galton–Watson process

For the multitype Galton–Watson process `Z n = MultitypeGaltonWatson.generationVector z₀ n` on
the offspring array of `MultitypeGaltonWatson.offspringArrayLaw`, with a finite set `V` of types,
offspring laws `μ R` of real mean matrix `M` (`HasMeanMatrix μ M`) and finite second moments, a
primitive mean matrix with a normalised positive Perron pair `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`,
`u ⬝ᵥ v = 1` and `ρ > 1`, the normalised generation vector converges to a random multiple of the
left Perron vector: `Z n / ρ ^ n → W • u` almost surely and in mean square, where `W` is the limit
of the Perron martingale `⟨Z n, v⟩ / ρ ^ n`. This is the type-direction half of the multitype
Kesten–Stigum theorem under finite second moments, at a general offspring law: where `W > 0`,
the types of generation `n` occur, in the limit, in the proportions of `u`.

## Main results

Throughout, `μ R` are probability measures on `V → ℕ`, `hM : HasMeanMatrix μ M`, the finite
second moments are `h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤`, the process starts from the
vector `z₀`, `ε k = Z (k + 1) - Z k ᵥ* M` is the increment of generation `k`, and `W` is
`filtration.limitProcess (fun n ω ↦ ⟨Z n ω, v⟩ / ρ ^ n) ℙ`.

* `MultitypeGaltonWatson.generationVector_eq_vecMul_pow_add_sum`,
  `MultitypeGaltonWatson.condExp_generationVector_succ_sub_vecMul`,
  `MultitypeGaltonWatson.integral_sq_generationVector_succ_sub_vecMul_dotProduct`,
  `MultitypeGaltonWatson.integral_sq_generationVector_succ_sub_vecMul_apply`,
  `MultitypeGaltonWatson.integral_norm_sq_generationVector_succ_sub_vecMul_le` — (a) the
  martingale-difference decomposition: for every matrix `M`,
  `Z n = z₀ ᵥ* M ^ n + ∑_{k < n} ε k ᵥ* M ^ (n - 1 - k)`; under `hM`, `𝔼[ε k S | filtration k] = 0`;
  under `hM` and `h2`, `𝔼[⟨ε k, w⟩²] = ⟨z₀ ᵥ* M ^ k, σ_w⟩` with `σ_w R = Var⟨ξ_R, w⟩` for every
  vector `w`, and for a strictly positive `M *ᵥ v = ρ • v`,
  `𝔼‖ε k‖² ≤ ρ ^ k ⟨z₀, v⟩ ∑ S, ∑ R, Var[ξ_R S] / v R`.
* `MultitypeGaltonWatson.inv_pow_smul_generationVector_sub_eq_sum`,
  `MultitypeGaltonWatson.norm_sq_inv_pow_smul_generationVector_sub_le` — for `M *ᵥ v = ρ • v`,
  `ρ ≠ 0` and any `u`, the deviation `Z n / ρ ^ n - (⟨Z n, v⟩ / ρ ^ n) • u` as the start and the
  increments pushed through `(ρ ^ m)⁻¹ • M ^ m - vecMulVec v u`, and its pathwise bound.
* `MultitypeGaltonWatson.integral_sq_dotProduct_div_sub_limitProcess_le` — the rate of Harris's
  `L²` convergence: for a strictly positive `M *ᵥ v = ρ • v` and `ρ > 1`,
  `𝔼[(⟨Z n, v⟩ / ρ ^ n - W)²] ≤ ⟨z₀, v⟩ (∑ R, Var⟨ξ_R, v⟩ / v R) / (ρ (ρ - 1)) / ρ ^ n`.
* `MultitypeGaltonWatson.integral_norm_sq_inv_pow_smul_generationVector_sub_smul_le` — the mean
  square of `Z n / ρ ^ n - (⟨Z n, v⟩ / ρ ^ n) • u`, from an entrywise bound `C θ ^ k` on
  `(ρ ^ k)⁻¹ • M ^ k - vecMulVec v u`, at `ρ ≥ 1` and a strictly positive `v` with `M *ᵥ v = ρ • v`.
* `MultitypeGaltonWatson.exists_integral_norm_sq_inv_pow_smul_generationVector_sub_le`,
  `MultitypeGaltonWatson.tendsto_integral_norm_sq_inv_pow_smul_generationVector_sub` — (b) at a
  primitive `M` with the normalised positive Perron pair and `ρ > 1`: there are `C ≥ 0` and
  `0 ≤ r < 1` with `𝔼‖Z n / ρ ^ n - W • u‖² ≤ C (n + 1)² r ^ n` for every `n` (the squared norm
  integrable), hence `𝔼‖Z n / ρ ^ n - W • u‖² → 0`;
  `MultitypeGaltonWatson.integrable_norm_sq_inv_pow_smul_generationVector_sub` is the integrability
  alone, at every `n`.
* `MultitypeGaltonWatson.ae_tendsto_inv_pow_smul_generationVector` — (c) under the same
  hypotheses, `Z n / ρ ^ n → W • u` almost surely.
* `Matrix.sq_vecMul_apply_le`, `Pi.norm_sq_le_sum_sq` — the two elementary norm bounds used with
  the entrywise geometric bound on `(ρ ^ k)⁻¹ • A ^ k - vecMulVec z l` at a primitive matrix,
  `Matrix.IsPrimitive.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le` in
  `PricedGrammars/Classical/NonnegMatrix/Primitive.lean`.

## Modeling decisions

* The normalised generation vector is the real vector `(ρ ^ n)⁻¹ • (fun S ↦ (Z n S : ℝ))`, the
  limit is the vector `W ω • u` (coordinates `W ω * u S`), and `‖·‖` on `V → ℝ` is Mathlib's sup
  norm.
* `W` is the limit of `MultitypeGaltonWatson.martingale_dotProduct_div`, as in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean`, whose `L²` theory is
  used for the rate `MultitypeGaltonWatson.integral_sq_dotProduct_div_sub_limitProcess_le`. The
  finite second moments are that module's hypothesis `h2`, one lower integral per pair of types.
* The Perron data enter as hypotheses: strictly positive `u`, `v` with `u ᵥ* M = ρ • u`,
  `M *ᵥ v = ρ • v` and the normalisation `u ⬝ᵥ v = 1`, which makes `vecMulVec v u` the limit of
  `(M / ρ) ^ k`; primitivity is `Matrix.IsPrimitive`. The geometric rate `θ` of
  `Matrix.exists_geometric_pow_sub_vecMulVec` comes from Gelfand's formula and is not explicit,
  so the rate of (b) is stated with existential `C` and `r` (the proof takes `r = max ρ⁻¹ θ²`).
* Mean squares are real integrals, each statement accompanied by the integrability of the
  integrand; the almost sure limit follows from the summability of the bound of (b) (the series
  of the squared deviations has finite mean, so its terms tend to zero almost surely).
* The bound of (b) sums the `n` increment terms by the Cauchy–Schwarz inequality rather than by
  their orthogonality, which costs a factor `n`; the martingale-difference property
  `MultitypeGaltonWatson.condExp_generationVector_succ_sub_vecMul` is proved alongside.

## Scope

* Primitivity is assumed in (b) and (c). With two types that alternate (every type-`A` individual
  has type-`B` children only and conversely) the mean matrix is irreducible and periodic and the
  type proportions of `Z n` oscillate without a limit. The periodic two-type witnesses at the end of
  `PricedGrammars/Classical/PolynomialSystem/YaglomCore.lean` and
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/SubcriticalSurvival.lean` exhibit the
  same obstruction for the generating function iterates; no witness for the process is proved here.
  The statements on `W` alone
  (`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean`) assume no
  primitivity, and (a) holds for every mean matrix. Limits along residue classes for a periodic mean
  matrix are not treated.
* This is the finite-second-moment case: the `L log L` form of the Kesten–Stigum theorem (the
  direction under `𝔼[ξ log ξ] < ∞` only) is not proved here. Reducible mean matrices and
  `ρ ≤ 1` are not covered.
* The rate `C (n + 1)² r ^ n` is not optimal and `r` is not explicit; no central limit theorem
  for the fluctuations of `Z n / ρ ^ n` about `W • u` is stated. On extinction `W = 0` and the
  limit is `0`; the positivity of `W` on survival is the content of
  `MultitypeGaltonWatson.setOf_limitProcess_dotProduct_div_pos_ae_eq` (irreducible `M`),
  not restated here.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter II.9.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V.6, Theorem 1.
* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).

## Tags

multitype Galton–Watson process, Kesten–Stigum theorem, Perron vector, type proportions,
martingale differences, primitive matrix
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Matrix

/-- The squared sup norm of a real vector is at most the sum of its squared coordinates. -/
theorem Pi.norm_sq_le_sum_sq {V : Type*} [Fintype V] (x : V → ℝ) : ‖x‖ ^ 2 ≤ ∑ S, x S ^ 2 := by
  have h : ‖x‖ ≤ √(∑ S, x S ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun S =>
    by
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (single_le_sum (f := fun S => x S ^ 2) (fun S _ => sq_nonneg _)
        (mem_univ S))
  calc ‖x‖ ^ 2 ≤ √(∑ S, x S ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ∑ S, x S ^ 2 := Real.sq_sqrt (sum_nonneg fun S _ => sq_nonneg _)

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A coordinate of `x ᵥ* B` is bounded through the entries of `B`: if `|B i j| ≤ β` for all
`i j`, then `((x ᵥ* B) j) ^ 2 ≤ β ^ 2 · card n · ∑ i, x i ^ 2`. -/
theorem sq_vecMul_apply_le {B : Matrix n n ℝ} {β : ℝ} (hB : ∀ i j, |B i j| ≤ β) (x : n → ℝ)
    (j : n) : (x ᵥ* B) j ^ 2 ≤ β ^ 2 * Fintype.card n * ∑ i, x i ^ 2 := by
  have h1 : |(x ᵥ* B) j| ≤ β * ∑ i, |x i| := by
    rw [vecMul, dotProduct, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm β]
    exact mul_le_mul_of_nonneg_left (hB i j) (abs_nonneg _)
  have h2 : (∑ i, |x i|) ^ 2 ≤ Fintype.card n * ∑ i, |x i| ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)
  calc (x ᵥ* B) j ^ 2 = |(x ᵥ* B) j| ^ 2 := (sq_abs _).symm
    _ ≤ (β * ∑ i, |x i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = β ^ 2 * (∑ i, |x i|) ^ 2 := by ring
    _ ≤ β ^ 2 * (Fintype.card n * ∑ i, |x i| ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = β ^ 2 * Fintype.card n * ∑ i, x i ^ 2 := by simp only [sq_abs]; ring

end Matrix

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*} [Fintype V] {μ : V → Measure (V → ℕ)} {M : Matrix V V ℝ}

section Increments

/-- **The unrolled generation vector.** For any matrix `M`, the vector `Z n` of generation `n` is
the start pushed through `M ^ n` plus the increments `Z (k + 1) - Z k ᵥ* M` of the earlier
generations, each pushed through the remaining `n - 1 - k` powers. -/
theorem generationVector_eq_vecMul_pow_add_sum [DecidableEq V] (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) :
    (fun S => (generationVector z₀ n ω S : ℝ)) = (fun R => (z₀ R : ℝ)) ᵥ* M ^ n +
      ∑ k ∈ range n, ((fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M) ᵥ* M ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.vecMul_one]
    have hs : ∑ k ∈ range n, ((fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
          (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M) ᵥ* M ^ (n - k) =
        (∑ k ∈ range n, ((fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
          (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M) ᵥ* M ^ (n - 1 - k)) ᵥ* M := by
      rw [Matrix.sum_vecMul]
      refine sum_congr rfl fun k hk => ?_
      rw [Matrix.vecMul_vecMul, ← pow_succ]
      congr 2
      have := mem_range.1 hk
      omega
    rw [hs, pow_succ, ← Matrix.vecMul_vecMul, ← add_assoc,
      ← Matrix.add_vecMul, ← ih]
    abel

/-- The increment `⟨Z (n + 1) - Z n ᵥ* M, w⟩` is the sum, over the individuals `(R, i)` of
generation `n`, of the centred contributions `⟨ω n (R, i), w⟩ - (M *ᵥ w) R`. Here `Z n` is the
vector of generation `n` and `ω n (R, i)` the offspring vector of the individual `(R, i)`. -/
theorem generationVector_succ_sub_vecMul_dotProduct [DecidableEq V] (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (w : V → ℝ) :
    ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) ⬝ᵥ w =
      ∑ j ∈ (univ : Finset V).biUnion (fun R => {R} ×ˢ range (generationVector z₀ n ω R)),
        ((fun S => (ω n j S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1) := by
  rw [sub_dotProduct, ← Matrix.dotProduct_mulVec, sum_sub_distrib,
    sum_biUnion_singleton_product, sum_biUnion_singleton_product]
  simp only [dotProduct, generationVector_succ, Nat.cast_sum, sum_mul, sum_const, card_range,
    nsmul_eq_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun R _ => sum_comm

variable [∀ R, IsProbabilityMeasure (μ R)]

/-- **The second moment of one generation's increment along a direction**, in `ℝ≥0∞`: under a real
mean matrix `M` with finite second moments, for every vector `w`,
`𝔼[⟨Z (n + 1) - Z n ᵥ* M, w⟩²] = 𝔼[∑ R, Z n R · Var⟨ξ_R, w⟩]`, `ξ_R` an offspring vector of type `R`
and `Z n` the vector of generation `n`. -/
theorem lintegral_ofReal_sq_generationVector_succ_sub_vecMul_dotProduct
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ)
    (n : ℕ) (w : V → ℝ) :
    ∫⁻ ω, ENNReal.ofReal ((((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) ⬝ᵥ w) ^ 2) ∂(offspringArrayLaw μ) =
      ∫⁻ ω, ENNReal.ofReal (∑ R, (generationVector z₀ n ω R : ℝ) *
        Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R]) ∂(offspringArrayLaw μ) := by
  classical
  set Y : V × ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun j ω => (fun S => (ω n j S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1 with hYdef
  set G : (V × ℕ → V → ℕ) → V × ℕ → ℝ :=
    fun x j => (fun S => (x j S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1 with hGdef
  have hGm : Measurable G :=
    measurable_pi_lambda _ fun j =>
      (Measurable.of_discrete
        (f := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1)).comp
        (measurable_pi_apply j)
  have hY : ∀ j, Measurable (Y j) := fun j =>
    ((measurable_pi_apply j).comp hGm).comp (measurable_pi_apply n)
  have hYi : iIndepFun Y (offspringArrayLaw μ) :=
    (iIndepFun_offspring μ n).comp (fun j x => (fun S => (x S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1)
      fun j => Measurable.of_discrete
  have hind : Indep (filtration n)
      (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) (offspringArrayLaw μ) :=
    indep_of_indep_of_le_right (indep_filtration_row μ n)
      (measurable_iff_comap_le.1 (hGm.comp (comap_measurable _)))
  have hY2 : ∀ j, MemLp (Y j) 2 (offspringArrayLaw μ) := fun j => by
    refine MemLp.sub ?_ (memLp_const _)
    simp only [dotProduct]
    exact memLp_finsetSum _ fun S _ => (memLp_offspring h2 n j S).mul_const _
  have h0 : ∀ j, ∫ ω, Y j ω ∂(offspringArrayLaw μ) = 0 := fun j => by
    rw [integral_comp_offspring (fun x => (fun S => (x S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1),
      integral_sub (hM.integrable_dotProduct w j.1) (integrable_const _),
      hM.integral_dotProduct]
    simp
  have hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂(offspringArrayLaw μ) =
      Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ j.1] := fun j => by
    rw [integral_comp_offspring (fun x => ((fun S => (x S : ℝ)) ⬝ᵥ w - (M *ᵥ w) j.1) ^ 2),
      variance_eq_integral Measurable.of_discrete.aemeasurable, hM.integral_dotProduct]
  have hS := measurableSet_biUnion_singleton_product_range_eq (𝓖 := filtration n) fun R =>
    (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n)
  have key := lintegral_ofReal_sq_sum_finset_eq_of_indep (filtration.le n) hY hYi hind hS hY2 h0
    hσ
  simp_rw [generationVector_succ_sub_vecMul_dotProduct]
  refine key.trans (lintegral_congr fun ω => ?_)
  rw [sum_biUnion_singleton_product]
  simp [sum_const, card_range, nsmul_eq_mul]

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The increment `⟨Z (n + 1) - Z n ᵥ* M, w⟩` is measurable, `Z n` the vector of generation `n`. -/
theorem measurable_generationVector_succ_sub_vecMul_dotProduct (z₀ : V → ℕ) (n : ℕ)
    (w : V → ℝ) :
    Measurable fun ω => ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) ⬝ᵥ w := by
  have hc : ∀ k R, Measurable fun ω : ℕ → V × ℕ → V → ℕ => (generationVector z₀ k ω R : ℝ) :=
    fun k R => measurable_from_nat.comp ((measurable_pi_apply R).comp
      (measurable_generationVector z₀ k))
  simp only [dotProduct, Pi.sub_apply, Matrix.vecMul, dotProduct]
  exact Finset.measurable_sum _ fun S _ => ((hc (n + 1) S).sub
    (Finset.measurable_sum _ fun R _ => (hc n R).mul_const _)).mul_const _

/-- Under a real mean matrix with finite second moments, the increment `⟨Z (n + 1) - Z n ᵥ* M, w⟩`
is square-integrable for every vector `w`. -/
theorem memLp_generationVector_succ_sub_vecMul_dotProduct (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ) (n : ℕ) (w : V → ℝ) :
    MemLp (fun ω => ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) ⬝ᵥ w) 2 (offspringArrayLaw μ) := by
  have hD := measurable_generationVector_succ_sub_vecMul_dotProduct (M := M) z₀ n w
  refine (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).2
    ⟨(hD.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => sq_nonneg _)).2 ?_⟩
  rw [lintegral_ofReal_sq_generationVector_succ_sub_vecMul_dotProduct hM h2]
  exact (integrable_dotProduct_generationVector hM z₀ n _).lintegral_lt_top

/-- **The second moment of one generation's increment along a direction**: under a real mean matrix
`M` with finite second moments, for every vector `w`,
`𝔼[⟨Z (n + 1) - Z n ᵥ* M, w⟩²] = ⟨z₀ ᵥ* M ^ n, σ_w⟩` with `σ_w R = Var⟨ξ_R, w⟩` the variance of
`⟨x, w⟩` under the offspring law of type `R`. Here `Z n` is the vector of generation `n` from the
start `z₀`. -/
theorem integral_sq_generationVector_succ_sub_vecMul_dotProduct [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ)
    (n : ℕ) (w : V → ℝ) :
    ∫ ω, (((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) ⬝ᵥ w) ^ 2 ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) ⬝ᵥ
        fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R] := by
  set σ : V → ℝ := fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w; μ R]
  have hσ : ∀ R, 0 ≤ σ R := fun R => variance_nonneg _ _
  have hI := integrable_dotProduct_generationVector hM z₀ n σ
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
    (memLp_generationVector_succ_sub_vecMul_dotProduct hM h2 z₀ n w).integrable_sq.1,
    lintegral_ofReal_sq_generationVector_succ_sub_vecMul_dotProduct hM h2,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
      sum_nonneg fun R _ => mul_nonneg (Nat.cast_nonneg _) (hσ R)) hI.1,
    integral_finsetSum _ fun R _ => (integrable_generationVector hM z₀ n R).mul_const _]
  simp only [integral_mul_const, integral_generationVector hM, dotProduct]

/-- **The increments are martingale differences**: under a real mean matrix `M`, the increment
`Z (n + 1) - Z n ᵥ* M` has conditional mean zero given the first `n` generations, at every type.
Here `Z n` is the vector of generation `n`. -/
theorem condExp_generationVector_succ_sub_vecMul (hM : HasMeanMatrix μ M) (z₀ : V → ℕ) (n : ℕ)
    (S : V) :
    (offspringArrayLaw μ)[fun ω => (generationVector z₀ (n + 1) ω S : ℝ) -
        ((fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S | filtration n]
      =ᵐ[offspringArrayLaw μ] 0 := by
  have hm : StronglyMeasurable[filtration n]
      fun ω => ((fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S := by
    refine Measurable.stronglyMeasurable ?_
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.measurable_sum _ fun R _ => (measurable_from_nat.comp ((measurable_pi_apply R).comp
      (measurable_generationVector_filtration z₀ n))).mul_const _
  have hint : Integrable (fun ω => ((fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S)
      (offspringArrayLaw μ) := by
    simp only [Matrix.vecMul, dotProduct]
    exact integrable_finsetSum _ fun R _ => (integrable_generationVector hM z₀ n R).mul_const _
  filter_upwards [condExp_sub (m := filtration n) (integrable_generationVector hM z₀ (n + 1) S)
    hint, condExp_generationVector_succ hM z₀ n S] with ω h1 h2
  refine h1.trans ?_
  rw [Pi.sub_apply, h2, condExp_of_stronglyMeasurable (filtration.le n) hm hint]
  simp

/-- Under a real mean matrix with finite second moments, every coordinate of the increment
`Z (n + 1) - Z n ᵥ* M` is square-integrable. Here `Z n` is the vector of generation `n`. -/
theorem memLp_generationVector_succ_sub_vecMul_apply (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ) (n : ℕ) (S : V) :
    MemLp (fun ω => ((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S) 2 (offspringArrayLaw μ) := by
  classical
  simpa [dotProduct_single] using
    memLp_generationVector_succ_sub_vecMul_dotProduct hM h2 z₀ n (Pi.single S 1)

/-- **The second moment of one coordinate of one generation's increment**: under a real mean matrix
`M` with finite second moments, `𝔼[(Z (n + 1) - Z n ᵥ* M) S ²] = ⟨z₀ ᵥ* M ^ n, σ_S⟩` with `σ_S R`
the variance of the number of type-`S` children of a type-`R` individual. Here `Z n` is the vector
of generation `n` from the start `z₀`. -/
theorem integral_sq_generationVector_succ_sub_vecMul_apply [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ)
    (n : ℕ) (S : V) :
    ∫ ω, (((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S) ^ 2 ∂(offspringArrayLaw μ) =
      ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) ⬝ᵥ fun R => Var[fun x : V → ℕ => (x S : ℝ); μ R] := by
  simpa [dotProduct_single] using
    integral_sq_generationVector_succ_sub_vecMul_dotProduct hM h2 z₀ n (Pi.single S 1)

variable {v : V → ℝ} {ρ : ℝ}

/-- **One coordinate of the increments grows like `ρ ^ n` in mean square**: under a real mean matrix
`M` with finite second moments and a strictly positive right eigenvector `M *ᵥ v = ρ • v`,
`𝔼[(Z (n + 1) - Z n ᵥ* M) S ²] ≤ ρ ^ n ⟨z₀, v⟩ ∑ R, σ_S R / v R`, with `σ_S R` the variance of the
number of type-`S` children of a type-`R` individual. Here `Z n` is the vector of generation `n`
from the start `z₀`. -/
theorem integral_sq_generationVector_succ_sub_vecMul_apply_le
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (z₀ : V → ℕ) (n : ℕ) (S : V) :
    ∫ ω, (((fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M) S) ^ 2 ∂(offspringArrayLaw μ) ≤
      ρ ^ n * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) *
        ∑ R, Var[fun x : V → ℕ => (x S : ℝ); μ R] / v R := by
  classical
  rw [integral_sq_generationVector_succ_sub_vecMul_apply hM h2, dotProduct, mul_sum]
  refine sum_le_sum fun R _ => ?_
  have haR : ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) R ≤ ρ ^ n * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / v R := by
    rw [← integral_generationVector hM z₀ n R]
    exact integral_generationVector_le hM hv hvpos z₀ n R
  calc ((fun R => (z₀ R : ℝ)) ᵥ* M ^ n) R * Var[fun x : V → ℕ => (x S : ℝ); μ R]
      ≤ ρ ^ n * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / v R * Var[fun x : V → ℕ => (x S : ℝ); μ R] :=
        mul_le_mul_of_nonneg_right haR (variance_nonneg _ _)
    _ = _ := by ring

/-- Under a real mean matrix with finite second moments, the squared norm of the increment
`Z (n + 1) - Z n ᵥ* M` is integrable. Here `Z n` is the vector of generation `n`. -/
theorem integrable_norm_sq_generationVector_succ_sub_vecMul (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (z₀ : V → ℕ) (n : ℕ) :
    Integrable (fun ω => ‖(fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M‖ ^ 2) (offspringArrayLaw μ) := by
  have hm : Measurable fun ω => (fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M :=
    measurable_pi_lambda _ fun S => by
      classical
      simpa [dotProduct_single] using
        measurable_generationVector_succ_sub_vecMul_dotProduct (M := M) z₀ n (Pi.single S 1)
  refine (integrable_finsetSum univ fun S _ =>
    (memLp_generationVector_succ_sub_vecMul_apply hM h2 z₀ n S).integrable_sq).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Pi.norm_sq_le_sum_sq _

/-- **The increments grow like `ρ ^ n` in mean square**: under a real mean matrix `M` with finite
second moments and a strictly positive right eigenvector `M *ᵥ v = ρ • v`,
`𝔼‖Z (n + 1) - Z n ᵥ* M‖² ≤ ρ ^ n ⟨z₀, v⟩ ∑ S, ∑ R, σ_S R / v R` (sup norm), with `σ_S R` the
variance of the number of type-`S` children of a type-`R` individual. Here `Z n` is the vector of
generation `n` from the start `z₀`. -/
theorem integral_norm_sq_generationVector_succ_sub_vecMul_le
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, ‖(fun S => (generationVector z₀ (n + 1) ω S : ℝ)) -
        (fun R => (generationVector z₀ n ω R : ℝ)) ᵥ* M‖ ^ 2 ∂(offspringArrayLaw μ) ≤
      ρ ^ n * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) *
        ∑ S, ∑ R, Var[fun x : V → ℕ => (x S : ℝ); μ R] / v R := by
  have hI := fun S => (memLp_generationVector_succ_sub_vecMul_apply hM h2 z₀ n S).integrable_sq
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_finsetSum univ
    fun S _ => hI S) (ae_of_all _ fun ω => Pi.norm_sq_le_sum_sq _)).trans ?_
  rw [integral_finsetSum _ fun S _ => hI S, mul_sum]
  exact sum_le_sum fun S _ => integral_sq_generationVector_succ_sub_vecMul_apply_le hM h2 hv hvpos
    z₀ n S

end Increments

section Direction

variable {u v : V → ℝ} {ρ : ℝ}

/-- **The type direction as a sum of martingale differences.** For a right eigenvector
`M *ᵥ v = ρ • v` with `ρ ≠ 0` and any vector `u`, the deviation of `Z n / ρ ^ n` from
`(⟨Z n, v⟩ / ρ ^ n) • u` is the start pushed through `B n` plus the increments
`Z (k + 1) - Z k ᵥ* M`, scaled by `ρ ^ (-(k + 1))` and pushed through `B (n - 1 - k)`, where
`B m = (ρ ^ m)⁻¹ • M ^ m - vecMulVec v u`. Here `Z n` is the vector of generation `n`. -/
theorem inv_pow_smul_generationVector_sub_eq_sum [DecidableEq V] (hvm : M *ᵥ v = ρ • v)
    (hρ : ρ ≠ 0) (z₀ : V → ℕ) (n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) • u =
      (fun R => (z₀ R : ℝ)) ᵥ* ((ρ ^ n)⁻¹ • M ^ n - Matrix.vecMulVec v u) +
        ∑ k ∈ range n, (ρ ^ (k + 1))⁻¹ • (((fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
          (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M) ᵥ*
            ((ρ ^ (n - 1 - k))⁻¹ • M ^ (n - 1 - k) - Matrix.vecMulVec v u)) := by
  have hB : ∀ m, (ρ ^ m)⁻¹ • M ^ m - Matrix.vecMulVec v u =
      (ρ ^ m)⁻¹ • (M ^ m * (1 - Matrix.vecMulVec v u)) := fun m => by
    rw [mul_sub, mul_one, Matrix.pow_mul_vecMulVec hvm, smul_sub, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hρ), one_smul]
  have hL : (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) • u =
      ((ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ))) ᵥ*
        (1 - Matrix.vecMulVec v u) := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, smul_dotProduct,
      smul_eq_mul, div_eq_inv_mul]
  rw [hL, generationVector_eq_vecMul_pow_add_sum (M := M) z₀ n ω]
  simp only [hB, Matrix.vecMul_smul, Matrix.smul_vecMul, Matrix.add_vecMul, Matrix.sum_vecMul,
    smul_add, Finset.smul_sum, Matrix.vecMul_vecMul, smul_smul]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_inv, ← pow_add]
  congr 3
  have := mem_range.1 hk
  omega

/-- **A pathwise bound on the deviation from the type direction.** If every entry of
`(ρ ^ m)⁻¹ • M ^ m - vecMulVec v u` is at most `C θ ^ m` in absolute value, then
`‖Z n / ρ ^ n - (⟨Z n, v⟩ / ρ ^ n) • u‖²` is at most `2 (card V)²` times
`(C θ ^ n)² ∑ i, z₀ i ² + n ∑_{k < n} (ρ ^ (-(k + 1)) C θ ^ (n - 1 - k))² ‖ε k‖₂²`, with
`ε k = Z (k + 1) - Z k ᵥ* M` and `‖·‖₂²` the sum of squared coordinates. Here `Z n` is the vector of
generation `n` from the start `z₀`, `M *ᵥ v = ρ • v` and `ρ ≠ 0`. -/
theorem norm_sq_inv_pow_smul_generationVector_sub_le [DecidableEq V] (hvm : M *ᵥ v = ρ • v)
    (hρ : ρ ≠ 0) {C θ : ℝ}
    (hB : ∀ m i j, |((ρ ^ m)⁻¹ • M ^ m - Matrix.vecMulVec v u) i j| ≤ C * θ ^ m)
    (z₀ : V → ℕ) (n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) • u‖ ^ 2 ≤
      2 * Fintype.card V ^ 2 * ((C * θ ^ n) ^ 2 * ∑ i, (z₀ i : ℝ) ^ 2 +
        n * ∑ k ∈ range n, ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 *
          ∑ i, (((fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
            (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M) i) ^ 2) := by
  set c : ℝ := (Fintype.card V : ℝ)
  set ε : ℕ → V → ℝ := fun k => (fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
    (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M with hε
  set X : ℝ := (C * θ ^ n) ^ 2 * ∑ i, (z₀ i : ℝ) ^ 2 +
    n * ∑ k ∈ range n, ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ∑ i, ε k i ^ 2
  have hc : 0 ≤ c := Nat.cast_nonneg _
  rw [inv_pow_smul_generationVector_sub_eq_sum hvm hρ z₀ n ω]
  have hS : ∀ S, (((fun R => (z₀ R : ℝ)) ᵥ* ((ρ ^ n)⁻¹ • M ^ n - Matrix.vecMulVec v u) +
      ∑ k ∈ range n, (ρ ^ (k + 1))⁻¹ • (ε k ᵥ*
        ((ρ ^ (n - 1 - k))⁻¹ • M ^ (n - 1 - k) - Matrix.vecMulVec v u))) S) ^ 2 ≤
      2 * c * X := fun S => by
    rw [Pi.add_apply, Finset.sum_apply]
    set a := ((fun R => (z₀ R : ℝ)) ᵥ* ((ρ ^ n)⁻¹ • M ^ n - Matrix.vecMulVec v u)) S
    set b : ℕ → ℝ := fun k => ((ρ ^ (k + 1))⁻¹ • (ε k ᵥ*
        ((ρ ^ (n - 1 - k))⁻¹ • M ^ (n - 1 - k) - Matrix.vecMulVec v u))) S
    have ha : a ^ 2 ≤ (C * θ ^ n) ^ 2 * c * ∑ i, (z₀ i : ℝ) ^ 2 :=
      Matrix.sq_vecMul_apply_le (hB n) _ S
    have hb : ∀ k, b k ^ 2 ≤ ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * c *
        ∑ i, ε k i ^ 2 := fun k => by
      simp only [b, Pi.smul_apply, smul_eq_mul, mul_pow]
      have := Matrix.sq_vecMul_apply_le (hB (n - 1 - k)) (ε k) S
      calc ((ρ ^ (k + 1))⁻¹) ^ 2 * (ε k ᵥ*
            ((ρ ^ (n - 1 - k))⁻¹ • M ^ (n - 1 - k) - Matrix.vecMulVec v u)) S ^ 2
          ≤ ((ρ ^ (k + 1))⁻¹) ^ 2 * ((C * θ ^ (n - 1 - k)) ^ 2 * c * ∑ i, ε k i ^ 2) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = _ := by ring
    have hsum : (∑ k ∈ range n, b k) ^ 2 ≤ n * ∑ k ∈ range n, b k ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := range n) (f := b)
    have hsum' : (n : ℝ) * ∑ k ∈ range n, b k ^ 2 ≤ n * (c * ∑ k ∈ range n,
        ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ∑ i, ε k i ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [mul_sum]
      exact sum_le_sum fun k _ => (hb k).trans (le_of_eq (by ring))
    have h2 : (a + ∑ k ∈ range n, b k) ^ 2 ≤ 2 * a ^ 2 + 2 * (∑ k ∈ range n, b k) ^ 2 := by
      nlinarith [sq_nonneg (a - ∑ k ∈ range n, b k)]
    have : 2 * c * X = 2 * ((C * θ ^ n) ^ 2 * c * ∑ i, (z₀ i : ℝ) ^ 2) +
        2 * (n * (c * ∑ k ∈ range n,
          ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ∑ i, ε k i ^ 2)) := by
      simp only [X]; ring
    rw [this]
    linarith
  refine (Pi.norm_sq_le_sum_sq _).trans ((sum_le_sum fun S _ => hS S).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

variable [∀ R, IsProbabilityMeasure (μ R)]

/-- **The rate of Harris's `L²` convergence**: under a real mean matrix `M` with finite second
moments, a strictly positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1`, the Perron martingale
`W n = ⟨Z n, v⟩ / ρ ^ n` is within `𝔼[(W n - W)²] ≤ ⟨z₀, v⟩ (∑ R, σ R / v R) / (ρ (ρ - 1)) / ρ ^ n`
of its limit `W`, with `σ R = Var⟨ξ_R, v⟩`, `ξ_R` an offspring vector of type `R`. Here `Z n` is the
vector of generation `n` from the start `z₀`. -/
theorem integral_sq_dotProduct_div_sub_limitProcess_le (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω) ^ 2 ∂(offspringArrayLaw μ) ≤
      (fun R => (z₀ R : ℝ)) ⬝ᵥ v *
        (∑ R, Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R] / v R) /
          (ρ * (ρ - 1)) / ρ ^ n := by
  classical
  set f : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n with hf
  set W := filtration.limitProcess f (offspringArrayLaw μ) with hWdef
  set σ : V → ℝ := fun R => Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R]
  set z : V → ℝ := fun R => (z₀ R : ℝ)
  set K := z ⬝ᵥ v * ∑ R, σ R / v R
  have hρ0 : 0 < ρ := by linarith
  have hσ : ∀ R, 0 ≤ σ R := fun R => variance_nonneg _ _
  have hz : 0 ≤ z ⬝ᵥ v := dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _)
    fun R => (hvpos R).le
  have hK : 0 ≤ K := mul_nonneg hz (sum_nonneg fun R _ => div_nonneg (hσ R) (hvpos R).le)
  have hmart := martingale_dotProduct_div hM z₀ hv hρ0.ne'
  have hL2 := memLp_dotProduct_div hM h2 hv z₀
  have hW := memLp_limitProcess_dotProduct_div hM h2 hv hvpos hρ z₀
  have hterm : ∀ k, (z ᵥ* M ^ k) ⬝ᵥ σ / ρ ^ (2 * (k + 1)) ≤ K / ρ ^ (k + 2) := by
    intro k
    have haR : ∀ R, (z ᵥ* M ^ k) R ≤ ρ ^ k * (z ⬝ᵥ v) / v R := fun R => by
      rw [← integral_generationVector hM z₀ k R]
      exact integral_generationVector_le hM hv hvpos z₀ k R
    have hsum : (z ᵥ* M ^ k) ⬝ᵥ σ ≤ ρ ^ k * K := by
      rw [show (z ᵥ* M ^ k) ⬝ᵥ σ = ∑ R, (z ᵥ* M ^ k) R * σ R from rfl,
        show ρ ^ k * K = ∑ R, ρ ^ k * (z ⬝ᵥ v * (σ R / v R)) by simp only [K, mul_sum]]
      refine sum_le_sum fun R _ => ?_
      calc (z ᵥ* M ^ k) R * σ R ≤ ρ ^ k * (z ⬝ᵥ v) / v R * σ R :=
            mul_le_mul_of_nonneg_right (haR R) (hσ R)
        _ = ρ ^ k * (z ⬝ᵥ v * (σ R / v R)) := by ring
    calc (z ᵥ* M ^ k) ⬝ᵥ σ / ρ ^ (2 * (k + 1)) ≤ ρ ^ k * K / ρ ^ (2 * (k + 1)) :=
          div_le_div_of_nonneg_right hsum (by positivity)
      _ = K / ρ ^ (k + 2) := by
          field_simp
          ring
  have hgeom : ∀ N, ∑ j ∈ range N, K / ρ ^ (j + 2) = K * (1 - (ρ ^ N)⁻¹) / (ρ * (ρ - 1)) := by
    intro N
    have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ.ne'
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      field_simp
      ring
  have hstep : ∀ m, n ≤ m → ∫ ω, (f m ω - f n ω) ^ 2 ∂(offspringArrayLaw μ) ≤
      K / (ρ * (ρ - 1)) / ρ ^ n := by
    intro m hmn
    rw [hmart.integral_sub_sq_eq hL2 hmn]
    rw [integral_sq_dotProduct_div hM h2 hv hρ0.ne', integral_sq_dotProduct_div hM h2 hv hρ0.ne',
      add_sub_add_left_eq_sub, ← sum_Ico_eq_sub _ hmn, sum_Ico_eq_sum_range]
    refine (sum_le_sum fun j _ => hterm (n + j)).trans (le_of_eq_of_le (b :=
      (ρ ^ n)⁻¹ * ∑ j ∈ range (m - n), K / ρ ^ (j + 2)) ?_ ?_)
    · rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show n + j + 2 = n + (j + 2) by ring, pow_add]
      field_simp
    · rw [hgeom, div_eq_inv_mul (K / _)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (pow_nonneg hρ0.le n))
      refine div_le_div_of_nonneg_right ?_ (mul_pos hρ0 (by linarith)).le
      exact mul_le_of_le_one_right hK (sub_le_self _ (inv_nonneg.2 (pow_nonneg hρ0.le _)))
  have hlim : Tendsto (fun m => ∫ ω, (f m ω - f n ω) ^ 2 ∂(offspringArrayLaw μ)) atTop
      (𝓝 (∫ ω, (W ω - f n ω) ^ 2 ∂(offspringArrayLaw μ))) := by
    refine tendsto_integral_sq_of_tendsto_eLpNorm_two (g := fun m ω => f m ω - f n ω)
      (h := fun ω => W ω - f n ω) (fun m => (hL2 m).sub (hL2 n)) (hW.sub (hL2 n)) ?_
    have h := tendsto_eLpNorm_dotProduct_div_sub_limitProcess hM h2 hv hvpos hρ z₀
    refine h.congr fun m => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply, f, W]
    ring
  have hle := le_of_tendsto hlim (eventually_atTop.2 ⟨n, hstep⟩)
  calc ∫ ω, (f n ω - W ω) ^ 2 ∂(offspringArrayLaw μ)
      = ∫ ω, (W ω - f n ω) ^ 2 ∂(offspringArrayLaw μ) :=
        integral_congr_ae (ae_of_all _ fun ω => by ring)
    _ ≤ K / (ρ * (ρ - 1)) / ρ ^ n := hle
    _ = _ := by simp only [K, z, σ]

/-- **The deviation of the generation vector from the type direction of its own pairing**, in mean
square. Under a real mean matrix `M` with finite second moments, `M *ᵥ v = ρ • v` with `v`
strictly positive and `ρ ≥ 1`, and the entrywise bound `C θ ^ k` on
`(ρ ^ k)⁻¹ • M ^ k - vecMulVec v u`, the squared sup norm of
`Z n / ρ ^ n - (⟨Z n, v⟩ / ρ ^ n) • u` is integrable, with expectation at most
`2 d² C² (Σ_i z₀ i² + n² K) r ^ n`, where `d` is the number of types, `r = max ρ⁻¹ θ²` and
`K = ⟨z₀, v⟩ ∑ S, ∑ R, Var[ξ_R S] / v R`. -/
theorem integral_norm_sq_inv_pow_smul_generationVector_sub_smul_le [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤)
    (hv : ∀ R, 0 < v R) (hvm : M *ᵥ v = ρ • v) (hρ : 1 ≤ ρ) {C θ : ℝ}
    (hB : ∀ k i j, |((ρ ^ k)⁻¹ • M ^ k - Matrix.vecMulVec v u) i j| ≤ C * θ ^ k) (z₀ : V → ℕ)
    (n : ℕ) :
    Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
      ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) • u‖ ^ 2)
      (offspringArrayLaw μ) ∧
    ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        ((fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) • u‖ ^ 2
        ∂(offspringArrayLaw μ) ≤
      2 * (Fintype.card V : ℝ) ^ 2 * C ^ 2 * (∑ i, (z₀ i : ℝ) ^ 2 +
        (n : ℝ) ^ 2 * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v *
          ∑ S, ∑ R, Var[fun x : V → ℕ => (x S : ℝ); μ R] / v R)) *
        max ρ⁻¹ (θ ^ 2) ^ n := by
  have hρ0 : 0 < ρ := by linarith
  set P := offspringArrayLaw μ
  set f : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n with hf
  set ε : ℕ → (ℕ → V × ℕ → V → ℕ) → V → ℝ := fun k ω =>
    (fun S => (generationVector z₀ (k + 1) ω S : ℝ)) -
      (fun R => (generationVector z₀ k ω R : ℝ)) ᵥ* M with hε
  set r := max ρ⁻¹ (θ ^ 2)
  set c : ℝ := (Fintype.card V : ℝ)
  set z : V → ℝ := fun R => (z₀ R : ℝ)
  set Z2 := ∑ i, (z₀ i : ℝ) ^ 2
  set Kε := z ⬝ᵥ v * ∑ S, ∑ R, Var[fun x : V → ℕ => (x S : ℝ); μ R] / v R
  have hr0 : 0 ≤ r := le_max_of_le_left (inv_nonneg.2 hρ0.le)
  have hz : 0 ≤ z ⬝ᵥ v := dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _)
    fun R => (hv R).le
  have hZ2 : 0 ≤ Z2 := sum_nonneg fun i _ => sq_nonneg _
  have hKε : 0 ≤ Kε := mul_nonneg hz (sum_nonneg fun S _ => sum_nonneg fun R _ =>
    div_nonneg (variance_nonneg _ _) (hv R).le)
  -- the integrals of the squared increments
  have hεI : ∀ k i, Integrable (fun ω => ε k ω i ^ 2) P := fun k i =>
    (memLp_generationVector_succ_sub_vecMul_apply hM h2 z₀ k i).integrable_sq
  have hεsum : ∀ k, ∫ ω, ∑ i, ε k ω i ^ 2 ∂P ≤ ρ ^ k * Kε := fun k => by
    rw [integral_finsetSum _ fun i _ => hεI k i]
    refine (sum_le_sum fun S _ =>
      integral_sq_generationVector_succ_sub_vecMul_apply_le hM h2 hvm hv z₀ k S).trans
      (le_of_eq ?_)
    simp only [Kε, z, mul_sum, mul_assoc]
  -- the deterministic weights
  have ha : ∀ n k, k < n → ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ρ ^ k ≤
      C ^ 2 * r ^ n := fun n k hk => by
    have e : ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ρ ^ k =
        C ^ 2 * (ρ⁻¹ ^ (k + 2) * (θ ^ 2) ^ (n - 1 - k)) := by
      rw [inv_pow, ← pow_mul]
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 : ρ⁻¹ ^ (k + 2) ≤ r ^ (k + 1) :=
      (pow_le_pow_of_le_one (inv_nonneg.2 hρ0.le) (inv_le_one_of_one_le₀ hρ)
        (Nat.le_succ _)).trans (pow_le_pow_left₀ (inv_nonneg.2 hρ0.le) (le_max_left _ _) _)
    have h2' : (θ ^ 2) ^ (n - 1 - k) ≤ r ^ (n - 1 - k) :=
      pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) _
    calc ρ⁻¹ ^ (k + 2) * (θ ^ 2) ^ (n - 1 - k) ≤ r ^ (k + 1) * r ^ (n - 1 - k) :=
          mul_le_mul h1 h2' (pow_nonneg (sq_nonneg _) _) (pow_nonneg hr0 _)
      _ = r ^ n := by rw [← pow_add]; congr 1; omega
  -- the dominating function
  set G : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω => 2 * c ^ 2 * ((C * θ ^ n) ^ 2 * Z2 +
    n * ∑ k ∈ range n, ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ∑ i, ε k ω i ^ 2)
    with hG
  have hGI : ∀ n, Integrable (G n) P := fun n => by
    refine Integrable.const_mul ?_ _
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    exact integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun i _ => hεI k i).const_mul _
  have hD : ∀ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u‖ ^ 2 ≤
      G n ω := fun ω =>
    norm_sq_inv_pow_smul_generationVector_sub_le (u := u) hvm hρ0.ne' hB z₀ n ω
  have hXm : Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u := by
    refine Measurable.sub ?_ ((?_ : Measurable (f n)).smul_const u)
    · refine measurable_pi_lambda _ fun S => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (measurable_from_nat.comp ((measurable_pi_apply S).comp
        (measurable_generationVector z₀ n))).const_mul _
    · refine Measurable.div_const ?_ _
      exact Finset.measurable_sum _ fun S _ => (measurable_from_nat.comp
        ((measurable_pi_apply S).comp (measurable_generationVector z₀ n))).mul_const _
  have hDI : Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
      f n ω • u‖ ^ 2) P :=
    (hGI n).mono' (hXm.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hD ω)
  refine ⟨hDI, (integral_mono hDI (hGI n) hD).trans ?_⟩
  have hGint : ∫ ω, G n ω ∂P ≤
      2 * c ^ 2 * (C ^ 2 * r ^ n * Z2 + n * (n * (C ^ 2 * r ^ n * Kε))) := by
    simp only [hG]
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_finsetSum _ fun k _ =>
      (integrable_finsetSum _ fun i _ => hεI k i).const_mul _).const_mul _), integral_const,
      integral_const_mul, integral_finsetSum _ fun k _ =>
        (integrable_finsetSum _ fun i _ => hεI k i).const_mul _]
    simp only [probReal_univ, one_smul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _))) (by positivity)
    · rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) n) (sq_nonneg _)) hZ2
    · calc ∑ k ∈ range n, ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 *
            ∫ ω, ∑ i, ε k ω i ^ 2 ∂P
          ≤ ∑ k ∈ range n, C ^ 2 * r ^ n * Kε := sum_le_sum fun k hk => by
            calc ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ∫ ω, ∑ i, ε k ω i ^ 2 ∂P
                ≤ ((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * (ρ ^ k * Kε) :=
                  mul_le_mul_of_nonneg_left (hεsum k) (sq_nonneg _)
              _ = (((ρ ^ (k + 1))⁻¹ * (C * θ ^ (n - 1 - k))) ^ 2 * ρ ^ k) * Kε := by ring
              _ ≤ C ^ 2 * r ^ n * Kε :=
                  mul_le_mul_of_nonneg_right (ha n k (mem_range.1 hk)) hKε
        _ = n * (C ^ 2 * r ^ n * Kε) := by rw [sum_const, card_range, nsmul_eq_mul]
  exact hGint.trans_eq (by ring)

/-- **The type direction in `L²`, with a summable rate.** Under a real mean matrix `M` with finite
second moments, a primitive `M` with a normalised positive Perron pair `u ᵥ* M = ρ • u`,
`M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1` and `ρ > 1`, there are `C ≥ 0` and `0 ≤ r < 1` such that, for every
`n`, `‖Z n / ρ ^ n - W • u‖²` (sup norm) is integrable with
`𝔼‖Z n / ρ ^ n - W • u‖² ≤ C (n + 1)² r ^ n`, where `W` is the limit of the Perron martingale
`⟨Z n, v⟩ / ρ ^ n`, `Z n` the vector of generation `n`. -/
theorem exists_integral_norm_sq_inv_pow_smul_generationVector_sub_le [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hprim : M.IsPrimitive)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ n,
      Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω • u‖ ^ 2) (offspringArrayLaw μ) ∧
      ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω • u‖ ^ 2 ∂(offspringArrayLaw μ) ≤
        C * (n + 1) ^ 2 * r ^ n := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨C, θ, hC, hθ0, hθ1, hB⟩ :=
    hprim.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le hu hv hρ0 hum hvm huv
  set P := offspringArrayLaw μ
  set f : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n with hf
  set W := filtration.limitProcess f P with hWdef
  set r := max ρ⁻¹ (θ ^ 2)
  set c : ℝ := (Fintype.card V : ℝ)
  set z : V → ℝ := fun R => (z₀ R : ℝ)
  set Z2 := ∑ i, (z₀ i : ℝ) ^ 2
  set Kε := z ⬝ᵥ v * ∑ S, ∑ R, Var[fun x : V → ℕ => (x S : ℝ); μ R] / v R
  set Kw := z ⬝ᵥ v * (∑ R, Var[fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ v; μ R] / v R) /
    (ρ * (ρ - 1))
  have hr0 : 0 ≤ r := le_max_of_le_left (inv_nonneg.2 hρ0.le)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ hρ) (pow_lt_one₀ hθ0 hθ1 two_ne_zero)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hz : 0 ≤ z ⬝ᵥ v := dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _)
    fun R => (hv R).le
  have hZ2 : 0 ≤ Z2 := sum_nonneg fun i _ => sq_nonneg _
  have hKε : 0 ≤ Kε := mul_nonneg hz (sum_nonneg fun S _ => sum_nonneg fun R _ =>
    div_nonneg (variance_nonneg _ _) (hv R).le)
  have hKw : 0 ≤ Kw := div_nonneg (mul_nonneg hz (sum_nonneg fun R _ =>
    div_nonneg (variance_nonneg _ _) (hv R).le)) (mul_pos hρ0 (by linarith)).le
  -- measurability
  have hXm : ∀ n, Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) := fun n => by
    refine measurable_pi_lambda _ fun S => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector z₀ n))).const_mul _
  have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
  have hL2 := memLp_dotProduct_div hM h2 hvm z₀
  have hWL2 := memLp_limitProcess_dotProduct_div hM h2 hvm hv hρ z₀
  -- the deviation from the direction of the pairing
  have hdev := integral_norm_sq_inv_pow_smul_generationVector_sub_smul_le hM h2 hv hvm hρ.le hB z₀
  have hW2 : ∀ n, Integrable (fun ω => (f n ω - W ω) ^ 2) P := fun n =>
    ((hL2 n).sub hWL2).integrable_sq
  have hdom : ∀ n ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u‖ ^ 2 ≤
      2 * ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u‖ ^ 2 +
        2 * ‖u‖ ^ 2 * (f n ω - W ω) ^ 2 := fun n ω => by
    have hsplit : (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u =
        ((ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u) +
          (f n ω - W ω) • u := by
      rw [sub_smul]; abel
    have hE : ‖(f n ω - W ω) • u‖ ^ 2 = ‖u‖ ^ 2 * (f n ω - W ω) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [hsplit]
    set a := (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u
    set b := (f n ω - W ω) • u
    have htri : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      have h := norm_add_le a b
      nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
    rw [hE] at htri
    linarith
  have hFI : ∀ n, Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
      W ω • u‖ ^ 2) P := fun n =>
    (((hdev n).1.const_mul 2).add ((hW2 n).const_mul _)).mono'
      (((hXm n).sub (hWm.smul_const u)).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom n ω)
  refine ⟨4 * c ^ 2 * C ^ 2 * (Z2 + Kε) + 2 * ‖u‖ ^ 2 * Kw, r, by positivity, hr0, hr1,
    fun n => ⟨hFI n, ?_⟩⟩
  -- the integral of the dominating function
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hDint : ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u‖ ^ 2 ∂P ≤
      2 * c ^ 2 * C ^ 2 * (Z2 + (n : ℝ) ^ 2 * Kε) * r ^ n := (hdev n).2
  have hWint : ∫ ω, (f n ω - W ω) ^ 2 ∂P ≤ Kw * r ^ n := by
    refine (integral_sq_dotProduct_div_sub_limitProcess_le hM h2 hvm hv hρ z₀ n).trans ?_
    rw [div_eq_mul_inv _ (ρ ^ n), ← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hρ0.le) (le_max_left _ _) n)
      hKw
  have hint : ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u‖ ^ 2 ∂P +
        2 * ‖u‖ ^ 2 * ∫ ω, (f n ω - W ω) ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hdev n).1.const_mul 2)
      ((hW2 n).const_mul _)]
    exact integral_mono (hFI n) (((hdev n).1.const_mul 2).add ((hW2 n).const_mul _)) (hdom n)
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have key : Z2 + (n : ℝ) * n * Kε ≤ (Z2 + Kε) * (n + 1) ^ 2 := by
    nlinarith [mul_nonneg hZ2 hN, mul_nonneg hKε hN, mul_nonneg (mul_nonneg hZ2 hN) hN]
  calc _ ≤ 2 * ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - f n ω • u‖ ^ 2 ∂P +
        2 * ‖u‖ ^ 2 * ∫ ω, (f n ω - W ω) ^ 2 ∂P := hint
    _ ≤ 2 * (2 * c ^ 2 * C ^ 2 * (Z2 + (n : ℝ) ^ 2 * Kε) * r ^ n) +
        2 * ‖u‖ ^ 2 * (Kw * r ^ n) := by gcongr
    _ = 4 * c ^ 2 * C ^ 2 * r ^ n * (Z2 + n * n * Kε) + 2 * ‖u‖ ^ 2 * Kw * r ^ n := by ring
    _ ≤ 4 * c ^ 2 * C ^ 2 * r ^ n * ((Z2 + Kε) * (n + 1) ^ 2) +
        2 * ‖u‖ ^ 2 * Kw * r ^ n * (n + 1) ^ 2 := by
      refine add_le_add (mul_le_mul_of_nonneg_left key (by positivity))
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
    _ = _ := by ring

/-- **The squared distance to the type direction is integrable** at every generation `n`, under the
hypotheses of the limit in mean square: a real mean matrix `M` with finite second moments, a
primitive `M` with a normalised positive Perron pair `u`, `v` for the eigenvalue `ρ > 1`. So the
expectations `𝔼‖Z n / ρ ^ n - W • u‖²` are integrals of integrable functions, and none is the value
`0` the integral takes otherwise. Here `Z n` is the vector of generation `n` and `W` the limit of
the Perron martingale `⟨Z n, v⟩ / ρ ^ n`. -/
theorem integrable_norm_sq_inv_pow_smul_generationVector_sub [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hprim : M.IsPrimitive)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 1 < ρ) (z₀ : V → ℕ) (n : ℕ) :
    Integrable (fun ω => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
      filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω • u‖ ^ 2) (offspringArrayLaw μ) := by
  obtain ⟨C, r, -, -, -, h⟩ :=
    exists_integral_norm_sq_inv_pow_smul_generationVector_sub_le hM h2 hprim hu hv hum hvm huv hρ
      z₀
  exact (h n).1

/-- **The type direction in mean square**: under a real mean matrix `M` with finite second moments,
a primitive `M` with a normalised positive Perron pair `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`,
`u ⬝ᵥ v = 1` and `ρ > 1`, `𝔼‖Z n / ρ ^ n - W • u‖² → 0`, where `W` is the limit of the Perron
martingale `⟨Z n, v⟩ / ρ ^ n`, `Z n` the vector of generation `n`. -/
theorem tendsto_integral_norm_sq_inv_pow_smul_generationVector_sub [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hprim : M.IsPrimitive)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    Tendsto (fun n => ∫ ω, ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
        filtration.limitProcess
          (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
          (offspringArrayLaw μ) ω • u‖ ^ 2 ∂(offspringArrayLaw μ)) atTop (𝓝 0) := by
  obtain ⟨C, r, hC, hr0, hr1, h⟩ :=
    exists_integral_norm_sq_inv_pow_smul_generationVector_sub_le hM h2 hprim hu hv hum hvm huv hρ
      z₀
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsum : Summable fun n : ℕ => C * ((n : ℝ) + 1) ^ 2 * r ^ n := by
    have := (((summable_pow_mul_geometric_of_norm_lt_one 2 hr).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2)).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 hr)).mul_left C
    refine this.congr fun n => ?_
    ring
  exact squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _) (fun n => (h n).2)
    hsum.tendsto_atTop_zero

/-- **The type direction, almost surely** (the type-direction half of the Kesten–Stigum theorem
under finite second moments): under a real mean matrix `M` with finite second moments, a primitive
`M` with a normalised positive Perron pair `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1` and
`ρ > 1`, almost surely `Z n / ρ ^ n → W • u`, where `W` is the limit of the Perron martingale
`⟨Z n, v⟩ / ρ ^ n`, `Z n` the vector of generation `n`. -/
theorem ae_tendsto_inv_pow_smul_generationVector [DecidableEq V]
    (hM : HasMeanMatrix μ M) (h2 : ∀ R S, ∫⁻ x, (x S : ℝ≥0∞) ^ 2 ∂μ R ≠ ⊤) (hprim : M.IsPrimitive)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    ∀ᵐ ω ∂(offspringArrayLaw μ), Tendsto
      (fun n => (ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ))) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω • u)) := by
  obtain ⟨C, r, hC, hr0, hr1, h⟩ :=
    exists_integral_norm_sq_inv_pow_smul_generationVector_sub_le hM h2 hprim hu hv hum hvm huv hρ
      z₀
  set W := filtration.limitProcess
    (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) (offspringArrayLaw μ)
  set g : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω =>
    ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) - W ω • u‖ ^ 2 with hg
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hsum : Summable fun n : ℕ => C * ((n : ℝ) + 1) ^ 2 * r ^ n := by
    have := (((summable_pow_mul_geometric_of_norm_lt_one 2 hr).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2)).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 hr)).mul_left C
    refine this.congr fun n => ?_
    ring
  have hb : ∀ n : ℕ, 0 ≤ C * ((n : ℝ) + 1) ^ 2 * r ^ n := fun n => by positivity
  have hm : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (g n ω)) (offspringArrayLaw μ) :=
    fun n => (h n).1.aemeasurable.ennreal_ofReal
  have hlin : ∫⁻ ω, ∑' n, ENNReal.ofReal (g n ω) ∂(offspringArrayLaw μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, C * ((n : ℝ) + 1) ^ 2 * r ^ n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hb hsum]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (h n).1 (ae_of_all _ fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h n).2
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hlin] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun n => g n ω) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    refine this.congr fun n => ?_
    simp [g]
  have h3 : Tendsto (fun n => ‖(ρ ^ n)⁻¹ • (fun S => (generationVector z₀ n ω S : ℝ)) -
      W ω • u‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    simp [g, Real.sqrt_sq (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 h3

end Direction

end MultitypeGaltonWatson
