/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenStigum
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvival
import PricedGrammars.Classical.Probability.LaplaceContinuity

/-!
# The Kesten–Stigum theorem for a multitype process: the converse

For the multitype Galton–Watson process `Z n` of
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/Process.lean`, with offspring laws
`μ R` on `V → ℕ` of finite mean matrix `M`, an irreducible `M`, a strictly positive right
eigenvector `M *ᵥ v = ρ • v` with `ρ > 1` and any start vector `z₀`, the almost-sure limit `W` of
the martingale `⟨Z n, v⟩ / ρ ^ n` has nonzero mean only if the total number of children `|ξ_R|`
of every type `R` satisfies the `L log L` condition `∑ k log k ℙ(|ξ_R| = k) < ∞`; otherwise
`W = 0` almost surely. With the sufficiency of
`PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigum.lean` this is the
Kesten–Stigum criterion as an equivalence.

The proof is the analytic one (the Laplace-transform route). Writing `φ t R = 𝔼[exp (-t W_R)]`
for the limit `W_R` from one type-`R` individual, `φ (ρ t) = genFun μ (φ t)`, so `y t = 𝟙 - φ t`
satisfies `y (ρ t) = M y t - D (y t)` with a defect `D ≥ 0` that is monotone on the cube. Pairing
with the left Perron vector `u` telescopes `∑_j ρ ^ j ⟨u, D (y (ρ ^ (-j-1)))⟩` against the bound
`⟨u, y t⟩ ≤ t ⟨u, 𝔼 W⟩`; irreducibility makes every coordinate of `y` positive, so
`y (ρ ^ (-j-1)) ≥ η ρ ^ (-j-1) 𝟙`, and the defect at the constant vector is the chord-slope defect
of the law of `|ξ_R|`, whose bounded partial sums force `L log L`.

## Main results

Standing: `[Fintype V]`, `[∀ R, IsProbabilityMeasure (μ R)]`, `hM : HasMeanMatrix μ M`; `W` is
`filtration.limitProcess (fun n ω ↦ (fun R ↦ (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
(offspringArrayLaw μ)`; `L log L` at `R` is
`Summable fun k : ℕ ↦ k * Real.log k * (μ R).real {x | ∑ S, x S = k}`.

* `MultitypeGaltonWatson.summable_mul_log_of_integral_limitProcess_ne_zero` — **the converse**:
  `M.IsIrreducible`, `M *ᵥ v = ρ • v`, `v > 0`, `1 < ρ`, any start `z₀`: `𝔼 W ≠ 0` implies
  `L log L` at every type.
* `MultitypeGaltonWatson.limitProcess_dotProduct_div_ae_eq_zero` — same hypotheses: if `L log L`
  fails at some type, `W = 0` almost surely from every start.
* `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_eq_iff` (start `z₀ ≠ 0`) and
  `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_single_eq_iff` (one type-`R₀`
  ancestor) — **the Kesten–Stigum theorem**: `𝔼 W = ⟨z₀, v⟩` (resp. `v R₀`) if and only if
  `L log L` holds at every type.
* `MultitypeGaltonWatson.summable_mul_log_of_comp_mul_eq_genFun` — the analytic core, with no
  process: a cube-valued solution `φ` of `φ (ρ t) = genFun μ (φ t)` below a linear bound
  `1 - φ t S ≤ c S t`, with `l (1 - φ 1 S) ≤ 1 - φ l S` on `[0, 1]` and `φ 1 S < 1` at every type,
  forces `L log L` at every type, given a left eigenvector `u > 0`, `u ᵥ* M = ρ • u`, `1 < ρ`.
* `MultitypeGaltonWatson.limitProcess_dotProduct_div_single_ae_eq_zero_of_ae_eq_zero` — irreducible
  `M`, `M *ᵥ v = ρ • v`, `v ≥ 0`, `ρ > 0`: if the limit from one type is `0` almost surely, so is
  the limit from every type.
* `MultitypeGaltonWatson.integrable_limitProcess_dotProduct_div` — `M *ᵥ v = ρ • v`, `v ≥ 0`,
  `ρ > 0`: `W` is integrable (no `L log L`).
* `MultitypeGaltonWatson.limitProcess_dotProduct_div_single_kestenStigum` — the theorem from one
  type-`R` individual, in one statement: for an irreducible `M`, `M *ᵥ v = ρ • v`, `v > 0`,
  `1 < ρ` and no moment assumption, `𝔼 W = v R` if and only if `L log L` holds at every type; under
  it the martingale `⟨Z n, v⟩ / ρ ^ n` is uniformly integrable, and otherwise `W = 0` almost surely.

## Modeling decisions

* The process, its filtration, the martingale `⟨Z n, v⟩ / ρ ^ n` and its limit are those of the
  multitype process module; the Laplace transforms and their functional equation are those of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean`, which need no
  moment beyond the mean.
* The elementary bounds on the Laplace transform of a nonnegative random variable
  (`ProbabilityTheory.one_sub_integral_exp_neg_mul_le`,
  `ProbabilityTheory.mul_one_sub_integral_exp_neg_mul_le`,
  `ProbabilityTheory.integral_exp_neg_mul_lt_one`) are those of
  `PricedGrammars/Classical/Probability/LaplaceContinuity.lean`.
* The `L log L` condition is read on the total number of children `|ξ_R| = ∑ S, ξ_R S`, as in the
  sufficiency module; Mathlib's `Real.log` vanishes at `0` and `1`, so the terms are nonnegative.
* The left Perron vector is not a hypothesis: it is obtained from the irreducibility of `M`, and
  its root is identified with `ρ` through the positive right eigenvector `v`. Neither a
  normalisation `u ⬝ᵥ v = 1` nor primitivity is used.
* The converse is stated for every start vector; a nonzero mean from `z₀` produces a one-ancestor
  type whose limit is not almost surely `0`, and irreducibility spreads this to every type.

## Scope

* Irreducible mean matrices only: irreducibility enters twice (the left Perron vector, and the
  spreading of a nondegenerate limit to every type); reducible mean matrices are not treated.
* `ρ > 1` with a strictly positive right eigenvector; critical and subcritical processes are not
  treated here.
* Only the mean and the null set of `W` are described; the law of `W` on `(0, ∞)`, the Seneta–Heyde
  norming when `L log L` fails and the almost-sure type direction are not proved here.
* The route is analytic; no size-biased tree or change of measure is constructed.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V.6 (Theorem 2) and
  Chapter I.10.

## Tags

multitype Galton–Watson process, Kesten–Stigum theorem, L log L, Laplace transform, Perron vector
-/
@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
  {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ}

/-- Under a real mean matrix and a nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, the
limit `W` of `⟨Z n, v⟩ / ρ ^ n` is integrable (no moment beyond the mean is needed). -/
theorem integrable_limitProcess_dotProduct_div (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) :
    Integrable (filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ)) (offspringArrayLaw μ) := by
  refine (Filtration.memLp_limitProcess_of_eLpNorm_bdd
    (R := Real.toNNReal ((fun R => (z₀ R : ℝ)) ⬝ᵥ v)) (fun n => ?_) fun n => ?_).integrable le_rfl
  · exact (((martingale_dotProduct_div hM z₀ hv hρ.ne').stronglyAdapted n).mono
      (filtration.le n)).aestronglyMeasurable
  · have hnn : ∀ ω, 0 ≤ (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n := fun ω =>
      div_nonneg (dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _) hv0)
        (pow_nonneg hρ.le n)
    refine le_of_eq ?_
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [Real.enorm_of_nonneg (hnn _)]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_dotProduct_generationVector hM z₀ n v).div_const _) (Eventually.of_forall hnn),
      integral_dotProduct_div hM z₀ hv hρ.ne']
    rfl

/-- **The limit vanishes along the edges of the mean matrix**: under a real mean matrix and a
nonnegative right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`, write `W_R` for the limit of
`⟨Z n, v⟩ / ρ ^ n` from one type-`R` individual. If `W_R = 0` almost surely and the mean matrix
is irreducible, then `W_S = 0` almost surely for every type `S`. -/
theorem limitProcess_dotProduct_div_single_ae_eq_zero_of_ae_eq_zero [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v)
    (hρ : 0 < ρ) {R S : V}
    (h : filtration.limitProcess
      (fun n ω => (fun T => (generationVector (Pi.single R 1) n ω T : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0) :
    filtration.limitProcess
      (fun n ω => (fun T => (generationVector (Pi.single S 1) n ω T : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0 := by
  set Z : Set V := {T | filtration.limitProcess
      (fun n ω => (fun T' => (generationVector (Pi.single T 1) n ω T' : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0} with hZ
  set φ : V → ℝ := fun T => ∫ ω, Real.exp (-1 * filtration.limitProcess
      (fun n ω => (fun T' => (generationVector (Pi.single T 1) n ω T' : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) with hφ
  have hφI : φ ∈ Set.Icc (0 : V → ℝ) 1 := ⟨fun T => (integral_exp_neg_mul_limitProcess_mem_Icc
    hM hv hv0 hρ zero_le_one _).1, fun T => (integral_exp_neg_mul_limitProcess_mem_Icc
    hM hv hv0 hρ zero_le_one _).2⟩
  have hy : 1 - φ ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun T => sub_nonneg.2 (hφI.2 T), fun T => sub_le_self _ (hφI.1 T)⟩
  have hfc : Matrix.ForwardClosed M Z := by
    intro T hT T' hTT'
    have h1 : ∫ ω, Real.exp (-(ρ * 1) * filtration.limitProcess
        (fun n ω => (fun T'' => (generationVector (Pi.single T 1) n ω T'' : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) = 1 := by
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
        filter_upwards [hT] with ω hω
        simp [hω])]
      simp
    rw [integral_exp_neg_mul_limitProcess_dotProduct_div_mul hM hv hv0 hρ zero_le_one] at h1
    have h2 := measureReal_mul_le_one_sub_genFun_one_sub (μ := μ) hy T T'
    rw [sub_sub_cancel] at h2
    change _ ≤ 1 - genFun μ φ T at h2
    rw [h1, sub_self] at h2
    have h3 := measureReal_one_le_apply_pos hM hTT'
    have h4 : (1 - φ) T' ≤ 0 := by
      by_contra h5
      exact absurd h2 (not_le.2 (mul_pos h3 (not_le.1 h5)))
    by_contra hT'
    have h6 := ProbabilityTheory.integral_exp_neg_mul_lt_one
      Filtration.stronglyMeasurable_limit_process'.measurable.aemeasurable
      (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ _) one_pos hT'
    change φ T' < 1 at h6
    simp only [Pi.sub_apply, Pi.one_apply] at h4
    linarith
  obtain ⟨k, hk⟩ := hirr.exists_pow_pos R S
  exact hfc.mem_of_pow_pos hM.nonneg k (show R ∈ Z from h) hk

/-- **The analytic core of the converse**: let `M` be the mean matrix of `μ`, `u > 0` a left
eigenvector `u ᵥ* M = ρ • u` with `ρ > 1`, and `φ : ℝ → V → ℝ` a solution of the functional
equation `φ (ρ t) = genFun μ (φ t)` (`t ≥ 0`) with values in the cube, below the linear bound
`1 - φ t S ≤ c S t`, with `l (1 - φ 1 S) ≤ 1 - φ l S` for `l ∈ [0, 1]` and `φ 1 S < 1` at every
type. Then the total number of children `|ξ_R|` of every type satisfies
`∑ k log k ℙ(|ξ_R| = k) < ∞`. -/
theorem summable_mul_log_of_comp_mul_eq_genFun (hM : HasMeanMatrix μ M) {u : V → ℝ}
    (hu : ∀ S, 0 < u S) (hum : u ᵥ* M = ρ • u) (hρ : 1 < ρ) {φ : ℝ → V → ℝ} {c : V → ℝ}
    (hφ : ∀ t, 0 ≤ t → φ t ∈ Set.Icc 0 1) (hfe : ∀ t, 0 ≤ t → φ (ρ * t) = genFun μ (φ t))
    (hup : ∀ t, 0 ≤ t → ∀ S, 1 - φ t S ≤ c S * t)
    (hlow : ∀ l, 0 ≤ l → l ≤ 1 → ∀ S, l * (1 - φ 1 S) ≤ 1 - φ l S) (hpos : ∀ S, φ 1 S < 1)
    (R : V) :
    Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} := by
  have : Nonempty V := ⟨R⟩
  have hρ0 : 0 < ρ := by linarith
  set y : ℝ → V → ℝ := fun t ↦ 1 - φ t with hydef
  have hy : ∀ t, 0 ≤ t → y t ∈ Set.Icc (0 : V → ℝ) 1 := fun t ht ↦
    ⟨fun S ↦ sub_nonneg.2 ((hφ t ht).2 S), fun S ↦ sub_le_self _ ((hφ t ht).1 S)⟩
  set τ : ℕ → ℝ := fun j ↦ (ρ ^ j)⁻¹ with hτdef
  have hτ0 : ∀ j, 0 ≤ τ j := fun j ↦ by positivity
  have hτ1 : ∀ j, τ j ≤ 1 := fun j ↦ inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
  have hτs : ∀ j, ρ * τ (j + 1) = τ j := fun j ↦ by
    simp only [τ, pow_succ]
    field_simp
  -- one generation: `y (τ j) = 𝟙 - G (𝟙 - y (τ (j + 1)))`
  have hstep : ∀ j, y (τ j) = 1 - genFun μ (1 - y (τ (j + 1))) := fun j ↦ by
    simp only [y, sub_sub_cancel]
    rw [← hτs j, hfe _ (hτ0 _)]
  set A : ℕ → ℝ := fun j ↦ u ⬝ᵥ y (τ j) with hAdef
  set d : ℕ → V → ℝ := fun j ↦ M *ᵥ y (τ (j + 1)) - y (τ j) with hddef
  have hd0 : ∀ j S, 0 ≤ d j S := fun j S ↦ by
    have := one_sub_genFun_one_sub_le hM (hy _ (hτ0 (j + 1)))
    simp only [d, Pi.sub_apply]
    rw [hstep j]
    exact sub_nonneg.2 (this S)
  have hAd : ∀ j, ρ * A (j + 1) - A j = u ⬝ᵥ d j := fun j ↦ by
    simp only [A, d, dotProduct_sub, Matrix.dotProduct_mulVec, hum, smul_dotProduct, smul_eq_mul]
  have htel : ∀ n, ∑ j ∈ range n, ρ ^ j * u ⬝ᵥ d j = ρ ^ n * A n - A 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, ← hAd n, pow_succ]
      ring
  set C := ∑ S, u S * c S with hCdef
  have hAn : ∀ n, ρ ^ n * A n ≤ C := fun n ↦ by
    have h1 : A n ≤ ∑ S, u S * (c S * τ n) :=
      sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hup _ (hτ0 n) S) (hu S).le
    calc ρ ^ n * A n ≤ ρ ^ n * ∑ S, u S * (c S * τ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C := by
          rw [mul_sum]
          refine sum_congr rfl fun S _ ↦ ?_
          simp only [τ]
          field_simp
  have hA0 : 0 ≤ A 0 := dotProduct_nonneg_of_nonneg (fun S ↦ (hu S).le) (hy _ (hτ0 0)).1
  -- the smallest coordinate of `y 1`
  obtain ⟨S₁, hS₁⟩ := Finite.exists_min fun S ↦ y 1 S
  set η := y 1 S₁ with hηdef
  have hη : 0 < η := sub_pos.2 (hpos S₁)
  have hη1 : η ≤ 1 := sub_le_self _ ((hφ 1 zero_le_one).1 S₁)
  set s : ℕ → ℝ := fun j ↦ η / ρ * ρ⁻¹ ^ j with hsdef
  have hs : ∀ j, s j = η * τ (j + 1) := fun j ↦ by
    simp only [s, τ, inv_pow, pow_succ]
    field_simp
  have hsI : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨by rw [hs]; exact mul_nonneg hη.le (hτ0 _),
      by rw [hs]; exact mul_le_one₀ hη1 (hτ0 _) (hτ1 _)⟩
  have hsy : ∀ j, (fun _ ↦ s j) ≤ y (τ (j + 1)) := fun j S ↦ by
    rw [hs]
    calc η * τ (j + 1) ≤ y 1 S * τ (j + 1) := mul_le_mul_of_nonneg_right (hS₁ S) (hτ0 _)
      _ = τ (j + 1) * (1 - φ 1 S) := by simp only [y, Pi.sub_apply, Pi.one_apply]; ring
      _ ≤ 1 - φ (τ (j + 1)) S := hlow _ (hτ0 _) (hτ1 _) S
  set p : ℕ → ℝ := fun k ↦ (μ R).real {x | ∑ S, x S = k} with hpdef
  have hp : ∀ k, 0 ≤ p k := fun k ↦ measureReal_nonneg
  have hpm := hasSum_mul_measureReal_sum_eq hM R
  -- the defect at `y (τ (j + 1))` dominates the chord-slope defect at `s j`
  have hdR : ∀ j, s j * (∑ S, M R S - GaltonWatson.chordSlope p (s j)) ≤ d j R := fun j ↦ by
    have h1 := mulVec_sub_one_sub_genFun_one_sub_le hM
      ⟨fun _ ↦ (hsI j).1, fun _ ↦ (hsI j).2⟩ (hy _ (hτ0 _)) (hsy j) R
    rw [mulVec_const_sub_one_sub_genFun_one_sub_const hM (hsI j) R] at h1
    simp only [d, Pi.sub_apply]
    rw [hstep j]
    exact h1
  have hkey : ∀ j, u R * (η / ρ) * (∑ S, M R S - GaltonWatson.chordSlope p (s j)) ≤
      ρ ^ j * u ⬝ᵥ d j := fun j ↦ by
    have h2 : u R * d j R ≤ u ⬝ᵥ d j :=
      single_le_sum (f := fun S ↦ u S * d j S) (fun S _ ↦ mul_nonneg (hu S).le (hd0 j S))
        (mem_univ R)
    have h3 : ρ ^ j * s j = η / ρ := by
      simp only [s, inv_pow]
      field_simp
    calc u R * (η / ρ) * (∑ S, M R S - GaltonWatson.chordSlope p (s j))
        = ρ ^ j * (u R * (s j * (∑ S, M R S - GaltonWatson.chordSlope p (s j)))) := by
          rw [← h3]
          ring
      _ ≤ ρ ^ j * (u R * d j R) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdR j) (hu R).le)
            (by positivity)
      _ ≤ ρ ^ j * u ⬝ᵥ d j := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hcR : 0 < u R * (η / ρ) := mul_pos (hu R) (div_pos hη hρ0)
  refine GaltonWatson.summable_mul_log_of_sum_range_sub_chordSlope_le hp hpm (inv_pos.2 hρ0)
    (inv_lt_one_of_one_lt₀ hρ) (div_pos hη hρ0) (div_le_one_of_le₀ (hη1.trans hρ.le) hρ0.le)
    (B := C / (u R * (η / ρ))) fun n ↦ ?_
  rw [le_div_iff₀ hcR, mul_comm, mul_sum]
  calc ∑ j ∈ range n, u R * (η / ρ) * (∑ S, M R S - GaltonWatson.chordSlope p (s j))
      ≤ ∑ j ∈ range n, ρ ^ j * u ⬝ᵥ d j := sum_le_sum fun j _ ↦ hkey j
    _ = ρ ^ n * A n - A 0 := htel n
    _ ≤ C := by linarith [hAn n]

/-- **The converse of the Kesten–Stigum theorem, multitype**: under a real mean matrix `M` that
is irreducible, a strictly positive right eigenvector `M *ᵥ v = ρ • v` with `ρ > 1`, and any start
vector `z₀`, if the limit `W` of `⟨Z n, v⟩ / ρ ^ n` has nonzero mean, then the total number of
children `|ξ_R|` of every type `R` satisfies `∑ k log k ℙ(|ξ_R| = k) < ∞`; by the functional
equation of the Laplace transforms of the limits, iterated towards `0` and paired with the left
Perron vector. -/
theorem summable_mul_log_of_integral_limitProcess_ne_zero (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ)
    (hW : ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) ≠ 0) (R : V) :
    Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} := by
  classical
  have : Nonempty V := ⟨R⟩
  have hρ0 : 0 < ρ := by linarith
  have hv0 : 0 ≤ v := fun S => (hvpos S).le
  -- the left Perron vector at the root `ρ`
  obtain ⟨u, -, r, hu, -, hr, hum, -, -, hspec⟩ := Matrix.exists_perron_pair hirr
  have hrρ : r = ρ := by
    have h := Matrix.spectralRadius_eq_of_mulVec_eq hM.nonneg hvpos (c := ρ) fun i => by
      rw [hv]
      rfl
    rw [hspec] at h
    exact (ENNReal.ofReal_eq_ofReal_iff hr.le hρ0.le).1 h
  subst hrρ
  have hum' : u ᵥ* M = r • u := funext fun j => (hum j).trans (by simp)
  -- the limit from some one-ancestor start is not almost surely `0`
  have hex : ∃ R₀, ¬ filtration.limitProcess
      (fun n ω => (fun T => (generationVector (Pi.single R₀ 1) n ω T : ℝ)) ⬝ᵥ v / r ^ n)
      (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hW ?_
    have hz : filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / r ^ n)
        (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0 := by
      by_contra hne
      have h1 := ProbabilityTheory.integral_exp_neg_mul_lt_one
        Filtration.stronglyMeasurable_limit_process'.measurable.aemeasurable
        (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ0 z₀) one_pos hne
      rw [integral_exp_neg_mul_limitProcess_dotProduct_div hM hv hv0 hρ0 zero_le_one] at h1
      have h2 : ∀ S, ∫ ω, Real.exp (-1 * filtration.limitProcess
          (fun n ω => (fun T => (generationVector (Pi.single S 1) n ω T : ℝ)) ⬝ᵥ v / r ^ n)
          (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ) = 1 := fun S => by
        rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by
          filter_upwards [hall S] with ω hω
          simp [hω])]
        simp
      rw [Finset.prod_eq_one fun S _ => by rw [h2 S, one_pow]] at h1
      exact lt_irrefl _ h1
    rw [integral_congr_ae hz]
    simp
  obtain ⟨R₀, hR₀⟩ := hex
  refine summable_mul_log_of_comp_mul_eq_genFun hM hu hum' hρ
    (φ := fun t S => ∫ ω, Real.exp (-t * filtration.limitProcess
      (fun n ω => (fun T => (generationVector (Pi.single S 1) n ω T : ℝ)) ⬝ᵥ v / r ^ n)
      (offspringArrayLaw μ) ω) ∂(offspringArrayLaw μ))
    (c := fun S => ∫ ω, filtration.limitProcess
      (fun n ω => (fun T => (generationVector (Pi.single S 1) n ω T : ℝ)) ⬝ᵥ v / r ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ))
    (fun t ht => ⟨fun S => (integral_exp_neg_mul_limitProcess_mem_Icc hM hv hv0 hρ0 ht _).1,
      fun S => (integral_exp_neg_mul_limitProcess_mem_Icc hM hv hv0 hρ0 ht _).2⟩)
    (fun t ht => funext fun S =>
      integral_exp_neg_mul_limitProcess_dotProduct_div_mul hM hv hv0 hρ0 ht S)
    (fun t ht S => (ProbabilityTheory.one_sub_integral_exp_neg_mul_le
      (integrable_limitProcess_dotProduct_div hM hv hv0 hρ0 _)
      (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ0 _) ht).trans_eq (mul_comm _ _))
    (fun l hl0 hl1 S => by
      have h := ProbabilityTheory.mul_one_sub_integral_exp_neg_mul_le
        Filtration.stronglyMeasurable_limit_process'.measurable.aemeasurable
        (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ0 (Pi.single S 1)) hl0 hl1
        zero_le_one
      rwa [mul_one] at h)
    (fun S => ProbabilityTheory.integral_exp_neg_mul_lt_one
      Filtration.stronglyMeasurable_limit_process'.measurable.aemeasurable
      (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ0 _) one_pos fun hS =>
        hR₀ (limitProcess_dotProduct_div_single_ae_eq_zero_of_ae_eq_zero hM hirr hv hv0 hρ0 hS))
    R

/-- **Kesten–Stigum, the degenerate case, multitype**: under an irreducible real mean matrix, a
strictly positive right eigenvector `M *ᵥ v = ρ • v` with `ρ > 1`, if the total number of
children of some type fails `∑ k log k ℙ(|ξ_R| = k) < ∞`, then from every start vector the limit
`W` of `⟨Z n, v⟩ / ρ ^ n` is `0` almost surely. -/
theorem limitProcess_dotProduct_div_ae_eq_zero (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ¬∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) =ᵐ[offspringArrayLaw μ] 0 := by
  have hρ0 : 0 < ρ := by linarith
  have hv0 : 0 ≤ v := fun S => (hvpos S).le
  have h0 : ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = 0 := by
    by_contra h
    exact hlog (summable_mul_log_of_integral_limitProcess_ne_zero hM hirr hv hvpos hρ z₀ h)
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_limitProcess_dotProduct_div hM hv hv0 hρ0 z₀)
    (integrable_limitProcess_dotProduct_div hM hv hv0 hρ0 z₀)).1 h0

/-- **The Kesten–Stigum theorem, multitype**: under an irreducible real mean matrix, a strictly
positive right eigenvector `M *ᵥ v = ρ • v` with `ρ > 1` and a nonzero start vector `z₀`, the
limit `W` of `⟨Z n, v⟩ / ρ ^ n` has mean `⟨z₀, v⟩` if and only if the total number of children
of every type satisfies `∑ k log k ℙ(|ξ_R| = k) < ∞`. -/
theorem integral_limitProcess_dotProduct_div_eq_iff (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    {z₀ : V → ℕ} (hz₀ : z₀ ≠ 0) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = (fun R => (z₀ R : ℝ)) ⬝ᵥ v ↔
      ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} := by
  refine ⟨fun h => summable_mul_log_of_integral_limitProcess_ne_zero hM hirr hv hvpos hρ z₀ ?_,
    fun h => integral_limitProcess_dotProduct_div_of_summable_mul_log hM hv hvpos hρ h z₀⟩
  rw [h]
  obtain ⟨R₀, hR₀⟩ := Function.ne_iff.1 hz₀
  refine (lt_of_lt_of_le (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR₀)) (hvpos R₀))
    (single_le_sum (f := fun R => (z₀ R : ℝ) * v R)
      (fun R _ => mul_nonneg (Nat.cast_nonneg _) (hvpos R).le) (mem_univ R₀))).ne'

/-- **The Kesten–Stigum theorem, multitype, from one ancestor**: under an irreducible real mean
matrix and a strictly positive right eigenvector `M *ᵥ v = ρ • v` with `ρ > 1`, the limit `W` of
`⟨Z n, v⟩ / ρ ^ n` from one type-`R₀` individual has mean `v R₀` if and only if the total number
of children of every type satisfies `∑ k log k ℙ(|ξ_R| = k) < ∞`. -/
theorem integral_limitProcess_dotProduct_div_single_eq_iff [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (R₀ : V) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = v R₀ ↔
      ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} :=
  ⟨fun h => summable_mul_log_of_integral_limitProcess_ne_zero hM hirr hv hvpos hρ _
      (h ▸ (hvpos R₀).ne'),
    fun h => integral_limitProcess_dotProduct_div_single_of_summable_mul_log hM hv hvpos hρ h R₀⟩

end MultitypeGaltonWatson

/-! ### From one individual -/

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure (V → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)]

/-- **The Kesten–Stigum theorem from one individual.** For a multitype Galton–Watson process with
probability offspring laws, an irreducible mean matrix `M`, a real `ρ > 1` and a strictly positive
right eigenvector `M *ᵥ v = ρ • v`, from one type-`R` individual, without any moment assumption, the
limit `W` of the martingale `W_n = ⟨Z_n, v⟩ / ρ^n` has `E W = v_R` exactly when every type's total
offspring count satisfies `Σ_k k log k · P(|ξ| = k) < ∞`; under it the martingale `W_n` is uniformly
integrable, and otherwise `W = 0` almost surely. -/
theorem limitProcess_dotProduct_div_single_kestenStigum (M : Matrix V V ℝ)
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (ρ : ℝ)
    (hsup : 1 < ρ) (v : V → ℝ) (hv : ∀ R, 0 < v R) (hvm : M *ᵥ v = ρ • v) (R : V) :
    let P := offspringArrayLaw μ
    let Wn : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun n ω =>
      (fun S => (generationVector (Pi.single R 1 : V → ℕ) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n
    let W := (filtration (V := V)).limitProcess Wn P
    let LlogL : Prop := ∀ T, Summable fun k : ℕ => (k : ℝ) * Real.log k *
      (μ T).real {x | ∑ S, x S = k}
    (∫ ω, W ω ∂P = v R ↔ LlogL) ∧ (LlogL → UniformIntegrable Wn 1 P) ∧
    (¬ LlogL → W =ᵐ[P] 0) :=
  ⟨integral_limitProcess_dotProduct_div_single_eq_iff hM hirr hvm hv hsup R,
    fun h ↦ uniformIntegrable_dotProduct_div hM hvm hv hsup h _,
    fun h ↦ limitProcess_dotProduct_div_ae_eq_zero hM hirr hvm hv hsup h _⟩

end MultitypeGaltonWatson
