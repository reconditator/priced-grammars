/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigum
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductConvergence
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.KilledBranchingWalk
import PricedGrammars.Classical.Probability.GaltonWatson.SubcriticalSurvival
import PricedGrammars.Classical.Topology.SequenceLimits

/-!
# The subcritical survival law of a multitype Galton–Watson process

Let `μ R` be the offspring law of a type-`R` individual of a multitype Galton–Watson process on a
finite set `V` of types, with a real mean matrix `M` (`MultitypeGaltonWatson.HasMeanMatrix`: no
bound on the support and no moment beyond the first), offspring generating function
`G = MultitypeGaltonWatson.genFun μ`, survival vector `yₙ = 𝟙 − G^n(0)` and, for a left
eigenvector `u ᵥ* M = ρ • u`, Perron projection `aₙ = u ⬝ᵥ yₙ`. The coordinate `(yₙ)_R` is the
probability that generation `n` of the process started from one type-`R` individual is nonempty
(`MultitypeGaltonWatson.measureReal_generationVector_ne_zero_single`). This file proves the
subcritical survival law of Joffe and Spitzer at a general offspring law: `aₙ / ρ ^ n` decreases
to a limit `c`; for an irreducible `M` and `0 < ρ < 1`, `c > 0` if and only if the total number
of children of every type satisfies the `L log L` condition; each type then survives at rate
`Θ(ρ ^ n)`, and `ρ ^ (−n) yₙ → c v` when `M` is primitive. For finitely many offspring vectors
per type the `L log L` condition always holds, so `c > 0` at `0 < ρ < 1` with no moment
condition; the last section states the law in that case on the real iteration of the polynomial
system (`MonotonePolySystem.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos`).

## Main results

* `MultitypeGaltonWatson.antitone_dotProduct_one_sub_iterate_genFun_div_pow`,
  `MultitypeGaltonWatson.tendsto_dotProduct_one_sub_iterate_genFun_div_pow` — **monotonicity**:
  for a nonnegative `u ᵥ* M = ρ • u` and any `ρ > 0`, `aₙ / ρ ^ n` is non-increasing and
  converges to `c = ⨅ n, aₙ / ρ ^ n ∈ [0, u ⬝ᵥ 𝟙]`; at a strictly positive `u`,
  `(yₙ)_R ≤ (u ⬝ᵥ 𝟙) / u_R · ρ ^ n`
  (`MultitypeGaltonWatson.one_sub_iterate_genFun_apply_le_mul_pow`).
* `MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_div_pow_eq_mul_prod`,
  `MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff` — **the defect
  product**: at a strictly positive `u` and `ρ > 0`, with no irreducibility, `aₙ > 0`
  (`MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_pos`),
  `aₙ / ρ ^ n = a₀ ∏_{j < n} (1 − δⱼ)` with `δⱼ = u ⬝ᵥ (M yⱼ − yⱼ₊₁) / (ρ aⱼ) ∈ [0, 1)`, and
  `c > 0` if and only if `∑ δⱼ < ∞`.
* `MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff_summable_mul_log`
  — **the `L log L` criterion**: for an irreducible `M`, a strictly positive `u` and
  `0 < ρ < 1`, `c > 0` if and only if `∑ₖ k log k ℙ(|ξ_R| = k) < ∞` for every type `R`, where
  `|ξ_R|` is the total number of children of a type-`R` individual. The direction from
  `L log L` to `c > 0` (`MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos`)
  assumes no irreducibility; without `L log L`, `(yₙ)_R / ρ ^ n → 0`
  (`MultitypeGaltonWatson.tendsto_one_sub_iterate_genFun_apply_div_pow_zero`, irreducible `M`).
* `MultitypeGaltonWatson.exists_pos_mul_one_sub_iterate_genFun_apply_le` — **the Harnack
  comparison**: for an irreducible `M` there are `η > 0` and `N` with `η (yₙ)_S ≤ (yₙ)_R` for all
  `n ≥ N` and all types; hence, when `c > 0` (any `ρ > 0`), each type survives at rate
  `Θ(ρ ^ n)` (`MultitypeGaltonWatson.isTheta_one_sub_iterate_genFun_apply`), and
  `aₙ ~ c ρ ^ n` (`MultitypeGaltonWatson.isEquivalent_dotProduct_one_sub_iterate_genFun`, no
  irreducibility).
* `MultitypeGaltonWatson.tendsto_inv_pow_smul_one_sub_iterate_genFun` — **the vector form**: for
  a primitive `M`, strictly positive `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1` and any
  `ρ > 0`, `ρ ^ (−n) yₙ → c v`; when `c > 0`, `(yₙ)_R ~ c v_R ρ ^ n`
  (`MultitypeGaltonWatson.isEquivalent_one_sub_iterate_genFun_apply`).
* The same statements on the process, for `ℙ_R(Z n ≠ 0)` under
  `MultitypeGaltonWatson.offspringArrayLaw μ` from one type-`R` individual:
  `MultitypeGaltonWatson.tendsto_measureReal_generationVector_ne_zero_div_pow` (primitive `M`,
  any `ρ > 0`: `ℙ_R(Z n ≠ 0) / ρ ^ n → c v_R`),
  `MultitypeGaltonWatson.isEquivalent_measureReal_generationVector_ne_zero` (primitive `M`,
  `0 < ρ < 1`, `L log L` at every type: `ℙ_R(Z n ≠ 0) ~ c v_R ρ ^ n`),
  `MultitypeGaltonWatson.isTheta_measureReal_generationVector_ne_zero` (irreducible `M`,
  `0 < ρ < 1`, `L log L` at every type: `Θ(ρ ^ n)`),
  `MultitypeGaltonWatson.isLittleO_measureReal_generationVector_ne_zero` (irreducible `M`,
  `0 < ρ < 1`, `L log L` failing at some type: `o(ρ ^ n)`).
* The comparison tools: `MultitypeGaltonWatson.mulVec_sub_one_sub_genFun_one_sub_le` (the defect
  `M y − (𝟙 − G(𝟙 − y))` is monotone on the cube),
  `MultitypeGaltonWatson.mulVec_const_sub_one_sub_genFun_one_sub_const` (at a constant vector
  `s 𝟙` it is `s (m_R − chordSlope p_R s)`, `p_R` the law of `|ξ_R|` and `m_R = ∑_S M R S` its
  mean, `MultitypeGaltonWatson.hasSum_mul_measureReal_sum_eq`),
  `MultitypeGaltonWatson.measureReal_mul_le_one_sub_genFun_one_sub`
  (`ℙ(ξ_R(S) ≥ 1) y_S ≤ 1 − G(𝟙 − y)_R`); and the single-type comparisons at a base `ρ` other
  than the mean, `GaltonWatson.summable_sub_chordSlope_pow_of_lt_one` and
  `GaltonWatson.summable_mul_log_of_sum_range_sub_chordSlope_le`. The product bound behind the
  monotone defect, `Finset.prod_pow_sub_prod_pow_le`, is in
  `PricedGrammars/Classical/Order/MonomialBounds.lean`.
* `MultitypeGaltonWatson.sum_mul_measureReal_generationVector_ne_zero`,
  `MultitypeGaltonWatson.antitone_tendsto_sum_mul_measureReal_generationVector_ne_zero_div_pow`,
  `MultitypeGaltonWatson.subcritical_survival_of_isIrreducible`,
  `MultitypeGaltonWatson.tendsto_measureReal_generationVector_ne_zero_div_pow_of_tendsto` — **the
  process readings at the spectral radius** `ρ = ρ(M)` (`Matrix.realRadius`), the eigenvectors
  as hypotheses: for every `u`, `Σ_R u_R ℙ_R(Z n ≠ 0) = u ⬝ᵥ (𝟙 − G^n(0))`; at `ρ(M) > 0` and a
  nonnegative `u ᵥ* M = ρ(M) • u`, this projection over `ρ(M) ^ n` is non-increasing with a limit
  `c ≥ 0`; at an irreducible `M` with `0 < ρ(M) < 1` and a strictly positive `u`, `c > 0` exactly
  under the `L log L` condition at every type, every type then surviving with probability
  `Θ(ρ(M) ^ n)`, and with probability `o(ρ(M) ^ n)` otherwise; at a primitive `M` with strictly
  positive `u`, `v`, `u ⬝ᵥ v = 1`, `ℙ_R(Z n ≠ 0) / ρ(M) ^ n → c v_R`.
* **Finitely many offspring vectors** (the last section, namespace `MonotonePolySystem`): for a
  probabilistic monotone polynomial system `𝔉`, with mean matrix `M = 𝔉′(𝟙)`, the statements
  above on the real iteration `𝔉^n(0)` —
  `MonotonePolySystem.antitone_dotProduct_one_sub_iterate_evalReal_div_pow`,
  `MonotonePolySystem.tendsto_dotProduct_one_sub_iterate_evalReal_div_pow`,
  `MonotonePolySystem.one_sub_iterate_evalReal_apply_le_mul_pow`,
  `MonotonePolySystem.dotProduct_one_sub_iterate_evalReal_div_pow_eq_mul_prod`,
  `MonotonePolySystem.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos_iff`,
  `MonotonePolySystem.exists_pos_mul_one_sub_iterate_evalReal_apply_le`,
  `MonotonePolySystem.tendsto_inv_pow_smul_one_sub_iterate_evalReal` and their companions, under
  the same hypotheses on `u`, `v`, `ρ` and `M` — and, with no moment hypothesis, `c > 0` at
  `0 < ρ < 1` (`MonotonePolySystem.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos`), hence
  `aₙ ~ c ρ ^ n` (`MonotonePolySystem.isEquivalent_dotProduct_one_sub_iterate_evalReal`), the
  rate `Θ(ρ ^ n)` at an irreducible `M`
  (`MonotonePolySystem.isTheta_one_sub_iterate_evalReal_apply`) and `(yₙ)_R ~ c v_R ρ ^ n` at a
  primitive `M` (`MonotonePolySystem.isEquivalent_one_sub_iterate_evalReal_apply`). The defect is
  quadratic at finite support
  (`MonotonePolySystem.exists_mulVec_sub_one_sub_evalReal_one_sub_le`), and the reverse tangent
  bounds `MonotonePolySystem.exists_mulVec_le_mul_one_sub_evalReal_one_sub` and
  `MonotonePolySystem.exists_mulVec_one_sub_iterate_evalReal_le` bound `M y` by a multiple of the
  one-generation survival.
* `MonotonePolySystem.exists_pos_mul_pow_mulVec_one_le_one_sub_iterate_evalReal` — **at finite
  support the survival probability is of the exact order of the expected population, at a reducible
  matrix too**: for `ρ(M) < 1` there is `c > 0` with `c (M ^ n 𝟙)_R ≤ (𝟙 − 𝔉^n(0))_R ≤ (M ^ n 𝟙)_R`
  at every `n` and every type; it rests on
  `MonotonePolySystem.exists_mul_mulVec_le_one_sub_evalReal`, `(1 − N t) M y ≤ 𝟙 − 𝔉(𝟙 − y)` for a
  constant `N ≥ 0` and `0 ≤ y ≤ t ≤ 1`.

## Modeling decisions

* The survival probabilities are the real iteration `𝟙 − G^n(0)`, as in
  `MultitypeGaltonWatson.extinctionVector`; the process statements read them through
  `MultitypeGaltonWatson.measureReal_generationVector_ne_zero_single`.
* Letters follow the library's orientation: `u` is a LEFT eigenvector (`u ᵥ* M = ρ • u`, the
  weights of the projection `aₙ`) and `v` a RIGHT one (`M *ᵥ v = ρ • v`, the profile of the
  limit); Athreya and Ney name them the other way round. The eigen-data are hypotheses; an
  irreducible `M` supplies them at its Perron root (`Matrix.exists_perron_pair`).
* The limiting constant is written as the infimum `⨅ n, aₙ / ρ ^ n`, the limit by monotonicity;
  no separate name is introduced and it is not computed in closed form. It depends on the
  normalisation of `u`; in the vector form the product `c v` does not.
* The `L log L` condition is stated on the total number of children,
  `Summable fun k ↦ k * Real.log k * (μ R).real {x | ∑ S, x S = k}`. It is equivalent to the
  condition on `⟨ξ_R, v⟩ log ⟨ξ_R, v⟩` for a strictly positive `v`, since
  `min v · |x| ≤ ⟨x, v⟩ ≤ max v · |x|`; that form is not stated here.
* The criterion compares the multitype defect with a single-type chord slope: the defect is
  monotone in `y`, so it lies between its values at `(min y) 𝟙` and `(max y) 𝟙`, and at a
  constant vector it is a chord-slope defect of the law `p_R` of `|ξ_R|`, of mean `m_R`. The
  single-type comparisons are then applied at the base `ρ` to `(ρ / m_R) p_R`, which has mean
  `ρ` but is not a law; this is why `GaltonWatson.summable_sub_chordSlope_pow_of_lt_one` and
  `GaltonWatson.summable_mul_log_of_sum_range_sub_chordSlope_le` take a nonnegative sequence with
  a mean rather than a law.
* The Harnack comparison is stated with an unspecified starting generation `N`, from the
  exponents `k` with `(M ^ k) R S > 0`, and pairwise between types.
* At finite support the offspring laws are `MonotonePolySystem.offspringMeasure`, whose generating
  function is the real evaluation of the system (`MonotonePolySystem.genFun_offspringMeasure`) and
  whose mean matrix is `𝔉′(𝟙)` (`MonotonePolySystem.hasMeanMatrix_offspringMeasure`); each statement
  of the last section that has a general counterpart is that one at these laws, with `𝔉`
  probabilistic in place of the probability measures.

## Scope

* The `L log L` criterion, the vanishing of the limit without it and the process readings
  `IsEquivalent`, `IsTheta`, `IsLittleO` are for `0 < ρ < 1`. Monotonicity, the defect product,
  the defect criterion, the vector form and the per-type rate given `c > 0` hold for every
  `ρ > 0`, but nothing is claimed here about the value of `c` when `ρ ≥ 1`.
* The per-type rate `Θ(ρ ^ n)` and the necessity of `L log L` need an irreducible mean matrix. For a
  reducible (decomposable) mean matrix, where types may survive at different rates, only the
  statements on the projection `aₙ`, the per-type upper bound, the sufficiency of `L log L` for
  `c > 0` and, at finite support and spectral radius below one, the exact order `(M ^ n 𝟙)_R` of
  each type's survival are proved.
* The vector form needs a primitive mean matrix, and this hypothesis cannot be dropped: the
  periodic two-type example at the end of this file (a finitely supported law, hence a case of the
  present setting) has irreducible `M` and strictly positive Perron vectors at `ρ = ¼`, yet
  `ρ ^ (−n) yₙ` has no limit. Limits along residue classes for periodic `M` are not treated.
* No conditional limit law of the population given survival (Yaglom's subcritical theorem), no
  value of `c` beyond its positivity, and no rate of convergence are stated. The Harnack
  starting generation is not bounded by the number of types.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), §2.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.4.
* C. R. Heathcote, E. Seneta and D. Vere-Jones, *A refinement of two theorems in the theory of
  branching processes*, Teor. Veroyatnost. i Primenen. 12 (1967) (one type).

## Tags

multitype Galton–Watson process, subcritical branching, survival probability, L log L, Perron
vector, primitive matrix, Harnack inequality
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Topology Asymptotics
open scoped Matrix ENNReal

/-! ### Chord slopes at a base other than the mean -/

namespace GaltonWatson

variable {p : ℕ → ℝ} {m ρ : ℝ}

/-- The chord slope of a multiple `a p` of a sequence is `a` times that of `p`. -/
theorem chordSlope_const_mul (a : ℝ) (p : ℕ → ℝ) (s : ℝ) :
    chordSlope (fun k ↦ a * p k) s = a * chordSlope p s := by
  simp only [chordSlope, mul_assoc, tsum_mul_left]

/-- **`L log L` makes the chord-slope defects summable along the powers of any `ρ` in `(0, 1)`**:
for `p ≥ 0` of mean `m` and `∑ k log k p k < ∞`, `∑ₙ (m − chordSlope p (ρ ^ n)) < ∞`. The base `ρ`
need not be the mean, nor `p` a law. -/
theorem summable_sub_chordSlope_pow_of_lt_one (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hlog : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j) :
    Summable fun n : ℕ ↦ m - chordSlope p (ρ ^ n) := by
  have hpow : ∀ n : ℕ, ρ ^ n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, pow_le_one₀ hρ0.le hρ1.le⟩
  rcases (hm.nonneg fun k ↦ mul_nonneg k.cast_nonneg (hp k)).eq_or_lt with h0 | hm0
  · refine summable_zero.congr fun n ↦ ?_
    have h1 := chordSlope_nonneg hp (hpow n)
    have h2 := chordSlope_le hp hm (hpow n)
    linarith
  · have ha : 0 < ρ / m := div_pos hρ0 hm0
    have hq : HasSum (fun k : ℕ ↦ (k : ℝ) * (ρ / m * p k)) ρ := by
      have h := hm.mul_left (ρ / m)
      rw [div_mul_cancel₀ ρ hm0.ne'] at h
      exact h.congr_fun fun k ↦ by ring
    have hlogq : Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * (ρ / m * p j) :=
      (hlog.mul_left (ρ / m)).congr fun j ↦ by ring
    have h := (summable_sub_chordSlope_pow (fun k ↦ mul_nonneg ha.le (hp k)) hq hρ0 hρ1
      hlogq).mul_left (m / ρ)
    refine h.congr fun n ↦ ?_
    rw [chordSlope_const_mul]
    field_simp

/-- **Bounded chord-slope defects along a geometric sequence in `(0, 1]` force `L log L`**: for `p ≥
0` of mean `m`, `0 < ρ < 1` and `0 < c ≤ 1`, if the partial sums of `m − chordSlope p (c ρ ^ j)` are
bounded, then `∑ k log k p k < ∞`. The base `ρ` need not be the mean, nor `p` a law. -/
theorem summable_mul_log_of_sum_range_sub_chordSlope_le (hp : ∀ k, 0 ≤ p k)
    (hm : HasSum (fun k : ℕ ↦ (k : ℝ) * p k) m) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {c B : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (h : ∀ n, ∑ j ∈ range n, (m - chordSlope p (c * ρ ^ j)) ≤ B) :
    Summable fun j : ℕ ↦ (j : ℝ) * Real.log j * p j := by
  have hkp : ∀ k : ℕ, 0 ≤ (k : ℝ) * p k := fun k ↦ mul_nonneg k.cast_nonneg (hp k)
  rcases (hm.nonneg hkp).eq_or_lt with h0 | hm0
  · refine summable_zero.congr fun j ↦ ?_
    have hj : (j : ℝ) * p j = 0 :=
      le_antisymm (h0 ▸ le_hasSum hm j fun i _ ↦ hkp i) (hkp j)
    rw [mul_right_comm, hj, zero_mul]
  · have ha : 0 < ρ / m := div_pos hρ0 hm0
    have hq0 : ∀ k, 0 ≤ ρ / m * p k := fun k ↦ mul_nonneg ha.le (hp k)
    have hq : HasSum (fun k : ℕ ↦ (k : ℝ) * (ρ / m * p k)) ρ := by
      have h := hm.mul_left (ρ / m)
      rw [div_mul_cancel₀ ρ hm0.ne'] at h
      exact h.congr_fun fun k ↦ by ring
    have hsq := summable_mul_log_of_sum_range_le_of_lt_one hq0 hq hρ0 hρ1 hc
      (B := ρ / m * B) fun n ↦ by
        calc ∑ j ∈ range n, ∑' k : ℕ, (if 2 ≤ (k : ℝ) * (c * ρ ^ j) then
              (k : ℝ) * (ρ / m * p k) / 2 else 0)
            ≤ ∑ j ∈ range n, (ρ - chordSlope (fun k ↦ ρ / m * p k) (c * ρ ^ j)) :=
              sum_le_sum fun j _ ↦ tsum_ite_le_sub_chordSlope hq0 hq
                ⟨by positivity, mul_le_one₀ hc1 (by positivity) (pow_le_one₀ hρ0.le hρ1.le)⟩
          _ = ρ / m * ∑ j ∈ range n, (m - chordSlope p (c * ρ ^ j)) := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [chordSlope_const_mul]
              field_simp
          _ ≤ ρ / m * B := mul_le_mul_of_nonneg_left (h n) ha.le
    refine (hsq.mul_left (m / ρ)).congr fun j ↦ ?_
    field_simp

end GaltonWatson

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
  {M : Matrix V V ℝ}

/-! ### One generation -/

theorem one_sub_iterate_genFun_mem_Icc (n : ℕ) :
    1 - (genFun μ)^[n] 0 ∈ Set.Icc (0 : V → ℝ) 1 :=
  ⟨fun S ↦ sub_nonneg.2 ((iterate_genFun_mem_Icc (Set.left_mem_Icc.2 zero_le_one) n).2 S),
    fun S ↦ sub_le_self _ ((iterate_genFun_mem_Icc (Set.left_mem_Icc.2 zero_le_one) n).1 S)⟩

omit [∀ R, IsProbabilityMeasure (μ R)] in
theorem one_sub_iterate_genFun_succ (n : ℕ) :
    1 - (genFun μ)^[n + 1] 0 = 1 - genFun μ (1 - (1 - (genFun μ)^[n] 0)) := by
  rw [sub_sub_cancel, Function.iterate_succ_apply']

/-- One generation of survival is at most the mean matrix applied to the survival vector:
`𝟙 − G^{n+1}(0) ≤ M (𝟙 − G^n(0))`. Here `M` is the mean matrix and `G` the offspring generating
function. -/
theorem one_sub_iterate_genFun_succ_le_mulVec (hM : HasMeanMatrix μ M) (n : ℕ) :
    1 - (genFun μ)^[n + 1] 0 ≤ M *ᵥ (1 - (genFun μ)^[n] 0) := by
  rw [one_sub_iterate_genFun_succ]
  exact one_sub_genFun_one_sub_le hM (one_sub_iterate_genFun_mem_Icc n)

/-- The survival vector `𝟙 − G^n(0)` is non-increasing in `n`. Here `G` is the offspring generating
function. -/
theorem antitone_one_sub_iterate_genFun : Antitone fun n ↦ 1 - (genFun μ)^[n] (0 : V → ℝ) :=
  fun _ _ h ↦ sub_le_sub_left (monotone_iterate_genFun_zero h) 1

/-- **A child of type `S` passes on its survival**: for `y` in the cube,
`ℙ(ξ_R(S) ≥ 1) · y_S ≤ 1 − G(𝟙 − y)_R`, where `ξ_R` has law `μ R` and `G` is the offspring
generating function. -/
theorem measureReal_mul_le_one_sub_genFun_one_sub {y : V → ℝ} (hy : y ∈ Set.Icc 0 1)
    (R S : V) : (μ R).real {x | 1 ≤ x S} * y S ≤ 1 - genFun μ (1 - y) R := by
  classical
  have hy' : 1 - y ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun T ↦ sub_nonneg.2 (hy.2 T), fun T ↦ sub_le_self _ (hy.1 T)⟩
  have hint := integrable_prod_pow (μ := μ) hy' R
  calc (μ R).real {x | 1 ≤ x S} * y S
      = ∫ x, {x : V → ℕ | 1 ≤ x S}.indicator (fun _ ↦ y S) x ∂μ R := by
        rw [integral_indicator_const _ (MeasurableSet.of_discrete), smul_eq_mul]
    _ ≤ ∫ x, (1 - ∏ T, (1 - y) T ^ x T) ∂μ R := by
        refine integral_mono ((integrable_const (y S)).indicator MeasurableSet.of_discrete)
          ((integrable_const 1).sub hint) fun x ↦ ?_
        by_cases hx : 1 ≤ x S
        · rw [Set.indicator_of_mem (by exact hx)]
          have h1 : ∀ T, 0 ≤ (1 - y) T := fun T ↦ hy'.1 T
          have h2 : ∀ T, (1 - y) T ≤ 1 := fun T ↦ hy'.2 T
          have : ∏ T, (1 - y) T ^ x T ≤ 1 - y S := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S)]
            calc (1 - y) S ^ x S * ∏ T ∈ Finset.univ.erase S, (1 - y) T ^ x T
                ≤ (1 - y) S ^ x S * 1 := mul_le_mul_of_nonneg_left
                  (Finset.prod_le_one (fun T _ ↦ pow_nonneg (h1 T) _)
                    fun T _ ↦ pow_le_one₀ (h1 T) (h2 T)) (pow_nonneg (h1 S) _)
              _ ≤ 1 - y S := by
                rw [mul_one]
                exact pow_le_of_le_one (h1 S) (h2 S) (by omega)
          linarith
        · rw [Set.indicator_of_notMem (by exact hx)]
          linarith [(prod_pow_mem_Icc hy' x).2]
    _ = 1 - genFun μ (1 - y) R := by
        rw [integral_sub (integrable_const 1) hint]
        simp [genFun]

omit [Fintype V] in
/-- A positive mean entry `M R S` means that a type-`R` individual has a type-`S` child with
positive probability. -/
theorem measureReal_one_le_apply_pos (hM : HasMeanMatrix μ M) {R S : V} (h : 0 < M R S) :
    0 < (μ R).real {x | 1 ≤ x S} := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
  have h0' : μ R {x | 1 ≤ x S} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0.symm
  have hae : ∀ᵐ x ∂μ R, (x S : ℝ≥0∞) = 0 := by
    refine (ae_iff.2 ?_)
    convert h0' using 2 with x
    ext x
    simp only [Nat.cast_eq_zero, Set.mem_ofPred_eq]
    omega
  have := hM.lintegral_eq R S
  rw [lintegral_congr_ae hae, lintegral_zero, eq_comm, ENNReal.ofReal_eq_zero] at this
  linarith

/-! ### The Perron projection -/

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The Perron projection of the defect `M yₙ − yₙ₊₁` is `ρ aₙ − aₙ₊₁`, where `yₙ = 𝟙 − G^n(0)` and
`aₙ = u ⬝ᵥ yₙ`. Here `G` is the offspring generating function and `u` is a left eigenvector of the
matrix `M`, `u ᵥ* M = ρ • u`. -/
theorem dotProduct_mulVec_sub_one_sub_iterate_genFun {u : V → ℝ} {ρ : ℝ}
    (hum : u ᵥ* M = ρ • u) (n : ℕ) :
    u ⬝ᵥ (M *ᵥ (1 - (genFun μ)^[n] 0) - (1 - (genFun μ)^[n + 1] 0)) =
      ρ * u ⬝ᵥ (1 - (genFun μ)^[n] 0) - u ⬝ᵥ (1 - (genFun μ)^[n + 1] 0) := by
  rw [dotProduct_sub, Matrix.dotProduct_mulVec, hum, smul_dotProduct, smul_eq_mul]

/-- One generation of the Perron projection: `aₙ₊₁ ≤ ρ aₙ` for `aₙ = u ⬝ᵥ (𝟙 − G^n(0))`, at a
nonnegative left eigenvector `u ᵥ* M = ρ • u` of the mean matrix `M`. Here `G` is the offspring
generating function. -/
theorem dotProduct_one_sub_iterate_genFun_succ_le (hM : HasMeanMatrix μ M) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = ρ • u) (n : ℕ) :
    u ⬝ᵥ (1 - (genFun μ)^[n + 1] 0) ≤ ρ * u ⬝ᵥ (1 - (genFun μ)^[n] 0) := by
  calc _ ≤ u ⬝ᵥ (M *ᵥ (1 - (genFun μ)^[n] 0)) :=
        dotProduct_le_dotProduct_of_nonneg_left (one_sub_iterate_genFun_succ_le_mulVec hM n) hu
    _ = _ := by rw [Matrix.dotProduct_mulVec, hum, smul_dotProduct, smul_eq_mul]

/-- The projection `u ⬝ᵥ (𝟙 − G^n(0))` of the survival vector on a nonnegative `u` is nonnegative.
Here `G` is the offspring generating function. -/
theorem dotProduct_one_sub_iterate_genFun_nonneg {u : V → ℝ} (hu : ∀ R, 0 ≤ u R) (n : ℕ) :
    0 ≤ u ⬝ᵥ (1 - (genFun μ)^[n] 0) :=
  dotProduct_nonneg_of_nonneg hu (one_sub_iterate_genFun_mem_Icc n).1

/-- **Monotonicity** (any `ρ > 0`): for a nonnegative left eigenvector `u ᵥ* M = ρ • u` of the mean
matrix, `u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n` is non-increasing in `n`. Here `G` is the offspring generating
function. -/
theorem antitone_dotProduct_one_sub_iterate_genFun_div_pow (hM : HasMeanMatrix μ M)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) :
    Antitone fun n ↦ u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h := dotProduct_one_sub_iterate_genFun_succ_le hM hu hum n
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := pow_pos hρ n
  nlinarith

/-- **The limit exists** (any `ρ > 0`): `u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n` converges to its infimum. Here
`G` is the offspring generating function and `u` is a nonnegative left eigenvector `u ᵥ* M = ρ • u`
of the mean matrix `M`. -/
theorem tendsto_dotProduct_one_sub_iterate_genFun_div_pow (hM : HasMeanMatrix μ M)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) :
    Tendsto (fun n ↦ u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) atTop
      (𝓝 (⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n)) :=
  tendsto_atTop_ciInf (antitone_dotProduct_one_sub_iterate_genFun_div_pow hM hu hum hρ)
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (dotProduct_one_sub_iterate_genFun_nonneg hu n) (by positivity)⟩

theorem bddBelow_dotProduct_one_sub_iterate_genFun_div_pow {u : V → ℝ} {ρ : ℝ}
    (hu : ∀ R, 0 ≤ u R) (hρ : 0 < ρ) :
    BddBelow (Set.range fun n ↦ u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) :=
  ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (dotProduct_one_sub_iterate_genFun_nonneg hu n) (by positivity)⟩

/-- The limiting constant `⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n` lies in `[0, u ⬝ᵥ 𝟙]`, for a nonnegative
`u` and `ρ > 0`. Here `G` is the offspring generating function. -/
theorem iInf_dotProduct_one_sub_iterate_genFun_div_pow_mem_Icc {u : V → ℝ} {ρ : ℝ}
    (hu : ∀ R, 0 ≤ u R) (hρ : 0 < ρ) :
    ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n ∈ Set.Icc 0 (u ⬝ᵥ 1) :=
  ⟨le_ciInf fun n ↦ div_nonneg (dotProduct_one_sub_iterate_genFun_nonneg hu n) (by positivity),
    (ciInf_le (bddBelow_dotProduct_one_sub_iterate_genFun_div_pow hu hρ) 0).trans (by simp)⟩

/-- The Perron projection is at most geometric: `aₙ ≤ (u ⬝ᵥ 𝟙) ρ ^ n`. Here `G` is the offspring
generating function, `aₙ = u ⬝ᵥ (𝟙 − G^n(0))`, `u` is a nonnegative left eigenvector
`u ᵥ* M = ρ • u` of the mean matrix `M` and `ρ > 0`. -/
theorem dotProduct_one_sub_iterate_genFun_le_mul_pow (hM : HasMeanMatrix μ M) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (1 - (genFun μ)^[n] 0) ≤ u ⬝ᵥ 1 * ρ ^ n := by
  have h := antitone_dotProduct_one_sub_iterate_genFun_div_pow hM hu hum hρ (Nat.zero_le n)
  simp only [Function.iterate_zero, id_eq, sub_zero, pow_zero, div_one] at h
  rwa [div_le_iff₀ (pow_pos hρ n)] at h

/-- One coordinate of the survival vector is controlled by the projection on a nonnegative `u`, with
`G` the offspring generating function: `u_R (𝟙 − G^n(0))_R ≤ u ⬝ᵥ (𝟙 − G^n(0))`. -/
theorem mul_one_sub_iterate_genFun_apply_le {u : V → ℝ} (hu : ∀ R, 0 ≤ u R) (n : ℕ) (R : V) :
    u R * (1 - (genFun μ)^[n] 0) R ≤ u ⬝ᵥ (1 - (genFun μ)^[n] 0) :=
  single_le_sum (f := fun S ↦ u S * (1 - (genFun μ)^[n] 0) S)
    (fun S _ ↦ mul_nonneg (hu S) ((one_sub_iterate_genFun_mem_Icc n).1 S)) (mem_univ R)

/-- **Each type survives at most geometrically**: at a strictly positive left eigenvector
`u ᵥ* M = ρ • u` of the mean matrix `M`, with `ρ > 0` and `G` the offspring generating function,
`(𝟙 − G^n(0))_R ≤ (u ⬝ᵥ 𝟙) / u_R · ρ ^ n`. -/
theorem one_sub_iterate_genFun_apply_le_mul_pow (hM : HasMeanMatrix μ M) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) (n : ℕ) (R : V) :
    (1 - (genFun μ)^[n] 0) R ≤ u ⬝ᵥ 1 / u R * ρ ^ n := by
  have ha := dotProduct_one_sub_iterate_genFun_le_mul_pow hM (fun S ↦ (hu S).le) hum hρ n
  have hR := mul_one_sub_iterate_genFun_apply_le (μ := μ) (fun S ↦ (hu S).le) n R
  rw [div_mul_eq_mul_div, le_div_iff₀ (hu R)]
  linarith

/-! ### The defect product -/

/-- **The survival vector never vanishes**: at a strictly positive left eigenvector `u ᵥ* M = ρ • u`
of the mean matrix `M` with `ρ > 0` and for the offspring generating function `G`,
`u ⬝ᵥ (𝟙 − G^n(0)) > 0` for every `n`. No irreducibility is needed: every column of `M` is nonzero,
so every type has a parent type. -/
theorem dotProduct_one_sub_iterate_genFun_pos [Nonempty V] (hM : HasMeanMatrix μ M)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) (n : ℕ) :
    0 < u ⬝ᵥ (1 - (genFun μ)^[n] 0) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, sub_zero, dotProduct_one]
    exact sum_pos (fun R _ ↦ hu R) univ_nonempty
  | succ n ih =>
    set y := 1 - (genFun μ)^[n] (0 : V → ℝ) with hy
    obtain ⟨S, -, hS⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ ↦ (0 : ℝ))
      (g := fun S ↦ u S * y S) (by simpa [dotProduct] using ih)
    have hyS : 0 < y S := pos_of_mul_pos_right hS (hu S).le
    have hcol : 0 < (u ᵥ* M) S := by
      rw [hum, Pi.smul_apply, smul_eq_mul]; exact mul_pos hρ (hu S)
    obtain ⟨R, -, hR⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ ↦ (0 : ℝ))
      (g := fun R ↦ u R * M R S) (by simpa [Matrix.vecMul, dotProduct] using hcol)
    have hMRS : 0 < M R S := pos_of_mul_pos_right hR (hu R).le
    have h1 := measureReal_mul_le_one_sub_genFun_one_sub (μ := μ)
      (one_sub_iterate_genFun_mem_Icc (μ := μ) n) R S
    have e : (1 - (genFun μ)^[n + 1] 0) R = 1 - genFun μ (1 - y) R := by
      rw [one_sub_iterate_genFun_succ]; rfl
    rw [← e] at h1
    have h2 := mul_one_sub_iterate_genFun_apply_le (μ := μ) (fun S ↦ (hu S).le) (n + 1) R
    have h3 := mul_pos (measureReal_one_le_apply_pos hM hMRS) hyS
    have h4 := mul_pos (hu R) (h3.trans_le h1)
    linarith

/-- **The defect product.** At a strictly positive left eigenvector `u ᵥ* M = ρ • u` of the mean
matrix `M`, `ρ > 0`, `G` the offspring generating function, with `yₙ = 𝟙 − G^n(0)` and
`aₙ = u ⬝ᵥ yₙ`, the normalised projection is `aₙ / ρ ^ n = a₀ ∏_{j < n} (1 − δⱼ)` with the defect
`δⱼ = u ⬝ᵥ (M yⱼ − yⱼ₊₁) / (ρ aⱼ)`. -/
theorem dotProduct_one_sub_iterate_genFun_div_pow_eq_mul_prod [Nonempty V]
    (hM : HasMeanMatrix μ M) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n = u ⬝ᵥ 1 * ∏ j ∈ range n,
      (1 - u ⬝ᵥ (M *ᵥ (1 - (genFun μ)^[j] 0) - (1 - (genFun μ)^[j + 1] 0)) /
        (ρ * u ⬝ᵥ (1 - (genFun μ)^[j] 0))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, dotProduct_mulVec_sub_one_sub_iterate_genFun hum n]
    have ha := dotProduct_one_sub_iterate_genFun_pos hM hu hum hρ n
    field_simp
    ring

/-- The defect `δₙ = u ⬝ᵥ (M yₙ − yₙ₊₁) / (ρ aₙ)` lies in `[0, 1)`. Here `G` is the offspring
generating function, `yₙ = 𝟙 − G^n(0)`, `aₙ = u ⬝ᵥ yₙ`, and `u` is a strictly positive left
eigenvector `u ᵥ* M = ρ • u` of the mean matrix `M` with `ρ > 0`. -/
theorem dotProduct_mulVec_sub_one_sub_iterate_genFun_div_mem_Ico [Nonempty V]
    (hM : HasMeanMatrix μ M) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (M *ᵥ (1 - (genFun μ)^[n] 0) - (1 - (genFun μ)^[n + 1] 0)) /
      (ρ * u ⬝ᵥ (1 - (genFun μ)^[n] 0)) ∈ Set.Ico 0 1 := by
  rw [dotProduct_mulVec_sub_one_sub_iterate_genFun hum n]
  have ha := dotProduct_one_sub_iterate_genFun_pos hM hu hum hρ n
  have ha' := dotProduct_one_sub_iterate_genFun_pos hM hu hum hρ (n + 1)
  have hle := dotProduct_one_sub_iterate_genFun_succ_le hM (fun R ↦ (hu R).le) hum n
  have hpos := mul_pos hρ ha
  exact ⟨div_nonneg (by linarith) hpos.le, (div_lt_one hpos).2 (by linarith)⟩

/-- **The positivity criterion.** At a strictly positive left eigenvector `u ᵥ* M = ρ • u` of the
mean matrix `M`, `ρ > 0`, the limit `lim aₙ / ρ ^ n` is positive if and only if the defects
`δₙ = u ⬝ᵥ (M yₙ − yₙ₊₁) / (ρ aₙ)` have a finite sum. Here `G` is the offspring generating function,
`yₙ = 𝟙 − G^n(0)` and `aₙ = u ⬝ᵥ yₙ`. -/
theorem iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff [Nonempty V]
    (hM : HasMeanMatrix μ M) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) :
    0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n ↔ Summable fun n ↦
      u ⬝ᵥ (M *ᵥ (1 - (genFun μ)^[n] 0) - (1 - (genFun μ)^[n + 1] 0)) /
        (ρ * u ⬝ᵥ (1 - (genFun μ)^[n] 0)) := by
  have h0 : 0 < u ⬝ᵥ 1 := by
    rw [dotProduct_one]; exact sum_pos (fun R _ ↦ hu R) univ_nonempty
  have hδ := dotProduct_mulVec_sub_one_sub_iterate_genFun_div_mem_Ico hM hu hum hρ
  simp only [dotProduct_one_sub_iterate_genFun_div_pow_eq_mul_prod hM hu hum hρ]
  rw [← Real.mul_iInf_of_nonneg h0.le, mul_pos_iff_of_pos_left h0]
  exact Real.iInf_prod_range_one_sub_pos_iff (fun j ↦ (hδ j).1) fun j ↦ (hδ j).2

/-- **The Perron projection decays like `c ρ ^ n` when the limit is positive**: for the offspring
generating function `G`, a nonnegative left eigenvector `u ᵥ* M = ρ • u` of the mean matrix `M`,
`ρ > 0`, and a positive limit `c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`, `u ⬝ᵥ (𝟙 − G^n(0)) ~ c ρ ^ n`.
-/
theorem isEquivalent_dotProduct_one_sub_iterate_genFun (hM : HasMeanMatrix μ M) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ)
    (hc : 0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) :
    (fun n ↦ u ⬝ᵥ (1 - (genFun μ)^[n] 0)) ~[atTop]
      fun n ↦ (⨅ k, u ⬝ᵥ (1 - (genFun μ)^[k] 0) / ρ ^ k) * ρ ^ n := by
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM hu hum hρ).div_const
    (⨅ k, u ⬝ᵥ (1 - (genFun μ)^[k] 0) / ρ ^ k)
  rw [div_self hc.ne'] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.div_apply]
  rw [mul_comm, div_div]

/-! ### Comparison between types -/

/-- **Survival propagates along positive paths of the mean matrix**: if `(M ^ k) R S > 0`, there is
`ε > 0` with `ε (𝟙 − G^n(0))_S ≤ (𝟙 − G^{n+k}(0))_R` for every `n`. Here `M` is the mean matrix and
`G` the offspring generating function. -/
theorem exists_pos_mul_one_sub_iterate_genFun_le_of_pow_pos [DecidableEq V]
    (hM : HasMeanMatrix μ M) {k : ℕ} : ∀ {R S : V}, 0 < (M ^ k) R S →
      ∃ ε > 0, ∀ n, ε * (1 - (genFun μ)^[n] 0) S ≤ (1 - (genFun μ)^[n + k] 0) R := by
  induction k with
  | zero =>
    intro R S h
    have : R = S := by
      by_contra hRS
      simp [Matrix.one_apply_ne hRS] at h
    subst this
    exact ⟨1, one_pos, fun n ↦ by simp⟩
  | succ k ih =>
    intro R S h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨T, -, hT⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ ↦ (0 : ℝ))
      (g := fun T ↦ M R T * (M ^ k) T S) (by simpa using h)
    have hRT : 0 < M R T := pos_of_mul_pos_left hT (Matrix.pow_apply_nonneg hM.nonneg k T S)
    have hTS : 0 < (M ^ k) T S := pos_of_mul_pos_right hT (hM.nonneg R T)
    obtain ⟨ε, hε, hle⟩ := ih hTS
    refine ⟨(μ R).real {x | 1 ≤ x T} * ε, mul_pos (measureReal_one_le_apply_pos hM hRT) hε,
      fun n ↦ ?_⟩
    have h1 := measureReal_mul_le_one_sub_genFun_one_sub (μ := μ)
      (one_sub_iterate_genFun_mem_Icc (μ := μ) (n + k)) R T
    have e : (1 - (genFun μ)^[n + (k + 1)] 0) R =
        1 - genFun μ (1 - (1 - (genFun μ)^[n + k] 0)) R := by
      rw [← add_assoc, one_sub_iterate_genFun_succ]; rfl
    rw [e, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hle n) measureReal_nonneg).trans h1

/-- **The Harnack comparison.** For an irreducible mean matrix there are `η > 0` and `N` such that,
from generation `N` on, the survival probabilities of any two types are comparable:
`η (𝟙 − G^n(0))_S ≤ (𝟙 − G^n(0))_R` for all `R`, `S`. Here `G` is the offspring generating function.
-/
theorem exists_pos_mul_one_sub_iterate_genFun_apply_le (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) :
    ∃ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ R S,
      η * (1 - (genFun μ)^[n] 0) S ≤ (1 - (genFun μ)^[n] 0) R := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, 0, fun n _ R ↦ isEmptyElim R⟩
  choose k hk0 hk using (Matrix.isIrreducible_iff_exists_pow_pos hM.nonneg).1 hirr
  choose ε hε hle using fun p : V × V ↦
    exists_pos_mul_one_sub_iterate_genFun_le_of_pow_pos (μ := μ) hM (hk p.1 p.2)
  obtain ⟨p, hp⟩ := Finite.exists_min ε
  refine ⟨ε p, hε p, univ.sup fun p : V × V ↦ k p.1 p.2, fun n hn R S ↦ ?_⟩
  have hkn : k R S ≤ n :=
    (le_sup (f := fun p : V × V ↦ k p.1 p.2) (mem_univ (R, S))).trans hn
  have h := hle (R, S) (n - k R S)
  simp only [Nat.sub_add_cancel hkn] at h
  calc ε p * (1 - (genFun μ)^[n] 0) S
      ≤ ε (R, S) * (1 - (genFun μ)^[n - k R S] 0) S :=
        mul_le_mul (hp (R, S)) (antitone_one_sub_iterate_genFun (Nat.sub_le n _) S)
          ((one_sub_iterate_genFun_mem_Icc n).1 S) (hε _).le
    _ ≤ _ := h

/-- **Each type survives at rate `Θ(ρ ^ n)` when the limit is positive**: for an irreducible mean
matrix, a strictly positive left eigenvector `u ᵥ* M = ρ • u`, `ρ > 0`, and a positive limit
`c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`, the survival probability `(𝟙 − G^n(0))_R` of every type `R` is
bounded above and below by multiples of `ρ ^ n`. Here `G` is the offspring generating function. -/
theorem isTheta_one_sub_iterate_genFun_apply (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ)
    (hc : 0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) (R : V) :
    (fun n ↦ (1 - (genFun μ)^[n] 0) R) =Θ[atTop] fun n ↦ ρ ^ n := by
  have hy0 : ∀ n S, 0 ≤ (1 - (genFun μ)^[n] 0) S := fun n S ↦
    (one_sub_iterate_genFun_mem_Icc n).1 S
  refine ⟨IsBigO.of_bound (u ⬝ᵥ 1 / u R) (Eventually.of_forall fun n ↦ ?_), ?_⟩
  · rw [Real.norm_of_nonneg (hy0 n R), Real.norm_of_nonneg (pow_pos hρ n).le]
    exact one_sub_iterate_genFun_apply_le_mul_pow hM hu hum hρ n R
  obtain ⟨η, hη, N, hN⟩ := exists_pos_mul_one_sub_iterate_genFun_apply_le hM hirr
  set c := ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n
  refine IsBigO.of_bound (u ⬝ᵥ 1 / (η * c)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (hy0 n R), Real.norm_of_nonneg (pow_pos hρ n).le]
  have hca : c * ρ ^ n ≤ u ⬝ᵥ (1 - (genFun μ)^[n] 0) :=
    (le_div_iff₀ (pow_pos hρ n)).1
      (ciInf_le (bddBelow_dotProduct_one_sub_iterate_genFun_div_pow (fun S ↦ (hu S).le) hρ) n)
  have hau : η * u ⬝ᵥ (1 - (genFun μ)^[n] 0) ≤ u ⬝ᵥ 1 * (1 - (genFun μ)^[n] 0) R := by
    rw [dotProduct_one, dotProduct, mul_sum, sum_mul]
    exact sum_le_sum fun S _ ↦ by nlinarith [hN n hn R S, hu S]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hη hc)]
  nlinarith

/-! ### The vector form -/

/-- **The vector form of the subcritical survival law** (Joffe–Spitzer): for a primitive mean matrix
`M`, strictly positive `u ᵥ* M = ρ • u` and `v` with `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`, and any
`ρ > 0`, the normalised survival vector converges: `ρ ^ (−n) (𝟙 − G^n(0)) → c v` with
`c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`. Here `G` is the offspring generating function. -/
theorem tendsto_inv_pow_smul_one_sub_iterate_genFun [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hprim : M.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) :
    Tendsto (fun n ↦ (ρ ^ n)⁻¹ • (1 - (genFun μ)^[n] 0)) atTop
      (𝓝 ((⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) • v)) := by
  rw [tendsto_pi_nhds]
  intro R
  have : Nonempty V := ⟨R⟩
  have hblim := tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM (fun S ↦ (hu S).le) hum hρ
  set y : ℕ → V → ℝ := fun n ↦ 1 - (genFun μ)^[n] 0 with hydef
  set b : ℕ → ℝ := fun n ↦ u ⬝ᵥ y n / ρ ^ n with hbdef
  set c := ⨅ n, b n with hcdef
  set q : ℕ → V → ℝ := fun i ↦ M *ᵥ y i - y (i + 1) with hqdef
  have hq0 : ∀ i S, 0 ≤ q i S := fun i S ↦
    sub_nonneg.2 (one_sub_iterate_genFun_succ_le_mulVec hM i S)
  -- the representation `yₙ = Mⁿ y₀ − Σ_{i<n} M^{n−1−i} qᵢ`
  have hrep : ∀ n, y n = M ^ n *ᵥ y 0 - ∑ i ∈ range n, M ^ (n - 1 - i) *ᵥ q i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : y (n + 1) = M *ᵥ y n - q n := by simp only [hqdef, sub_sub_cancel]
      have hs : ∑ i ∈ range n, M *ᵥ (M ^ (n - 1 - i) *ᵥ q i) =
          ∑ i ∈ range n, M ^ (n + 1 - 1 - i) *ᵥ q i := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [Matrix.mulVec_mulVec, ← pow_succ']
        have := mem_range.1 hi
        congr 2
        omega
      rw [hstep, ih, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, hs,
        sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, Matrix.one_mulVec, sub_sub]
  -- the Perron projection of the defects telescopes
  have hbq : ∀ i, u ⬝ᵥ q i / ρ ^ (i + 1) = b i - b (i + 1) := fun i ↦ by
    have h : u ⬝ᵥ q i = ρ * u ⬝ᵥ y i - u ⬝ᵥ y (i + 1) :=
      dotProduct_mulVec_sub_one_sub_iterate_genFun hum i
    rw [h]
    simp only [hbdef]
    field_simp
    ring
  have hbq0 : ∀ i, 0 ≤ u ⬝ᵥ q i / ρ ^ (i + 1) := fun i ↦
    div_nonneg (dotProduct_nonneg_of_nonneg (fun S ↦ (hu S).le) (hq0 i)) (by positivity)
  have hsum : HasSum (fun i ↦ u ⬝ᵥ q i / ρ ^ (i + 1)) (b 0 - c) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hbq0]
    simp only [hbq, sum_range_sub']
    exact tendsto_const_nhds.sub hblim
  have hrS : ∀ S, Summable fun i ↦ q i S / ρ ^ (i + 1) := fun S ↦ by
    refine (hsum.summable.div_const (u S)).of_nonneg_of_le
      (fun i ↦ div_nonneg (hq0 i S) (by positivity)) fun i ↦ ?_
    rw [le_div_iff₀ (hu S), div_mul_eq_mul_div, mul_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact single_le_sum (f := fun T ↦ u T * q i T)
      (fun T _ ↦ mul_nonneg (hu T).le (hq0 i T)) (mem_univ S)
  -- the normalised powers of a primitive matrix
  have hP : ∀ S, Tendsto (fun k ↦ (M ^ k) R S / ρ ^ k) atTop (𝓝 (v R * u S)) := by
    have hlA : ∀ j, (u ᵥ* M) j = ρ * u j := fun j ↦ by rw [hum, Pi.smul_apply, smul_eq_mul]
    have hAz : ∀ i, (M *ᵥ v) i = ρ * v i := fun i ↦ by rw [hvm, Pi.smul_apply, smul_eq_mul]
    obtain ⟨k, -, hk⟩ := hprim.exists_pos_pow
    exact Matrix.tendsto_pow_apply_div_pow hρ hvm hum huv
      (Matrix.spectralRadius_offPerron_lt hprim.nonneg hk hu hv hρ hlA hAz huv) R
  have hcoord : ∀ n, ((ρ ^ n)⁻¹ • y n) R = ∑ S, (M ^ n) R S / ρ ^ n * y 0 S -
      ∑ S, ∑ i ∈ range n, (M ^ (n - 1 - i)) R S / ρ ^ (n - 1 - i) * (q i S / ρ ^ (i + 1)) := by
    intro n
    rw [Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hrep n]
    rw [Pi.sub_apply, mul_sub, Finset.sum_apply, mul_sum, sum_comm (s := univ)]
    congr 1
    · rw [Matrix.mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun S _ ↦ by ring
    · refine sum_congr rfl fun i hi ↦ ?_
      have hi' : ρ ^ n = ρ ^ (n - 1 - i) * ρ ^ (i + 1) := by
        rw [← pow_add]; congr 1; have := mem_range.1 hi; omega
      rw [Matrix.mulVec, dotProduct, mul_sum, hi']
      refine sum_congr rfl fun S _ ↦ ?_
      field_simp
  have hlim1 : Tendsto (fun n ↦ ∑ S, (M ^ n) R S / ρ ^ n * y 0 S) atTop
      (𝓝 (∑ S, v R * u S * y 0 S)) :=
    tendsto_finsetSum _ fun S _ ↦ (hP S).mul_const _
  have hlim2 : Tendsto (fun n ↦ ∑ S, ∑ i ∈ range n,
      (M ^ (n - 1 - i)) R S / ρ ^ (n - 1 - i) * (q i S / ρ ^ (i + 1))) atTop
      (𝓝 (∑ S, v R * u S * ∑' i, q i S / ρ ^ (i + 1))) :=
    tendsto_finsetSum _ fun S _ ↦ tendsto_sum_range_mul_of_tendsto_of_summable
      (K := fun k ↦ (M ^ k) R S / ρ ^ k) (r := fun i ↦ q i S / ρ ^ (i + 1)) (hP S) (hrS S)
  have hval : ∑ S, v R * u S * y 0 S - ∑ S, v R * u S * ∑' i, q i S / ρ ^ (i + 1) =
      (c • v) R := by
    have h0 : ∑ S, u S * y 0 S = b 0 := by simp [hbdef, dotProduct]
    have h1 : ∑ S, u S * ∑' i, q i S / ρ ^ (i + 1) = b 0 - c := by
      rw [← hsum.tsum_eq]
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun S _ ↦ (hrS S).mul_left (u S))]
      refine tsum_congr fun i ↦ ?_
      rw [dotProduct, sum_div]
      exact sum_congr rfl fun S _ ↦ by ring
    simp_rw [mul_assoc, ← mul_sum]
    rw [h0, h1, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hval]
  exact (hlim1.sub hlim2).congr fun n ↦ (hcoord n).symm

/-- **Each type survives like `c v_R ρ ^ n`** (Joffe–Spitzer): for a primitive mean matrix, strictly
positive `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`, `ρ > 0` and a positive limit
`c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`, `(𝟙 − G^n(0))_R ~ c v_R ρ ^ n`. Here `G` is the offspring
generating function. -/
theorem isEquivalent_one_sub_iterate_genFun_apply [DecidableEq V] (hM : HasMeanMatrix μ M)
    (hprim : M.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ)
    (hc : 0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) (R : V) :
    (fun n ↦ (1 - (genFun μ)^[n] 0) R) ~[atTop]
      fun n ↦ (⨅ k, u ⬝ᵥ (1 - (genFun μ)^[k] 0) / ρ ^ k) * v R * ρ ^ n := by
  have hcv := mul_pos hc (hv R)
  refine isEquivalent_of_tendsto_one ?_
  have h := (tendsto_pi_nhds.1 (tendsto_inv_pow_smul_one_sub_iterate_genFun hM hprim hu hv hum
    hvm huv hρ) R).div_const ((⨅ k, u ⬝ᵥ (1 - (genFun μ)^[k] 0) / ρ ^ k) * v R)
  rw [Pi.smul_apply, smul_eq_mul, div_self hcv.ne'] at h
  refine h.congr fun n ↦ ?_
  simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-! ### The defect and the total number of children -/

/-- **The mean number of children**: the total number `|ξ_R| = ∑_S ξ_R(S)` of children of a type-`R`
individual has mean `∑_S M R S`. Here `M` is the mean matrix. -/
theorem hasSum_mul_measureReal_sum_eq (hM : HasMeanMatrix μ M) (R : V) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (μ R).real {x | ∑ S, x S = k}) (∑ S, M R S) := by
  set f : (V → ℕ) → ℕ := fun x ↦ ∑ S, x S with hf
  have hfm : Measurable f := Measurable.of_discrete
  have hl : ∑' k : ℕ, (k : ℝ≥0∞) * μ R {x | f x = k} = ENNReal.ofReal (∑ S, M R S) := by
    calc ∑' k : ℕ, (k : ℝ≥0∞) * μ R {x | f x = k}
        = ∫⁻ k, (k : ℝ≥0∞) ∂(μ R).map f := by
          rw [lintegral_countable']
          refine tsum_congr fun k ↦ ?_
          rw [Measure.map_apply hfm (measurableSet_singleton k)]
          rfl
      _ = ∫⁻ x, (f x : ℝ≥0∞) ∂μ R := lintegral_map Measurable.of_discrete hfm
      _ = ∑ S, ∫⁻ x, (x S : ℝ≥0∞) ∂μ R := by
          simp only [hf, Nat.cast_sum]
          exact lintegral_finsetSum _ fun S _ ↦ Measurable.of_discrete
      _ = ∑ S, ENNReal.ofReal (M R S) := sum_congr rfl fun S _ ↦ hM.lintegral_eq R S
      _ = ENNReal.ofReal (∑ S, M R S) :=
          (ENNReal.ofReal_sum_of_nonneg fun S _ ↦ hM.nonneg R S).symm
  have hne : ∑' k : ℕ, (k : ℝ≥0∞) * μ R {x | f x = k} ≠ ∞ := hl ▸ ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq fun k ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _), hl,
    ENNReal.toReal_ofReal (sum_nonneg fun S _ ↦ hM.nonneg R S)] at h
  refine h.congr_fun fun k ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]

/-- **The defect at a constant vector is a chord-slope defect**: for `s ∈ [0, 1]`,
`(M (s 𝟙))_R − (1 − G(𝟙 − s 𝟙))_R = s (m_R − chordSlope p_R s)`, where `p_R k = ℙ(|ξ_R| = k)` is the
law of the total number of children of a type-`R` individual and `m_R = ∑_S M R S` its mean. Here
`M` is the mean matrix and `G` the offspring generating function. -/
theorem mulVec_const_sub_one_sub_genFun_one_sub_const (hM : HasMeanMatrix μ M) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (R : V) :
    (M *ᵥ fun _ ↦ s) R - (1 - genFun μ (1 - fun _ ↦ s) R) =
      s * (∑ S, M R S - GaltonWatson.chordSlope (fun k ↦ (μ R).real {x | ∑ S, x S = k}) s) := by
  set f : (V → ℕ) → ℕ := fun x ↦ ∑ S, x S with hf
  have hfm : Measurable f := Measurable.of_discrete
  set p : ℕ → ℝ := fun k ↦ (μ R).real {x | ∑ S, x S = k} with hpdef
  have hp : ∀ k, 0 ≤ p k := fun k ↦ measureReal_nonneg
  have : IsProbabilityMeasure ((μ R).map f) := Measure.isProbabilityMeasure_map hfm.aemeasurable
  have hν : ∀ k, ((μ R).map f).real {k} = p k := fun k ↦ by
    rw [measureReal_def, Measure.map_apply hfm (measurableSet_singleton k)]
    rfl
  have hp1 : HasSum p 1 := GaltonWatson.hasSum_of_measureReal_singleton_eq hν
  have hm := hasSum_mul_measureReal_sum_eq hM R
  have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := Set.Icc.mem_iff_one_sub_mem.1 hs
  have hG : genFun μ (1 - fun _ ↦ s) R = GaltonWatson.genFun p (1 - s) := by
    have hint : Integrable (fun k : ℕ ↦ (1 - s) ^ k) ((μ R).map f) :=
      Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
        (ae_of_all _ fun k ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg h1s.1 k)]
          exact pow_le_one₀ h1s.1 h1s.2)
    calc genFun μ (1 - fun _ ↦ s) R = ∫ x, (1 - s) ^ f x ∂μ R := by
          simp only [genFun, Pi.sub_apply, Pi.one_apply, hf, prod_pow_eq_pow_sum]
      _ = ∫ k, (1 - s) ^ k ∂(μ R).map f :=
          (integral_map hfm.aemeasurable hint.aestronglyMeasurable).symm
      _ = GaltonWatson.genFun p (1 - s) := by
          rw [integral_countable hint, GaltonWatson.genFun]
          exact tsum_congr fun k ↦ by rw [hν, smul_eq_mul]
  have hK := GaltonWatson.one_sub_genFun_one_sub_eq hp hp1 hm hs
  have hMs : (M *ᵥ fun _ ↦ s) R = (∑ S, M R S) * s := by
    simp only [Matrix.mulVec, dotProduct, sum_mul]
  rw [hG, hMs, hK]
  ring

/-- **The defect is monotone**: for `y ≤ z` in the cube `[0, 1]^V`,
`(M y)_R − (1 − G(𝟙 − y))_R ≤ (M z)_R − (1 − G(𝟙 − z))_R`. Here `M` is the mean matrix and `G` the
offspring generating function. -/
theorem mulVec_sub_one_sub_genFun_one_sub_le (hM : HasMeanMatrix μ M) {y z : V → ℝ}
    (hy : y ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (hyz : y ≤ z) (R : V) :
    (M *ᵥ y) R - (1 - genFun μ (1 - y) R) ≤ (M *ᵥ z) R - (1 - genFun μ (1 - z) R) := by
  have hy' : 1 - y ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun T ↦ sub_nonneg.2 (hy.2 T), fun T ↦ sub_le_self _ (hy.1 T)⟩
  have hz' : 1 - z ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun T ↦ sub_nonneg.2 (hz.2 T), fun T ↦ sub_le_self _ (hz.1 T)⟩
  have hint : Integrable (fun x : V → ℕ ↦ ∑ S, (x S : ℝ) * (z S - y S)) (μ R) :=
    integrable_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _
  have key : genFun μ (1 - y) R - genFun μ (1 - z) R ≤ (M *ᵥ (z - y)) R := by
    calc genFun μ (1 - y) R - genFun μ (1 - z) R
        = ∫ x, (∏ S, (1 - y) S ^ x S - ∏ S, (1 - z) S ^ x S) ∂μ R := by
          rw [integral_sub (integrable_prod_pow hy' R) (integrable_prod_pow hz' R)]
          rfl
      _ ≤ ∫ x, ∑ S, (x S : ℝ) * (z S - y S) ∂μ R := by
          refine integral_mono ((integrable_prod_pow hy' R).sub (integrable_prod_pow hz' R))
            hint fun x ↦ ?_
          have h := Finset.prod_pow_sub_prod_pow_le (a := 1 - y) (b := 1 - z)
            (fun S ↦ hz'.1 S) (fun S ↦ sub_le_sub_left (hyz S) 1) (fun S ↦ hy'.2 S) x
          refine h.trans_eq (sum_congr rfl fun S _ ↦ ?_)
          simp only [Pi.sub_apply, Pi.one_apply]
          ring
      _ = (M *ᵥ (z - y)) R := by
          rw [integral_finsetSum _ fun S _ ↦ (hM.integrable_natCast R S).mul_const _]
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
          refine sum_congr rfl fun S _ ↦ ?_
          rw [integral_mul_const, hM.integral_eq]
  rw [Matrix.mulVec_sub, Pi.sub_apply] at key
  linarith

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The defect along the iteration is the one-generation loss: `M yₙ − yₙ₊₁` at `R` is
`(M yₙ)_R − (1 − G(𝟙 − yₙ))_R`. Here `M` is any matrix, `G` the offspring generating function and
`yₙ = 𝟙 − G^n(0)`. -/
theorem mulVec_sub_one_sub_iterate_genFun_apply (n : ℕ) (R : V) :
    (M *ᵥ (1 - (genFun μ)^[n] 0) - (1 - (genFun μ)^[n + 1] 0)) R =
      (M *ᵥ (1 - (genFun μ)^[n] 0)) R - (1 - genFun μ (1 - (1 - (genFun μ)^[n] 0)) R) := by
  rw [one_sub_iterate_genFun_succ]
  rfl

/-! ### The `L log L` criterion -/

/-- **`L log L` gives a positive limit** (Joffe–Spitzer; Heathcote–Seneta–Vere-Jones for one type):
for a strictly positive left eigenvector `u ᵥ* M = ρ • u` of the mean matrix `M` with `0 < ρ < 1`
and the offspring generating function `G`, if the total number of children of every type satisfies
`∑ k log k ℙ(|ξ_R| = k) < ∞`, then `lim_n u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n > 0`. No irreducibility is
assumed. -/
theorem iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos [Nonempty V]
    (hM : HasMeanMatrix μ M) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hlog : ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k}) :
    0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n := by
  rw [iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff hM hu hum hρ]
  set y : ℕ → V → ℝ := fun n ↦ 1 - (genFun μ)^[n] 0 with hydef
  set p : V → ℕ → ℝ := fun R k ↦ (μ R).real {x | ∑ S, x S = k} with hpdef
  have hp : ∀ R k, 0 ≤ p R k := fun R k ↦ measureReal_nonneg
  have hpm := hasSum_mul_measureReal_sum_eq hM
  have hδ := dotProduct_mulVec_sub_one_sub_iterate_genFun_div_mem_Ico hM hu hum hρ
  have ha := dotProduct_one_sub_iterate_genFun_pos hM hu hum hρ
  obtain ⟨R₀, hR₀⟩ := Finite.exists_min u
  have hu₀ := hu R₀
  set t : ℕ → ℝ := fun n ↦ min (u ⬝ᵥ y n / u R₀) 1 with htdef
  have ht : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨le_min (div_nonneg (ha n).le hu₀.le) zero_le_one, min_le_right _ _⟩
  have hta : ∀ n, t n ≤ u ⬝ᵥ y n / u R₀ := fun n ↦ min_le_left _ _
  have hyt : ∀ n, y n ≤ fun _ ↦ t n := fun n S ↦ by
    refine le_min ?_ ((one_sub_iterate_genFun_mem_Icc n).2 S)
    rw [le_div_iff₀ hu₀]
    have h1 := mul_one_sub_iterate_genFun_apply_le (μ := μ) (fun S ↦ (hu S).le) n S
    have h2 := mul_le_mul_of_nonneg_left (hR₀ S)
      ((one_sub_iterate_genFun_mem_Icc (μ := μ) n).1 S)
    simp only [hydef] at h1 ⊢
    linarith
  -- the defect is bounded by a chord-slope defect at `t n`
  have hD : ∀ n R, (M *ᵥ y n - y (n + 1)) R ≤
      t n * (∑ S, M R S - GaltonWatson.chordSlope (p R) (t n)) := fun n R ↦ by
    have h1 := mulVec_sub_one_sub_genFun_one_sub_le hM (one_sub_iterate_genFun_mem_Icc n)
      ⟨fun _ ↦ (ht n).1, fun _ ↦ (ht n).2⟩ (hyt n) R
    rw [mulVec_const_sub_one_sub_genFun_one_sub_const hM (ht n) R] at h1
    rw [hydef, mulVec_sub_one_sub_iterate_genFun_apply]
    exact h1
  have hK0 : ∀ R n, 0 ≤ ∑ S, M R S - GaltonWatson.chordSlope (p R) (t n) := fun R n ↦
    sub_nonneg.2 (GaltonWatson.chordSlope_le (hp R) (hpm R) (ht n))
  -- each chord-slope defect along `t n` is summable
  have hsR : ∀ R, Summable fun n ↦ ∑ S, M R S - GaltonWatson.chordSlope (p R) (t n) := by
    intro R
    have hC : 0 < u ⬝ᵥ 1 / u R₀ := div_pos (by
      rw [dotProduct_one]; exact sum_pos (fun R _ ↦ hu R) univ_nonempty) hu₀
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) hρ1
    have htk : ∀ n, t (n + k) ≤ ρ ^ n := fun n ↦ by
      have h1 := dotProduct_one_sub_iterate_genFun_le_mul_pow hM (fun S ↦ (hu S).le) hum hρ
        (n + k)
      have h2 : u ⬝ᵥ 1 / u R₀ * ρ ^ k ≤ 1 := by
        have := mul_lt_mul_of_pos_left hk hC
        rw [mul_inv_cancel₀ hC.ne'] at this
        exact this.le
      calc t (n + k) ≤ u ⬝ᵥ y (n + k) / u R₀ := hta _
        _ ≤ u ⬝ᵥ 1 * ρ ^ (n + k) / u R₀ := div_le_div_of_nonneg_right h1 hu₀.le
        _ = u ⬝ᵥ 1 / u R₀ * ρ ^ k * ρ ^ n := by rw [pow_add]; ring
        _ ≤ 1 * ρ ^ n := mul_le_mul_of_nonneg_right h2 (pow_pos hρ n).le
        _ = ρ ^ n := one_mul _
    refine (summable_nat_add_iff k).1 ?_
    refine (GaltonWatson.summable_sub_chordSlope_pow_of_lt_one (hp R) (hpm R) hρ hρ1
      (hlog R)).of_nonneg_of_le (fun n ↦ hK0 R (n + k)) fun n ↦ ?_
    exact sub_le_sub_left (GaltonWatson.chordSlope_antitoneOn (hp R) (hpm R) (ht _)
      ⟨(pow_pos hρ n).le, pow_le_one₀ hρ.le hρ1.le⟩ (htk n)) _
  refine Summable.of_nonneg_of_le (fun n ↦ (hδ n).1) (fun n ↦ ?_)
    (summable_sum (s := univ) fun R _ ↦ (hsR R).mul_left (u R / (ρ * u R₀)))
  rw [div_le_iff₀ (mul_pos hρ (ha n))]
  calc u ⬝ᵥ (M *ᵥ y n - y (n + 1))
      ≤ ∑ R, u R * (t n * (∑ S, M R S - GaltonWatson.chordSlope (p R) (t n))) :=
        sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left (hD n R) (hu R).le
    _ ≤ ∑ R, u R * (u ⬝ᵥ y n / u R₀ *
          (∑ S, M R S - GaltonWatson.chordSlope (p R) (t n))) :=
        sum_le_sum fun R _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hta n) (hK0 R n)) (hu R).le
    _ = (∑ R, u R / (ρ * u R₀) * (∑ S, M R S - GaltonWatson.chordSlope (p R) (t n))) *
          (ρ * u ⬝ᵥ y n) := by
        rw [sum_mul]
        refine sum_congr rfl fun R _ ↦ ?_
        field_simp

/-- **A positive limit forces `L log L`** (Joffe–Spitzer): for an irreducible mean matrix, a
strictly positive left eigenvector `u ᵥ* M = ρ • u` with `0 < ρ < 1`, if
`lim_n u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n > 0`, then the total number of children of every type `R` satisfies
`∑ k log k ℙ(|ξ_R| = k) < ∞`. Here `G` is the offspring generating function and `|ξ_R|` that number.
-/
theorem summable_mul_log_of_iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) (R : V) :
    Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} := by
  have : Nonempty V := ⟨R⟩
  set y : ℕ → V → ℝ := fun n ↦ 1 - (genFun μ)^[n] 0 with hydef
  set p : ℕ → ℝ := fun k ↦ (μ R).real {x | ∑ S, x S = k} with hpdef
  have hp : ∀ k, 0 ≤ p k := fun k ↦ measureReal_nonneg
  have hpm := hasSum_mul_measureReal_sum_eq hM R
  set δ : ℕ → ℝ := fun n ↦ u ⬝ᵥ (M *ᵥ y n - y (n + 1)) / (ρ * u ⬝ᵥ y n) with hδdef
  have hδs : Summable δ :=
    (iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff hM hu hum hρ).1 hc
  have hδ0 : ∀ n, 0 ≤ δ n := fun n ↦
    (dotProduct_mulVec_sub_one_sub_iterate_genFun_div_mem_Ico hM hu hum hρ n).1
  have ha := dotProduct_one_sub_iterate_genFun_pos hM hu hum hρ
  obtain ⟨η, hη, N, hN⟩ := exists_pos_mul_one_sub_iterate_genFun_apply_le hM hirr
  set U := u ⬝ᵥ 1 with hUdef
  have hU : 0 < U := by rw [hUdef, dotProduct_one]; exact sum_pos (fun R _ ↦ hu R) univ_nonempty
  set c := ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n with hcdef
  have hca : ∀ n, c * ρ ^ n ≤ u ⬝ᵥ y n := fun n ↦
    (le_div_iff₀ (pow_pos hρ n)).1
      (ciInf_le (bddBelow_dotProduct_one_sub_iterate_genFun_div_pow (fun S ↦ (hu S).le) hρ) n)
  set t : ℕ → ℝ := fun n ↦ η * u ⬝ᵥ y n / U with htdef
  have hty : ∀ n ≥ N, ∀ S, t n ≤ y n S := fun n hn S ↦ by
    rw [htdef, div_le_iff₀ hU, hUdef, dotProduct_one, dotProduct, mul_sum, mul_sum]
    exact sum_le_sum fun T _ ↦ by nlinarith [hN n hn S T, hu T]
  have ht : ∀ n ≥ N, t n ∈ Set.Icc (0 : ℝ) 1 := fun n hn ↦
    ⟨div_nonneg (mul_nonneg hη.le (ha n).le) hU.le,
      (hty n hn R).trans ((one_sub_iterate_genFun_mem_Icc n).2 R)⟩
  have hct : ∀ n, η * c / U * ρ ^ n ≤ t n := fun n ↦ by
    rw [htdef, div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hca n) hη.le) hU.le
  -- the chord-slope defect at `t n` is controlled by the defect `δ n`
  have hD : ∀ n ≥ N, ∑ S, M R S - GaltonWatson.chordSlope p (t n) ≤
      ρ * U / (u R * η) * δ n := fun n hn ↦ by
    have h1 := mulVec_sub_one_sub_genFun_one_sub_le hM
      ⟨fun _ ↦ (ht n hn).1, fun _ ↦ (ht n hn).2⟩ (one_sub_iterate_genFun_mem_Icc n)
      (fun S ↦ hty n hn S) R
    rw [mulVec_const_sub_one_sub_genFun_one_sub_const hM (ht n hn) R,
      ← mulVec_sub_one_sub_iterate_genFun_apply] at h1
    have hq0 : ∀ S, 0 ≤ (M *ᵥ y n - y (n + 1)) S := fun S ↦
      sub_nonneg.2 (one_sub_iterate_genFun_succ_le_mulVec hM n S)
    have h2 : u R * (M *ᵥ y n - y (n + 1)) R ≤ u ⬝ᵥ (M *ᵥ y n - y (n + 1)) :=
      single_le_sum (f := fun S ↦ u S * (M *ᵥ y n - y (n + 1)) S)
        (fun S _ ↦ mul_nonneg (hu S).le (hq0 S)) (mem_univ R)
    have h3 : u R * (t n * (∑ S, M R S - GaltonWatson.chordSlope p (t n))) ≤
        u ⬝ᵥ (M *ᵥ y n - y (n + 1)) :=
      (mul_le_mul_of_nonneg_left h1 (hu R).le).trans h2
    have hden : 0 < u R * η * (ρ * u ⬝ᵥ y n) := mul_pos (mul_pos (hu R) hη) (mul_pos hρ (ha n))
    have e : ρ * U / (u R * η) * δ n =
        ρ * U * u ⬝ᵥ (M *ᵥ y n - y (n + 1)) / (u R * η * (ρ * u ⬝ᵥ y n)) :=
      div_mul_div_comm _ _ _ _
    rw [e, le_div_iff₀ hden]
    calc (∑ S, M R S - GaltonWatson.chordSlope p (t n)) * (u R * η * (ρ * u ⬝ᵥ y n))
        = u R * (t n * (∑ S, M R S - GaltonWatson.chordSlope p (t n))) * (ρ * U) := by
          rw [htdef]; field_simp
      _ ≤ u ⬝ᵥ (M *ᵥ y n - y (n + 1)) * (ρ * U) :=
          mul_le_mul_of_nonneg_right h3 (mul_pos hρ hU).le
      _ = ρ * U * u ⬝ᵥ (M *ᵥ y n - y (n + 1)) := by ring
  have hc0 : 0 < η * c / U * ρ ^ N := by positivity
  have hc1 : η * c / U * ρ ^ N ≤ 1 := (hct N).trans (ht N le_rfl).2
  have hs' : Summable fun j ↦ δ (j + N) := (summable_nat_add_iff N).2 hδs
  have hC : 0 ≤ ρ * U / (u R * η) := by have := hu R; positivity
  refine GaltonWatson.summable_mul_log_of_sum_range_sub_chordSlope_le hp hpm hρ hρ1 hc0 hc1
    (B := ρ * U / (u R * η) * ∑' j, δ (j + N)) fun n ↦ ?_
  calc ∑ j ∈ range n, (∑ S, M R S - GaltonWatson.chordSlope p (η * c / U * ρ ^ N * ρ ^ j))
      ≤ ∑ j ∈ range n, ρ * U / (u R * η) * δ (j + N) := sum_le_sum fun j _ ↦ by
        have hjN : N ≤ j + N := Nat.le_add_left N j
        have e : η * c / U * ρ ^ N * ρ ^ j = η * c / U * ρ ^ (j + N) := by ring
        rw [e]
        refine le_trans ?_ (hD (j + N) hjN)
        refine sub_le_sub_left (GaltonWatson.chordSlope_antitoneOn hp hpm
          ⟨by positivity, (hct _).trans (ht _ hjN).2⟩ (ht _ hjN) (hct _)) _
    _ = ρ * U / (u R * η) * ∑ j ∈ range n, δ (j + N) := (mul_sum _ _ _).symm
    _ ≤ ρ * U / (u R * η) * ∑' j, δ (j + N) :=
        mul_le_mul_of_nonneg_left (hs'.sum_le_tsum _ fun j _ ↦ hδ0 _) hC

/-- **The `L log L` criterion** (Joffe–Spitzer; Athreya–Ney; Heathcote–Seneta–Vere-Jones for one
type): for an irreducible mean matrix and a strictly positive left eigenvector `u ᵥ* M = ρ • u` with
`0 < ρ < 1`, the limit `lim_n u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n` is positive if and only if the total number
of children `|ξ_R|` of every type satisfies `∑ k log k ℙ(|ξ_R| = k) < ∞`. Here `G` is the offspring
generating function. -/
theorem iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff_summable_mul_log [Nonempty V]
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* M = ρ • u) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n ↔
      ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k} :=
  ⟨fun hc R ↦ summable_mul_log_of_iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos hM hirr hu
      hum hρ hρ1 hc R,
    iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos hM hu hum hρ hρ1⟩

/-- **Without `L log L` the survival vector is `o(ρ ^ n)`**: for an irreducible mean matrix, a
strictly positive left eigenvector `u ᵥ* M = ρ • u` with `0 < ρ < 1`, if some type `R'` has
`∑ k log k ℙ(|ξ_R'| = k) = ∞`, then `(𝟙 − G^n(0))_R / ρ ^ n → 0` for every type `R`. Here `G` is the
offspring generating function and `|ξ_R|` the total number of children of a type-`R` individual. -/
theorem tendsto_one_sub_iterate_genFun_apply_div_pow_zero (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hlog : ¬ ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (R : V) : Tendsto (fun n ↦ (1 - (genFun μ)^[n] 0) R / ρ ^ n) atTop (𝓝 0) := by
  have : Nonempty V := ⟨R⟩
  have hc0 : ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n = 0 :=
    le_antisymm (not_lt.1 fun h ↦ hlog
      ((iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff_summable_mul_log hM hirr hu hum
        hρ hρ1).1 h))
      (iInf_dotProduct_one_sub_iterate_genFun_div_pow_mem_Icc (fun S ↦ (hu S).le) hρ).1
  have h := (tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM (fun S ↦ (hu S).le) hum
    hρ).div_const (u R)
  rw [hc0, zero_div] at h
  refine squeeze_zero (fun n ↦ div_nonneg ((one_sub_iterate_genFun_mem_Icc n).1 R)
    (pow_pos hρ n).le) (fun n ↦ ?_) h
  rw [div_div, mul_comm (ρ ^ n), ← div_div, div_le_div_iff_of_pos_right (pow_pos hρ n),
    le_div_iff₀ (hu R), mul_comm]
  exact mul_one_sub_iterate_genFun_apply_le (fun S ↦ (hu S).le) n R

/-! ### The process -/

section Process

variable [DecidableEq V]

/-- **The survival law of the process, normalised** (Joffe–Spitzer): for a primitive mean matrix,
strictly positive `u ᵥ* M = ρ • u` and `v` with `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`, and any `ρ > 0`, the
probability that generation `n` of the process started from one type-`R` individual is nonempty
satisfies `ℙ_R(Z n ≠ 0) / ρ ^ n → c v_R`, with `c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`, `G` the
offspring generating function.
`MultitypeGaltonWatson.tendsto_measureReal_generationVector_ne_zero_div_pow_of_tendsto` is the same
statement at `ρ = ρ(M)`, with `c` given as the limit of the projection. -/
theorem tendsto_measureReal_generationVector_ne_zero_div_pow (hM : HasMeanMatrix μ M)
    (hprim : M.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) (R : V) :
    Tendsto (fun n ↦ (offspringArrayLaw μ).real
        {ω | generationVector (Pi.single R 1) n ω ≠ 0} / ρ ^ n) atTop
      (𝓝 ((⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / ρ ^ n) * v R)) := by
  have h := tendsto_pi_nhds.1
    (tendsto_inv_pow_smul_one_sub_iterate_genFun hM hprim hu hv hum hvm huv hρ) R
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply] at h
  refine h.congr fun n ↦ ?_
  rw [measureReal_generationVector_ne_zero_single, inv_mul_eq_div]

/-- **The subcritical survival law of the process** (Joffe–Spitzer): for a primitive mean matrix,
strictly positive `u ᵥ* M = ρ • u` and `v` with `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`, `0 < ρ < 1`, and
offspring laws whose total number of children `|ξ_R'|` satisfies `∑ k log k ℙ(|ξ_R'| = k) < ∞` at
every type `R'`, `ℙ_R(Z n ≠ 0) ~ c v_R ρ ^ n` with `c = ⨅ n, u ⬝ᵥ (𝟙 − G^n(0)) / ρ ^ n`. Here `Z n`
is generation `n` of the process from one type-`R` individual, `G` is the offspring generating
function, and `c` is positive
(`MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos`). -/
theorem isEquivalent_measureReal_generationVector_ne_zero (hM : HasMeanMatrix μ M)
    (hprim : M.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* M = ρ • u) (hvm : M *ᵥ v = ρ • v) (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hlog : ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (R : V) :
    (fun n ↦ (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) n ω ≠ 0})
      ~[atTop] fun n ↦ (⨅ k, u ⬝ᵥ (1 - (genFun μ)^[k] 0) / ρ ^ k) * v R * ρ ^ n := by
  have : Nonempty V := ⟨R⟩
  have e : (fun n ↦ (offspringArrayLaw μ).real
      {ω | generationVector (Pi.single R 1) n ω ≠ 0}) = fun n ↦ (1 - (genFun μ)^[n] 0) R :=
    funext fun n ↦ measureReal_generationVector_ne_zero_single μ R n
  rw [e]
  exact isEquivalent_one_sub_iterate_genFun_apply hM hprim hu hv hum hvm huv hρ
    (iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos hM hu hum hρ hρ1 hlog) R

/-- **Each type of the process survives at rate `Θ(ρ ^ n)`**: for an irreducible mean matrix
(periodic allowed), a strictly positive `u ᵥ* M = ρ • u` with `0 < ρ < 1`, and offspring laws
satisfying `∑ k log k ℙ(|ξ_R'| = k) < ∞` at every type `R'`, `ℙ_R(Z n ≠ 0)` is bounded above and
below by multiples of `ρ ^ n`. Here `|ξ_R|` is the total number of children of a type-`R` individual
and `Z n` is generation `n`, started under `ℙ_R` from one type-`R` individual. -/
theorem isTheta_measureReal_generationVector_ne_zero (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hlog : ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (R : V) :
    (fun n ↦ (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) n ω ≠ 0})
      =Θ[atTop] fun n ↦ ρ ^ n := by
  have : Nonempty V := ⟨R⟩
  have e : (fun n ↦ (offspringArrayLaw μ).real
      {ω | generationVector (Pi.single R 1) n ω ≠ 0}) = fun n ↦ (1 - (genFun μ)^[n] 0) R :=
    funext fun n ↦ measureReal_generationVector_ne_zero_single μ R n
  rw [e]
  exact isTheta_one_sub_iterate_genFun_apply hM hirr hu hum hρ
    (iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos hM hu hum hρ hρ1 hlog) R

/-- **Without `L log L` the process dies faster than `ρ ^ n`**: for an irreducible mean matrix, a
strictly positive `u ᵥ* M = ρ • u` with `0 < ρ < 1`, if `∑ k log k ℙ(|ξ_R'| = k) = ∞` at some type
`R'`, then `ℙ_R(Z n ≠ 0) = o(ρ ^ n)` for every type `R`. Here `|ξ_R|` is the total number of
children of a type-`R` individual and `Z n` is generation `n`, started under `ℙ_R` from one type-`R`
individual. -/
theorem isLittleO_measureReal_generationVector_ne_zero (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = ρ • u)
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hlog : ¬ ∀ R, Summable fun k : ℕ ↦ (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (R : V) :
    (fun n ↦ (offspringArrayLaw μ).real {ω | generationVector (Pi.single R 1) n ω ≠ 0})
      =o[atTop] fun n ↦ ρ ^ n := by
  have e : (fun n ↦ (offspringArrayLaw μ).real
      {ω | generationVector (Pi.single R 1) n ω ≠ 0}) = fun n ↦ (1 - (genFun μ)^[n] 0) R :=
    funext fun n ↦ measureReal_generationVector_ne_zero_single μ R n
  rw [e]
  exact (isLittleO_iff_tendsto fun n h ↦ absurd h (pow_ne_zero n hρ.ne')).2
    (tendsto_one_sub_iterate_genFun_apply_div_pow_zero hM hirr hu hum hρ hρ1 hlog R)

end Process

end MultitypeGaltonWatson

/-! ### The process readings at the spectral radius -/

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure (V → ℕ)}
  [∀ R, IsProbabilityMeasure (μ R)]

/-- The Perron projection of the survival probabilities of the process,
`Σ_R u_R P(Z_n ≠ 0 | Z_0 = e_R)`, is `u ⬝ᵥ (𝟙 − G^n(0))`, `G` the offspring generating function. -/
theorem sum_mul_measureReal_generationVector_ne_zero (u : V → ℝ) (n : ℕ) :
    ∑ R, u R * (offspringArrayLaw μ).real
        {ω | generationVector (Pi.single R 1 : V → ℕ) n ω ≠ 0} =
      u ⬝ᵥ (1 - (genFun μ)^[n] 0) := by
  simp only [dotProduct, measureReal_generationVector_ne_zero_single, Pi.sub_apply,
    Pi.one_apply]

/-- **The Perron projection over `ρ ^ n` decreases to a limit** (general offspring law). For a
multitype Galton–Watson process with probability offspring laws, mean matrix `M` of spectral
radius `ρ > 0`, and a nonnegative left eigenvector `u ᵥ* M = ρ • u`, the projection
`aₙ = Σ_R u_R P(Z_n ≠ 0 | Z_0 = e_R)` has `aₙ / ρ ^ n` non-increasing, converging to some `c ≥ 0`.
-/
theorem antitone_tendsto_sum_mul_measureReal_generationVector_ne_zero_div_pow
    (M : Matrix V V ℝ) (hM : HasMeanMatrix μ M) (hρ0 : 0 < M.realRadius) (u : V → ℝ)
    (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* M = M.realRadius • u) :
    let P := offspringArrayLaw μ
    let a : ℕ → ℝ := fun n => ∑ R, u R *
      P.real {ω | generationVector (Pi.single R 1 : V → ℕ) n ω ≠ 0}
    Antitone (fun n => a n / M.realRadius ^ n) ∧
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun n => a n / M.realRadius ^ n) atTop (𝓝 c) := by
  intro P a
  have ha : (fun n => a n / M.realRadius ^ n) =
      fun n => u ⬝ᵥ (1 - (genFun μ)^[n] 0) / M.realRadius ^ n := by
    funext n
    simp only [a, P, sum_mul_measureReal_generationVector_ne_zero]
  rw [ha]
  exact ⟨antitone_dotProduct_one_sub_iterate_genFun_div_pow hM hu hum hρ0, _,
    (iInf_dotProduct_one_sub_iterate_genFun_div_pow_mem_Icc hu hρ0).1,
    tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM hu hum hρ0⟩

/-- **The subcritical survival law at an irreducible mean matrix** (Heathcote, Seneta and Vere-Jones
for one type; Joffe and Spitzer for several). For a multitype Galton–Watson process with probability
offspring laws and an irreducible mean matrix `M` of spectral radius `0 < ρ < 1`, and a strictly
positive left eigenvector `u ᵥ* M = ρ • u`: any limit `c` of the Perron projection of the survival
probabilities over `ρ ^ n` is positive exactly when every type's total offspring count satisfies the
`L log L` condition `Σ_k k log k · P(|ξ| = k) < ∞`; under it every type survives to generation `n`
with probability `Θ(ρ ^ n)`, and otherwise with probability `o(ρ ^ n)`. -/
theorem subcritical_survival_of_isIrreducible (M : Matrix V V ℝ) (hM : HasMeanMatrix μ M)
    (hirr : M.IsIrreducible) (hρ0 : 0 < M.realRadius) (hρ1 : M.realRadius < 1) (u : V → ℝ)
    (hu : ∀ R, 0 < u R) (hum : u ᵥ* M = M.realRadius • u) :
    let P := offspringArrayLaw μ
    let surv : V → ℕ → ℝ := fun R n =>
      P.real {ω | generationVector (Pi.single R 1 : V → ℕ) n ω ≠ 0}
    let LlogL : Prop := ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k *
      (μ R).real {x | ∑ S, x S = k}
    (∀ c : ℝ, Tendsto (fun n => (∑ R, u R * surv R n) / M.realRadius ^ n) atTop (𝓝 c) →
      (0 < c ↔ LlogL)) ∧
    (LlogL → ∀ R, Asymptotics.IsTheta atTop (surv R) (fun n => M.realRadius ^ n)) ∧
    (¬ LlogL → ∀ R, Asymptotics.IsLittleO atTop (surv R) (fun n => M.realRadius ^ n)) := by
  intro P surv LlogL
  have := Matrix.nonempty_of_realRadius_pos hρ0
  refine ⟨fun c hc => ?_, fun h R => isTheta_measureReal_generationVector_ne_zero hM hirr hu hum
    hρ0 hρ1 h R, fun h R => isLittleO_measureReal_generationVector_ne_zero hM hirr hu hum hρ0
    hρ1 h R⟩
  have hc' : c = ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / M.realRadius ^ n := by
    refine tendsto_nhds_unique (hc.congr fun n => ?_)
      (tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM (fun R => (hu R).le) hum hρ0)
    simp only [surv, P, sum_mul_measureReal_generationVector_ne_zero]
  rw [hc']
  exact iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff_summable_mul_log hM hirr hu hum
    hρ0 hρ1

/-- **The survival vector at a primitive mean matrix.** For a multitype Galton–Watson process with
probability offspring laws and a primitive mean matrix `M` with strictly positive Perron vectors
`u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1`, `ρ > 0`: if the Perron projection of the survival
probabilities over `ρ ^ n` tends to `c`, then `P(Z_n ≠ 0 | Z_0 = e_R) / ρ ^ n → c v_R`. This is
`MultitypeGaltonWatson.tendsto_measureReal_generationVector_ne_zero_div_pow` at `ρ = ρ(M)`
(`Matrix.realRadius`), with `c` named by its limit instead of as an infimum. -/
theorem tendsto_measureReal_generationVector_ne_zero_div_pow_of_tendsto (M : Matrix V V ℝ)
    (hM : HasMeanMatrix μ M) (hprim : M.IsPrimitive) (hρ0 : 0 < M.realRadius) (u v : V → ℝ)
    (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* M = M.realRadius • u)
    (hvm : M *ᵥ v = M.realRadius • v) (huv : u ⬝ᵥ v = 1) (R : V) :
    let P := offspringArrayLaw μ
    let surv : V → ℕ → ℝ := fun T n =>
      P.real {ω | generationVector (Pi.single T 1 : V → ℕ) n ω ≠ 0}
    ∀ c : ℝ, Tendsto (fun n => (∑ T, u T * surv T n) / M.realRadius ^ n) atTop (𝓝 c) →
      Tendsto (fun n => surv R n / M.realRadius ^ n) atTop (𝓝 (c * v R)) := by
  intro P surv c hc
  have hc' : c = ⨅ n, u ⬝ᵥ (1 - (genFun μ)^[n] 0) / M.realRadius ^ n := by
    refine tendsto_nhds_unique (hc.congr fun n => ?_)
      (tendsto_dotProduct_one_sub_iterate_genFun_div_pow hM (fun R => (hu R).le) hum hρ0)
    simp only [surv, P, sum_mul_measureReal_generationVector_ne_zero]
  rw [hc']
  exact tendsto_measureReal_generationVector_ne_zero_div_pow hM hprim hu hv hum hvm huv hρ0 R

end MultitypeGaltonWatson

/-! ### Finitely many offspring vectors

The statements of this file for a probabilistic monotone polynomial system `𝔉`, whose offspring
laws `MonotonePolySystem.offspringMeasure` have finitely many offspring vectors per type, written
on its real iteration `𝔉^n(0)`: each is the general statement at `μ = 𝔉.offspringMeasure`, whose
generating function is `𝔉` (`MonotonePolySystem.genFun_offspringMeasure`) and whose mean matrix is
`𝔉′(𝟙)` (`MonotonePolySystem.hasMeanMatrix_offspringMeasure`). At finite support the `L log L`
condition always holds (`MonotonePolySystem.summable_mul_log_measureReal_offspringMeasure`), so
the limit `c` is positive at `0 < ρ < 1` with no moment hypothesis. -/

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-! #### One generation -/

/-- One generation of survival is at most the mean matrix applied to the survival vector:
`𝟙 − 𝔉^{n+1}(0) ≤ M (𝟙 − 𝔉^n(0))`. Here `𝔉` is a probabilistic system and `M` its mean matrix. -/
theorem one_sub_iterate_evalReal_succ_le_mulVec (hF : F.IsProbabilistic) (n : ℕ) (R : V) :
    (1 - (F.evalReal)^[n + 1] 0) R ≤ (F.meanMatrix *ᵥ (1 - (F.evalReal)^[n] 0)) R := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.one_sub_iterate_genFun_succ_le_mulVec
    F.hasMeanMatrix_offspringMeasure n R

/-- **The reverse tangent bound.** For a probabilistic system `𝔉` with mean matrix `M` there is a
constant `D > 0` with `M y ≤ D (𝟙 − 𝔉(𝟙 − y))` on `[0, 1]^V`: an individual whose children include a
type `S` leaves a surviving line at least as often as its `S`-children do. -/
theorem exists_mulVec_le_mul_one_sub_evalReal_one_sub (hF : F.IsProbabilistic) :
    ∃ D : ℝ, 0 < D ∧ ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → (∀ S, y S ≤ 1) → ∀ R,
      (F.meanMatrix *ᵥ y) R ≤ D * (1 - F.evalReal (1 - y) R) := by
  classical
  refine ⟨∑ R, ∑ k, ∑ S, (F.exponent R k S : ℝ) + 1, by positivity, fun y hy0 hy1 R ↦ ?_⟩
  have hM : (F.meanMatrix *ᵥ y) R = ∑ k, F.coeff R k * ∑ S, (F.exponent R k S : ℝ) * y S := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix, Matrix.of_apply, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun S _ ↦ by ring
  have hG : 1 - F.evalReal (1 - y) R =
      ∑ k, F.coeff R k * (1 - ∏ S, (1 - y S) ^ F.exponent R k S) := by
    nth_rw 1 [← (F.isProbabilistic_iff.1 hF) R]
    rw [evalReal, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by simp only [Pi.sub_apply, Pi.one_apply]; ring
  rw [hM, hG, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  set a := F.exponent R k
  have hy1' : ∀ S, 0 ≤ 1 - y S := fun S ↦ sub_nonneg.2 (hy1 S)
  have hprod1 : ∏ S, (1 - y S) ^ a S ≤ 1 :=
    prod_le_one (fun S _ ↦ pow_nonneg (hy1' S) _)
      fun S _ ↦ pow_le_one₀ (hy1' S) (by linarith [hy0 S])
  have hterm : ∀ S, (a S : ℝ) * y S ≤ a S * (1 - ∏ T, (1 - y T) ^ a T) := by
    intro S
    rcases Nat.eq_zero_or_pos (a S) with h | h
    · simp [h]
    · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have : ∏ T, (1 - y T) ^ a T ≤ 1 - y S := by
        rw [← mul_prod_erase _ _ (mem_univ S)]
        calc (1 - y S) ^ a S * ∏ T ∈ univ.erase S, (1 - y T) ^ a T
            ≤ (1 - y S) ^ a S * 1 := mul_le_mul_of_nonneg_left
              (prod_le_one (fun T _ ↦ pow_nonneg (hy1' T) _)
                fun T _ ↦ pow_le_one₀ (hy1' T) (by linarith [hy0 T])) (pow_nonneg (hy1' S) _)
          _ ≤ 1 - y S := by
            rw [mul_one]; exact pow_le_of_le_one (hy1' S) (by linarith [hy0 S]) h.ne'
      linarith
  have hsum : ∑ S, (a S : ℝ) * y S ≤ (∑ S, (a S : ℝ)) * (1 - ∏ T, (1 - y T) ^ a T) := by
    rw [sum_mul]; exact sum_le_sum fun S _ ↦ hterm S
  have hdeg : ∑ S, (a S : ℝ) ≤ ∑ R, ∑ k, ∑ S, (F.exponent R k S : ℝ) + 1 := by
    have h1 := single_le_sum (f := fun k ↦ ∑ S, (F.exponent R k S : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ k)
    have h2 := single_le_sum (f := fun R ↦ ∑ k, ∑ S, (F.exponent R k S : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ R)
    linarith
  have hc := F.coeff_nonneg R k
  calc F.coeff R k * ∑ S, (a S : ℝ) * y S
      ≤ F.coeff R k * ((∑ R, ∑ k, ∑ S, (F.exponent R k S : ℝ) + 1) *
          (1 - ∏ T, (1 - y T) ^ a T)) :=
        mul_le_mul_of_nonneg_left (hsum.trans
          (mul_le_mul_of_nonneg_right hdeg (sub_nonneg.2 hprod1))) hc
    _ = _ := by ring

/-- The reverse tangent bound along the iteration: for a probabilistic system `𝔉` with mean matrix
`M` there is `D > 0` with `M (𝟙 − 𝔉^n(0)) ≤ D (𝟙 − 𝔉^{n+1}(0))` at every `n`. -/
theorem exists_mulVec_one_sub_iterate_evalReal_le (hF : F.IsProbabilistic) :
    ∃ D : ℝ, 0 < D ∧ ∀ n R,
      (F.meanMatrix *ᵥ (1 - (F.evalReal)^[n] 0)) R ≤ D * (1 - (F.evalReal)^[n + 1] 0) R := by
  obtain ⟨D, hD, h⟩ := F.exists_mulVec_le_mul_one_sub_evalReal_one_sub hF
  refine ⟨D, hD, fun n R ↦ ?_⟩
  have := h (1 - (F.evalReal)^[n] 0) (fun S ↦ sub_nonneg.2 (F.iterate_evalReal_le_one hF n S))
    (fun S ↦ by simp only [Pi.sub_apply, Pi.one_apply]; linarith [F.iterate_evalReal_nonneg n S])
    R
  rwa [sub_sub_cancel, ← Function.iterate_succ_apply' F.evalReal n 0] at this

/-- The Perron projection of the defect `M yₙ − yₙ₊₁` is `ρ aₙ − aₙ₊₁`, where `yₙ = 𝟙 − 𝔉^n(0)` and
`aₙ = u ⬝ᵥ yₙ`. Here `u` is a left eigenvector, `u ᵥ* M = ρ • u`, of the mean matrix `M` of `𝔉`. -/
theorem dotProduct_mulVec_sub_one_sub_iterate_evalReal {u : V → ℝ} {ρ : ℝ}
    (hum : u ᵥ* F.meanMatrix = ρ • u) (n : ℕ) :
    u ⬝ᵥ (F.meanMatrix *ᵥ (1 - (F.evalReal)^[n] 0) - (1 - (F.evalReal)^[n + 1] 0)) =
      ρ * u ⬝ᵥ (1 - (F.evalReal)^[n] 0) - u ⬝ᵥ (1 - (F.evalReal)^[n + 1] 0) := by
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_mulVec_sub_one_sub_iterate_genFun hum n

/-! #### Monotonicity of the normalised projection -/

/-- One generation of the Perron projection: `aₙ₊₁ ≤ ρ aₙ` for `aₙ = u ⬝ᵥ (𝟙 − 𝔉^n(0))`, at a
nonnegative left eigenvector `u ᵥ* M = ρ • u`. Here `𝔉` is a probabilistic system and `M` its mean
matrix. -/
theorem dotProduct_one_sub_iterate_evalReal_succ_le (hF : F.IsProbabilistic) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (n : ℕ) :
    u ⬝ᵥ (1 - (F.evalReal)^[n + 1] 0) ≤ ρ * u ⬝ᵥ (1 - (F.evalReal)^[n] 0) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_succ_le
    F.hasMeanMatrix_offspringMeasure hu hum n

/-- The projection `u ⬝ᵥ (𝟙 − 𝔉^n(0))` of the survival vector of a probabilistic system `𝔉` on a
nonnegative `u` is nonnegative. -/
theorem dotProduct_one_sub_iterate_evalReal_nonneg (hF : F.IsProbabilistic) {u : V → ℝ}
    (hu : ∀ R, 0 ≤ u R) (n : ℕ) : 0 ≤ u ⬝ᵥ (1 - (F.evalReal)^[n] 0) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_nonneg hu n

/-- **Monotonicity** (any `ρ > 0`): for a nonnegative left eigenvector `u ᵥ* M = ρ • u` of the mean
matrix, `u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n` is non-increasing in `n`. Here `𝔉` is a probabilistic system. -/
theorem antitone_dotProduct_one_sub_iterate_evalReal_div_pow (hF : F.IsProbabilistic)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) :
    Antitone fun n ↦ u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.antitone_dotProduct_one_sub_iterate_genFun_div_pow
    F.hasMeanMatrix_offspringMeasure hu hum hρ

/-- **The limit exists** (any `ρ > 0`): `u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n` converges to its infimum. Here
`𝔉` is a probabilistic system and `u` is a nonnegative left eigenvector `u ᵥ* M = ρ • u` of its mean
matrix `M`. -/
theorem tendsto_dotProduct_one_sub_iterate_evalReal_div_pow (hF : F.IsProbabilistic)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) :
    Tendsto (fun n ↦ u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n) atTop
      (𝓝 (⨅ n, u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n)) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.tendsto_dotProduct_one_sub_iterate_genFun_div_pow
    F.hasMeanMatrix_offspringMeasure hu hum hρ

/-- The limiting constant `⨅ n, u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n` of a probabilistic system `𝔉` lies in
`[0, u ⬝ᵥ 𝟙]`, for a nonnegative `u` and `ρ > 0`. -/
theorem iInf_dotProduct_one_sub_iterate_evalReal_div_pow_mem_Icc (hF : F.IsProbabilistic)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hρ : 0 < ρ) :
    ⨅ n, u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n ∈ Set.Icc 0 (u ⬝ᵥ 1) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_mem_Icc hu hρ

/-- The Perron projection decays at least geometrically: `aₙ ≤ (u ⬝ᵥ 𝟙) ρ ^ n`. -/
theorem dotProduct_one_sub_iterate_evalReal_le_mul_pow (hF : F.IsProbabilistic) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 ≤ u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (1 - (F.evalReal)^[n] 0) ≤ u ⬝ᵥ 1 * ρ ^ n := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_le_mul_pow
    F.hasMeanMatrix_offspringMeasure hu hum hρ n

/-- **Each type survives at most geometrically**: at a strictly positive left eigenvector
`u ᵥ* M = ρ • u`, `(𝟙 − 𝔉^n(0))_R ≤ (u ⬝ᵥ 𝟙) / u_R · ρ ^ n`. Here `𝔉` is a probabilistic system, `M`
its mean matrix and `ρ > 0`. -/
theorem one_sub_iterate_evalReal_apply_le_mul_pow (hF : F.IsProbabilistic) {u : V → ℝ}
    {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (n : ℕ)
    (R : V) : (1 - (F.evalReal)^[n] 0) R ≤ u ⬝ᵥ 1 / u R * ρ ^ n := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.one_sub_iterate_genFun_apply_le_mul_pow
    F.hasMeanMatrix_offspringMeasure hu hum hρ n R

/-! #### The defect product -/

/-- **The survival vector never vanishes**: at a strictly positive left eigenvector `u ᵥ* M = ρ • u`
with `ρ > 0`, `u ⬝ᵥ (𝟙 − 𝔉^n(0)) > 0` for every `n`. No irreducibility is needed: every type has a
parent, since every column of `M` is nonzero. Here `𝔉` is a probabilistic system and `M` its mean
matrix. -/
theorem dotProduct_one_sub_iterate_evalReal_pos [Nonempty V] (hF : F.IsProbabilistic)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ)
    (n : ℕ) : 0 < u ⬝ᵥ (1 - (F.evalReal)^[n] 0) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_pos
    F.hasMeanMatrix_offspringMeasure hu hum hρ n

/-- **The defect product.** At a strictly positive left eigenvector `u ᵥ* M = ρ • u`, `ρ > 0`, with
`yₙ = 𝟙 − 𝔉^n(0)` and `aₙ = u ⬝ᵥ yₙ`, the normalised projection is
`aₙ / ρ ^ n = a₀ ∏_{j < n} (1 − δⱼ)` with the defect `δⱼ = u ⬝ᵥ (M yⱼ − yⱼ₊₁) / (ρ aⱼ)`. Here `𝔉` is
a probabilistic system and `M` its mean matrix. -/
theorem dotProduct_one_sub_iterate_evalReal_div_pow_eq_mul_prod [Nonempty V]
    (hF : F.IsProbabilistic) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n = u ⬝ᵥ 1 * ∏ j ∈ range n,
      (1 - u ⬝ᵥ (F.meanMatrix *ᵥ (1 - (F.evalReal)^[j] 0) - (1 - (F.evalReal)^[j + 1] 0)) /
        (ρ * u ⬝ᵥ (1 - (F.evalReal)^[j] 0))) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_one_sub_iterate_genFun_div_pow_eq_mul_prod
    F.hasMeanMatrix_offspringMeasure hu hum hρ n

/-- The defect `δₙ = u ⬝ᵥ (M yₙ − yₙ₊₁) / (ρ aₙ)` lies in `[0, 1)`. Here `𝔉` is a probabilistic
system, `u` is a strictly positive left eigenvector `u ᵥ* M = ρ • u` of its mean matrix `M`,
`ρ > 0`, `yₙ = 𝟙 − 𝔉^n(0)` and `aₙ = u ⬝ᵥ yₙ`. -/
theorem dotProduct_mulVec_sub_one_sub_iterate_evalReal_div_mem_Ico [Nonempty V]
    (hF : F.IsProbabilistic) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (n : ℕ) :
    u ⬝ᵥ (F.meanMatrix *ᵥ (1 - (F.evalReal)^[n] 0) - (1 - (F.evalReal)^[n + 1] 0)) /
      (ρ * u ⬝ᵥ (1 - (F.evalReal)^[n] 0)) ∈ Set.Ico 0 1 := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.dotProduct_mulVec_sub_one_sub_iterate_genFun_div_mem_Ico
    F.hasMeanMatrix_offspringMeasure hu hum hρ n

/-- **The positivity criterion.** At a strictly positive left eigenvector `u ᵥ* M = ρ • u`, `ρ > 0`,
the limit `lim aₙ / ρ ^ n` is positive if and only if the defects `δₙ = u ⬝ᵥ (M yₙ − yₙ₊₁) / (ρ aₙ)`
have a finite sum. Here `𝔉` is a probabilistic system, `M` its mean matrix, `yₙ = 𝟙 − 𝔉^n(0)` and
`aₙ = u ⬝ᵥ yₙ`. -/
theorem iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos_iff [Nonempty V]
    (hF : F.IsProbabilistic) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) :
    0 < ⨅ n, u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n ↔ Summable fun n ↦
      u ⬝ᵥ (F.meanMatrix *ᵥ (1 - (F.evalReal)^[n] 0) - (1 - (F.evalReal)^[n + 1] 0)) /
        (ρ * u ⬝ᵥ (1 - (F.evalReal)^[n] 0)) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos_iff
    F.hasMeanMatrix_offspringMeasure hu hum hρ

/-- **The defect is quadratic.** For a probabilistic system `𝔉` with mean matrix `M` there is
`K ≥ 0` with `(M y)_R − (1 − 𝔉(𝟙 − y))_R ≤ K (Σ_S y_S) ^ 2` for every `y ∈ [0, 1]^V` and every `R`.
-/
theorem exists_mulVec_sub_one_sub_evalReal_one_sub_le (hF : F.IsProbabilistic) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : V → ℝ, (∀ S, 0 ≤ y S) → (∀ S, y S ≤ 1) → ∀ R,
      (F.meanMatrix *ᵥ y) R - (1 - F.evalReal (1 - y) R) ≤ K * (∑ S, y S) ^ 2 := by
  set K2 : V → ℝ := fun R ↦ ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 2
  set K3 : V → ℝ := fun R ↦ ∑ k, F.coeff R k * (∑ S, (F.exponent R k S : ℝ)) ^ 3
  have hK2 : ∀ R, 0 ≤ K2 R := fun R ↦ sum_nonneg fun k _ ↦
    mul_nonneg (F.coeff_nonneg R k) (by positivity)
  have hK3 : ∀ R, 0 ≤ K3 R := fun R ↦ sum_nonneg fun k _ ↦
    mul_nonneg (F.coeff_nonneg R k) (by positivity)
  set K : ℝ := ∑ R, (K2 R / 2 + K3 R * Fintype.card V)
  have hterm : ∀ R, 0 ≤ K2 R / 2 + K3 R * Fintype.card V := fun R ↦ by
    have := hK2 R; have := hK3 R; positivity
  refine ⟨K, sum_nonneg fun R _ ↦ hterm R, fun y hy0 hy1 R ↦ ?_⟩
  set σ := ∑ S, y S
  have hσ0 : 0 ≤ σ := sum_nonneg fun S _ ↦ hy0 S
  have hσ1 : σ ≤ Fintype.card V := by
    calc σ ≤ ∑ _S : V, (1 : ℝ) := sum_le_sum fun S _ ↦ hy1 S
      _ = Fintype.card V := by simp
  have hE := (abs_le.1 (F.abs_one_sub_evalReal_one_sub_sub_le hF hy0 hy1 R)).1
  have hH := F.hessianOne_le hy0 R
  have hKR : K2 R / 2 + K3 R * Fintype.card V ≤ K :=
    single_le_sum (f := fun R ↦ K2 R / 2 + K3 R * Fintype.card V) (fun R _ ↦ hterm R)
      (mem_univ R)
  have h3 : K3 R * σ ^ 3 ≤ K3 R * Fintype.card V * σ ^ 2 := by
    have : σ ^ 3 ≤ Fintype.card V * σ ^ 2 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_right hσ1 (by positivity)
    nlinarith [hK3 R]
  have hσ2 : 0 ≤ σ ^ 2 := by positivity
  change _ ≤ K2 R * σ ^ 2 at hH
  change -(K3 R * σ ^ 3) ≤ _ at hE
  nlinarith

/-- **Positivity of the limit at finite support** (Joffe–Spitzer): for a probabilistic system `𝔉`
(finitely many offspring vectors per type) and a strictly positive left eigenvector `u ᵥ* M = ρ • u`
of its mean matrix `M` with `0 < ρ < 1`, the limit `lim_n u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n` is positive. -/
theorem iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos [Nonempty V]
    (hF : F.IsProbabilistic) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < ⨅ n, u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.iInf_dotProduct_one_sub_iterate_genFun_div_pow_pos
    F.hasMeanMatrix_offspringMeasure hu hum hρ hρ1
    F.summable_mul_log_measureReal_offspringMeasure

/-- **The Perron projection decays like `c ρ ^ n`** (Joffe–Spitzer): for a probabilistic system, a
strictly positive left eigenvector `u ᵥ* M = ρ • u` and `0 < ρ < 1`, `u ⬝ᵥ (𝟙 − 𝔉^n(0)) ~ c ρ ^ n`
with `c = ⨅ n, u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n`, which is positive
(`MonotonePolySystem.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos`). -/
theorem isEquivalent_dotProduct_one_sub_iterate_evalReal [Nonempty V] (hF : F.IsProbabilistic)
    {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) :
    (fun n ↦ u ⬝ᵥ (1 - (F.evalReal)^[n] 0)) ~[atTop]
      fun n ↦ (⨅ k, u ⬝ᵥ (1 - (F.evalReal)^[k] 0) / ρ ^ k) * ρ ^ n := by
  have hc := F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu hum hρ hρ1
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure] at hc ⊢
  exact MultitypeGaltonWatson.isEquivalent_dotProduct_one_sub_iterate_genFun
    F.hasMeanMatrix_offspringMeasure (fun R ↦ (hu R).le) hum hρ hc

/-! #### Comparison between types -/

/-- The survival vector `𝟙 − 𝔉^n(0)` of a monotone polynomial system `𝔉` is non-increasing in `n`.
-/
theorem antitone_one_sub_iterate_evalReal (R : V) :
    Antitone fun n ↦ (1 - (F.evalReal)^[n] 0) R :=
  antitone_nat_of_succ_le fun n ↦ by
    simp only [Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_le_iterate_evalReal_succ n R]

/-- **The Harnack comparison.** For a probabilistic system `𝔉` with an irreducible mean matrix there
are `η > 0` and `N` such that, from generation `N` on, the survival probabilities of any two types
are comparable: `η (𝟙 − 𝔉^n(0))_S ≤ (𝟙 − 𝔉^n(0))_R` for all `R`, `S`. -/
theorem exists_pos_mul_one_sub_iterate_evalReal_apply_le (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) :
    ∃ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ R S,
      η * (1 - (F.evalReal)^[n] 0) S ≤ (1 - (F.evalReal)^[n] 0) R := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.exists_pos_mul_one_sub_iterate_genFun_apply_le
    F.hasMeanMatrix_offspringMeasure hM

/-- **Each type survives at rate `Θ(ρ ^ n)`**: for a probabilistic system `𝔉` with an irreducible
mean matrix `M`, a strictly positive left eigenvector `u ᵥ* M = ρ • u` and `0 < ρ < 1`, the survival
probability `(𝟙 − 𝔉^n(0))_R` of every type `R` is bounded above and below by multiples of `ρ ^ n`.
-/
theorem isTheta_one_sub_iterate_evalReal_apply (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsIrreducible) {u : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hum : u ᵥ* F.meanMatrix = ρ • u) (hρ : 0 < ρ) (hρ1 : ρ < 1) (R : V) :
    (fun n ↦ (1 - (F.evalReal)^[n] 0) R) =Θ[atTop] fun n ↦ ρ ^ n := by
  have : Nonempty V := ⟨R⟩
  have hc := F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu hum hρ hρ1
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure] at hc ⊢
  exact MultitypeGaltonWatson.isTheta_one_sub_iterate_genFun_apply
    F.hasMeanMatrix_offspringMeasure hM hu hum hρ hc R

/-! #### The vector form -/

/-- **The vector form of the subcritical survival law** (Joffe–Spitzer): for a probabilistic system
`𝔉` whose mean matrix `M` is primitive, with strictly positive `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`,
`u ⬝ᵥ v = 1` and `ρ > 0`, the normalised survival vector converges: `ρ ^ (−n) (𝟙 − 𝔉^n(0)) → c v`
with `c = ⨅ n, u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n`. -/
theorem tendsto_inv_pow_smul_one_sub_iterate_evalReal [DecidableEq V] (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hvm : F.meanMatrix *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) :
    Tendsto (fun n ↦ (ρ ^ n)⁻¹ • (1 - (F.evalReal)^[n] 0)) atTop
      (𝓝 ((⨅ n, u ⬝ᵥ (1 - (F.evalReal)^[n] 0) / ρ ^ n) • v)) := by
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure]
  exact MultitypeGaltonWatson.tendsto_inv_pow_smul_one_sub_iterate_genFun
    F.hasMeanMatrix_offspringMeasure hM hu hv hum hvm huv hρ

/-- **Each type survives like `c v_R ρ ^ n`** (Joffe–Spitzer): for a probabilistic system `𝔉` with a
primitive mean matrix `M`, strictly positive `u ᵥ* M = ρ • u`, `M *ᵥ v = ρ • v`, `u ⬝ᵥ v = 1` and
`0 < ρ < 1`, `(𝟙 − 𝔉^n(0))_R ~ c v_R ρ ^ n` with `c = ⨅ n, u ⬝ᵥ (𝟙 − 𝔉^n(0)) / ρ ^ n`, which is
positive (`MonotonePolySystem.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos`). -/
theorem isEquivalent_one_sub_iterate_evalReal_apply [DecidableEq V] (hF : F.IsProbabilistic)
    (hM : F.meanMatrix.IsPrimitive) {u v : V → ℝ} {ρ : ℝ} (hu : ∀ R, 0 < u R)
    (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = ρ • u) (hvm : F.meanMatrix *ᵥ v = ρ • v)
    (huv : u ⬝ᵥ v = 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) (R : V) :
    (fun n ↦ (1 - (F.evalReal)^[n] 0) R) ~[atTop]
      fun n ↦ (⨅ k, u ⬝ᵥ (1 - (F.evalReal)^[k] 0) / ρ ^ k) * v R * ρ ^ n := by
  have : Nonempty V := ⟨R⟩
  have hc := F.iInf_dotProduct_one_sub_iterate_evalReal_div_pow_pos hF hu hum hρ hρ1
  have := F.isProbabilityMeasure_offspringMeasure hF
  rw [← funext F.genFun_offspringMeasure] at hc ⊢
  exact MultitypeGaltonWatson.isEquivalent_one_sub_iterate_genFun_apply
    F.hasMeanMatrix_offspringMeasure hM hu hv hum hvm huv hρ hc R

/-! #### Primitivity cannot be dropped from the vector form -/

/-- **The periodic witness.** The two-type system `𝔉_0 = ½ Y_1 + ½`, `𝔉_1 = ⅛ Y_0 + ⅞` (each
individual has, with probability `½`, resp. `⅛`, one child of the other type) is probabilistic,
its mean matrix `M = [[0, ½], [⅛, 0]]` is irreducible, with strictly positive eigenvectors
`u = (1, 2)`, `v = (½, ¼)` at `ρ = ¼`, `u ⬝ᵥ v = 1`; yet `4 ^ n (𝟙 − 𝔉^n(0))` has no limit (its
first coordinate alternates between `1` and `2`). Every hypothesis of the vector form but
primitivity holds. -/
example : ∃ F : MonotonePolySystem.{0, 0} (Fin 2), F.IsProbabilistic ∧ F.meanMatrix.IsIrreducible ∧
    ![1, 2] ᵥ* F.meanMatrix = (1 / 4 : ℝ) • ![1, 2] ∧
    F.meanMatrix *ᵥ ![1 / 2, 1 / 4] = (1 / 4 : ℝ) • ![1 / 2, 1 / 4] ∧
    ![(1 : ℝ), 2] ⬝ᵥ ![1 / 2, 1 / 4] = 1 ∧
    ¬ ∃ L, Tendsto (fun n ↦ ((1 / 4 : ℝ) ^ n)⁻¹ • (1 - (F.evalReal)^[n] 0)) atTop (𝓝 L) := by
  set F : MonotonePolySystem.{0, 0} (Fin 2) :=
    ⟨fun _ ↦ Fin 2, fun _ ↦ inferInstance, fun R k ↦ ![![1 / 2, 1 / 2], ![1 / 8, 7 / 8]] R k,
      fun R k ↦ by fin_cases R <;> fin_cases k <;> norm_num,
      fun R k S ↦ if k = 0 ∧ S ≠ R then 1 else 0⟩
  have hM : F.meanMatrix = !![0, 1 / 2; 1 / 8, 0] := by
    ext R S
    fin_cases R <;> fin_cases S <;> simp [F, meanMatrix, Fin.sum_univ_two]
  have hev : ∀ x : Fin 2 → ℝ, F.evalReal x = ![1 / 2 * x 1 + 1 / 2, 1 / 8 * x 0 + 7 / 8] := by
    intro x
    ext R
    fin_cases R <;> simp [F, evalReal, Fin.sum_univ_two, Fin.prod_univ_two]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsProbabilistic, hev]
    ext R
    fin_cases R <;> norm_num
  · rw [hM, Matrix.isIrreducible_iff_exists_pow_pos fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · rw [hM]
    ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [hM]
    ext j
    fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · set y : ℕ → Fin 2 → ℝ := fun n ↦ 1 - (F.evalReal)^[n] 0 with hydef
    have hy : ∀ n, y (n + 1) 0 = 1 / 2 * y n 1 ∧ y (n + 1) 1 = 1 / 8 * y n 0 := fun n ↦ by
      simp only [hydef, Function.iterate_succ_apply', hev, Pi.sub_apply, Pi.one_apply]
      constructor <;> simp <;> ring
    have heven : ∀ k, y (2 * k) 0 = (1 / 16) ^ k ∧ y (2 * k) 1 = (1 / 16) ^ k := by
      intro k
      induction k with
      | zero => simp [hydef]
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, (hy (2 * k + 1)).1, (hy (2 * k + 1)).2,
          (hy (2 * k)).1, (hy (2 * k)).2, ih.1, ih.2, pow_succ]
        constructor <;> ring
    rintro ⟨L, hL⟩
    have h0 := (continuous_apply 0).continuousAt.tendsto.comp hL
    have he : Tendsto (fun k : ℕ ↦ (((1 / 4 : ℝ) ^ (2 * k))⁻¹ • y (2 * k)) 0) atTop (𝓝 (L 0)) :=
      h0.comp (tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id)
    have ho : Tendsto (fun k : ℕ ↦ (((1 / 4 : ℝ) ^ (2 * k + 1))⁻¹ • y (2 * k + 1)) 0) atTop
        (𝓝 (L 0)) :=
      h0.comp (tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) tendsto_id)
    have he1 : ∀ k : ℕ, (((1 / 4 : ℝ) ^ (2 * k))⁻¹ • y (2 * k)) 0 = 1 := fun k ↦ by
      rw [Pi.smul_apply, smul_eq_mul, (heven k).1, pow_mul]
      norm_num
    have ho2 : ∀ k : ℕ, (((1 / 4 : ℝ) ^ (2 * k + 1))⁻¹ • y (2 * k + 1)) 0 = 2 := fun k ↦ by
      rw [Pi.smul_apply, smul_eq_mul, (hy _).1, (heven k).2, pow_succ, pow_mul]
      field_simp
      ring
    simp only [he1] at he
    simp only [ho2] at ho
    have h1 := tendsto_nhds_unique tendsto_const_nhds he
    have h2 := tendsto_nhds_unique tendsto_const_nhds ho
    linarith

end MonotonePolySystem

namespace MonotonePolySystem

/-! ### The survival vector against the expected generation, at a reducible matrix too -/

open Matrix

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V)

/-- **One generation of survival near extinction**: for a probabilistic system `𝔉` with mean matrix
`M` there is a constant `N ≥ 0` with `(1 − N t) M y ≤ 𝟙 − 𝔉(𝟙 − y)` whenever `0 ≤ y ≤ t`
coordinatewise and `t ≤ 1`. -/
theorem exists_mul_mulVec_le_one_sub_evalReal (hF : F.IsProbabilistic) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (y : V → ℝ) (t : ℝ), (∀ S, 0 ≤ y S) → (∀ S, y S ≤ t) → t ≤ 1 → ∀ R,
      (1 - N * t) * (F.meanMatrix *ᵥ y) R ≤ 1 - F.evalReal (1 - y) R := by
  classical
  refine ⟨∑ R, ∑ k, ∑ S, (F.exponent R k S : ℝ), by positivity, fun y t hy0 hyt ht R => ?_⟩
  set N := ∑ R, ∑ k, ∑ S, (F.exponent R k S : ℝ)
  have hM : (F.meanMatrix *ᵥ y) R = ∑ k, F.coeff R k * ∑ S, (F.exponent R k S : ℝ) * y S := by
    simp only [Matrix.mulVec, dotProduct, MonotonePolySystem.meanMatrix, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S _ => by ring
  have hG : 1 - F.evalReal (1 - y) R =
      ∑ k, F.coeff R k * (1 - ∏ S, (1 - y S) ^ F.exponent R k S) := by
    nth_rw 1 [← (F.isProbabilistic_iff.1 hF) R]
    rw [MonotonePolySystem.evalReal, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply, Pi.one_apply]; ring
  rw [hM, hG, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (F.coeff_nonneg R k)
  set a := F.exponent R k
  set U := ∑ S, (a S : ℝ) * y S
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy0 S)
  have ht0 : 0 ≤ t ∨ U = 0 := by
    rcases isEmpty_or_nonempty V with h | ⟨⟨S⟩⟩
    · exact Or.inr (by simp [U])
    · exact Or.inl ((hy0 S).trans (hyt S))
  have hdeg : ∑ S, (a S : ℝ) ≤ N := by
    have h1 := Finset.single_le_sum (f := fun k => ∑ S, (F.exponent R k S : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum (f := fun R => ∑ k, ∑ S, (F.exponent R k S : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ R)
    exact h1.trans h2
  have hprod0 : 0 ≤ ∏ S, (1 - y S) ^ a S :=
    Finset.prod_nonneg fun S _ => pow_nonneg (by linarith [hyt S]) _
  have hprod1 : ∏ S, (1 - y S) ^ a S ≤ 1 :=
    Finset.prod_le_one (fun S _ => pow_nonneg (by linarith [hyt S]) _)
      fun S _ => pow_le_one₀ (by linarith [hyt S]) (by linarith [hy0 S])
  rcases ht0 with ht0 | hU
  · have hUt : U ≤ N * t := by
      calc U ≤ ∑ S, (a S : ℝ) * t :=
            Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hyt S) (Nat.cast_nonneg _)
        _ = (∑ S, (a S : ℝ)) * t := (Finset.sum_mul ..).symm
        _ ≤ N * t := mul_le_mul_of_nonneg_right hdeg ht0
    rcases le_total U 1 with h1 | h1
    · have := Finset.prod_one_sub_pow_le Finset.univ y a
        (fun S _ => ⟨hy0 S, (hyt S).trans ht⟩) h1
      change ∏ S, (1 - y S) ^ a S ≤ 1 - U + U ^ 2 at this
      nlinarith
    · have : (1 - N * t) * U ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hU0
      linarith
  · rw [hU, mul_zero]
    linarith

variable [DecidableEq V]

/-- **The survival vector of a subcritical system is of the exact order of the expected
population**: for a probabilistic system `𝔉` whose mean matrix `M` has spectral radius below one,
there is `c > 0` with `c (M ^ n 𝟙)_R ≤ (𝟙 − 𝔉ⁿ(0))_R ≤ (M ^ n 𝟙)_R` at every `n` and every
coordinate `R`. No irreducibility is assumed. -/
theorem exists_pos_mul_pow_mulVec_one_le_one_sub_iterate_evalReal (hF : F.IsProbabilistic)
    (hρ : F.meanMatrix.realRadius < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n R,
      c * (F.meanMatrix ^ n *ᵥ 1) R ≤ (1 - F.evalReal^[n] 0) R ∧
        (1 - F.evalReal^[n] 0) R ≤ (F.meanMatrix ^ n *ᵥ 1) R := by
  set M := F.meanMatrix
  have hM : ∀ i j, 0 ≤ M i j := F.meanMatrix_nonneg
  have hpow : ∀ n i j, 0 ≤ (M ^ n) i j := fun n => pow_apply_nonneg hM n
  have hsum1 : ∀ n S, (M ^ n *ᵥ 1) S = ∑ j, (M ^ n) S j := fun n S => by
    simp [Matrix.mulVec, dotProduct]
  obtain ⟨N, hN, hstep⟩ := exists_mul_mulVec_le_one_sub_evalReal F hF
  obtain ⟨D, hD, hrev⟩ := F.exists_mulVec_one_sub_iterate_evalReal_le hF
  set D' := max D 1
  have hD1 : 1 ≤ D' := le_max_right _ _
  have hD0 : 0 < D' := one_pos.trans_le hD1
  set y : ℕ → V → ℝ := fun n => 1 - F.evalReal^[n] 0
  have hy0 : ∀ n S, 0 ≤ y n S := fun n S => sub_nonneg.2 (F.iterate_evalReal_le_one hF n S)
  have hy1 : ∀ n S, y n S ≤ 1 := fun n S => by
    simp only [y, Pi.sub_apply, Pi.one_apply]
    linarith [F.iterate_evalReal_nonneg n S]
  have hyM : ∀ n S, y n S ≤ (M ^ n *ᵥ 1) S := fun n S => F.one_sub_iterate_evalReal_le hF n S
  set t : ℕ → ℝ := fun n => ∑ i, ∑ j, (M ^ n) i j
  have ht0 : ∀ n, 0 ≤ t n := fun n =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpow n i j
  have hyt : ∀ n S, y n S ≤ t n := fun n S => by
    refine (hyM n S).trans ?_
    rw [hsum1]
    exact Finset.single_le_sum (f := fun i => ∑ j, (M ^ n) i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hpow n i j) (Finset.mem_univ S)
  have htsum : Summable t := summable_sum fun i _ => summable_sum fun j _ =>
    Matrix.summable_pow_apply_of_realRadius_lt_one hρ i j
  -- the defect of one generation
  set δ : ℕ → ℝ := fun n => min (1 - D'⁻¹) (N * t n)
  have hδ0 : ∀ n, 0 ≤ δ n := fun n =>
    le_min (sub_nonneg.2 (inv_le_one_of_one_le₀ hD1)) (mul_nonneg hN (ht0 n))
  have hδ1 : ∀ n, δ n < 1 := fun n =>
    (min_le_left _ _).trans_lt (sub_lt_self _ (inv_pos.2 hD0))
  have hone : ∀ n R, (1 - δ n) * (M *ᵥ y n) R ≤ y (n + 1) R := by
    intro n R
    have hMy : 0 ≤ (M *ᵥ y n) R :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hM R S) (hy0 n S)
    have h1 : D'⁻¹ * (M *ᵥ y n) R ≤ y (n + 1) R := by
      rw [inv_mul_le_iff₀ hD0]
      exact (hrev n R).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hy0 (n + 1) R))
    rcases min_choice (1 - D'⁻¹) (N * t n) with h | h
    · simp only [δ, h, sub_sub_cancel]
      exact h1
    · simp only [δ, h]
      rcases le_total (t n) 1 with ht1 | ht1
      · have := hstep (y n) (t n) (hy0 n) (hyt n) ht1 R
        simp only [y, sub_sub_cancel] at this
        rw [← Function.iterate_succ_apply' F.evalReal n 0] at this
        exact this
      · have hle : N * t n ≤ 1 - D'⁻¹ := h ▸ min_le_left _ _
        have h2 : N * 1 ≤ N * t n := mul_le_mul_of_nonneg_left ht1 hN
        have := hstep (y n) 1 (hy0 n) (hy1 n) le_rfl R
        simp only [y, sub_sub_cancel] at this
        rw [← Function.iterate_succ_apply' F.evalReal n 0] at this
        refine le_trans (mul_le_mul_of_nonneg_right (by linarith) hMy) this
  have hprod : ∀ n R, (∏ i ∈ Finset.range n, (1 - δ i)) * (M ^ n *ᵥ 1) R ≤ y n R := by
    intro n
    induction n with
    | zero => intro R; simp [y]
    | succ n ih =>
      intro R
      rw [Finset.prod_range_succ, pow_succ', ← Matrix.mulVec_mulVec]
      refine le_trans ?_ (hone n R)
      rw [mul_comm (∏ i ∈ Finset.range n, (1 - δ i)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hδ1 n).le)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at ih ⊢
      refine Finset.sum_le_sum fun S _ => ?_
      have := mul_le_mul_of_nonneg_left (ih S) (hM R S)
      calc _ = M R S * ∑ i, (∏ i ∈ Finset.range n, (1 - δ i)) *
            ((M ^ n) S i * (1 : V → ℝ) i) := by simp_rw [Finset.mul_sum]; congr; funext; ring
        _ ≤ _ := this
  have hs : ∑' i, ENNReal.ofReal (δ i) ≠ ⊤ :=
    (Summable.of_nonneg_of_le hδ0 (fun n => min_le_right _ _)
      (htsum.mul_left N)).tsum_ofReal_ne_top
  have hinf := ENNReal.iInf_prod_one_sub_pos (a := fun i => ENNReal.ofReal (δ i))
    (fun i => by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (hδ1 i))
    hs
  set c := ⨅ n, ∏ i ∈ Finset.range n, (1 - ENNReal.ofReal (δ i))
  have hc1 : c ≤ 1 := (iInf_le _ 0).trans (by simp)
  refine ⟨c.toReal, ENNReal.toReal_pos hinf.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hc1),
    fun n R => ⟨le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (hprod n R), hyM n R⟩⟩
  · have h1 : c ≤ ENNReal.ofReal (∏ i ∈ Finset.range n, (1 - δ i)) := by
      refine (iInf_le _ n).trans_eq ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.2 (hδ1 i).le]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sub _ (hδ0 i), ENNReal.ofReal_one]
    exact ENNReal.toReal_le_of_le_ofReal
      (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hδ1 i).le) h1
  · rw [hsum1]
    exact Finset.sum_nonneg fun j _ => hpow n R j

end MonotonePolySystem
