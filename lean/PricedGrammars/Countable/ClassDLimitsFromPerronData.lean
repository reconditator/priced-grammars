/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.ClassDSizeTail
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Analysis.ENNRealSumBounds
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenGenerations
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovUniform
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SubcriticalSurvivalRate
import PricedGrammars.Countable.ClassDKestenStigum
import PricedGrammars.Countable.ClassDLimitTheorems

/-!
# The limit theorems of class D from the Perron data, without irreducibility

The named limit theorems of class D (`PricedGrammars.CountableSkeleton.IsClassD`) are stated at
the Perron triple a class-D law carries. Their proofs use only part of class D: boundedly many
references per production, the finishing floor and the Doeblin condition, beside a bounded Perron
vector `v` of the mean matrix `M_Q` and a left eigenvector `u` normalised by `⟨u, v⟩ = 1`. This
module states each of them with the Perron vector and the left eigenvector as data and with exactly
the conditions its proof uses; the mean matrix is never assumed irreducible.

## Main results

* `PricedGrammars.CountableSkeleton.exists_degree_le_isDoeblin_floor` — boundedly many references
  per production, a finishing floor and a Doeblin condition read on the production array.
* `PricedGrammars.CountableSkeleton.tsum_mul_pairMean_ne_top_and_toReal_eq` — for boundedly many
  references per production, a bounded Perron vector `v` and `⟨u, v⟩ = 1`: `B = ⟨u, sq(v)⟩` is
  finite and, in `ℝ`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`.
* `PricedGrammars.CountableSkeleton.kolmogorov_estimate_of_isDoeblin` — boundedly many references
  per production, a finishing floor, a Doeblin condition, `M_Q v = v`, `uM_Q = u`, `⟨u, v⟩ = 1`: `0
  < B < ∞` and `n · Q_R(a node at depth n) → v_R / B` uniformly in `R`.
* `PricedGrammars.CountableSkeleton.kesten_limit_of_isDoeblin` — the same hypotheses: given a
  node at depth `n`, the generations (pointwise and in total variation) and the root's
  production tend to their `v`-size-biased laws.
* `PricedGrammars.CountableSkeleton.yaglom_limit_of_isDoeblin` — the same hypotheses: Yaglom's
  Laplace functional `1 / (1 + B ⟨u, f⟩)` and `Z_n / n → W u` against finitely many bounded test
  functions, `W` exponential of mean `B`.
* `PricedGrammars.CountableSkeleton.tendsto_tsum_abs_generationVector_div_mult` — boundedly many
  references per production, `M_Q v = ρ v` with `ρ > 1`, a Doeblin condition, `uM_Q = ρu`, `⟨u, v⟩ =
  1`: `Σ_S |Z_n(S) / ρ^n − W u(S)| → 0` almost surely and in mean square.
* `PricedGrammars.CountableSkeleton.exists_one_sub_iterate_generatingMap_zero_le_mul_pow` — a
  bounded Perron vector alone (any eigenvalue, no condition on the number of references per
  production): `x_n(R) = 1 − T_Q^n(0)(R) ≤ c₂ ρ^n`.
* `PricedGrammars.CountableSkeleton.exists_mul_pow_le_one_sub_iterate_generatingMap_zero` —
  boundedly many references per production and `ρ < 1`: `c₁ ρ^n ≤ x_n(R) ≤ c₂ ρ^n` at every `n` and
  every rule.
* `PricedGrammars.CountableSkeleton.tendsto_tsum_mul_one_sub_iterate_generatingMap_zero_div_pow` —
  boundedly many references per production, `0 < ρ < 1`, `uM_Q = ρu`, `⟨u, v⟩ = 1`: `⟨u, x_n⟩ / ρ^n
  → κ` and `⟨u, x_n⟩ ~ κ ρ^n` with `0 < κ < ∞`.

## Modeling decisions

* The Perron data are hypotheses: `P` a bounded Perron vector of `M_Q` (its eigenvalue
  `P.radius`), `u` a left eigenvector at that eigenvalue with `⟨u, P.vec⟩ = 1`. Under a Doeblin
  condition and a finite eigenvalue such a `u` exists
  (`NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`) and is unique
  (`NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`); every statement here holds for
  every such pair.
* `B` is written out as `Σ_T u_T sq(v)(T)` (`PricedGrammars.CountableSkeleton.pairMean`), in
  `[0, ∞]`, and read in `ℝ` through `ENNReal.toReal`, as in
  `PricedGrammars.CountableSkeleton.IsClassD.halfVariance`.
* `x_n(R)` is `1 − heightMass Q.rows n R` in the Kolmogorov clause and `1 − T_Q^n(0)(R)` in the
  subcritical clauses (the same number, `PricedGrammars.CountableSkeleton.heightMass_eq_iterate`).
* The mean matrix and the generating map of the skeleton are the marked mean matrix and generating
  map of the classical layer, definitionally; the subcritical clauses use this.

## Scope

* Irreducibility is never assumed. The clauses that need it (the fixed points of the tree system
  being exactly the finishing probabilities and `𝟙`) are not restated here.
* The two-sided bound and the projected limit at `ρ < 1` do not use the Doeblin condition; the
  uniform convergence of `x_n / ρ^n` is not stated here (it is
  `PricedGrammars.CountableSkeleton.subcritical_survival_of_isDoeblin`, which uses it). The
  positivity of `κ` uses `ρ ≠ 0` in its place.
* At spectral radius one only the generations and the root's production are treated, and
  `Z_n / n → W u` only against finitely many test functions jointly.

## Tags

class D, Perron vector, Doeblin, Kolmogorov's estimate, Kesten's tree, Yaglom's theorem,
Kesten–Stigum, subcritical survival, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal

universe w

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **The hypotheses of the classical limit theorems, read on the production array**: boundedly
many references per production, a finishing floor and a Doeblin condition of `M_Q` give bounded
offspring counts, the Doeblin condition of the offspring mean matrix and a floor of the iterated
generating function. -/
theorem exists_degree_le_isDoeblin_floor (Q : G.ProperLaw) (hb : G.HasBoundedRefs)
    (hF : G.HasFinishingFloor Q.rows) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF V}
    (hDn : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡) :
    (∃ bd : ℕ, ∀ R (p : G.Production R), (G.mult R p).degree ≤ bd) ∧
    (MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure)).IsDoeblin
      n c 𝔡 ∧
    ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧
      ∀ R, q ≤ (weightedGenFun G.mult Q.productionMeasure 1)^[m] 0 R := by
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨m, q, hq, hfl⟩ := hF
  refine ⟨⟨bd, fun R p => hbd R p⟩, by rwa [meanMatrix_offspringLaw_mult], ⟨m, q, hq, fun R => ?_⟩⟩
  rw [weightedGenFun_mult_one, ← heightMass_eq_iterate]
  exact hfl R

/-- **The constant `B` is finite**: for boundedly many references per production, a bounded Perron
vector `v` of `M_Q` and `⟨u, v⟩ = 1`, `B = Σ_T u_T sq(v)(T)` is finite and, read in `ℝ`, equals
`½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. -/
theorem tsum_mul_pairMean_ne_top_and_toReal_eq (Q : G.ProperLaw) (hb : G.HasBoundedRefs)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) {u : V → ℝ≥0∞}
    (huv : ∑' R, u R * P.vec R = 1) :
    ∑' T, u T * G.pairMean Q.rows P.vec T ≠ ⊤ ∧
      (∑' T, u T * G.pairMean Q.rows P.vec T).toReal = ∑' S, (u S).toReal *
        hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2 := by
  have hsum : ∑' R, u R ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 P.iInf_vec_ne_zero)
      (P.tsum_le_inv_iInf_of_tsum_mul_eq_one huv).1
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨b, hb⟩ := P.upper
  have hpm : ∀ T, G.pairMean Q.rows P.vec T ≤ (bd : ℝ≥0∞) ^ 2 * (b : ℝ≥0∞) ^ 2 :=
    pairMean_le Q hbd hb
  have hK : (bd : ℝ≥0∞) ^ 2 * (b : ℝ≥0∞) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top bd))
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  have hterm : ∀ T, u T * G.pairMean Q.rows P.vec T ≠ ⊤ :=
    fun T => ENNReal.mul_ne_top (ENNReal.ne_top_of_tsum_ne_top hsum T)
      (ne_top_of_le_ne_top hK (hpm T))
  refine ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hK) ?_, ?_⟩
  · rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun T => mul_le_mul' le_rfl (hpm T)
  · rw [ENNReal.tsum_toReal_eq hterm]
    refine tsum_congr fun T => ?_
    rw [ENNReal.toReal_mul, toReal_pairMean Q P.vec_ne_top T, mul_div_assoc]

/-- **Kolmogorov's estimate from the Perron data**: for a law with boundedly many references per
production, a finishing floor and a Doeblin condition, a bounded Perron vector `v` of `M_Q` at
eigenvalue `1` and `u` with `uM_Q = u` and `⟨u, v⟩ = 1`, the constant `B = ⟨u, sq(v)⟩` lies in `(0,
∞)` and `n · Q_R(a node at depth n) → v_R / B` uniformly in the rule `R`. -/
theorem kolmogorov_estimate_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hF : G.HasFinishingFloor Q.rows) {nD : ℕ} {cD : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = u) (huv : ∑' R, u R * P.vec R = 1) :
    (0 < ∑' T, u T * G.pairMean Q.rows P.vec T ∧ ∑' T, u T * G.pairMean Q.rows P.vec T ≠ ⊤) ∧
    TendstoUniformly (fun (k : ℕ) R => (k : ℝ) * (1 - (G.heightMass Q.rows k R).toReal))
      (fun R => (P.vec R).toReal / (∑' T, u T * G.pairMean Q.rows P.vec T).toReal) atTop := by
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at huv
  obtain ⟨⟨bd, hbd⟩, hDn', hfloor⟩ := exists_degree_le_isDoeblin_floor Q hb hF hDn
  obtain ⟨hB, hBr⟩ := tsum_mul_pairMean_ne_top_and_toReal_eq Q hb P huv
  have h := tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq measurableChildren_mult
    hbd (meanMatrix_offspringLaw_mult Q) P hρ (by rwa [meanMatrix_offspringLaw_mult] at hDn')
    hfloor hu huv
  simp only [weightedGenFun_mult_one, ← heightMass_eq_iterate] at h
  rw [← hBr] at h
  exact ⟨⟨ENNReal.toReal_pos_iff.1 h.1 |>.1, hB⟩, h.2⟩

/-- **Kesten's limit from the Perron data**: for a law with boundedly many references per
production, a finishing floor and a Doeblin condition, a bounded Perron vector `v` of `M_Q` at
eigenvalue `1` and `u` with `uM_Q = u` and `⟨u, v⟩ = 1`: given a node at depth `n`, (1)
`Q_R(Z_k = j | a node at depth n) → ⟨j, v⟩ Q_R(Z_k = j) / v_R` pointwise in `j` and (2) in total
variation over the count vectors `j`; (3) the root's production tends to the size-biased production
law `p ↦ Q(p|R) Σ_S c_p(S) v_S / v_R`. -/
theorem kesten_limit_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hF : G.HasFinishingFloor Q.rows) {nD : ℕ} {cD : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = u) (huv : ∑' R, u R * P.vec R = 1) :
    (∀ (R : V) (k : ℕ) (j : V →₀ ℕ),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j}) atTop
        (𝓝 ((j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
          Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
            (P.vec R).toReal))) ∧
    (∀ (R : V) (k : ℕ), Tendsto (fun n => ∑' j : V →₀ ℕ,
        |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
            Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
              (P.vec R).toReal|) atTop (𝓝 0)) ∧
    ∀ (R : V) (p : G.Production R),
      Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | ω [] R = p}) atTop
        (𝓝 ((Q.rows R p).toReal *
          ((G.mult R p).sum fun S i => (i : ℝ) * (P.vec S).toReal) / (P.vec R).toReal)) := by
  obtain ⟨⟨bd, hbd⟩, hDn', hfloor⟩ := exists_degree_le_isDoeblin_floor Q hb hF hDn
  have hK := meanMatrix_offspringLaw_mult Q
  refine ⟨fun R k j => ?_, fun R k => ?_, fun R p => ?_⟩
  · exact tendsto_cond_generationVector_eq_critical measurableChildren_mult hbd
      ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn' hfloor
      (by rw [hK]; exact hu) huv R k j
  · exact tendsto_tsum_abs_cond_generationVector_sub_critical measurableChildren_mult hbd
      ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn' hfloor
      (by rw [hK]; exact hu) huv R k
  · have h := tendsto_cond_root_mem_critical measurableChildren_mult hbd
      ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn' hfloor
      (by rw [hK]; exact hu) huv R (A := {p}) (measurableSet_singleton p)
    rw [integral_singleton, measureReal_def, ProperLaw.productionMeasure_singleton,
      smul_eq_mul] at h
    exact h

/-- **Yaglom's theorem from the Perron data**: for a law with boundedly many references per
production, a finishing floor and a Doeblin condition, a bounded Perron vector `v` of `M_Q` at
eigenvalue `1` and `u` with `uM_Q = u` and `⟨u, v⟩ = 1`, with `B = ⟨u, sq(v)⟩`, from every rule `R`,
given a node at depth `n`: (1) for every bounded `f ≥ 0` on the rules,
`𝔼_R[exp (−⟨Z_n, f⟩ / n) | a node at depth n] → 1 / (1 + B ⟨u, f⟩)`; (2) for every finite family of
bounded `f i ≥ 0` and every bounded continuous `Φ`,
`𝔼_R[Φ((⟨Z_n, f i⟩ / n)_i) | a node at depth n] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`. -/
theorem yaglom_limit_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hF : G.HasFinishingFloor Q.rows) {nD : ℕ} {cD : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = u) (huv : ∑' R, u R * P.vec R = 1) (R : V) :
    (∀ f : V → ℝ, (∀ S, 0 ≤ f S) → BddAbove (Set.range f) →
      Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (1 / (1 + (∑' T, u T * G.pairMean Q.rows P.vec T).toReal *
          ∑' S, (u S).toReal * f S)))) ∧
    (∀ (ι : Type w) [Finite ι] (f : ι → V → ℝ), (∀ i S, 0 ≤ f i S) →
      (∀ i, BddAbove (Set.range (f i))) → ∀ Φ : BoundedContinuousFunction (ι → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f i S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
          ∂(expMeasure (∑' T, u T * G.pairMean Q.rows P.vec T).toReal⁻¹)))) := by
  obtain ⟨⟨bd, hbd⟩, hDn', hfloor⟩ := exists_degree_le_isDoeblin_floor Q hb hF hDn
  rw [(tsum_mul_pairMean_ne_top_and_toReal_eq Q hb P huv).2]
  have hK := meanMatrix_offspringLaw_mult Q
  refine ⟨fun f hf0 hfb => ?_, fun ι _ f hf0 hfb Φ => ?_⟩
  · obtain ⟨F, hF⟩ := hfb
    exact tendsto_integral_cond_exp_neg_sum_generationVector_div_critical measurableChildren_mult
      hbd ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn' hfloor
      (by rw [hK]; exact hu) huv R hf0 (fun S => hF ⟨S, rfl⟩)
  · have : Fintype ι := Fintype.ofFinite ι
    choose F hF using hfb
    exact tendsto_integral_cond_generationVector_critical measurableChildren_mult
      hbd ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn' hfloor
      (by rw [hK]; exact hu) huv R hf0 (F := ∑ i, F i)
      (fun i S => (hF i ⟨S, rfl⟩).trans (Finset.single_le_sum (f := F)
        (fun j _ => ((hf0 j S).trans (hF j ⟨S, rfl⟩))) (Finset.mem_univ i))) Φ

/-- **Kesten–Stigum's direction in the plain `ℓ¹` distance over the rules**: for a law with
boundedly many references per production, a bounded Perron vector `v` of `M_Q` at eigenvalue `ρ >
1`, a Doeblin condition and `uM_Q = ρu` with `⟨u, v⟩ = 1`, writing `W` for the limit of the additive
martingale of the derivation from `R`, `Σ_S |Z_n(S) / ρ^n − W u(S)| → 0` almost surely and in mean
square. -/
theorem tendsto_tsum_abs_generationVector_div_mult [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (h1 : 1 < P.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (huv : ∑' S, u S * P.vec S = 1) (R : V) :
    (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ∑' S, ENNReal.ofReal
      |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
          P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫⁻ ω, (∑' S, ENNReal.ofReal
      |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
          P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) ^ 2
        ∂Q.productionArrayLaw) atTop (𝓝 0) := by
  obtain ⟨-, -, -, has, hL2⟩ := tendsto_generationVector_div_mult Q hb P h1 hD hu huv R
  obtain ⟨a, ha, hva⟩ := P.lower
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  have hinv : ((a : ℝ≥0∞)⁻¹) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 ha0)
  refine ⟨?_, ?_⟩
  · filter_upwards [has] with ω hω
    have hup := ENNReal.Tendsto.const_mul hω (Or.inr (ENNReal.inv_ne_top.2 ha0))
    rw [mul_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      fun n => ENNReal.tsum_le_inv_mul_tsum_mul ha0 ENNReal.coe_ne_top hva
  · have hup := ENNReal.Tendsto.const_mul hL2 (Or.inr hinv)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => zero_le)
      fun n => ?_
    rw [← lintegral_const_mul' _ _ hinv]
    refine lintegral_mono fun ω => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le
      (ENNReal.tsum_le_inv_mul_tsum_mul ha0 ENNReal.coe_ne_top hva) 2

/-- **The upper geometric bound on survival**: for a law whose mean matrix has a bounded Perron
vector at eigenvalue `ρ`, some `c₂ < ∞` has `1 − T_Q^n(0)(R) ≤ c₂ ρ^n` at every `n` and every
rule `R`. -/
theorem exists_one_sub_iterate_generatingMap_zero_le_mul_pow (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) :
    ∃ c₂ : ℝ≥0∞, c₂ ≠ ⊤ ∧ ∀ n R, 1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * P.radius ^ n :=
  ⟨_, P.inv_iInf_mul_iSup_ne_top,
    MultitypeGaltonWatson.one_sub_iterate_markGenFun_zero_le_mul_pow (c := G.mult) Q.tsum_rows P⟩

/-- **The two-sided geometric bound on subcritical survival**: for a law with boundedly many
references per production whose mean matrix has a bounded Perron vector at eigenvalue `ρ < 1`, some
`0 < c₁` and `c₂ < ∞` have `c₁ ρ^n ≤ 1 − T_Q^n(0)(R) ≤ c₂ ρ^n` at every `n` and every rule `R`. -/
theorem exists_mul_pow_le_one_sub_iterate_generatingMap_zero (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius < 1) :
    ∃ c₁ c₂ : ℝ≥0∞, 0 < c₁ ∧ c₂ ≠ ⊤ ∧ ∀ n R,
      c₁ * P.radius ^ n ≤ 1 - (G.generatingMap Q.rows)^[n] 0 R ∧
        1 - (G.generatingMap Q.rows)^[n] 0 R ≤ c₂ * P.radius ^ n := by
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨c₁, hc₁, hlow⟩ := MultitypeGaltonWatson.exists_mul_pow_le_one_sub_iterate_markGenFun_zero
    (c := G.mult) Q.tsum_rows (bd := bd) (fun R p => hbd R p) P hρ
  obtain ⟨c₂, hc₂, hup⟩ := exists_one_sub_iterate_generatingMap_zero_le_mul_pow Q P
  exact ⟨c₁, c₂, hc₁, hc₂, fun n R => ⟨hlow n R, hup n R⟩⟩

/-- **The projected subcritical survival law**: for a law with boundedly many references per
production whose mean matrix has a bounded Perron vector `v` at eigenvalue `0 < ρ < 1`, and `uM_Q =
ρu` with `⟨u, v⟩ = 1`, some `κ ∈ (0, ∞)` has `⟨u, x_n⟩ / ρ^n → κ` and `⟨u, x_n⟩ ~ κ ρ^n`, with
`x_n = 1 − T_Q^n(0)`. -/
theorem tendsto_tsum_mul_one_sub_iterate_generatingMap_zero_div_pow (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ0 : P.radius ≠ 0) (hρ : P.radius < 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (hu1 : ∑' R, u R * P.vec R = 1) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ ≠ ⊤ ∧
      Tendsto (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)) / P.radius ^ n)
        atTop (𝓝 κ) ∧
      Asymptotics.IsEquivalent atTop
        (fun n => (∑' R, u R * (1 - (G.generatingMap Q.rows)^[n] 0 R)).toReal)
        (fun n => κ.toReal * P.radius.toReal ^ n) := by
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨hpos, htop, hlim⟩ :=
    MultitypeGaltonWatson.tendsto_tsum_mul_one_sub_iterate_markGenFun_zero_div_pow
      (c := G.mult) Q.tsum_rows (bd := bd) (fun R p => hbd R p) P hρ0 hρ hu hu1
  exact ⟨_, hpos, htop, hlim,
    MultitypeGaltonWatson.isEquivalent_tsum_mul_one_sub_iterate_markGenFun_zero
      (c := G.mult) Q.tsum_rows (bd := bd) (fun R p => hbd R p) P hρ0 hρ hu hu1⟩

end CountableSkeleton

end PricedGrammars
