/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.YaglomLaw
import PricedGrammars.Countable.ClassDKolmogorov

/-!
# Class D at spectral radius one: Yaglom's theorem

For a proper law `Q` of class D on a countable skeleton whose mean matrix `M_Q` has a bounded
Perron vector `v` at eigenvalue `1`, with `u` the left fixed vector of `M_Q` normalised by
`⟨u, v⟩ = 1`, this module reads Yaglom's theorem
(`MarkedGaltonWatson.tendsto_integral_cond_exp_neg_sum_generationVector_div_critical`,
`MarkedGaltonWatson.tendsto_integral_cond_generationVector_critical`) on the law of the
derivation tree (`CountableSkeleton.ProperLaw.productionArrayLaw`): given a node at depth `n`,
the `n`-th generation `Z_n` of a derivation from `R` (the count of the rules at depth `n`), scaled
by `1 / n`, is in the limit a random multiple `W u` of the left Perron vector, `W` exponential of
mean `B`.

## Main results

Throughout: countably many rules, `Q` a proper law with `G.IsClassD Q.rows`, `P` a bounded Perron
vector of `M_Q` with `P.radius = 1`, `u` with `uM_Q = u` and `Σ_R u_R v_R = 1`, and
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]` (`MarkedGaltonWatson.hessianOne` of the rows read as laws); test
functions `f` on the rules are bounded and nonnegative.

* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_integral_cond_exp_neg_sum_generationVector_div`
  — **the Laplace functional**:
  `𝔼_R[exp (−⟨Z_n, f⟩ / n) | a node at depth n] → 1 / (1 + B ⟨u, f⟩)`.
* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_integral_cond_generationVector` — **the
  joint law**: for finitely many test functions `f i`, the law of `(⟨Z_n, f i⟩ / n)_i` given a
  node at depth `n` converges weakly to the law of `(W ⟨u, f i⟩)_i`.
* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_cond_sum_generationVector_div_gt` — the
  exponential tail: for `⟨u, f⟩ > 0` and `x ≥ 0`,
  `Q_R(⟨Z_n, f⟩ > x n | a node at depth n) → exp (−x / (B ⟨u, f⟩))`.
* `PricedGrammars.CountableSkeleton.IsClassD.yaglom` — the Laplace functional and the joint law
  together.

## Modeling decisions

* `Z_n` is `MarkedGaltonWatson.generationVector G.mult n R` on the production array, and
  `⟨Z_n, f⟩ = Σ_S Z_n(S) f(S)`. The conditioning is Mathlib's `ProbabilityTheory.cond` on the
  event that generation `n` from `R` is nonempty (a node at depth `n`). A class-D law at spectral
  radius one finishes, so survival forever is a null event; "given survival" is read as given a
  node at depth `n`.
* The weak convergence of the joint law is stated against every bounded continuous function of
  the finitely many coordinates; the limit is the image of `ProbabilityTheory.expMeasure B⁻¹`
  (mean `B`) under `w ↦ w • (⟨u, f i⟩)_i`. A test function with `⟨u, f⟩ = 0` is allowed: its
  coordinate tends to `0` in law.
* The Perron pair is taken as hypotheses (`P`, `u`); the vector `v` is `P.vec`, read in `ℝ`. The
  irreducibility clause of class D is not used.

## Scope

* Only the critical case `P.radius = 1` is treated.
* The vector statement covers finitely many test functions at a time (the finite-dimensional
  laws of `Z_n / n`, the indicators of finitely many rules among them); weak convergence of
  `Z_n / n` on the space of all functions of the rules, and convergence in a norm on that space,
  are not stated.
* The constant `B` is stated through `MarkedGaltonWatson.hessianOne` of the production measures;
  its expression as a series over the productions is not written out here.

## Tags

class D, Yaglom's theorem, critical branching, countable skeleton, exponential limit law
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

/-- **Yaglom's Laplace functional on class D**: given a node at depth `n`, for a bounded test
function `f ≥ 0` on the rules, `𝔼_R[exp (−⟨Z_n, f⟩ / n) | a node at depth n] → 1 / (1 + B ⟨u, f⟩)`,
with `Z_n` the `n`-th generation of the derivation from `R` and `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. Here
`v` is a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with
`⟨u, v⟩ = 1`. -/
theorem IsClassD.tendsto_integral_cond_exp_neg_sum_generationVector_div [Countable V]
    {Q : G.ProperLaw} (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) {f : V → ℝ} (hf0 : ∀ S, 0 ≤ f S)
    (hfb : BddAbove (Set.range f)) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector G.mult n R ω).sum
        fun S k => (k : ℝ) * f S) / n) ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
      atTop (𝓝 (1 / (1 + (∑' S, (u S).toReal *
        hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2) *
          ∑' S, (u S).toReal * f S))) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  obtain ⟨F, hF⟩ := hfb
  have hK := meanMatrix_offspringLaw_mult Q
  exact tendsto_integral_cond_exp_neg_sum_generationVector_div_critical measurableChildren_mult
    hbd ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R hf0 (fun S => hF ⟨S, rfl⟩)

/-- **Yaglom's joint law on class D**: given a node at depth `n`, for finitely many bounded test
functions `f i ≥ 0` on the rules, the law of `(⟨Z_n, f i⟩ / n)_i` converges weakly to the law of
`(W ⟨u, f i⟩)_i`, `W` exponential of mean `B`: for every bounded continuous `Φ`,
`𝔼_R[Φ((⟨Z_n, f i⟩ / n)_i) | a node at depth n] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`. Here
`v` is a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with
`⟨u, v⟩ = 1`, and `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. -/
theorem IsClassD.tendsto_integral_cond_generationVector [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) {ι : Type*} [Finite ι] {f : ι → V → ℝ}
    (hf0 : ∀ i S, 0 ≤ f i S) (hfb : ∀ i, BddAbove (Set.range (f i)))
    (Φ : BoundedContinuousFunction (ι → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector G.mult n R ω).sum
        fun S k => (k : ℝ) * f i S) / n) ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
      atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
        ∂(expMeasure (∑' S, (u S).toReal *
          hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2)⁻¹))) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  have : Fintype ι := Fintype.ofFinite ι
  choose F hF using hfb
  have hK := meanMatrix_offspringLaw_mult Q
  exact tendsto_integral_cond_generationVector_critical measurableChildren_mult
    hbd ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R hf0 (F := ∑ i, F i)
    (fun i S => (hF i ⟨S, rfl⟩).trans (Finset.single_le_sum (f := F)
      (fun j _ => ((hf0 j S).trans (hF j ⟨S, rfl⟩))) (Finset.mem_univ i))) Φ

/-- **Yaglom's exponential tail on class D**: for a bounded test function `f ≥ 0` on the rules with
`⟨u, f⟩ > 0` and every `x ≥ 0`, `Q_R(⟨Z_n, f⟩ / n > x | a node at depth n) → exp (−x / (B ⟨u, f⟩))`.
Here `v` is a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u`
with `⟨u, v⟩ = 1`, and `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. -/
theorem IsClassD.tendsto_cond_sum_generationVector_div_gt [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) {f : V → ℝ} (hf0 : ∀ S, 0 ≤ f S)
    (hfb : BddAbove (Set.range f)) (hpos : 0 < ∑' S, (u S).toReal * f S) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
        {ω | x < ((generationVector G.mult n R ω).sum fun S k => (k : ℝ) * f S) / n}) atTop
      (𝓝 (Real.exp (-x / ((∑' S, (u S).toReal *
        hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2) *
          ∑' S, (u S).toReal * f S)))) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  obtain ⟨F, hF⟩ := hfb
  have hK := meanMatrix_offspringLaw_mult Q
  exact tendsto_cond_sum_generationVector_div_gt_critical measurableChildren_mult
    hbd ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R hf0 (fun S => hF ⟨S, rfl⟩) hpos hx

/-- **Yaglom's theorem on class D.** For a proper law `Q` of class D on a countable skeleton, a
bounded Perron vector `v` of `M_Q` at spectral radius one, `u` with `uM_Q = u`, `⟨u, v⟩ = 1`, and
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`: from every rule `R`, given a node at depth `n`,
(1) for every bounded test function `f ≥ 0` on the rules,
`𝔼_R[exp (−⟨Z_n, f⟩ / n) | a node at depth n] → 1 / (1 + B ⟨u, f⟩)`; and
(2) `Z_n / n → W u` in law in the sense of finitely many test functions jointly: for every finite
family of bounded test functions `f i ≥ 0` and every bounded continuous `Φ`,
`𝔼_R[Φ((⟨Z_n, f i⟩ / n)_i) | a node at depth n] → ∫ Φ(w (⟨u, f i⟩)_i) d(expMeasure B⁻¹)(w)`,
`W` exponential of mean `B`. -/
theorem IsClassD.yaglom [Countable V] {Q : G.ProperLaw} (hD : G.IsClassD Q.rows)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) :
    (∀ f : V → ℝ, (∀ S, 0 ≤ f S) → BddAbove (Set.range f) →
      Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (1 / (1 + (∑' S, (u S).toReal *
          hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2) *
            ∑' S, (u S).toReal * f S)))) ∧
    (∀ (ι : Type w) [Finite ι] (f : ι → V → ℝ), (∀ i S, 0 ≤ f i S) →
      (∀ i, BddAbove (Set.range (f i))) → ∀ Φ : BoundedContinuousFunction (ι → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f i S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
          ∂(expMeasure (∑' S, (u S).toReal *
            hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2)⁻¹)))) :=
  ⟨fun _ hf0 hfb => hD.tendsto_integral_cond_exp_neg_sum_generationVector_div P hρ hu huv R hf0
    hfb, fun _ _ _ hf0 hfb Φ => hD.tendsto_integral_cond_generationVector P hρ hu huv R hf0 hfb Φ⟩

end CountableSkeleton

end PricedGrammars
