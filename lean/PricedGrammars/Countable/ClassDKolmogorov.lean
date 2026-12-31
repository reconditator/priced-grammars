/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovExpansion
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenGenerations
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KolmogorovUniform

/-!
# Class D at spectral radius one: Kolmogorov's estimate and Kesten's limit

For a proper law `Q` of class D on a countable skeleton whose mean matrix `M_Q` has a bounded
Perron vector `v` at eigenvalue `1`, with `u` the left fixed vector of `M_Q` normalised by
`⟨u, v⟩ = 1`, this module reads the classical theorems
`MarkedGaltonWatson.tendstoUniformly_mul_one_sub_iterate_weightedGenFun`,
`MarkedGaltonWatson.tendsto_cond_generationVector_eq_critical` and their siblings on the law of the
derivation tree (`CountableSkeleton.ProperLaw.productionArrayLaw`): the probability that a
derivation from `R` has a node at depth `n` decays like `v_R / (n B)` uniformly in the rule, and
given a node at depth `n` the generations near the root and the root's production converge to
their `v`-size-biased laws.

## Main results

Throughout: countably many rules, `Q` a proper law with `G.IsClassD Q.rows`, `P` a bounded Perron
vector of `M_Q` with `P.radius = 1`, `u` with `uM_Q = u` and `Σ_R u_R v_R = 1`, and
`B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]` (`MarkedGaltonWatson.hessianOne` of the rows read as laws).

* `PricedGrammars.CountableSkeleton.IsClassD.tendstoUniformly_mul_one_sub_heightMass` —
  **Kolmogorov's estimate on class D**: `n · Q_R(a node at depth n) → v_R / B` uniformly in `R`.
* `PricedGrammars.CountableSkeleton.IsClassD.pos_tsum_mul_hessianOne` — `B > 0`.
* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_cond_generationVector_eq` — **Kesten's
  limit**: `Q_R(gen_k = j | a node at depth n) → ⟨j, v⟩ Q_R(gen_k = j) / v_R`.
* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_tsum_abs_cond_generationVector_sub` — the
  same in total variation over the count vectors `j`.
* `PricedGrammars.CountableSkeleton.IsClassD.tendsto_cond_root_eq` — **the root**: given a node at
  depth `n` the root's production tends to `p ↦ Q(p|R) Σ_S c_p(S) v_S / v_R`.

## Modeling decisions

* `Q_R(a node at depth n)` is `1 − heightMass Q.rows n R` (height counted in nodes), read in `ℝ`;
  it is the probability that generation `n` of the derivation tree from `R` is nonempty
  (`CountableSkeleton.productionArrayLaw_generation_eq_empty`).
* The conditional laws are those of the production array given that generation `n` from `R` is
  nonempty (Mathlib's `ProbabilityTheory.cond`); a class-D law at spectral radius one finishes, so
  these are the laws given a node at depth `n` among the finished derivations.
* The Perron pair is taken as hypotheses (`P`, `u`); the vector `v` is `P.vec`, read in `ℝ`.
* The irreducibility clause of class D is not used.

## Scope

* Only the critical case `P.radius = 1` is treated.
* Only the generations and the root's production are treated; the tree-level form of Kesten's
  theorem (a spine) is not stated.
* The constant `B` is stated through `MarkedGaltonWatson.hessianOne` of the production measures;
  its expression as a series over the productions is not written out here.

## Tags

class D, Kolmogorov's estimate, Kesten's tree, critical branching, countable skeleton
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- The hypotheses of the classical theorems carried by class D: bounded offspring counts, the
Doeblin condition and the finishing floor, read on the production array. -/
theorem IsClassD.exists_degree_le_isDoeblin_floor {Q : G.ProperLaw} (hD : G.IsClassD Q.rows) :
    (∃ bd : ℕ, ∀ R (p : G.Production R), (G.mult R p).degree ≤ bd) ∧
    (∃ (n : ℕ) (c : ℝ≥0∞) (𝔡 : PMF V),
      (MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure)).IsDoeblin
        n c 𝔡) ∧
    ∃ (m : ℕ) (q : ℝ≥0∞), 0 < q ∧
      ∀ R, q ≤ (weightedGenFun G.mult Q.productionMeasure 1)^[m] 0 R := by
  obtain ⟨-, -, ⟨bd, hbd⟩, ⟨m, q, hq, hfl⟩, ⟨n, c, 𝔡, hDn⟩⟩ := hD
  refine ⟨⟨bd, fun R p => hbd R p⟩, ⟨n, c, 𝔡, by rwa [meanMatrix_offspringLaw_mult]⟩,
    ⟨m, q, hq, fun R => ?_⟩⟩
  rw [weightedGenFun_mult_one, ← heightMass_eq_iterate]
  exact hfl R

/-- **Kolmogorov's estimate on class D** (uniform in the rule):
`n · Q_R(a node at depth n) → v_R / B` uniformly in `R`, `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v]`. Here `v` is
a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with
`⟨u, v⟩ = 1`. -/
theorem IsClassD.tendstoUniformly_mul_one_sub_heightMass [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) :
    TendstoUniformly (fun (n : ℕ) R => (n : ℝ) * (1 - (G.heightMass Q.rows n R).toReal))
      (fun R => (P.vec R).toReal / ∑' S, (u S).toReal *
        hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2) atTop := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε _ => Eventually.of_forall fun _ R => isEmptyElim R
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  have h := (tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq measurableChildren_mult
    hbd (meanMatrix_offspringLaw_mult Q) P hρ (by rwa [meanMatrix_offspringLaw_mult] at hDn)
    hfloor hu huv).2
  simp only [weightedGenFun_mult_one, ← heightMass_eq_iterate] at h
  exact h

/-- **The curvature constant of class D is positive**: `B = ½ Σ_S u_S 𝔉″_S(𝟙)[v, v] > 0`. Here `v`
is a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with
`⟨u, v⟩ = 1`. -/
theorem IsClassD.pos_tsum_mul_hessianOne [Countable V] [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) :
    0 < ∑' S, (u S).toReal *
      hessianOne G.mult Q.productionMeasure (fun T => (P.vec T).toReal) S / 2 := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  exact (tendstoUniformly_mul_one_sub_iterate_weightedGenFun_of_eq measurableChildren_mult
    hbd (meanMatrix_offspringLaw_mult Q) P hρ (by rwa [meanMatrix_offspringLaw_mult] at hDn)
    hfloor hu huv).1

/-- **Kesten's limit on class D** (pointwise): given a node at depth `n`, generation `k` of the
derivation from `R` has in the limit the `v`-size-biased law,
`Q_R(gen_k = j | a node at depth n) → ⟨j, v⟩ Q_R(gen_k = j) / v_R`. Here `v` is a bounded Perron
vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with `⟨u, v⟩ = 1`. -/
theorem IsClassD.tendsto_cond_generationVector_eq [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) (k : ℕ) (j : V →₀ ℕ) :
    Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
        {ω | generationVector G.mult k R ω = j}) atTop
      (𝓝 ((j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
        Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
          (P.vec R).toReal)) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  have hK := meanMatrix_offspringLaw_mult Q
  exact tendsto_cond_generationVector_eq_critical measurableChildren_mult hbd
    ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R k j

/-- **Kesten's limit on class D in total variation**: under the hypotheses of
`PricedGrammars.CountableSkeleton.IsClassD.tendsto_cond_generationVector_eq`,
`Σ_j |Q_R(gen_k = j | a node at depth n) − ⟨j, v⟩ Q_R(gen_k = j) / v_R| → 0`. -/
theorem IsClassD.tendsto_tsum_abs_cond_generationVector_sub [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) (k : ℕ) :
    Tendsto (fun n => ∑' j : V →₀ ℕ,
        |(Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
          {ω | generationVector G.mult k R ω = j} -
          (j.sum fun S i => (i : ℝ) * (P.vec S).toReal) *
            Q.productionArrayLaw.real {ω | generationVector G.mult k R ω = j} /
              (P.vec R).toReal|) atTop (𝓝 0) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  have hK := meanMatrix_offspringLaw_mult Q
  exact tendsto_tsum_abs_cond_generationVector_sub_critical measurableChildren_mult hbd
    ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R k

/-- **The root of Kesten's tree on class D**: given a node at depth `n`, the root's production of a
derivation from `R` tends to the size-biased production law `p ↦ Q(p|R) Σ_S c_p(S) v_S / v_R`. Here
`v` is a bounded Perron vector of the mean matrix `M_Q` with eigenvalue `1`, and `u M_Q = u` with
`⟨u, v⟩ = 1`. -/
theorem IsClassD.tendsto_cond_root_eq [Countable V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : NonnegKernel.transpose (G.meanMatrix Q.rows) • u = u)
    (huv : ∑' R, u R * P.vec R = 1) (R : V) (p : G.Production R) :
    Tendsto (fun n => (Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}]).real
        {ω | ω [] R = p}) atTop
      (𝓝 ((Q.rows R p).toReal * ((G.mult R p).sum fun S i => (i : ℝ) * (P.vec S).toReal) /
        (P.vec R).toReal)) := by
  obtain ⟨⟨bd, hbd⟩, ⟨n, c, 𝔡, hDn⟩, hfloor⟩ := hD.exists_degree_le_isDoeblin_floor
  have hK := meanMatrix_offspringLaw_mult Q
  have h := tendsto_cond_root_mem_critical measurableChildren_mult hbd
    ⟨P.radius, P.vec, by rw [hK]; exact P.eq, P.lower, P.upper⟩ hρ hDn hfloor
    (by rw [hK]; exact hu) huv R (A := {p}) (measurableSet_singleton p)
  rw [integral_singleton, measureReal_def, ProperLaw.productionMeasure_singleton,
    smul_eq_mul] at h
  exact h

end CountableSkeleton

end PricedGrammars
