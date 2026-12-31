/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FixedPointDichotomy
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumDirection
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumWeightedL1
import PricedGrammars.Countable.ClassTTrichotomy

/-!
# Harris's and Kesten–Stigum's theorems in class D

For a law `Q` on a countable skeleton, read on the law of its derivation trees, finished or not
(`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`), with a bounded Perron vector
`M_Q v = ρ v` of its mean matrix, write `Z_n` for the `n`-th generation of the derivation from
`R` and `W` for the limit of the additive martingale `W_n = ⟨Z_n, v⟩ / ρ ^ n`. This module reads
the countable-type theorems of the marked branching process on the grammar: above Perron root one
the martingale, its limit, its mean and Harris's variance series; the fixed points of the tree
system; the zero set of `W`; and the direction `Z_n / ρ ^ n → W u` with `u M_Q = ρ u`,
`⟨u, v⟩ = 1`, coordinatewise, against bounded test functions and in the `ℓ¹` distance
`∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)|`, almost surely and in mean square. At Perron root at most
one, under a finishing floor, `𝟙` is the only fixed point.

## Main results

* `PricedGrammars.CountableSkeleton.harris_sum_generation_div_mult` — under boundedly many
  references per production and a bounded Perron vector with `ρ > 1`: `W_n` is a martingale of mean
  `v(R)` converging almost surely and in `L²` to `W ≥ 0`, `𝔼 W = v(R)`, and
  `Var W = ∑_k ρ^{-2(k+1)} ∑_T M_Q^k(R, T) σ²_T`, `σ²_T = ∑_p Q(p|T) ⟨c_p, v⟩² - (ρ v(T))²` the
  variance of `⟨c_p, v⟩` under the row at `T`.
* `PricedGrammars.CountableSkeleton.setOf_isTreeSystemFixedPoint_eq_of_isDoeblin` — under
  boundedly many references per production, an irreducible mean matrix with a Doeblin condition and
  a finishing floor, the fixed points of the tree system in `[0, 1]^V` are exactly `𝟙` and `q`, at
  every Perron root.
* `PricedGrammars.CountableSkeleton.setOf_isTreeSystemFixedPoint_eq_one_of_radius_le_one` — for
  a finite eigenvector `M_Q v = ρ v`, `v ≥ a > 0`, with `ρ ≤ 1` and a finishing floor, `𝟙` is the
  only fixed point.
* `PricedGrammars.CountableSkeleton.limitProcess_sum_generation_div_eq_zero_mult` — under
  boundedly many references per production (or a bounded second moment of the number of references),
  a bounded Perron vector with `ρ > 1`: `{W = 0}` is the event that the
  derivation finishes, up to a null set, so `Q_R(W = 0) = q_R` and `W > 0` almost surely when it
  does not finish.
* `PricedGrammars.CountableSkeleton.HasFinishingFloor.exists_le_measureReal_extinct` — a
  finishing floor as a positive real floor on the probabilities that the derivation finishes.
* `PricedGrammars.CountableSkeleton.tendsto_generationVector_div_mult` — under boundedly many
  references per production, a bounded Perron vector with `ρ > 1`, a Doeblin condition and `u M_Q =
  ρ u`, `⟨u, v⟩ = 1`: `Z_n / ρ ^ n → W u` almost surely at every rule simultaneously and in mean
  square at each rule, `⟨Z_n, f⟩ / ρ ^ n → W ⟨u, f⟩` almost surely and in mean square for every `f ≤
  B < ∞`, and `∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)| → 0` almost surely and in mean square.
* `PricedGrammars.CountableSkeleton.IsClassD.harris_kestenStigum` — the above for a law of class D,
  in one statement, with a bounded Perron vector `v` and a left eigenvector `u` as above: at `ρ > 1`
  the martingale and its variance, the fixed points `𝟙` and `0 < q < 𝟙`, the zero set of `W` and the
  direction; at `ρ ≤ 1` the single fixed point `𝟙`.

## Modeling decisions

* The law enters through its rows; the derivation tree of `Q` is the marked branching process
  with the rows as offspring laws and the reference multisets as children's counts
  (`PricedGrammars.CountableSkeleton.meanMatrix_offspringLaw_mult`,
  `PricedGrammars.CountableSkeleton.weightedGenFun_mult_one`), and the bounded Perron vector of
  the grammar's mean matrix is read as one of the marked mean matrix with the same fields.
* `q` is `PricedGrammars.CountableSkeleton.extinctionVector`, the finishing probabilities, which
  are the probabilities that the derivation tree is finite
  (`PricedGrammars.CountableSkeleton.productionArrayLaw_extinct`).
* `u` is a hypothesis: a left eigenvector of the mean matrix at `ρ` with `⟨u, v⟩ = 1`; under the
  Doeblin condition it exists and is unique
  (`NonnegKernel.BoundedPerronVector.exists_transpose_smul_eq`,
  `NonnegKernel.BoundedPerronVector.eq_of_transpose_smul_eq`).
* Mean squares are lower integrals in `[0, ∞]`; the `ℓ¹` distance `∑_S v(S) |…|` is a series in
  `[0, ∞]`. The factors `v(S)` lie between two positive constants, so it is within constant
  factors of the plain `ℓ¹` distance.

## Scope

* Each component theorem carries only the hypotheses its proof uses: the martingale and the
  variance use neither irreducibility, the Doeblin condition nor the floor; the fixed-point
  dichotomy uses no Perron vector; `𝟙` alone at `ρ ≤ 1` uses neither boundedly many references per
  production, the Doeblin condition nor irreducibility; the direction uses neither irreducibility
  nor the floor.
* The direction is not stated without the Doeblin condition, and boundedly many references per
  production are a hypothesis of the direction and the variance (no second-moment form).
* No relative statement `Z_n(S) / (ρ ^ n u(S)) → W` uniform in `S` is made.

## Tags

countable skeleton, class D, Kesten–Stigum theorem, Harris's theorem, martingale, fixed point,
Perron vector, Doeblin condition
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- A finishing floor gives a positive finite real floor on the finishing probabilities as
probabilities of the derivation tree's events. -/
theorem HasFinishingFloor.exists_le_measureReal_extinct {Q : G.ProperLaw}
    (hT3 : G.HasFinishingFloor Q.rows) :
    ∃ q : ℝ, 0 < q ∧ ∀ S, q ≤ Q.productionArrayLaw.real (Extinct G.mult S) := by
  obtain ⟨c, hc, hfloor⟩ := hT3.exists_le_extinctionVector
  refine ⟨(min c 1).toReal, ENNReal.toReal_pos (lt_min hc one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)), fun S => ?_⟩
  exact toReal_le_measureReal_extinct Q (fun S => (min_le_left _ _).trans (hfloor S)) S

/-- **The fixed points of the tree system under a Doeblin condition**: for a law on a skeleton
with boundedly many references per production whose mean matrix is irreducible and satisfies a
Doeblin condition, and with a finishing floor, the fixed points of the tree system in `[0, 1]^V` are
exactly `𝟙` and the finishing probabilities `q`, whatever the Perron root. -/
theorem setOf_isTreeSystemFixedPoint_eq_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {n : ℕ} {c : ℝ≥0∞}
    {𝔡 : PMF V} (hD : (G.meanMatrix Q.rows).IsDoeblin n c 𝔡)
    (hT3 : G.HasFinishingFloor Q.rows) :
    {s | G.IsTreeSystemFixedPoint Q.rows s} = {1, G.extinctionVector Q.rows} := by
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨q, hq, hfloor⟩ := hT3.exists_le_measureReal_extinct
  have h := MarkedGaltonWatson.setOf_fixedPoint_eq Q.productionMeasure measurableChildren_mult
    (bd := bd) (fun R p => hbd R p) (by rw [meanMatrix_offspringLaw_mult]; exact hirr)
    (by rw [meanMatrix_offspringLaw_mult]; exact hD) hq hfloor
  rw [weightedGenFun_mult_one] at h
  have he : (fun R => markArrayLaw Q.productionMeasure (Extinct G.mult R)) =
      G.extinctionVector Q.rows := funext fun R => productionArrayLaw_extinct Q R
  rw [he] at h
  exact h

/-- **`𝟙` is the only fixed point at Perron root at most one**: for a law whose mean matrix has a
finite eigenvector `M_Q v = ρ v` with `v ≥ a > 0` and `ρ ≤ 1`, and with a finishing floor, the
only fixed point of the tree system in `[0, 1]^V` is `𝟙`. -/
theorem setOf_isTreeSystemFixedPoint_eq_one_of_radius_le_one [Countable V] (Q : G.ProperLaw)
    {v : V → ℝ≥0∞} {ρ : ℝ≥0∞} (hv : G.meanMatrix Q.rows • v = ρ • v) (hvtop : ∀ S, v S ≠ ⊤)
    {a : ℝ≥0∞} (ha : 0 < a) (hva : ∀ S, a ≤ v S) (hρ : ρ ≤ 1)
    (hT3 : G.HasFinishingFloor Q.rows) :
    {s | G.IsTreeSystemFixedPoint Q.rows s} = {1} := by
  obtain ⟨q, hq, hfloor⟩ := hT3.exists_le_measureReal_extinct
  have hv' : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • v =
      ρ • v := by rw [meanMatrix_offspringLaw_mult]; exact hv
  ext s
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have h2 : weightedGenFun G.mult Q.productionMeasure 1 s = s := by
      rw [weightedGenFun_mult_one]; exact hs.2
    exact MarkedGaltonWatson.eq_one_of_fixedPoint_of_radius_le_one Q.productionMeasure
      measurableChildren_mult hv' hvtop ha hva hρ hq hfloor hs.1 h2
  · rw [Set.mem_singleton_iff.1 hs]
    have h1 := isTreeSystemFixedPoint_extinctionVector Q
    have hq1 : G.extinctionVector Q.rows = 1 := by
      have h2 : weightedGenFun G.mult Q.productionMeasure 1 (G.extinctionVector Q.rows) =
          G.extinctionVector Q.rows := by
        rw [weightedGenFun_mult_one]; exact h1.2
      exact MarkedGaltonWatson.eq_one_of_fixedPoint_of_radius_le_one Q.productionMeasure
        measurableChildren_mult hv' hvtop ha hva hρ hq hfloor h1.1 h2
    rw [← hq1]
    exact h1

/-- **Harris's theorem on the derivation tree**: for a law on a skeleton with boundedly many
references per production whose mean matrix has a bounded Perron vector `M_Q v = ρ v` with `ρ > 1`,
the additive martingale `W_n = ⟨Z_n, v⟩ / ρ ^ n` of the derivation from `R` is a martingale of mean
`v(R)`, converging almost surely and in `L²` to a limit `W ≥ 0` with `𝔼 W = v(R)` and
`Var W = ∑_k ρ^{-2(k+1)} ∑_T M_Q^k(R, T) σ²_T`, where
`σ²_T = ∑_p Q(p|T) ⟨c_p, v⟩² - (ρ v(T))²` is the variance of `⟨c_p, v⟩` under the row at `T`. -/
theorem harris_sum_generation_div_mult [Countable V] (Q : G.ProperLaw) (hb : G.HasBoundedRefs)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius) (R : V) :
    Martingale (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
        P.radius ^ n).toReal) filtration Q.productionArrayLaw ∧
      (∀ n, ∫ ω, ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal
        ∂Q.productionArrayLaw = (P.vec R).toReal) ∧
      (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ((∑ u ∈ generation G.mult n R ω,
        P.vec (typeAt R u)) / P.radius ^ n).toReal) atTop (𝓝 (filtration.limitProcess
          (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
            P.radius ^ n).toReal) Q.productionArrayLaw ω))) ∧
      Tendsto (fun n => eLpNorm
        ((fun ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal) -
          filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
            P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw) 2
            Q.productionArrayLaw) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂Q.productionArrayLaw, 0 ≤ filtration.limitProcess (fun n ω =>
        ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
          Q.productionArrayLaw ω) ∧
      ∫ ω, filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
        P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw ω
          ∂Q.productionArrayLaw = (P.vec R).toReal ∧
      HasSum (fun k => (∑' T, ((G.meanMatrix Q.rows ^ k) R T).toReal *
          ((∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal -
            (P.radius * P.vec T).toReal ^ 2)) / P.radius.toReal ^ (2 * (k + 1)))
        (Var[filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
          P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw;
            Q.productionArrayLaw]) := by
  have hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows := Or.inl hb
  have hρtop := radius_ne_top_of_boundedPerronVector Q P hT2 R
  have hρ0 : P.radius ≠ 0 := (zero_lt_one.trans h1).ne'
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  obtain ⟨bd, hbd⟩ := hb
  let Pf : (MultitypeGaltonWatson.meanKernel
      (offspringLaw G.mult Q.productionMeasure)).BoundedPerronVector :=
    ⟨P.radius, P.vec, hv, P.lower, P.upper⟩
  have hae := ae_tendsto_limitProcess_sum_generation_div Q.productionMeasure
    measurableChildren_mult hv P.vec_ne_top hρ0 hρtop R
  refine ⟨martingale_sum_generation_div Q.productionMeasure measurableChildren_mult hv
      P.vec_ne_top hρ0 hρtop R,
    fun n => integral_sum_generation_div Q.productionMeasure measurableChildren_mult hv
      P.vec_ne_top hρ0 hρtop n R, hae,
    tendsto_eLpNorm_sum_generation_div_sub_limitProcess_mult Q P h1 hT2 R, ?_,
    integral_limitProcess_sum_generation_div_mult Q P h1 hT2 R, ?_⟩
  · filter_upwards [hae] with ω hω
    exact ge_of_tendsto' hω fun n => ENNReal.toReal_nonneg
  · have h := hasSum_variance_limitProcess_sum_generation_div Q.productionMeasure
      measurableChildren_mult (bd := bd) (fun R p => hbd R p) Pf h1 R
    simp only [Pf, meanMatrix_offspringLaw_mult, ProperLaw.lintegral_productionMeasure] at h
    exact h

/-- **The zero set of Harris's limit is finishing**: for a law whose mean matrix has a bounded
Perron vector with `ρ > 1`, under boundedly many references per production (or a bounded second
moment of the number of references), the limit `W` of the additive martingale of the derivation from
`R` vanishes exactly on the event that the derivation finishes, up to a null
set; hence `Q_R(W = 0) = q_R`, and `W > 0` almost surely on the event that the derivation does not
finish. -/
theorem limitProcess_sum_generation_div_eq_zero_mult [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius)
    (hT2 : G.HasBoundedRefs ∨ G.HasBoundedRefCountSecondMoment Q.rows) (R : V) :
    {ω | filtration.limitProcess (fun n ω =>
        ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
          Q.productionArrayLaw ω = 0} =ᵐ[Q.productionArrayLaw] (Extinct G.mult R : Set _) ∧
    Q.productionArrayLaw {ω | filtration.limitProcess (fun n ω =>
        ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
          Q.productionArrayLaw ω = 0} = G.extinctionVector Q.rows R ∧
      ∀ᵐ ω ∂Q.productionArrayLaw, ω ∉ Extinct G.mult R → 0 < filtration.limitProcess
        (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
          P.radius ^ n).toReal) Q.productionArrayLaw ω := by
  have hρtop := radius_ne_top_of_boundedPerronVector Q P hT2 R
  have hρ0 : P.radius ≠ 0 := (zero_lt_one.trans h1).ne'
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  have hZ := limitProcess_sum_generation_div_eq_zero_ae_eq_extinct_mult Q P h1 hT2 R
  refine ⟨hZ, (measure_congr hZ).trans (productionArrayLaw_extinct Q R), ?_⟩
  filter_upwards [ae_tendsto_limitProcess_sum_generation_div Q.productionMeasure
    measurableChildren_mult hv P.vec_ne_top hρ0 hρtop R, hZ] with ω hω hZω hext
  have h0 := ge_of_tendsto' hω fun n => ENNReal.toReal_nonneg
  exact lt_of_le_of_ne h0 fun h => hext (cast hZω h.symm)

/-- **Kesten–Stigum's direction on the derivation tree**: for a law on a skeleton with boundedly
many references per production whose mean matrix has a bounded Perron vector `M_Q v = ρ v` with `ρ >
1` and satisfies a Doeblin condition, and a left eigenvector `u M_Q = ρ u` with `⟨u, v⟩ = 1`,
writing `W` for the limit of the additive martingale of the derivation from `R`: almost surely
`Z_n(S) / ρ ^ n → W u(S)` at every rule `S`; in mean square at each rule; for every `f ≤ B < ∞`,
`⟨Z_n, f⟩ / ρ ^ n → W ⟨u, f⟩` almost surely and in mean square; and the `ℓ¹` distance
`∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)|` tends to `0` almost surely and in mean square. -/
theorem tendsto_generationVector_div_mult [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (P : (G.meanMatrix Q.rows).BoundedPerronVector)
    (h1 : 1 < P.radius) {nD : ℕ} {cD : ℝ≥0∞} {𝔡 : PMF V}
    (hD : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (huv : ∑' S, u S * P.vec S = 1) (R : V) :
    (∀ᵐ ω ∂Q.productionArrayLaw, ∀ S, Tendsto
      (fun n => (generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n) atTop
      (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
        P.vec (typeAt R x)) / P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal))) ∧
    (∀ S, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (((generationVector G.mult n R ω S : ℝ) /
        P.radius.toReal ^ n - filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
          P.vec (typeAt R x)) / P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal) ^ 2)
        ∂Q.productionArrayLaw) atTop (𝓝 0)) ∧
    (∀ (f : V → ℝ≥0∞) (B : ℝ≥0∞), B ≠ ⊤ → (∀ S, f S ≤ B) →
      (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
        (fun n => ((∑ x ∈ generation G.mult n R ω, f (typeAt R x)) / P.radius ^ n).toReal) atTop
        (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
          P.vec (typeAt R x)) / P.radius ^ n).toReal) Q.productionArrayLaw ω *
            (∑' S, u S * f S).toReal))) ∧
      Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation G.mult n R ω,
        f (typeAt R x)) / P.radius ^ n).toReal - filtration.limitProcess (fun n ω =>
          ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) / P.radius ^ n).toReal)
            Q.productionArrayLaw ω * (∑' S, u S * f S).toReal) ^ 2) ∂Q.productionArrayLaw)
        atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ∑' S, P.vec S * ENNReal.ofReal
      |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
          P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) atTop (𝓝 0)) ∧
    Tendsto (fun n => ∫⁻ ω, (∑' S, P.vec S * ENNReal.ofReal
      |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
          P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) ^ 2
        ∂Q.productionArrayLaw) atTop (𝓝 0) := by
  have hv : MultitypeGaltonWatson.meanKernel (offspringLaw G.mult Q.productionMeasure) • P.vec =
      P.radius • P.vec := by rw [meanMatrix_offspringLaw_mult]; exact P.eq
  obtain ⟨bd, hbd⟩ := hb
  let Pf : (MultitypeGaltonWatson.meanKernel
      (offspringLaw G.mult Q.productionMeasure)).BoundedPerronVector :=
    ⟨P.radius, P.vec, hv, P.lower, P.upper⟩
  have hD' : (MultitypeGaltonWatson.meanKernel
      (offspringLaw G.mult Q.productionMeasure)).IsDoeblin nD cD 𝔡 := by
    rw [meanMatrix_offspringLaw_mult]; exact hD
  have hu' : (MultitypeGaltonWatson.meanKernel
      (offspringLaw G.mult Q.productionMeasure)).transpose • u = P.radius • u := by
    rw [meanMatrix_offspringLaw_mult]; exact hu
  have hbd' : ∀ R p, (G.mult R p).degree ≤ bd := fun R p => hbd R p
  exact ⟨ae_tendsto_generationVector_div Q.productionMeasure measurableChildren_mult hbd' Pf h1
      hD' hu' huv R,
    fun S => tendsto_lintegral_sq_generationVector_div_sub Q.productionMeasure
      measurableChildren_mult hbd' Pf h1 hD' hu' huv R S,
    fun f B hB hfB => ⟨ae_tendsto_sum_generation_div Q.productionMeasure measurableChildren_mult
        hbd' Pf h1 hD' hu' huv hB hfB R,
      tendsto_lintegral_sq_sum_generation_div_sub Q.productionMeasure measurableChildren_mult
        hbd' Pf h1 hD' hu' huv hB hfB R⟩,
    ae_tendsto_tsum_mul_abs_generationVector_div_sub Q.productionMeasure measurableChildren_mult
      hbd' Pf h1 hD' hu' huv R,
    tendsto_lintegral_sq_tsum_mul_abs_generationVector_div_sub Q.productionMeasure
      measurableChildren_mult hbd' Pf h1 hD' hu' huv R⟩

/-- **Harris's and Kesten–Stigum's theorems in class D**: for a law of class D, a bounded Perron
vector `M_Q v = ρ v` of its mean matrix and a left eigenvector `u M_Q = ρ u` with `⟨u, v⟩ = 1`: if
`ρ > 1`, then at every rule `R` the conclusions of
`PricedGrammars.CountableSkeleton.harris_sum_generation_div_mult` (the martingale, its limit `W`,
`𝔼 W = v(R)` and Harris's variance series) hold, the fixed points of the tree system in `[0, 1]^V`
are exactly `𝟙` and `q`, with `0 < q < 𝟙` at every rule, the zero set of `W` is finishing
(`PricedGrammars.CountableSkeleton.limitProcess_sum_generation_div_eq_zero_mult`), and the direction
`Z_n / ρ ^ n → W u` holds coordinatewise, for bounded test functions and in the `ℓ¹` distance
`∑_S v(S) |Z_n(S) / ρ ^ n - W u(S)|`, almost surely and in mean square
(`PricedGrammars.CountableSkeleton.tendsto_generationVector_div_mult`); if `ρ ≤ 1`, `𝟙` is the only
fixed point. -/
theorem IsClassD.harris_kestenStigum [Countable V] {Q : G.ProperLaw} (hQ : G.IsClassD Q.rows)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = P.radius • u)
    (huv : ∑' S, u S * P.vec S = 1) :
    (1 < P.radius →
      (∀ R : V,
        Martingale (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
            P.radius ^ n).toReal) filtration Q.productionArrayLaw ∧
          (∀ n, ∫ ω, ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal
            ∂Q.productionArrayLaw = (P.vec R).toReal) ∧
          (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ((∑ u ∈ generation G.mult n R ω,
            P.vec (typeAt R u)) / P.radius ^ n).toReal) atTop (𝓝 (filtration.limitProcess
              (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
                P.radius ^ n).toReal) Q.productionArrayLaw ω))) ∧
          Tendsto (fun n => eLpNorm
            ((fun ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
              P.radius ^ n).toReal) - filtration.limitProcess (fun n ω =>
                ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
                  Q.productionArrayLaw) 2
                Q.productionArrayLaw) atTop (𝓝 0) ∧
          (∀ᵐ ω ∂Q.productionArrayLaw, 0 ≤ filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
              Q.productionArrayLaw ω) ∧
          ∫ ω, filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
            P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw ω
              ∂Q.productionArrayLaw = (P.vec R).toReal ∧
          HasSum (fun k => (∑' T, ((G.meanMatrix Q.rows ^ k) R T).toReal *
              ((∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal -
                (P.radius * P.vec T).toReal ^ 2)) / P.radius.toReal ^ (2 * (k + 1)))
            (Var[filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
              P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw;
                Q.productionArrayLaw])) ∧
      {s | G.IsTreeSystemFixedPoint Q.rows s} = {1, G.extinctionVector Q.rows} ∧
      (∀ R, 0 < G.extinctionVector Q.rows R ∧ G.extinctionVector Q.rows R < 1) ∧
      (∀ R : V,
        {ω | filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
              Q.productionArrayLaw ω = 0} =ᵐ[Q.productionArrayLaw] (Extinct G.mult R : Set _) ∧
        Q.productionArrayLaw {ω | filtration.limitProcess (fun n ω =>
            ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) / P.radius ^ n).toReal)
              Q.productionArrayLaw ω = 0} = G.extinctionVector Q.rows R ∧
          ∀ᵐ ω ∂Q.productionArrayLaw, ω ∉ Extinct G.mult R → 0 < filtration.limitProcess
            (fun n ω => ((∑ u ∈ generation G.mult n R ω, P.vec (typeAt R u)) /
              P.radius ^ n).toReal) Q.productionArrayLaw ω) ∧
      (∀ R : V,
        (∀ᵐ ω ∂Q.productionArrayLaw, ∀ S, Tendsto
          (fun n => (generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n) atTop
          (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
            P.vec (typeAt R x)) / P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal))) ∧
        (∀ S, Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (((generationVector G.mult n R ω S : ℝ) /
            P.radius.toReal ^ n - filtration.limitProcess (fun n ω =>
              ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) / P.radius ^ n).toReal)
                Q.productionArrayLaw ω * (u S).toReal) ^ 2)
            ∂Q.productionArrayLaw) atTop (𝓝 0)) ∧
        (∀ (f : V → ℝ≥0∞) (B : ℝ≥0∞), B ≠ ⊤ → (∀ S, f S ≤ B) →
          (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto
            (fun n => ((∑ x ∈ generation G.mult n R ω, f (typeAt R x)) / P.radius ^ n).toReal) atTop
            (𝓝 (filtration.limitProcess (fun n ω => ((∑ x ∈ generation G.mult n R ω,
              P.vec (typeAt R x)) / P.radius ^ n).toReal) Q.productionArrayLaw ω *
                (∑' S, u S * f S).toReal))) ∧
          Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((((∑ x ∈ generation G.mult n R ω,
            f (typeAt R x)) / P.radius ^ n).toReal - filtration.limitProcess (fun n ω =>
              ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) / P.radius ^ n).toReal)
                Q.productionArrayLaw ω * (∑' S, u S * f S).toReal) ^ 2) ∂Q.productionArrayLaw)
            atTop (𝓝 0)) ∧
        (∀ᵐ ω ∂Q.productionArrayLaw, Tendsto (fun n => ∑' S, P.vec S * ENNReal.ofReal
          |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
            (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
              P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) atTop (𝓝 0)) ∧
        Tendsto (fun n => ∫⁻ ω, (∑' S, P.vec S * ENNReal.ofReal
          |(generationVector G.mult n R ω S : ℝ) / P.radius.toReal ^ n - filtration.limitProcess
            (fun n ω => ((∑ x ∈ generation G.mult n R ω, P.vec (typeAt R x)) /
              P.radius ^ n).toReal) Q.productionArrayLaw ω * (u S).toReal|) ^ 2
            ∂Q.productionArrayLaw) atTop (𝓝 0))) ∧
    (P.radius ≤ 1 → {s | G.IsTreeSystemFixedPoint Q.rows s} = {1}) := by
  obtain ⟨hirr, -, hb, hT3, nD, cD, 𝔡, hD⟩ := hQ
  obtain ⟨a, ha, hva⟩ := P.lower
  obtain ⟨c, hc, hfloor⟩ := hT3.exists_le_extinctionVector
  refine ⟨fun h1 => ⟨fun R => harris_sum_generation_div_mult Q hb P h1 R,
      setOf_isTreeSystemFixedPoint_eq_of_isDoeblin Q hb hirr hD hT3,
      fun R => ⟨hc.trans_le (hfloor R),
        (one_lt_radius_iff_extinctionVector_lt_one Q P (Or.inl hb) hT3 R).1 h1⟩,
      fun R => limitProcess_sum_generation_div_eq_zero_mult Q P h1 (Or.inl hb) R,
      fun R => tendsto_generationVector_div_mult Q hb P h1 hD hu huv R⟩,
    fun h1 => setOf_isTreeSystemFixedPoint_eq_one_of_radius_le_one Q P.eq P.vec_ne_top
      (ENNReal.coe_pos.2 ha) hva h1 hT3⟩

end CountableSkeleton

end PricedGrammars
