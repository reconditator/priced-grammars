/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ManyToOne
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.AdditiveMartingale
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FiniteTypeExtinction
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KestenStigumDirection

/-!
# The additive martingale at a bounded Perron vector; the finite tree of the offspring vectors

At a marked branching process with a bound on the offspring counts the eigenvalue of a bounded
Perron vector is finite, so the additive martingale of the vector converges almost surely when that
eigenvalue is not `0`. The number `∫ ⟨c, v⟩² dμ_T − (ρ v_T)²` is the variance of `⟨c, v⟩` under the
mark law. For the process whose marks are its offspring vectors the extinction vector is the
probability that the tree is finite.

## Main results

* `MarkedGaltonWatson.ae_tendsto_limitProcess_boundedPerronVector` — under the bound `bd` on the
  offspring counts, from every root type `ρ^{−n} Σ_{x in generation n} v(type x)` converges almost
  surely, at a bounded Perron vector `(v, ρ)` with `ρ ≠ 0`.
* `MarkedGaltonWatson.variance_child_perron_eq` — the variance of `⟨c, v⟩` under the mark law.
* `MarkedGaltonWatson.extinctionVector_eq_measure_extinct_offspringVector` — for finitely many
  types and marks the offspring vectors, `sup_n T^n(0)` is the probability of a finite tree.

## Main definitions

* `MarkedGaltonWatson.vectorChildren` — the children counts of a mark that is an offspring vector.

## Modeling decisions

* The limit is Mathlib's `MeasureTheory.Filtration.limitProcess` for the filtration of the marks at
  the addresses of length below `n`.
* An offspring vector `x : V → ℕ` is its own mark, with children counts
  `Finsupp.equivFunOnFinite.symm x`.

## Scope

* No statement here identifies the limit or says when it vanishes.

## Tags

branching process, additive martingale, Perron vector, variance, extinction probability
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace MarkedGaltonWatson

section Perron

variable {V : Type*} {P : V → Type*} [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}
  (μ : ∀ R, Measure (P R))

/-- **The additive martingale of a bounded Perron vector converges almost surely** under a bound on
the offspring counts, when the eigenvalue is not `0`; the eigenvalue is then finite. -/
theorem ae_tendsto_limitProcess_boundedPerronVector [∀ R, IsProbabilityMeasure (μ R)] [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector)
    (hρ0 : Pf.radius ≠ 0) (R₀ : V) :
    Pf.radius ≠ ⊤ ∧ ∀ᵐ ω ∂markArrayLaw μ, Tendsto
      (fun n => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal) atTop
      (𝓝 (filtration.limitProcess
        (fun n ω => ((∑ x ∈ generation c n R₀ ω, Pf.vec (typeAt R₀ x)) / Pf.radius ^ n).toReal)
        (markArrayLaw μ) ω)) := by
  have : Nonempty V := ⟨R₀⟩
  have hρ := radius_ne_top_of_degree_le μ hc hbd Pf
  exact ⟨hρ, ae_tendsto_limitProcess_sum_generation_div μ hc Pf.eq Pf.vec_ne_top hρ0 hρ R₀⟩

/-- The number of children of one type, read in `[0, ∞]`, is measurable. -/
theorem measurable_natCast_child (hc : MeasurableChildren c) (T S : V) :
    Measurable fun x : P T => (c T x S : ℝ≥0∞) :=
  (measurable_from_top (f := fun k : ℕ => (k : ℝ≥0∞))).comp (hc T S)

/-- The number `⟨c_x, v⟩` of a mark is measurable. -/
theorem measurable_tsum_child_mul [Countable V] (hc : MeasurableChildren c) (v : V → ℝ≥0∞) (T : V) :
    Measurable fun x : P T => ∑' S, (c T x S : ℝ≥0∞) * v S :=
  Measurable.tsum fun S => (measurable_natCast_child hc T S).mul_const _

/-- The mean of `⟨c_x, v⟩` under the mark law is `(M v)_T`. -/
theorem lintegral_tsum_child_mul [Countable V] (hc : MeasurableChildren c) (v : V → ℝ≥0∞) (T : V) :
    ∫⁻ x, ∑' S, (c T x S : ℝ≥0∞) * v S ∂μ T =
      (MultitypeGaltonWatson.meanKernel (offspringLaw c μ) • v) T := by
  rw [NonnegKernel.smul_apply,
    lintegral_tsum fun S => ((measurable_natCast_child hc T S).mul_const _).aemeasurable]
  refine tsum_congr fun S => ?_
  rw [lintegral_mul_const _ (measurable_natCast_child hc T S), meanKernel_offspringLaw_apply μ hc]

/-- **The variance of `⟨c, v⟩` under the mark law** of a type `T`, for a bounded Perron vector
`(v, ρ)` and offspring counts at most `bd`, is `∫ ⟨c, v⟩² dμ_T − (ρ v_T)²`. -/
theorem variance_child_perron_eq [∀ R, IsProbabilityMeasure (μ R)] [Countable V]
    (hc : MeasurableChildren c) {bd : ℕ} (hbd : ∀ R x, (c R x).degree ≤ bd)
    (Pf : (MultitypeGaltonWatson.meanKernel (offspringLaw c μ)).BoundedPerronVector) (T : V) :
    Var[fun x => (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S).toReal; μ T] =
      (∫⁻ x, (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S) ^ 2 ∂μ T).toReal -
        (Pf.radius * Pf.vec T).toReal ^ 2 := by
  obtain ⟨b, hvb⟩ := Pf.upper
  have hle : ∀ x, ∑' S, (c T x S : ℝ≥0∞) * Pf.vec S ≤ (bd : ℝ≥0∞) * b := fun x => by
    calc ∑' S, (c T x S : ℝ≥0∞) * Pf.vec S ≤ ∑' S, (c T x S : ℝ≥0∞) * b :=
          ENNReal.tsum_le_tsum fun S => by gcongr; exact hvb S
      _ = (∑' S, (c T x S : ℝ≥0∞)) * b := ENNReal.tsum_mul_right
      _ ≤ (bd : ℝ≥0∞) * b := by
          gcongr
          rw [tsum_eq_sum (s := (c T x).support) fun S hS => by
            rw [Finsupp.notMem_support_iff.1 hS, Nat.cast_zero], ← Nat.cast_sum]
          exact_mod_cast hbd T x
  have hB : (bd : ℝ≥0∞) * b ≠ ⊤ := by finiteness
  have hm := measurable_tsum_child_mul hc Pf.vec T
  have hL : MemLp (fun x => (∑' S, (c T x S : ℝ≥0∞) * Pf.vec S).toReal) 2 (μ T) :=
    MemLp.of_bound hm.ennreal_toReal.aestronglyMeasurable ((bd : ℝ≥0∞) * b).toReal
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hB (hle x))
  rw [variance_eq_sub hL]
  congr 1
  · rw [← integral_toReal (hm.pow_const 2).aemeasurable (ae_of_all _ fun x =>
      ENNReal.pow_lt_top ((hle x).trans_lt hB.lt_top))]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [ENNReal.toReal_pow])
  · rw [integral_toReal hm.aemeasurable (ae_of_all _ fun x => (hle x).trans_lt hB.lt_top),
      lintegral_tsum_child_mul μ hc, Pf.eq]
    rfl

end Perron

section OffspringVector

variable {V : Type*} [Fintype V]

/-- The children counts of a mark that is an offspring vector. -/
def vectorChildren (V : Type*) [Fintype V] : ∀ _ : V, (V → ℕ) → V →₀ ℕ :=
  fun _ x => Finsupp.equivFunOnFinite.symm x

/-- The children counts of the offspring vectors are measurable. -/
theorem measurableChildren_vectorChildren : MeasurableChildren (vectorChildren V) :=
  fun _ S => measurable_pi_apply S

/-- **The extinction vector is the probability of a finite tree**: for finitely many types with
offspring laws `μ`, `sup_n T^n(0)` at `R`, `T` the generating function of the laws `μ`, is the
probability that the tree from `R` of the marked process whose marks are the offspring vectors is
finite. -/
theorem extinctionVector_eq_measure_extinct_offspringVector (μ : V → Measure (V → ℕ))
    [∀ R, IsProbabilityMeasure (μ R)] (R : V) :
    MultitypeGaltonWatson.extinctionVector μ R =
      (markArrayLaw μ (Extinct (vectorChildren V) R)).toReal := by
  have h := extinctionVector_offspringLawComp (ι := (id : V → V)) (c := vectorChildren V) μ
    Function.injective_id measurableChildren_vectorChildren
    (fun t => ae_of_all _ fun _ S _ => ⟨S, rfl⟩) R
  have hμ : offspringLawComp μ id (vectorChildren V) = μ := by
    funext t
    have hf : (fun (x : V → ℕ) (S : V) => vectorChildren V t x S) = id := by
      funext x S
      simp [vectorChildren]
    exact Measure.map_id.trans
      ((congrArg (fun f => Measure.map f (μ t)) hf).trans Measure.map_id)
  rwa [hμ] at h

end OffspringVector

end MarkedGaltonWatson
