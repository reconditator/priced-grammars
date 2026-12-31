/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ClassDLimitTheorems
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.PerronSummableSeries
import PricedGrammars.Countable.ClassDKestenStigum
import PricedGrammars.Countable.ClassDLimitsFromPerronData
import PricedGrammars.Countable.ClassTTrichotomy

/-!
# The real series of class D's limit theorems are summable

Three limit theorems on a countable skeleton read a real `tsum` (a junk `0` on a family that is not
summable): the half-variance `B` of a class-D law in its second-derivative form
`½ Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]`, the pairings `⟨u^pf, tf⟩` of Yaglom's theorem with its test
functions `tf`, and the inner sum `Σ_T M_Q^k(R, T) σ²_T` of each term of Harris's variance series.
Each is restated here with the summability of the series it reads, under its own hypotheses.

## Main results

* `PricedGrammars.CountableSkeleton.IsClassD.halfVariance_ne_top_summable_toReal_eq` — for a law
  of class D, `B < ∞`, the series `Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]/2` is summable, and its sum is
  `B` read in `ℝ` (at every `ρ_pf`).
* `PricedGrammars.CountableSkeleton.yaglom_limit_summable_of_isDoeblin` — Yaglom's theorem
  (`PricedGrammars.CountableSkeleton.yaglom_limit_of_isDoeblin`: boundedly many references per
  production, a finishing floor, `(Dn)`, a bounded Perron vector at `ρ_pf = 1`, a left eigenvector
  `u` with `⟨u, v^pf⟩ = 1`) with the summability of every pairing `Σ_S u_S tf(S)` it reads.
* `PricedGrammars.CountableSkeleton.harris_sum_generation_div_mult_summable` — Harris's theorem
  (`PricedGrammars.CountableSkeleton.harris_sum_generation_div_mult`: boundedly many references per
  production, a bounded Perron vector at `ρ > 1`) with the summability, at every `k`, of the inner
  series `Σ_T M_Q^k(R, T) σ²_T` of its variance series.

## Modeling decisions

* Each statement is the named theorem's conclusion with one `Summable` conjunct added beside the
  real `tsum` it reads; the hypotheses are the named theorem's.
* The summability rests on two facts about a bounded Perron vector `v^pf ≥ a > 0`
  (`PricedGrammars.Classical.NonnegKernel.PerronSummableSeries`): a vector `u ≥ 0` with
  `⟨u, v^pf⟩ = 1` has mass at most `1/a`, and at `ρ < ∞` the rows of `M_Q^k` have finite mass;
  the summands are bounded because the references per production are bounded and `v^pf` is.

## Scope

* No limit or value changes: the theorems restated are the ones named above, and the new conjuncts
  are summability only.
* The hypotheses are those of the restated theorems; whether summability survives weaker ones
  (unbounded references per production, no bounded Perron vector) is not addressed here.

## Tags

class D, summable, Yaglom, Harris, variance
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MarkedGaltonWatson
open scoped ENNReal NNReal

universe w

namespace PricedGrammars

namespace CountableSkeleton

open scoped ProductionSpace

variable {V : Type*} {G : CountableSkeleton V}

/-- **`B` is finite and its second-derivative series is summable**: for a law of class D, `B < ∞`,
the real series `Σ_S u^pf_S 𝔉″_S(𝟙)[v^pf, v^pf]/2` is summable, and `B` read in `ℝ` is its sum. -/
theorem IsClassD.halfVariance_ne_top_summable_toReal_eq [Nonempty V] {Q : G.ProperLaw}
    (hD : G.IsClassD Q.rows) :
    hD.halfVariance ≠ ⊤ ∧ (Summable fun S => (hD.leftPerronVector S).toReal *
      hessianOne G.mult Q.productionMeasure (fun T => (hD.perronVector.vec T).toReal) S / 2) ∧
    hD.halfVariance.toReal = ∑' S, (hD.leftPerronVector S).toReal *
      hessianOne G.mult Q.productionMeasure (fun T => (hD.perronVector.vec T).toReal) S / 2 := by
  obtain ⟨hne, heq⟩ := hD.halfVariance_ne_top_and_toReal_eq
  refine ⟨hne, ?_, heq⟩
  have hs : Summable fun T =>
      (hD.leftPerronVector T * G.pairMean Q.rows hD.perronVector.vec T).toReal :=
    ENNReal.summable_toReal hne
  refine hs.congr fun T => ?_
  rw [ENNReal.toReal_mul, toReal_pairMean Q (hD.perronVector.vec_ne_top) T, mul_div_assoc]

/-- **Yaglom's theorem with its pairings summable**: for a law with boundedly many references per
production, a finishing floor, a Doeblin condition, a bounded Perron vector `v` of `M_Q` at
eigenvalue `1` and `u` with `uM_Q = u` and `⟨u, v⟩ = 1`, the two limits of
`PricedGrammars.CountableSkeleton.yaglom_limit_of_isDoeblin` hold, and every pairing `Σ_S u_S tf(S)`
with a bounded `tf ≥ 0` that they read is a summable series. -/
theorem yaglom_limit_summable_of_isDoeblin [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (hF : G.HasFinishingFloor Q.rows) {nD : ℕ} {cD : ℝ≥0∞}
    {𝔡 : PMF V} (hDn : (G.meanMatrix Q.rows).IsDoeblin nD cD 𝔡)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hρ : P.radius = 1) {u : V → ℝ≥0∞}
    (hu : (G.meanMatrix Q.rows).transpose • u = u) (huv : ∑' R, u R * P.vec R = 1) (R : V) :
    (∀ f : V → ℝ, (∀ S, 0 ≤ f S) → BddAbove (Set.range f) →
      (Summable fun S => (u S).toReal * f S) ∧
      Tendsto (fun n : ℕ => ∫ ω, Real.exp (-((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (1 / (1 + (∑' T, u T * G.pairMean Q.rows P.vec T).toReal *
          ∑' S, (u S).toReal * f S)))) ∧
    (∀ (ι : Type w) [Finite ι] (f : ι → V → ℝ), (∀ i S, 0 ≤ f i S) →
      (∀ i, BddAbove (Set.range (f i))) → (∀ i, Summable fun S => (u S).toReal * f i S) ∧
      ∀ Φ : BoundedContinuousFunction (ι → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, Φ (fun i => ((generationVector G.mult n R ω).sum
          fun S k => (k : ℝ) * f i S) / n)
            ∂Q.productionArrayLaw[|{ω | generation G.mult n R ω ≠ ∅}])
        atTop (𝓝 (∫ w, Φ (w • fun i => ∑' S, (u S).toReal * f i S)
          ∂(expMeasure (∑' T, u T * G.pairMean Q.rows P.vec T).toReal⁻¹)))) := by
  have hsum : ∀ f : V → ℝ, (∀ S, 0 ≤ f S) → BddAbove (Set.range f) →
      Summable fun S => (u S).toReal * f S := fun f hf0 hfb => by
    obtain ⟨B, hB⟩ := hfb
    exact P.summable_toReal_mul_of_tsum_mul_eq_one huv (B := B) fun S => by
      rw [abs_of_nonneg (hf0 S)]
      exact hB ⟨S, rfl⟩
  exact ⟨fun f hf0 hfb => ⟨hsum f hf0 hfb,
      (yaglom_limit_of_isDoeblin.{0} Q hb hF hDn P hρ hu huv R).1 f hf0 hfb⟩,
    fun ι _ f hf0 hfb => ⟨fun i => hsum (f i) (hf0 i) (hfb i),
      (yaglom_limit_of_isDoeblin Q hb hF hDn P hρ hu huv R).2 ι f hf0 hfb⟩⟩

/-- **Harris's theorem with the inner series of its variance summable**: under the hypotheses of
`PricedGrammars.CountableSkeleton.harris_sum_generation_div_mult` (boundedly many references per
production, a bounded Perron vector at `ρ > 1`), its conclusions hold, and at every `k` the inner
series `Σ_T M_Q^k(R, T) σ²_T` of its variance series, `σ²_T = Σ_p Q(p|T) ⟨c_p, v⟩² − (ρ v(T))²`,
is summable. -/
theorem harris_sum_generation_div_mult_summable [Countable V] (Q : G.ProperLaw)
    (hb : G.HasBoundedRefs) (P : (G.meanMatrix Q.rows).BoundedPerronVector) (h1 : 1 < P.radius)
    (R : V) :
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
      (∀ k : ℕ, Summable fun T => ((G.meanMatrix Q.rows ^ k) R T).toReal *
          ((∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal -
            (P.radius * P.vec T).toReal ^ 2)) ∧
      HasSum (fun k => (∑' T, ((G.meanMatrix Q.rows ^ k) R T).toReal *
          ((∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal -
            (P.radius * P.vec T).toReal ^ 2)) / P.radius.toReal ^ (2 * (k + 1)))
        (Var[filtration.limitProcess (fun n ω => ((∑ u ∈ generation G.mult n R ω,
          P.vec (typeAt R u)) / P.radius ^ n).toReal) Q.productionArrayLaw;
            Q.productionArrayLaw]) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := harris_sum_generation_div_mult Q hb P h1 R
  have hρ : P.radius ≠ ⊤ := radius_ne_top_of_boundedPerronVector Q P (Or.inl hb) R
  obtain ⟨bd, hbd⟩ := hb
  obtain ⟨b, hvb⟩ := P.upper
  -- the second moment of `⟨c_p, v⟩` is at most `(b bd)²`
  have hs : ∀ T, ∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2 ≤
      ((b : ℝ≥0∞) * bd) ^ 2 := fun T => by
    calc ∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2
        ≤ ∑' p, Q.rows T p * ((b : ℝ≥0∞) * bd) ^ 2 := by
          refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
          refine pow_le_pow_left₀ bot_le ((tsum_mult_mul_le hvb p).trans ?_) 2
          exact mul_le_mul_right (by exact_mod_cast hbd T p) _
      _ = ((b : ℝ≥0∞) * bd) ^ 2 := by rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
  have hK : ((b : ℝ≥0∞) * bd) ^ 2 ≠ ⊤ := by finiteness
  have hρb : P.radius * b ≠ ⊤ := ENNReal.mul_ne_top hρ ENNReal.coe_ne_top
  refine ⟨a1, a2, a3, a4, a5, a6, fun k => P.summable_toReal_pow_apply_mul hρ k R
    (B := (((b : ℝ≥0∞) * bd) ^ 2).toReal + (P.radius * b).toReal ^ 2) fun T => ?_, a7⟩
  have hx : (∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal ≤
      (((b : ℝ≥0∞) * bd) ^ 2).toReal := ENNReal.toReal_mono hK (hs T)
  have hy : (P.radius * P.vec T).toReal ^ 2 ≤ (P.radius * b).toReal ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hρb (mul_le_mul_right (hvb T) _)) 2
  have h0 : 0 ≤ (∑' p, Q.rows T p * (∑' S, (G.mult T p S : ℝ≥0∞) * P.vec S) ^ 2).toReal :=
    ENNReal.toReal_nonneg
  have h0' : 0 ≤ (P.radius * P.vec T).toReal ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

end CountableSkeleton

end PricedGrammars

end
