/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Exponential
public import PricedGrammars.Classical.PolynomialSystem.YaglomCore
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomDistribution
import PricedGrammars.Classical.Probability.GaltonWatson.YaglomLimit
import PricedGrammars.Classical.Probability.LaplaceContinuityPi

/-!
# Yaglom's limit law in vector form

For the multitype Galton–Watson process `Z` of `MultitypeGaltonWatson.generationVector` started
from one individual of type `R₀`, with the offspring laws `F.offspringMeasure` of a
probabilistic monotone polynomial system `F` (finitely many offspring vectors per type), critical
in the sense of Kolmogorov's estimate — strictly positive vectors `u ᵥ* M = u`, `M *ᵥ v = v`,
`u ⬝ᵥ v = 1`, and a monomial of degree at least two with positive coefficient — and with a
primitive mean matrix `M`, this module proves Yaglom's theorem in its vector form: given
`Z n ≠ 0`, the scaled generation vector `Z n / n` converges in law to `W • u`, where `W` is
exponential of mean `B = u ⬝ᵥ F.hessianOne v / 2`. The type composition of a surviving
population settles along the left Perron vector `u`, and only its size `W` stays random.

## Main results

* `MultitypeGaltonWatson.tendsto_cond_inv_natCast_smul_generationVector_of_isPrimitive` —
  **Yaglom's limit law, vector form**: under the hypotheses above (primitive `M`), any sequence
  `ν n` of probability measures on `V → ℝ` equal to the laws of `Z n / n` given `Z n ≠ 0`
  converges weakly to the pushforward of the exponential law `expMeasure B⁻¹` (mean `B`) along
  `x ↦ x • u`.
* `MultitypeGaltonWatson.tendsto_cond_generationVector_div_gt_of_isPrimitive` — the tail of each
  coordinate: under the same hypotheses, for every type `S` and `x ≥ 0`,
  `ℙ(Z n S / n > x | Z n ≠ 0) → exp (-x / (u S B))`.
* `MultitypeGaltonWatson.tendsto_cond_inv_natCast_smul_generationVector_of_tendsto_integral` —
  **from Laplace transforms to the vector law**, for every family of offspring laws: if for
  every `w ≥ 0` the conditional Laplace transform `𝔼[exp (-⟨Z n, w⟩ / n) | Z n ≠ 0]` tends to
  `1 / (1 + ⟨u, w⟩ β)`, with `u ≥ 0` and `β > 0`, then the laws of `Z n / n` given `Z n ≠ 0`
  converge weakly to the law of `W • u`, `W` exponential of mean `β`.
* `MultitypeGaltonWatson.tendsto_integral_cond_generationVector_critical` — both limits against
  bounded continuous functions, with the system `F` an explicit argument: under the hypotheses
  above with an irreducible `M` (periodic allowed), `𝔼[f (⟨Z n, v⟩ / n) | Z n ≠ 0]` tends to
  `∫ f d(expMeasure B⁻¹)` for every bounded continuous `f`; and, when `M` is primitive,
  `𝔼[f (Z n / n) | Z n ≠ 0]` tends to `∫ f (x • u) d(expMeasure B⁻¹)`.

## Modeling decisions

* The process, its law and the conditioning on survival are those of
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive`, with the same
  hypotheses and binders; `B = u ⬝ᵥ F.hessianOne v / 2` is written out in the statement. The
  limit `W • u` is unchanged under `u ↦ c u`, `v ↦ v / c`, which rescales `B` by `1 / c`.
* The scaled vector is `(n : ℝ)⁻¹ • Z n`, coordinates cast to `ℝ`; at `n = 0` it is `0` by
  Lean's convention, and only the limit `n → ∞` is claimed.
* Weak convergence is the topology of `MeasureTheory.ProbabilityMeasure (V → ℝ)`: the theorem
  takes the sequence `ν` together with the equation identifying each `ν n` with the pushforward
  of the conditioned law. The limit is `MeasureTheory.ProbabilityMeasure.map` of Mathlib's
  `ProbabilityTheory.expMeasure` at rate `B⁻¹` along `x ↦ x • u`.
* The law follows from the one-dimensional Laplace limits in every direction `w ≥ 0`
  (`MultitypeGaltonWatson.tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive`),
  which are the Laplace transform `1 / (1 + ⟨u, w⟩ B)` of `W • u` at `w`, by the continuity
  theorem for Laplace transforms on the orthant,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg`.

## Scope

* Finitely many offspring vectors per type and a critical primitive mean matrix, as in
  `MultitypeGaltonWatson.tendsto_cond_dotProduct_div_expMeasure_of_isPrimitive`: for the vector
  form an irreducible periodic mean matrix is not covered (only the projection on `v` in
  `MultitypeGaltonWatson.tendsto_integral_cond_generationVector_critical` allows it), and a
  reducible one, offspring laws of infinite support and the subcritical and supercritical cases
  are not covered.
* The process starts from one individual; other start vectors are not covered. No rate of
  convergence and no local limit theorem are stated; the coordinate tails are stated for
  `x ≥ 0` only.

## References

* A. Joffe and F. Spitzer, *On multitype branching processes with `ρ ≤ 1`*, J. Math. Anal. Appl.
  19 (1967), Thm. 3.1.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, §V.5.

## Tags

multitype Galton–Watson process, Yaglom's theorem, critical branching, conditioning on survival,
vector limit law, exponential law, primitive matrix, Laplace transform
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal Matrix

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **From Laplace transforms to the vector law**: for every family of offspring laws `μ`, from
one type-`R₀` individual, if for every direction `w ≥ 0` the Laplace transform
`𝔼[exp (-⟨Z n, w⟩ / n) | Z n ≠ 0]` tends to `1 / (1 + ⟨u, w⟩ β)`, with `u ≥ 0` and `β > 0`,
then any sequence `ν n` of probability measures on `V → ℝ` equal to the laws of `Z n / n` given
`Z n ≠ 0` converges weakly to the law of `W • u`, `W` exponential of mean `β`. -/
theorem tendsto_cond_inv_natCast_smul_generationVector_of_tendsto_integral
    (μ : V → Measure (V → ℕ)) (R₀ : V) {u : V → ℝ}
    (hu : 0 ≤ u) {β : ℝ} (hβ : 0 < β)
    (h : ∀ w : V → ℝ, 0 ≤ w → Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp
        (-((fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}])
      atTop (𝓝 (1 / (1 + (u ⬝ᵥ w) * β))))
    (ν : ℕ → ProbabilityMeasure (V → ℝ))
    (hν : ∀ n, (ν n : Measure (V → ℝ)) =
      ((offspringArrayLaw μ)[|{ω | generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ))) :
    Tendsto ν atTop
      (𝓝 (ProbabilityMeasure.map
        (⟨expMeasure β⁻¹, isProbabilityMeasure_expMeasure (inv_pos.2 hβ)⟩ : ProbabilityMeasure ℝ)
        ((measurable_id.smul_const u).aemeasurable : AEMeasurable (fun x : ℝ ↦ x • u) _))) := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦
      (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ) := fun n ↦
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (n : ℝ)⁻¹ • fun S ↦ (x S : ℝ))).comp
      (measurable_generationVector _ n)
  have hsm : Measurable fun x : ℝ ↦ x • u := by fun_prop
  have hset : MeasurableSet {x : V → ℝ | 0 ≤ x} :=
    (isClosed_le continuous_const continuous_id).measurableSet
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_dotProduct_of_ae_nonneg
    (fun n ↦ ?_) ?_ fun w hw ↦ ?_
  · rw [hν n, ae_map_iff (hmeas n).aemeasurable hset]
    exact ae_of_all _ fun ω ↦
      smul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) fun S ↦ Nat.cast_nonneg _
  · change ∀ᵐ x ∂((expMeasure β⁻¹).map fun x : ℝ ↦ x • u), 0 ≤ x
    rw [ae_map_iff hsm.aemeasurable hset]
    filter_upwards [ae_nonneg_expMeasure β⁻¹] with x hx
    exact smul_nonneg hx hu
  · have hl : ∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((expMeasure β⁻¹).map fun x : ℝ ↦ x • u) =
        1 / (1 + (u ⬝ᵥ w) * β) := by
      rw [integral_map hsm.aemeasurable (by fun_prop)]
      have e : ∀ x : ℝ, -(w ⬝ᵥ x • u) = -(u ⬝ᵥ w) * x := fun x ↦ by
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        ring
      simp only [e]
      rw [integral_exp_neg_mul_expMeasure (inv_pos.2 hβ)
        (dotProduct_nonneg_of_nonneg hu hw)]
      field_simp
    change Tendsto _ atTop
      (𝓝 (∫ x, Real.exp (-(w ⬝ᵥ x)) ∂((expMeasure β⁻¹).map fun x : ℝ ↦ x • u)))
    rw [hl]
    refine (h w hw).congr fun n ↦ ?_
    rw [hν n, integral_map (hmeas n).aemeasurable (by fun_prop)]
    congr 1
    funext ω
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, inv_mul_eq_div]

section Kolmogorov

variable {F : MonotonePolySystem V} [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]

/-- **Yaglom's limit law in vector form**: under the hypotheses of Kolmogorov's estimate with a
primitive mean matrix, from one type-`R₀` individual, any sequence `ν n` of probability measures on
`V → ℝ` equal to the laws of `Z n / n` given `Z n ≠ 0` converges weakly to the law of `W • u`, where
`W` is exponential of mean `B = u ⬝ᵥ F.hessianOne v / 2`. Here every `F.offspringMeasure R` is a
probability law, `F.meanMatrix` has strictly positive left and right fixed vectors `u` and `v` with
`u ⬝ᵥ v = 1`, and some monomial of degree at least two has a positive coefficient. -/
theorem tendsto_cond_inv_natCast_smul_generationVector_of_isPrimitive
    (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ : V)
    (ν : ℕ → ProbabilityMeasure (V → ℝ))
    (hν : ∀ n, (ν n : Measure (V → ℝ)) =
      ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R₀ 1) n ω ≠ 0}]).map
        (fun ω ↦ (n : ℝ)⁻¹ • fun S ↦ (generationVector (Pi.single R₀ 1) n ω S : ℝ))) :
    Tendsto ν atTop
      (𝓝 (ProbabilityMeasure.map
        (⟨expMeasure (u ⬝ᵥ F.hessianOne v / 2)⁻¹, isProbabilityMeasure_expMeasure
          (inv_pos.2 (half_pos (F.dotProduct_hessianOne_pos hu hv hnl)))⟩ : ProbabilityMeasure ℝ)
        ((measurable_id.smul_const u).aemeasurable : AEMeasurable (fun x : ℝ ↦ x • u) _))) :=
  tendsto_cond_inv_natCast_smul_generationVector_of_tendsto_integral _ R₀ (fun S ↦ (hu S).le)
    (half_pos (F.dotProduct_hessianOne_pos hu hv hnl))
    (fun w hw ↦ by
      simpa using tendsto_integral_cond_exp_neg_mul_dotProduct_div_of_isPrimitive
        hprim hu hv hum hvm huv hnl R₀ hw zero_le_one) ν hν

/-- **Yaglom's limit law, one type**: under the hypotheses of Kolmogorov's estimate with a primitive
mean matrix, from one type-`R₀` individual, for every type `S` and every `x ≥ 0`,
`ℙ(Z n S / n > x | Z n ≠ 0) → exp (-x / (u S B))`, `B = u ⬝ᵥ F.hessianOne v / 2`. Here every
`F.offspringMeasure R` is a probability law, `F.meanMatrix` has strictly positive left and right
fixed vectors `u` and `v` with `u ⬝ᵥ v = 1`, and some monomial of degree at least two has a positive
coefficient. -/
theorem tendsto_cond_generationVector_div_gt_of_isPrimitive
    (hprim : F.meanMatrix.IsPrimitive) {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R)
    (hum : u ᵥ* F.meanMatrix = u) (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S) (R₀ S : V) {x : ℝ}
    (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R₀ 1) n ω ≠ 0}]).real
        {ω | x < (generationVector (Pi.single R₀ 1) n ω S : ℝ) / n}) atTop
      (𝓝 (Real.exp (-x / (u S * (u ⬝ᵥ F.hessianOne v / 2))))) := by
  have h := tendsto_cond_dotProduct_div_gt_of_isPrimitive hprim hu hv hum hvm huv hnl R₀
    (w := Pi.single S 1) (Pi.single_nonneg.2 zero_le_one : (0 : V → ℝ) ≤ Pi.single S 1)
    (by rw [dotProduct_single, mul_one]; exact hu S) hx
  simpa [dotProduct_single] using h

end Kolmogorov

/-- **Yaglom's theorem for a critical multitype process, against bounded continuous functions.** For
the process of a probabilistic polynomial system with irreducible critical mean matrix and a
monomial of degree at least two, from one type-`R` individual and given `Z_n ≠ 0`: the law of
`⟨Z_n, v⟩ / n` converges to the exponential law of mean `B`, and at a primitive mean matrix the law
of `Z_n / n` converges to the law of `W · u`, `W` exponential of mean `B`. Here `u` and `v` are
strictly positive left and right fixed vectors of `F.meanMatrix` with `u ⬝ᵥ v = 1`, and
`B = u ⬝ᵥ F.hessianOne v / 2`. -/
theorem tendsto_integral_cond_generationVector_critical (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (hM : F.meanMatrix.IsIrreducible)
    (hnl : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* F.meanMatrix = u)
    (hvm : F.meanMatrix *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) :
    let B : ℝ := (∑ T, u T * ∑ k, F.coeff T k *
      ((∑ S, (F.exponent T k S : ℝ) * v S) ^ 2 - ∑ S, (F.exponent T k S : ℝ) * v S ^ 2)) / 2
    let P := MultitypeGaltonWatson.offspringArrayLaw F.offspringMeasure
    let Z := fun n => MultitypeGaltonWatson.generationVector (Pi.single R 1 : V → ℕ) n
    (∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n : ℕ =>
        ∫ ω, f ((fun S => (Z n ω S : ℝ)) ⬝ᵥ v / n)
          ∂(ProbabilityTheory.cond P {ω | Z n ω ≠ 0})) atTop
      (𝓝 (∫ x, f x ∂(ProbabilityTheory.expMeasure B⁻¹)))) ∧
    (F.meanMatrix.IsPrimitive → ∀ f : BoundedContinuousFunction (V → ℝ) ℝ,
      Tendsto (fun n : ℕ => ∫ ω, f ((n : ℝ)⁻¹ • fun S => (Z n ω S : ℝ))
          ∂(ProbabilityTheory.cond P {ω | Z n ω ≠ 0})) atTop
        (𝓝 (∫ x, f (x • u) ∂(ProbabilityTheory.expMeasure B⁻¹)))) := by
  intro B P Z
  have hP : ∀ n, IsProbabilityMeasure (P[|{ω | Z n ω ≠ 0}]) := fun n =>
    isProbabilityMeasure_cond_generationVector_ne_zero_single _ R
      (iterate_genFun_offspringMeasure_zero_lt_one hM hu hv hum hvm huv hnl R n)
  refine ⟨fun f => ?_, fun hprim f => ?_⟩
  · have hm : ∀ n : ℕ, Measurable fun ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / n := fun n =>
      (Measurable.of_discrete (f := fun j : V → ℕ => (fun S => (j S : ℝ)) ⬝ᵥ v / n)).comp
        (measurable_generationVector _ n)
    let ν : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨(P[|{ω | Z n ω ≠ 0}]).map fun ω => (fun S => (Z n ω S : ℝ)) ⬝ᵥ v / n,
        Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (tendsto_cond_dotProduct_div_expMeasure hM hu hv hum hvm huv hnl R ν fun n => rfl) f
    refine h.congr fun n => ?_
    exact integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable
  · have hm : ∀ n : ℕ, Measurable fun ω => (n : ℝ)⁻¹ • fun S => (Z n ω S : ℝ) := fun n =>
      (Measurable.of_discrete (f := fun j : V → ℕ => (n : ℝ)⁻¹ • fun S => (j S : ℝ))).comp
        (measurable_generationVector _ n)
    let ν : ℕ → ProbabilityMeasure (V → ℝ) := fun n =>
      ⟨(P[|{ω | Z n ω ≠ 0}]).map fun ω => (n : ℝ)⁻¹ • fun S => (Z n ω S : ℝ),
        Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (tendsto_cond_inv_natCast_smul_generationVector_of_isPrimitive hprim hu hv hum hvm huv hnl
        R ν fun n => rfl) f
    rw [← integral_map (φ := fun x : ℝ => x • u) (measurable_id.smul_const u).aemeasurable
      f.continuous.aestronglyMeasurable]
    exact h.congr fun n => integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable

end MultitypeGaltonWatson
