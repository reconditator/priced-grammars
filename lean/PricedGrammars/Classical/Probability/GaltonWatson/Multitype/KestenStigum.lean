/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigum
import PricedGrammars.Classical.Probability.GaltonWatson.KestenStigumVariance
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The Kesten–Stigum theorem for the multitype Galton–Watson process: sufficiency

For the multitype Galton–Watson process `Z n = MultitypeGaltonWatson.generationVector z₀ n` on the
offspring array of `MultitypeGaltonWatson.offspringArrayLaw`, with a finite set `V` of types,
offspring laws `μ R` of real mean matrix `M` (`HasMeanMatrix μ M`), and a strictly positive right
eigenvector `M *ᵥ v = ρ • v` with `ρ > 1`, the Perron martingale `W n = ⟨Z n, v⟩ / ρ ^ n` is
uniformly integrable as soon as the total number of children `|ξ_R| = ∑ S, ξ_R S` of every type
satisfies the `L log L` condition `∑ k log k ℙ(|ξ_R| = k) < ∞`. It then converges to its almost sure
limit `W` in `L¹`, `𝔼 W = ⟨z₀, v⟩`, and, at an irreducible mean matrix, `ℙ(W = 0)` is the extinction
probability and `{W > 0}` is the survival event up to a null set. No second moment is assumed.

The proof cuts every offspring vector of generation `k` at the level `ρ ^ k` on its total number
of children. The cut parts, projected on `v`, centred and normalised, sum to a martingale bounded
in `L²` under the finite mean alone; the removed parts and their means are dominated by one
function whose mean is finite exactly by `L log L`.

## Main definitions

* `MultitypeGaltonWatson.lowerPart`, `MultitypeGaltonWatson.upperPart` — an offspring vector cut
  at a level `c` on its total number of children: the vector itself or `0`, and the rest.
* `MultitypeGaltonWatson.lowerMean`, `MultitypeGaltonWatson.upperMean` — the means of the two
  parts projected on `v`, under the offspring law of a type.
* `MultitypeGaltonWatson.truncatedIncrement`, `MultitypeGaltonWatson.truncatedMartingale` — the
  cut, projected, centred and normalised offspring vectors of generation `k`, and their sum over
  the generations before `n`.
* `MultitypeGaltonWatson.largePartBound` — the bound of the removed part of generation `k`.

## Main results

Throughout, `μ R` are probability measures on `V → ℕ`, `hM : HasMeanMatrix μ M`,
`hv : M *ᵥ v = ρ • v` with `v R > 0` at every type and `ρ > 1`, the process starts from the
vector `z₀` (or from `Pi.single R₀ 1`), the `L log L` condition is
`hlog : ∀ R, Summable fun k ↦ k * Real.log k * (μ R).real {x | ∑ S, x S = k}`, and `W` is
`filtration.limitProcess (fun n ω ↦ ⟨Z n ω, v⟩ / ρ ^ n) ℙ`.

* `MultitypeGaltonWatson.uniformIntegrable_dotProduct_div` — **the Kesten–Stigum theorem,
  uniform integrability**: under `hlog`, `⟨Z n, v⟩ / ρ ^ n` is uniformly integrable.
* `MultitypeGaltonWatson.tendsto_eLpNorm_one_dotProduct_div_sub_limitProcess`,
  `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_of_summable_mul_log`,
  `MultitypeGaltonWatson.integral_limitProcess_dotProduct_div_single_of_summable_mul_log` — under
  `hlog`: convergence to `W` in `L¹`, `𝔼 W = ⟨z₀, v⟩`, and `𝔼 W = v R₀` from one type-`R₀`
  individual.
* `MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_eq_extinctionVector_of_summable_mul_log`,
  `MultitypeGaltonWatson.measureReal_limitProcess_dotProduct_div_eq_zero_of_summable_mul_log`,
  `MultitypeGaltonWatson.setOf_limitProcess_dotProduct_div_pos_ae_eq_of_summable_mul_log` —
  under `hlog` and an irreducible `M`: `ℙ(W = 0)` from
  one type-`R` individual is `extinctionVector μ R`, from `z₀` it is
  `∏ R, extinctionVector μ R ^ z₀ R`, and `{W > 0}` is `{∀ n, Z n ≠ 0}` up to a null set. Each
  is the moment-free identification of
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/HarrisL2.lean`
  (`MultitypeGaltonWatson.measureReal_limitProcess_eq_zero_eq_extinctionVector_of_integral_ne_zero`
  and its two forms from a start vector) at the mean `𝔼 W = v R₀ ≠ 0` given by `hlog`.
* `MultitypeGaltonWatson.martingale_truncatedMartingale`,
  `MultitypeGaltonWatson.exists_integral_sq_truncatedMartingale_le` — the truncated sums form a
  martingale (`v ≥ 0`, `ρ > 0`), bounded in `L²` (`v > 0`, `ρ > 1`), without `L log L` and
  without a second moment.
* `MultitypeGaltonWatson.enorm_dotProduct_div_sub_truncatedMartingale_le`,
  `MultitypeGaltonWatson.lintegral_tsum_largePartBound_ne_top` — `W n` minus the truncated
  martingale is at most `⟨z₀, v⟩ + ∑ k, largePartBound μ v ρ z₀ k` for every `n` (`v ≥ 0`,
  `ρ > 0`), and that bound has a finite mean under `hlog`.
* `MultitypeGaltonWatson.lintegral_ofReal_mul_log_ne_top_iff`,
  `MultitypeGaltonWatson.lintegral_ofReal_dotProduct_mul_log_ne_top_iff` — the forms of
  `L log L`: `𝔼[|ξ_R| log |ξ_R|] < ∞` if and only if `∑ k log k ℙ(|ξ_R| = k) < ∞` (any finite
  measure), and, under a finite mean and for `v > 0`, if and only if
  `𝔼[⟨ξ_R, v⟩ log ⟨ξ_R, v⟩] < ∞`.
* `MultitypeGaltonWatson.setLIntegral_sum_offspring`,
  `MultitypeGaltonWatson.setIntegral_sum_offspring` — Wald's identity for a function of the
  offspring vectors summed over a generation, on an event known at that generation.

## Modeling decisions

* The process, its filtration by generations, the Perron martingale and the limit `W` are those
  of `MultitypeGaltonWatson.martingale_dotProduct_div` and
  `MultitypeGaltonWatson.ae_tendsto_dotProduct_div`; `W` is Mathlib's `Filtration.limitProcess`.
* The `L log L` condition is stated on the total number of children `|ξ_R|`, as the summability
  of `k log k ℙ(|ξ_R| = k)`; Mathlib's `Real.log` vanishes at `0` and `1`, so the terms are
  `k log⁺ k ℙ(|ξ_R| = k) ≥ 0`. For a strictly positive `v` it is the same condition as
  `𝔼[⟨ξ_R, v⟩ log ⟨ξ_R, v⟩] < ∞`, since `⟨x, v⟩` lies between `min v · |x|` and
  `(∑ S, v S) |x|`.
* The cut of generation `k` is at the level `ρ ^ k` on the total `|x|`, compared as a real
  number; a vector is kept or removed whole, so both parts are offspring vectors and the
  random-finite-set identities apply to them.
* The centring of the cut parts uses their exact means `lowerMean μ v (ρ ^ k) R`; the removed
  parts are not centred in the bound, which counts them and their means with a plus sign.
* Uniform integrability is Mathlib's `UniformIntegrable` with exponent `1`; `L¹` convergence is
  `eLpNorm (W n - W) 1 → 0`.
* The identification of `{W > 0}` reads the fixed-point characterisation of the extinction vector
  (`MultitypeGaltonWatson.eq_extinctionVector_of_genFun_eq`) through the null probabilities of the
  limits from one individual, which form a fixed point of the offspring generating function
  (`MultitypeGaltonWatson.genFun_measureReal_limitProcess_eq_zero`); `𝔼 W > 0` excludes the fixed
  point `𝟙`.

## Scope

* Sufficiency only: the converse (`𝔼 W ≠ 0` forces `L log L` at every type, and `W = 0` almost
  surely when `L log L` fails at some type) is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/KestenStigumConverse.lean`.
* Only the scalar projection on the right Perron vector is treated; the type direction
  `Z n / ρ ^ n → W • u` (`u` the left Perron vector) is not stated under `L log L` (under finite
  second moments and a primitive mean matrix it is in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/TypeDirection.lean`).
* The `L¹` statements need `v > 0` and `ρ > 1`; neither irreducibility nor a left eigenvector is
  used for them. The identification of `{W > 0}` assumes an irreducible mean matrix (the
  hypothesis of `MultitypeGaltonWatson.eq_extinctionVector_of_genFun_eq`); reducible mean matrices
  are not covered there. Types whose lines never die out are: the extinction vector may vanish.
* The critical and subcritical cases `ρ ≤ 1`, an infinite mean, and countably infinite type sets
  are not treated. The law of `W` is described through its mean and its null set only.
* The truncated martingale and the bound of the removed parts are proof devices tied to the level
  `ρ ^ k`; no other truncation is stated.

## References

* H. Kesten, B. P. Stigum, *A limit theorem for multidimensional Galton–Watson processes*,
  Ann. Math. Statist. 37 (1966).
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapters I.10 and V.6.
* R. Lyons, R. Pemantle, Y. Peres, *Conceptual proofs of L log L criteria for mean behavior of
  branching processes*, Ann. Probab. 23 (1995).

## Tags

multitype Galton–Watson process, Kesten–Stigum theorem, L log L, uniform integrability,
martingale, Perron vector, extinction
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal Matrix

/-- For `v ≥ 0`, `⟨x, v⟩ ≤ |x| ∑ S, v S`, `|x|` the total of `x`. -/
theorem dotProduct_le_sum_mul_sum {V : Type*} [Fintype V] (x : V → ℕ) {v : V → ℝ} (hv : 0 ≤ v) :
    (fun S => (x S : ℝ)) ⬝ᵥ v ≤ (∑ S, x S : ℕ) * ∑ S, v S := by
  rw [dotProduct, mul_sum]
  refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hv S)
  exact_mod_cast single_le_sum (f := x) (fun _ _ => zero_le) (mem_univ S)

namespace ENNReal

/-- For `t ≥ 0`, `t log t` and `t log⁺ t` have the same positive part. -/
theorem ofReal_mul_log_eq_ofReal_mul_posLog {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (t * Real.log t) = ENNReal.ofReal (t * Real.posLog t) := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [Real.posLog_eq_log (by rwa [abs_of_nonneg ht])]
  · rw [(Real.posLog_eq_zero_iff t).2 (by rw [abs_of_nonneg ht]; exact h1.le), mul_zero,
      ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ht h1.le))]

end ENNReal

namespace MultitypeGaltonWatson

open ProbabilityTheory

variable {V : Type*} [Fintype V]

section LLogL

/-- **The `L log L` condition, two forms**: for a finite measure `ν` on `V → ℕ`, the lower
integral of `|x| log |x|`, `|x| = ∑ S, x S` the total number of children, is finite if and only
if `∑ k log k ν{|x| = k}` converges. -/
theorem lintegral_ofReal_mul_log_ne_top_iff {ν : Measure (V → ℕ)} [IsFiniteMeasure ν] :
    ∫⁻ x, ENNReal.ofReal ((∑ S, x S : ℕ) * Real.log (∑ S, x S : ℕ)) ∂ν ≠ ⊤ ↔
      Summable fun k : ℕ => (k : ℝ) * Real.log k * ν.real {x | ∑ S, x S = k} := by
  have hmeas : Measurable fun x : V → ℕ => ∑ S, x S := Measurable.of_discrete
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * Real.log k := fun k =>
    mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg k)
  rw [← lintegral_map (f := fun k : ℕ => ENNReal.ofReal (k * Real.log k)) measurable_from_nat
    hmeas, lintegral_countable']
  have h : ∀ k : ℕ, ENNReal.ofReal (k * Real.log k) * ν.map (fun x => ∑ S, x S) {k} =
      ENNReal.ofReal (k * Real.log k * ν.real {x | ∑ S, x S = k}) := fun k => by
    rw [Measure.map_apply hmeas (measurableSet_singleton k), ENNReal.ofReal_mul (hnn k),
      ofReal_measureReal (measure_ne_top _ _)]
    rfl
  rw [tsum_congr h]
  constructor
  · intro hne
    exact (ENNReal.summable_toReal hne).congr fun k =>
      ENNReal.toReal_ofReal (mul_nonneg (hnn k) measureReal_nonneg)
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnn k) measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top

end LLogL

section Truncation

/-- The part of an offspring vector `x` kept by the cut at the level `c`: `x` itself when its
total number of children `∑ S, x S` is at most `c`, and `0` otherwise. -/
def lowerPart (c : ℝ) (x : V → ℕ) : V → ℕ := if ((∑ S, x S : ℕ) : ℝ) ≤ c then x else 0

/-- The part of an offspring vector `x` removed by the cut at the level `c`: `0` when its total
number of children `∑ S, x S` is at most `c`, and `x` itself otherwise. -/
def upperPart (c : ℝ) (x : V → ℕ) : V → ℕ := if ((∑ S, x S : ℕ) : ℝ) ≤ c then 0 else x

theorem lowerPart_add_upperPart (c : ℝ) (x : V → ℕ) : lowerPart c x + upperPart c x = x := by
  unfold lowerPart upperPart
  split_ifs <;> simp

theorem lowerPart_le (c : ℝ) (x : V → ℕ) : lowerPart c x ≤ x := by
  unfold lowerPart
  split_ifs
  · exact le_rfl
  · exact zero_le

theorem upperPart_le (c : ℝ) (x : V → ℕ) : upperPart c x ≤ x := by
  unfold upperPart
  split_ifs
  · exact zero_le
  · exact le_rfl

theorem sum_lowerPart (c : ℝ) (x : V → ℕ) :
    ∑ S, lowerPart c x S = if ((∑ S, x S : ℕ) : ℝ) ≤ c then ∑ S, x S else 0 := by
  unfold lowerPart
  split_ifs <;> simp

theorem dotProduct_lowerPart_add_upperPart (c : ℝ) (x : V → ℕ) (v : V → ℝ) :
    (fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v + (fun S => (upperPart c x S : ℝ)) ⬝ᵥ v =
      (fun S => (x S : ℝ)) ⬝ᵥ v := by
  rw [← add_dotProduct]
  congr 1
  funext S
  rw [Pi.add_apply, ← Nat.cast_add, ← Pi.add_apply (lowerPart c x), lowerPart_add_upperPart]

/-- For `c ≥ 0` and `v ≥ 0`, `⟨lowerPart c x, v⟩ ≤ c ∑ S, v S`. -/
theorem dotProduct_lowerPart_le {c : ℝ} (hc : 0 ≤ c) (x : V → ℕ) {v : V → ℝ} (hv : 0 ≤ v) :
    (fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v ≤ c * ∑ S, v S := by
  refine (dotProduct_le_sum_mul_sum _ hv).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun S _ => hv S))
  rw [sum_lowerPart]
  split_ifs with h
  · exact h
  · simpa using hc

end Truncation

section Means

variable {μ : V → Measure (V → ℕ)} {M : Matrix V V ℝ}

/-- Under a real mean matrix, `⟨f x, v⟩` is integrable under every offspring law for every `f`
with `f x ≤ x`. -/
theorem HasMeanMatrix.integrable_dotProduct_of_le (hM : HasMeanMatrix μ M)
    {f : (V → ℕ) → V → ℕ} (hf : ∀ x, f x ≤ x) (v : V → ℝ) (R : V) :
    Integrable (fun x => (fun S => (f x S : ℝ)) ⬝ᵥ v) (μ R) := by
  simp only [dotProduct]
  refine integrable_finsetSum _ fun S _ => Integrable.mul_const ?_ _
  refine Integrable.mono' (hM.integrable_natCast R S) Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hf x S

/-- Under a real mean matrix, the total number of children has a finite mean. -/
theorem HasMeanMatrix.lintegral_sum_ne_top (hM : HasMeanMatrix μ M) (R : V) :
    ∫⁻ x, ((∑ S, x S : ℕ) : ℝ≥0∞) ∂μ R ≠ ⊤ := by
  push_cast
  rw [lintegral_finsetSum _ fun S _ => Measurable.of_discrete]
  exact ENNReal.sum_ne_top.2 fun S _ => (hM.lintegral_eq R S) ▸ ENNReal.ofReal_ne_top

variable (μ)

/-- The mean of `⟨x, v⟩` over the part of an offspring vector of type `R` kept by the cut at the
level `c`. -/
def lowerMean (v : V → ℝ) (c : ℝ) (R : V) : ℝ :=
  ∫ x, (fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v ∂μ R

/-- The mean of `⟨x, v⟩` over the part of an offspring vector of type `R` removed by the cut at
the level `c`. JUNK VALUE: `0` where the integrand is not integrable. -/
def upperMean (v : V → ℝ) (c : ℝ) (R : V) : ℝ :=
  ∫ x, (fun S => (upperPart c x S : ℝ)) ⬝ᵥ v ∂μ R

variable {μ}

/-- Under a real mean matrix, the means of the two parts add up to `(M *ᵥ v) R`. -/
theorem lowerMean_add_upperMean (hM : HasMeanMatrix μ M) (v : V → ℝ) (c : ℝ) (R : V) :
    lowerMean μ v c R + upperMean μ v c R = (M *ᵥ v) R := by
  rw [lowerMean, upperMean, ← integral_add (hM.integrable_dotProduct_of_le (lowerPart_le c) v R)
    (hM.integrable_dotProduct_of_le (upperPart_le c) v R), ← hM.integral_dotProduct v R]
  simp_rw [dotProduct_lowerPart_add_upperPart]

theorem lowerMean_nonneg {v : V → ℝ} (hv : 0 ≤ v) (c : ℝ) (R : V) : 0 ≤ lowerMean μ v c R :=
  integral_nonneg fun _ => dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv

theorem upperMean_nonneg {v : V → ℝ} (hv : 0 ≤ v) (c : ℝ) (R : V) : 0 ≤ upperMean μ v c R :=
  integral_nonneg fun _ => dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv

end Means

section LLogLProjection

variable {μ : V → Measure (V → ℕ)} {M : Matrix V V ℝ} {v : V → ℝ}

/-- **The `L log L` condition on the projection**: under a real mean matrix and for a strictly
positive vector `v`, `𝔼[⟨ξ_R, v⟩ log ⟨ξ_R, v⟩] < ∞` if and only if `𝔼[|ξ_R| log |ξ_R|] < ∞`, `ξ_R`
an offspring vector of type `R` and `|x| = ∑ S, x S` the total number of children, since
`min v · |x| ≤ ⟨x, v⟩ ≤ (∑ S, v S) |x|`. -/
theorem lintegral_ofReal_dotProduct_mul_log_ne_top_iff (hM : HasMeanMatrix μ M)
    (hvpos : ∀ R, 0 < v R) (R : V) :
    ∫⁻ x, ENNReal.ofReal ((fun S => (x S : ℝ)) ⬝ᵥ v * Real.log ((fun S => (x S : ℝ)) ⬝ᵥ v))
        ∂μ R ≠ ⊤ ↔
      ∫⁻ x, ENNReal.ofReal ((∑ S, x S : ℕ) * Real.log (∑ S, x S : ℕ)) ∂μ R ≠ ⊤ := by
  have hv0 : 0 ≤ v := fun S => (hvpos S).le
  have ht0 : ∀ x : V → ℕ, 0 ≤ (fun S => (x S : ℝ)) ⬝ᵥ v := fun x =>
    dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0
  simp_rw [ENNReal.ofReal_mul_log_eq_ofReal_mul_posLog (ht0 _), Real.log_of_nat_eq_posLog.symm]
  have hn := hM.lintegral_sum_ne_top R
  set a := univ.inf' ⟨R, mem_univ R⟩ v
  have ha : 0 < a := (Finset.lt_inf'_iff _).2 fun S _ => hvpos S
  set B := ∑ S, v S
  have hB : 0 ≤ B := sum_nonneg fun S _ => hv0 S
  have hlow : ∀ x : V → ℕ, a * (∑ S, x S : ℕ) ≤ (fun S => (x S : ℝ)) ⬝ᵥ v := fun x => by
    rw [Nat.cast_sum, mul_sum, dotProduct]
    exact sum_le_sum fun S _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (mem_univ S)) (Nat.cast_nonneg _)
  have hmono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → s * Real.posLog s ≤ t * Real.posLog t :=
    fun hs hst => mul_le_mul hst (Real.posLog_le_posLog hs hst) Real.posLog_nonneg
      (hs.trans hst)
  constructor
  · intro h
    have hpt : ∀ x : V → ℕ, ENNReal.ofReal ((∑ S, x S : ℕ) * Real.posLog (∑ S, x S : ℕ)) ≤
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal ((fun S => (x S : ℝ)) ⬝ᵥ v *
          Real.posLog ((fun S => (x S : ℝ)) ⬝ᵥ v)) +
          ENNReal.ofReal |Real.log a| * ((∑ S, x S : ℕ) : ℝ≥0∞) := fun x => by
      set n : ℕ := ∑ S, x S
      set t := (fun S => (x S : ℝ)) ⬝ᵥ v
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le),
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.cast_zero, zero_mul]
        exact add_nonneg (mul_nonneg (inv_nonneg.2 ha.le)
          (mul_nonneg (ht0 x) Real.posLog_nonneg)) (mul_nonneg (abs_nonneg _) le_rfl)
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      have key : a * n * Real.log n ≤ t * Real.posLog t + a * n * |Real.log a| := by
        have h1 : a * n * Real.log n = a * n * Real.log (a * n) - a * n * Real.log a := by
          rw [Real.log_mul ha.ne' hn0]
          ring
        have h2 : a * n * Real.log (a * n) ≤ t * Real.posLog t :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans
            (hmono (by positivity) (hlow x))
        have h3 : -(a * n * Real.log a) ≤ a * n * |Real.log a| := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
        linarith
      rw [Real.log_of_nat_eq_posLog]
      rw [← mul_le_mul_iff_of_pos_left ha]
      calc a * (n * Real.log n) = a * n * Real.log n := by ring
        _ ≤ t * Real.posLog t + a * n * |Real.log a| := key
        _ = a * (a⁻¹ * (t * Real.posLog t) + |Real.log a| * n) := by
          field_simp
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_add_left (Measurable.of_discrete.const_mul _),
      lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn⟩
  · intro h
    have hpt : ∀ x : V → ℕ, ENNReal.ofReal ((fun S => (x S : ℝ)) ⬝ᵥ v *
          Real.posLog ((fun S => (x S : ℝ)) ⬝ᵥ v)) ≤
        ENNReal.ofReal B * ENNReal.ofReal ((∑ S, x S : ℕ) * Real.posLog (∑ S, x S : ℕ)) +
          ENNReal.ofReal (B * Real.posLog B) * ((∑ S, x S : ℕ) : ℝ≥0∞) := fun x => by
      set n : ℕ := ∑ S, x S
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_mul (mul_nonneg hB Real.posLog_nonneg)]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
      have h1 := hmono (ht0 x) ((dotProduct_le_sum_mul_sum x hv0).trans_eq (mul_comm _ _))
      refine h1.trans ?_
      calc B * n * Real.posLog (B * n) ≤ B * n * (Real.posLog B + Real.posLog n) :=
            mul_le_mul_of_nonneg_left Real.posLog_mul (by positivity)
        _ = B * (n * Real.posLog n) + B * Real.posLog B * n := by ring
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_add_left (Measurable.of_discrete.const_mul _),
      lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn⟩

end LLogLProjection

section Wald

variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- **Wald's identity for a function of the offspring vectors of a generation**, on an event `A`
known at time `n`, in `ℝ≥0∞`: `𝔼[∑ R, ∑_{i < Z n R} f R (ω n (R, i)); A] =
∑ R, (∫⁻ f R dμ R) · 𝔼[Z n R; A]`. -/
theorem setLIntegral_sum_offspring (z₀ : V → ℕ) (f : V → (V → ℕ) → ℝ≥0∞) {n : ℕ}
    {A : Set (ℕ → V × ℕ → V → ℕ)} (hA : MeasurableSet[filtration n] A) :
    ∫⁻ ω in A, ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), f R (ω n (R, i))
        ∂(offspringArrayLaw μ) =
      ∑ R, (∫⁻ x, f R x ∂μ R) *
        ∫⁻ ω in A, (generationVector z₀ n ω R : ℝ≥0∞) ∂(offspringArrayLaw μ) := by
  classical
  have hA' : MeasurableSet A := filtration.le n A hA
  have hZ : ∀ R, Measurable fun ω : ℕ → V × ℕ → V → ℕ => (generationVector z₀ n ω R : ℝ≥0∞) :=
    fun R => measurable_from_nat.comp ((measurable_pi_apply R).comp
      (measurable_generationVector z₀ n))
  have key := lintegral_mul_sum_finset_eq_of_indep (𝓖 := filtration n) (filtration.le n)
    (X := fun (j : V × ℕ) (ω : ℕ → V × ℕ → V → ℕ) => ω n j)
    (fun j => (measurable_pi_apply j).comp (measurable_pi_apply n))
    (indep_filtration_row μ n)
    (measurableSet_biUnion_singleton_product_range_eq fun R =>
      (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ n))
    (g := A.indicator 1) (measurable_const.indicator hA)
    (f := fun j x => f j.1 x) (fun _ => Measurable.of_discrete)
    (c := fun j => ∫⁻ x, f j.1 x ∂μ j.1) fun j => by
      obtain ⟨R, i⟩ := j
      rw [← lintegral_map (f := f R) Measurable.of_discrete
        ((measurable_pi_apply (R, i)).comp (measurable_pi_apply n)), map_offspring]
  simp only [sum_biUnion_singleton_product, sum_const, card_range, nsmul_eq_mul,
    Function.comp_apply] at key
  rw [← lintegral_indicator hA']
  have e1 : ∀ ω, A.indicator (fun ω => ∑ R, ∑ i ∈ range (generationVector z₀ n ω R),
      f R (ω n (R, i))) ω = A.indicator 1 ω * ∑ R, ∑ i ∈ range (generationVector z₀ n ω R),
        f R (ω n (R, i)) := fun ω => by
    by_cases hω : ω ∈ A <;> simp [hω]
  have e2 : ∀ ω, A.indicator 1 ω * ∑ R, (generationVector z₀ n ω R : ℝ≥0∞) * ∫⁻ x, f R x ∂μ R =
      ∑ R, (∫⁻ x, f R x ∂μ R) * A.indicator (fun ω => (generationVector z₀ n ω R : ℝ≥0∞)) ω :=
    fun ω => by
      by_cases hω : ω ∈ A <;> simp [hω, mul_comm]
  rw [lintegral_congr e1, key, lintegral_congr e2,
    lintegral_finsetSum _ fun R _ => ((hZ R).indicator hA').const_mul _]
  simp_rw [lintegral_const_mul _ ((hZ _).indicator hA'), lintegral_indicator hA']

/-- A sum over a generation of a function of the offspring vectors is known at the next time. -/
theorem measurable_sum_offspring (z₀ : V → ℕ) (g : V → (V → ℕ) → ℝ) (n : ℕ) :
    Measurable[filtration (n + 1)] fun ω : ℕ → V × ℕ → V → ℕ =>
      ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), g R (ω n (R, i)) :=
  measurable_apply_of_measurableSet_eq (mΩ := filtration (n + 1)) (Z := fun ω => ω n)
    (measurable_filtration_apply n.lt_succ_self) (T := generationVector z₀ n)
    (fun b => ((measurable_generationVector_filtration z₀ n).mono (filtration.mono n.le_succ)
      le_rfl) (measurableSet_singleton b))
    (F := fun b r => ∑ R, ∑ i ∈ range (b R), g R (r (R, i)))
    fun _ => Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
      Measurable.of_discrete.comp (measurable_pi_apply _)


/-- Under a real mean matrix, a sum over a generation of a nonnegative integrable function of the
offspring vectors is integrable. -/
theorem integrable_sum_offspring (hM : HasMeanMatrix μ M) (z₀ : V → ℕ)
    {g : V → (V → ℕ) → ℝ} (hg0 : ∀ R x, 0 ≤ g R x) (hgi : ∀ R, Integrable (g R) (μ R)) (n : ℕ) :
    Integrable (fun ω : ℕ → V × ℕ → V → ℕ =>
      ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), g R (ω n (R, i))) (offspringArrayLaw μ) := by
  have hm := (measurable_sum_offspring z₀ g n).mono (filtration.le _) le_rfl
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω =>
    sum_nonneg fun R _ => sum_nonneg fun i _ => hg0 _ _)).2 ?_⟩
  have e : ∀ ω : ℕ → V × ℕ → V → ℕ,
      ENNReal.ofReal (∑ R, ∑ i ∈ range (generationVector z₀ n ω R), g R (ω n (R, i))) =
        ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), ENNReal.ofReal (g R (ω n (R, i))) :=
    fun ω => by
      rw [ENNReal.ofReal_sum_of_nonneg fun R _ => sum_nonneg fun i _ => hg0 _ _]
      exact sum_congr rfl fun R _ => ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 _ _
  have h := setLIntegral_sum_offspring (μ := μ) z₀ (fun R x => ENNReal.ofReal (g R x))
    (n := n) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [lintegral_congr e, h]
  exact ENNReal.sum_lt_top.2 fun R _ => ENNReal.mul_lt_top (hgi R).lintegral_lt_top
    (lintegral_generationVector_ne_top hM z₀ n R).lt_top

/-- **Wald's identity for a function of the offspring vectors**, real form: under a real mean
matrix, on an event `A` known at time `n`, for nonnegative integrable `g R`,
`𝔼[∑ R, ∑_{i < Z n R} g R (ω n (R, i)); A] = ∑ R, (∫ g R dμ R) · 𝔼[Z n R; A]`. -/
theorem setIntegral_sum_offspring (hM : HasMeanMatrix μ M) (z₀ : V → ℕ)
    {g : V → (V → ℕ) → ℝ} (hg0 : ∀ R x, 0 ≤ g R x) (hgi : ∀ R, Integrable (g R) (μ R)) {n : ℕ}
    {A : Set (ℕ → V × ℕ → V → ℕ)} (hA : MeasurableSet[filtration n] A) :
    ∫ ω in A, ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), g R (ω n (R, i))
        ∂(offspringArrayLaw μ) =
      ∑ R, (∫ x, g R x ∂μ R) *
        ∫ ω in A, (generationVector z₀ n ω R : ℝ) ∂(offspringArrayLaw μ) := by
  have hm := (measurable_sum_offspring z₀ g n).mono (filtration.le _) le_rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
    sum_nonneg fun R _ => sum_nonneg fun i _ => hg0 _ _) hm.aestronglyMeasurable]
  have e : ∀ ω : ℕ → V × ℕ → V → ℕ,
      ENNReal.ofReal (∑ R, ∑ i ∈ range (generationVector z₀ n ω R), g R (ω n (R, i))) =
        ∑ R, ∑ i ∈ range (generationVector z₀ n ω R), ENNReal.ofReal (g R (ω n (R, i))) :=
    fun ω => by
      rw [ENNReal.ofReal_sum_of_nonneg fun R _ => sum_nonneg fun i _ => hg0 _ _]
      exact sum_congr rfl fun R _ => ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 _ _
  have hZ : ∀ R, ∫⁻ ω in A, (generationVector z₀ n ω R : ℝ≥0∞) ∂(offspringArrayLaw μ) ≠ ⊤ :=
    fun R => ne_top_of_le_ne_top (lintegral_generationVector_ne_top hM z₀ n R)
      (setLIntegral_le_lintegral _ _)
  rw [lintegral_congr e, setLIntegral_sum_offspring (μ := μ) z₀
    (fun R x => ENNReal.ofReal (g R x)) hA,
    ENNReal.toReal_sum fun R _ => ENNReal.mul_ne_top (hgi R).lintegral_lt_top.ne (hZ R)]
  refine sum_congr rfl fun R _ => ?_
  rw [ENNReal.toReal_mul, ← ofReal_integral_eq_lintegral_ofReal (hgi R) (ae_of_all _ (hg0 R)),
    ENNReal.toReal_ofReal (integral_nonneg (hg0 R)), setIntegral_generationVector]

end Wald

section TruncatedMartingale

variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}
  {v : V → ℝ} {ρ : ℝ}

variable (μ) in
/-- The truncated increment of generation `k`: the offspring vectors of generation `k`, each cut
at the level `ρ ^ k` on its total number of children, projected on `v`, centred and normalised,
`ρ ^ (-(k + 1)) ∑ R, ∑_{i < Z k R} (⟨lowerPart (ρ ^ k) (ω k (R, i)), v⟩ - lowerMean μ v (ρ ^ k) R)`.
JUNK VALUE: `0` at `ρ = 0`. -/
def truncatedIncrement (v : V → ℝ) (ρ : ℝ) (z₀ : V → ℕ) (k : ℕ) (ω : ℕ → V × ℕ → V → ℕ) : ℝ :=
  (∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
    ((fun S => (lowerPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v - lowerMean μ v (ρ ^ k) R)) /
      ρ ^ (k + 1)

variable (μ) in
/-- The truncated martingale: the sum of the truncated increments of the generations before
`n`. -/
def truncatedMartingale (v : V → ℝ) (ρ : ℝ) (z₀ : V → ℕ) (n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) : ℝ :=
  ∑ k ∈ range n, truncatedIncrement μ v ρ z₀ k ω

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- The truncated increment of generation `k` is known at time `k + 1`. -/
theorem measurable_truncatedIncrement (z₀ : V → ℕ) (k : ℕ) :
    Measurable[filtration (k + 1)] (truncatedIncrement μ v ρ z₀ k) :=
  (measurable_sum_offspring z₀ (fun R x => (fun S => (lowerPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v -
    lowerMean μ v (ρ ^ k) R) k).div_const _

/-- **The second moment of a cut generation**, in `ℝ≥0∞`: under a real mean matrix, for `v ≥ 0` and
a level `c ≥ 0`, the sum over generation `k` of the centred `⟨lowerPart c (ω k (R, i)), v⟩` has
second moment `𝔼[∑ R, Z k R · σ R]`, `σ R` the variance of `⟨lowerPart c x, v⟩` under `μ R`. -/
theorem lintegral_ofReal_sq_sum_lowerPart_sub (hM : HasMeanMatrix μ M) (hv : 0 ≤ v) {c : ℝ}
    (hc : 0 ≤ c) (z₀ : V → ℕ) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
        ((fun S => (lowerPart c (ω k (R, i)) S : ℝ)) ⬝ᵥ v - lowerMean μ v c R)) ^ 2)
        ∂(offspringArrayLaw μ) =
      ∫⁻ ω, ENNReal.ofReal ((fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ
        fun R => ∫ x, ((fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v - lowerMean μ v c R) ^ 2 ∂μ R)
        ∂(offspringArrayLaw μ) := by
  classical
  set g : V → (V → ℕ) → ℝ :=
    fun R x => (fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v - lowerMean μ v c R with hgdef
  set Y : V × ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ := fun j ω => g j.1 (ω k j) with hYdef
  set G : (V × ℕ → V → ℕ) → V × ℕ → ℝ := fun x j => g j.1 (x j) with hGdef
  have hGm : Measurable G :=
    measurable_pi_lambda _ fun j => (Measurable.of_discrete (f := g j.1)).comp
      (measurable_pi_apply j)
  have hY : ∀ j, Measurable (Y j) := fun j =>
    ((measurable_pi_apply j).comp hGm).comp (measurable_pi_apply k)
  have hYi : iIndepFun Y (offspringArrayLaw μ) :=
    (iIndepFun_offspring μ k).comp (fun j x => g j.1 x) fun j => Measurable.of_discrete
  have hind : Indep (filtration k)
      (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) (offspringArrayLaw μ) :=
    indep_of_indep_of_le_right (indep_filtration_row μ k)
      (measurable_iff_comap_le.1 (hGm.comp (comap_measurable _)))
  have hY2 : ∀ j, MemLp (Y j) 2 (offspringArrayLaw μ) := fun j => by
    refine MemLp.of_bound (hY j).aestronglyMeasurable (c * ∑ S, v S + |lowerMean μ v c j.1|)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_of_nonneg (dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv)]
    exact dotProduct_lowerPart_le hc _ hv
  have h0 : ∀ j, ∫ ω, Y j ω ∂(offspringArrayLaw μ) = 0 := fun j => by
    rw [integral_comp_offspring (g j.1), hgdef]
    simp only
    rw [integral_sub (hM.integrable_dotProduct_of_le (lowerPart_le c) v j.1) (integrable_const _),
      lowerMean]
    simp
  have hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂(offspringArrayLaw μ) =
      ∫ x, ((fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v - lowerMean μ v c j.1) ^ 2 ∂μ j.1 :=
    fun j => integral_comp_offspring (fun x => g j.1 x ^ 2) k j
  have hS := measurableSet_biUnion_singleton_product_range_eq (𝓖 := filtration k) fun R =>
    (measurable_pi_apply R).comp (measurable_generationVector_filtration z₀ k)
  have key := lintegral_ofReal_sq_sum_finset_eq_of_indep (filtration.le k) hY hYi hind hS hY2 h0
    hσ
  simp only [sum_biUnion_singleton_product, hYdef, sum_const, card_range, nsmul_eq_mul] at key
  exact key

/-- **The second moment of a truncated increment**: under a real mean matrix, for `v ≥ 0` and
`ρ > 0`, the truncated increment of generation `k` is square-integrable with
`𝔼[d_k²] = ⟨R ↦ 𝔼[Z k R], σ⟩ / ρ ^ (2 (k + 1))`, `σ R` the variance of `⟨lowerPart (ρ ^ k) x, v⟩`
under `μ R`. -/
theorem memLp_truncatedIncrement_and_integral_sq (hM : HasMeanMatrix μ M) (hv : 0 ≤ v)
    (hρ : 0 < ρ) (z₀ : V → ℕ) (k : ℕ) :
    MemLp (truncatedIncrement μ v ρ z₀ k) 2 (offspringArrayLaw μ) ∧
      ∫ ω, truncatedIncrement μ v ρ z₀ k ω ^ 2 ∂(offspringArrayLaw μ) =
        ((fun R => ∫ ω, (generationVector z₀ k ω R : ℝ) ∂(offspringArrayLaw μ)) ⬝ᵥ
          fun R => ∫ x, ((fun S => (lowerPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v -
            lowerMean μ v (ρ ^ k) R) ^ 2 ∂μ R) / ρ ^ (2 * (k + 1)) := by
  set σ : V → ℝ := fun R => ∫ x, ((fun S => (lowerPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v -
    lowerMean μ v (ρ ^ k) R) ^ 2 ∂μ R
  set N : (ℕ → V × ℕ → V → ℕ) → ℝ := fun ω => ∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
    ((fun S => (lowerPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v - lowerMean μ v (ρ ^ k) R)
  have hNm : Measurable N := (measurable_sum_offspring z₀ (fun R x =>
    (fun S => (lowerPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v - lowerMean μ v (ρ ^ k) R) k).mono
      (filtration.le _) le_rfl
  have hσ : ∀ R, 0 ≤ σ R := fun R => integral_nonneg fun _ => sq_nonneg _
  have key : ∫⁻ ω, ENNReal.ofReal (N ω ^ 2) ∂(offspringArrayLaw μ) =
      ∫⁻ ω, ENNReal.ofReal ((fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ σ)
        ∂(offspringArrayLaw μ) :=
    lintegral_ofReal_sq_sum_lowerPart_sub hM hv (pow_nonneg hρ.le k) z₀ k
  have hI := integrable_dotProduct_generationVector hM z₀ k σ
  have hsq : Integrable (fun ω => N ω ^ 2) (offspringArrayLaw μ) := by
    refine ⟨(hNm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun ω => sq_nonneg _)).2 ?_⟩
    rw [key]
    exact hI.lintegral_lt_top
  have hNL2 : MemLp N 2 (offspringArrayLaw μ) :=
    (memLp_two_iff_integrable_sq hNm.aestronglyMeasurable).2 hsq
  have hNsq : ∫ ω, N ω ^ 2 ∂(offspringArrayLaw μ) =
      (fun R => ∫ ω, (generationVector z₀ k ω R : ℝ) ∂(offspringArrayLaw μ)) ⬝ᵥ σ := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      hsq.aestronglyMeasurable, key, ← integral_eq_lintegral_of_nonneg_ae
      (f := fun ω => (fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ σ)
      (ae_of_all _ fun ω => dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hσ) hI.1]
    simp only [dotProduct]
    rw [integral_finsetSum _ fun R _ => (integrable_generationVector hM z₀ k R).mul_const _]
    simp only [integral_mul_const]
  have hfun : truncatedIncrement μ v ρ z₀ k = fun ω => N ω / ρ ^ (k + 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]
    simpa [div_eq_mul_inv, mul_comm] using hNL2.const_mul (ρ ^ (k + 1))⁻¹
  rw [hfun]
  simp_rw [div_pow]
  rw [integral_div, hNsq, ← pow_mul, mul_comm (k + 1) 2]

/-- For `v ≥ 0` and a level `c ≥ 0`, the variance of the projected cut part is at most `(∑ S, v S)²`
times the second moment of its total number of children. -/
theorem integral_sq_sub_lowerMean_le (hv : 0 ≤ v) {c : ℝ} (hc : 0 ≤ c) (R : V) :
    ∫ x, ((fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v - lowerMean μ v c R) ^ 2 ∂μ R ≤
      (∑ S, v S) ^ 2 * ∫ x, ((∑ S, lowerPart c x S : ℕ) : ℝ) ^ 2 ∂μ R := by
  have hm : AEStronglyMeasurable (fun x : V → ℕ => (fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v)
      (μ R) := Measurable.of_discrete.aestronglyMeasurable
  have h1 := variance_le_expectation_sq hm
  rw [variance_eq_integral hm.aemeasurable] at h1
  have hsz : ∀ x : V → ℕ, ((∑ S, lowerPart c x S : ℕ) : ℝ) ≤ c := fun x => by
    rw [sum_lowerPart]
    split_ifs with h
    · exact h
    · simpa using hc
  have hint : Integrable (fun x : V → ℕ => ((∑ S, lowerPart c x S : ℕ) : ℝ) ^ 2) (μ R) :=
    Integrable.of_bound (C := c ^ 2) Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hsz x) 2)
  have hint2 : Integrable (fun x : V → ℕ => ((fun S => (lowerPart c x S : ℝ)) ⬝ᵥ v) ^ 2) (μ R) :=
    Integrable.of_bound (C := (c * ∑ S, v S) ^ 2) Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv)
          (dotProduct_lowerPart_le hc x hv) 2)
  refine h1.trans ?_
  rw [← integral_const_mul]
  refine integral_mono hint2 (hint.const_mul _) fun x => ?_
  simp only [Pi.pow_apply]
  rw [← mul_pow]
  refine pow_le_pow_left₀ (dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv) ?_ 2
  rw [mul_comm]
  exact dotProduct_le_sum_mul_sum _ hv

/-- **The truncated martingale is a martingale**: under a real mean matrix, for `v ≥ 0` and
`ρ > 0`, the sum of the truncated increments is a martingale for the filtration by generations. -/
theorem martingale_truncatedMartingale (hM : HasMeanMatrix μ M) (hv : 0 ≤ v) (hρ : 0 < ρ)
    (z₀ : V → ℕ) :
    Martingale (truncatedMartingale μ v ρ z₀) filtration (offspringArrayLaw μ) := by
  have hL2 := fun k => (memLp_truncatedIncrement_and_integral_sq hM hv hρ z₀ k).1
  have hint : ∀ n, Integrable (truncatedMartingale μ v ρ z₀ n) (offspringArrayLaw μ) := fun n =>
    integrable_finsetSum _ fun k _ => (hL2 k).integrable one_le_two
  have hmeas : ∀ n, Measurable[filtration n] (truncatedMartingale μ v ρ z₀ n) := fun n =>
    Finset.measurable_sum _ fun k hk => (measurable_truncatedIncrement z₀ k).mono
      (filtration.mono (mem_range.1 hk)) le_rfl
  refine martingale_nat (fun n => (hmeas n).stronglyMeasurable) hint fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n) (hint (n + 1))
    (fun A _ _ => (hint n).integrableOn) (fun A hA _ => ?_)
    (hmeas n).stronglyMeasurable.aestronglyMeasurable
  have hsplit : truncatedMartingale μ v ρ z₀ (n + 1) =
      fun ω => truncatedMartingale μ v ρ z₀ n ω + truncatedIncrement μ v ρ z₀ n ω := by
    ext ω
    simp only [truncatedMartingale, sum_range_succ]
  have hg0 : ∀ (R : V) (x : V → ℕ), 0 ≤ (fun S => (lowerPart (ρ ^ n) x S : ℝ)) ⬝ᵥ v :=
    fun _ _ => dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv
  have hgi := fun R => hM.integrable_dotProduct_of_le (lowerPart_le (ρ ^ n)) v R
  have hzero : ∫ ω in A, truncatedIncrement μ v ρ z₀ n ω ∂(offspringArrayLaw μ) = 0 := by
    simp only [truncatedIncrement, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [integral_div, integral_sub
      (integrable_sum_offspring hM z₀ hg0 hgi n).integrableOn
      (integrable_finsetSum _ fun R _ =>
        (integrable_generationVector hM z₀ n R).mul_const _).integrableOn,
      setIntegral_sum_offspring hM z₀ hg0 hgi hA,
      integral_finsetSum _ fun R _ => ((integrable_generationVector hM z₀ n R).mul_const _
        ).integrableOn]
    simp only [integral_mul_const, lowerMean, mul_comm, sub_self, zero_div]
  rw [hsplit, integral_add (hint n).integrableOn ((hL2 n).integrable one_le_two).integrableOn,
    hzero, add_zero]

/-- The truncated martingale is square-integrable under a real mean matrix, for `v ≥ 0` and `ρ > 0`.
-/
theorem memLp_truncatedMartingale (hM : HasMeanMatrix μ M) (hv : 0 ≤ v) (hρ : 0 < ρ)
    (z₀ : V → ℕ) (n : ℕ) : MemLp (truncatedMartingale μ v ρ z₀ n) 2 (offspringArrayLaw μ) :=
  memLp_finsetSum (range n) fun k _ => (memLp_truncatedIncrement_and_integral_sq hM hv hρ z₀ k).1

/-- Under a real mean matrix, for `v ≥ 0` and `ρ > 0`, the second moment of the truncated martingale
is the sum of those of its increments. -/
theorem integral_sq_truncatedMartingale (hM : HasMeanMatrix μ M) (hv : 0 ≤ v) (hρ : 0 < ρ)
    (z₀ : V → ℕ) (n : ℕ) :
    ∫ ω, truncatedMartingale μ v ρ z₀ n ω ^ 2 ∂(offspringArrayLaw μ) =
      ∑ k ∈ range n, ∫ ω, truncatedIncrement μ v ρ z₀ k ω ^ 2 ∂(offspringArrayLaw μ) := by
  induction n with
  | zero => simp [truncatedMartingale]
  | succ n ih =>
    have h := (martingale_truncatedMartingale hM hv hρ z₀).integral_sub_sq_eq
      (memLp_truncatedMartingale hM hv hρ z₀) n.le_succ
    have hd : ∀ ω, truncatedMartingale μ v ρ z₀ (n + 1) ω - truncatedMartingale μ v ρ z₀ n ω =
        truncatedIncrement μ v ρ z₀ n ω := fun ω => by
      simp only [truncatedMartingale, sum_range_succ, add_sub_cancel_left]
    simp_rw [hd] at h
    rw [sum_range_succ, ← ih, h]
    ring

/-- **The truncated martingale is bounded in `L²`**: under a real mean matrix `M` with a strictly
positive right eigenvector `M *ᵥ v = ρ • v` and `ρ > 1` (no `L log L`, no second moment), the
second moments of the truncated martingale are bounded. -/
theorem exists_integral_sq_truncatedMartingale_le (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ) (z₀ : V → ℕ) :
    ∃ C : ℝ, ∀ n, ∫ ω, truncatedMartingale μ v ρ z₀ n ω ^ 2 ∂(offspringArrayLaw μ) ≤ C := by
  have hρ0 : 0 < ρ := by linarith
  have hv0 : 0 ≤ v := fun R => (hvpos R).le
  set z := (fun R => (z₀ R : ℝ)) ⬝ᵥ v
  have hz : 0 ≤ z := dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0
  set B := ∑ S, v S
  set K : V → ℝ := fun R => z * B ^ 2 / (v R * ρ ^ 2)
  have hK : ∀ R, 0 ≤ K R := fun R => by have := hvpos R; positivity
  set L : ℕ → (V → ℕ) → ℝ := fun k y => ((∑ S, lowerPart (ρ ^ k) y S : ℕ) : ℝ) ^ 2 / ρ ^ k
  have hL0 : ∀ k y, 0 ≤ L k y := fun k y => by positivity
  set x : ℕ → ℝ := fun k => ∫ ω, truncatedIncrement μ v ρ z₀ k ω ^ 2 ∂(offspringArrayLaw μ)
  have hx0 : ∀ k, 0 ≤ x k := fun k => integral_nonneg fun _ => sq_nonneg _
  have hxle : ∀ k, ENNReal.ofReal (x k) ≤
      ∑ R, ENNReal.ofReal (K R) * ∫⁻ y, ENNReal.ofReal (L k y) ∂μ R := by
    intro k
    have hsz : ∀ y : V → ℕ, ((∑ S, lowerPart (ρ ^ k) y S : ℕ) : ℝ) ≤ ρ ^ k := fun y => by
      rw [sum_lowerPart]
      split_ifs with h
      · exact h
      · simpa using pow_nonneg hρ0.le k
    have hLi : ∀ R, Integrable (L k) (μ R) := fun R =>
      Integrable.of_bound (C := (ρ ^ k) ^ 2 / ρ ^ k) Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (hL0 k y)]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsz y) 2)
            (pow_nonneg hρ0.le k))
    have hreal : x k ≤ ∑ R, K R * ∫ y, L k y ∂μ R := by
      simp only [x]
      rw [(memLp_truncatedIncrement_and_integral_sq hM hv0 hρ0 z₀ k).2, dotProduct, sum_div]
      refine sum_le_sum fun R _ => ?_
      have hZ := integral_generationVector_le hM hv hvpos z₀ k R
      have hσ := integral_sq_sub_lowerMean_le (μ := μ) hv0 (pow_nonneg hρ0.le k) R
      have hσ0 : 0 ≤ ∫ y, ((fun S => (lowerPart (ρ ^ k) y S : ℝ)) ⬝ᵥ v -
          lowerMean μ v (ρ ^ k) R) ^ 2 ∂μ R := integral_nonneg fun _ => sq_nonneg _
      have hvR := hvpos R
      simp only [L, K]
      rw [integral_div]
      calc (∫ ω, (generationVector z₀ k ω R : ℝ) ∂(offspringArrayLaw μ)) *
            (∫ y, ((fun S => (lowerPart (ρ ^ k) y S : ℝ)) ⬝ᵥ v - lowerMean μ v (ρ ^ k) R) ^ 2
              ∂μ R) / ρ ^ (2 * (k + 1))
          ≤ (ρ ^ k * z / v R) * ((∑ S, v S) ^ 2 *
              ∫ y, ((∑ S, lowerPart (ρ ^ k) y S : ℕ) : ℝ) ^ 2 ∂μ R) / ρ ^ (2 * (k + 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul hZ hσ hσ0 (by positivity)) (by positivity)
        _ = z * (∑ S, v S) ^ 2 / (v R * ρ ^ 2) *
              ((∫ y, ((∑ S, lowerPart (ρ ^ k) y S : ℕ) : ℝ) ^ 2 ∂μ R) / ρ ^ k) := by
            field_simp
            ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (hK R)
      (integral_nonneg fun y => hL0 k y)]
    refine sum_congr rfl fun R _ => ?_
    rw [ENNReal.ofReal_mul (hK R), ofReal_integral_eq_lintegral_ofReal (hLi R)
      (ae_of_all _ (hL0 k))]
  have hpt : ∀ y : V → ℕ, ∑' k, ENNReal.ofReal (L k y) ≤
      ENNReal.ofReal (ρ / (ρ - 1)) * ((∑ S, y S : ℕ) : ℝ≥0∞) := fun y => by
    refine le_of_eq_of_le (tsum_congr fun k => ?_)
      ((ENNReal.tsum_ite_le_pow_le hρ (∑ S, y S)).trans (le_of_eq ?_))
    · simp only [L, sum_lowerPart]
      split_ifs <;> simp
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg hρ0.le (by linarith))]
      congr 1
      ring
  have hfinR : ∀ R, ∑' k, ∫⁻ y, ENNReal.ofReal (L k y) ∂μ R ≠ ⊤ := fun R => by
    rw [← lintegral_tsum fun k => Measurable.of_discrete.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul _ Measurable.of_discrete]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM.lintegral_sum_ne_top R)
  have hfin : ∑' k, ENNReal.ofReal (x k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hxle)
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp_rw [ENNReal.tsum_mul_left]
    exact ENNReal.sum_ne_top.2 fun R _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinR R)
  refine ⟨(∑' k, ENNReal.ofReal (x k)).toReal, fun n => ?_⟩
  rw [integral_sq_truncatedMartingale hM hv0 hρ0 z₀ n,
    ← ENNReal.toReal_ofReal (sum_nonneg fun k _ => hx0 k),
    ENNReal.ofReal_sum_of_nonneg fun k _ => hx0 k]
  exact ENNReal.toReal_mono hfin (ENNReal.sum_le_tsum _)

end TruncatedMartingale

section UniformIntegrability

variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}
  {v : V → ℝ} {ρ : ℝ}

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The large offspring vectors have a summable mean** under `L log L`: for `v ≥ 0`, `ρ > 1`,
a finite mean and `𝔼[|ξ| log |ξ|] < ∞` for the offspring vector `ξ` of type `R`, the means
`𝔼[⟨ξ, v⟩; |ξ| > ρ ^ k]` have a finite sum over `k`. -/
theorem tsum_ofReal_upperMean_ne_top (hM : HasMeanMatrix μ M) (hv : 0 ≤ v) (hρ : 1 < ρ) (R : V)
    (hlog : ∫⁻ x, ENNReal.ofReal ((∑ S, x S : ℕ) * Real.log (∑ S, x S : ℕ)) ∂μ R ≠ ⊤) :
    ∑' k, ENNReal.ofReal (upperMean μ v (ρ ^ k) R) ≠ ⊤ := by
  have hlρ : 0 < Real.log ρ := Real.log_pos hρ
  set B := ∑ S, v S
  have hB : 0 ≤ B := sum_nonneg fun S _ => hv S
  have hu0 : ∀ (c : ℝ) (x : V → ℕ), 0 ≤ (fun S => (upperPart c x S : ℝ)) ⬝ᵥ v := fun _ _ =>
    dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv
  have he : ∀ k, ENNReal.ofReal (upperMean μ v (ρ ^ k) R) =
      ∫⁻ x, ENNReal.ofReal ((fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v) ∂μ R := fun k =>
    ofReal_integral_eq_lintegral_ofReal (hM.integrable_dotProduct_of_le (upperPart_le _) v R)
      (ae_of_all _ (hu0 _))
  simp_rw [he]
  rw [← lintegral_tsum fun k => Measurable.of_discrete.aemeasurable]
  have hpt : ∀ x : V → ℕ, ∑' k, ENNReal.ofReal ((fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v) ≤
      ENNReal.ofReal B * ((∑ S, x S : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (B / Real.log ρ) *
          ENNReal.ofReal ((∑ S, x S : ℕ) * Real.log (∑ S, x S : ℕ)) := fun x => by
    have hle : ∀ k, ENNReal.ofReal ((fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v) ≤
        ENNReal.ofReal ((∑ S, x S : ℕ) * B) *
          if ρ ^ k < ((∑ S, x S : ℕ) : ℝ) then 1 else 0 := fun k => by
      unfold upperPart
      split_ifs with h1 h2 h2
      · exact absurd h2 (not_lt.2 h1)
      · simp
      · rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (dotProduct_le_sum_mul_sum _ hv)
      · exact absurd (not_le.1 h1) h2
    refine (ENNReal.tsum_le_tsum hle).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hj := Real.log_natCast_nonneg (∑ S, x S)
    calc ENNReal.ofReal ((∑ S, x S : ℕ) * B) *
          ∑' k, (if ρ ^ k < ((∑ S, x S : ℕ) : ℝ) then 1 else 0 : ℝ≥0∞)
        ≤ ENNReal.ofReal ((∑ S, x S : ℕ) * B) *
            ENNReal.ofReal (1 + Real.log (∑ S, x S : ℕ) / Real.log ρ) := by
          gcongr
          exact ENNReal.tsum_ite_pow_lt_le hρ _
      _ = ENNReal.ofReal B * ((∑ S, x S : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (B / Real.log ρ) *
              ENNReal.ofReal ((∑ S, x S : ℕ) * Real.log (∑ S, x S : ℕ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (div_nonneg hB hlρ.le),
            ← ENNReal.ofReal_add (mul_nonneg hB (Nat.cast_nonneg _))
              (mul_nonneg (div_nonneg hB hlρ.le) (mul_nonneg (Nat.cast_nonneg _) hj))]
          congr 1
          field_simp
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_add_left (Measurable.of_discrete.const_mul _),
    lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hM.lintegral_sum_ne_top R), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlog⟩

variable (μ) in
/-- The bound of the untruncated part of generation `k`: the removed parts of the offspring vectors
of generation `k` projected on `v`, and their means,
`ρ ^ (-(k + 1)) ∑ R, ∑_{i < Z k R} (⟨upperPart (ρ ^ k) (ω k (R, i)), v⟩ + upperMean μ v (ρ ^ k) R)`.
JUNK VALUE: `0` at `ρ = 0`, and where the expression is negative.
-/
def largePartBound (v : V → ℝ) (ρ : ℝ) (z₀ : V → ℕ) (k : ℕ) (ω : ℕ → V × ℕ → V → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
    ((fun S => (upperPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v + upperMean μ v (ρ ^ k) R)) /
      ρ ^ (k + 1))

omit [∀ R, IsProbabilityMeasure (μ R)] in
theorem measurable_largePartBound (z₀ : V → ℕ) (k : ℕ) :
    Measurable (largePartBound μ v ρ z₀ k) :=
  ENNReal.measurable_ofReal.comp (((measurable_sum_offspring z₀ (fun R x =>
    (fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v + upperMean μ v (ρ ^ k) R) k).mono
      (filtration.le _) le_rfl).div_const _)

/-- The mean of the bound of the untruncated part of generation `k`, under a real mean matrix `M`,
for a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 0`: at most
`∑ R, 2 ⟨z₀, v⟩ / (ρ v R) · upperMean μ v (ρ ^ k) R`. -/
theorem lintegral_largePartBound_le (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 0 < ρ) (z₀ : V → ℕ) (k : ℕ) :
    ∫⁻ ω, largePartBound μ v ρ z₀ k ω ∂(offspringArrayLaw μ) ≤
      ∑ R, ENNReal.ofReal (2 * ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) / (ρ * v R)) *
        ENNReal.ofReal (upperMean μ v (ρ ^ k) R) := by
  have hv0 : 0 ≤ v := fun R => (hvpos R).le
  set z := (fun R => (z₀ R : ℝ)) ⬝ᵥ v
  have hz : 0 ≤ z := dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0
  have hb : ∀ R, 0 ≤ upperMean μ v (ρ ^ k) R := upperMean_nonneg hv0 _
  have hg0 : ∀ (R : V) (x : V → ℕ),
      0 ≤ (fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v + upperMean μ v (ρ ^ k) R := fun R x =>
    add_nonneg (dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0) (hb R)
  have hgi : ∀ R, Integrable (fun x : V → ℕ =>
      (fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v + upperMean μ v (ρ ^ k) R) (μ R) := fun R =>
    (hM.integrable_dotProduct_of_le (upperPart_le _) v R).add (integrable_const _)
  have hint := (integrable_sum_offspring hM z₀ hg0 hgi k).div_const (ρ ^ (k + 1))
  have hW := setIntegral_sum_offspring hM z₀ hg0 hgi (n := k) (A := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hW
  unfold largePartBound
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => div_nonneg
    (sum_nonneg fun R _ => sum_nonneg fun i _ => hg0 _ _) (pow_nonneg hρ.le _)),
    integral_div, hW]
  simp_rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg zero_le_two hz)
    (mul_pos hρ (hvpos _)).le)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (div_nonneg
    (mul_nonneg zero_le_two hz) (mul_pos hρ (hvpos R)).le) (hb R)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_div]
  refine sum_le_sum fun R _ => ?_
  have hmean : ∫ x, ((fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v + upperMean μ v (ρ ^ k) R)
      ∂μ R = 2 * upperMean μ v (ρ ^ k) R := by
    rw [integral_add (hM.integrable_dotProduct_of_le (upperPart_le _) v R) (integrable_const _),
      integral_const, upperMean]
    simp
    ring
  rw [hmean]
  have hZ := integral_generationVector_le hM hv hvpos z₀ k R
  have hvR := hvpos R
  calc 2 * upperMean μ v (ρ ^ k) R *
        (∫ ω, (generationVector z₀ k ω R : ℝ) ∂(offspringArrayLaw μ)) / ρ ^ (k + 1) ≤
          2 * upperMean μ v (ρ ^ k) R * (ρ ^ k * z / v R) / ρ ^ (k + 1) := by
        gcongr
        exact mul_nonneg zero_le_two (hb R)
    _ = 2 * z / (ρ * v R) * upperMean μ v (ρ ^ k) R := by
        field_simp
        ring

/-- **The untruncated parts have an integrable sum** under `L log L`: under a real mean matrix `M`,
for a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and
`∑ k log k ℙ(|ξ_R| = k) < ∞` at every type, the bounds of the untruncated parts of all generations
have a sum of finite mean. -/
theorem lintegral_tsum_largePartBound_ne_top (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    ∫⁻ ω, ∑' k, largePartBound μ v ρ z₀ k ω ∂(offspringArrayLaw μ) ≠ ⊤ := by
  have hρ0 : 0 < ρ := by linarith
  rw [lintegral_tsum fun k => (measurable_largePartBound z₀ k).aemeasurable]
  refine ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun k => lintegral_largePartBound_le hM hv hvpos hρ0 z₀ k)
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp_rw [ENNReal.tsum_mul_left]
  exact ENNReal.sum_ne_top.2 fun R _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (tsum_ofReal_upperMean_ne_top hM (fun R => (hvpos R).le) hρ R
      (lintegral_ofReal_mul_log_ne_top_iff.2 (hlog R)))

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- One step of the Perron martingale split at the level `ρ ^ k`: the truncated increment plus the
centred, normalised removed parts. Here `M` is the real mean matrix of the offspring laws,
`M *ᵥ v = ρ • v` and `ρ ≠ 0`. -/
theorem dotProduct_div_succ_sub_eq (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v) (hρ : ρ ≠ 0)
    (z₀ : V → ℕ) (k : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    (fun R => (generationVector z₀ (k + 1) ω R : ℝ)) ⬝ᵥ v / ρ ^ (k + 1) -
        (fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ v / ρ ^ k =
      truncatedIncrement μ v ρ z₀ k ω + (∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
        ((fun S => (upperPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v - upperMean μ v (ρ ^ k) R)) /
          ρ ^ (k + 1) := by
  classical
  have h1 := dotProduct_generationVector_succ_sub z₀ k ω v ρ
  rw [sum_biUnion_singleton_product] at h1
  have h2 : ∀ R i, ((fun S => (lowerPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v -
      lowerMean μ v (ρ ^ k) R) + ((fun S => (upperPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v -
        upperMean μ v (ρ ^ k) R) = (fun S => (ω k (R, i) S : ℝ)) ⬝ᵥ v - ρ * v R := fun R i => by
    have h3 := lowerMean_add_upperMean hM v (ρ ^ k) R
    rw [hv, Pi.smul_apply, smul_eq_mul] at h3
    have h4 := dotProduct_lowerPart_add_upperPart (ρ ^ k) (ω k (R, i)) v
    linarith
  rw [truncatedIncrement, ← add_div]
  simp_rw [← sum_add_distrib, h2]
  rw [← h1, pow_succ]
  field_simp

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The untruncated part is dominated**: under a real mean matrix `M`, for a nonnegative right
eigenvector `M *ᵥ v = ρ • v` with `ρ > 0`, the Perron martingale and the truncated martingale differ
by at most `⟨z₀, v⟩ + ∑ k, largePartBound μ v ρ z₀ k`, uniformly in `n`. -/
theorem enorm_dotProduct_div_sub_truncatedMartingale_le (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hv0 : 0 ≤ v) (hρ : 0 < ρ) (z₀ : V → ℕ) (n : ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) :
    ‖(fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n - truncatedMartingale μ v ρ z₀ n ω‖ₑ ≤
      ENNReal.ofReal ((fun R => (z₀ R : ℝ)) ⬝ᵥ v) + ∑' k, largePartBound μ v ρ z₀ k ω := by
  have hz : 0 ≤ (fun R => (z₀ R : ℝ)) ⬝ᵥ v :=
    dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0
  have heq : (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n -
      truncatedMartingale μ v ρ z₀ n ω = (fun R => (z₀ R : ℝ)) ⬝ᵥ v +
        ∑ k ∈ range n, (∑ R, ∑ i ∈ range (generationVector z₀ k ω R),
          ((fun S => (upperPart (ρ ^ k) (ω k (R, i)) S : ℝ)) ⬝ᵥ v - upperMean μ v (ρ ^ k) R)) /
            ρ ^ (k + 1) := by
    have hs := sum_range_sub (fun k => (fun R => (generationVector z₀ k ω R : ℝ)) ⬝ᵥ v / ρ ^ k) n
    simp only [generationVector_zero, pow_zero, div_one] at hs
    simp_rw [dotProduct_div_succ_sub_eq hM hv hρ.ne' z₀ _ ω, sum_add_distrib] at hs
    rw [truncatedMartingale]
    linarith
  have hu0 : ∀ (k : ℕ) (x : V → ℕ), 0 ≤ (fun S => (upperPart (ρ ^ k) x S : ℝ)) ⬝ᵥ v :=
    fun _ _ => dotProduct_nonneg_of_nonneg (fun _ => Nat.cast_nonneg _) hv0
  have hb : ∀ k R, 0 ≤ upperMean μ v (ρ ^ k) R := fun k => upperMean_nonneg hv0 _
  rw [heq]
  refine (enorm_add_le _ _).trans (add_le_add (le_of_eq (Real.enorm_of_nonneg hz)) ?_)
  refine (enorm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum _))
  rw [Real.enorm_eq_ofReal_abs, largePartBound]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_div, abs_of_pos (pow_pos hρ _)]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hρ.le _)
  rw [abs_le]
  constructor
  · rw [← sum_neg_distrib]
    refine sum_le_sum fun R _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hu0 k (ω k (R, i))
    have := hb k R
    linarith
  · refine sum_le_sum fun R _ => sum_le_sum fun i _ => ?_
    have := hb k R
    linarith

/-- **Uniform integrability under `L log L`** (the Kesten–Stigum theorem, multitype): under a real
mean matrix `M` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and the
`L log L` condition on the total number of children of every type,
`∑ k log k ℙ(|ξ_R| = k) < ∞`, the Perron martingale `⟨Z n, v⟩ / ρ ^ n` is uniformly integrable —
the sum of a family dominated by an integrable function and of the truncated martingale, bounded
in `L²`. -/
theorem uniformIntegrable_dotProduct_div (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    UniformIntegrable (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) 1
      (offspringArrayLaw μ) := by
  have hρ0 : 0 < ρ := by linarith
  have hv0 : 0 ≤ v := fun R => (hvpos R).le
  set z := (fun R => (z₀ R : ℝ)) ⬝ᵥ v
  set W : ℕ → (ℕ → V × ℕ → V → ℕ) → ℝ :=
    fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n
  set T := truncatedMartingale μ v ρ z₀
  have hWm : ∀ n, AEStronglyMeasurable (W n) (offspringArrayLaw μ) := fun n =>
    ((integrable_dotProduct_generationVector hM z₀ n v).div_const _).aestronglyMeasurable
  have hTm : ∀ n, AEStronglyMeasurable (T n) (offspringArrayLaw μ) := fun n =>
    (memLp_truncatedMartingale hM hv0 hρ0 z₀ n).1
  have hH : ∫⁻ ω, (ENNReal.ofReal z + ∑' k, largePartBound μ v ρ z₀ k ω)
      ∂(offspringArrayLaw μ) ≠ ⊤ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      lintegral_tsum_largePartBound_ne_top hM hv hvpos hρ hlog z₀⟩
  have hG : UnifIntegrable (fun n => W n - T n) 1 (offspringArrayLaw μ) :=
    unifIntegrable_of_enorm_le hH fun n => ae_of_all _ fun ω =>
      enorm_dotProduct_div_sub_truncatedMartingale_le hM hv hv0 hρ0 z₀ n ω
  obtain ⟨C, hC⟩ := exists_integral_sq_truncatedMartingale_le hM hv hvpos hρ z₀
  have hT : UnifIntegrable T 1 (offspringArrayLaw μ) :=
    unifIntegrable_one_of_eLpNorm_two_le hTm (C := (ENNReal.ofReal √C).toNNReal) fun n => by
      rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
        (memLp_truncatedMartingale hM hv0 hρ0 z₀ n).eLpNorm_two_eq_ofReal_sqrt]
      gcongr
      exact hC n
  have hsum : (fun n => W n - T n) + T = W := by
    ext n ω
    simp
  refine ⟨hWm, hsum ▸ hG.add hT le_rfl (fun n => (hWm n).sub (hTm n)) hTm, z.toNNReal,
    fun n => le_of_eq ?_⟩
  have hnn : ∀ ω, 0 ≤ W n ω := fun ω =>
    div_nonneg (dotProduct_nonneg_of_nonneg (fun R => Nat.cast_nonneg _) hv0)
      (pow_nonneg hρ0.le n)
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_of_nonneg (hnn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_dotProduct_generationVector hM z₀ n v).div_const _) (Eventually.of_forall hnn)]
  rw [integral_dotProduct_div hM z₀ hv hρ0.ne']
  rfl

/-- **The Kesten–Stigum theorem, convergence in `L¹`**: under a real mean matrix `M` with a strictly
positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and `∑ k log k ℙ(|ξ_R| = k) < ∞` for the total
number of children `|ξ_R|` of every type, `⟨Z n, v⟩ / ρ ^ n` converges in `L¹` to its almost sure
limit `W`. -/
theorem tendsto_eLpNorm_one_dotProduct_div_sub_limitProcess (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    Tendsto (fun n => eLpNorm ((fun ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n) -
      filtration.limitProcess
        (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ)) 1 (offspringArrayLaw μ)) atTop (𝓝 0) :=
  (martingale_dotProduct_div hM z₀ hv (by linarith : (0 : ℝ) < ρ).ne'
    ).submartingale.tendsto_eLpNorm_one_limitProcess
    (uniformIntegrable_dotProduct_div hM hv hvpos hρ hlog z₀)

/-- **The Kesten–Stigum theorem, the mean of the limit**: under a real mean matrix `M` with a
strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and `∑ k log k ℙ(|ξ_R| = k) < ∞` for
the total number of children `|ξ_R|` of every type, the limit `W` of `⟨Z n, v⟩ / ρ ^ n` from the
start vector `z₀` has mean `⟨z₀, v⟩`. -/
theorem integral_limitProcess_dotProduct_div_of_summable_mul_log (hM : HasMeanMatrix μ M)
    (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector z₀ n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = (fun R => (z₀ R : ℝ)) ⬝ᵥ v := by
  have h := (martingale_dotProduct_div hM z₀ hv (by linarith : (0 : ℝ) < ρ).ne'
    ).ae_eq_condExp_limitProcess (uniformIntegrable_dotProduct_div hM hv hvpos hρ hlog z₀) 0
  have h2 := integral_congr_ae h
  rw [integral_condExp (filtration.le 0)] at h2
  rw [← h2]
  simp

/-- **The Kesten–Stigum theorem, the mean of the limit from one ancestor**: under a real mean matrix
`M` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and
`∑ k log k ℙ(|ξ_R| = k) < ∞` for the total number of children `|ξ_R|` of every type, from one
type-`R₀` individual the limit `W` of `⟨Z n, v⟩ / ρ ^ n` has mean `v R₀`. -/
theorem integral_limitProcess_dotProduct_div_single_of_summable_mul_log [DecidableEq V]
    (hM : HasMeanMatrix μ M) (hv : M *ᵥ v = ρ • v) (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (R₀ : V) :
    ∫ ω, filtration.limitProcess
      (fun n ω => (fun R => (generationVector (Pi.single R₀ 1) n ω R : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw μ) ω ∂(offspringArrayLaw μ) = v R₀ := by
  rw [integral_limitProcess_dotProduct_div_of_summable_mul_log hM hv hvpos hρ hlog]
  have h : (fun R => ((Pi.single R₀ 1 : V → ℕ) R : ℝ)) = Pi.single R₀ 1 := by
    funext R
    by_cases hR : R = R₀
    · subst hR
      simp
    · simp [hR]
  rw [h, single_dotProduct, one_mul]

end UniformIntegrability

section Identification

variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}
  {v : V → ℝ} {ρ : ℝ}

/-- **The Kesten–Stigum theorem, the null probabilities of the limits**: at an irreducible real mean
matrix `M` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and the `L log L`
condition on the total number of children of every type, `ℙ(W = 0)`, `W` the limit of
`⟨Z n, v⟩ / ρ ^ n` from one type-`R` individual, is `extinctionVector μ R`. -/
theorem measureReal_limitProcess_eq_zero_eq_extinctionVector_of_summable_mul_log
    [DecidableEq V] (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k}) :
    (fun R => (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0}) = extinctionVector μ := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨R₁⟩⟩
  · exact Subsingleton.elim _ _
  refine measureReal_limitProcess_eq_zero_eq_extinctionVector_of_integral_ne_zero hM hirr hv
    hvpos hρ R₁ ?_
  rw [integral_limitProcess_dotProduct_div_single_of_summable_mul_log hM hv hvpos hρ hlog]
  exact (hvpos R₁).ne'

/-- **The Kesten–Stigum theorem, the null probability of the limit**: at an irreducible real mean
matrix `M` with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and
`∑ k log k ℙ(|ξ_R| = k) < ∞` for the total number of children `|ξ_R|` of every type, the limit `W`
of `⟨Z n, v⟩ / ρ ^ n` from the start vector `z₀` vanishes with the extinction probability,
`ℙ(W = 0) = ∏ R, extinctionVector μ R ^ z₀ R`. -/
theorem measureReal_limitProcess_dotProduct_div_eq_zero_of_summable_mul_log
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    (offspringArrayLaw μ).real {ω | filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω = 0} = ∏ R, extinctionVector μ R ^ z₀ R := by
  classical
  exact measureReal_limitProcess_dotProduct_div_eq_zero_of_eq_extinctionVector hM hv
    (fun R => (hvpos R).le) (by linarith)
    (measureReal_limitProcess_eq_zero_eq_extinctionVector_of_summable_mul_log hM hirr hv hvpos
      hρ hlog) z₀

/-- **The Kesten–Stigum theorem, `{W > 0}` is survival**: at an irreducible real mean matrix `M`
with a strictly positive right eigenvector `M *ᵥ v = ρ • v`, `ρ > 1`, and
`∑ k log k ℙ(|ξ_R| = k) < ∞` for the total number of children `|ξ_R|` of every type, the event that
the limit `W` of `⟨Z n, v⟩ / ρ ^ n` is positive is, up to a null set, the event that the process
from the start vector `z₀` survives, `{∀ n, Z n ≠ 0}`. -/
theorem setOf_limitProcess_dotProduct_div_pos_ae_eq_of_summable_mul_log
    (hM : HasMeanMatrix μ M) (hirr : M.IsIrreducible) (hv : M *ᵥ v = ρ • v)
    (hvpos : ∀ R, 0 < v R) (hρ : 1 < ρ)
    (hlog : ∀ R, Summable fun k : ℕ => (k : ℝ) * Real.log k * (μ R).real {x | ∑ S, x S = k})
    (z₀ : V → ℕ) :
    {ω | 0 < filtration.limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw μ) ω} =ᵐ[offspringArrayLaw μ]
      {ω | ∀ n, generationVector z₀ n ω ≠ 0} := by
  classical
  exact setOf_limitProcess_dotProduct_div_pos_ae_eq_of_eq_extinctionVector hM hv
    (fun R => (hvpos R).le) (by linarith)
    (measureReal_limitProcess_eq_zero_eq_extinctionVector_of_summable_mul_log hM hirr hv hvpos
      hρ hlog) z₀

end Identification

end MultitypeGaltonWatson
