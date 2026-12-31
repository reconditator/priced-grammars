/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.Classical.Probability.SublinearOccupancy

/-!
# Power bounds on the number of distinct values

Draw independently from one probability law `P` on a countable set. If a powered sum `Σ_τ P{τ}^β` of
order `0 < β ≤ 1` is finite, the number of distinct values among `N` draws is at most `N^ρ` from
some `N` on, for every `ρ > β`. In the other direction, let each value `τ` carry a size `f τ` with
the power tail `n^a · P(f > n) → c` with `0 < a < 1` and `c > 0`, and let `φ` be a map whose fibre
through `τ` has probability at most `C / (f τ)^{1+a}`. Then the number of distinct images is at
least a positive multiple of `N^{1/(1+a)}` from some `N` on: half of the draws of size above a
multiple of `N^{1/(1+a)}` have an image that no other draw has.

## Main results

* `ProbabilityTheory.Occupancy.eventually_distinctCount_le_rpow_of_tsum_ne_top` — the upper bound
  from a finite powered sum, in mean and almost surely.
* `ProbabilityTheory.Occupancy.integral_distinctCount_comp_eq` — the mean number of distinct images
  is the mean number of distinct values of the image law.
* `ProbabilityTheory.Occupancy.eventually_rpow_le_distinctCount_comp` — the lower bound for images,
  in mean and almost surely.

## Modeling decisions

* The mean is the integral of the real distinct count of `N` draws under the `N`-fold product of
  `P`; the almost-sure statements are about one infinite sequence of independent draws and its first
  `N` entries (`ProbabilityTheory.Occupancy.distinctCountUpto`).
* The images carry no structure in the lower bound. The bound on a fibre is written as a bound on
  its probability times `(f τ)^{1+a}`, which says nothing at size `0`.

## Scope

The lower bound matches the order of
`ProbabilityTheory.Occupancy.eventually_distinctCount_comp_le_rpow`, whose hypothesis is on the
number of images of the small values and not on their probabilities. No limit is claimed.

## Tags

occupancy, distinct count, powered sum, power tail
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable {P : Measure T} [IsProbabilityMeasure P]

/-- **A finite powered sum bounds the number of distinct values.** If `Σ_τ P{τ}^β` is finite,
`0 < β ≤ 1`, then for every `ρ > β` the number of distinct values among `N` draws is at most `N^ρ`
from some `N` on: in mean, and almost surely along one infinite sequence of draws. Here the draws
are independent from the probability law `P`. -/
theorem eventually_distinctCount_le_rpow_of_tsum_ne_top {β ρ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hsum : ∑' τ, P {τ} ^ β ≠ ⊤) (hρ : β < ρ) :
    (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ (N : ℝ) ^ ρ) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      distinctCountUpto N ω ≤ (N : ℝ) ^ ρ := by
  set S : ℝ := (∑' τ, P {τ} ^ β).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hmean : ∀ N : ℕ, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ (S + 1) * (N : ℝ) ^ β := by
    intro N
    have hNβ : ((N : ℝ≥0∞) ^ β) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hβ.le (ENNReal.natCast_ne_top N)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => Nat.cast_nonneg _)
      measurable_distinctCount.aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hNβ hsum)
      (lintegral_distinctCount_le_rpow_mul_tsum P hβ hβ1)).trans ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, mul_comm]
    gcongr
    linarith
  have habs : ∀ {A δ : ℝ}, δ < ρ → ∀ᶠ N : ℕ in atTop, A * (N : ℝ) ^ δ ≤ (N : ℝ) ^ ρ := by
    intro A δ hδ
    have hgrow := ((tendsto_rpow_atTop (sub_pos.2 hδ)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop A
    filter_upwards [hgrow, eventually_gt_atTop 0] with N hN hN0
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    calc A * (N : ℝ) ^ δ ≤ (N : ℝ) ^ (ρ - δ) * (N : ℝ) ^ δ := by gcongr; exact hN
      _ = (N : ℝ) ^ ρ := by rw [← Real.rpow_add hN', sub_add_cancel]
  refine ⟨(habs hρ).mono fun N hN => (hmean N).trans hN, ?_⟩
  have hε : 0 < (ρ - β) / 2 := by linarith
  filter_upwards [ae_eventually_distinctCountUpto_le (μ := fun _ : ℕ => P)
    (by linarith : 0 < S + 1) hβ hε fun N _ => hmean N] with ω hω
  filter_upwards [hω, habs (A := 2 ^ (β + (ρ - β) / 2)) (δ := β + (ρ - β) / 2)
    (by linarith)] with N h1 h2
  exact h1.trans h2

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The mean number of distinct images** is the mean number of distinct values of the image law.
The map takes values in a countable set whose subsets are all measurable. Here `P` is a probability
law and the draws are independent from it. -/
theorem integral_distinctCount_comp_eq {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Y] {g : T → Y} (hg : Measurable g) (N : ℕ) :
    ∫ x, ((distinctCount (g ∘ x) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      = ∫ y, ((distinctCount y : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P.map g) := by
  have : IsProbabilityMeasure (P.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hgN : Measurable fun x : Fin N → T => fun i => g (x i) :=
    measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi fun _ => hg.aemeasurable,
    integral_map hgN.aemeasurable measurable_distinctCount.aestronglyMeasurable]
  rfl

/-- **Images of small probability are many.** Let `n^a · P(f > n) → c` with `0 < a < 1` and `c > 0`,
and let the fibre of `φ` through each `τ` have probability at most `C / (f τ)^{1+a}`. Then there is
`b > 0` such that from some `N` on the number of distinct images among `N` draws is at least
`b N^{1/(1+a)}`: in mean, and almost surely along one infinite sequence of draws. Here the draws are
independent from the probability law `P`. -/
theorem eventually_rpow_le_distinctCount_comp {f : T → ℕ} {a c C : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hc : 0 < c) (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c))
    {Y : Type*} (φ : T → Y)
    (hφ : ∀ τ, P.real (φ ⁻¹' {φ τ}) * (f τ : ℝ) ^ (1 + a) ≤ C) :
    ∃ b : ℝ, 0 < b ∧
      (∀ᶠ N : ℕ in atTop, b * (N : ℝ) ^ (1 / (1 + a)) ≤
        ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
        b * (N : ℝ) ^ (1 / (1 + a)) ≤ distinctCountUpto N (φ ∘ ω) := by
  set ρ : ℝ := 1 / (1 + a) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρhalf : 1 / 2 < ρ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hρa : ρ * (1 + a) = 1 := by rw [hρdef]; field_simp
  -- the map onto its range, where every set is measurable
  let g : T → Set.range φ := Set.rangeFactorization φ
  let _ : MeasurableSpace (Set.range φ) := ⊤
  have : Countable (Set.range φ) := (Set.countable_range φ).to_subtype
  have hg : Measurable g := measurable_of_countable g
  have : IsProbabilityMeasure (P.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hcount : ∀ {n : ℕ} (x : Fin n → T), distinctCount (φ ∘ x) = distinctCount (g ∘ x) := by
    intro n x
    rw [distinctCount, distinctCount, show φ ∘ x = Subtype.val ∘ (g ∘ x) from rfl, Set.range_comp,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hatom : ∀ τ, atomMass (P.map g) (g τ) = P.real (φ ⁻¹' {φ τ}) := by
    intro τ
    rw [atomMass, Measure.map_apply hg (MeasurableSet.of_discrete), measureReal_def]
    congr 2
    ext σ
    simp [g, Set.rangeFactorization, Subtype.ext_iff]
  set K : ℝ := 2 * max C 1 with hK
  have hK0 : 0 < K := by positivity
  have hCK : C ≤ K / 2 := by rw [hK]; linarith [le_max_left C 1]
  set κ : ℝ := K ^ ρ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hK0 _
  -- beyond the size `κ N^ρ` the image has probability at most `1 / (2N)`
  have hmean : ∀ N : ℕ, 0 < N → (N : ℝ) / 2 * P.real {τ | κ * (N : ℝ) ^ ρ ≤ f τ}
      ≤ ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
    intro N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := mul_measureReal_le_integral_distinctCount (P.map g) N
      (s := 1 / (2 * N)) (by positivity)
    rw [← integral_distinctCount_comp_eq hg, map_measureReal_apply hg
      (MeasurableSet.of_discrete)] at h1
    simp only [hcount]
    refine le_trans ?_ h1
    have h2 : (N : ℝ) * (1 - N * (1 / (2 * N))) = N / 2 := by field_simp; norm_num
    rw [h2]
    refine mul_le_mul_of_nonneg_left (measureReal_mono fun τ hτ => ?_) (by positivity)
    have hx0 : 0 < κ * (N : ℝ) ^ ρ := by positivity
    have hf0 : (0 : ℝ) < f τ := hx0.trans_le hτ
    have hpow : K * N ≤ (f τ : ℝ) ^ (1 + a) := by
      calc K * N = (κ * (N : ℝ) ^ ρ) ^ (1 + a) := by
            rw [hκ, ← Real.mul_rpow hK0.le hN'.le, ← Real.rpow_mul (by positivity), hρa,
              Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hx0.le hτ (by linarith)
    change atomMass (P.map g) (g τ) ≤ 1 / (2 * N)
    rw [hatom, le_div_iff₀ (by positivity)]
    have h3 := hφ τ
    have h4 : P.real (φ ⁻¹' {φ τ}) * (K * N) ≤ K / 2 :=
      (mul_le_mul_of_nonneg_left hpow measureReal_nonneg).trans (h3.trans hCK)
    have h5 : K * (P.real (φ ⁻¹' {φ τ}) * (2 * N)) ≤ K * 1 := by linarith
    exact le_of_mul_le_mul_left h5 hK0
  have hx : Tendsto (fun N : ℕ => κ * (N : ℝ) ^ ρ) atTop atTop :=
    ((tendsto_rpow_atTop hρ0).comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ0
  have htail := ((tendsto_rpow_mul_measureReal_le_natCast ht).comp hx).eventually
    (lt_mem_nhds (half_lt_self hc))
  have key : ∀ᶠ N : ℕ in atTop, c / (4 * κ ^ a) * (N : ℝ) ^ ρ
      ≤ ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
    filter_upwards [htail, eventually_gt_atTop 0] with N h1 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    refine le_trans ?_ (hmean N hN)
    simp only [Function.comp_apply] at h1
    set p := P.real {τ | κ * (N : ℝ) ^ ρ ≤ f τ}
    have hκa : 0 < κ ^ a := Real.rpow_pos_of_pos hκ0 _
    rw [Real.mul_rpow hκ0.le (by positivity), ← Real.rpow_mul hN'.le] at h1
    have h2 : (N : ℝ) = (N : ℝ) ^ ρ * (N : ℝ) ^ (ρ * a) := by
      rw [← Real.rpow_add hN', show ρ + ρ * a = 1 by linarith, Real.rpow_one]
    have hNρ : 0 < (N : ℝ) ^ ρ := by positivity
    calc c / (4 * κ ^ a) * (N : ℝ) ^ ρ = (N : ℝ) ^ ρ / (2 * κ ^ a) * (c / 2) := by
          field_simp; norm_num
      _ ≤ (N : ℝ) ^ ρ / (2 * κ ^ a) * (κ ^ a * (N : ℝ) ^ (ρ * a) * p) := by gcongr
      _ = ((N : ℝ) ^ ρ * (N : ℝ) ^ (ρ * a)) / 2 * p := by field_simp
      _ = N / 2 * p := by rw [← h2]
  set b : ℝ := c / (4 * κ ^ a) with hb
  have hb0 : 0 < b := by positivity
  refine ⟨b / 2, half_pos hb0, ?_, ?_⟩
  · filter_upwards [key] with N hN
    refine le_trans (mul_le_mul_of_nonneg_right (half_le_self hb0.le) (by positivity)) hN
  · set δ : ℝ := (1 / 2 + ρ) / 2 with hδ
    have hgrow := ((tendsto_rpow_atTop (by linarith : 0 < ρ - δ)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 / b)
    filter_upwards [ae_eventually_abs_distinctCountUpto_comp_sub_lt_rpow P φ
      (by linarith : 1 / 2 < δ)] with ω hω
    filter_upwards [hω, key, hgrow, eventually_gt_atTop 0] with N h1 h2 h3 hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h4 := (abs_lt.1 h1).1
    have h5 : (N : ℝ) ^ δ ≤ b / 2 * (N : ℝ) ^ ρ := by
      have h6 : 1 ≤ b / 2 * (N : ℝ) ^ (ρ - δ) := by
        have := mul_le_mul_of_nonneg_left h3 (half_pos hb0).le
        rwa [show b / 2 * (2 / b) = 1 by field_simp] at this
      calc (N : ℝ) ^ δ ≤ b / 2 * (N : ℝ) ^ (ρ - δ) * (N : ℝ) ^ δ :=
            le_mul_of_one_le_left (by positivity) h6
        _ = b / 2 * (N : ℝ) ^ ρ := by rw [mul_assoc, ← Real.rpow_add hN', sub_add_cancel]
    linarith

end ProbabilityTheory.Occupancy
