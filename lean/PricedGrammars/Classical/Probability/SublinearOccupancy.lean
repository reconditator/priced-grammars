/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Order.Group.Lattice
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.Classical.Probability.SampleMaximum

/-!
# Discovery is sublinear: the distinct count of `N` draws is `o(N)`

Draw independently, for ever, from one probability law `P` on a countable set, and let `U(N)` be
the number of distinct values among the first `N` draws. Whatever the law — finite or infinite
support, light or heavy tail, any exponent — the distinct count is `o(N)`: its mean satisfies
`𝔼 U(N) / N → 0`, and almost surely `U(N) / N → 0`. The mean statement is dominated convergence
on the occupancy identity `𝔼 U(N) = Σ_τ (1 − (1 − P{τ})^N)`, each term divided by `N` being at
most `min (P{τ}, 1/N)`; the almost-sure statement adds the bounded-differences concentration
`P(|U(N) − 𝔼 U(N)| ≥ t) ≤ 2 e^{−2t²/N}`, summable in `N` at `t = N^ρ` for every `ρ > 1/2`, and
Borel–Cantelli.

## Main results

* `ProbabilityTheory.Occupancy.tendsto_integral_distinctCount_div` — for every probability law on
  a countable set with measurable points, `𝔼 U(N) / N → 0`.
* `ProbabilityTheory.Occupancy.ae_tendsto_distinctCountUpto_div` — under the same hypotheses,
  almost surely under the infinite product law, `U(N) / N → 0`.
* `ProbabilityTheory.Occupancy.ae_eventually_abs_distinctCountUpto_sub_lt_rpow`,
  `ProbabilityTheory.Occupancy.ae_eventually_abs_distinctCountUpto_comp_sub_lt_rpow` — for every
  `ρ > 1/2`, almost surely the distinct count of the first `N` draws, and that of their images
  under any map, is within `N^ρ` of its mean from some `N` on.
* `ProbabilityTheory.Occupancy.isLittleO_distinctCount` — the two together in little-o form:
  `𝔼 U(N) = o(N)` and, almost surely, `U(N) = o(N)`.

## Modeling decisions

* **One law, independent draws.** The batch of `N` draws is `Fin N → T` under
  `MeasureTheory.Measure.pi` of `N` copies of `P`; the infinite sample is `ℕ → T` under
  `MeasureTheory.Measure.infinitePi`, and `ProbabilityTheory.Occupancy.distinctCountUpto` reads
  its first `N` coordinates. `T` is countable with measurable singletons; nothing else is assumed
  of the law.
* **Real means.** The mean is the Bochner integral of the real distinct count, bounded by `N`, so
  it is finite.

## Scope

Of the size of `U(N)` only the rate `o(N)` is proved; no exponent is claimed here (the almost-sure
exponent of `U(N)` is the subject of
`ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto`). Draws from laws that change with
the draw index are not covered.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

occupancy, distinct count, discovery, Borel-Cantelli lemma, dominated convergence
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable (P : Measure T) [IsProbabilityMeasure P]

/-- **The mean distinct count is `o(N)`.** For `N` independent draws from one probability law on
a countable set, the expected number of distinct values divided by `N` tends to zero. -/
theorem tendsto_integral_distinctCount_div :
    Tendsto (fun N : ℕ =>
      (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) / N)
      atTop (𝓝 0) := by
  have hp0 := atomMass_nonneg P
  have hp1 := atomMass_le_one P
  have hsum := summable_atomMass P
  have hrw : (fun N : ℕ =>
      (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) / N)
      = fun N : ℕ => ∑' τ, (1 - (1 - atomMass P τ) ^ N) / N := by
    funext N
    rw [integral_distinctCount P N, tsum_div_const]
  rw [hrw]
  have hterm : ∀ (N : ℕ) τ, 0 ≤ 1 - (1 - atomMass P τ) ^ N ∧ 1 - (1 - atomMass P τ) ^ N ≤ 1 := by
    intro N τ
    have h1 : (0 : ℝ) ≤ 1 - atomMass P τ := by linarith [hp1 τ]
    have h2 : (1 - atomMass P τ) ^ N ≤ 1 := pow_le_one₀ h1 (by linarith [hp0 τ])
    exact ⟨by linarith, by linarith [pow_nonneg h1 N]⟩
  have hlim := tendsto_tsum_of_dominated_convergence (bound := atomMass P)
    (f := fun (N : ℕ) τ => (1 - (1 - atomMass P τ) ^ N) / N) (g := fun _ => (0 : ℝ))
    (𝓕 := atTop) hsum ?_ ?_
  · simpa using hlim
  · intro τ
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero (fun N => div_nonneg (hterm N τ).1 (Nat.cast_nonneg N)) (fun N => ?_) hinv
    exact div_le_div_of_nonneg_right (hterm N τ).2 (Nat.cast_nonneg N)
  · refine Eventually.of_forall fun N τ => ?_
    rw [Real.norm_of_nonneg (div_nonneg (hterm N τ).1 (Nat.cast_nonneg N))]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hp0 τ]
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rw [div_le_iff₀ hNpos, mul_comm]
      exact one_sub_pow_le (hp1 τ) N

/-- **The distinct count stays within `N^ρ` of its mean**, `ρ > 1/2`: almost surely, from some `N`
on, the number of distinct values among the first `N` independent draws from one probability law on
a countable set differs from its mean by less than `N^ρ`. -/
theorem ae_eventually_abs_distinctCountUpto_sub_lt_rpow {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      |distinctCountUpto N ω
        - ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)| < (N : ℝ) ^ ρ := by
  set m : ℕ → ℝ := fun N => ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
  set s : ℕ → Set (ℕ → T) := fun N => {ω | (N : ℝ) ^ ρ ≤ |distinctCountUpto N ω - m N|}
  have hbound : ∀ N, (Measure.infinitePi fun _ : ℕ => P) (s N)
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * (N : ℝ) ^ (2 * ρ - 1)))) := by
    intro N
    have hS : MeasurableSet {x : Fin N → T | (N : ℝ) ^ ρ ≤ |((distinctCount x : ℕ) : ℝ) - m N|} :=
      measurableSet_le measurable_const ((measurable_distinctCount.sub_const _).abs)
    have hpre : s N = prefixSample N ⁻¹'
        {x : Fin N → T | (N : ℝ) ^ ρ ≤ |((distinctCount x : ℕ) : ℝ) - m N|} := rfl
    rw [hpre, (measurePreserving_prefixSample (fun _ : ℕ => P) N).measure_preimage
      hS.nullMeasurableSet]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      norm_num
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have h := measure_abs_sub_integral_distinctCount_ge_le (fun _ : Fin N => P)
        (Real.rpow_pos_of_pos hNpos ρ)
      refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      congr 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ ρ) 2, ← Real.rpow_mul hNpos.le, mul_div_assoc,
        Real.rpow_sub_one hNpos.ne', Nat.cast_two, mul_comm ρ 2]
      ring
  have hsum : ∑' N, (Measure.infinitePi fun _ : ℕ => P) (s N) ≠ ⊤ :=
    ne_top_of_le_ne_top (tsum_ofReal_ne_top (fun N => by positivity)
      ((summable_exp_neg_mul_rpow two_pos (by linarith)).mul_left 2))
      (ENNReal.tsum_le_tsum hbound)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with N hN
  exact not_le.1 hN

/-- **The same for the images of the draws under any map** `φ`: almost surely, from some `N` on, the
number of distinct images of the first `N` independent draws from one law differs from its mean by
less than `N^ρ`, `ρ > 1/2`. No structure on the set of images is asked. -/
theorem ae_eventually_abs_distinctCountUpto_comp_sub_lt_rpow {Y : Type*} (φ : T → Y) {ρ : ℝ}
    (hρ : 1 / 2 < ρ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      |distinctCountUpto N (φ ∘ ω)
        - ∫ x, ((distinctCount (φ ∘ x) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)|
          < (N : ℝ) ^ ρ := by
  let g : T → Set.range φ := Set.rangeFactorization φ
  let _ : MeasurableSpace (Set.range φ) := ⊤
  have : Countable (Set.range φ) := (Set.countable_range φ).to_subtype
  have hg : Measurable g := measurable_of_countable g
  have : IsProbabilityMeasure (P.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hcount : ∀ {n : ℕ} (x : Fin n → T), distinctCount (φ ∘ x) = distinctCount (g ∘ x) := by
    intro n x
    rw [distinctCount, distinctCount, show φ ∘ x = Subtype.val ∘ (g ∘ x) from rfl, Set.range_comp,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  have hmean : ∀ N : ℕ, ∫ x, ((distinctCount (φ ∘ x) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      = ∫ y, ((distinctCount y : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P.map g) := by
    intro N
    have hgN : Measurable fun x : Fin N → T => fun i => g (x i) :=
      measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
    rw [← Measure.pi_map_pi fun _ => hg.aemeasurable,
      integral_map hgN.aemeasurable measurable_distinctCount.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg Nat.cast (hcount x))
  have h := ae_eventually_abs_distinctCountUpto_sub_lt_rpow (P.map g) hρ
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ℕ => P) fun _ => hg] at h
  have hgω : Measurable fun ω : ℕ → T => fun i => g (ω i) :=
    measurable_pi_lambda _ fun i => hg.comp (measurable_pi_apply i)
  filter_upwards [ae_of_ae_map hgω.aemeasurable h] with ω hω
  filter_upwards [hω] with N hN
  rw [hmean N]
  simp only [distinctCountUpto] at hN ⊢
  rw [show prefixSample N (φ ∘ ω) = φ ∘ prefixSample N ω from rfl, hcount]
  exact hN

/-- One horizon of the almost-sure statement: at every `ε > 0`, almost surely the distinct count of
the first `N` independent draws from one law is eventually within `εN` of its mean. -/
theorem ae_eventually_abs_distinctCountUpto_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      |distinctCountUpto N ω
        - ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)| < ε * N := by
  filter_upwards [ae_eventually_abs_distinctCountUpto_sub_lt_rpow P
    (by norm_num : (1 : ℝ) / 2 < 3 / 4)] with ω hω
  have hroot := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / ε)
  filter_upwards [hω, hroot, eventually_gt_atTop 0] with N hN h hN0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  rw [Function.comp_apply, div_le_iff₀ hε] at h
  calc _ < (N : ℝ) ^ (3 / 4 : ℝ) := hN
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * ε) :=
        le_mul_of_one_le_right (by positivity) h
    _ = ε * N := by
        rw [← mul_assoc, ← Real.rpow_add hNpos]; norm_num [mul_comm]

/-- **The distinct count is almost surely `o(N)`.** Drawing independently for ever from one
probability law on a countable set, almost surely the number of distinct values among the first
`N` draws, divided by `N`, tends to zero. -/
theorem ae_tendsto_distinctCountUpto_div :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω / N) atTop (𝓝 0) := by
  set m : ℕ → ℝ := fun N => ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
  have hall : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
      |distinctCountUpto N ω - m N| < (1 / ((k : ℝ) + 1)) * N :=
    ae_all_iff.2 fun k => ae_eventually_abs_distinctCountUpto_sub_lt P (by positivity)
  filter_upwards [hall] with ω hω
  have hdiff : Tendsto (fun N : ℕ => (distinctCountUpto N ω - m N) / N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N₀, hN₀⟩ := (hω k).and (eventually_ge_atTop 1) |>.exists_forall_of_atTop
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨hlt, h1⟩ := hN₀ N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast h1
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hNpos]
    exact hlt.trans_le (mul_le_mul_of_nonneg_right hk.le hNpos.le)
  have hsum := hdiff.add (tendsto_integral_distinctCount_div P)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with N
  rw [← add_div, sub_add_cancel]

/-- **Discovery is sublinear** (little-o form). For independent draws from one probability law
on a countable set, the expected number of distinct values among `N` draws is `o(N)`, and almost
surely the number of distinct values among the first `N` draws is `o(N)`. -/
theorem isLittleO_distinctCount :
    (fun N : ℕ => ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
        =o[atTop] (fun N : ℕ => (N : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        (fun N : ℕ => distinctCountUpto N ω) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine ⟨(isLittleO_iff_tendsto' ?_).2 (tendsto_integral_distinctCount_div P), ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN))
  · filter_upwards [ae_tendsto_distinctCountUpto_div P] with ω hω
    refine (isLittleO_iff_tendsto' ?_).2 hω
    filter_upwards [eventually_ge_atTop 1] with N hN h0
    exact absurd h0 (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN))

end ProbabilityTheory.Occupancy
