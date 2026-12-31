/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.CountingFunction
public import PricedGrammars.Classical.Probability.LawExponent
import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.Classical.Probability.DiscoveryReduction

/-!
# Discovery through a map: the image law against the law

A map `f : T → Y` from a countable set carries a law `μ` to its image law `f_* μ`, whose point
mass at `y` is the mass of the fibre over `y`. Drawing from `μ` and reading the draws through
`f` is drawing from `f_* μ`. This module compares the discovery statistics of the two laws — the
number of distinct values among the draws, the counting function `ν(x) = #{values of mass at least
1/x}`, the exponent of the powered sums — and collects the general tools that turn the
comparisons into limit statements.

Merging values never raises a distinct count, run by run. When at most `K` points of positive mass
share an image (bounded fibres), merging loses at most a factor `K`: the distinct count of a sample
of positive-mass points drops by at most `K`, the counting functions are sandwiched as
`ν(x)/K ≤ ν^f(x) ≤ ν(K x)`, and the image law has the exponent of the law. A multiplicative sandwich
of this kind keeps the exponent `ln ν(x) / ln x` of a counting function, and a counting exponent
below one, together with finite powered sums above it, fixes the almost-sure exponent of the
distinct count. The fibres need not be bounded: when the largest number `K(x)` of points of mass at
least `1/x` sharing an image grows slower than every power of `x`, a counting function of exponent
`γ ≥ 0` keeps it under the map, when the powered sums of the image law are finite above `γ`.
Finally, an image law that reads only a natural statistic with an exponential moment has exponent
`0`.

## Main definitions

* `ProbabilityTheory.Occupancy.heavyFiberCard` — `K(x)`, the largest number of points of mass at
  least `1/x` that a map sends to one value.

## Main results

* `PricedGrammars.Classical.Probability.Occupancy`'s
  `ProbabilityTheory.Occupancy.distinctCount_comp_le` and
  `PricedGrammars.Classical.Probability.AlmostSureExponent`'s
  `ProbabilityTheory.Occupancy.distinctCountUpto_comp_le` — `D(f ∘ ω) ≤ D(ω)` for every sample.
* `PricedGrammars.Classical.Probability.LawExponent`'s
  `ProbabilityTheory.Occupancy.tsum_rpow_ne_top_of_lawExponent_lt`,
  `ProbabilityTheory.Occupancy.tsum_map_rpow_ne_top_of_lawExponent_lt` — the powered sums are
  finite at every order above the exponent (point masses at most `1` with a finite sum; an image
  of a probability law on a countable set).
* `PricedGrammars.Classical.Probability.LawExponent`'s
  `ProbabilityTheory.Occupancy.BoundedFibers.tsum_rpow_le` — under bounded fibres and for
  `β > 0`, `Σ μ{x}^β ≤ K · Σ (f_* μ){y}^β`.
* `PricedGrammars.Classical.Probability.LawExponent`'s
  `ProbabilityTheory.Occupancy.BoundedFibers.lawExponent_map_eq` — under bounded fibres the image
  law of a probability law on a countable set has the exponent of the law.
* `PricedGrammars.Classical.Probability.LawExponent`'s
  `ProbabilityTheory.Occupancy.BoundedFibers.pos`,
  `ProbabilityTheory.Occupancy.BoundedFibers.exists_map_singleton_le` — the bound of bounded
  fibres of a probability law is positive; an image of positive mass has a preimage carrying a
  `1/K` share of it.
* `ProbabilityTheory.Occupancy.BoundedFibers.nu_le_mul_nu_map`,
  `ProbabilityTheory.Occupancy.BoundedFibers.nu_map_le_nu_mul` — `ν(x) ≤ K ν^f(x)` and
  `ν^f(x) ≤ ν(K x)` at `x > 0`, for a finite law (the second with `K > 0`).
* `ProbabilityTheory.Occupancy.ae_forall_measure_singleton_ne_zero` — independent draws from a
  probability law on a countable set almost surely hit only points of positive mass.
* `ProbabilityTheory.Occupancy.BoundedFibers.distinctCount_le_mul` — `D(ω) ≤ K · D(f ∘ ω)` for a
  sample of positive-mass points.
* `ProbabilityTheory.Occupancy.tendsto_log_div_log_of_sandwich` — if `a(x)/K ≤ b(x) ≤ a(K x)`
  eventually, `a` eventually positive and `K > 0`, then `ln b(x) / ln x` has the limit of
  `ln a(x) / ln x`.
* `ProbabilityTheory.Occupancy.eventually_rpow_le_nuR_of_tendsto` — a counting exponent `γ` gives
  the floor `N^β ≤ ν(N)` eventually, at every `0 < β < γ`.
* `ProbabilityTheory.Occupancy.ae_tendsto_log_distinctCountUpto_of_tendsto_log_nu` — for a
  probability law on a countable set with finite powered sums above `γ < 1` and counting exponent
  `γ`, the distinct count of the first `N` independent draws has `ln U(N) / ln N → γ` almost
  surely.
* `ProbabilityTheory.Occupancy.lintegral_distinctCount_prefixSample_le` — the expected distinct
  count of the first `N` independent draws is at most `N^β · Σ P{τ}^β` at every `β ∈ [0, 1]`.
* `ProbabilityTheory.Occupancy.lawExponent_map_comp_eq_zero_of_lintegral_exp` — if a natural
  statistic `h` has an exponential moment, every image law `(F ∘ h)_* μ` has exponent `0`.
* `ProbabilityTheory.Occupancy.nu_le_heavyFiberCard_mul_nu_map` — `ν(x) ≤ K(x) ν^f(x)` at every
  `x > 0`, for a finite law; `ProbabilityTheory.Occupancy.nu_map_le_rpow_mul` — `ν^f(x)` is at most
  `x^β` times the powered sum of the image law at `β ≥ 0`.
* `ProbabilityTheory.Occupancy.tendsto_log_nu_map_div_log` — if `ln K(x) / ln x → 0`, the counting
  exponent `γ` of a probability law, with finite powered sums of the image law above `γ`, is the
  counting exponent of the image law; `ProbabilityTheory.Occupancy.exists_log_nu_div_log_le` — the
  bound `ln ν(x) / ln x ≤ ln K(x) / ln x + β + c / ln x` behind it.
* `ProbabilityTheory.Occupancy.tendsto_log_heavyFiberCard_of_lintegral_exp` — if a natural statistic
  has an exponential moment and, for every `ε > 0`, at most `C e^{ε n}` points of positive mass with
  statistic `n` share an image, then `ln K(x) / ln x → 0`; it rests on
  `ProbabilityTheory.Occupancy.tendsto_log_heavyFiberCard_div_log`.
* `ProbabilityTheory.Occupancy.finite_heavySet_measure`,
  `ProbabilityTheory.Occupancy.finite_heavySet_map`,
  `ProbabilityTheory.Occupancy.ncard_le_heavyFiberCard`,
  `ProbabilityTheory.Occupancy.heavyFiberCard_le` — finiteness of the points of mass at least `1/x`,
  and `K(x)` as a least upper bound.

## Modeling decisions

* **Laws, images and fibres** are as in `ProbabilityTheory.Occupancy.lawExponent` and
  `ProbabilityTheory.Occupancy.BoundedFibers`: measures on a countable type with measurable
  singletons, image laws by `Measure.map` (every map out of a countable type is measurable), and
  bounded fibres counting only points of positive mass, so a point of mass zero may share its
  image with `K` others.
* **The counting function** of a law is written `nu (fun x => (μ {x}).toReal)`, the threshold
  counting function of its point masses (`ProbabilityTheory.Occupancy.nu`, junk value `0` on an
  infinite set; the sets used here are finite at `x > 0`). The sandwich is stated at horizons
  `x > 0`.
* **Distinct counts** are `ProbabilityTheory.Occupancy.distinctCount` of a finite sample and
  `ProbabilityTheory.Occupancy.distinctCountUpto` of the first `N` terms of a sequence; the
  independent draws are `Measure.infinitePi` of copies of one law.
* **Powered sums and integrals live in `ℝ≥0∞`**, with `0^0 = 1`; so at order `0` the ceiling counts
  every value, massless ones included.

## Scope

* The two-sided comparisons at every `x` (the counting sandwich and the distinct-count lower bound
  here) and the equality of exponents of `PricedGrammars.Classical.Probability.LawExponent` need
  bounded fibres. At unbounded fibres the counting exponent is carried to the image law only where
  `ln K(x) / ln x → 0`; where that fails only the one-sided `≤` comparisons are proved.
* The distinct-count lower bound holds for samples of positive-mass points, which is almost every
  sample of independent draws, not every sample.
* The almost-sure exponent statement asks a counting exponent `γ < 1` and finite powered sums
  above `γ`; it says nothing at `γ = 1`.
* The exponential-tail statement covers only image laws that factor through the statistic `h`.

## Tags

occupancy, distinct count, counting function, pushforward, fibre, exponent, regular variation
-/
@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory.Occupancy

section Counts

variable {T Y : Type*}

/-- **A multiplicative sandwich keeps the exponent of a counting function**: if
`a(x)/K ≤ b(x) ≤ a(K x)` eventually, with `K > 0` and `a` eventually positive, then `ln b(x) / ln x`
has the limit of `ln a(x) / ln x`. -/
theorem tendsto_log_div_log_of_sandwich {a b : ℝ → ℕ} {K : ℕ} (hK : 0 < K) {γ : ℝ}
    (ha : Tendsto (fun x => Real.log (a x) / Real.log x) atTop (𝓝 γ))
    (hapos : ∀ᶠ x in atTop, 0 < a x) (hlo : ∀ᶠ x in atTop, (a x : ℝ) / K ≤ b x)
    (hhi : ∀ᶠ x in atTop, b x ≤ a (K * x)) :
    Tendsto (fun x => Real.log (b x) / Real.log x) atTop (𝓝 γ) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hinv : Tendsto (fun x => (Real.log x)⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have hlower : Tendsto (fun x => Real.log (a x) / Real.log x - Real.log K * (Real.log x)⁻¹)
      atTop (𝓝 γ) := by
    simpa using ha.sub (hinv.const_mul (Real.log K))
  have hKx : Tendsto (fun x : ℝ => (K : ℝ) * x) atTop atTop := tendsto_id.const_mul_atTop hKR
  have hupper : Tendsto (fun x => Real.log (a (K * x)) / Real.log (K * x) *
      (Real.log K * (Real.log x)⁻¹ + 1)) atTop (𝓝 γ) := by
    simpa using (ha.comp hKx).mul ((hinv.const_mul (Real.log K)).add_const 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower
    (hupper.congr' (f₂ := fun x => Real.log (a (K * x)) / Real.log x) ?_) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlx : 0 < Real.log x := Real.log_pos hx
    have hlKx : Real.log ((K : ℝ) * x) = Real.log K + Real.log x :=
      Real.log_mul hKR.ne' hx0.ne'
    have hlKx0 : Real.log ((K : ℝ) * x) ≠ 0 := by
      rw [hlKx]; linarith [Real.log_nonneg hK1]
    field_simp
    rw [hlKx]
  · filter_upwards [eventually_gt_atTop 1, hapos, hlo] with x hx hax hbx
    have hlx : 0 < Real.log x := Real.log_pos hx
    have hax' : (0 : ℝ) < a x := by exact_mod_cast hax
    have hb0 : (0 : ℝ) < b x := lt_of_lt_of_le (div_pos hax' hKR) hbx
    have := Real.log_le_log (div_pos hax' hKR) hbx
    rw [Real.log_div hax'.ne' hKR.ne'] at this
    rw [← div_eq_mul_inv, ← sub_div]
    exact div_le_div_of_nonneg_right this hlx.le
  · filter_upwards [eventually_gt_atTop 1, hapos, hlo, hhi] with x hx hax hbx hbx'
    have hlx : 0 < Real.log x := Real.log_pos hx
    have hax' : (0 : ℝ) < a x := by exact_mod_cast hax
    have hb0 : (0 : ℝ) < b x := lt_of_lt_of_le (div_pos hax' hKR) hbx
    rw [div_le_div_iff_of_pos_right hlx]
    exact Real.log_le_log hb0 (by exact_mod_cast hbx')

/-- **A counting exponent gives a polynomial floor**: if `ln ν(x) / ln x → γ`, then `N^β ≤ ν(N)`
for all large `N`, at every order `0 < β < γ`. -/
theorem eventually_rpow_le_nuR_of_tendsto {p : T → ℝ} {γ : ℝ}
    (h : Tendsto (fun x => Real.log (nu p x) / Real.log x) atTop (𝓝 γ)) {β : ℝ} (hβ0 : 0 < β)
    (hβγ : β < γ) : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤ nuR p N := by
  have hev : ∀ᶠ N : ℕ in atTop, β ≤ Real.log (nu p N) / Real.log N :=
    tendsto_natCast_atTop_atTop.eventually (h.eventually (eventually_ge_nhds hβγ))
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  have hNR : (1 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
  have hlog : 0 < Real.log N := Real.log_pos hNR
  have hmul : β * Real.log N ≤ Real.log (nu p N) := (le_div_iff₀ hlog).1 hN
  have hpos : (0 : ℝ) < nu p N := by
    rcases Nat.eq_zero_or_pos (nu p N) with hz | hp
    · rw [hz, Nat.cast_zero, Real.log_zero] at hmul
      nlinarith
    · exact_mod_cast hp
  have hN0 : (0 : ℝ) < N := by positivity
  rw [nuR_of_pos hN0, Real.rpow_def_of_pos hN0, mul_comm]
  calc Real.exp (β * Real.log N) ≤ Real.exp (Real.log (nu p N)) := Real.exp_le_exp.2 hmul
    _ = nu p N := Real.exp_log hpos

end Counts

variable {T Y : Type*} [MeasurableSpace T]

variable [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y]
  [MeasurableSingletonClass Y]

/-- **The counting function of a law is at most `K` times that of the image law** under bounded
fibres: the values of mass at least `1/x` have images of mass at least `1/x`, at most `K` per image.
Here the law is finite and `x > 0`. -/
theorem BoundedFibers.nu_le_mul_nu_map {μ : Measure T} [IsFiniteMeasure μ] {f : T → Y} {K : ℕ}
    (h : BoundedFibers f μ K) {x : ℝ} (hx : 0 < x) :
    nu (fun z => (μ {z}).toReal) x ≤ K * nu (fun y => (μ.map f {y}).toReal) x := by
  classical
  have hsum : Summable fun z => (μ {z}).toReal := by
    refine ENNReal.summable_toReal ?_
    rw [InformationTheory.tsum_measure_singleton]
    exact measure_ne_top μ _
  have hsumf : Summable fun y => (μ.map f {y}).toReal := by
    refine ENNReal.summable_toReal ?_
    rw [tsum_map_singleton]
    exact measure_ne_top μ _
  have hH := finite_heavySet hsum hx
  have hHf := finite_heavySet hsumf hx
  set S := hH.toFinset with hS
  have hpos : ∀ z ∈ S, μ {z} ≠ 0 := fun z hz hz0 => by
    have hz' : 1 / x ≤ (μ {z}).toReal := (Set.Finite.mem_toFinset hH).1 hz
    rw [hz0, ENNReal.toReal_zero] at hz'
    exact absurd hz' (not_le.2 (by positivity))
  have hcard : S.card ≤ K * (S.image f).card := by
    refine Finset.card_le_mul_card_image S K fun y _ => ?_
    have hsub : (({a ∈ S | f a = y} : Finset T) : Set T) ⊆ f ⁻¹' {y} ∩ {x | μ {x} ≠ 0} :=
      fun a ha => by
        rw [Finset.coe_filter] at ha
        exact ⟨ha.2, hpos a ha.1⟩
    have := (Set.encard_le_encard hsub).trans (h y)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have himg : ((S.image f : Finset Y) : Set Y) ⊆ heavySet (fun y => (μ.map f {y}).toReal) x := by
    intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : 1 / x ≤ (μ {z}).toReal := (Set.Finite.mem_toFinset hH).1 hz
    exact hz'.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_singleton_le_map_singleton μ f z))
  have h2 : (S.image f).card ≤ nu (fun y => (μ.map f {y}).toReal) x := by
    rw [nu, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg hHf
  have h3 : nu (fun z => (μ {z}).toReal) x = S.card := by
    rw [nu, hS, Set.ncard_eq_toFinset_card _ hH]
  rw [h3]
  exact hcard.trans (Nat.mul_le_mul_left K h2)

/-- **The counting function of the image law at `x` is at most that of the law at `K x`** under
bounded fibres: every image of mass at least `1/x` has a preimage of mass at least `1/(K x)`. Here
the law is finite, `K > 0` and `x > 0`. -/
theorem BoundedFibers.nu_map_le_nu_mul {μ : Measure T} [IsFiniteMeasure μ] {f : T → Y} {K : ℕ}
    (h : BoundedFibers f μ K) (hK : 0 < K) {x : ℝ} (hx : 0 < x) :
    nu (fun y => (μ.map f {y}).toReal) x ≤ nu (fun z => (μ {z}).toReal) (K * x) := by
  classical
  have hsum : Summable fun z => (μ {z}).toReal := by
    refine ENNReal.summable_toReal ?_
    rw [InformationTheory.tsum_measure_singleton]
    exact measure_ne_top μ _
  have hKx : 0 < (K : ℝ) * x := mul_pos (by exact_mod_cast hK) hx
  have hH := finite_heavySet hsum hKx
  have hex : ∀ y ∈ heavySet (fun y => (μ.map f {y}).toReal) x,
      ∃ z, f z = y ∧ μ.map f {y} ≤ K * μ {z} := fun y hy => by
    refine h.exists_map_singleton_le fun hy0 => ?_
    have hy' : 1 / x ≤ (μ.map f {y}).toReal := hy
    rw [hy0, ENNReal.toReal_zero] at hy'
    exact absurd hy' (not_le.2 (by positivity))
  rcases isEmpty_or_nonempty T with hT | hT
  · have hemp : heavySet (fun y => (μ.map f {y}).toReal) x = ∅ :=
      Set.eq_empty_of_forall_notMem fun y hy => (hex y hy).elim fun z _ => isEmptyElim z
    rw [nu, hemp, Set.ncard_empty]
    exact Nat.zero_le _
  choose! g hg using hex
  refine Set.ncard_le_ncard_of_injOn g (fun y hy => ?_) (fun y hy y' hy' he => ?_) hH
  · have hy' : 1 / x ≤ (μ.map f {y}).toReal := hy
    have hle : (μ.map f {y}).toReal ≤ K * (μ {g y}).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
        (measure_ne_top μ _)) (hg y hy).2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    change 1 / ((K : ℝ) * x) ≤ (μ {g y}).toReal
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    rw [one_div, mul_inv, ← div_eq_inv_mul, div_le_iff₀ hK', mul_comm, ← one_div]
    exact hy'.trans hle
  · rw [← (hg y hy).1, ← (hg y' hy').1, he]


omit [MeasurableSingletonClass T] in
/-- **Draws of positive mass**: almost every sequence of independent draws from a law on a
countable set draws only points of positive mass. -/
theorem ae_forall_measure_singleton_ne_zero (μ : Measure T) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ i, μ {ω i} ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hnull : μ {x | μ {x} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {x | μ {x} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx => hx
  have hae : ∀ᵐ x ∂μ, μ {x} ≠ 0 := measure_eq_zero_iff_ae_notMem.1 hnull
  have hae' : ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ => μ)).map (fun ω => ω i), μ {x} ≠ 0 := by
    rw [Measure.infinitePi_map_eval (fun _ : ℕ => μ) i]
    exact hae
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae'

omit [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] in
/-- **Under bounded fibres a sample of positive-mass points has at least a `1/K` share of its
distinct values left after the map**: `D(ω) ≤ K · D(f ∘ ω)`. -/
theorem BoundedFibers.distinctCount_le_mul {μ : Measure T} {f : T → Y} {K : ℕ}
    (h : BoundedFibers f μ K) {n : ℕ} (ω : Fin n → T) (hω : ∀ i, μ {ω i} ≠ 0) :
    distinctCount ω ≤ K * distinctCount (f ∘ ω) := by
  classical
  have e1 : distinctCount ω = (Finset.univ.image ω).card := by
    rw [distinctCount, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have e2 : distinctCount (f ∘ ω) = ((Finset.univ.image ω).image f).card := by
    rw [distinctCount, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.range_comp]
  rw [e1, e2]
  refine Finset.card_le_mul_card_image _ K fun y _ => ?_
  have hsub : (({a ∈ Finset.univ.image ω | f a = y} : Finset T) : Set T) ⊆
      f ⁻¹' {y} ∩ {x | μ {x} ≠ 0} := fun a ha => by
    rw [Finset.coe_filter] at ha
    obtain ⟨hmem, hfa⟩ := ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hmem
    exact ⟨hfa, hω i⟩
  have := (Set.encard_le_encard hsub).trans (h y)
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  exact_mod_cast this


omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **The almost-sure discovery exponent from the counting exponent**: for a law on a countable
set whose powered sums are finite above an order `γ < 1` and whose counting function has
exponent `γ` (`ln ν(x) / ln x → γ`), the exponent `ln U(N) / ln N` of the distinct count of the
first `N` independent draws tends to `γ` almost surely. -/
theorem ae_tendsto_log_distinctCountUpto_of_tendsto_log_nu (P : Measure T)
    [IsProbabilityMeasure P] {γ : ℝ} (hγ1 : γ < 1) (hsum : ∀ β, γ < β → ∑' τ, P {τ} ^ β ≠ ⊤)
    (hnu : Tendsto (fun x => Real.log (nu (fun τ => (P {τ}).toReal) x) / Real.log x) atTop
      (𝓝 γ)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun N : ℕ => Real.log (distinctCountUpto N ω) / Real.log N) atTop (𝓝 γ) := by
  have hγ0 : 0 ≤ γ := by
    refine ge_of_tendsto hnu ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    refine div_nonneg ?_ (Real.log_pos hx).le
    rcases Nat.eq_zero_or_pos (nu (fun τ => (P {τ}).toReal) x) with hz | hp
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  rcases hγ0.lt_or_eq with hγ | hγ
  · exact ae_tendsto_log_distinctCountUpto P hγ hγ1 (fun β hβ _ => hsum β hβ)
      fun β hβ0 hβγ => eventually_rpow_le_nuR_of_tendsto hnu hβ0 hβγ
  · rw [← hγ]
    exact ae_tendsto_log_distinctCountUpto_of_zero P fun β hβ0 _ => hsum β (hγ ▸ hβ0)

/-- **A geometric tail of a natural statistic leaves image exponent zero**: if `h : T → ℕ` has an
exponential moment under the law `μ`, then every image law `(F ∘ h)_* μ` that reads `h` alone has
exponent `0`, its powered sums being finite at every positive order. -/
theorem lawExponent_map_comp_eq_zero_of_lintegral_exp (μ : Measure T) [IsProbabilityMeasure μ]
    (h : T → ℕ) (F : ℕ → Y) {t : ℝ} (ht : 0 < t)
    (hmom : ∫⁻ x, ENNReal.ofReal (Real.exp (t * h x)) ∂μ ≠ ⊤) :
    lawExponent (μ.map (F ∘ h)) = 0 := by
  have hh : Measurable h := measurable_of_countable h
  have hF : Measurable F := measurable_of_countable F
  rw [← Measure.map_map hF hh]
  have : IsProbabilityMeasure (μ.map h) := Measure.isProbabilityMeasure_map hh.aemeasurable
  refine le_antisymm ((lawExponent_map_le (μ.map h) F).trans ?_) (lawExponent_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  refine lawExponent_le _ hε.le ?_
  set M := ∫⁻ x, ENNReal.ofReal (Real.exp (t * h x)) ∂μ with hM
  have hbound : ∀ n : ℕ, μ.map h {n} ≤ M * ENNReal.ofReal (Real.exp (-(t * n))) := by
    intro n
    have hmark := mul_meas_ge_le_lintegral₀ (μ := μ)
      (f := fun x => ENNReal.ofReal (Real.exp (t * h x)))
      (measurable_of_countable _).aemeasurable (ENNReal.ofReal (Real.exp (t * n)))
    have hsub : h ⁻¹' {n} ⊆
        {x | ENNReal.ofReal (Real.exp (t * n)) ≤ ENNReal.ofReal (Real.exp (t * h x))} :=
      fun x hx => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        simp [hx]
    have hone : ENNReal.ofReal (Real.exp (t * n)) * ENNReal.ofReal (Real.exp (-(t * n))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc μ.map h {n} = ENNReal.ofReal (Real.exp (t * n)) * μ (h ⁻¹' {n}) *
          ENNReal.ofReal (Real.exp (-(t * n))) := by
          rw [Measure.map_apply hh (measurableSet_singleton n), mul_comm _ (μ _), mul_assoc,
            hone, mul_one]
      _ ≤ M * ENNReal.ofReal (Real.exp (-(t * n))) := by
          gcongr
          exact (mul_le_mul_right (measure_mono hsub) _).trans hmark
  set r := ENNReal.ofReal (Real.exp (-(t * ε))) with hr
  have hr1 : r < 1 := by
    rw [hr, ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
    linarith [mul_pos ht hε]
  have hpow : ∀ n : ℕ, (M * ENNReal.ofReal (Real.exp (-(t * n)))) ^ ε = M ^ ε * r ^ n := by
    intro n
    rw [ENNReal.mul_rpow_of_nonneg _ _ hε.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hε.le, ← Real.exp_mul, hr,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 3
    ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
    (ENNReal.rpow_le_rpow (hbound n) hε.le).trans_eq (hpow n))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε.le hmom)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne')


omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **The occupancy ceiling at every order of `[0, 1]`**: the expected number of distinct values
among the first `N` independent draws from a law on a countable set is at most `N^β` times the
`β`-th powered sum, at every `0 ≤ β ≤ 1` (at `β = 0` the bound is the number of values, `⊤` on an
infinite set). -/
theorem lintegral_distinctCount_prefixSample_le (P : Measure T) [IsProbabilityMeasure P] (N : ℕ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∫⁻ ω, (distinctCount (prefixSample N ω) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P) ≤
      (N : ℝ≥0∞) ^ β * ∑' τ, P {τ} ^ β := by
  rcases hβ0.lt_or_eq with hβ | hβ
  · rw [lintegral_prefixSample_distinctCount]
    exact lintegral_distinctCount_le_rpow_mul_tsum P hβ hβ1
  · subst hβ
    simp only [ENNReal.rpow_zero, one_mul]
    have hpt : ∀ ω : ℕ → T, (distinctCount (prefixSample N ω) : ℝ≥0∞) ≤ ∑' _ : T, (1 : ℝ≥0∞) := by
      intro ω
      have hfin := Set.finite_range (prefixSample N ω)
      calc (distinctCount (prefixSample N ω) : ℝ≥0∞)
          = ∑' _ : Set.range (prefixSample N ω), (1 : ℝ≥0∞) := by
            rw [ENNReal.tsum_set_const, mul_one, distinctCount, ← hfin.cast_ncard_eq]
            rfl
        _ ≤ ∑' _ : T, (1 : ℝ≥0∞) :=
            ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun _ => 1
    calc ∫⁻ ω, (distinctCount (prefixSample N ω) : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P)
        ≤ ∫⁻ _, ∑' _ : T, (1 : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P) := lintegral_mono hpt
      _ = ∑' _ : T, (1 : ℝ≥0∞) := by simp

end ProbabilityTheory.Occupancy

namespace ProbabilityTheory.Occupancy

/-! ### Few heavy points in a fibre -/

section HeavyFibers

variable {T Y : Type*} [MeasurableSpace T]

/-- **The largest number of heavy points sharing an image**: the largest number of points of mass at
least `1/x` under `μ` that `f` sends to one value. Meant for `x > 0` and a finite measure `μ`, where
only finitely many points have mass at least `1/x`. Elsewhere an infinite set of such points counts
`0`, and the value is `0` where the supremum is infinite. -/
noncomputable def heavyFiberCard (f : T → Y) (μ : Measure T) (x : ℝ) : ℕ :=
  ⨆ y, (f ⁻¹' {y} ∩ heavySet (fun z => (μ {z}).toReal) x).ncard

variable [Countable T] [MeasurableSingletonClass T]

/-- Under a finite law on a countable set only finitely many points have mass at least `1/x`, for
`x > 0`. -/
theorem finite_heavySet_measure (μ : Measure T) [IsFiniteMeasure μ] {x : ℝ} (hx : 0 < x) :
    (heavySet (fun z => (μ {z}).toReal) x).Finite := by
  refine finite_heavySet (ENNReal.summable_toReal ?_) hx
  rw [InformationTheory.tsum_measure_singleton]
  exact measure_ne_top μ _

/-- The number of heavy points in one fibre is at most the largest such number. Here the law is
finite and `x > 0`. -/
theorem ncard_le_heavyFiberCard (f : T → Y) (μ : Measure T) [IsFiniteMeasure μ] {x : ℝ}
    (hx : 0 < x) (y : Y) :
    (f ⁻¹' {y} ∩ heavySet (fun z => (μ {z}).toReal) x).ncard ≤ heavyFiberCard f μ x := by
  refine le_ciSup (f := fun y => (f ⁻¹' {y} ∩ heavySet (fun z => (μ {z}).toReal) x).ncard)
    ⟨(heavySet (fun z => (μ {z}).toReal) x).ncard, ?_⟩ y
  rintro _ ⟨y, rfl⟩
  exact Set.ncard_le_ncard Set.inter_subset_right (finite_heavySet_measure μ hx)

omit [Countable T] [MeasurableSingletonClass T] in
/-- A bound `B ≥ 0` on the number of heavy points in every fibre bounds the largest such number. -/
theorem heavyFiberCard_le (f : T → Y) (μ : Measure T) {x : ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y, ((f ⁻¹' {y} ∩ heavySet (fun z => (μ {z}).toReal) x).ncard : ℝ) ≤ B) :
    (heavyFiberCard f μ x : ℝ) ≤ B := by
  refine (Nat.cast_le.2 (ciSup_le' fun y => Nat.le_floor (h y))).trans (Nat.floor_le hB)

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Under the image of a finite law only finitely many values have mass at least `1/x`, for `x > 0`.
-/
theorem finite_heavySet_map (μ : Measure T) [IsFiniteMeasure μ] (f : T → Y) {x : ℝ}
    (hx : 0 < x) : (heavySet (fun y => (μ.map f {y}).toReal) x).Finite := by
  refine finite_heavySet (ENNReal.summable_toReal ?_) hx
  rw [tsum_map_singleton]
  exact measure_ne_top μ _

/-- **The counting function of a law is at most `K(x)` times that of the image law**, `K(x)` the
largest number of points of mass at least `1/x` that share an image: at every `x > 0` and every
finite law on a countable set. -/
theorem nu_le_heavyFiberCard_mul_nu_map (μ : Measure T) [IsFiniteMeasure μ] (f : T → Y) {x : ℝ}
    (hx : 0 < x) :
    nu (fun z => (μ {z}).toReal) x ≤
      heavyFiberCard f μ x * nu (fun y => (μ.map f {y}).toReal) x := by
  classical
  have hH := finite_heavySet_measure μ hx
  have hHf := finite_heavySet_map μ f hx
  set S := hH.toFinset with hS
  have hcard : S.card ≤ heavyFiberCard f μ x * (S.image f).card := by
    refine Finset.card_le_mul_card_image S _ fun y _ => ?_
    refine le_trans ?_ (ncard_le_heavyFiberCard f μ hx y)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) (hH.subset Set.inter_subset_right)
    rw [Finset.coe_filter] at ha
    exact ⟨ha.2, (Set.Finite.mem_toFinset hH).1 ha.1⟩
  have himg : ((S.image f : Finset Y) : Set Y) ⊆ heavySet (fun y => (μ.map f {y}).toReal) x := by
    intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : 1 / x ≤ (μ {z}).toReal := (Set.Finite.mem_toFinset hH).1 hz
    exact hz'.trans (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_singleton_le_map_singleton μ f z))
  have h2 : (S.image f).card ≤ nu (fun y => (μ.map f {y}).toReal) x := by
    rw [nu, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg hHf
  have h3 : nu (fun z => (μ {z}).toReal) x = S.card := by
    rw [nu, hS, Set.ncard_eq_toFinset_card _ hH]
  rw [h3]
  exact hcard.trans (Nat.mul_le_mul_left _ h2)

/-- **The counting ceiling at an image law**: at an order `β ≥ 0` with `Σ_y (f_* μ){y}^β < ∞`, the
values of mass at least `1/x` under the image law are at most `x^β Σ_y (f_* μ){y}^β` many. Here `μ`
is a finite law and `x > 0`. The set of values need not be countable. -/
theorem nu_map_le_rpow_mul (μ : Measure T) [IsFiniteMeasure μ] (f : T → Y) {β : ℝ}
    (hβ : 0 ≤ β) (hsum : ∑' y, μ.map f {y} ^ β ≠ ⊤) {x : ℝ} (hx0 : 0 < x) :
    (nu (fun y => (μ.map f {y}).toReal) x : ℝ) ≤ x ^ β * (∑' y, μ.map f {y} ^ β).toReal := by
  have hfin := finite_heavySet_map μ f hx0
  have hmem : ∀ y ∈ hfin.toFinset, 1 / x ≤ (μ.map f {y}).toReal := fun y hy =>
    (Set.Finite.mem_toFinset hfin).1 hy
  have h1 := card_le_rpow_mul_sum hx0 hβ hmem
  rw [nu, Set.ncard_eq_toFinset_card _ hfin]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [ENNReal.toReal_rpow]
  rw [← ENNReal.toReal_sum fun y _ => ENNReal.ne_top_of_tsum_ne_top hsum y]
  exact ENNReal.toReal_mono hsum (ENNReal.sum_le_tsum _)

/-- **A finite powered sum of the image law caps the counting exponent of the law**, up to the
multiplicity: at an order `β ≥ 0` with `Σ_y (f_* μ){y}^β < ∞`, for `x > 1` and `ν(x) > 0`,
`ln ν(x)/ln x ≤ ln K(x)/ln x + β + c/ln x` with a constant `c`. Here `μ` is a probability law,
`ν(x)` is the number of points of mass at least `1/x` and `K(x)` the largest number of them that
share an image. -/
theorem exists_log_nu_div_log_le (μ : Measure T) [IsProbabilityMeasure μ] (f : T → Y) {β : ℝ}
    (hβ : 0 ≤ β) (hsum : ∑' y, μ.map f {y} ^ β ≠ ⊤) :
    ∃ c : ℝ, ∀ x : ℝ, 1 < x → 0 < nu (fun z => (μ {z}).toReal) x →
      Real.log (nu (fun z => (μ {z}).toReal) x) / Real.log x ≤
        Real.log (heavyFiberCard f μ x) / Real.log x + β + c / Real.log x := by
  have : IsProbabilityMeasure (μ.map f) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable f).aemeasurable
  set C := (∑' y, μ.map f {y} ^ β).toReal
  refine ⟨Real.log C, fun x hx hpos => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hle := nu_le_heavyFiberCard_mul_nu_map μ f hx0
  have hKpos : 0 < heavyFiberCard f μ x :=
    Nat.pos_of_ne_zero fun h => by simp [h] at hle; omega
  have hνpos : 0 < nu (fun y => (μ.map f {y}).toReal) x :=
    Nat.pos_of_ne_zero fun h => by simp [h] at hle; omega
  have hup : (nu (fun y => (μ.map f {y}).toReal) x : ℝ) ≤ x ^ β * C :=
    nu_map_le_rpow_mul μ f hβ hsum hx0
  have hC : 0 < C := by
    by_contra hC
    have : (0 : ℝ) < nu (fun y => (μ.map f {y}).toReal) x := by exact_mod_cast hνpos
    have : x ^ β * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hC)
    linarith
  have hmul : (nu (fun z => (μ {z}).toReal) x : ℝ) ≤ heavyFiberCard f μ x * (x ^ β * C) :=
    (by exact_mod_cast hle : (_ : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg _))
  have hK' : (0 : ℝ) < heavyFiberCard f μ x := by exact_mod_cast hKpos
  have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 _
  have hlog := Real.log_le_log (by exact_mod_cast hpos) hmul
  rw [Real.log_mul hK'.ne' (by positivity), Real.log_mul hxβ.ne' hC.ne',
    Real.log_rpow hx0] at hlog
  rw [div_add' _ _ _ hL.ne', ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

/-- **At slowly growing multiplicity the counting exponent of a law passes to its image**: if
`ln K(x)/ln x → 0`, `K(x)` the largest number of points of mass at least `1/x` that share an image,
if `ln ν(x)/ln x → γ`, and if the image law has a finite powered sum at every order above `γ`, then
`ln ν^f(x)/ln x → γ`. Here `μ` is a probability law, `ν(x)` and `ν^f(x)` are the numbers of values
of mass at least `1/x` under `μ` and under its image law. -/
theorem tendsto_log_nu_map_div_log (μ : Measure T) [IsProbabilityMeasure μ] (f : T → Y) {γ : ℝ}
    (hK : Tendsto (fun x => Real.log (heavyFiberCard f μ x) / Real.log x) atTop (𝓝 0))
    (hν : Tendsto (fun x => Real.log (nu (fun z => (μ {z}).toReal) x) / Real.log x) atTop (𝓝 γ))
    (hsum : ∀ β, γ < β → ∑' y, μ.map f {y} ^ β ≠ ⊤) :
    Tendsto (fun x => Real.log (nu (fun y => (μ.map f {y}).toReal) x) / Real.log x) atTop
      (𝓝 γ) := by
  have : IsProbabilityMeasure (μ.map f) :=
    Measure.isProbabilityMeasure_map (measurable_of_countable f).aemeasurable
  have hinv : Tendsto (fun x => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hγ : 0 ≤ γ := by
    refine ge_of_tendsto hν ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg hx)
  have hpos : ∀ᶠ x in atTop, 0 < nu (fun z => (μ {z}).toReal) x := by
    obtain ⟨z, hz⟩ : ∃ z, μ {z} ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : μ Set.univ = 0 := by
        rw [← Set.biUnion_of_singleton Set.univ]
        exact (measure_biUnion_null_iff (Set.countable_univ)).2 fun z _ => h z
      exact one_ne_zero (measure_univ.symm.trans h0)
    have hz0 : 0 < (μ {z}).toReal := ENNReal.toReal_pos hz (measure_ne_top _ _)
    filter_upwards [eventually_ge_atTop (1 / (μ {z}).toReal), eventually_gt_atTop 0] with x hx hx0
    refine (Set.ncard_pos (finite_heavySet_measure μ hx0)).2 ⟨z, ?_⟩
    exact (one_div_le hz0 hx0).1 hx
  rw [tendsto_order]
  constructor
  · intro a ha
    have h1 : Tendsto (fun x => Real.log (nu (fun z => (μ {z}).toReal) x) / Real.log x -
        Real.log (heavyFiberCard f μ x) / Real.log x) atTop (𝓝 γ) := by simpa using hν.sub hK
    filter_upwards [h1.eventually_const_lt ha, hpos, eventually_gt_atTop 1] with x hx hp hx1
    refine hx.trans_le ?_
    have hle := nu_le_heavyFiberCard_mul_nu_map μ f (zero_lt_one.trans hx1)
    have hKpos : 0 < heavyFiberCard f μ x :=
      Nat.pos_of_ne_zero fun h => by simp [h] at hle; omega
    have hνpos : 0 < nu (fun y => (μ.map f {y}).toReal) x :=
      Nat.pos_of_ne_zero fun h => by simp [h] at hle; omega
    have hKR : (0 : ℝ) < heavyFiberCard f μ x := by exact_mod_cast hKpos
    have hνR : (0 : ℝ) < nu (fun y => (μ.map f {y}).toReal) x := by exact_mod_cast hνpos
    have hlog := Real.log_le_log (by exact_mod_cast hp)
      (by exact_mod_cast hle : (nu (fun z => (μ {z}).toReal) x : ℝ) ≤
        heavyFiberCard f μ x * nu (fun y => (μ.map f {y}).toReal) x)
    rw [Real.log_mul hKR.ne' hνR.ne'] at hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos hx1).le
  · intro b hb
    obtain ⟨β, hβγ, hβb⟩ := exists_between hb
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : ℝ, 0 < x →
        (nu (fun y => (μ.map f {y}).toReal) x : ℝ) ≤ x ^ β * C := by
      refine ⟨(∑' y, μ.map f {y} ^ β).toReal, fun x hx0 => ?_⟩
      exact nu_map_le_rpow_mul μ f (hγ.trans hβγ.le) (hsum β hβγ) hx0
    have h2 : Tendsto (fun x => β + Real.log (max C 1) * (Real.log x)⁻¹) atTop (𝓝 β) := by
      simpa using (hinv.const_mul (Real.log (max C 1))).const_add β
    filter_upwards [h2.eventually_lt_const hβb, eventually_gt_atTop 1] with x hx hx1
    refine lt_of_le_of_lt ?_ hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hL := Real.log_pos hx1
    have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos hx0 _
    have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
    rw [div_le_iff₀ hL, add_mul, mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
    rcases Nat.eq_zero_or_pos (nu (fun y => (μ.map f {y}).toReal) x) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact add_nonneg (mul_nonneg (hγ.trans hβγ.le) hL.le) (Real.log_nonneg (le_max_right _ _))
    · have := Real.log_le_log (by exact_mod_cast h0) ((hC x hx0).trans
        (mul_le_mul_of_nonneg_left (le_max_left C 1) hxβ.le))
      rwa [Real.log_mul hxβ.ne' hC1.ne', Real.log_rpow hx0] at this

omit [Countable T] [MeasurableSingletonClass T] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] in
/-- **Slow growth from polynomial bounds of every small order**: if for every `δ > 0` the largest
number `K(x)` of points of mass at least `1/x` sharing an image is at most a constant times `x ^ δ`
for all large `x`, then `ln K(x)/ln x → 0`. -/
theorem tendsto_log_heavyFiberCard_div_log (f : T → Y) (μ : Measure T)
    (h : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ᶠ x in atTop, (heavyFiberCard f μ x : ℝ) ≤ D * x ^ δ) :
    Tendsto (fun x => Real.log (heavyFiberCard f μ x) / Real.log x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact ha.trans_le (div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hx).le)
  · obtain ⟨D, hD⟩ := h (b / 2) (by positivity)
    have h2 : Tendsto (fun x => b / 2 + Real.log (max D 1) * (Real.log x)⁻¹) atTop
        (𝓝 (b / 2)) := by
      simpa using (hinv.const_mul (Real.log (max D 1))).const_add (b / 2)
    filter_upwards [h2.eventually_lt_const (half_lt_self hb), eventually_gt_atTop 1, hD]
      with x hx hx1 hDx
    refine lt_of_le_of_lt ?_ hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hL := Real.log_pos hx1
    have hxβ : 0 < x ^ (b / 2) := Real.rpow_pos_of_pos hx0 _
    have hC1 : 0 < max D 1 := lt_max_of_lt_right one_pos
    rw [div_le_iff₀ hL, add_mul, mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
    rcases Nat.eq_zero_or_pos (heavyFiberCard f μ x) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact add_nonneg (mul_nonneg (by positivity) hL.le) (Real.log_nonneg (le_max_right _ _))
    · have := Real.log_le_log (by exact_mod_cast h0) (hDx.trans
        (mul_le_mul_of_nonneg_right (le_max_left D 1) hxβ.le))
      rw [Real.log_mul hC1.ne' hxβ.ne', Real.log_rpow hx0] at this
      linarith

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **Few points per size and an exponential tail of the size give slow growth**: let `h` be a
natural statistic with `E[e^{t h}] < ∞` at some `t > 0`. If for every `ε > 0` the number of points
of positive mass with statistic `n` that `f` sends to one value is at most a constant times
`e^{ε n}`, then `ln K(x)/ln x → 0`, `K(x)` the largest number of points of mass at least `1/x` that
share an image. Here `μ` is a probability law. -/
theorem tendsto_log_heavyFiberCard_of_lintegral_exp (μ : Measure T) [IsProbabilityMeasure μ]
    (f : T → Y) (h : T → ℕ) {t : ℝ} (ht : 0 < t)
    (hmom : ∫⁻ z, ENNReal.ofReal (Real.exp (t * h z)) ∂μ ≠ ⊤)
    (hcard : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n y,
      ((f ⁻¹' {y} ∩ h ⁻¹' {n} ∩ {z | μ {z} ≠ 0}).encard : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (ε * n))) :
    Tendsto (fun x => Real.log (heavyFiberCard f μ x) / Real.log x) atTop (𝓝 0) := by
  classical
  set M := (∫⁻ z, ENNReal.ofReal (Real.exp (t * h z)) ∂μ).toReal with hM
  set L := Real.log (max M 1)
  have hM1 : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hL0 : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  have hbound : ∀ x : ℝ, 1 < x → ∀ z, 1 / x ≤ (μ {z}).toReal →
      (h z : ℝ) ≤ (Real.log x + L) / t := by
    intro x hx z hz
    have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : ENNReal.ofReal (Real.exp (t * h z)) * μ {z} ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (t * h z)) ∂μ := by
      rw [lintegral_countable']
      exact ENNReal.le_tsum z
    have h2 := ENNReal.toReal_mono hmom h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    have h3 : Real.exp (t * h z) ≤ x * max M 1 := by
      have h4 := (mul_le_mul_of_nonneg_left hz (Real.exp_pos (t * h z)).le).trans
        (h2.trans (le_max_left M 1))
      rw [mul_one_div, div_le_iff₀ hx0] at h4
      linarith
    have h5 := (Real.le_log_iff_exp_le (by positivity)).2 h3
    rw [Real.log_mul hx0.ne' hM1.ne'] at h5
    rw [le_div_iff₀ ht]
    linarith
  refine tendsto_log_heavyFiberCard_div_log f μ fun δ hδ => ?_
  set ε := δ * t / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hcard ε hε0
  set C' := max C 0
  have hC0 : 0 ≤ C' := le_max_right _ _
  refine ⟨(1 / ε + 1) * C' * Real.exp (2 * ε * L / t), ?_⟩
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlx := Real.log_pos hx
  set N := (Real.log x + L) / t with hN
  have hN0 : 0 ≤ N := by positivity
  have hfinal : (N + 1) * (C' * Real.exp (ε * N)) ≤
      (1 / ε + 1) * C' * Real.exp (2 * ε * L / t) * x ^ δ := by
    have e1 : N + 1 ≤ (1 / ε + 1) * Real.exp (ε * N) := by
      have h6 := Real.add_one_le_exp (ε * N)
      have h7 : N ≤ 1 / ε * Real.exp (ε * N) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε0]; linarith
      have h8 : (1 : ℝ) ≤ Real.exp (ε * N) := Real.one_le_exp (by positivity)
      linarith
    have e2 : Real.exp (ε * N) * Real.exp (ε * N) = Real.exp (2 * ε * L / t) * x ^ δ := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hx0, ← Real.exp_add]
      congr 1
      rw [hN, hε]
      field_simp
      ring
    calc (N + 1) * (C' * Real.exp (ε * N))
        ≤ (1 / ε + 1) * Real.exp (ε * N) * (C' * Real.exp (ε * N)) :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = (1 / ε + 1) * C' * (Real.exp (ε * N) * Real.exp (ε * N)) := by ring
      _ = _ := by rw [e2]; ring
  refine heavyFiberCard_le f μ (by positivity) fun y => le_trans ?_ hfinal
  have hfin := (finite_heavySet_measure μ hx0).subset
    (Set.inter_subset_right (s := f ⁻¹' {y}))
  set S := hfin.toFinset
  have hmem : ∀ z ∈ S, f z = y ∧ 1 / x ≤ (μ {z}).toReal := fun z hz =>
    (Set.Finite.mem_toFinset hfin).1 hz
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hmaps : ∀ z ∈ S, h z ∈ Finset.range (⌊N⌋₊ + 1) := fun z hz =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (hbound x hx z (hmem z hz).2)))
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  calc ∑ n ∈ Finset.range (⌊N⌋₊ + 1), (({z ∈ S | h z = n} : Finset T).card : ℝ)
      ≤ ∑ _n ∈ Finset.range (⌊N⌋₊ + 1), C' * Real.exp (ε * N) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnN : (n : ℝ) ≤ N :=
          (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))).trans (Nat.floor_le hN0)
        have hsub : (({z ∈ S | h z = n} : Finset T) : Set T) ⊆
            f ⁻¹' {y} ∩ h ⁻¹' {n} ∩ {z | μ {z} ≠ 0} := fun z hz => by
          rw [Finset.coe_filter] at hz
          refine ⟨⟨(hmem z hz.1).1, hz.2⟩, fun h0 => ?_⟩
          have := (hmem z hz.1).2
          rw [h0, ENNReal.toReal_zero] at this
          exact absurd this (not_le.2 (by positivity))
        have h9 := (ENat.toENNReal_mono (Set.encard_le_encard hsub)).trans (hC n y)
        rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at h9
        have h10 : (({z ∈ S | h z = n} : Finset T).card : ℝ) ≤
            max (C * Real.exp (ε * n)) 0 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h9
          rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal'] at this
        refine h10.trans (max_le ?_ (by positivity))
        exact mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnN hε0.le)) (Real.exp_pos _).le hC0
    _ = ((⌊N⌋₊ : ℝ) + 1) * (C' * Real.exp (ε * N)) := by simp
    _ ≤ (N + 1) * (C' * Real.exp (ε * N)) :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hN0]) (by positivity)

end HeavyFibers

end ProbabilityTheory.Occupancy
