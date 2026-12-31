/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Classical.Probability.LawExponent
import Mathlib.MeasureTheory.Integral.Pi
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.Classical.Probability.ImageLawDiscovery
import PricedGrammars.Classical.Probability.SublinearOccupancy

/-!
# The number of distinct values at a power tail of the size

Draw independently from one probability law `P` on a countable set, each value `τ` carrying a size
`f τ`, a natural number. The size has a power tail, `n^a · P(f > n) → c` with `a, c > 0`, and the
probability of a value is geometric in its size: `q^{f τ} ≤ P{τ}` at the values of positive
probability, and `P{τ} ≤ B η^{f τ}`. Then the number `U(N)` of distinct values among `N` draws is of
order `N / (ln N)^a`: a value whose probability is well above `1/N` has been met, a value whose
probability is well below `1/N` is new when it is drawn, and the size at which the probability
passes `1/N` is of order `ln N`.

## Main results

* `ProbabilityTheory.Occupancy.integral_distinctCount_le_add_mul_measureReal`,
  `ProbabilityTheory.Occupancy.mul_measureReal_le_integral_distinctCount` — at every law, the mean
  of `U(N)` is at most `M + N · P(P{τ} ≤ 1/M)` at every `M > 0`, and at least
  `N (1 − N s) · P(P{τ} ≤ s)` at every `s ≥ 0`.
* `ProbabilityTheory.Occupancy.eventually_distinctCount_le_of_tail` — the upper bound: in mean and
  almost surely `U(N) ≤ b · N / (ln N)^a` from some `N` on, for every `b > c (−ln q)^a`.
* `ProbabilityTheory.Occupancy.eventually_le_distinctCount_of_tail` — the lower bound: in mean and
  almost surely `b · N / (ln N)^a ≤ U(N)` from some `N` on, for every `b < c (−ln η)^a`.
* `ProbabilityTheory.Occupancy.tendsto_distinctCount_mul_of_tail` — when every probable value has
  probability exactly `q^{f τ}`: `U(N) (ln N)^a / N → c (−ln q)^a`, in mean and almost surely.
* `ProbabilityTheory.Occupancy.BoundedFibers.distinctCount_le_mul_distinctCount_comp` — in mean and
  almost surely at every `N`, the distinct values are at most `K` times their distinct images, when
  at most `K` values of positive probability share an image.
* `ProbabilityTheory.Occupancy.eventually_distinctCount_comp_le_rpow` — a map under which the
  values of size at most `M` have at most `D (M + 1)` images: in mean and almost surely the number
  of distinct images is at most a constant times `N^{1/(1+a)}` from some `N` on, for `0 < a < 1`.

## Modeling decisions

* The mean of `U(N)` is the integral of the real distinct count of `N` draws under the `N`-fold
  product of `P`; the almost-sure statements are about one infinite sequence of independent draws
  and its first `N` entries (`ProbabilityTheory.Occupancy.distinctCountUpto`).
* `ln N` is `0` at `N = 1` and at `N = 0`; the bounds are stated from some `N` on.
* In the theorems the limit `c` of the tail may be zero: the upper bound then says
  `U(N) = o(N / (ln N)^a)`.
* The images carry no structure.

## Scope

* The constants of the two bounds agree where `q = η`; the convergence of `U(N) (ln N)^a / N` is
  not claimed otherwise.
* No regular variation of the count of the probable values is assumed. A regularly varying count of
  index strictly between zero and one is the subject of
  `PricedGrammars.Classical.Probability.KarlinOccupancy`.

## Tags

occupancy, distinct count, power tail, slowly varying
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable (P : Measure T) [IsProbabilityMeasure P]

/-! ### Two bounds of the mean at a threshold on the probabilities -/

/-- The atom masses of the values in a set add up to its probability. -/
theorem hasSum_indicator_atomMass (H : Set T) :
    HasSum (H.indicator (atomMass P)) (P.real H) := by
  have hH : MeasurableSet H := (Set.to_countable H).measurableSet
  have h := Measure.tsum_indicator_apply_singleton P H hH
  have hne : ∀ τ, H.indicator (fun x => P {x}) τ ≠ ⊤ := fun τ => by
    by_cases hτ : τ ∈ H <;> simp [hτ]
  have hs : Summable fun τ => (H.indicator (fun x => P {x}) τ).toReal :=
    ENNReal.summable_toReal (by rw [h]; exact measure_ne_top _ _)
  have he : (fun τ => (H.indicator (fun x => P {x}) τ).toReal) = H.indicator (atomMass P) := by
    funext τ
    by_cases hτ : τ ∈ H <;> simp [hτ, atomMass]
  rw [← he, measureReal_def, ← h, ENNReal.tsum_toReal_eq hne]
  exact hs.hasSum

/-- **The upper bound at a threshold.** For every `M > 0` the mean number of distinct values among
`N` draws is at most `M` plus `N` times the probability of the values of probability at most `1/M`.
Here the draws are independent, with one probability law `P`. -/
theorem integral_distinctCount_le_add_mul_measureReal (N : ℕ) {M : ℝ} (hM : 0 < M) :
    ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ M + N * P.real {τ | atomMass P τ ≤ 1 / M} := by
  have h0 := atomMass_nonneg P
  have h1 := atomMass_le_one P
  have hsum := summable_atomMass P
  have hs := (hsum.hasSum.mul_left M).add
    ((hasSum_indicator_atomMass P {τ | atomMass P τ ≤ 1 / M}).mul_left (N : ℝ))
  rw [tsum_atomMass, mul_one] at hs
  rw [integral_distinctCount P N, ← hs.tsum_eq]
  refine (summable_one_sub_pow h0 h1 hsum N).tsum_le_tsum (fun τ => ?_) hs.summable
  by_cases hτ : atomMass P τ ≤ 1 / M
  · rw [Set.indicator_of_mem (show τ ∈ {τ | atomMass P τ ≤ 1 / M} from hτ)]
    have := one_sub_pow_le (h1 τ) N
    have : 0 ≤ M * atomMass P τ := mul_nonneg hM.le (h0 τ)
    linarith
  · rw [Set.indicator_of_notMem (show τ ∉ {τ | atomMass P τ ≤ 1 / M} from hτ), mul_zero, add_zero]
    have h2 : 1 ≤ M * atomMass P τ := by
      rw [not_le, div_lt_iff₀ hM] at hτ; linarith
    have : 0 ≤ (1 - atomMass P τ) ^ N := pow_nonneg (sub_nonneg.2 (h1 τ)) _
    linarith

/-- **The lower bound at a threshold.** For every `s ≥ 0` the mean number of distinct values among
`N` draws is at least `N (1 − N s)` times the probability of the values of probability at most `s`.
Here the draws are independent, with one probability law `P`. -/
theorem mul_measureReal_le_integral_distinctCount (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    N * (1 - N * s) * P.real {τ | atomMass P τ ≤ s}
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
  have h0 := atomMass_nonneg P
  have h1 := atomMass_le_one P
  have hs := (hasSum_indicator_atomMass P {τ | atomMass P τ ≤ s}).mul_left (N * (1 - N * s))
  rw [integral_distinctCount P N, ← hs.tsum_eq]
  refine hs.summable.tsum_le_tsum (fun τ => ?_) (summable_one_sub_pow h0 h1 (summable_atomMass P) N)
  by_cases hτ : atomMass P τ ≤ s
  · rw [Set.indicator_of_mem (show τ ∈ {τ | atomMass P τ ≤ s} from hτ)]
    set y := (N : ℝ) * atomMass P τ with hy
    have hy0 : 0 ≤ y := mul_nonneg N.cast_nonneg (h0 τ)
    have hys : y ≤ N * s := mul_le_mul_of_nonneg_left hτ N.cast_nonneg
    have hexp : Real.exp (-y) * (1 + y) ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp y]
    have hquad : y * (1 - y) ≤ 1 - Real.exp (-y) := by
      have h : Real.exp (-y) * (1 + y) ≤ (1 - y + y ^ 2) * (1 + y) :=
        hexp.trans (by nlinarith [pow_nonneg hy0 3])
      linarith [le_of_mul_le_mul_right h (by linarith)]
    calc N * (1 - N * s) * atomMass P τ = y * (1 - N * s) := by rw [hy]; ring
      _ ≤ y * (1 - y) := mul_le_mul_of_nonneg_left (by linarith) hy0
      _ ≤ 1 - Real.exp (-y) := hquad
      _ ≤ 1 - (1 - atomMass P τ) ^ N := by linarith [pow_le_exp_neg (h1 τ) N]
  · rw [Set.indicator_of_notMem (show τ ∉ {τ | atomMass P τ ≤ s} from hτ), mul_zero]
    exact sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 (h1 τ)) (by linarith [h0 τ]))

/-! ### The tail along the real numbers -/

variable {P} {f : T → ℕ} {a c : ℝ}

omit [MeasurableSingletonClass T] [Countable T] [IsProbabilityMeasure P] in
/-- A power tail read along the real numbers: if `n^a P(f > n) → c` along the natural numbers, then
`x^a P(f ≥ x) → c` along the real numbers. Here `P` is a probability law. -/
theorem tendsto_rpow_mul_measureReal_le_natCast
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => x ^ a * P.real {τ | x ≤ f τ}) atTop (𝓝 c) := by
  have hn : Tendsto (fun x : ℝ => ⌈x⌉₊ - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp tendsto_nat_ceil_atTop
  have hratio : Tendsto (fun x : ℝ => (x / ((⌈x⌉₊ - 1 : ℕ) : ℝ)) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => x / ((⌈x⌉₊ - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun x : ℝ => (⌈x⌉₊ : ℝ) / x - 1 / x) atTop (𝓝 (1 - 0)) :=
        tendsto_nat_ceil_div_atTop.sub (tendsto_const_nhds.div_atTop tendsto_id)
      have h3 := h2.inv₀ (by norm_num)
      rw [sub_zero, inv_one] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      have : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
      rw [← sub_div, inv_div, Nat.cast_sub this, Nat.cast_one]
    simpa using h1.rpow_const (p := a) (Or.inl one_ne_zero)
  have h := hratio.mul (ht.comp hn)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have h2 : 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by simpa using hx)
  have hpos : (0 : ℝ) < ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2
  have hset : {τ | ⌈x⌉₊ - 1 < f τ} = {τ | x ≤ f τ} := by
    ext τ
    change ⌈x⌉₊ - 1 < f τ ↔ x ≤ f τ
    rw [← Nat.ceil_le]
    omega
  simp only [Function.comp_apply]
  rw [hset, ← mul_assoc, ← Real.mul_rpow (by positivity) hpos.le, div_mul_cancel₀ _ hpos.ne']

omit [MeasurableSingletonClass T] [Countable T] [IsProbabilityMeasure P] in
/-- Read at a multiple of the logarithm: `(ln N)^a P(f ≥ u ln N) → c / u^a`, when `n^a P(f > n) → c`
and `u > 0`. Here `P` is a probability law. -/
theorem tendsto_log_rpow_mul_measureReal
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c)) {u : ℝ}
    (hu : 0 < u) :
    Tendsto (fun N : ℕ => Real.log N ^ a * P.real {τ | u * Real.log N ≤ f τ}) atTop
      (𝓝 (c / u ^ a)) := by
  have hlog : Tendsto (fun N : ℕ => u * Real.log N) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hu
  have h := ((tendsto_rpow_mul_measureReal_le_natCast ht).comp hlog).div_const (u ^ a)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hua : u ^ a ≠ 0 := (Real.rpow_pos_of_pos hu a).ne'
  simp only [Function.comp_apply]
  rw [Real.mul_rpow hu.le hL]
  field_simp

/-- A power of `N` below the first is negligible against `N / (ln N)^a`. -/
theorem tendsto_natCast_rpow_mul_log_rpow_div {ρ : ℝ} (hρ : ρ < 1) (a : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ρ * (Real.log N ^ a / N)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (sub_pos.2 hρ)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hN', Real.rpow_one]
  field_simp

/-! ### The two bounds -/

/-- Moving a positive factor to the other side. -/
theorem le_mul_div_of_mul_div_le {x b y z : ℝ} (h : 0 < y / z) (hx : x * (y / z) ≤ b) :
    x ≤ b * (z / y) := by
  rwa [← inv_div y z, ← div_eq_mul_inv, le_div_iff₀ h]

/-- From a bound on the mean to the same bound almost surely, at a slightly larger constant: if the
mean number of distinct values among `N` draws, times `(ln N)^a / N`, is eventually at most `g N`
with `g N → l`, then for every `b > l` the mean is eventually at most `b N / (ln N)^a`, and almost
surely so is the number of distinct values among the first `N` draws. Here the draws are
independent, with one probability law `P`. -/
theorem eventually_distinctCount_le_of_limit_lt {b l : ℝ} (hbl : l < b) {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 l))
    (hmean : ∀ᶠ N : ℕ in atTop, (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
      * (Real.log N ^ a / N) ≤ g N) :
    (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ b * (N / Real.log N ^ a)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      distinctCountUpto N ω ≤ b * (N / Real.log N ^ a) := by
  obtain ⟨b', hlb, hbb⟩ := exists_between hbl
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N ^ a / N := by
    filter_upwards [eventually_gt_atTop 1] with N hN
    have : (1 : ℝ) < N := by exact_mod_cast hN
    have := Real.log_pos this
    positivity
  have key : ∀ᶠ N : ℕ in atTop,
      (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
        ≤ b' * (N / Real.log N ^ a) := by
    filter_upwards [hmean, hg.eventually (gt_mem_nhds hlb), hpos] with N h1 h2 h3
    exact le_mul_div_of_mul_div_le h3 (h1.trans h2.le)
  have hsmall := (tendsto_natCast_rpow_mul_log_rpow_div
    (by norm_num : (3 / 4 : ℝ) < 1) a).eventually (gt_mem_nhds (sub_pos.2 hbb))
  constructor
  · filter_upwards [key, hpos] with N h1 h3
    refine h1.trans (mul_le_mul_of_nonneg_right hbb.le ?_)
    rw [← inv_div]; exact (inv_pos.2 h3).le
  · filter_upwards [ae_eventually_abs_distinctCountUpto_sub_lt_rpow P
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with ω hω
    filter_upwards [hω, key, hsmall, hpos] with N h1 h2 h4 h3
    have h5 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (b - b') * (N / Real.log N ^ a) :=
      le_mul_div_of_mul_div_le h3 h4.le
    have := (abs_lt.1 h1).2
    linarith

/-- **The upper bound at a power tail of the size.** Let `n^a P(f > n) → c`, and let every value `τ`
of positive probability have probability at least `q^{f τ}`, `0 < q < 1`. For every
`b > c (−ln q)^a`, from some `N` on the mean number of distinct values among `N` draws is at most
`b N / (ln N)^a`; and almost surely, from some `N` on, so is the number of distinct values among the
first `N` draws. Here the draws are independent, with one probability law `P`. -/
theorem eventually_distinctCount_le_of_tail
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c))
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hlo : ∀ τ, atomMass P τ ≠ 0 → q ^ f τ ≤ atomMass P τ)
    {b : ℝ} (hb : c * (-Real.log q) ^ a < b) :
    (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ b * (N / Real.log N ^ a)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      distinctCountUpto N ω ≤ b * (N / Real.log N ^ a) := by
  have hk : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq hq1)
  set k := -Real.log q with hkdef
  -- a threshold exponent `θ < 1` close enough to one
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ : ∃ θ : ℝ, (0 < θ ∧ θ < 1) ∧ c / (θ / k) ^ a < b := by
    have hcont : Tendsto (fun θ : ℝ => c / (θ / k) ^ a) (𝓝[<] 1) (𝓝 (c / (1 / k) ^ a)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine tendsto_const_nhds.div
        ((tendsto_id.div_const k).rpow_const (Or.inl (by simpa using hk.ne'))) ?_
      exact (Real.rpow_pos_of_pos (by positivity) a).ne'
    have hlim : c / (1 / k) ^ a = c * k ^ a := by
      rw [one_div, Real.inv_rpow hk.le, div_inv_eq_mul]
    rw [hlim] at hcont
    have h1 := hcont.eventually (gt_mem_nhds hb)
    have h2 : ∀ᶠ θ : ℝ in 𝓝[<] 1, 0 < θ :=
      nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    obtain ⟨θ, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨θ, ⟨h4, h5⟩, h3⟩
  have hu : 0 < θ / k := div_pos hθ0 hk
  have hg := (tendsto_natCast_rpow_mul_log_rpow_div hθ1 a).add
    (tendsto_log_rpow_mul_measureReal ht hu)
  rw [zero_add] at hg
  refine eventually_distinctCount_le_of_limit_lt hθ hg ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hL := Real.log_pos hN1
  have hMpos : (0 : ℝ) < (N : ℝ) ^ θ := Real.rpow_pos_of_pos hN' θ
  have hle := integral_distinctCount_le_add_mul_measureReal P N hMpos
  have hnull : P.real {τ | atomMass P τ = 0} = 0 := by
    have h := hasSum_indicator_atomMass P {τ | atomMass P τ = 0}
    have hz : ({τ | atomMass P τ = 0}).indicator (atomMass P) = fun _ => 0 := by
      funext τ
      by_cases hτ : atomMass P τ = 0 <;> simp [hτ]
    rw [hz] at h
    exact h.unique hasSum_zero
  have hsub : {τ | atomMass P τ ≤ 1 / (N : ℝ) ^ θ}
      ⊆ {τ | atomMass P τ = 0} ∪ {τ | θ / k * Real.log N ≤ f τ} := fun τ hτ => by
    by_cases h0 : atomMass P τ = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have h3 : q ^ f τ ≤ 1 / (N : ℝ) ^ θ := (hlo τ h0).trans hτ
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, one_div,
        Real.log_inv, Real.log_rpow hN'] at h3
      have h4 : (f τ : ℝ) * Real.log q = -(k * f τ) := by rw [hkdef]; ring
      change θ / k * Real.log N ≤ f τ
      rw [div_mul_eq_mul_div, div_le_iff₀ hk]
      linarith
  have hm : P.real {τ | atomMass P τ ≤ 1 / (N : ℝ) ^ θ}
      ≤ P.real {τ | θ / k * Real.log N ≤ f τ} := by
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [hnull, zero_add]
  have hfac : 0 < Real.log N ^ a / N := by positivity
  calc _ ≤ ((N : ℝ) ^ θ + N * P.real {τ | θ / k * Real.log N ≤ f τ}) * (Real.log N ^ a / N) := by
        gcongr
        exact hle.trans (by gcongr)
    _ = _ := by field_simp

/-- **The lower bound at a power tail of the size.** Let `n^a P(f > n) → c`, and let every value `τ`
have probability at most `B η^{f τ}`, `0 < η < 1` and `B > 0`. For every `b < c (−ln η)^a`, from
some `N` on the mean number of distinct values among `N` draws is at least `b N / (ln N)^a`; and
almost surely, from some `N` on, so is the number of distinct values among the first `N` draws. Here
the draws are independent, with one probability law `P`. -/
theorem eventually_le_distinctCount_of_tail
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c))
    {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (hη1 : η < 1) (hup : ∀ τ, atomMass P τ ≤ B * η ^ f τ)
    {b : ℝ} (hb : b < c * (-Real.log η) ^ a) :
    (∀ᶠ N : ℕ in atTop, b * (N / Real.log N ^ a)
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
      b * (N / Real.log N ^ a) ≤ distinctCountUpto N ω := by
  have hl : 0 < -Real.log η := neg_pos.2 (Real.log_neg hη hη1)
  set l := -Real.log η with hldef
  -- a threshold exponent `θ > 1` close enough to one
  obtain ⟨b', hbb, hb'⟩ := exists_between hb
  obtain ⟨θ, hθ1, hθ⟩ : ∃ θ : ℝ, 1 < θ ∧ b' < c / (θ / l) ^ a := by
    have hcont : Tendsto (fun θ : ℝ => c / (θ / l) ^ a) (𝓝[>] 1) (𝓝 (c / (1 / l) ^ a)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine tendsto_const_nhds.div
        ((tendsto_id.div_const l).rpow_const (Or.inl (by simpa using hl.ne'))) ?_
      exact (Real.rpow_pos_of_pos (by positivity) a).ne'
    have hlim : c / (1 / l) ^ a = c * l ^ a := by
      rw [one_div, Real.inv_rpow hl.le, div_inv_eq_mul]
    rw [hlim] at hcont
    obtain ⟨θ, h3, h4⟩ := ((hcont.eventually (lt_mem_nhds hb')).and self_mem_nhdsWithin).exists
    exact ⟨θ, h4, h3⟩
  have hu : 0 < θ / l := div_pos (by linarith) hl
  -- the factor `1 − N s_N` tends to one, `s_N = B N^{−θ}`
  have hone : Tendsto (fun N : ℕ => 1 - B * (N : ℝ) ^ (1 - θ)) atTop (𝓝 1) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.2 hθ1)).comp
      tendsto_natCast_atTop_atTop).const_mul B
    simpa [Function.comp_def, neg_sub] using tendsto_const_nhds.sub h
  have hg := hone.mul (tendsto_log_rpow_mul_measureReal ht hu)
  rw [one_mul] at hg
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N ^ a / N := by
    filter_upwards [eventually_gt_atTop 1] with N hN
    have : (1 : ℝ) < N := by exact_mod_cast hN
    have := Real.log_pos this
    positivity
  have key : ∀ᶠ N : ℕ in atTop, b' * (N / Real.log N ^ a)
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
    filter_upwards [eventually_gt_atTop 1, hg.eventually (lt_mem_nhds hθ), hpos,
      hone.eventually (lt_mem_nhds one_pos)] with N hN h1 h3 h6
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hN' : (0 : ℝ) < N := by linarith
    have hs0 : 0 ≤ B * (N : ℝ) ^ (-θ) := by positivity
    refine le_trans ?_ (mul_measureReal_le_integral_distinctCount P N hs0)
    have hNs : (N : ℝ) * (B * (N : ℝ) ^ (-θ)) = B * (N : ℝ) ^ (1 - θ) := by
      rw [sub_eq_add_neg, Real.rpow_add hN', Real.rpow_one]; ring
    have hsub : {τ | θ / l * Real.log N ≤ f τ} ⊆ {τ | atomMass P τ ≤ B * (N : ℝ) ^ (-θ)} :=
      fun τ hτ => by
        refine (hup τ).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
        have h7 : θ * Real.log N ≤ l * f τ := by
          have : θ / l * Real.log N ≤ f τ := hτ
          rw [div_mul_eq_mul_div, div_le_iff₀ hl] at this
          linarith
        rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
          Real.log_rpow hN']
        have : (f τ : ℝ) * Real.log η = -(l * f τ) := by rw [hldef]; ring
        linarith
    rw [hNs]
    have hm := measureReal_mono (μ := P) hsub
    rw [← inv_div, ← div_eq_mul_inv, div_le_iff₀ h3]
    calc b' ≤ _ := h1.le
      _ = N * (1 - B * (N : ℝ) ^ (1 - θ)) * P.real {τ | θ / l * Real.log N ≤ f τ}
          * (Real.log N ^ a / N) := by field_simp
      _ ≤ _ := by gcongr
  have hsmall := (tendsto_natCast_rpow_mul_log_rpow_div
    (by norm_num : (3 / 4 : ℝ) < 1) a).eventually (gt_mem_nhds (sub_pos.2 hbb))
  constructor
  · filter_upwards [key, hpos] with N h1 h3
    refine (mul_le_mul_of_nonneg_right hbb.le ?_).trans h1
    rw [← inv_div]; exact (inv_pos.2 h3).le
  · filter_upwards [ae_eventually_abs_distinctCountUpto_sub_lt_rpow P
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with ω hω
    filter_upwards [hω, key, hsmall, hpos] with N h1 h2 h4 h3
    have h5 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (b' - b) * (N / Real.log N ^ a) :=
      le_mul_div_of_mul_div_le h3 h4.le
    have := (abs_lt.1 h1).1
    linarith

/-- **The limit at one geometric rate.** Let `n^a P(f > n) → c`, and let every value `τ` of positive
probability have probability exactly `q^{f τ}`, `0 < q < 1`. Then the number of distinct values
among `N` draws, times `(ln N)^a / N`, tends to `c (−ln q)^a`: in mean, and almost surely. Here the
draws are independent, with one probability law `P`. -/
theorem tendsto_distinctCount_mul_of_tail
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c))
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (heq : ∀ τ, atomMass P τ ≠ 0 → atomMass P τ = q ^ f τ) :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P))
      * (Real.log N ^ a / N)) atTop (𝓝 (c * (-Real.log q) ^ a)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun N : ℕ => distinctCountUpto N ω * (Real.log N ^ a / N)) atTop
        (𝓝 (c * (-Real.log q) ^ a)) := by
  set L := c * (-Real.log q) ^ a with hL
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < Real.log N ^ a / N := by
    filter_upwards [eventually_gt_atTop 1] with N hN
    have : (1 : ℝ) < N := by exact_mod_cast hN
    have := Real.log_pos this
    positivity
  have hstep : ∀ k : ℕ, L - 1 / ((k : ℝ) + 1) < L ∧ L < L + 1 / ((k : ℝ) + 1) := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    constructor <;> linarith
  have hlow := fun k => eventually_le_distinctCount_of_tail (B := 1) ht one_pos hq hq1
    (fun τ => by
      rw [one_mul]
      by_cases h : atomMass P τ = 0
      · rw [h]; positivity
      · exact (heq τ h).le) (hstep k).1
  have hupp := fun k => eventually_distinctCount_le_of_tail ht hq hq1
    (fun τ h => (heq τ h).ge) (hstep k).2
  have key : ∀ g : ℕ → ℝ,
      (∀ k : ℕ, ∀ᶠ N : ℕ in atTop, (L - 1 / ((k : ℝ) + 1)) * (N / Real.log N ^ a) ≤ g N) →
      (∀ k : ℕ, ∀ᶠ N : ℕ in atTop, g N ≤ (L + 1 / ((k : ℝ) + 1)) * (N / Real.log N ^ a)) →
      Tendsto (fun N : ℕ => g N * (Real.log N ^ a / N)) atTop (𝓝 L) := by
    intro g h1 h2
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hl)
      filter_upwards [h1 k, hpos] with N h3 h4
      rw [← inv_div (Real.log N ^ a), ← div_eq_mul_inv, div_le_iff₀ h4] at h3
      linarith
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hl)
      filter_upwards [h2 k, hpos] with N h3 h4
      rw [← inv_div (Real.log N ^ a), ← div_eq_mul_inv, le_div_iff₀ h4] at h3
      linarith
  refine ⟨key _ (fun k => (hlow k).1) fun k => (hupp k).1, ?_⟩
  filter_upwards [ae_all_iff.2 fun k => (hlow k).2, ae_all_iff.2 fun k => (hupp k).2] with ω h1 h2
  exact key _ h1 h2

/-! ### Images -/

/-- The mean number of distinct images of `N` draws is at most the mean number of distinct values.
Here the draws are independent, with one probability law `P`. -/
theorem integral_distinctCount_comp_le {Y : Type*} (φ : T → Y) (N : ℕ) :
    ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω => Nat.cast_nonneg _)
    (integrable_distinctCount _) (Eventually.of_forall fun ω => ?_)
  exact Nat.cast_le.2 (distinctCount_comp_le φ ω)

/-- **Few values to an image.** If at most `K` values of positive probability share an image under
`φ`, then the number of distinct values is at most `K` times the number of distinct images: in mean
among `N` draws, and almost surely among the first `N` draws at every `N`. Here the draws are
independent, with one probability law `P`. -/
theorem BoundedFibers.distinctCount_le_mul_distinctCount_comp {Y : Type*} {φ : T → Y} {K : ℕ}
    (h : BoundedFibers φ P K) :
    (∀ N : ℕ, ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ K * ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ N : ℕ,
      distinctCountUpto N ω ≤ K * distinctCountUpto N (φ ∘ ω) := by
  have hae : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ N : ℕ,
      distinctCountUpto N ω ≤ K * distinctCountUpto N (φ ∘ ω) := by
    filter_upwards [ae_forall_measure_singleton_ne_zero P] with ω hω N
    have h1 := h.distinctCount_le_mul (prefixSample N ω) fun i => hω i
    simp only [distinctCountUpto]
    exact_mod_cast h1
  refine ⟨fun N => ?_, hae⟩
  have hmp := measurePreserving_prefixSample (fun _ : ℕ => P) N
  have hint : ∀ g : (Fin N → T) → ℝ, ∫ x, g x ∂(Measure.pi fun _ : Fin N => P)
      = ∫ ω, g (prefixSample N ω) ∂(Measure.infinitePi fun _ : ℕ => P) := fun g => by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hbd : ∀ g : (Fin N → T) → ℕ, (∀ x, g x ≤ N) →
      Integrable (fun ω => (g (prefixSample N ω) : ℝ)) (Measure.infinitePi fun _ : ℕ => P) :=
    fun g hg => Integrable.of_bound
      ((Measurable.of_discrete (f := fun x => (g x : ℝ))).comp hmp.measurable).aestronglyMeasurable
      N (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hg _)
  rw [hint, hint, ← integral_const_mul]
  refine integral_mono_ae (hbd _ distinctCount_le)
    ((hbd (fun x => distinctCount (φ ∘ x)) fun x => distinctCount_le _).const_mul _) ?_
  filter_upwards [hae] with ω hω
  exact hω N

/-- **Few images at a bounded size.** Let `n^a P(f > n) → c` with `0 < a < 1`, and let `φ` give at
most `D (M + 1)` images to the values of size at most `M`, for every `M`. Then there is `C > 0` such
that, from some `N` on, the mean number of distinct images of `N` draws is at most `C N^{1/(1+a)}`;
and almost surely, from some `N` on, so is the number of distinct images of the first `N` draws.
Here the draws are independent, with one probability law `P`. -/
theorem eventually_distinctCount_comp_le_rpow (ha : 0 < a) (ha1 : a < 1)
    (ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a * P.real {τ | n < f τ}) atTop (𝓝 c))
    {Y : Type*} (φ : T → Y) {D : ℕ} (hD : ∀ M : ℕ, (φ '' {τ | f τ ≤ M}).encard ≤ D * (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
        ≤ C * (N : ℝ) ^ (1 / (1 + a))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∀ᶠ N : ℕ in atTop,
        distinctCountUpto N (φ ∘ ω) ≤ C * (N : ℝ) ^ (1 / (1 + a)) := by
  classical
  set ρ : ℝ := 1 / (1 + a) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρhalf : 1 / 2 < ρ := one_div_lt_one_div_of_lt (by linarith) (by linarith)
  -- run by run: the images of small values, and one image for each large value
  have hcount : ∀ {N : ℕ} (M : ℕ) (ω : Fin N → T), ((distinctCount (φ ∘ ω) : ℕ) : ℝ)
      ≤ D * (M + 1) + ∑ i, {τ | M < f τ}.indicator (1 : T → ℝ) (ω i) := by
    intro N M ω
    set A := φ '' {τ | f τ ≤ M} with hA
    have hAfin : A.Finite := Set.finite_of_encard_le_coe (k := D * (M + 1))
      (by exact_mod_cast hD M)
    have hAcard : A.ncard ≤ D * (M + 1) := by
      have h := hD M
      rw [← hA, ← hAfin.cast_ncard_eq] at h
      exact_mod_cast h
    set I : Finset (Fin N) := Finset.univ.filter fun i => M < f (ω i) with hI
    have hsub : Set.range (φ ∘ ω) ⊆ A ∪ ↑(I.image (φ ∘ ω)) := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : M < f (ω i)
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)))
      · exact Or.inl ⟨ω i, not_lt.1 hi, rfl⟩
    have h1 : distinctCount (φ ∘ ω) ≤ D * (M + 1) + I.card := by
      refine (Set.ncard_le_ncard hsub (hAfin.union (Finset.finite_toSet _))).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add hAcard ?_))
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le
    have h2 : ∑ i, {τ | M < f τ}.indicator (1 : T → ℝ) (ω i) = I.card := by
      rw [hI, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : M < f (ω i) <;> simp [hi]
    rw [h2]
    exact_mod_cast h1
  have hmean : ∀ N M : ℕ, ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
      ≤ D * (M + 1) + N * P.real {τ | M < f τ} := by
    intro N M
    have hS : MeasurableSet {τ | M < f τ} := (Set.to_countable _).measurableSet
    have hind : Integrable ({τ | M < f τ}.indicator (1 : T → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hS
    have hindN : ∀ i : Fin N, Integrable (fun ω : Fin N → T =>
        {τ | M < f τ}.indicator (1 : T → ℝ) (ω i)) (Measure.pi fun _ : Fin N => P) := fun i =>
      (measurePreserving_eval (fun _ : Fin N => P) i).integrable_comp_of_integrable hind
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => Nat.cast_nonneg _)
      ((integrable_const _).add (integrable_finsetSum _ fun i _ => hindN i))
      (Eventually.of_forall fun ω => hcount M ω)).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hindN i),
      integral_finsetSum _ fun i _ => hindN i]
    have hone : ∀ i : Fin N, ∫ ω : Fin N → T, {τ | M < f τ}.indicator (1 : T → ℝ) (ω i)
        ∂(Measure.pi fun _ : Fin N => P) = P.real {τ | M < f τ} := fun i => by
      rw [integral_comp_eval (μ := fun _ : Fin N => P) (i := i) hind.aestronglyMeasurable,
        integral_indicator_one hS]
    simp [hone]
  have hc0 : 0 ≤ c := ge_of_tendsto' ht fun n => by positivity
  have hx : Tendsto (fun N : ℕ => (N : ℝ) ^ ρ) atTop atTop :=
    (tendsto_rpow_atTop hρ0).comp tendsto_natCast_atTop_atTop
  have htail := ((tendsto_rpow_mul_measureReal_le_natCast ht).comp hx).eventually
    (gt_mem_nhds (lt_add_one c))
  have key : ∀ᶠ N : ℕ in atTop,
      ∫ ω, ((distinctCount (φ ∘ ω) : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P)
        ≤ (2 * D + (c + 1)) * (N : ℝ) ^ ρ := by
    filter_upwards [htail, hx.eventually_ge_atTop 1, eventually_gt_atTop 0] with N h1 h2 hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set x : ℝ := (N : ℝ) ^ ρ with hxdef
    have hx0 : 0 < x := by linarith
    refine (hmean N ⌊x⌋₊).trans ?_
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have h4 : P.real {τ | ⌊x⌋₊ < f τ} ≤ P.real {τ | x ≤ f τ} := measureReal_mono fun τ hτ =>
      ((Nat.floor_lt hx0.le).1 hτ).le
    have h5 : (N : ℝ) = x * x ^ a := by
      rw [hxdef, ← Real.rpow_mul hN'.le, ← Real.rpow_add hN']
      have : ρ + ρ * a = 1 := by rw [hρdef]; field_simp
      rw [this, Real.rpow_one]
    simp only [Function.comp_apply] at h1
    have h6 : (N : ℝ) * P.real {τ | ⌊x⌋₊ < f τ} ≤ (c + 1) * x := by
      calc (N : ℝ) * P.real {τ | ⌊x⌋₊ < f τ} ≤ N * P.real {τ | x ≤ f τ} := by gcongr
        _ = x * (x ^ a * P.real {τ | x ≤ f τ}) := by rw [← mul_assoc, ← h5]
        _ ≤ x * (c + 1) := by gcongr
        _ = (c + 1) * x := mul_comm _ _
    have h7 : (D : ℝ) * (⌊x⌋₊ + 1) ≤ 2 * D * x := by
      have : (D : ℝ) * (⌊x⌋₊ + 1) ≤ D * (2 * x) := by gcongr; linarith
      linarith
    linarith
  refine ⟨2 * D + (c + 1) + 1, by positivity, ?_, ?_⟩
  · filter_upwards [key] with N hN
    refine hN.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · filter_upwards [ae_eventually_abs_distinctCountUpto_comp_sub_lt_rpow P φ hρhalf] with ω hω
    filter_upwards [hω, key] with N h1 h2
    have := (abs_lt.1 h1).2
    linarith

end ProbabilityTheory.Occupancy
