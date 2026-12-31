/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryEndpoint

/-!
# The discovery exponent from above

Draw independently and count the distinct items `U(N)` among the first `N` draws. A lower
bound on `liminf ln U(N)/ln N` from a polynomial lower bound on the mean count is proved in
`PricedGrammars.Classical.Probability.AlmostSureExponent`
(`ProbabilityTheory.Occupancy.ae_le_liminf_log_distinctCountUpto_div_log`). This file proves the
matching upper bound on the
`limsup` from a polynomial upper bound on the mean count, and the convergence of the ratio when
the two exponents agree.

## Main results

* `limsup_log_div_log_le` — a ceiling on the exponent of a nonnegative observable: if
  `f N ≤ a·N^β` eventually, with `0 < a` and `0 ≤ β`, and the ratio is cobounded, then
  `limsup ln f(N)/ln N ≤ β`.
* `ae_eventually_distinctCountUpto_le` — the upper-direction Markov/Borel–Cantelli argument along
  a geometric grid, from a mean bound `c·N^β` with `0 < c`, `0 < β`, `0 < ε`.
* `ae_limsup_log_distinctCountUpto_le_of_integral` — the exponent bound it gives: under the same
  mean bound, `limsup ln U(N)/ln N ≤ β + ε` almost surely.
* `ae_limsup_log_distinct_le` — **the upper bound**: if `0 < β` and the mean distinct count is at
  most `N^{β+o(1)}`, then `limsup ln U(N)/ln N ≤ β` almost surely.
* `ae_tendsto_log_distinct` — **the convergence**: given an almost-sure floor `β` on the
  `liminf` and an almost-sure ceiling `β` on the `limsup`, the ratio converges to `β`.
* `ProbabilityTheory.Occupancy.zero_le_liminf_log_distinctCountUpto` — the lower exponent is
  nonnegative on
  every run.

## Modeling decisions

* **Independent draws.** The items are a countable measurable type `T` with measurable points;
  the draws are independent, the `i`-th from a probability measure `μ i` (a product measure, not
  necessarily identically distributed). The laws are
  whatever the caller supplies.
* **The count.** `U(N)` is the number of distinct items among the first `N` draws; the
  exponent is `ln U(N)/ln N`, with Lean's convention `Real.log 0 = 0`.

## Scope

The upper bound `ae_limsup_log_distinct_le` takes a ceiling `N^{β+o(1)}` on the mean distinct count
as a hypothesis; the module does not prove that ceiling for any sampler, and the analytic conditions
that would give it are neither proved nor assumed here. `ae_tendsto_log_distinct` takes both the
floor and the ceiling as hypotheses and only composes them. `limsup_log_div_log_le` carries a
coboundedness side condition, which the callers here supply from nonnegativity. The results are
almost-sure statements about exponents only; no rate of convergence and no constant beyond the
stated mean bound is claimed.

## Implementation notes

### 1. A ceiling on a `limsup` without a junk value

`limsup_log_div_log_le` is the mirror of `ProbabilityTheory.Occupancy.le_liminf_log_div_log`. The
junk value that complicates the floor form does no harm here: an observable that vanishes has
`Real.log 0 = 0`, and `0` is at most any nonnegative exponent, so a vanishing count can only help an
upper bound. So the statement needs, beyond the polynomial ceiling itself, only that the observable
and the exponent are nonnegative and that the ratio is cobounded; the cobounded side condition is
supplied by Mathlib's `Filter.isCoboundedUnder_le_of_eventually_le`, from the same nonnegativity.

### 2. The upper-direction Markov/Borel–Cantelli argument

`ae_eventually_distinctCountUpto_le` runs the geometric grid `N = 2^{k+1}` in
the upper direction: Markov at level `N^{β+ε}` against a mean of order `N^β`
leaves a geometric budget, first Borel–Cantelli turns it into an eventual
bound along the grid, and `ProbabilityTheory.Occupancy.eventually_le_of_grid_upper`
interpolates to every `N`. The exponent is then read off, and the passage from
"for each `ε`" to "for all `ε` at once" is the countability of the rationals.

### What enters as a hypothesis

`ae_limsup_log_distinct_le` assumes only `0 < β` and that the mean distinct count is at most
`N^{β+o(1)}`, and concludes `limsup ln U(N)/ln N ≤ β` almost surely. `ae_tendsto_log_distinct`
composes such a ceiling with a floor: when the two exponents agree the ratio has a limit.

The analytic conditions behind a mean bound (a limit, a gap, differentiability and
non-degeneracy of the growth rate) are not proved here and are not assumed here: they enter
only through the growth hypothesis.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

discovery exponent, distinct count, Borel–Cantelli, Markov inequality,
limsup, occupancy
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology BigOperators

namespace ProbabilityTheory.Occupancy

/-! ### A junk-free ceiling on the exponent -/

/-- **A polynomial ceiling caps the exponent.** If `f N ≤ a·N^β` eventually
with `a > 0` and `β ≥ 0`, then the log-ratio has `limsup` at most `β`.

Beyond that polynomial ceiling, nonnegativity and coboundedness, nothing is assumed, and no junk
value can spoil the bound: where `f` vanishes the logarithm takes the value `0`, which is already at
most `β`. That asymmetry is why the upper leg is cleaner than the lower one. -/
theorem limsup_log_div_log_le {f : ℕ → ℝ} {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β)
    (hnn : ∀ N, 0 ≤ f N)
    (hupp : ∀ᶠ N : ℕ in atTop, f N ≤ a * (N : ℝ) ^ β)
    (hcob : IsCoboundedUnder (· ≤ ·) atTop fun N : ℕ => Real.log (f N) / Real.log N) :
    limsup (fun N : ℕ => Real.log (f N) / Real.log N) atTop ≤ β := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ᶠ N : ℕ in atTop, Real.log (f N) / Real.log N ≤ β + ε := by
    filter_upwards [hupp, hlogN.eventually_ge_atTop (|Real.log a| / ε),
      eventually_ge_atTop 2] with N hN hlogge hN2
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
    have hL : 0 < Real.log N := Real.log_pos hN1
    have hNβ : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
    have habs : |Real.log a| ≤ ε * Real.log N := by
      rw [div_le_iff₀ hε] at hlogge
      linarith
    have hloga : Real.log a ≤ ε * Real.log N := le_trans (le_abs_self _) habs
    rcases lt_or_ge 0 (f N) with hpos | hzero
    · have hstep : Real.log (f N) ≤ Real.log (a * (N : ℝ) ^ β) :=
        Real.log_le_log hpos hN
      rw [Real.log_mul ha.ne' hNβ.ne', Real.log_rpow (by linarith)] at hstep
      rw [div_le_iff₀ hL]
      nlinarith
    · have hf0 : f N = 0 := le_antisymm hzero (hnn N)
      rw [hf0, Real.log_zero, zero_div]
      linarith
  exact limsup_le_of_le hcob key

/-! ### The almost-sure ceiling -/

section Sampling

variable {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
  {μ : ℕ → Measure T} [∀ i, IsProbabilityMeasure (μ i)]

/-- A summable nonnegative budget has finite total mass in `[0, ∞]`. -/
theorem tsum_ofReal_ne_top {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (hsum : Summable D) :
    (∑' k, ENNReal.ofReal (D k)) ≠ ⊤ := by
  have hnn : Summable fun k => (D k).toNNReal := by
    rw [← NNReal.summable_coe]
    exact hsum.congr fun k => (Real.coe_toNNReal _ (hD k)).symm
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 hnn

omit [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- The log-ratio of a count is nonnegative once the horizon is at least two:
a count is a natural number, so its logarithm is either nonnegative or the
junk value `0`. -/
theorem zero_le_log_distinctCountUpto_div (ω : ℕ → T) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log N := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hL : 0 < Real.log N := Real.log_pos hN1
  refine div_nonneg ?_ hL.le
  exact Real.log_natCast_nonneg _

/-- **The upper-direction grid argument.** A mean distinct count at most `c·N^β` at every `N ≥ 1`,
with `c > 0`, `β > 0` and `ε > 0`, keeps the distinct count of the first `N` draws at most
`(2N)^{β+ε}`, eventually and almost surely. Markov supplies the exceedance mass at the grid points,
first Borel–Cantelli turns the geometric budget into an eventual bound, and monotonicity
interpolates to every horizon. -/
theorem ae_eventually_distinctCountUpto_le {c β ε : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hε : 0 < ε)
    (hgrow : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)
        ≤ c * (N : ℝ) ^ β) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N : ℕ in atTop,
      ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ≤ (2 : ℝ) ^ (β + ε) * (N : ℝ) ^ (β + ε) := by
  set X : ℕ → (ℕ → T) → ℝ :=
    fun k ω => ProbabilityTheory.Occupancy.distinctCountUpto (2 ^ (k + 1)) ω with hX
  set a : ℕ → ℝ := fun k => ((2 : ℝ) ^ (k + 1)) ^ (β + ε) with ha
  have hgrid : ∀ k : ℕ, (1 : ℝ) < (2 : ℝ) ^ (k + 1) := by
    intro k
    have : (1 : ℝ) = (2 : ℝ) ^ (0 : ℕ) := by norm_num
    rw [this]
    exact pow_lt_pow_right₀ one_lt_two (Nat.succ_pos k)
  have hapos : ∀ k, 0 < a k := fun k =>
    Real.rpow_pos_of_pos (by positivity) _
  have hXnn : ∀ k ω, 0 ≤ X k ω := fun k ω =>
    ProbabilityTheory.Occupancy.distinctCountUpto_nonneg _ _
  have hXint : ∀ k, Integrable (X k) (Measure.infinitePi μ) := by
    intro k
    have := (ProbabilityTheory.Occupancy.memLp_distinctCountUpto (μ := μ) (2 ^ (k + 1)))
    exact this.integrable (by norm_num)
  -- the mean at a grid point
  have hmean : ∀ k : ℕ, ∫ ω, X k ω ∂(Measure.infinitePi μ)
      ≤ c * ((2 : ℝ) ^ (k + 1)) ^ β := by
    intro k
    rw [hX]
    rw [ProbabilityTheory.Occupancy.integral_distinctCountUpto]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have := hgrow (2 ^ (k + 1)) h1
    have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; ring
    rwa [hcast] at this
  -- the Markov budget is geometric
  have hratio : ∀ k : ℕ,
      (∫ ω, X k ω ∂(Measure.infinitePi μ)) / a k ≤ c * ((2 : ℝ) ^ (-ε)) ^ k := by
    intro k
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hsplit : a k = ((2 : ℝ) ^ (k + 1)) ^ β * ((2 : ℝ) ^ (k + 1)) ^ ε := by
      rw [ha, ← Real.rpow_add h2]
    have hposβ : (0 : ℝ) < ((2 : ℝ) ^ (k + 1)) ^ β := Real.rpow_pos_of_pos h2 β
    have hposε : (0 : ℝ) < ((2 : ℝ) ^ (k + 1)) ^ ε := Real.rpow_pos_of_pos h2 ε
    rw [hsplit, div_le_iff₀ (by positivity)]
    have hstep : ∫ ω, X k ω ∂(Measure.infinitePi μ)
        ≤ c * ((2 : ℝ) ^ (k + 1)) ^ β := hmean k
    have hgeo : c * ((2 : ℝ) ^ (k + 1)) ^ β
        ≤ c * ((2 : ℝ) ^ (-ε)) ^ k * (((2 : ℝ) ^ (k + 1)) ^ β * ((2 : ℝ) ^ (k + 1)) ^ ε) := by
      have hid : ((2 : ℝ) ^ (-ε)) ^ k * ((2 : ℝ) ^ (k + 1)) ^ ε = (2 : ℝ) ^ ε := by
        have h2nn : (0 : ℝ) ≤ 2 := by norm_num
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul h2nn,
          ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul h2nn,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      have hone : (1 : ℝ) ≤ (2 : ℝ) ^ ε := Real.one_le_rpow (by norm_num) hε.le
      calc c * ((2 : ℝ) ^ (k + 1)) ^ β
          = c * ((2 : ℝ) ^ (k + 1)) ^ β * 1 := by ring
        _ ≤ c * ((2 : ℝ) ^ (k + 1)) ^ β * (2 : ℝ) ^ ε := by
            have : 0 ≤ c * ((2 : ℝ) ^ (k + 1)) ^ β := by positivity
            nlinarith
        _ = c * ((2 : ℝ) ^ (-ε)) ^ k * (((2 : ℝ) ^ (k + 1)) ^ β * ((2 : ℝ) ^ (k + 1)) ^ ε) := by
            rw [← hid]; ring
    linarith
  have hsum : (∑' k, ENNReal.ofReal ((∫ ω, X k ω ∂(Measure.infinitePi μ)) / a k)) ≠ ⊤ := by
    refine tsum_ofReal_ne_top (fun k => ?_) ?_
    · exact div_nonneg (integral_nonneg fun ω => hXnn k ω) (hapos k).le
    · have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-ε) := (Real.rpow_pos_of_pos (by norm_num) _).le
      have hr1 : (2 : ℝ) ^ (-ε) < 1 := by
        refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
        linarith
      refine Summable.of_nonneg_of_le
        (fun k => div_nonneg (integral_nonneg fun ω => hXnn k ω) (hapos k).le)
        hratio ?_
      exact (summable_geometric_of_lt_one hr0 hr1).mul_left c
  have hgridae := ProbabilityTheory.Occupancy.ae_eventually_lt_of_summable hXint hXnn hapos hsum
  filter_upwards [hgridae] with ω hω
  have hfin := ProbabilityTheory.Occupancy.eventually_le_of_grid_upper (a := 1) (β := β + ε)
    (ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω) zero_le_one (by linarith)
    (by filter_upwards [hω] with k hk; rw [one_mul]; exact hk.le)
  filter_upwards [hfin] with N hN
  simpa using hN

/-- **The exponent from above, at one exponent.** -/
theorem ae_limsup_log_distinctCountUpto_le_of_integral {c β ε : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hε : 0 < ε)
    (hgrow : ∀ N : ℕ, 1 ≤ N →
      ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)
        ≤ c * (N : ℝ) ^ β) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      limsup (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop ≤ β + ε := by
  filter_upwards [ae_eventually_distinctCountUpto_le hc hβ hε hgrow] with ω hω
  refine limsup_log_div_log_le (a := (2 : ℝ) ^ (β + ε)) (by positivity) (by linarith)
    (fun N => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω) hω ?_
  refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact zero_le_log_distinctCountUpto_div ω hN

/-- **The upper leg.** If `0 < β` and the mean distinct count is at most `N^{β+o(1)}`, then almost
every run has `limsup ln U(N)/ln N ≤ β`.

The hypothesis is the mean estimate and nothing else; the passage
from "for each `ε`, almost surely" to "almost surely, for each `ε`" runs
through the countability of the rationals. -/
theorem ae_limsup_log_distinct_le {β : ℝ} (hβ : 0 < β)
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)
        ≤ c * (N : ℝ) ^ (β + ε)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      limsup (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop ≤ β := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂(Measure.infinitePi μ),
      (0 < (q : ℝ) → limsup (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop ≤ β + 2 * (q : ℝ)) := by
    intro q
    by_cases hq0 : 0 < (q : ℝ)
    · obtain ⟨c, hc, hgr⟩ := hgrow (q : ℝ) hq0
      have hβq : 0 < β + (q : ℝ) := by linarith
      filter_upwards [ProbabilityTheory.Occupancy.ae_limsup_log_distinctCountUpto_le_of_integral (μ
          := μ) hc hβq hq0 hgr] with ω hω
      intro _
      have : β + (q : ℝ) + (q : ℝ) = β + 2 * (q : ℝ) := by ring
      rwa [this] at hω
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq0
  filter_upwards [(ae_all_iff (p := fun (ω : ℕ → T) (q : ℚ) =>
    0 < (q : ℝ) → limsup (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
      / Real.log N) atTop ≤ β + 2 * (q : ℝ))).2 hq] with ω hω
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 3 by linarith)
  have hq0 : 0 < (q : ℝ) := hq1
  have := hω q hq0
  linarith

/-! ### The two legs together -/

omit [Countable T] [MeasurableSingletonClass T] [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The discovery exponent exists.** When the floor and the ceiling agree,
the log-ratio converges. Both the floor and the ceiling are hypotheses; the
ceiling is the form `ae_limsup_log_distinct_le` proves. The two
boundedness side conditions come from the count itself — it is nonnegative and
never exceeds the sample size. -/
theorem ae_tendsto_log_distinct {β : ℝ}
    (hfloor : ∀ᵐ ω ∂(Measure.infinitePi μ),
      β ≤ liminf (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop)
    (hceil : ∀ᵐ ω ∂(Measure.infinitePi μ),
      limsup (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop ≤ β) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop (𝓝 β) := by
  filter_upwards [hfloor, hceil] with ω h1 h2
  refine tendsto_of_le_liminf_of_limsup_le h1 h2 ⟨1, ?_⟩ ⟨0, ?_⟩
  · rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact ProbabilityTheory.Occupancy.log_div_log_le_one hN
      (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω)
      (ProbabilityTheory.Occupancy.distinctCountUpto_le N ω)
  · rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact zero_le_log_distinctCountUpto_div ω hN

end Sampling

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The lower exponent of the distinct count is nonnegative on every run. -/
theorem zero_le_liminf_log_distinctCountUpto {T : Type*} (ω : ℕ → T) : (0 : ℝ) ≤
    Filter.liminf (fun N ↦ Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N
    ω) / Real.log (↑N : ℝ)) Filter.atTop := by
  refine Filter.le_liminf_of_le ?_ ?_
  · refine isCoboundedUnder_ge_of_eventually_le atTop (x := 1) ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact ProbabilityTheory.Occupancy.log_div_log_le_one hN
        (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω)
      (ProbabilityTheory.Occupancy.distinctCountUpto_le N ω)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact ProbabilityTheory.Occupancy.zero_le_log_distinctCountUpto_div ω hN

end ProbabilityTheory.Occupancy
