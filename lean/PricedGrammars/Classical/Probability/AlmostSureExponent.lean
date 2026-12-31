/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.Occupancy
import Mathlib.Algebra.Order.Star.Real

/-!
# From a growing mean to an almost-sure growth exponent

A nondecreasing sequence of observables `X 0 ω ≤ X 1 ω ≤ …` is watched on a
single probability space. Two inputs are available about it: a **variance
budget** — each `X N` has variance at most its own mean — and a **mean growth
rate** — `E[X N] ≥ c·N^β`. This file turns those two into an almost-sure
statement about every path:

    almost surely, eventually `X N ω ≥ (c / 2^{β+1})·N^β`,

and hence, under the ceiling `0 ≤ X N ≤ N`, `β ≤ liminf log (X N ω) / log N` almost surely.

## Main definitions

* `prefixSample` — the projection of an infinite sample onto its first `N`
  coordinates.
* `distinctCountUpto` — the number of distinct values among the first `N`
  draws.

## Main results

`ae_eventually_polynomial_floor` and `ae_le_liminf_log_div_log` are the two
readings of the headline, and `ae_le_liminf_log_distinctCountUpto_div_log` is
its occupancy instance. All three take `c > 0`, `β > 0` and a mean growth `E[X N] ≥ c·N^β`
at every `N ≥ 1`; the two abstract readings also take the variance budget and monotonicity,
and `ae_le_liminf_log_div_log` the ceiling `0 ≤ X N ≤ N`, while the occupancy instance derives
the budget, monotonicity and ceiling of the distinct count itself.
`ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log` is the frequent form: with the variance
budget and the ceiling, but the growth only for infinitely many `N`, it bounds the `limsup`
(no monotonicity is assumed there).
`ProbabilityTheory.Occupancy.lintegral_prefixSample_distinctCount`
identifies the expected distinct count of the first `N` coordinates of the infinite product of
one law with that of a batch of `N` draws. The argument is the classical geometric-grid one and
is laid out here in four independent pieces.

* **Chebyshev, lower tail.** `measure_le_half_integral_le`: a variance budget
  `Var ≤ E` makes the event `X ≤ E/2` cost at most `4/E`. Nothing else about
  the observable is used.
* **Borel–Cantelli.** `ae_eventually_half_integral_lt`: if those costs are
  summable along a subsequence, then almost surely the subsequence eventually
  stays above half its mean.
* **Summability.** `tsum_ofReal_div_ne_top`: along the doubling grid `N = 2^k`
  a polynomial mean growth with `β > 0` makes the costs a geometric series, hence summable.
  (The interpolation step below also takes `β > 0`.)
* **Interpolation.** `eventually_le_of_grid`: monotonicity carries the grid
  bound to every index, at the cost of the single factor `2^β` incurred by
  rounding `N` down to `2^{⌊log₂ N⌋}`.

`ProbabilityTheory.Occupancy.lintegral_pi_eq_tsum` reads the expectation of any `[0, ∞]`-valued
statistic of a finite batch drawn from one law on a countable space as the sum
over batches weighted by the product of the pointwise masses.
`ProbabilityTheory.Occupancy.distinctCountUpto_comp_le`: merging values through a map never raises
the distinct count of the first `N` terms of a sequence, path by path.
`ProbabilityTheory.Occupancy.one_sub_distinctCountUpto_div_le_comp`: run by run, for every
sequence of outcomes and every map `f`, `1 − U(M)/M ≤ 1 − U^f(M)/M`, where `U^f` counts the
distinct values of the images. `ProbabilityTheory.Occupancy.distinctCountUpto_comp_sub_le`: run by
run, for `a ≤ b`, `U^f(b) − U^f(a) ≤ U(b) − U(a)`.

## Modeling decisions

* **Observables on one probability space.** The abstract results take a family `X N` of real
  observables on a probability space, square-integrable, with the variance budget
  `Var(X N) ≤ E[X N]`; the floor and `liminf` results also take `X N` monotone in `N` along
  every path, the `limsup` result does not.
* **Independent draws, not necessarily identical.** The sampling model is the infinite product
  `MeasureTheory.Measure.infinitePi μ` over a countable measurable space, draw `i` with its own
  law `μ i`; `prefixSample` reads the first `N` draws and `distinctCountUpto` counts their
  distinct values, as a real number.
* **The mean growth is an input.** The rate `E[X N] ≥ c·N^β` (for every `N ≥ 1`, or for
  infinitely many `N` in `ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log`) is a hypothesis,
  with `c > 0` and `β > 0`.

## Scope

Of the growth only lower bounds are proved: an almost-sure eventual floor, and `β` below the
`liminf` (or, under the frequent hypothesis, the `limsup`) of `log X N / log N`. No upper bound on
the exponent, no rate for the random index beyond which the floor holds, and no limit are claimed.
The `liminf` and `limsup` readings need the ceiling `0 ≤ X N ≤ N`. The growth of the expected
distinct count is not computed here; it must be supplied.

## Implementation notes

### The junk-value trap in the `liminf` reading

`Filter.liminf` of a real sequence is a `sSup`, so it takes a junk value on a
sequence that is unbounded above. The floor statement
`ae_eventually_polynomial_floor` is therefore the honest form of the result and
carries no side condition; the `liminf` reading `ae_le_liminf_log_div_log`
additionally requires a ceiling `X N ≤ N`, which is exactly what a *count* of
`N` draws satisfies, and which is what makes the `liminf` a real number rather
than the `sSup` of an unbounded set.

### The occupancy instance

The second half of the file applies the abstract theorem to a sampling model:
infinitely many independent draws from a countable set, draw `i`
having its own law `μ i`, on the product space `ℕ → T` carried by
`MeasureTheory.Measure.infinitePi`. The prefix map onto the first `N`
coordinates is measure-preserving onto the finite product measure
(`measurePreserving_prefixSample`), which transports the whole occupancy layer
— in particular its variance bound `Var ≤ E` — from `Fin N → T` to a single
space on which all indices `N` live at once. The payoff,
`ae_le_liminf_log_distinctCountUpto_div_log`, is the almost-sure exponent of
the distinct count.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

almost sure convergence, Borel-Cantelli lemma, Chebyshev inequality, occupancy
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped ENNReal Topology

namespace ProbabilityTheory.Occupancy

/-! ### Chebyshev's lower tail under a variance budget -/

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Chebyshev, lower tail, under a variance budget.** A square-integrable observable with positive
mean `E` and variance at most `E` falls to `E/2` or lower with probability at most `4/E`. -/
theorem measure_le_half_integral_le {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hvar : ProbabilityTheory.variance X P ≤ ∫ ω, X ω ∂P)
    (hpos : 0 < ∫ ω, X ω ∂P) :
    P {ω | X ω ≤ (∫ ω, X ω ∂P) / 2} ≤ ENNReal.ofReal (4 / ∫ ω, X ω ∂P) := by
  have hc : (0 : ℝ) < (∫ ω, X ω ∂P) / 2 := by linarith
  have hsub : {ω | X ω ≤ (∫ ω, X ω ∂P) / 2}
      ⊆ {ω | (∫ ω, X ω ∂P) / 2 ≤ |X ω - ∫ x, X x ∂P|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm]
    exact le_abs.2 (Or.inl (by linarith))
  refine (measure_mono hsub).trans
    ((ProbabilityTheory.meas_ge_le_variance_div_sq hX hc).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith [ProbabilityTheory.variance_nonneg X P]

/-- **Borel–Cantelli against the variance budget.** Let square-integrable observables each have a
positive mean `E` and variance at most `E`. If their Chebyshev costs `4/E` are summable, then almost
surely the sequence eventually stays strictly above half its mean. -/
theorem ae_eventually_half_integral_lt {Y : ℕ → Ω → ℝ}
    (hmem : ∀ k, MemLp (Y k) 2 P)
    (hvar : ∀ k, ProbabilityTheory.variance (Y k) P ≤ ∫ ω, Y k ω ∂P)
    (hpos : ∀ k, 0 < ∫ ω, Y k ω ∂P)
    (hsum : ∑' k, ENNReal.ofReal (4 / ∫ ω, Y k ω ∂P) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, (∫ ω, Y k ω ∂P) / 2 < Y k ω := by
  have hfin : (∑' k, P {ω | Y k ω ≤ (∫ ω, Y k ω ∂P) / 2}) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum
      (ENNReal.tsum_le_tsum fun k =>
        measure_le_half_integral_le (hmem k) (hvar k) (hpos k))
  filter_upwards [MeasureTheory.ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with k hk
  exact not_le.1 (by simpa using hk)

end Chebyshev

/-! ### The geometric grid -/

/-- A real power of `2` at a natural exponent, read the two ways the grid
argument needs it. -/
theorem rpow_two_pow (β : ℝ) (k : ℕ) : ((2 : ℝ) ^ k) ^ β = ((2 : ℝ) ^ β) ^ k := by
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ β) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm]

/-- **The Chebyshev costs are summable along the doubling grid.** If `c > 0`, `β > 0` and
`m k ≥ c·2^{kβ}` for every `k`, then `∑ 4/(m k)` is finite. -/
theorem tsum_ofReal_div_ne_top {m : ℕ → ℝ} {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hm : ∀ k, c * ((2 : ℝ) ^ k) ^ β ≤ m k) :
    ∑' k, ENNReal.ofReal (4 / m k) ≠ ⊤ := by
  have h2 : (1 : ℝ) < (2 : ℝ) ^ β := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_left_iff (by norm_num) |>.2 hβ
  set r : ℝ := ((2 : ℝ) ^ β)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hprod : r * (2 : ℝ) ^ β = 1 := by
    rw [hr]
    field_simp
  have hr1 : r < 1 := by nlinarith [mul_lt_mul_of_pos_left h2 hr0]
  have hsummable : Summable fun k : ℕ => 4 / c * r ^ k :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have hterm : ∀ k : ℕ, 4 / m k ≤ 4 / c * r ^ k := by
    intro k
    have hB : (0 : ℝ) < ((2 : ℝ) ^ β) ^ k := by positivity
    have hmk : c * ((2 : ℝ) ^ β) ^ k ≤ m k := by
      have := hm k
      rwa [rpow_two_pow β k] at this
    have hcB : (0 : ℝ) < c * ((2 : ℝ) ^ β) ^ k := by positivity
    have heq : 4 / c * r ^ k = 4 / (c * ((2 : ℝ) ^ β) ^ k) := by
      rw [hr, inv_pow, ← div_eq_mul_inv, div_div]
    rw [heq]
    gcongr
  refine ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hterm k))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
  exact ENNReal.ofReal_ne_top

/-- **Monotone interpolation off the grid.** If a monotone `f` has `f (2^k) ≥ a·2^{kβ}` for all
large `k`, with `a > 0` and `β > 0`, then `f N ≥ (a/2^β)·N^β` for all large `N`: the single factor
`2^β` is the cost of rounding down. -/
theorem eventually_le_of_grid {f : ℕ → ℝ} (hmono : Monotone f) {a β : ℝ}
    (ha : 0 < a) (hβ : 0 < β)
    (h : ∀ᶠ k : ℕ in atTop, a * ((2 : ℝ) ^ k) ^ β ≤ f (2 ^ k)) :
    ∀ᶠ N : ℕ in atTop, a / (2 : ℝ) ^ β * (N : ℝ) ^ β ≤ f N := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨2 ^ k₀, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (pow_pos (by norm_num) k₀) hN
  have hkk₀ : k₀ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have hle : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hcast : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast hlt
  rw [pow_succ] at hcast
  have hNhalf : (N : ℝ) / 2 ≤ (2 : ℝ) ^ Nat.log 2 N := by linarith
  calc a / (2 : ℝ) ^ β * (N : ℝ) ^ β = a * ((N : ℝ) / 2) ^ β := by
        rw [Real.div_rpow (by positivity) (by norm_num)]; ring
    _ ≤ a * ((2 : ℝ) ^ Nat.log 2 N) ^ β :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hNhalf hβ.le) ha.le
    _ ≤ f (2 ^ Nat.log 2 N) := hk₀ _ hkk₀
    _ ≤ f N := hmono hle

/-! ### From a polynomial floor to the exponent -/

/-- For `N ≥ 2`, a count of `N` items has log-ratio at most one — the ceiling that keeps the
`liminf` below out of its junk range. -/
theorem log_div_log_le_one {x : ℝ} {N : ℕ} (hN : 2 ≤ N) (hx0 : 0 ≤ x)
    (hx : x ≤ (N : ℝ)) : Real.log x / Real.log N ≤ 1 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN
  have hL : 0 < Real.log N := Real.log_pos hN1
  rw [div_le_one hL]
  rcases eq_or_lt_of_le hx0 with h | h
  · rw [← h, Real.log_zero]; exact hL.le
  · exact Real.log_le_log h hx

/-- **A polynomial floor forces the exponent.** If `f N ≥ a·N^β` eventually with `a > 0`, and the
ratio `log (f N) / log N` is cobounded, then it has `liminf` at least `β`. -/
theorem le_liminf_log_div_log {f : ℕ → ℝ} {a β : ℝ} (ha : 0 < a)
    (hlow : ∀ᶠ N : ℕ in atTop, a * (N : ℝ) ^ β ≤ f N)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop fun N : ℕ => Real.log (f N) / Real.log N) :
    β ≤ liminf (fun N : ℕ => Real.log (f N) / Real.log N) atTop := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ᶠ N : ℕ in atTop, β - ε ≤ Real.log (f N) / Real.log N := by
    filter_upwards [hlow, hlogN.eventually_ge_atTop (|Real.log a| / ε),
      eventually_ge_atTop 2] with N hN hlogge hN2
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
    have hL : 0 < Real.log N := Real.log_pos hN1
    have hNβ : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
    have hlogf : Real.log a + β * Real.log N ≤ Real.log (f N) := by
      have hstep : Real.log (a * (N : ℝ) ^ β) ≤ Real.log (f N) :=
        Real.log_le_log (by positivity) hN
      rwa [Real.log_mul ha.ne' hNβ.ne', Real.log_rpow (by linarith)] at hstep
    have habs : |Real.log a| ≤ ε * Real.log N := by
      rw [div_le_iff₀ hε] at hlogge
      linarith
    have hloga : -(ε * Real.log N) ≤ Real.log a := by
      have := (abs_le.1 habs).1
      linarith
    rw [le_div_iff₀ hL]
    nlinarith
  have := Filter.le_liminf_of_le hcob key
  linarith

/-! ### The two abstract payoffs -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The almost-sure polynomial floor.** A monotone family of square-integrable observables with a
variance budget `Var ≤ E` and a mean growing at least like `c·N^β`, where `c > 0` and `β > 0`,
almost surely stays, eventually, above `(c / 2^{β+1})·N^β`.

No ceiling is needed here: this is the junk-free form of the conclusion. -/
theorem ae_eventually_polynomial_floor {X : ℕ → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun N => X N ω)
    (hmem : ∀ N, MemLp (X N) 2 P)
    (hvar : ∀ N, ProbabilityTheory.variance (X N) P ≤ ∫ ω, X N ω ∂P)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hgrow : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ β ≤ ∫ ω, X N ω ∂P) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      c / 2 / (2 : ℝ) ^ β * (N : ℝ) ^ β ≤ X N ω := by
  have hgrid : ∀ k : ℕ, c * ((2 : ℝ) ^ k) ^ β ≤ ∫ ω, X (2 ^ k) ω ∂P := by
    intro k
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have := hgrow (2 ^ k) h1
    rwa [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by push_cast; ring] at this
  have hpos : ∀ k : ℕ, 0 < ∫ ω, X (2 ^ k) ω ∂P := by
    intro k
    exact lt_of_lt_of_le (by positivity) (hgrid k)
  have hsum := tsum_ofReal_div_ne_top (m := fun k => ∫ ω, X (2 ^ k) ω ∂P) hc hβ hgrid
  have hBC := ae_eventually_half_integral_lt (Y := fun k => X (2 ^ k))
    (fun k => hmem _) (fun k => hvar _) hpos hsum
  filter_upwards [hBC] with ω hω
  refine eventually_le_of_grid (f := fun N => X N ω) (hmono ω) (by positivity) hβ ?_
  filter_upwards [hω] with k hk
  calc c / 2 * ((2 : ℝ) ^ k) ^ β = c * ((2 : ℝ) ^ k) ^ β / 2 := by ring
    _ ≤ (∫ ω, X (2 ^ k) ω ∂P) / 2 := by linarith [hgrid k]
    _ ≤ X (2 ^ k) ω := hk.le

/-- **The almost-sure exponent.** Let `X N` be square-integrable observables, nondecreasing in `N`
on every path, with `0 ≤ X N ≤ N`, variance at most `E[X N]`, and `E[X N] ≥ c·N^β` for `N ≥ 1`,
where `c > 0` and `β > 0`. Then almost every path has log-ratio `liminf` at least `β`. -/
theorem ae_le_liminf_log_div_log {X : ℕ → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun N => X N ω)
    (hmem : ∀ N, MemLp (X N) 2 P)
    (hvar : ∀ N, ProbabilityTheory.variance (X N) P ≤ ∫ ω, X N ω ∂P)
    (hnn : ∀ N ω, 0 ≤ X N ω) (hceil : ∀ N ω, X N ω ≤ (N : ℝ))
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hgrow : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ β ≤ ∫ ω, X N ω ∂P) :
    ∀ᵐ ω ∂P, β ≤ liminf (fun N => Real.log (X N ω) / Real.log N) atTop := by
  filter_upwards [ae_eventually_polynomial_floor hmono hmem hvar hc hβ hgrow] with ω hω
  refine le_liminf_log_div_log (a := c / 2 / (2 : ℝ) ^ β) (by positivity) hω ?_
  exact isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
    (by filter_upwards [eventually_ge_atTop 2] with N hN using
      log_div_log_le_one hN (hnn N ω) (hceil N ω))

end Abstract

/-! ### The infinite sampling model -/

section Sampling

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
variable (μ : ℕ → Measure T) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The prefix map**: the first `N` draws of an infinite sample. -/
def prefixSample (N : ℕ) (ω : ℕ → T) : Fin N → T := fun i => ω i

variable {μ}

omit [MeasurableSingletonClass T] [Countable T] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The prefix map is measurable. -/
theorem measurable_prefixSample (N : ℕ) : Measurable (prefixSample (T := T) N) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable (μ)

omit [MeasurableSingletonClass T] [Countable T] in
/-- **The prefix map is measure-preserving.** The law of the first `N` draws
under the infinite product measure is the finite product measure. -/
theorem measurePreserving_prefixSample (N : ℕ) :
    MeasurePreserving (prefixSample (T := T) N) (Measure.infinitePi μ)
      (Measure.pi fun i : Fin N => μ i) := by
  classical
  refine ⟨measurable_prefixSample N, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hpre : prefixSample (T := T) N ⁻¹' (Set.univ.pi s)
      = Set.pi (↑(Finset.range N))
          (fun j => if h : j < N then s ⟨j, h⟩ else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, prefixSample,
      Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h j hj
      rw [dif_pos hj]
      exact h ⟨j, hj⟩
    · intro h i
      have hi := h i i.isLt
      rw [dif_pos i.isLt] at hi
      simpa using hi
  have hmeas : ∀ j ∈ Finset.range N,
      MeasurableSet (if h : j < N then s ⟨j, h⟩ else Set.univ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [dif_pos hj]
    exact hs _
  have hval := Measure.infinitePi_pi (μ := μ) (s := Finset.range N)
    (t := fun j => if h : j < N then s ⟨j, h⟩ else Set.univ) hmeas
  calc Measure.map (prefixSample (T := T) N) (Measure.infinitePi μ) (Set.univ.pi s)
      = Measure.infinitePi μ (Set.pi (↑(Finset.range N))
          (fun j => if h : j < N then s ⟨j, h⟩ else Set.univ)) := by
        rw [Measure.map_apply (measurable_prefixSample N) (MeasurableSet.univ_pi hs), hpre]
    _ = ∏ j ∈ Finset.range N, μ j (if h : j < N then s ⟨j, h⟩ else Set.univ) := hval
    _ = ∏ i : Fin N, μ i (s i) := by
        rw [← Fin.prod_univ_eq_prod_range
          (fun j => μ j (if h : j < N then s ⟨j, h⟩ else Set.univ)) N]
        exact Finset.prod_congr rfl fun i _ => by rw [dif_pos i.isLt]

/-- **The distinct count of the first `N` draws**, as an observable on the
infinite sample space. -/
noncomputable def distinctCountUpto (N : ℕ) (ω : ℕ → T) : ℝ :=
  ((Occupancy.distinctCount (prefixSample N ω) : ℕ) : ℝ)

variable {μ}

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- The distinct count of a prefix is nonnegative. -/
theorem distinctCountUpto_nonneg (N : ℕ) (ω : ℕ → T) : 0 ≤ distinctCountUpto N ω :=
  Nat.cast_nonneg _

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- The distinct count of the first `N` draws never exceeds `N`. -/
theorem distinctCountUpto_le (N : ℕ) (ω : ℕ → T) : distinctCountUpto N ω ≤ (N : ℝ) := by
  change ((Occupancy.distinctCount (prefixSample N ω) : ℕ) : ℝ) ≤ (N : ℝ)
  exact_mod_cast Occupancy.distinctCount_le (prefixSample N ω)

omit [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
/-- **The distinct count grows with the sample.** -/
theorem monotone_distinctCountUpto (ω : ℕ → T) :
    Monotone fun N => distinctCountUpto N ω := by
  intro N M hNM
  have hsub : Set.range (prefixSample N ω) ⊆ Set.range (prefixSample M ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, lt_of_lt_of_le i.isLt hNM⟩, rfl⟩
  change ((Occupancy.distinctCount (prefixSample N ω) : ℕ) : ℝ)
      ≤ ((Occupancy.distinctCount (prefixSample M ω) : ℕ) : ℝ)
  exact Nat.cast_le.2 (Set.ncard_le_ncard hsub (Set.finite_range _))

/-- The distinct count of a prefix is measurable. -/
theorem measurable_distinctCountUpto (N : ℕ) :
    Measurable (distinctCountUpto (T := T) N) :=
  Occupancy.measurable_distinctCount.comp (measurable_prefixSample N)

variable (μ)

/-- The mean of the prefix distinct count is the occupancy mean of the first
`N` laws. -/
theorem integral_distinctCountUpto (N : ℕ) :
    ∫ ω, distinctCountUpto N ω ∂(Measure.infinitePi μ)
      = ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i) := by
  have hmp := measurePreserving_prefixSample μ N
  have h := integral_map (φ := prefixSample (T := T) N) (μ := Measure.infinitePi μ)
    (f := fun x : Fin N → T => ((Occupancy.distinctCount x : ℕ) : ℝ))
    (measurable_prefixSample N).aemeasurable
    (by rw [hmp.map_eq]; exact Occupancy.measurable_distinctCount.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- **The variance budget, transported.** The prefix distinct count on the
infinite sample space inherits `Var ≤ E` from the occupancy layer. -/
theorem variance_distinctCountUpto_le (N : ℕ) :
    ProbabilityTheory.variance (distinctCountUpto (T := T) N) (Measure.infinitePi μ)
      ≤ ∫ ω, distinctCountUpto N ω ∂(Measure.infinitePi μ) := by
  have hvar := (measurePreserving_prefixSample μ N).variance_fun_comp
    (f := fun x : Fin N → T => ((Occupancy.distinctCount x : ℕ) : ℝ))
    Occupancy.measurable_distinctCount.aemeasurable
  have hvar' : ProbabilityTheory.variance (distinctCountUpto (T := T) N)
      (Measure.infinitePi μ)
      = ProbabilityTheory.variance
          (fun x : Fin N → T => ((Occupancy.distinctCount x : ℕ) : ℝ))
          (Measure.pi fun i : Fin N => μ i) := hvar
  rw [hvar', integral_distinctCountUpto μ N]
  exact Occupancy.variance_distinctCount_le _

/-- The prefix distinct count is square-integrable: it is bounded by `N`. -/
theorem memLp_distinctCountUpto (N : ℕ) :
    MemLp (distinctCountUpto (T := T) N) 2 (Measure.infinitePi μ) :=
  (memLp_top_of_bound (measurable_distinctCountUpto N).aestronglyMeasurable (N : ℝ)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (distinctCountUpto_nonneg N ω)]
      exact distinctCountUpto_le N ω)).mono_exponent le_top

/-- **The almost-sure discovery floor.** If the expected number of distinct values among `N`
independent draws grows at least like `c·N^β`, then almost every infinite sample eventually has at
least `(c/2^{β+1})·N^β` distinct values among its first `N` draws. Here `c > 0` and `β > 0`. -/
theorem ae_eventually_distinctCountUpto_floor {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hgrow : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ β
      ≤ ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N : ℕ in atTop,
      c / 2 / (2 : ℝ) ^ β * (N : ℝ) ^ β ≤ distinctCountUpto N ω :=
  ae_eventually_polynomial_floor (X := fun N => distinctCountUpto (T := T) N)
    monotone_distinctCountUpto (fun N => memLp_distinctCountUpto μ N)
    (fun N => variance_distinctCountUpto_le μ N) hc hβ
    (fun N hN => by rw [integral_distinctCountUpto μ N]; exact hgrow N hN)

/-- **The almost-sure discovery exponent.** If the expected number of distinct values among `N`
independent draws is at least `c·N^β` for every `N ≥ 1`, with `c > 0` and `β > 0`, then almost every
infinite sample has

    `β ≤ liminf log (#distinct among first N draws) / log N`. -/
theorem ae_le_liminf_log_distinctCountUpto_div_log {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hgrow : ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ β
      ≤ ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      β ≤ liminf (fun N => Real.log (distinctCountUpto N ω) / Real.log N) atTop :=
  ae_le_liminf_log_div_log (X := fun N => distinctCountUpto (T := T) N)
    monotone_distinctCountUpto (fun N => memLp_distinctCountUpto μ N)
    (fun N => variance_distinctCountUpto_le μ N) distinctCountUpto_nonneg
    distinctCountUpto_le hc hβ
    (fun N hN => by rw [integral_distinctCountUpto μ N]; exact hgrow N hN)

end Sampling

/-! ### A lower integral against a finite product of one law -/

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A lower integral against a finite product of copies of one law on a countable space** is
the sum over tuples weighted by the product of the pointwise masses. -/
theorem lintegral_pi_eq_tsum (ν : Measure T) [IsProbabilityMeasure ν] (N : ℕ)
    (F : (Fin N → T) → ℝ≥0∞) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : Fin N => ν) = ∑' x : Fin N → T, (∏ i, ν {x i}) * F x := by
  rw [lintegral_countable' F]
  exact tsum_congr fun x => by rw [mul_comm, ← Set.univ_pi_singleton x, Measure.pi_pi]

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The expected distinct count of the first `N` coordinates of the infinite product is the
expected distinct count of a batch of `N` draws. -/
theorem lintegral_prefixSample_distinctCount {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] (N : ℕ) : (∫⁻ (ω : ℕ → T),
    (↑(ProbabilityTheory.Occupancy.distinctCount
    (ProbabilityTheory.Occupancy.prefixSample N ω)) : ENNReal)
    ∂MeasureTheory.Measure.infinitePi fun _ ↦ P) = ∫⁻ (x : Fin N → T),
    (↑(ProbabilityTheory.Occupancy.distinctCount x) : ENNReal)
    ∂MeasureTheory.Measure.pi fun _ ↦ P := by
  have hnat : Measurable fun x : Fin N → T => Occupancy.distinctCount x := by
    refine measurable_to_countable' fun k => ?_
    have h : (fun x : Fin N → T => Occupancy.distinctCount x) ⁻¹' {k}
        = (fun x : Fin N → T => (Occupancy.distinctCount x : ℝ)) ⁻¹' {(k : ℝ)} := by
      ext x
      simp [Nat.cast_inj]
    rw [h]
    exact Occupancy.measurable_distinctCount (measurableSet_singleton _)
  exact (ProbabilityTheory.Occupancy.measurePreserving_prefixSample (fun _ : ℕ => P)
      N).lintegral_comp
    (f := fun x : Fin N → T => (Occupancy.distinctCount x : ℝ≥0∞))
    (Measurable.fun_comp (fun ⦃_⦄ _ => trivial) hnat)

open Topology in
/-- **The almost-sure frequent floor.** A family of observables in `[0, N]` with variance budget
`Var ≤ E`, whose mean is at least `c·N^β` for infinitely many `N`, almost surely has upper log-ratio
exponent at least `β`, for square-integrable observables under a probability measure and `c > 0`,
`β > 0`. Chebyshev and Borel–Cantelli run along a subsequence of those horizons chosen to outgrow
the doubling grid. -/
theorem ae_le_limsup_log_div_log {Ω : Type u_1} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmem : ∀ (N : ℕ), MeasureTheory.MemLp (X N) (2 : ENNReal) P)
    (hvar : ∀ (N : ℕ), ProbabilityTheory.variance (X N) P ≤ ∫ (ω : Ω), X N ω ∂P)
    (hnn : ∀ (N : ℕ) (ω : Ω), (0 : ℝ) ≤ X N ω) (hceil : ∀ (N : ℕ) (ω : Ω), X N ω ≤ (↑N : ℝ))
    {c β : ℝ} (hc : (0 : ℝ) < c) (hβ : (0 : ℝ) < β)
    (hfreq : ∃ᶠ (N : ℕ) in Filter.atTop, c * (↑N : ℝ) ^ β ≤ ∫ (ω : Ω), X N ω ∂P) : ∀ᵐ (ω : Ω) ∂P, β
    ≤ Filter.limsup (fun N ↦ Real.log (X N ω) / Real.log (↑N : ℝ)) Filter.atTop := by
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun k N => 2 ^ k ≤ N ∧ c * (N : ℝ) ^ β ≤ ∫ ω, X N ω ∂P)
    fun k => (hfreq.and_eventually (eventually_ge_atTop (2 ^ k))).mono fun N h => ⟨h.2, h.1⟩
  have hgrid : ∀ k : ℕ, c * ((2 : ℝ) ^ k) ^ β ≤ ∫ ω, X (φ k) ω ∂P := by
    intro k
    refine le_trans ?_ (hφP k).2
    have h2 : ((2 : ℝ) ^ k) ≤ (φ k : ℝ) := by exact_mod_cast (hφP k).1
    gcongr
  have hpos : ∀ k : ℕ, 0 < ∫ ω, X (φ k) ω ∂P := fun k =>
    lt_of_lt_of_le (by positivity) (hgrid k)
  have hsum := ProbabilityTheory.Occupancy.tsum_ofReal_div_ne_top
    (m := fun k => ∫ ω, X (φ k) ω ∂P) hc hβ hgrid
  have hBC := ProbabilityTheory.Occupancy.ae_eventually_half_integral_lt (P := P)
    (Y := fun k => X (φ k)) (fun k => hmem _) (fun k => hvar _) hpos hsum
  filter_upwards [hBC] with ω hω
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hlogN : Tendsto (fun k => Real.log (φ k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hφt)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => Real.log (X N ω) / Real.log N) :=
    isBoundedUnder_of_eventually_le (a := 1)
      (by filter_upwards [eventually_ge_atTop 2] with N hN using
        ProbabilityTheory.Occupancy.log_div_log_le_one hN (hnn N ω) (hceil N ω))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set a : ℝ := c / 2 with ha
  have ha0 : 0 < a := by positivity
  have key : ∀ᶠ k in atTop, β - ε ≤ Real.log (X (φ k) ω) / Real.log (φ k) := by
    filter_upwards [hω, hlogN.eventually_ge_atTop (|Real.log a| / ε),
      hφt.eventually (eventually_ge_atTop 2)] with k hk hlogge hk2
    have hN1 : (1 : ℝ) < (φ k : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hk2
    have hL : 0 < Real.log (φ k : ℝ) := Real.log_pos hN1
    have hNβ : (0 : ℝ) < (φ k : ℝ) ^ β := Real.rpow_pos_of_pos (by linarith) β
    have hfloor : a * (φ k : ℝ) ^ β ≤ X (φ k) ω := by
      have := (hφP k).2
      have hk' : (∫ ω, X (φ k) ω ∂P) / 2 < X (φ k) ω := hk
      rw [ha]
      nlinarith
    have hlogf : Real.log a + β * Real.log (φ k) ≤ Real.log (X (φ k) ω) := by
      have hstep : Real.log (a * (φ k : ℝ) ^ β) ≤ Real.log (X (φ k) ω) :=
        Real.log_le_log (by positivity) hfloor
      rwa [Real.log_mul ha0.ne' hNβ.ne', Real.log_rpow (by linarith)] at hstep
    have habs : |Real.log a| ≤ ε * Real.log (φ k) := by
      rw [div_le_iff₀ hε] at hlogge
      linarith
    have hloga : -(ε * Real.log (φ k)) ≤ Real.log a := by
      have := (abs_le.1 habs).1
      linarith
    rw [le_div_iff₀ hL]
    nlinarith
  have hfr : ∃ᶠ N in atTop, β - ε ≤ Real.log (X N ω) / Real.log N :=
    hφt.frequently key.frequently
  have := le_limsup_of_frequently_le hfr hbdd
  linarith

open Topology in
/-- One more draw adds at most one distinct item. -/
theorem distinctCountUpto_succ_le {T : Type*} (N : ℕ) (ω : ℕ → T) :
    ProbabilityTheory.Occupancy.distinctCountUpto (N + (1 : ℕ)) ω ≤
    ProbabilityTheory.Occupancy.distinctCountUpto N ω + (1 : ℝ) := by
  have hsub : Set.range (ProbabilityTheory.Occupancy.prefixSample (N + 1) ω) ⊆
      insert (ω N) (Set.range (ProbabilityTheory.Occupancy.prefixSample N ω)) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.val < N
    · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
    · have : i.val = N := by have := i.isLt; omega
      exact Or.inl (by simp [ProbabilityTheory.Occupancy.prefixSample, this])
  have h := (Set.ncard_le_ncard hsub ((Set.finite_range _).insert _)).trans
    (Set.ncard_insert_le _ _)
  change ((Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample (N + 1) ω) : ℕ) : ℝ) ≤
    ((Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℕ) : ℝ) + 1
  exact_mod_cast h

open Topology in
/-- Merging values never raises the distinct count of the first `N` draws of a sequence. -/
theorem distinctCountUpto_comp_le {T : Type*} {Y : Type*} (f : T → Y) (N : ℕ) (ω : ℕ → T) :
    ProbabilityTheory.Occupancy.distinctCountUpto N (f ∘ ω) ≤
    ProbabilityTheory.Occupancy.distinctCountUpto N ω := by
  unfold distinctCountUpto
  exact_mod_cast distinctCount_comp_le f (prefixSample N ω)

/-- **Run by run, a map only adds repeats**: among the first `M` outcomes, the fraction whose
image repeats an earlier image is at least the fraction that repeat an earlier outcome. -/
theorem one_sub_distinctCountUpto_div_le_comp {T : Type*} {Y : Type*} (f : T → Y) (M : ℕ)
    (ω : ℕ → T) : (1 : ℝ) - ProbabilityTheory.Occupancy.distinctCountUpto M ω / (↑M : ℝ) ≤ (1 : ℝ) -
    ProbabilityTheory.Occupancy.distinctCountUpto M (f ∘ ω) / (↑M : ℝ) := by
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  gcongr
  exact distinctCountUpto_comp_le f M ω

/-- **Run by run, a stretch of draws brings at most as many new images as new outcomes**: for
`a ≤ b`, `U^f(b) − U^f(a) ≤ U(b) − U(a)`. -/
theorem distinctCountUpto_comp_sub_le {T : Type*} {Y : Type*} (f : T → Y) {a b : ℕ} (hab : a ≤ b)
    (ω : ℕ → T) : ProbabilityTheory.Occupancy.distinctCountUpto b (f ∘ ω) -
    ProbabilityTheory.Occupancy.distinctCountUpto a (f ∘ ω) ≤
    ProbabilityTheory.Occupancy.distinctCountUpto b ω -
    ProbabilityTheory.Occupancy.distinctCountUpto a ω := by
  unfold distinctCountUpto distinctCount
  set S : ℕ → Set T := fun n ↦ Set.range (prefixSample n ω) with hS
  have himg : ∀ n, Set.range (prefixSample n (f ∘ ω)) = f '' S n := fun n ↦
    Set.range_comp f (prefixSample n ω)
  have hfin : ∀ n, (S n).Finite := fun n ↦ Set.finite_range _
  have hsub : S a ⊆ S b := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le hab⟩, rfl⟩
  have h1 : (f '' S b).ncard ≤ (f '' S a).ncard + (S b \ S a).ncard := by
    calc (f '' S b).ncard ≤ (f '' S a ∪ f '' (S b \ S a)).ncard := by
          refine Set.ncard_le_ncard ?_ (((hfin a).image f).union ((hfin b).sdiff.image f))
          rintro _ ⟨x, hx, rfl⟩
          by_cases h : x ∈ S a
          · exact Or.inl ⟨x, h, rfl⟩
          · exact Or.inr ⟨x, ⟨hx, h⟩, rfl⟩
      _ ≤ (f '' S a).ncard + (f '' (S b \ S a)).ncard := Set.ncard_union_le _ _
      _ ≤ (f '' S a).ncard + (S b \ S a).ncard := by
          gcongr
          exact Set.ncard_image_le (hfin b).sdiff
  have h2 : (S b \ S a).ncard + (S a).ncard = (S b).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hsub (hfin b)
  rw [himg, himg]
  have h1' : ((f '' S b).ncard : ℝ) ≤ (f '' S a).ncard + (S b \ S a).ncard := by
    exact_mod_cast h1
  have h2' : ((S b \ S a).ncard : ℝ) + (S a).ncard = (S b).ncard := by exact_mod_cast h2
  linarith

end ProbabilityTheory.Occupancy
