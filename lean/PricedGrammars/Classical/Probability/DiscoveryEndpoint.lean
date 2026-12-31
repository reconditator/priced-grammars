/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.Classical.Probability.Occupancy
import Mathlib.Algebra.Order.Star.Real

/-!
# The almost-sure endpoints of discovery

`PricedGrammars.Classical.Probability.AlmostSureExponent` proves the almost-sure floor: a variance
bound plus a polynomial mean growth forces an almost-sure floor on the exponent. This file joins it
to the expected number of distinct values among independent draws, and, when the grid means of the
mean sizes are summable, bounds almost surely the total size of the first `N` draws of independent
random values carrying a nonnegative size.

## Main definitions

* `nodes` — the total size `∑_{i<N} size (ω i)` of the first `N` draws of a sequence `ω`.

## Main results

* `lintegral_distinctCount_eq_ofReal` — the two integrals of the distinct count agree.
* `eventually_le_of_grid_upper` — interpolation from a geometric grid to every horizon.
* `ae_eventually_nodes_le` — **the size endpoint**: an almost-sure eventual polynomial bound on the
  total size, when the grid means are summable.
* `ProbabilityTheory.Occupancy.one_le_integral_distinctCount` — the mean distinct count of `N ≥ 1`
  independent draws is at least one.
* `Nat.exists_mem_mul_le_and_le_mul_of_gaps` — a set of naturals with bounded gaps has, for `r > 0`
  and a level `L ≥ r (n₀ + K)`, `K` a bound of the gaps, a member `n ≥ n₀` whose multiple `r n` lies
  just below `L`.
* `ProbabilityTheory.Occupancy.le_log_div_log_of_grid` — a nondecreasing function at least
  `e^{c n}/2` at the horizons `e^{r n}`, `r > 0`, along a set with bounded gaps has, eventually in
  the horizon, logarithmic exponent at least every `β ≥ 0` with `β r < c`.
* `ProbabilityTheory.Occupancy.distinctCountUpto_le_nodes_add_one` — when at most one value has size
  zero,
  the distinct count of a run is at most its total size plus one.

## Modeling decisions

* **The join.** The expected distinct count is a lower integral in the extended reals, the
  almost-sure floor is stated with a Bochner integral. The distinct count of `N` draws is
  bounded by `N`, so the two are the same number: `lintegral_distinctCount_eq_ofReal`.
* **The size endpoint.** `ae_eventually_nodes_le`: if the grid means `(Σ_{i<2^{k+1}} E[size]) /
  2^{(k+1)γ}` have a finite sum over `k` (the hypothesis `hsum`), almost every sequence of draws
  eventually has its total size below the envelope `2^γ · N^γ`. The statement is an eventual
  inequality and not a bound on a `limsup` of logarithms: the logarithm of a count that can vanish
  takes a junk value, which the inequality does not read.

## Scope

The size endpoint takes the summability `hsum` of the grid means as a hypothesis; nothing here
derives it. The exponent bound `le_log_div_log_of_grid` takes its grid estimate as a hypothesis.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

discovery, distinct count, almost-sure exponent, liminf, Markov inequality, total size
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal Topology

namespace ProbabilityTheory.Occupancy

/-! ### The distinct count in both integrals -/

section Bridge

variable {T : Type*} {n : ℕ} [Countable T] [MeasurableSpace T]
  [MeasurableSingletonClass T] (μ : Fin n → Measure T) [∀ i, IsProbabilityMeasure (μ i)]

/-- The distinct count is integrable: it never exceeds the sample size. The draws are independent,
each from a probability law. -/
theorem integrable_distinctCount :
    Integrable (fun ω : Fin n → T => ((Occupancy.distinctCount ω : ℕ) : ℝ))
      (Measure.pi μ) := by
  refine (memLp_top_of_bound Occupancy.measurable_distinctCount.aestronglyMeasurable
    (n : ℝ) (Filter.Eventually.of_forall fun ω => ?_)).integrable le_top
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Occupancy.distinctCount_le ω

/-- **The two integrals agree.** The lower integral of the distinct count equals the
`ENNReal.ofReal` of its Bochner integral, by boundedness by the sample size. Here the draws are
independent, each from a probability law. -/
theorem lintegral_distinctCount_eq_ofReal :
    ∫⁻ ω, (Occupancy.distinctCount ω : ℝ≥0∞) ∂(Measure.pi μ)
      = ENNReal.ofReal (∫ ω, ((Occupancy.distinctCount ω : ℕ) : ℝ) ∂(Measure.pi μ)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_distinctCount μ)
    (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_natCast]

end Bridge

/-! ### The cost endpoint -/

section Nodes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Markov, in measure form.** Here `P` is a probability law, `X` is integrable and nonnegative,
and `0 < a`. -/
theorem measure_le_ofReal_div {X : Ω → ℝ} (hX : Integrable X P)
    (hnn : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ X ω} ≤ ENNReal.ofReal ((∫ ω, X ω ∂P) / a) := by
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hnn) hX a
  have hle : P.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂P) / a := by
    rw [le_div_iff₀ ha]
    linarith
  calc P {ω | a ≤ X ω}
      = ENNReal.ofReal (P.real {ω | a ≤ X ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hle

/-- **Summable Markov ratios give an eventual bound.** If the levels `a k` are so far above the
means that the Markov ratios are summable, then almost every path eventually sits below the levels.
This is first Borel–Cantelli on the exceedance events, with Markov supplying their mass. Here `P` is
a probability law, each `X k` is integrable and nonnegative, and each level `a k` is positive. -/
theorem ae_eventually_lt_of_summable {X : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    (hX : ∀ k, Integrable (X k) P) (hnn : ∀ k ω, 0 ≤ X k ω) (ha : ∀ k, 0 < a k)
    (hsum : (∑' k, ENNReal.ofReal ((∫ ω, X k ω ∂P) / a k)) ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, X k ω < a k := by
  have hmeas : ∀ k, P {ω | a k ≤ X k ω} ≤ ENNReal.ofReal ((∫ ω, X k ω ∂P) / a k) :=
    fun k => measure_le_ofReal_div (hX k) (hnn k) (ha k)
  have hfin : (∑' k, P {ω | a k ≤ X k ω}) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hmeas)
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with k hk
  exact not_le.1 hk

end Nodes

section NodeCount

variable {T : Type*} [MeasurableSpace T] {μ : ℕ → Measure T}
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **The total size of the first `N` draws**: the sum of `size` over the first `N` terms of
`ω`. -/
def nodes (size : T → ℝ) (N : ℕ) (ω : ℕ → T) : ℝ := ∑ i ∈ Finset.range N, size (ω i)

omit [MeasurableSpace T] in
/-- The total size is nonnegative when `size` is. -/
theorem nodes_nonneg {size : T → ℝ} (hs : ∀ t, 0 ≤ size t) (N : ℕ) (ω : ℕ → T) :
    0 ≤ nodes size N ω :=
  Finset.sum_nonneg fun i _ => hs (ω i)

omit [MeasurableSpace T] in
/-- The total size is monotone in the horizon when `size` is nonnegative, which is what lets
the grid bound be interpolated to every `N`. -/
theorem monotone_nodes {size : T → ℝ} (hs : ∀ t, 0 ≤ size t) (ω : ℕ → T) :
    Monotone fun N => nodes size N ω := by
  intro M N hMN
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hs (ω i)
  intro i hi
  exact Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hMN)

/-- **The mean total size is the sum of the mean sizes of the draws**, each draw `i` taken under its
own law `μ i`. Here each `μ i` is a probability law under which `size` is integrable, and the draws
are independent. -/
theorem integral_nodes {size : T → ℝ} (hmeas : Measurable size)
    (hint : ∀ i, Integrable size (μ i)) (N : ℕ) :
    ∫ ω, nodes size N ω ∂(Measure.infinitePi μ)
      = ∑ i ∈ Finset.range N, ∫ x, size x ∂(μ i) := by
  have hcoord : ∀ i : ℕ, ∫ ω, size (ω i) ∂(Measure.infinitePi μ) = ∫ x, size x ∂(μ i) := by
    intro i
    have hmp := measurePreserving_eval_infinitePi μ i
    have := integral_map (φ := fun ω : ℕ → T => ω i) (μ := Measure.infinitePi μ)
      (f := size) (measurable_pi_apply i).aemeasurable
      (by rw [hmp.map_eq]; exact hmeas.aestronglyMeasurable)
    rw [hmp.map_eq] at this
    exact this.symm
  have hintc : ∀ i : ℕ, Integrable (fun ω : ℕ → T => size (ω i)) (Measure.infinitePi μ) := by
    intro i
    have hmp := measurePreserving_eval_infinitePi μ i
    exact (hmp.integrable_comp hmeas.aestronglyMeasurable).2 (hint i)
  simp only [nodes]
  rw [integral_finsetSum _ fun i _ => hintc i]
  exact Finset.sum_congr rfl fun i _ => hcoord i

/-- The total size at a fixed horizon is integrable. Here the draws are independent and `size` is
integrable under each of their probability laws `μ i`. -/
theorem integrable_nodes {size : T → ℝ} (hmeas : Measurable size)
    (hint : ∀ i, Integrable size (μ i)) (N : ℕ) :
    Integrable (nodes size N) (Measure.infinitePi μ) := by
  have hintc : ∀ i : ℕ, Integrable (fun ω : ℕ → T => size (ω i)) (Measure.infinitePi μ) := by
    intro i
    have hmp := measurePreserving_eval_infinitePi μ i
    exact (hmp.integrable_comp hmeas.aestronglyMeasurable).2 (hint i)
  exact integrable_finsetSum _ fun i _ => hintc i

/-- **Monotone interpolation off the grid, upper direction.** A monotone sequence eventually at most
`a·n^β` along the doubling grid `n = 2^(k+1)`, with `a ≥ 0` and `β > 0`, is eventually at most
`a·2^β·N^β` at `N`, the factor `2^β` being the cost of rounding. -/
theorem eventually_le_of_grid_upper {f : ℕ → ℝ} (hmono : Monotone f) {a β : ℝ}
    (ha : 0 ≤ a) (hβ : 0 < β)
    (h : ∀ᶠ k : ℕ in atTop, f (2 ^ (k + 1)) ≤ a * ((2 : ℝ) ^ (k + 1)) ^ β) :
    ∀ᶠ N : ℕ in atTop, f N ≤ a * (2 : ℝ) ^ β * (N : ℝ) ^ β := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨2 ^ (k₀ + 1), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (pow_pos (by norm_num) (k₀ + 1)) hN
  have hkk₀ : k₀ + 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have hk₀le : k₀ ≤ Nat.log 2 N := by omega
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hle : f N ≤ f (2 ^ (Nat.log 2 N + 1)) := hmono hlt.le
  have hgrid := hk₀ _ hk₀le
  have hcast : ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ β = (2 : ℝ) ^ β * ((2 : ℝ) ^ Nat.log 2 N) ^ β := by
    rw [pow_succ, mul_comm ((2 : ℝ) ^ Nat.log 2 N) 2,
      Real.mul_rpow (by norm_num) (by positivity)]
  have hbase : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hNpos.ne'
  calc f N ≤ a * ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ β := le_trans hle hgrid
    _ = a * (2 : ℝ) ^ β * ((2 : ℝ) ^ Nat.log 2 N) ^ β := by rw [hcast]; ring
    _ ≤ a * (2 : ℝ) ^ β * (N : ℝ) ^ β := by
        have hnn : 0 ≤ a * (2 : ℝ) ^ β := by positivity
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hbase hβ.le) hnn

/-- **The size endpoint.** If the Markov ratios of the grid means along the doubling
grid are summable, almost every sequence of draws eventually keeps its total size below the
envelope `2^γ · N^γ`: the total size grows at most polynomially, with degree `γ`.

Stated as an eventual inequality rather than as a `limsup`: the logarithm of a count that can vanish
takes a junk value, and the inequality does not depend on it. Here the draws are independent, `size`
is nonnegative and integrable under each of their probability laws `μ i`, and `γ > 0`. -/
theorem ae_eventually_nodes_le {size : T → ℝ} (hs : ∀ t, 0 ≤ size t)
    (hmeas : Measurable size) (hint : ∀ i, Integrable size (μ i)) {γ : ℝ} (hγ : 0 < γ)
    (hsum : (∑' k : ℕ, ENNReal.ofReal
      ((∑ i ∈ Finset.range (2 ^ (k + 1)), ∫ x, size x ∂(μ i))
        / ((2 : ℝ) ^ (k + 1)) ^ γ)) ≠ ⊤) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N : ℕ in atTop,
      nodes size N ω ≤ (2 : ℝ) ^ γ * (N : ℝ) ^ γ := by
  have hlevel : ∀ k : ℕ, (0 : ℝ) < ((2 : ℝ) ^ (k + 1)) ^ γ := fun k => by positivity
  have hmeanrw : ∀ k : ℕ,
      ∫ ω, nodes size (2 ^ (k + 1)) ω ∂(Measure.infinitePi μ)
        = ∑ i ∈ Finset.range (2 ^ (k + 1)), ∫ x, size x ∂(μ i) :=
    fun k => integral_nodes hmeas hint _
  have hsum' : (∑' k : ℕ, ENNReal.ofReal
      ((∫ ω, nodes size (2 ^ (k + 1)) ω ∂(Measure.infinitePi μ))
        / ((2 : ℝ) ^ (k + 1)) ^ γ)) ≠ ⊤ := by
    have heq : (∑' k : ℕ, ENNReal.ofReal
        ((∫ ω, nodes size (2 ^ (k + 1)) ω ∂(Measure.infinitePi μ))
          / ((2 : ℝ) ^ (k + 1)) ^ γ))
        = ∑' k : ℕ, ENNReal.ofReal
          ((∑ i ∈ Finset.range (2 ^ (k + 1)), ∫ x, size x ∂(μ i))
            / ((2 : ℝ) ^ (k + 1)) ^ γ) :=
      tsum_congr fun k => by rw [hmeanrw k]
    rw [heq]
    exact hsum
  have hae := ae_eventually_lt_of_summable
    (X := fun k => nodes size (2 ^ (k + 1))) (a := fun k => ((2 : ℝ) ^ (k + 1)) ^ γ)
    (fun k => integrable_nodes hmeas hint _) (fun k ω => nodes_nonneg hs _ ω)
    hlevel hsum'
  filter_upwards [hae] with ω hω
  have hgrid : ∀ᶠ k : ℕ in atTop,
      nodes size (2 ^ (k + 1)) ω ≤ 1 * ((2 : ℝ) ^ (k + 1)) ^ γ := by
    filter_upwards [hω] with k hk
    rw [one_mul]
    exact hk.le
  have := eventually_le_of_grid_upper (f := fun N => nodes size N ω)
    (monotone_nodes hs ω) (a := 1) zero_le_one hγ hgrid
  filter_upwards [this] with N hN
  rw [one_mul] at hN
  exact hN

end NodeCount

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The batch mean is at least one: some value is always drawn. Here the `N ≥ 1` draws are
independent from one probability law. -/
theorem one_le_integral_distinctCount {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] {N : ℕ} (hN : (1 : ℕ) ≤ N) :
    (1 : ℝ) ≤ ∫ (ω : Fin N → T), (↑(ProbabilityTheory.Occupancy.distinctCount ω) : ℝ)
    ∂MeasureTheory.Measure.pi fun _ ↦ P := by
  have hpos : ∀ ω : Fin N → T, (1 : ℝ) ≤ (Occupancy.distinctCount ω : ℝ) := by
    intro ω
    have hne : (Set.range ω).Nonempty := Set.range_nonempty_iff_nonempty.2 ⟨⟨0, hN⟩⟩
    have : 0 < (Set.range ω).ncard := Set.ncard_pos (Set.finite_range ω) |>.2 hne
    exact_mod_cast this
  calc (1 : ℝ) = ∫ _ : Fin N → T, (1 : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by simp
    _ ≤ ∫ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ) ∂(Measure.pi fun _ : Fin N => P) :=
        integral_mono (integrable_const 1)
          (ProbabilityTheory.Occupancy.integrable_distinctCount _) hpos

/-- **A member of a set with bounded gaps just below `L / r`.** If a set `A` of naturals has an
element in `[n, n + K]` for every `n`, and `r > 0`, `L` are reals with `r (n₀ + K) ≤ L`, there
is `n ∈ A` with `n₀ ≤ n` and `r n ≤ L ≤ r (n + K + 1)`. -/
theorem _root_.Nat.exists_mem_mul_le_and_le_mul_of_gaps {A : Set ℕ} {K : ℕ}
    (hgaps : ∀ n : ℕ, ∃ a ∈ A, n ≤ a ∧ a ≤ n + K) {r L : ℝ} (hr : 0 < r) {n₀ : ℕ}
    (hL : r * ((n₀ : ℝ) + K) ≤ L) :
    ∃ n ∈ A, n₀ ≤ n ∧ r * n ≤ L ∧ L ≤ r * ((n : ℝ) + K + 1) := by
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌊L / r⌋₊ := ⟨_, rfl⟩
  have hmge : n₀ + K ≤ m := by
    rw [hmdef]; exact Nat.le_floor (by rw [le_div_iff₀ hr]; push_cast; linarith)
  obtain ⟨n, hnA, hn1, hn2⟩ := hgaps (m - K)
  have hnm : n ≤ m := by omega
  have hmle : (m : ℝ) ≤ L / r := by
    rw [hmdef]; exact Nat.floor_le (div_nonneg hL0 hr.le)
  refine ⟨n, hnA, by omega, ?_, ?_⟩
  · have h1 : (n : ℝ) ≤ L / r := le_trans (by exact_mod_cast hnm) hmle
    rw [le_div_iff₀ hr] at h1
    linarith
  · have h1 : L / r < (m : ℝ) + 1 := by
      rw [hmdef]; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hr] at h1
    have h3 : (m : ℝ) ≤ n + K := by exact_mod_cast (by omega : m ≤ n + K)
    have h4 := mul_le_mul_of_nonneg_right (show (m : ℝ) + 1 ≤ n + K + 1 by linarith) hr.le
    linarith

/-- **A geometric grid with bounded gaps carries an exponent to every horizon.** If a nondecreasing
function is at least `e^{c n}/2` at the horizons `e^{r n}`, `r > 0`, for all large `n` of a set with
bounded gaps, then for every `β ≥ 0` with `β r < c` its logarithmic exponent is at least `β` at all
sufficiently large `x`. -/
theorem le_log_div_log_of_grid {f : ℝ → ℝ}
    (hmono : ∀ x y : ℝ, 0 < x → x ≤ y → f x ≤ f y)
    {A : Set ℕ} {K : ℕ} (hgaps : ∀ n : ℕ, ∃ a ∈ A, n ≤ a ∧ a ≤ n + K) {c r : ℝ} (hr : 0 < r)
    {n₀ : ℕ}
    (hgrid : ∀ n : ℕ, n₀ ≤ n → n ∈ A →
      1 / 2 * Real.exp ((n : ℝ) * c) ≤ f (Real.exp (r * (n : ℝ))))
    {β : ℝ} (hβ : 0 ≤ β) (hβc : β * r < c) :
    ∀ᶠ x : ℝ in atTop, β ≤ Real.log (f x) / Real.log x := by
  have hgap : 0 < c - β * r := by linarith
  set a₀ : ℝ := (Real.log 2 + β * r * ((K : ℝ) + 1)) / (c - β * r) with ha₀def
  set M : ℕ := max n₀ ⌈a₀⌉₊ with hMdef
  refine eventually_atTop.2 ⟨max (Real.exp (r * ((K : ℝ) + (M : ℝ)))) 2, fun x hx => ?_⟩
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx : r * ((K : ℝ) + (M : ℝ)) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (r * ((K : ℝ) + (M : ℝ))))
      (le_trans (le_max_left _ _) hx)
    rwa [Real.log_exp] at this
  obtain ⟨a, haA, haM, hra, hlogub⟩ := Nat.exists_mem_mul_le_and_le_mul_of_gaps hgaps hr
    (n₀ := M) (L := Real.log x) (by rw [add_comm]; exact hlogx)
  have hxa : Real.exp (r * (a : ℝ)) ≤ x :=
    (Real.exp_le_exp.2 hra).trans_eq (Real.exp_log hx0)
  have hfx : 1 / 2 * Real.exp ((a : ℝ) * c) ≤ f x :=
    le_trans (hgrid a (le_trans (le_max_left _ _) haM) haA)
      (hmono _ _ (Real.exp_pos _) hxa)
  have hpos : 0 < 1 / 2 * Real.exp ((a : ℝ) * c) := by positivity
  have hlogf : -Real.log 2 + (a : ℝ) * c ≤ Real.log (f x) := by
    have := Real.log_le_log hpos hfx
    rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_div one_ne_zero
      (by norm_num), Real.log_one, zero_sub] at this
  have ha₀le : a₀ ≤ (a : ℝ) :=
    le_trans (Nat.le_ceil a₀) (by exact_mod_cast le_trans (le_max_right n₀ ⌈a₀⌉₊) haM)
  have hkey : Real.log 2 + β * r * ((K : ℝ) + 1) ≤ (a : ℝ) * (c - β * r) := by
    rw [ha₀def, div_le_iff₀ hgap] at ha₀le
    linarith
  rw [le_div_iff₀ hlogpos]
  nlinarith [mul_le_mul_of_nonneg_left hlogub hβ]

/-- **The distinct count is at most the total size plus one** when at most one value has size
zero: every other distinct value drawn is paid for by at least one unit of size. -/
theorem distinctCountUpto_le_nodes_add_one {T : Type*} {size : T → ℕ}
    (hz : ∀ (a b : T), size a = (0 : ℕ) → size b = (0 : ℕ) → a = b) (N : ℕ) (ω : ℕ → T) :
    ProbabilityTheory.Occupancy.distinctCountUpto N ω ≤
    ProbabilityTheory.Occupancy.nodes (fun t ↦ (↑(size t) : ℝ)) N ω + (1 : ℝ) := by
  classical
  have hrange : Set.range (ProbabilityTheory.Occupancy.prefixSample N ω)
      = ↑((Finset.range N).image ω) := by
    ext t
    simp only [Set.mem_range, ProbabilityTheory.Occupancy.prefixSample, Finset.coe_image,
      Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hcount : (Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℕ)
      ≤ ∑ i ∈ Finset.range N, size (ω i) + 1 := by
    rw [Occupancy.distinctCount, hrange, Set.ncard_coe_finset]
    set S := (Finset.range N).image ω
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun t => size t = 0)]
    have h0 : (S.filter fun t => size t = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb =>
        hz a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
    have h1 : (S.filter fun t => ¬size t = 0).card ≤ ∑ i ∈ Finset.range N, size (ω i) := by
      rw [Finset.filter_image]
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_eq_sum_ones]
      calc ∑ i ∈ (Finset.range N).filter (fun i => ¬size (ω i) = 0), 1
          ≤ ∑ i ∈ (Finset.range N).filter (fun i => ¬size (ω i) = 0), size (ω i) :=
            Finset.sum_le_sum fun i hi =>
              Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hi).2
        _ ≤ ∑ i ∈ Finset.range N, size (ω i) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hcast : ((Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N ω) : ℕ) : ℝ)
      ≤ ((∑ i ∈ Finset.range N, size (ω i) + 1 : ℕ) : ℝ) := by exact_mod_cast hcount
  simpa [ProbabilityTheory.Occupancy.distinctCountUpto, ProbabilityTheory.Occupancy.nodes] using
      hcast

end ProbabilityTheory.Occupancy
