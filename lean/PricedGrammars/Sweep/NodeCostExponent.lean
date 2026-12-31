/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.DiscoveryEndpoint
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.Sweep.StageClock
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.Probability.DiscoveryCeiling

/-!
# The node cost of a run: total nodes and nodes per distinct derivation

A run draws independent derivations, the `i`-th from its own law `μ i`. Two counts are read
off its first `N` draws: the distinct count `U(N)` and the total number of applying nodes
`X(N)`. This file shows that if `U(N) = N^{1-o(1)}` and the expected size of the `i`-th
law is `i^{o(1)}`, then `X(N) = N^{1+o(1)}` and `X(N)/U(N) = N^{o(1)}` almost surely.

## Main results

* `ae_eventually_nodes_le_rpow` — when the expected size of the `n`-th law is `n^{o(1)}`, almost
  surely the total node count is eventually at most `2^γ N^γ`, for each `γ > 1`.
* `tendsto_log_div_log_of_bounds` — the deterministic squeeze: a count `U` with
  `log U(n)/log n → 1`, a count `X ≥ U − 1` and the node ceiling give the two logarithmic limits.
  The floor `U ≤ X + 1` (at most one value of size zero) is
  `ProbabilityTheory.Occupancy.distinctCountUpto_le_nodes_add_one` of `DiscoveryEndpoint`.
* `ae_tendsto_log_nodes_of_subpoly` — the law-generic almost-sure statement.
* `ae_tendsto_log_nodeCount` — the same statement for complete derivations of a skeleton
  under the product law of a stage schedule.

## Modeling decisions

* The expected size of a draw is a Bochner integral in the law-generic part and the lower
  integral of the node count, assumed finite, in the skeleton part; the two agree
  (`integral_nodeCount_eq_toReal`).
* The limits are logarithmic ratios with Mathlib's junk value `Real.log 0 = 0`. The expected
  sizes may vanish; the node count and the distinct count are shown to be eventually positive
  on the almost-sure event, so no junk value enters the conclusions.
* The lower bound on the node count holds at every start.

## Scope

The distinct-count hypothesis (`log U(N)/log N → 1` almost surely) is taken as given: it is
what a stage schedule driven to exponent one supplies elsewhere, and nothing here re-derives
it. The upper bound is first Borel–Cantelli with Markov along the doubling grid
(`ProbabilityTheory.Occupancy.ae_eventually_nodes_le`); the rational exponents make the family of
almost-sure statements countable. The checkpoints of a stage schedule play no role: the
statement holds for any deterministic assignment of laws to indices.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PricedGrammars

namespace NodeCostExponent

/-! ### Subpolynomial means and their grid budget -/

/-! ### The almost-sure ceiling on the node count -/

section Ceiling

variable {T : Type*} [MeasurableSpace T] {μ : ℕ → Measure T} [∀ i, IsProbabilityMeasure (μ i)]

/-- **The node ceiling from subpolynomial means.** If the expected size of the `n`-th law is
`n^{o(1)}`, then for every `γ > 1` almost every run eventually has at most `2^γ N^γ` nodes in its
first `N` draws. Here the draws are independent, the `i`-th from a probability law `μ i`, and the
size is nonnegative and integrable under every `μ i`. -/
theorem ae_eventually_nodes_le_rpow {size : T → ℝ} (hs : ∀ t, 0 ≤ size t)
    (hmeas : Measurable size) (hint : ∀ i, Integrable size (μ i))
    (hsize : Tendsto (fun n : ℕ => Real.log (∫ x, size x ∂(μ n)) / Real.log n) atTop (𝓝 0))
    {γ : ℝ} (hγ : 1 < γ) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ᶠ N : ℕ in atTop,
      ProbabilityTheory.Occupancy.nodes size N ω ≤ (2 : ℝ) ^ γ * (N : ℝ) ^ γ := by
  have hm : ∀ i, 0 ≤ ∫ x, size x ∂(μ i) := fun i => integral_nonneg hs
  exact ProbabilityTheory.Occupancy.ae_eventually_nodes_le hs hmeas hint (by linarith)
    (ProbabilityTheory.Occupancy.tsum_ofReal_ne_top
      (fun k => div_nonneg (Finset.sum_nonneg fun i _ => hm i) (by positivity))
      (Real.summable_grid_div_rpow hm hsize hγ))

/-- **The node ceiling at every exponent above one, on one almost-sure event**: if the expected size
of the `n`-th law is `n^{o(1)}`, almost every run has, for every `γ > 1` at once, eventually at most
`2^γ N^γ` nodes in its first `N` draws. Here the draws are independent, the `i`-th from a
probability law `μ i`, and the size is nonnegative and integrable under every `μ i`. -/
theorem ae_forall_eventually_nodes_le_rpow {size : T → ℝ} (hs : ∀ t, 0 ≤ size t)
    (hmeas : Measurable size) (hint : ∀ i, Integrable size (μ i))
    (hsize : Tendsto (fun n : ℕ => Real.log (∫ x, size x ∂(μ n)) / Real.log n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ), ∀ γ : ℝ, 1 < γ → ∀ᶠ N : ℕ in atTop,
      ProbabilityTheory.Occupancy.nodes size N ω ≤ (2 : ℝ) ^ γ * (N : ℝ) ^ γ := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂(Measure.infinitePi μ), 1 < (q : ℝ) → ∀ᶠ N : ℕ in atTop,
      ProbabilityTheory.Occupancy.nodes size N ω ≤ (2 : ℝ) ^ (q : ℝ) * (N : ℝ) ^ (q : ℝ) := by
    intro q
    by_cases h : 1 < (q : ℝ)
    · filter_upwards [ae_eventually_nodes_le_rpow hs hmeas hint hsize h] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [ae_all_iff.2 hq] with ω hω
  intro γ hγ
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hγ
  filter_upwards [hω q hq1, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  refine le_trans hN (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact Real.rpow_le_rpow_of_exponent_le one_le_two hq2.le
  · exact Real.rpow_le_rpow_of_exponent_le hN1' hq2.le

end Ceiling

/-! ### The floor: distinct values cost at least one node each -/

/-! ### The deterministic squeeze -/

/-- **From a floor and a ceiling to the two logarithmic limits.** If a nonnegative count `U` has
`log U(n)/log n → 1`, a second count `X` never falls below `U - 1`, and `X` is eventually at most
`2^γ n^γ` for every `γ > 1`, then `log X(n)/log n → 1` and `log (X(n)/U(n))/log n → 0`. -/
theorem tendsto_log_div_log_of_bounds {U X : ℕ → ℝ} (hUnn : ∀ n, 0 ≤ U n)
    (hU : Tendsto (fun n : ℕ => Real.log (U n) / Real.log n) atTop (𝓝 1))
    (hlow : ∀ n, U n ≤ X n + 1)
    (hup : ∀ γ : ℝ, 1 < γ → ∀ᶠ n : ℕ in atTop, X n ≤ (2 : ℝ) ^ γ * (n : ℝ) ^ γ) :
    Tendsto (fun n : ℕ => Real.log (X n) / Real.log n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => Real.log (X n / U n) / Real.log n) atTop (𝓝 0) := by
  have hlogN : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : ∀ c : ℝ, Tendsto (fun n : ℕ => c / Real.log n) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop hlogN
  -- eventually `U n ≥ 2`, hence `X n ≥ U n / 2 > 0`
  have hbig : ∀ᶠ n : ℕ in atTop, 2 ≤ U n ∧ 0 < Real.log n := by
    filter_upwards [hU.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 4] with n hn hn4
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    have hlog : Real.log n / 2 < Real.log (U n) := by
      rw [lt_div_iff₀ hL] at hn
      linarith
    have hl4 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) h4
    have hl2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlt : Real.log 2 < Real.log (U n) := by linarith
    refine ⟨?_, hL⟩
    rcases (hUnn n).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero] at hlt
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · exact ((Real.log_lt_log_iff (by norm_num) hpos).1 hlt).le
  have hfloor : ∀ᶠ n : ℕ in atTop,
      Real.log (U n) / Real.log n - Real.log 2 / Real.log n
        ≤ Real.log (X n) / Real.log n ∧ 0 < X n ∧ 0 < U n := by
    filter_upwards [hbig] with n ⟨hU2, hL⟩
    have hX : U n / 2 ≤ X n := by linarith [hlow n]
    have hUpos : 0 < U n := by linarith
    have hlogX : Real.log (U n) - Real.log 2 ≤ Real.log (X n) := by
      rw [← Real.log_div hUpos.ne' (by norm_num)]
      exact Real.log_le_log (by linarith) hX
    refine ⟨?_, by linarith, hUpos⟩
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hlogX hL.le
  have hX1 : Tendsto (fun n : ℕ => Real.log (X n) / Real.log n) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have hg : Tendsto (fun n : ℕ => Real.log (U n) / Real.log n - Real.log 2 / Real.log n)
          atTop (𝓝 1) := by
        simpa using hU.sub (hc (Real.log 2))
      filter_upwards [hg.eventually (lt_mem_nhds ha), hfloor] with n hn hn'
      exact lt_of_lt_of_le hn hn'.1
    · set γ : ℝ := (1 + b) / 2 with hγdef
      have hγ1 : 1 < γ := by rw [hγdef]; linarith
      have hγb : γ < b := by rw [hγdef]; linarith
      have hh : Tendsto (fun n : ℕ => γ + γ * Real.log 2 / Real.log n) atTop (𝓝 γ) := by
        simpa using (tendsto_const_nhds (x := γ)).add (hc (γ * Real.log 2))
      filter_upwards [hh.eventually (gt_mem_nhds hγb), hup γ hγ1, hfloor, hbig]
        with n hn hXn hfl ⟨_, hL⟩
      refine lt_of_le_of_lt ?_ hn
      have hn0 : (0 : ℝ) < n := by
        rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).eq_or_lt with h | h
        · rw [← h, Real.log_zero] at hL
          exact absurd hL (lt_irrefl 0)
        · exact h
      have hlog : Real.log (X n) ≤ γ * Real.log 2 + γ * Real.log n := by
        have := Real.log_le_log hfl.2.1 hXn
        rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
          Real.log_rpow hn0] at this
      rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
      linarith
  refine ⟨hX1, ?_⟩
  have hdiff : Tendsto (fun n : ℕ => Real.log (X n) / Real.log n
      - Real.log (U n) / Real.log n) atTop (𝓝 0) := by
    simpa using hX1.sub hU
  refine hdiff.congr' ?_
  filter_upwards [hfloor] with n ⟨_, hX, hUp⟩
  rw [Real.log_div hX.ne' hUp.ne', sub_div]

/-! ### The law-generic almost-sure statement -/

section Generic

variable {T : Type*} [MeasurableSpace T] {μ : ℕ → Measure T} [∀ i, IsProbabilityMeasure (μ i)]

/-- **Total nodes and nodes per distinct value, law-generic.** Draw independently from probability
laws `μ i`, with a natural size on values that is integrable under every `μ i` and is zero at one
value at most. If the expected size of the `n`-th law is `n^{o(1)}` and the distinct count is
`N^{1-o(1)}` almost surely, then almost surely the total size of the first `N` draws is `N^{1+o(1)}`
and the size per distinct value is `N^{o(1)}`. -/
theorem ae_tendsto_log_nodes_of_subpoly {size : T → ℕ} (hmeas : Measurable size)
    (hz : ∀ a b, size a = 0 → size b = 0 → a = b)
    (hint : ∀ i, Integrable (fun x => (size x : ℝ)) (μ i))
    (hsize : Tendsto (fun n : ℕ => Real.log (∫ x, (size x : ℝ) ∂(μ n)) / Real.log n)
      atTop (𝓝 0))
    (hU : ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun n : ℕ =>
          Real.log (ProbabilityTheory.Occupancy.nodes (fun t => (size t : ℝ)) n ω) / Real.log n)
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
          Real.log (ProbabilityTheory.Occupancy.nodes (fun t => (size t : ℝ)) n ω
            / ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n)
        atTop (𝓝 0) := by
  filter_upwards [hU, ae_forall_eventually_nodes_le_rpow (fun t => Nat.cast_nonneg (size t))
    (measurable_from_nat.comp hmeas) hint hsize] with ω hω hup
  exact tendsto_log_div_log_of_bounds (fun n => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg
      n ω)
    hω (fun n => ProbabilityTheory.Occupancy.distinctCountUpto_le_nodes_add_one hz n ω) hup

end Generic

/-! ### Complete derivations under a stage schedule -/

section Derivations

variable {V : Type*} [Fintype V]

/-- The Bochner integral of the node count is the real value of its lower integral, when that
is finite; the node count is then integrable. -/
theorem integral_nodeCount_eq_toReal {G : Skeleton V} {s : V}
    (q : Measure (G.Derivation s))
    (hq : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q ≠ ⊤) :
    Integrable (fun τ => (DerivationLaw.nodeCount τ : ℝ)) q ∧
      ∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂q
        = (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂q).toReal := by
  have hint : Integrable (fun τ => ((DerivationLaw.nodeCount τ : ℝ≥0∞)).toReal) q :=
    integrable_toReal_of_lintegral_ne_top (Measurable.of_discrete).aemeasurable hq
  simp only [ENNReal.toReal_natCast] at hint
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun τ => Nat.cast_nonneg _)
    hint.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]

/-- **Nodes and nodes per distinct derivation under a stage schedule.** Draw complete derivations
from `s` independently, the `i`-th from the law of its stage. If every stage law has finite
expected node count, the expected node count at index `n` is `n^{o(1)}`, and the distinct
count is `N^{1-o(1)}` almost surely, then almost surely the total node count of the first `N`
draws is `N^{1+o(1)}` and the node count per distinct derivation is `N^{o(1)}`. -/
theorem ae_tendsto_log_nodeCount (G : Skeleton V) (s : V) (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hfin : ∀ n, ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      ∂(law (StageClock.stageOf N n) : Measure (G.Derivation s)) ≠ ⊤)
    (hsize : Tendsto (fun n : ℕ =>
        Real.log (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂(law (StageClock.stageOf N n) : Measure (G.Derivation s))).toReal
          / Real.log n) atTop (𝓝 0))
    (hU : ∀ᵐ ω ∂StageClock.sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1)) :
    ∀ᵐ ω ∂StageClock.sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.nodes
          (fun τ => (DerivationLaw.nodeCount τ : ℝ)) n ω) / Real.log n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ =>
          Real.log (ProbabilityTheory.Occupancy.nodes (fun τ => (DerivationLaw.nodeCount τ : ℝ)) n ω
            / ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n)
        atTop (𝓝 0) := by
  rw [StageClock.sweepMeasure_eq] at hU ⊢
  have hbridge := fun n => integral_nodeCount_eq_toReal _ (hfin n)
  refine ae_tendsto_log_nodes_of_subpoly (μ := fun i => (StageClock.stageLawAt N law i :
    Measure (G.Derivation s))) (size := fun τ => DerivationLaw.nodeCount τ)
    Measurable.of_discrete (fun a _ ha _ =>
      absurd ha (by cases a; rw [DerivationLaw.nodeCount_node]; omega))
    (fun i => (hbridge i).1) ?_ hU
  refine hsize.congr fun n => ?_
  rw [StageClock.stageLawAt_eq, (hbridge n).2]

end Derivations

end NodeCostExponent

end PricedGrammars
