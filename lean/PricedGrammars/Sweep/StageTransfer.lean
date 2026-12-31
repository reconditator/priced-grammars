/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Sweep.StageClock
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.InfinitePi
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Sweep.StageCheckpoints

/-!
# The stage transfer: from stage exponents to the discovery exponent of the sweep

The draws of a sweep are independent; the draw of index `i` has the law of its stage, stage `j`
covering the indices `N_j ≤ i < N_{j+1}` of checkpoints with slack. With `M_j = ⌈e·N_j⌉ − N_j`
the certified length and `ζ_j = ln ν_j(M_j) / ln M_j` the stage exponent (`ν_j` the counting
function of the point masses of the law of stage `j`), this file proves, for every sequence of
stage laws on a countable type of outcomes:

* `ζ_j ≤ 1`;
* if `liminf_j ζ_j > 0`, then almost surely `liminf_N ln U(N) / ln N ≥ liminf_j ζ_j`, `U(N)` the
  number of distinct outcomes among the first `N` draws;
* if `ζ_j → 1`, then almost surely `ln U(N) / ln N → 1`.

No stage is compared with another and no common base law is used: stage `j` is read only through
its own first `M_j` draws, whose distinct count has mean at least `(1 − e⁻¹)·ν_j(M_j)` and
variance at most its mean. Chebyshev's inequality and Borel–Cantelli along the stages (the
certified lengths grow at least like `2^j`) give the floor at the checkpoints, and the slack
`N_{j+2} ≤ K·M_j` carries it to every sample size.

The derivation-law form reads each stage law as the derivation measure of proper subcritical rows
from a start; its counting function is then the counting function of the rows.

## Main results

* `StageClock.distinctCountUpto_shift_le` — the distinct count of a block of draws is at most
  the distinct count of the prefix ending with the block.
* `StageClock.lawStageExponent_nonneg`, `StageClock.lawStageExponent_le_one` —
  `0 ≤ ζ_j ≤ 1`.
* `StageClock.ae_eventually_rpow_le_distinctCountUpto` — a stage exponent eventually above `β > 0`
  gives an `a > 0` such that almost surely `U(N) ≥ a·N^β` for all large `N`.
* `StageClock.ae_le_liminf_log_distinctCountUpto` — the same hypothesis gives
  `β ≤ liminf ln U(N) / ln N` almost surely.
* `StageClock.ae_liminf_lawStageExponent_le` — the liminf form.
* `StageClock.ae_tendsto_log_distinctCountUpto_one` — the limit form at `1`.
* `StageClock.lawStageExponent_transfer` — the three statements together.
* `Skeleton.lawCountingFunction_derivationMeasure` — the counting function of a derivation
  measure is the counting function of its rows.
* `Skeleton.rowStageExponent_transfer` — the transfer for derivation measures of proper
  subcritical rows, with the stage exponent read through the rows' counting function.

## Modeling decisions

* **Laws, not probability edits.** Every stage law is an argument: a probability measure on the
  outcomes (for the derivation form, the derivation measure of rows supplied by the caller). No
  law is formed from another here.
* **Countable outcomes.** The law-level results take any countable type of outcomes with
  measurable singletons; a sequence of laws transported by a fixed map into one set of outcomes is
  covered by passing the image laws.
* **Only the certified block is read.** The lower bound uses the draws `N_j ≤ i < N_j + M_j` of
  stage `j`; the draws below `N_0` (given the law of stage `0` by the sweep measure) and the draws
  `N_j + M_j ≤ i < N_{j+1}` are never needed for the lower bound, and the upper bound
  `ln U(N) / ln N ≤ 1` is the count ceiling `U(N) ≤ N`.
* **Real `liminf`s.** The stage exponent and the log-ratio of the distinct count both lie in
  `[0, 1]` (for `N ≥ 2`), so the real `liminf`s are honest.

## Scope

The transfer is proved for every sequence of stage laws fixed before any draw (the sweep
measure is a product measure). Nothing here says that the stage exponents of any particular
schedule have a positive `liminf` or tend to one; that is a hypothesis.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

sweep, stage, checkpoints, distinct count, discovery exponent, Chebyshev, Borel–Cantelli
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal Topology

namespace PricedGrammars

namespace StageClock

/-- **The distinct count of a block is at most that of the prefix ending with it**: the draws
`k ≤ i < k + M` have at most as many distinct values as the draws `0 ≤ i < k + M`. -/
theorem distinctCountUpto_shift_le {T : Type*} (ω : ℕ → T) (k M : ℕ) :
    ProbabilityTheory.Occupancy.distinctCountUpto M (fun i => ω (i + k)) ≤
      ProbabilityTheory.Occupancy.distinctCountUpto (k + M) ω := by
  have hsub : Set.range (ProbabilityTheory.Occupancy.prefixSample M (fun i => ω (i + k))) ⊆
      Set.range (ProbabilityTheory.Occupancy.prefixSample (k + M) ω) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i + k, by omega⟩, rfl⟩
  change ((ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample M
      (fun i => ω (i + k))) : ℕ)
      : ℝ) ≤ ((ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample
          (k + M) ω) : ℕ) : ℝ)
  exact Nat.cast_le.2 (Set.ncard_le_ncard hsub (Set.finite_range _))

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

omit [MeasurableSingletonClass T] [Countable T] in
/-- The stage exponent is nonnegative. -/
theorem lawStageExponent_nonneg (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    0 ≤ lawStageExponent N law j :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

/-- **The stage exponent is at most one** at checkpoints with slack: the counting function `ν_j` of
the law of stage `j` has `ν_j(M_j) ≤ M_j` at the certified length `M_j`. -/
theorem lawStageExponent_le_one {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure T) (j : ℕ) : lawStageExponent N law j ≤ 1 := by
  rw [lawStageExponent_eq, exponentAt_eq]
  have h2 := hN.two_le_certifiedLength j
  refine ProbabilityTheory.Occupancy.log_div_log_le_one h2 (Nat.cast_nonneg _) ?_
  exact ProbabilityTheory.Occupancy.nu_le_self (ProbabilityTheory.Occupancy.atomMass_nonneg (law j :
      Measure T))
    (ProbabilityTheory.Occupancy.summable_atomMass (law j : Measure T))
    (ProbabilityTheory.Occupancy.tsum_atomMass (law j : Measure T)).le
    (by exact_mod_cast (show 0 < certifiedLength N j by omega))

/-- **The stage floor transfers to every sample size.** If the stage exponent is eventually above
`β > 0`, then there is `a > 0` such that almost surely the distinct count of the first `n` draws of
the sweep is at least `a·n^β` for all large `n`. Here the checkpoints of the sweep have slack. -/
theorem ae_eventually_rpow_le_distinctCountUpto {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {β : ℝ} (hβ : 0 < β)
    (hζ : ∀ᶠ j in atTop, β < lawStageExponent N law j) :
    ∃ a : ℝ, 0 < a ∧ ∀ᵐ ω ∂sweepMeasure N law, ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) ^ β ≤ ProbabilityTheory.Occupancy.distinctCountUpto n ω := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hζ
  set μ : ℕ → Measure T := fun i => (stageLawAt N law i : Measure T) with hμ
  have hμprob : ∀ i, IsProbabilityMeasure (μ i) := fun i => inferInstance
  set M : ℕ → ℕ := certifiedLength N with hM
  set c : ℝ := 1 - Real.exp (-1) with hcdef
  have hc : 0 < c := by
    rw [hcdef, sub_pos]
    exact Real.exp_lt_one_iff.2 (by norm_num)
  set K : ℝ := (Real.exp 1 ^ 2 + (Real.exp 1 + 1) * σ) / (Real.exp 1 - 1) with hKdef
  have hK : 0 < K := by
    have hσ := hN.one_le_slack
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    rw [hKdef]
    exact div_pos (by positivity) (by linarith)
  -- the shift by `k` is measure-preserving onto the shifted product
  have hmp : ∀ k : ℕ, MeasurePreserving (fun (ω : ℕ → T) (i : ℕ) => ω (i + k))
      (Measure.infinitePi μ) (Measure.infinitePi fun i => μ (i + k)) := fun k =>
    ⟨measurable_pi_lambda _ fun i => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (add_left_injective k)⟩
  -- the block of stage `j` is drawn from the law of stage `j`
  have hblock : ∀ j, ∀ i < M j, μ (i + N j) = (law j : Measure T) := by
    intro j i hi
    have hle : N j + M j ≤ N (j + 1) := hN.add_certifiedLength_le j
    change ((stageLawAt N law (i + N j) : ProbabilityMeasure T) : Measure T) = law j
    rw [stageLawAt_eq, hN.stageOf_eq (Nat.le_add_left _ _) (by omega)]
  -- the block statistic
  set Y : ℕ → (ℕ → T) → ℝ := fun j ω =>
    ProbabilityTheory.Occupancy.distinctCountUpto (M j) (fun i => ω (i + N j)) with hY
  have hint : ∀ j, ∫ ω, Y j ω ∂Measure.infinitePi μ =
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto (M j) ω
        ∂Measure.infinitePi (fun i => μ (i + N j)) := by
    intro j
    rw [← (hmp (N j)).map_eq, integral_map (hmp (N j)).measurable.aemeasurable
      (ProbabilityTheory.Occupancy.measurable_distinctCountUpto _).aestronglyMeasurable]
  have hmean : ∀ j, ∫ ω, Y j ω ∂Measure.infinitePi μ =
      ∫ x, ((ProbabilityTheory.Occupancy.distinctCount x : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin (M j) => (law j : Measure T)) := by
    intro j
    rw [hint j, ProbabilityTheory.Occupancy.integral_distinctCountUpto (fun i => μ (i + N j)) (M j)]
    congr 2
    exact funext fun i => hblock j i i.isLt
  have hmem : ∀ j, MemLp (Y j) 2 (Measure.infinitePi μ) := fun j =>
    (ProbabilityTheory.Occupancy.memLp_distinctCountUpto (fun i => μ (i + N j)) (M
        j)).comp_measurePreserving
      (hmp (N j))
  have hvar : ∀ j, ProbabilityTheory.variance (Y j) (Measure.infinitePi μ) ≤
      ∫ ω, Y j ω ∂Measure.infinitePi μ := by
    intro j
    have h1 := (hmp (N j)).variance_fun_comp
      (ProbabilityTheory.Occupancy.measurable_distinctCountUpto (T := T) (M j)).aemeasurable
    have h2 := ProbabilityTheory.Occupancy.variance_distinctCountUpto_le (fun i => μ (i + N j)) (M
        j)
    rw [hint j]
    exact h1 ▸ h2
  -- the occupancy floor on the block
  have hfloor : ∀ j, c * (lawCountingFunction (law j : Measure T) (M j) : ℝ) ≤
      ∫ ω, Y j ω ∂Measure.infinitePi μ := by
    intro j
    have hM1 : 1 ≤ M j := le_trans (by norm_num) (hN.two_le_certifiedLength j)
    have h := ProbabilityTheory.Occupancy.mul_nu_le_lintegral_distinctCount (law j : Measure T) hM1
    rw [ProbabilityTheory.Occupancy.lintegral_distinctCount_eq_ofReal, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun _ => Nat.cast_nonneg _)] at h
    rw [hmean j]
    exact h
  -- a stage exponent above `β` gives `M_j^β ≤ ν_j(M_j)`
  have hν : ∀ j, j₀ ≤ j → (M j : ℝ) ^ β ≤ (lawCountingFunction (law j : Measure T) (M j) : ℝ) := by
    intro j hj
    have hζj := hj₀ j hj
    rw [lawStageExponent_eq, exponentAt_eq] at hζj
    have h2 : (2 : ℝ) ≤ M j := by exact_mod_cast hN.two_le_certifiedLength j
    have hL : 0 < Real.log (M j) := Real.log_pos (by linarith)
    rw [lt_div_iff₀ hL] at hζj
    have hνpos : (0 : ℝ) < (lawCountingFunction (law j : Measure T) (M j) : ℝ) := by
      rcases Nat.eq_zero_or_pos (lawCountingFunction (law j : Measure T) (M j)) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero] at hζj
        nlinarith
      · exact_mod_cast h0
    have hMpos : (0 : ℝ) < M j := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hMpos β) hνpos,
      Real.log_rpow hMpos]
    exact hζj.le
  have hgrid : ∀ k : ℕ, c * ((2 : ℝ) ^ k) ^ β ≤ ∫ ω, Y (k + j₀) ω ∂Measure.infinitePi μ := by
    intro k
    have h2k : ((2 : ℝ) ^ k) ≤ M (k + j₀) := by
      have h1 : 2 ^ k ≤ 2 ^ (k + j₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h1.trans (hN.two_pow_le_certifiedLength (k + j₀))
      exact_mod_cast this
    calc c * ((2 : ℝ) ^ k) ^ β ≤ c * (M (k + j₀) : ℝ) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2k hβ.le) hc.le
      _ ≤ c * (lawCountingFunction (law (k + j₀) : Measure T) (M (k + j₀)) : ℝ) :=
          mul_le_mul_of_nonneg_left (hν _ (by omega)) hc.le
      _ ≤ _ := hfloor _
  have hpos : ∀ k : ℕ, 0 < ∫ ω, Y (k + j₀) ω ∂Measure.infinitePi μ := fun k =>
    lt_of_lt_of_le (by positivity) (hgrid k)
  have hsum := ProbabilityTheory.Occupancy.tsum_ofReal_div_ne_top
    (m := fun k => ∫ ω, Y (k + j₀) ω ∂Measure.infinitePi μ) hc hβ hgrid
  have hBC := ProbabilityTheory.Occupancy.ae_eventually_half_integral_lt
    (P := Measure.infinitePi μ) (Y := fun k => Y (k + j₀)) (fun k => hmem _) (fun k => hvar _)
    hpos hsum
  refine ⟨c / 2 / K ^ β, by positivity, ?_⟩
  rw [sweepMeasure_eq]
  filter_upwards [hBC] with ω hω
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N (j₀ + k₁ + 1), fun n hn => ?_⟩
  obtain ⟨j, hj, hjn, hnj⟩ := hN.exists_between hn
  have hk := hk₁ (j - j₀) (by omega)
  rw [show j - j₀ + j₀ = j by omega] at hk
  have hMpos : (0 : ℝ) < M j := by
    have : (2 : ℝ) ≤ M j := by exact_mod_cast hN.two_le_certifiedLength j
    linarith
  have hnK : (n : ℝ) / K ≤ M j := by
    rw [div_le_iff₀ hK]
    have h1 : (n : ℝ) ≤ N (j + 2) := by exact_mod_cast hnj.le
    have h2 := hN.le_mul_certifiedLength j
    rw [← hKdef] at h2
    linarith
  calc c / 2 / K ^ β * (n : ℝ) ^ β = c / 2 * ((n : ℝ) / K) ^ β := by
        rw [Real.div_rpow (Nat.cast_nonneg _) hK.le]
        ring
    _ ≤ c / 2 * (M j : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnK hβ.le) (by positivity)
    _ ≤ (∫ ω, Y j ω ∂Measure.infinitePi μ) / 2 := by
        have := hfloor j
        have := hν j (by omega)
        nlinarith
    _ ≤ Y j ω := hk.le
    _ ≤ ProbabilityTheory.Occupancy.distinctCountUpto (N j + M j) ω := distinctCountUpto_shift_le ω
        _ _
    _ ≤ ProbabilityTheory.Occupancy.distinctCountUpto n ω :=
        ProbabilityTheory.Occupancy.monotone_distinctCountUpto ω
          ((hN.add_certifiedLength_le j).trans hjn)

/-- **The per-exponent almost-sure floor.** For checkpoints with slack `σ`: if the stage exponent is
eventually above `β > 0`, then almost surely `β ≤ liminf ln U(n) / ln n`. -/
theorem ae_le_liminf_log_distinctCountUpto {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T) {β : ℝ} (hβ : 0 < β)
    (hζ : ∀ᶠ j in atTop, β < lawStageExponent N law j) :
    ∀ᵐ ω ∂sweepMeasure N law, β ≤
      liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop := by
  obtain ⟨a, ha, h⟩ := ae_eventually_rpow_le_distinctCountUpto hN law hβ hζ
  filter_upwards [h] with ω hω
  have hle : ∀ᶠ n : ℕ in atTop,
      Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ProbabilityTheory.Occupancy.log_div_log_le_one hn
      (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg n ω)
      (ProbabilityTheory.Occupancy.distinctCountUpto_le n ω)
  exact ProbabilityTheory.Occupancy.le_liminf_log_div_log ha hω
    (Filter.isCoboundedUnder_ge_of_eventually_le atTop hle)

/-- **The liminf transfer.** If `liminf_j ζ_j > 0`, then almost surely
`liminf_j ζ_j ≤ liminf_n ln U(n) / ln n`. Here the checkpoints of the sweep have slack, `ζ_j` is the
exponent of stage `j`, and `U(n)` is the number of distinct outcomes among the first `n` draws. -/
theorem ae_liminf_lawStageExponent_le {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T)
    (hpos : 0 < liminf (lawStageExponent N law) atTop) :
    ∀ᵐ ω ∂sweepMeasure N law, liminf (lawStageExponent N law) atTop ≤
      liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop := by
  set L := liminf (lawStageExponent N law) atTop with hL
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (lawStageExponent N law) :=
    isBoundedUnder_of ⟨0, fun j => lawStageExponent_nonneg N law j⟩
  set β : ℕ → ℝ := fun m => L - L / ((m : ℝ) + 2) with hβ
  have hden : ∀ m : ℕ, (1 : ℝ) < (m : ℝ) + 2 := fun m => by
    have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have hβpos : ∀ m, 0 < β m := fun m => by
    rw [hβ]
    have : L / ((m : ℝ) + 2) < L := div_lt_self hpos (hden m)
    linarith
  have hβlt : ∀ m, β m < L := fun m => by
    rw [hβ]
    have : 0 < L / ((m : ℝ) + 2) := div_pos hpos (by linarith [hden m])
    linarith
  have hall : ∀ m, ∀ᵐ ω ∂sweepMeasure N law, β m ≤
      liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop := fun m =>
    ae_le_liminf_log_distinctCountUpto hN law (hβpos m) (eventually_lt_of_lt_liminf (hβlt m) hbdd)
  rw [← ae_all_iff] at hall
  filter_upwards [hall] with ω hω
  have htend : Tendsto β atTop (𝓝 L) := by
    have h0 : Tendsto (fun m : ℕ => L / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [hβ] using (tendsto_const_nhds (x := L)).sub h0
  exact le_of_tendsto' htend hω

/-- **The limit transfer at one.** If `ζ_j → 1`, then almost surely `ln U(n) / ln n → 1`. Here the
checkpoints of the sweep have slack, `ζ_j` is the exponent of stage `j`, and `U(n)` is the number of
distinct outcomes among the first `n` draws. -/
theorem ae_tendsto_log_distinctCountUpto_one {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (law : ℕ → ProbabilityMeasure T)
    (h : Tendsto (lawStageExponent N law) atTop (𝓝 1)) :
    ∀ᵐ ω ∂sweepMeasure N law,
      Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log
          n)
        atTop (𝓝 1) := by
  have hL : liminf (lawStageExponent N law) atTop = 1 := h.liminf_eq
  filter_upwards [ae_liminf_lawStageExponent_le hN law (by rw [hL]; exact one_pos)] with ω hω
  rw [hL] at hω
  have hbdd : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) / Real.log n) :=
    isBoundedUnder_of ⟨0, fun n =>
      div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_lt_of_lt_liminf (ha.trans_le hω) hbdd,
    fun a ha => ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (ProbabilityTheory.Occupancy.log_div_log_le_one hn
    (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg n ω)
    (ProbabilityTheory.Occupancy.distinctCountUpto_le n ω)).trans_lt ha

/-- **The stage transfer**, for any sequence of stage laws on a countable type of outcomes and
checkpoints with slack: `ζ_j ≤ 1`; if `liminf_j ζ_j > 0` then almost surely
`liminf_j ζ_j ≤ liminf_n ln U(n) / ln n`; if `ζ_j → 1` then almost surely `ln U(n) / ln n → 1`. Here
`ζ_j` is the exponent of stage `j`, and `U(n)` is the number of distinct outcomes among the first
`n` draws. -/
theorem lawStageExponent_transfer {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure T) :
    (∀ j, lawStageExponent N law j ≤ 1) ∧
    (0 < liminf (lawStageExponent N law) atTop →
      ∀ᵐ ω ∂sweepMeasure N law,
        liminf (lawStageExponent N law) atTop ≤
          liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) /
            Real.log n) atTop) ∧
    (Tendsto (lawStageExponent N law) atTop (𝓝 1) →
      ∀ᵐ ω ∂sweepMeasure N law,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) :=
  ⟨lawStageExponent_le_one hN law, ae_liminf_lawStageExponent_le hN law,
    ae_tendsto_log_distinctCountUpto_one hN law⟩

end StageClock

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The counting function of a derivation measure** of proper subcritical rows is the counting
function of the rows: the mass of each derivation is its probability. -/
theorem lawCountingFunction_derivationMeasure (G : Skeleton V) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    StageClock.lawCountingFunction (G.derivationMeasure Q hQ s) = G.countingFunction Q s := by
  funext x
  rw [StageClock.lawCountingFunction_eq, countingFunction_eq]
  congr 1
  funext τ
  rw [RootConditioning.derivationMeasure_singleton G hQ hsub τ,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)]

/-- **The stage transfer for derivation laws.** Let the draws of a sweep with checkpoints with slack
be independent, stage `j` drawing from the derivation measure from `s` of proper subcritical rows
`Q j`, and let `ζ_j = ln ν_j(M_j) / ln M_j` with `ν_j` the counting function of `Q j` from `s` and
`M_j` the certified length of stage `j`; let `U(n)` be the number of distinct outcomes among the
first `n` draws. Then every stage law is a probability measure, `ζ_j ≤ 1`, a positive `liminf_j ζ_j`
is almost surely at most `liminf_n ln U(n) / ln n`, and `ζ_j → 1` gives `ln U(n) / ln n → 1` almost
surely. -/
theorem rowStageExponent_transfer (G : Skeleton V) (s : V) {N : ℕ → ℕ} {σ : ℝ}
    (hN : StageClock.IsSlackCheckpoints N σ) (Q : ℕ → G.ProdFun)
    (hQp : ∀ j, G.IsProperLaw (Q j)) (hQsub : ∀ j, G.IsSubcriticalLaw (Q j))
    (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hlaw : ∀ j, (law j : Measure (G.Derivation s)) = G.derivationMeasure (Q j) (hQp j) s) :
    (∀ j, IsProbabilityMeasure (G.derivationMeasure (Q j) (hQp j) s)) ∧
    (∀ j, StageClock.exponentAt (G.countingFunction (Q j) s)
      (StageClock.certifiedLength N j) ≤ 1) ∧
    (0 < liminf (fun j => StageClock.exponentAt (G.countingFunction (Q j) s)
        (StageClock.certifiedLength N j)) atTop →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        liminf (fun j => StageClock.exponentAt (G.countingFunction (Q j) s)
            (StageClock.certifiedLength N j)) atTop ≤
          liminf (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω) /
            Real.log n) atTop) ∧
    (Tendsto (fun j => StageClock.exponentAt (G.countingFunction (Q j) s)
        (StageClock.certifiedLength N j)) atTop (𝓝 1) →
      ∀ᵐ ω ∂StageClock.sweepMeasure N law,
        Tendsto (fun n : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto n ω)
            / Real.log n)
          atTop (𝓝 1)) := by
  have hj : ∀ j, StageClock.exponentAt (G.countingFunction (Q j) s)
      (StageClock.certifiedLength N j) = StageClock.lawStageExponent N law j := by
    intro j
    rw [StageClock.lawStageExponent_eq, hlaw j,
      lawCountingFunction_derivationMeasure G (hQp j) (hQsub j) s]
  have heq : (fun j => StageClock.exponentAt (G.countingFunction (Q j) s)
      (StageClock.certifiedLength N j)) = StageClock.lawStageExponent N law :=
    funext hj
  obtain ⟨h1, h2, h3⟩ := StageClock.lawStageExponent_transfer hN law
  refine ⟨fun j => isProbabilityMeasure_derivationMeasure (hQp j) (hQsub j) s,
    fun j => (hj j).symm ▸ h1 j, ?_, ?_⟩
  · rw [heq]
    exact h2
  · rw [heq]
    exact h3

end Skeleton

end PricedGrammars
