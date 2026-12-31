/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryCeiling

/-!
# Counting to discovery: the reduction, and its almost-sure form

Discovery is the number `U(N)` of distinct values among the first `N` of independent draws
`ω i ∼ μ i` on a countable type. This file proves a Markov-type counting bound, the bridge from
an eventual counting floor to a mean floor at every index, and from those the almost-sure
exponent statements for `log U(N)/log N`.

## Main results

* `card_le_rpow_mul_sum` — **the counting bound**: a finite set of atoms each of mass at least
  `1/x` has at most `x^β` times its `β`-mass many members, at arbitrary real `x > 0` and
  `β ≥ 0`.
* `exists_const_mul_rpow_le` — if the mean `m N` is positive and at least `k·ν N` (`k > 0`) at
  every `N ≥ 1`, and `ν N ≥ N^β` eventually, then `c·N^β ≤ m N` at every `N ≥ 1` for some
  `c > 0`.
* `ae_le_liminf_of_mean_floor`, `ae_le_liminf_of_counting_exponent` — the almost-sure floor
  `β ≤ liminf log U(N)/log N` (for `β > 0`), and `γ ≤ liminf` given counting floors at every
  exponent in `(0, γ)`; both assume the expected distinct count is positive and dominates `k·ν`,
  with `k > 0`, at every `N ≥ 1`.
* `ae_tendsto_log_of_counting_exponent` — the two-sided statement `log U(N)/log N → γ` almost
  surely, under those floors and a mean ceiling `𝔼 U(N) ≤ c_ε·N^{γ+ε}` for every `ε > 0`.

## Modeling decisions

* Draws are independent but not necessarily identically distributed: the law of the sample
  path is `Measure.infinitePi μ` for a sequence `μ i` of probability measures on a countable
  type with measurable singletons. `U(N)` is `Occupancy.distinctCountUpto N ω`, and its
  mean at `N` is the integral of `ProbabilityTheory.Occupancy.distinctCount` under `Measure.pi` of
  the first `N`
  laws.
* The counting function `ν` (or the family `ν β`) is an arbitrary real sequence; it enters only
  through the comparison `k·ν ≤ 𝔼 U` and the eventual floor `N^β ≤ ν N`.
* `card_le_rpow_mul_sum` is stated for an arbitrary real-valued mass function `p`, with no
  reference to a sample count.
* **The almost-sure exponent, without an urn-scheme strong law.** The ceiling is the
  Markov/Borel–Cantelli argument of
  `PricedGrammars.Classical.Probability.DiscoveryCeiling`; the floor is the
  Chebyshev/Borel–Cantelli argument of
  `PricedGrammars.Classical.Probability.AlmostSureExponent`, whose only
  probabilistic input is the variance budget `Var ≤ 𝔼`. `ae_le_liminf_of_counting_exponent`
  upgrades the per-exponent floor to the exponent itself by intersecting countably many
  almost-sure events indexed by the rationals.

## Scope

* Only exponent statements are proved. The ratio statement `U(N)/𝔼[U(N)] → 1` is not proved here,
  and no strong law for infinite urn schemes is used.
* The floor results are one-sided (lower bounds on the `liminf`); the two-sided statement needs
  the mean ceiling as an additional hypothesis.
* Positivity of the expected distinct count at every `N ≥ 1`, the comparison `k·ν ≤ 𝔼 U`, and
  `β > 0` (respectively `γ > 0`) are hypotheses, not derived here.

## References

* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171.

## Tags

discovery, counting function, Markov inequality, Borel–Cantelli, almost-sure
exponent, urn scheme
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory.Occupancy

/-! ### The counting bound -/

/-- **Markov on the `β`-mass.** A finite set of atoms each of mass at
least `1/x` has cardinality at most `x^β` times its own `β`-mass. Stated at
arbitrary real `x > 0` and arbitrary `β ≥ 0`. -/
theorem card_le_rpow_mul_sum {T : Type*} {p : T → ℝ} {x β : ℝ} (hx : 0 < x)
    (hβ : 0 ≤ β) {S : Finset T}
    (hS : ∀ τ ∈ S, 1 / x ≤ p τ) :
    (S.card : ℝ) ≤ x ^ β * ∑ τ ∈ S, (p τ) ^ β := by
  have hinv : (1 / x : ℝ) ^ β = x ^ (-β) := by
    rw [one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have hterm : ∀ τ ∈ S, x ^ (-β) ≤ (p τ) ^ β := by
    intro τ hτ
    rw [← hinv]
    exact Real.rpow_le_rpow (by positivity) (hS τ hτ) hβ
  have hsum : (S.card : ℝ) * x ^ (-β) ≤ ∑ τ ∈ S, (p τ) ^ β := by
    calc (S.card : ℝ) * x ^ (-β) = ∑ _τ ∈ S, x ^ (-β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ S, (p τ) ^ β := Finset.sum_le_sum hterm
  have hcancel : x ^ β * x ^ (-β) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have hxβ : (0 : ℝ) < x ^ β := Real.rpow_pos_of_pos hx β
  calc (S.card : ℝ) = (S.card : ℝ) * x ^ (-β) * x ^ β := by
        rw [mul_assoc, mul_comm (x ^ (-β)), hcancel, mul_one]
    _ ≤ (∑ τ ∈ S, (p τ) ^ β) * x ^ β := mul_le_mul_of_nonneg_right hsum hxβ.le
    _ = x ^ β * ∑ τ ∈ S, (p τ) ^ β := mul_comm _ _

/-! ### From an eventual counting floor to a uniform mean floor -/

/-- **The finitely many small indices are absorbed into the constant.** If the mean dominates a
positive multiple of a counting function which eventually dominates `N^β`, and the mean is strictly
positive at every index `N ≥ 1`, then the mean dominates `c·N^β` at *every* index `N ≥ 1` for some
`c > 0`.
-/
theorem exists_const_mul_rpow_le {ν m : ℕ → ℝ} {β k : ℝ} (hk : 0 < k)
    (hm : ∀ N : ℕ, 1 ≤ N → k * ν N ≤ m N) (hmpos : ∀ N : ℕ, 1 ≤ N → 0 < m N)
    (hfloor : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤ ν N) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ β ≤ m N := by
  classical
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hfloor
  set N₁ := max N₀ 2 with hN₁def
  have hne : (Finset.Ico 1 N₁).Nonempty :=
    ⟨1, Finset.mem_Ico.2 ⟨le_rfl, lt_of_lt_of_le one_lt_two (le_max_right _ _)⟩⟩
  set c₀ := (Finset.Ico 1 N₁).inf' hne (fun N => m N / (N : ℝ) ^ β) with hc₀def
  have hc₀pos : 0 < c₀ := by
    rw [hc₀def, Finset.lt_inf'_iff]
    intro N hN
    have h1 : 1 ≤ N := (Finset.mem_Ico.1 hN).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
    exact div_pos (hmpos N h1) (Real.rpow_pos_of_pos hNpos β)
  refine ⟨min k c₀, lt_min hk hc₀pos, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN
  have hNβ : (0 : ℝ) < (N : ℝ) ^ β := Real.rpow_pos_of_pos hNpos β
  by_cases hbig : N₁ ≤ N
  · have hfl := hN₀ N (le_trans (le_max_left _ _) hbig)
    calc min k c₀ * (N : ℝ) ^ β ≤ k * (N : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hNβ.le
      _ ≤ k * ν N := mul_le_mul_of_nonneg_left hfl hk.le
      _ ≤ m N := hm N hN
  · have hmem : N ∈ Finset.Ico 1 N₁ := Finset.mem_Ico.2 ⟨hN, not_le.1 hbig⟩
    have hle : c₀ ≤ m N / (N : ℝ) ^ β := Finset.inf'_le _ hmem
    calc min k c₀ * (N : ℝ) ^ β ≤ c₀ * (N : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hNβ.le
      _ ≤ m N / (N : ℝ) ^ β * (N : ℝ) ^ β :=
          mul_le_mul_of_nonneg_right hle hNβ.le
      _ = m N := by field_simp

/-! ### The almost-sure floor from a counting floor -/

variable {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable (μ : ℕ → Measure T) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The almost-sure exponent floor, from a counting floor.** If the expected distinct count is
positive and at least `k·ν N` at every `N ≥ 1`, and `ν N ≥ N^β` eventually (`β > 0`), then
`β ≤ liminf log U(N)/log N` almost surely. Here the draws are independent, the `i`-th from the
probability law `μ i`, `U(N)` is the number of distinct values among the first `N`, and `k > 0`. -/
theorem ae_le_liminf_of_mean_floor {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) {ν : ℕ → ℝ}
    (hm : ∀ N : ℕ, 1 ≤ N → k * ν N
      ≤ ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hmpos : ∀ N : ℕ, 1 ≤ N →
      0 < ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hfloor : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤ ν N) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      β ≤ liminf (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop := by
  obtain ⟨c, hc, hcN⟩ := exists_const_mul_rpow_le hk hm hmpos hfloor
  exact ProbabilityTheory.Occupancy.ae_le_liminf_log_distinctCountUpto_div_log μ hc hβ hcN

/-- **The almost-sure exponent floor at the counting exponent itself.** A counting floor at every
exponent strictly below `γ` gives the floor at `γ`, by intersecting the countably many almost-sure
events indexed by the rationals. Here the draws are independent, the `i`-th from the probability law
`μ i`; `γ > 0` and `k > 0`; the expected distinct count of the first `N` draws is positive and at
least `k·ν β N` for every `β` and every `N ≥ 1`; and the floor at `β` says `N^β ≤ ν β N` eventually,
assumed for `0 < β < γ`. -/
theorem ae_le_liminf_of_counting_exponent {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    {ν : ℝ → ℕ → ℝ}
    (hm : ∀ β : ℝ, ∀ N : ℕ, 1 ≤ N → k * ν β N
      ≤ ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hmpos : ∀ N : ℕ, 1 ≤ N →
      0 < ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hfloor : ∀ β : ℝ, 0 < β → β < γ → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤ ν β N) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      γ ≤ liminf (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂(Measure.infinitePi μ),
      (0 < (q : ℝ) → (q : ℝ) < γ → (q : ℝ)
        ≤ liminf (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
          / Real.log N) atTop) := by
    intro q
    by_cases hq0 : 0 < (q : ℝ)
    · by_cases hqγ : (q : ℝ) < γ
      · filter_upwards [ae_le_liminf_of_mean_floor μ hq0 hk (hm (q : ℝ)) hmpos
          (hfloor (q : ℝ) hq0 hqγ)] with ω hω
        exact fun _ _ => hω
      · exact Filter.Eventually.of_forall fun ω _ h => absurd h hqγ
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq0
  filter_upwards [(ae_all_iff (p := fun (ω : ℕ → T) (q : ℚ) =>
    0 < (q : ℝ) → (q : ℝ) < γ → (q : ℝ)
      ≤ liminf (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop)).2 hq] with ω hω
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (γ - ε) < γ from
    max_lt hγ (by linarith))
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
  have hqlow : γ - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  have := hω q hq0 hq2
  linarith

/-- **The two-sided almost-sure exponent.** With the counting floor at every exponent below `γ` and
the mean ceiling at every exponent above it, the log-ratio of the distinct count converges to `γ`
almost surely. Here the draws are independent, the `i`-th from the probability law `μ i`; `γ > 0`
and `k > 0`; the expected distinct count of the first `N` draws is positive and at least `k·ν β N`
for every `β` and every `N ≥ 1`; the counting floor is `N^β ≤ ν β N` eventually, for `0 < β < γ`;
and the mean ceiling is, for every `ε > 0`, a bound `c·N^{γ+ε}` on that expectation at every
`N ≥ 1`, with `c > 0`. -/
theorem ae_tendsto_log_of_counting_exponent {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k)
    {ν : ℝ → ℕ → ℝ}
    (hm : ∀ β : ℝ, ∀ N : ℕ, 1 ≤ N → k * ν β N
      ≤ ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hmpos : ∀ N : ℕ, 1 ≤ N →
      0 < ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i))
    (hfloor : ∀ β : ℝ, 0 < β → β < γ → ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ β ≤ ν β N)
    (hceil : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun i : Fin N => μ i)
        ≤ c * (N : ℝ) ^ (γ + ε)) :
    ∀ᵐ ω ∂(Measure.infinitePi μ),
      Tendsto (fun N => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω)
        / Real.log N) atTop (nhds γ) :=
  ProbabilityTheory.Occupancy.ae_tendsto_log_distinct
    (ae_le_liminf_of_counting_exponent μ hγ hk hm hmpos hfloor)
    (ProbabilityTheory.Occupancy.ae_limsup_log_distinct_le hγ hceil)

end ProbabilityTheory.Occupancy
