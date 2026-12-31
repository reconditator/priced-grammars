/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
import PricedGrammars.Classical.Probability.DiscoveryCeiling

/-!
# The lower exponent of discovery from a frequently small mean

Draw independently for ever from one law on a countable set and let `U(N)` be the number of
distinct values among the first `N` draws. If the mean `𝔼 U(N)` is at most `N^{γ+ε}` for infinitely
many `N`, at every slack `ε > 0`, then almost surely `liminf_N ln U(N) / ln N ≤ γ`. Along a
subsequence of those horizons growing at least geometrically, Markov's inequality makes the events
`U(N) ≥ N^{γ+2ε}` summable, and Borel–Cantelli leaves them finitely many. It is the `liminf`
companion of `ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log`, which bounds the `limsup` from
below when the mean is frequently large.

## Main results

* `ProbabilityTheory.Occupancy.ae_liminf_log_distinctCountUpto_le` — for every probability law on
  a countable set with measurable points and every `γ ≥ 0`: if `∀ ε > 0`, frequently
  `𝔼 U(N) ≤ N^{γ+ε}`, then almost surely `liminf_N ln U(N) / ln N ≤ γ`.

## Modeling decisions

* The model is that of `ProbabilityTheory.Occupancy.distinctCountUpto`: the infinite product
  `MeasureTheory.Measure.infinitePi` of one law, the distinct count of the first `N` coordinates
  read as a real number; the mean is the integral of the distinct count of a batch of `N` draws.
* The `liminf` is the real `Filter.liminf`; the ratio lies in `[0, 1]` from `N = 2` on, so it is
  an honest value.

## Scope

Only an upper bound on the `liminf` is proved; its hypothesis is on the mean, which must be
supplied.

## Tags

occupancy, distinct count, discovery, Borel-Cantelli lemma, Markov inequality, liminf
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory.Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- One slack of the `liminf` bound: frequently `ln U(N) / ln N ≤ γ + 2ε`, almost surely. Here
`U(N)` is the number of distinct values among the first `N` of independent draws from a probability
law, `γ ≥ 0`, `ε > 0`, and the mean distinct count of `N` draws is at most `N^{γ+ε}` for infinitely
many `N`. -/
theorem ae_frequently_log_distinctCountUpto_div_le (P : Measure T) [IsProbabilityMeasure P]
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε)
    (h : ∃ᶠ N : ℕ in atTop,
      ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) ≤ (N : ℝ) ^ (γ + ε)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ᶠ N : ℕ in atTop,
      Real.log (distinctCountUpto N ω) / Real.log N ≤ γ + 2 * ε := by
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently
    (P := fun k N => 2 ^ k ≤ N ∧ 2 ≤ N ∧
      ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) ≤ (N : ℝ) ^ (γ + ε))
    fun k => (h.and_eventually ((eventually_ge_atTop (2 ^ k)).and (eventually_ge_atTop 2))).mono
      fun N hN => ⟨hN.2.1, hN.2.2, hN.1⟩
  set μ := Measure.infinitePi fun _ : ℕ => P
  set s : ℕ → Set (ℕ → T) := fun k =>
    {ω | ((φ k : ℕ) : ℝ) ^ (γ + 2 * ε) ≤ distinctCountUpto (φ k) ω}
  have hbound : ∀ k, μ (s k) ≤ ENNReal.ofReal (((2 : ℝ) ^ (-ε)) ^ k) := by
    intro k
    obtain ⟨h2k, h2, hmean⟩ := hφP k
    have hN : (1 : ℝ) < (φ k : ℝ) := by exact_mod_cast (show 1 < φ k by omega)
    have hpow : 0 < ((φ k : ℕ) : ℝ) ^ (γ + 2 * ε) := Real.rpow_pos_of_pos (by linarith) _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun ω => distinctCountUpto_nonneg (φ k) ω)
      ((memLp_distinctCountUpto (fun _ : ℕ => P) (φ k)).integrable one_le_two)
      (((φ k : ℕ) : ℝ) ^ (γ + 2 * ε))
    rw [integral_distinctCountUpto] at hmarkov
    have hreal : μ.real (s k) ≤ ((φ k : ℕ) : ℝ) ^ (-ε) := by
      have h1 : μ.real (s k) * ((φ k : ℕ) : ℝ) ^ (γ + 2 * ε) ≤ ((φ k : ℕ) : ℝ) ^ (γ + ε) := by
        rw [mul_comm]; exact hmarkov.trans hmean
      have h2 : ((φ k : ℕ) : ℝ) ^ (γ + ε) =
          ((φ k : ℕ) : ℝ) ^ (-ε) * ((φ k : ℕ) : ℝ) ^ (γ + 2 * ε) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      exact le_of_mul_le_mul_right (h1.trans h2.le) hpow
    rw [← ofReal_measureReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) k, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have h2pow : ((2 : ℝ) ^ k) ≤ (φ k : ℝ) := by exact_mod_cast h2k
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2pow (by linarith)
  have hsum : ∑' k, μ (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tsum_ofReal_ne_top (fun k => by positivity) ?_)
      (ENNReal.tsum_le_tsum hbound)
    refine summable_geometric_of_lt_one (by positivity) ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with ω hω
  refine hφ.tendsto_atTop.frequently (hω.frequently.mono fun k hk => ?_)
  have h2 : (2 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast (hφP k).2.1
  have hlogN : 0 < Real.log (φ k : ℝ) := Real.log_pos (by linarith)
  have hlt : distinctCountUpto (φ k) ω < ((φ k : ℕ) : ℝ) ^ (γ + 2 * ε) := not_le.1 hk
  rcases (distinctCountUpto_nonneg (φ k) ω).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero, zero_div]; positivity
  · rw [div_le_iff₀ hlogN]
    calc Real.log (distinctCountUpto (φ k) ω)
        ≤ Real.log (((φ k : ℕ) : ℝ) ^ (γ + 2 * ε)) := Real.log_le_log h0 hlt.le
      _ = (γ + 2 * ε) * Real.log (φ k : ℝ) := Real.log_rpow (by linarith) _

/-- **The lower exponent of discovery from a frequently small mean.** If at every slack `ε > 0` the
mean distinct count of `N` draws is at most `N^{γ+ε}` for infinitely many `N`, then almost surely
`liminf_N ln U(N) / ln N ≤ γ`. Here the draws are independent from one probability law, `U(N)` is
the number of distinct values among the first `N` of them, and `γ ≥ 0`. -/
theorem ae_liminf_log_distinctCountUpto_le (P : Measure T) [IsProbabilityMeasure P] {γ : ℝ}
    (hγ : 0 ≤ γ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) ≤ (N : ℝ) ^ (γ + ε)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      liminf (fun N : ℕ => Real.log (distinctCountUpto N ω) / Real.log N) atTop ≤ γ := by
  have key : ∀ n : ℕ, ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), ∃ᶠ N : ℕ in atTop,
      Real.log (distinctCountUpto N ω) / Real.log N ≤ γ + 2 * (1 / ((n : ℝ) + 1)) :=
    fun n => ae_frequently_log_distinctCountUpto_div_le P hγ (by positivity) (h _ (by positivity))
  rw [← ae_all_iff] at key
  filter_upwards [key] with ω hω
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hb : IsBoundedUnder (· ≥ ·) atTop
      (fun N : ℕ => Real.log (distinctCountUpto N ω) / Real.log N) :=
    isBoundedUnder_of_eventually_ge (a := 0) ((eventually_ge_atTop 2).mono fun N hN =>
      zero_le_log_distinctCountUpto_div ω hN)
  refine (liminf_le_of_frequently_le (hω n) hb).trans ?_
  linarith

end ProbabilityTheory.Occupancy
