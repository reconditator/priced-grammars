/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian

/-!
# The ratio Abelian theorem at infinity

For series `a`, `b` with coefficients in `[0, ∞]` whose value is finite at every finite point (an
infinite radius), and with infinitely many nonzero coefficients of `a`, a limit of the coefficient
ratios `coeff k b / coeff k a → L ∈ [0, ∞]` carries over to the values: `b(z) / a(z) → L` as
`z → ∞`. Without infinitely many nonzero coefficients the statement fails (`a = 1 + X`, `b = X`:
the ratios are eventually `0 / 0 = 0` while `b(z) / a(z) → 1`).

## Main results

* `PowerSeries.eventually_sum_range_mul_pow_le_mul_evalENNReal` — a polynomial of degree below `N`
  with finite coefficients is eventually at most `δ · a(z)` as `z → ∞`, for every `δ > 0`, when `a`
  has infinitely many nonzero coefficients.
* `PowerSeries.tendsto_evalENNReal_div_evalENNReal_nhdsLT_top` — the ratio Abelian theorem at
  `∞`: finite coefficients, `a` finite at every finite point, infinitely many nonzero
  coefficients of `a`, and `coeff k b / coeff k a → L` give `b(z) / a(z) → L` along `𝓝[<] ∞`.

## Modeling decisions

* The limit at infinity is along `𝓝[<] ∞` in `[0, ∞]`, the left neighbourhoods of `∞`; the
  coefficient ratio uses the division of `[0, ∞]` (`0 / 0 = 0`).

## Scope

* The hypothesis that infinitely many coefficients of `a` are nonzero cannot be dropped (the
  polynomial example above).
* Only nonnegative coefficients; no Tauberian converse.

## References

G. H. Hardy, *Divergent Series*, Oxford 1949, ch. VII.

## Tags

power series, Abelian theorem, ratio limit, entire series, nonnegative coefficients
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter Set

namespace PowerSeries

/-- **A polynomial is negligible at infinity against a series with infinitely many nonzero
coefficients**: for finite `e₀, …, e_{N-1}` and infinitely many nonzero coefficients of `a`,
`∑_{k<N} e_k z^k ≤ δ · a(z)` for every large finite `z`, for every `δ > 0`. -/
theorem eventually_sum_range_mul_pow_le_mul_evalENNReal (a : PowerSeries ℝ≥0∞) (e : ℕ → ℝ≥0∞)
    (he : ∀ k, e k ≠ ⊤) (N : ℕ) (hfreq : ∃ᶠ k in atTop, coeff k a ≠ 0) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) :
    ∀ᶠ z in 𝓝[<] (⊤ : ℝ≥0∞), ∑ k ∈ Finset.range N, e k * z ^ k ≤ δ * evalENNReal a z := by
  obtain ⟨m, hm, ham⟩ := (frequently_atTop.1 hfreq) (N + 1)
  set C := ∑ k ∈ Finset.range N, e k
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => he k
  have hda : δ * coeff m a ≠ 0 := mul_ne_zero hδ ham
  have hthr : max 1 (C / (δ * coeff m a)) < ⊤ :=
    max_lt ENNReal.one_lt_top (ENNReal.div_lt_top hC hda)
  filter_upwards [Ioo_mem_nhdsLT hthr] with z hz
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz.1.le
  have hzC : C ≤ δ * coeff m a * z := by
    have h := (le_max_right _ _).trans hz.1.le
    rwa [ENNReal.div_le_iff_le_mul (Or.inl hda) (Or.inr (one_pos.trans_le hz1).ne'),
      mul_comm] at h
  calc ∑ k ∈ Finset.range N, e k * z ^ k ≤ ∑ k ∈ Finset.range N, e k * z ^ N :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (Finset.mem_range.1 hk).le) zero_le
    _ = C * z ^ N := by rw [Finset.sum_mul]
    _ ≤ δ * coeff m a * z * z ^ N := by gcongr
    _ = δ * (coeff m a * z ^ (N + 1)) := by ring
    _ ≤ δ * (coeff m a * z ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by omega))
          zero_le) zero_le
    _ ≤ δ * evalENNReal a z := by gcongr; exact ENNReal.le_tsum m

/-- **The ratio Abelian theorem at infinity.** Let `a`, `b` have finite coefficients, `a` be finite
at every finite point and have infinitely many nonzero coefficients. If the coefficient ratios
`coeff k b / coeff k a` tend to `L ∈ [0, ∞]`, then `b(z) / a(z) → L` as `z → ∞`. -/
theorem tendsto_evalENNReal_div_evalENNReal_nhdsLT_top {a b : PowerSeries ℝ≥0∞} {L : ℝ≥0∞}
    (hacoeff : ∀ k, coeff k a ≠ ⊤) (hbcoeff : ∀ k, coeff k b ≠ ⊤)
    (hfin : ∀ z < ⊤, evalENNReal a z ≠ ⊤) (hfreq : ∃ᶠ k in atTop, coeff k a ≠ 0)
    (hlim : Tendsto (fun k => coeff k b / coeff k a) atTop (𝓝 L)) :
    Tendsto (fun z => evalENNReal b z / evalENNReal a z) (𝓝[<] ⊤) (𝓝 L) := by
  -- coefficient bounds read off a ratio
  have hup : ∀ {c : ℝ≥0∞} {k : ℕ}, c ≠ ⊤ → coeff k b / coeff k a ≤ c →
      coeff k b ≤ c * coeff k a := by
    intro c k hc h
    rcases eq_or_ne (coeff k a) 0 with h0 | h0
    · rw [h0] at h ⊢
      by_contra hb0
      rw [ENNReal.div_zero (by simpa using hb0)] at h
      exact hc (top_le_iff.1 h)
    · calc coeff k b = coeff k b / coeff k a * coeff k a :=
            (ENNReal.div_mul_cancel h0 (hacoeff k)).symm
        _ ≤ c * coeff k a := by gcongr
  have hlow : ∀ {c : ℝ≥0∞} {k : ℕ}, c ≤ coeff k b / coeff k a → c * coeff k a ≤ coeff k b := by
    intro c k h
    rcases eq_or_ne (coeff k a) 0 with h0 | h0
    · simp [h0]
    · calc c * coeff k a ≤ coeff k b / coeff k a * coeff k a := by gcongr
        _ = coeff k b := ENNReal.div_mul_cancel h0 (hacoeff k)
  -- the lower bound `(c - δ) a(z) ≤ b(z)` from `c a_k ≤ b_k` for `k ≥ N`
  have hlower : ∀ {c δ : ℝ≥0∞}, c ≠ ⊤ → δ ≠ 0 → (∀ᶠ k in atTop, c * coeff k a ≤ coeff k b) →
      ∀ᶠ z in 𝓝[<] (⊤ : ℝ≥0∞), (c - δ) * evalENNReal a z ≤ evalENNReal b z := by
    intro c δ hc hδ hev
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    filter_upwards [eventually_sum_range_mul_pow_le_mul_evalENNReal a (fun k => c * coeff k a)
      (fun k => ENNReal.mul_ne_top hc (hacoeff k)) N hfreq hδ, self_mem_nhdsWithin] with z hz hzt
    have hA := hfin z hzt
    have htail : ∑' k, c * (coeff (k + N) a * z ^ (k + N)) ≤ evalENNReal b z := by
      calc ∑' k, c * (coeff (k + N) a * z ^ (k + N))
          ≤ ∑' k, coeff (k + N) b * z ^ (k + N) := ENNReal.tsum_le_tsum fun k => by
            rw [← mul_assoc]
            gcongr
            exact hN (k + N) (by omega)
        _ ≤ evalENNReal b z := by
            rw [evalENNReal_eq_sum_add_tsum b N z]
            exact le_add_self
    have hsplit : c * evalENNReal a z = ∑ k ∈ Finset.range N, c * coeff k a * z ^ k +
        ∑' k, c * (coeff (k + N) a * z ^ (k + N)) := by
      rw [evalENNReal_eq_sum_add_tsum a N z, mul_add, Finset.mul_sum, ENNReal.tsum_mul_left]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have hcA : c * evalENNReal a z ≤ δ * evalENNReal a z + evalENNReal b z := by
      rw [hsplit]
      exact add_le_add hz htail
    rw [ENNReal.sub_mul (fun _ _ => hA)]
    exact tsub_le_iff_left.2 hcA
  rcases eq_or_ne L ⊤ with rfl | hL
  · rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hev : ∀ᶠ k in atTop, ((n : ℝ≥0∞) + 1 + 1) * coeff k a ≤ coeff k b :=
      (hlim.eventually (eventually_gt_nhds (by simp))).mono fun k hk => hlow hk.le
    filter_upwards [hlower (by simp) one_ne_zero hev, self_mem_nhdsWithin,
      Ioo_mem_nhdsLT ENNReal.zero_lt_top] with z hz hzt hz0
    obtain ⟨m, -, ham⟩ := (frequently_atTop.1 hfreq) 0
    have hA0 : evalENNReal a z ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2
      (mul_ne_zero ham (pow_ne_zero m hz0.1.ne'))) (ENNReal.le_tsum m)).ne'
    rw [ENNReal.add_sub_cancel_right ENNReal.one_ne_top] at hz
    refine lt_of_lt_of_le (ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero) ?_
    rwa [ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl (hfin z hzt))]
  · rw [ENNReal.tendsto_nhds hL]
    intro ε hε
    set η := min ε 1
    have hη0 : η ≠ 0 := (lt_min hε one_pos).ne'
    have hηt : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη0).ne'
    have hIcc := (ENNReal.tendsto_nhds hL).1 hlim (η / 2) (ENNReal.half_pos hη0)
    have hLη : L + η / 2 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hL, ENNReal.div_ne_top hηt two_ne_zero⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hIcc.mono fun k hk => hup hLη hk.2)
    obtain ⟨m, -, ham⟩ := (frequently_atTop.1 hfreq) 0
    filter_upwards [hlower (ne_top_of_le_ne_top hL tsub_le_self) hη2
      (hIcc.mono fun k hk => hlow hk.1), eventually_sum_range_mul_pow_le_mul_evalENNReal a
      (fun k => coeff k b) hbcoeff N hfreq hη2, self_mem_nhdsWithin,
      Ioo_mem_nhdsLT ENNReal.zero_lt_top] with z hzl hzh hzt hz0
    have hA := hfin z hzt
    have hA0 : evalENNReal a z ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2
      (mul_ne_zero ham (pow_ne_zero m hz0.1.ne'))) (ENNReal.le_tsum m)).ne'
    refine ⟨?_, ?_⟩
    · calc L - ε ≤ L - η := tsub_le_tsub_left (min_le_left _ _) _
        _ = L - η / 2 - η / 2 := by rw [tsub_tsub, ENNReal.add_halves]
        _ ≤ evalENNReal b z / evalENNReal a z := by
          rwa [ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hA)]
    · refine ENNReal.div_le_of_le_mul ?_
      calc evalENNReal b z = ∑ k ∈ Finset.range N, coeff k b * z ^ k +
            ∑' k, coeff (k + N) b * z ^ (k + N) := evalENNReal_eq_sum_add_tsum b N z
        _ ≤ η / 2 * evalENNReal a z + (L + η / 2) * evalENNReal a z := by
          refine add_le_add hzh ?_
          calc ∑' k, coeff (k + N) b * z ^ (k + N)
              ≤ ∑' k, (L + η / 2) * (coeff (k + N) a * z ^ (k + N)) :=
                ENNReal.tsum_le_tsum fun k => by
                  rw [← mul_assoc]
                  gcongr
                  exact hN (k + N) (by omega)
            _ = (L + η / 2) * ∑' k, coeff (k + N) a * z ^ (k + N) := ENNReal.tsum_mul_left
            _ ≤ (L + η / 2) * evalENNReal a z := by
                gcongr
                rw [evalENNReal_eq_sum_add_tsum a N z]
                exact le_add_self
        _ = (L + η / 2 + η / 2) * evalENNReal a z := by ring
        _ ≤ (L + ε) * evalENNReal a z := by
          rw [add_assoc, ENNReal.add_halves]
          gcongr
          exact min_le_left _ _

end PowerSeries
