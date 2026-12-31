/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Abelian theorems for power series with coefficients in `[0, ∞]`

For a series `f` with coefficients in `[0, ∞]` and a finite point `z₀`, this module reads the
behaviour of `f(z)` as `z ↑ z₀` from the coefficients: the value is continuous from the left, a
coefficient ratio passes to the ratio of the values at a point where the denominator diverges, and
the left difference quotient tends to the value of the formal derivative.

## Main results

* `PowerSeries.tendsto_evalENNReal_nhdsLT` — continuity from the left, with no hypothesis:
  `f(z) → f(z₀)` as `z ↑ z₀`, finite or `∞`; `PowerSeries.tendsto_evalENNReal_nhdsGT` —
  continuity from the right at `z₀` when `f` is finite at some `w > z₀`.
* `PowerSeries.evalENNReal_eq_add_mul_tsum` — the difference identity
  `f(w) = f(z) + (w - z) · ∑ₙ aₙ ∑_{i<n} zⁱ w^{n-1-i}` for `z ≤ w`, with no other hypothesis.
* `PowerSeries.tendsto_evalENNReal_sub_div_sub` — the left difference quotient
  `(f(z₀) - f(z)) / (z₀ - z)` tends to `f′(z₀) ∈ [0, ∞]`, the value at `z₀` of Mathlib's formal
  derivative, for `z₀` finite and `f(z₀)` finite.
* `PowerSeries.evalENNReal_derivative_ne_top_of_lt_radiusENNReal` — the derivative is finite
  below the radius, for finite coefficients;
  `PowerSeries.radiusENNReal_le_radiusENNReal_derivative`.
* `PowerSeries.tendsto_evalENNReal_div_evalENNReal_of_tendsto_coeff_div` — **the ratio Abelian
  theorem**: if `coeff k b / coeff k a → L ∈ [0, ∞]`, the coefficients are finite, `a` is finite
  below a finite `z₀` and `a(z₀) = ∞`, then `b(z) / a(z) → L` as `z ↑ z₀`;
  `PowerSeries.tendsto_evalENNReal_div_evalENNReal_of_not_convergesAtRadius` — the same at the
  radius of `a`, when `a` does not converge there.

## Modeling decisions

* The derivative is Mathlib's formal derivative `PowerSeries.derivative ℝ≥0∞ f`, evaluated by
  `PowerSeries.evalENNReal`: its value at `z` is `∑ₙ (n + 1) aₙ₊₁ zⁿ ∈ [0, ∞]`, and no separate
  object is introduced for it.
* The coefficient ratio uses the division of `[0, ∞]`: `0 / 0 = 0` and `b / 0 = ∞` for `b ≠ 0`,
  so a coefficient ratio tending to a finite limit forces `b` to vanish eventually where `a` does.
* Limits from the left are along `𝓝[<] z₀`; at `z₀ = 0` this filter is trivial.

## Scope

* The point `z₀` is finite in the difference-quotient and ratio limits: at `z₀ = ∞` the ratio
  statement fails for polynomials (`a = 1 + X`, `b = X`, all ratios eventually `0 / 0`, while
  `b / a → 1`).
* The ratio theorem needs `a(z₀) = ∞` (at a finite value the ratio tends to `b(z₀) / a(z₀)`,
  which no coefficient limit fixes) and finite coefficients of `b`; the second is used only for
  a finite limit `L`.
* Only nonnegative coefficients and real arguments; no Tauberian converse.

## References

G. H. Hardy, *Divergent Series*, Oxford 1949, ch. VII (Abelian theorems for power series);
W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley
1968, ch. XIII.

## Tags

power series, Abelian theorem, Abel summation, derivative, ratio limit, nonnegative coefficients
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter Set

namespace ENNReal

/-- The points below `z₀` have supremum `z₀`. -/
theorem iSup_coe_Iio_eq (z₀ : ℝ≥0∞) : ⨆ z : Iio z₀, (z : ℝ≥0∞) = z₀ := by
  refine le_antisymm (iSup_le fun z => z.2.le) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨d, hcd, hdz⟩ := exists_between hc
  exact hcd.trans_le (le_iSup (fun z : Iio z₀ => (z : ℝ≥0∞)) ⟨d, hdz⟩)

end ENNReal

namespace PowerSeries

/-! ## Continuity from the left -/

/-- **Continuity from the left** of the value: `f(z) → f(z₀)` as `z ↑ z₀`, finite or `∞`, with
no hypothesis. -/
theorem tendsto_evalENNReal_nhdsLT (a : PowerSeries ℝ≥0∞) (z₀ : ℝ≥0∞) :
    Tendsto (evalENNReal a) (𝓝[<] z₀) (𝓝 (evalENNReal a z₀)) := by
  rcases eq_or_ne z₀ 0 with rfl | hz₀
  · simp
  have : Nonempty (Iio z₀) := ⟨⟨0, pos_iff_ne_zero.2 hz₀⟩⟩
  have h := (evalENNReal_mono_right a).tendsto_nhdsLT z₀
  rwa [sSup_image', ← evalENNReal_iSup a (z := fun x : Iio z₀ => (x : ℝ≥0∞)) (fun x y h => h),
    ENNReal.iSup_coe_Iio_eq] at h

/-! ## The difference identity and the derivative -/

theorem pow_eq_add_mul_sum {z w : ℝ≥0∞} (hzw : z ≤ w) (n : ℕ) :
    w ^ n = z ^ n + (w - z) * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : ∑ i ∈ Finset.range (n + 1), z ^ i * w ^ (n + 1 - 1 - i) =
        w ^ n + z * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ]
        have : n + 1 - 1 - (i + 1) = n - 1 - i := by omega
        rw [this]
        ring
    rw [hS]
    calc w ^ (n + 1) = (z + (w - z)) * w ^ n := by
          rw [add_tsub_cancel_of_le hzw, pow_succ, mul_comm]
      _ = z * (z ^ n + (w - z) * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i)) +
            (w - z) * w ^ n := by rw [add_mul, ← ih]
      _ = z ^ (n + 1) +
            (w - z) * (w ^ n + z * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i)) := by
        ring

/-- **The difference identity**: for `z ≤ w`,
`f(w) = f(z) + (w - z) · ∑ₙ aₙ ∑_{i<n} zⁱ w^{n-1-i}`, with no other hypothesis. -/
theorem evalENNReal_eq_add_mul_tsum (f : PowerSeries ℝ≥0∞) {z w : ℝ≥0∞} (hzw : z ≤ w) :
    evalENNReal f w = evalENNReal f z +
      (w - z) * ∑' n, coeff n f * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [pow_eq_add_mul_sum hzw n]
  ring

theorem evalENNReal_derivative_eq_tsum (f : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    evalENNReal (derivative ℝ≥0∞ f) z =
      ∑' n, coeff n f * ∑ i ∈ Finset.range n, z ^ i * z ^ (n - 1 - i) := by
  rw [tsum_eq_zero_add' ENNReal.summable, evalENNReal_apply]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [coeff_derivative, Finset.sum_congr rfl fun i hi => (pow_add z i (n + 1 - 1 - i)).symm]
  rw [Finset.sum_congr rfl fun i hi => by
    rw [show i + (n + 1 - 1 - i) = n by have := Finset.mem_range.1 hi; omega]]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem tsum_coeff_mul_sum_mono (f : PowerSeries ℝ≥0∞) {z z' w w' : ℝ≥0∞} (hz : z ≤ z')
    (hw : w ≤ w') :
    ∑' n, coeff n f * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) ≤
      ∑' n, coeff n f * ∑ i ∈ Finset.range n, z' ^ i * w' ^ (n - 1 - i) :=
  ENNReal.tsum_le_tsum fun n => by gcongr

/-- **The derivative is finite below the radius**, for finite coefficients. -/
theorem evalENNReal_derivative_ne_top_of_lt_radiusENNReal {f : PowerSeries ℝ≥0∞}
    (hf : ∀ n, coeff n f ≠ ⊤) {z : ℝ≥0∞} (hz : z < radiusENNReal f) :
    evalENNReal (derivative ℝ≥0∞ f) z ≠ ⊤ := by
  obtain ⟨w, hzw, hwr⟩ := exists_between hz
  have hfw := evalENNReal_ne_top_of_lt_radiusENNReal hf hwr
  rw [evalENNReal_eq_add_mul_tsum f hzw.le] at hfw
  have hQ := (ENNReal.add_ne_top.1 hfw).2
  have hQ' : ∑' n, coeff n f * ∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.mul_top (tsub_pos_of_lt hzw).ne'] at hQ
    exact hQ rfl
  rw [evalENNReal_derivative_eq_tsum]
  exact ne_top_of_le_ne_top hQ' (tsum_coeff_mul_sum_mono f le_rfl hzw.le)

/-- The radius of the derivative is at least the radius of the series, for finite
coefficients. -/
theorem radiusENNReal_le_radiusENNReal_derivative {f : PowerSeries ℝ≥0∞}
    (hf : ∀ n, coeff n f ≠ ⊤) : radiusENNReal f ≤ radiusENNReal (derivative ℝ≥0∞ f) :=
  le_of_forall_lt fun _ hc => by
    obtain ⟨d, hcd, hd⟩ := exists_between hc
    exact hcd.trans_le (le_radiusENNReal_of_evalENNReal_ne_top
      (evalENNReal_derivative_ne_top_of_lt_radiusENNReal hf hd))

/-- **The left difference quotient tends to the derivative**: for `z₀` finite and `f(z₀)` finite,
`(f(z₀) - f(z)) / (z₀ - z) → f′(z₀) ∈ [0, ∞]` as `z ↑ z₀`. -/
theorem tendsto_evalENNReal_sub_div_sub (f : PowerSeries ℝ≥0∞) {z₀ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤)
    (hf : evalENNReal f z₀ ≠ ⊤) :
    Tendsto (fun z => (evalENNReal f z₀ - evalENNReal f z) / (z₀ - z)) (𝓝[<] z₀)
      (𝓝 (evalENNReal (derivative ℝ≥0∞ f) z₀)) := by
  rcases eq_or_ne z₀ 0 with rfl | h0
  · simp
  set Q : ℝ≥0∞ → ℝ≥0∞ := fun z =>
    ∑' n, coeff n f * ∑ i ∈ Finset.range n, z ^ i * z₀ ^ (n - 1 - i) with hQ
  have heq : ∀ z < z₀, (evalENNReal f z₀ - evalENNReal f z) / (z₀ - z) = Q z := by
    intro z hz
    have hid := evalENNReal_eq_add_mul_tsum f hz.le
    have hfz : evalENNReal f z ≠ ⊤ :=
      ne_top_of_le_ne_top hf (evalENNReal_mono_right f hz.le)
    rw [hid, ENNReal.add_sub_cancel_left hfz]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (tsub_pos_of_lt hz).ne' (ENNReal.sub_ne_top hz₀)
  have hmono : Monotone Q := fun z z' h => tsum_coeff_mul_sum_mono f h le_rfl
  have : Nonempty (Iio z₀) := ⟨⟨0, pos_iff_ne_zero.2 h0⟩⟩
  have hsup : ⨆ z : Iio z₀, Q z = Q z₀ := by
    simp only [hQ]
    rw [← ENNReal.tsum_iSup_of_monotone fun n z z' h => by gcongr]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.mul_iSup, ← ENNReal.finsetSum_iSup_of_monotone fun i z z' h => by gcongr]
    congr 2
    funext i
    rw [← ENNReal.iSup_mul, ← ENNReal.iSup_pow, ENNReal.iSup_coe_Iio_eq]
  have hlim : Tendsto Q (𝓝[<] z₀) (𝓝 (Q z₀)) := by
    have h := hmono.tendsto_nhdsLT z₀
    rwa [sSup_image', hsup] at h
  rw [evalENNReal_derivative_eq_tsum]
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun z hz => (heq z hz).symm)

/-- A finite value at a point `w` makes every coefficient finite, when `w ≠ 0`. -/
theorem coeff_ne_top_of_evalENNReal_ne_top {f : PowerSeries ℝ≥0∞} {w : ℝ≥0∞} (hw : w ≠ 0)
    (h : evalENNReal f w ≠ ⊤) (n : ℕ) : coeff n f ≠ ⊤ := by
  intro hn
  refine h (top_le_iff.1 ?_)
  calc ⊤ = coeff n f * w ^ n := by rw [hn, ENNReal.top_mul (pow_ne_zero n hw)]
    _ ≤ evalENNReal f w := ENNReal.le_tsum n

/-- **Continuity from the right below a finite value**: if `f(w) < ∞` and `z₀ < w`, then
`f(z) → f(z₀)` as `z ↓ z₀`. -/
theorem tendsto_evalENNReal_nhdsGT (f : PowerSeries ℝ≥0∞) {z₀ w : ℝ≥0∞} (hw : z₀ < w)
    (hfw : evalENNReal f w ≠ ⊤) :
    Tendsto (evalENNReal f) (𝓝[>] z₀) (𝓝 (evalENNReal f z₀)) := by
  have hid := evalENNReal_eq_add_mul_tsum f hw.le
  set Q := ∑' n, coeff n f * ∑ i ∈ Finset.range n, z₀ ^ i * w ^ (n - 1 - i)
  have hQ : Q ≠ ⊤ := by
    intro h
    rw [hid, h, ENNReal.mul_top (tsub_pos_of_lt hw).ne'] at hfw
    exact hfw (by simp)
  have hz₀ : z₀ ≠ ⊤ := ne_top_of_lt hw
  have hup : Tendsto (fun z => evalENNReal f z₀ + (z - z₀) * Q) (𝓝[>] z₀)
      (𝓝 (evalENNReal f z₀)) := by
    have h1 : Tendsto (fun z => z - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) :=
      ENNReal.Tendsto.sub tendsto_id tendsto_const_nhds (Or.inr hz₀)
    rw [tsub_self] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hQ)
    rw [zero_mul] at h2
    have h3 := (tendsto_const_nhds (x := evalENNReal f z₀)).add h2
    rw [add_zero] at h3
    exact tendsto_nhdsWithin_of_tendsto_nhds h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact evalENNReal_mono_right f (le_of_lt hz)
  · filter_upwards [Ioo_mem_nhdsGT hw] with z hz
    rw [evalENNReal_eq_add_mul_tsum f hz.1.le]
    gcongr
    exact tsum_coeff_mul_sum_mono f le_rfl hz.2.le

/-! ## The ratio Abelian theorem -/

theorem sum_range_coeff_mul_pow_le (a : PowerSeries ℝ≥0∞) (N : ℕ) {z z₀ : ℝ≥0∞} (hz : z ≤ z₀) :
    ∑ k ∈ Finset.range N, coeff k a * z ^ k ≤ ∑ k ∈ Finset.range N, coeff k a * z₀ ^ k := by
  gcongr

theorem sum_range_coeff_mul_pow_ne_top {a : PowerSeries ℝ≥0∞} (ha : ∀ k, coeff k a ≠ ⊤) (N : ℕ)
    {z₀ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤) : ∑ k ∈ Finset.range N, coeff k a * z₀ ^ k ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (ha k) (ENNReal.pow_ne_top hz₀)

theorem evalENNReal_eq_sum_add_tsum (a : PowerSeries ℝ≥0∞) (N : ℕ) (z : ℝ≥0∞) :
    evalENNReal a z = ∑ k ∈ Finset.range N, coeff k a * z ^ k +
      ∑' k, coeff (k + N) a * z ^ (k + N) := by
  rw [evalENNReal_apply, ← ENNReal.summable.sum_add_tsum_nat_add' (k := N)]

/-- An eventual upper bound `coeff k b ≤ c · coeff k a` gives, near a finite `z₀` at which `a`
diverges and for `b` with finite coefficients, the bound `b(z) / a(z) ≤ c + δ` for every `δ > 0`. -/
theorem eventually_evalENNReal_div_le {a b : PowerSeries ℝ≥0∞} {z₀ c δ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤)
    (hb : ∀ k, coeff k b ≠ ⊤) (ha : Tendsto (evalENNReal a) (𝓝[<] z₀) (𝓝 ⊤)) (hδ : δ ≠ 0)
    (hc : ∀ᶠ k in atTop, coeff k b ≤ c * coeff k a) :
    ∀ᶠ z in 𝓝[<] z₀, evalENNReal b z / evalENNReal a z ≤ c + δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  set C := ∑ k ∈ Finset.range N, coeff k b * z₀ ^ k
  have hC : C ≠ ⊤ := sum_range_coeff_mul_pow_ne_top hb N hz₀
  have hbig : ∀ᶠ z in 𝓝[<] z₀, C / δ + 1 < evalENNReal a z :=
    ha.eventually (eventually_gt_nhds
      (ENNReal.add_lt_top.2 ⟨(ENNReal.div_ne_top hC hδ).lt_top, ENNReal.one_lt_top⟩))
  filter_upwards [hbig, self_mem_nhdsWithin] with z hz hzz
  refine ENNReal.div_le_of_le_mul ?_
  have hpos : evalENNReal a z ≠ 0 := (lt_of_le_of_lt zero_le hz).ne'
  have hCδ : C ≤ δ * evalENNReal a z := by
    have h := (le_self_add).trans hz.le
    rwa [ENNReal.div_le_iff_le_mul (Or.inl hδ) (Or.inr hpos), mul_comm] at h
  have htail : ∑' k, coeff (k + N) b * z ^ (k + N) ≤ c * evalENNReal a z := by
    calc ∑' k, coeff (k + N) b * z ^ (k + N)
        ≤ ∑' k, c * (coeff (k + N) a * z ^ (k + N)) := ENNReal.tsum_le_tsum fun k => by
          rw [← mul_assoc]
          gcongr
          exact hN (k + N) (by omega)
      _ = c * ∑' k, coeff (k + N) a * z ^ (k + N) := ENNReal.tsum_mul_left
      _ ≤ c * evalENNReal a z := by
          gcongr
          rw [evalENNReal_eq_sum_add_tsum a N z]
          exact le_add_self
  calc evalENNReal b z = ∑ k ∈ Finset.range N, coeff k b * z ^ k +
        ∑' k, coeff (k + N) b * z ^ (k + N) := evalENNReal_eq_sum_add_tsum b N z
    _ ≤ C + c * evalENNReal a z := add_le_add (sum_range_coeff_mul_pow_le b N hzz.le) htail
    _ ≤ δ * evalENNReal a z + c * evalENNReal a z := by gcongr
    _ = (c + δ) * evalENNReal a z := by ring

/-- An eventual lower bound `c · coeff k a ≤ coeff k b`, `c` finite, gives, for `a` with finite
coefficients, near a finite `z₀` at which `a` diverges and below which `a` is finite, the bound
`c - δ ≤ b(z) / a(z)` for every `δ > 0`. -/
theorem eventually_le_evalENNReal_div {a b : PowerSeries ℝ≥0∞} {z₀ c δ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤)
    (hacoeff : ∀ k, coeff k a ≠ ⊤) (hfin : ∀ z < z₀, evalENNReal a z ≠ ⊤)
    (ha : Tendsto (evalENNReal a) (𝓝[<] z₀) (𝓝 ⊤)) (hc' : c ≠ ⊤) (hδ : δ ≠ 0)
    (hc : ∀ᶠ k in atTop, c * coeff k a ≤ coeff k b) :
    ∀ᶠ z in 𝓝[<] z₀, c - δ ≤ evalENNReal b z / evalENNReal a z := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  set C := ∑ k ∈ Finset.range N, coeff k a * z₀ ^ k
  have hC : C ≠ ⊤ := sum_range_coeff_mul_pow_ne_top hacoeff N hz₀
  have hM : C + (c * C / δ + 1) < ⊤ := ENNReal.add_lt_top.2 ⟨hC.lt_top, ENNReal.add_lt_top.2
    ⟨(ENNReal.div_ne_top (ENNReal.mul_ne_top hc' hC) hδ).lt_top, ENNReal.one_lt_top⟩⟩
  have hbig : ∀ᶠ z in 𝓝[<] z₀, C + (c * C / δ + 1) < evalENNReal a z :=
    ha.eventually (eventually_gt_nhds hM)
  filter_upwards [hbig, self_mem_nhdsWithin] with z hz hzz
  rcases lt_or_ge c δ with hcδ | hδc
  · rw [tsub_eq_zero_of_le hcδ.le]
    exact zero_le
  set T := ∑' k, coeff (k + N) a * z ^ (k + N)
  have hsplit : evalENNReal a z ≤ C + T := by
    rw [evalENNReal_eq_sum_add_tsum a N z]
    exact add_le_add_left (sum_range_coeff_mul_pow_le a N hzz.le) _
  have hT1 : c * C / δ + 1 ≤ T :=
    (ENNReal.add_le_add_iff_left hC).1 (hz.le.trans hsplit)
  have hT0 : T ≠ 0 := (zero_lt_one.trans_le (le_add_self.trans hT1)).ne'
  have hcC : c * C ≤ δ * T := by
    have h := le_self_add.trans hT1
    rw [ENNReal.div_le_iff_le_mul (Or.inl hδ) (Or.inr hT0)] at h
    rwa [mul_comm δ]
  have hTb : c * T ≤ evalENNReal b z := by
    calc c * T = ∑' k, c * (coeff (k + N) a * z ^ (k + N)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k, coeff (k + N) b * z ^ (k + N) := ENNReal.tsum_le_tsum fun k => by
          rw [← mul_assoc]
          gcongr
          exact hN (k + N) (by omega)
      _ ≤ evalENNReal b z := by
          rw [evalENNReal_eq_sum_add_tsum b N z]
          exact le_add_self
  have hpos : evalENNReal a z ≠ 0 := (lt_of_le_of_lt zero_le hz).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl (hfin z hzz))]
  calc (c - δ) * evalENNReal a z ≤ (c - δ) * (C + T) := by gcongr
    _ = (c - δ) * C + (c - δ) * T := mul_add _ _ _
    _ ≤ c * C + (c - δ) * T := by gcongr; exact tsub_le_self
    _ ≤ δ * T + (c - δ) * T := by gcongr
    _ = c * T := by rw [← add_mul, add_tsub_cancel_of_le hδc]
    _ ≤ evalENNReal b z := hTb

/-- **The ratio Abelian theorem.** Let `a`, `b` have finite coefficients, `z₀` be finite, `a` be
finite below `z₀` and `a(z₀) = ∞`. If the coefficient ratios `coeff k b / coeff k a` tend to
`L ∈ [0, ∞]`, then `b(z) / a(z) → L` as `z ↑ z₀`. -/
theorem tendsto_evalENNReal_div_evalENNReal_of_tendsto_coeff_div {a b : PowerSeries ℝ≥0∞}
    {z₀ L : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤) (hacoeff : ∀ k, coeff k a ≠ ⊤)
    (hbcoeff : ∀ k, coeff k b ≠ ⊤) (hfin : ∀ z < z₀, evalENNReal a z ≠ ⊤)
    (htop : evalENNReal a z₀ = ⊤)
    (hlim : Tendsto (fun k => coeff k b / coeff k a) atTop (𝓝 L)) :
    Tendsto (fun z => evalENNReal b z / evalENNReal a z) (𝓝[<] z₀) (𝓝 L) := by
  have ha : Tendsto (evalENNReal a) (𝓝[<] z₀) (𝓝 ⊤) := by
    simpa [htop] using tendsto_evalENNReal_nhdsLT a z₀
  -- the coefficient bounds read off a ratio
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
  have hlow : ∀ {c : ℝ≥0∞} {k : ℕ}, c ≤ coeff k b / coeff k a →
      c * coeff k a ≤ coeff k b := by
    intro c k h
    rcases eq_or_ne (coeff k a) 0 with h0 | h0
    · simp [h0]
    · calc c * coeff k a ≤ coeff k b / coeff k a * coeff k a := by gcongr
        _ = coeff k b := ENNReal.div_mul_cancel h0 (hacoeff k)
  rcases eq_or_ne L ⊤ with rfl | hL
  · rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    have hev : ∀ᶠ k in atTop, ((n : ℝ≥0∞) + 1 + 1) * coeff k a ≤ coeff k b :=
      (hlim.eventually (eventually_gt_nhds (by simp))).mono fun k hk => hlow hk.le
    filter_upwards [eventually_le_evalENNReal_div hz₀ hacoeff hfin ha (by simp) one_ne_zero
      hev] with z hz
    refine lt_of_lt_of_le ?_ hz
    rw [ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    exact ENNReal.lt_add_right (ENNReal.natCast_ne_top n) one_ne_zero
  · rw [ENNReal.tendsto_nhds hL]
    intro ε hε
    set η := min ε 1
    have hη0 : η ≠ 0 := (lt_min hε one_pos).ne'
    have hηt : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη0).ne'
    have hIcc := (ENNReal.tendsto_nhds hL).1 hlim (η / 2) (ENNReal.half_pos hη0)
    have hLη : L + η / 2 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hL, ENNReal.div_ne_top hηt two_ne_zero⟩
    have hevu : ∀ᶠ k in atTop, coeff k b ≤ (L + η / 2) * coeff k a :=
      hIcc.mono fun k hk => hup hLη hk.2
    have hevl : ∀ᶠ k in atTop, (L - η / 2) * coeff k a ≤ coeff k b :=
      hIcc.mono fun k hk => hlow hk.1
    filter_upwards [eventually_evalENNReal_div_le hz₀ hbcoeff ha hη2 hevu,
      eventually_le_evalENNReal_div hz₀ hacoeff hfin ha
        (ne_top_of_le_ne_top hL tsub_le_self) hη2 hevl] with z hzu hzl
    refine ⟨?_, ?_⟩
    · calc L - ε ≤ L - η := tsub_le_tsub_left (min_le_left _ _) _
        _ = L - η / 2 - η / 2 := by rw [tsub_tsub, ENNReal.add_halves]
        _ ≤ _ := hzl
    · calc _ ≤ L + η / 2 + η / 2 := hzu
        _ = L + η := by rw [add_assoc, ENNReal.add_halves]
        _ ≤ L + ε := by gcongr; exact min_le_left _ _

/-- **The ratio Abelian theorem at the radius**: for finite coefficients, a finite radius of `a`
at which `a` does not converge, and coefficient ratios `coeff k b / coeff k a → L ∈ [0, ∞]`,
`b(z) / a(z) → L` as `z` increases to the radius of `a`. -/
theorem tendsto_evalENNReal_div_evalENNReal_of_not_convergesAtRadius {a b : PowerSeries ℝ≥0∞}
    {L : ℝ≥0∞} (hacoeff : ∀ k, coeff k a ≠ ⊤) (hbcoeff : ∀ k, coeff k b ≠ ⊤)
    (hr : radiusENNReal a ≠ ⊤) (hnc : ¬ ConvergesAtRadius a)
    (hlim : Tendsto (fun k => coeff k b / coeff k a) atTop (𝓝 L)) :
    Tendsto (fun z => evalENNReal b z / evalENNReal a z) (𝓝[<] radiusENNReal a) (𝓝 L) :=
  tendsto_evalENNReal_div_evalENNReal_of_tendsto_coeff_div hr hacoeff hbcoeff
    (fun _ hz => evalENNReal_ne_top_of_lt_radiusENNReal hacoeff hz) (not_not.1 hnc) hlim

end PowerSeries
