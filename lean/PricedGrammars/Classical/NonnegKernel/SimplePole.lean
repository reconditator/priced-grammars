/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.NonnegKernel.Subinvariant
public import PricedGrammars.Classical.NonnegKernel.WeightedTabooSeries
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# The simple pole of the weighted potential series at a recurrent state

Let `K` be a nonnegative kernel on a type `ι`, `o` a state, `d : ι → [0, ∞]` a weight and
`P_i(z) = ∑ₙ (K ^ n • d)(i) zⁿ` the weighted series of the powers from `i`. Split at the first
entrance to `o`, `P_i = T_i + F_io · P_o`, with `T_i(z) = ∑ₙ (K_{¬o} ^ n • d)(i) zⁿ` the taboo
series from `i` and `F_io` the first-passage series; at `o` the last visit gives
`P_o = (1 - F_oo)⁻¹ · B_o`, `B_o = T_o` the weighted taboo series at `o`. When the first-return
series equals `1` at a finite point `z₀` (the state is recurrent at rate `1/z₀`) and `B_o(z₀)` is
finite, `P_o` has a simple pole at `z₀`: `(z₀ - z) · P_o(z) → B_o(z₀) / F_oo′(z₀)` as `z ↑ z₀`, and
at every state `i` with `T_i(z₀)` and `F_io(z₀)` finite,
`(z₀ - z) · P_i(z) → F_io(z₀) · B_o(z₀) / F_oo′(z₀)`. When `B_o(z₀) ≠ 0`, the residue at `o` is zero
exactly when the derivative `F_oo′(z₀)` is infinite (the null case).

## Main results

* `NonnegKernel.mk_pow_smul_apply_eq_add_firstPassageSeries_mul` — the first-entrance split
  `P_i = T_i + F_io · P_o`, for every kernel, state and weight.
* `NonnegKernel.tendsto_sub_mul_evalENNReal_mk_pow_smul_apply_self` — the simple pole at `o`:
  `F_oo(z₀) = 1`, `z₀ < ∞`, `B_o(z₀) < ∞`.
* `NonnegKernel.tendsto_sub_mul_evalENNReal_mk_pow_smul_apply` — the simple pole at `i`, under
  the same hypotheses and `T_i(z₀) < ∞`, `F_io(z₀) < ∞`; the limit is
  `firstPassageVector K o z₀ i · B_o(z₀) / F_oo′(z₀)` (the first-passage vector is `1` at `o`).
* `NonnegKernel.IsIrreducible.evalENNReal_taboo_series_ne_top` — on an irreducible kernel, a
  weighted taboo series at `o` finite at a point `z₀ ≠ 0` makes the taboo series from every state
  finite there.
* `NonnegKernel.inv_le_evalENNReal_derivative_firstReturnSeries` — `F_oo′(z₀) ≥ 1/z₀` when
  `F_oo(z₀) = 1`.

## Modeling decisions

* Values lie in `[0, ∞]`; the residue `B_o(z₀) / F_oo′(z₀)` uses the division of `[0, ∞]`, so it is
  `0` when the derivative is infinite. The derivative is Mathlib's `PowerSeries.derivative`.
* No irreducibility is assumed in the pole statements; it enters only to make the taboo series
  from other states finite.

## Scope

* The pole is read from the left of `z₀` only; nothing is claimed beyond `z₀`.
* At a transient state (`F_oo(z₀) < 1` for every finite `z₀`) there is no pole of this kind and
  nothing is stated.

## References

W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley
1968, ch. XIII; E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981,
ch. 6.

## Tags

nonnegative kernel, renewal, simple pole, first passage, last exit, R-positive, R-null
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter Set PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **The first-entrance split of the weighted series of the powers**: `P_i = T_i + F_io · P_o`,
where `P_i` is the weighted series of the powers from `i`, `T_i` the weighted series of the taboo
kernel at `o` from `i` and `F_io` the first-passage series from `i` to `o`, for every kernel, states
`o`, `i` and weight. -/
theorem mk_pow_smul_apply_eq_add_firstPassageSeries_mul (K : NonnegKernel ι) (o i : ι)
    (y : ι → ℝ≥0∞) :
    (PowerSeries.mk fun n => (K ^ n • y) i) = (PowerSeries.mk fun n => (taboo K {o} ^ n • y) i) +
      firstPassageSeries K o i * PowerSeries.mk fun n => (K ^ n • y) o := by
  ext n
  rw [map_add, coeff_mk, coeff_mk, pow_smul_eq_firstEntrance K o y n, Pi.add_apply,
    Finset.sum_apply, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (firstPassageSeries K o i) *
      coeff q (PowerSeries.mk fun n => (K ^ n • y) o)),
    Finset.sum_range_succ', coeff_zero_firstPassageSeries, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_column, coeff_succ_firstPassageSeries, coeff_mk,
    show n - (k + 1) = n - 1 - k by omega]

/-- A series `f` with no constant term grows at least linearly: `f(z) · z₀ ≤ z · f(z₀)` for
`z ≤ z₀`. -/
theorem evalENNReal_mul_le_mul_evalENNReal {f : PowerSeries ℝ≥0∞} (hf : coeff 0 f = 0)
    {z z₀ : ℝ≥0∞} (hz : z ≤ z₀) : evalENNReal f z * z₀ ≤ z * evalENNReal f z₀ := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rcases n with _ | n
  · simp [hf]
  · calc coeff (n + 1) f * z ^ (n + 1) * z₀ = z * (coeff (n + 1) f * (z ^ n * z₀)) := by ring
      _ ≤ z * (coeff (n + 1) f * (z₀ ^ n * z₀)) := by gcongr
      _ = z * (coeff (n + 1) f * z₀ ^ (n + 1)) := by rw [pow_succ]

/-- At a point `z₀` where the first-return series is `1`, its derivative is at least `1/z₀`. -/
theorem inv_le_evalENNReal_derivative_firstReturnSeries {K : NonnegKernel ι} {o : ι}
    {z₀ : ℝ≥0∞} (hF : evalENNReal (firstReturnSeries K o) z₀ = 1) :
    z₀⁻¹ ≤ evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀ := by
  rcases eq_or_ne z₀ ⊤ with rfl | hz₀
  · simp
  have h0 : z₀ ≠ 0 := ne_zero_of_evalENNReal_firstReturnSeries_eq_one hF
  have : (𝓝[<] z₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  refine ge_of_tendsto
    (tendsto_evalENNReal_sub_div_sub _ hz₀ (by rw [hF]; exact ENNReal.one_ne_top)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hlin := evalENNReal_mul_le_mul_evalENNReal (coeff_zero_firstPassageSeries K o o) hz.le
  rw [← firstReturnSeries, hF, mul_one] at hlin
  rw [hF, ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hz).ne')
    (Or.inl (ENNReal.sub_ne_top hz₀))]
  calc z₀⁻¹ * (z₀ - z) = 1 - z₀⁻¹ * z := by
        rw [ENNReal.mul_sub (fun _ _ => ENNReal.inv_ne_top.2 h0), ENNReal.inv_mul_cancel h0 hz₀]
    _ ≤ 1 - evalENNReal (firstReturnSeries K o) z := by
        gcongr
        calc evalENNReal (firstReturnSeries K o) z
            = evalENNReal (firstReturnSeries K o) z * z₀ * z₀⁻¹ := by
              rw [mul_assoc, ENNReal.mul_inv_cancel h0 hz₀, mul_one]
          _ ≤ z * z₀⁻¹ := by gcongr
          _ = z₀⁻¹ * z := mul_comm _ _

/-- **The simple pole at a recurrent state**: if the first-return series at `o` equals `1` at a
finite `z₀` and the weighted taboo series at `o` is finite there, then
`(z₀ - z) · ∑ₙ (K ^ n • d)(o) zⁿ → B_o(z₀) / F_oo′(z₀)` as `z ↑ z₀`. Here `K` is the kernel, `d` the
weight, `F_oo` the first-return series and `B_o` the weighted taboo series. -/
theorem tendsto_sub_mul_evalENNReal_mk_pow_smul_apply_self (K : NonnegKernel ι) (o : ι)
    (d : ι → ℝ≥0∞) {z₀ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤)
    (hF : evalENNReal (firstReturnSeries K o) z₀ = 1)
    (hB : evalENNReal (weightedTabooSeries K o d) z₀ ≠ ⊤) :
    Tendsto (fun z => (z₀ - z) * evalENNReal (PowerSeries.mk fun n => (K ^ n • d) o) z)
      (𝓝[<] z₀) (𝓝 (evalENNReal (weightedTabooSeries K o d) z₀ /
        evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀)) := by
  have h0 : z₀ ≠ 0 := ne_zero_of_evalENNReal_firstReturnSeries_eq_one hF
  have hD := tendsto_evalENNReal_sub_div_sub (firstReturnSeries K o) hz₀ (by rw [hF]; simp)
  rw [hF] at hD
  have hder : evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀ ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.inv_pos.2 hz₀)
      (inv_le_evalENNReal_derivative_firstReturnSeries hF)).ne'
  have hlim := ENNReal.Tendsto.div (tendsto_evalENNReal_nhdsLT (weightedTabooSeries K o d) z₀)
    (Or.inr hder) hD (Or.inr hB)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hlin := evalENNReal_mul_le_mul_evalENNReal (coeff_zero_firstPassageSeries K o o) hz.le
  rw [← firstReturnSeries, hF, mul_one] at hlin
  have hF1 : evalENNReal (firstReturnSeries K o) z < 1 := by
    by_contra hge
    have : z₀ ≤ z := by
      calc z₀ = 1 * z₀ := (one_mul _).symm
        _ ≤ evalENNReal (firstReturnSeries K o) z * z₀ := by gcongr; exact not_lt.1 hge
        _ ≤ z := hlin
    exact absurd hz (not_lt.2 this)
  have hne0 : 1 - evalENNReal (firstReturnSeries K o) z ≠ 0 := (tsub_pos_of_lt hF1).ne'
  have hnetop : 1 - evalENNReal (firstReturnSeries K o) z ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [evalENNReal_mk_pow_smul_apply, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hne0) (Or.inl hnetop), inv_inv]
  ring

/-- **The simple pole at every state**: if the first-return series `F_oo` at `o` equals `1` at a
finite `z₀`, and the weighted taboo series `B_o` at `o`, the weighted taboo series from `i` and the
first-passage series from `i` to `o` are finite at `z₀`, then
`(z₀ - z) · ∑ₙ (K ^ n • d)(i) zⁿ → firstPassageVector K o z₀ i · B_o(z₀) / F_oo′(z₀)` as `z ↑ z₀`.
Here `K` is the kernel and `d` the weight. -/
theorem tendsto_sub_mul_evalENNReal_mk_pow_smul_apply (K : NonnegKernel ι) (o : ι)
    (d : ι → ℝ≥0∞) {z₀ : ℝ≥0∞} (hz₀ : z₀ ≠ ⊤)
    (hF : evalENNReal (firstReturnSeries K o) z₀ = 1)
    (hB : evalENNReal (weightedTabooSeries K o d) z₀ ≠ ⊤) (i : ι)
    (hT : evalENNReal (PowerSeries.mk fun n => (taboo K {o} ^ n • d) i) z₀ ≠ ⊤)
    (hFi : evalENNReal (firstPassageSeries K o i) z₀ ≠ ⊤) :
    Tendsto (fun z => (z₀ - z) * evalENNReal (PowerSeries.mk fun n => (K ^ n • d) i) z)
      (𝓝[<] z₀) (𝓝 (firstPassageVector K o z₀ i * (evalENNReal (weightedTabooSeries K o d) z₀ /
        evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀))) := by
  classical
  have hpole := tendsto_sub_mul_evalENNReal_mk_pow_smul_apply_self K o d hz₀ hF hB
  by_cases hio : i = o
  · subst hio
    rw [firstPassageVector_self, one_mul]
    exact hpole
  rw [firstPassageVector_of_ne K hio]
  have hder : evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀ ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.inv_pos.2 hz₀)
      (inv_le_evalENNReal_derivative_firstReturnSeries hF)).ne'
  have hres : evalENNReal (weightedTabooSeries K o d) z₀ /
      evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) z₀ ≠ ⊤ :=
    ENNReal.div_ne_top hB hder
  have hsub : Tendsto (fun z => z₀ - z) (𝓝[<] z₀) (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_id (x := 𝓝 z₀)) (Or.inl hz₀)
    rw [tsub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := ENNReal.Tendsto.mul hsub (Or.inr hT)
    (tendsto_evalENNReal_nhdsLT (PowerSeries.mk fun n => (taboo K {o} ^ n • d) i) z₀)
    (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at h1
  have h2 := ENNReal.Tendsto.mul (tendsto_evalENNReal_nhdsLT (firstPassageSeries K o i) z₀)
    (Or.inr hres) hpole (Or.inr hFi)
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [mk_pow_smul_apply_eq_add_firstPassageSeries_mul K o i d, evalENNReal_add, evalENNReal_mul]
  ring

/-- **The taboo series from every state is finite** on an irreducible kernel, when the weighted
taboo series at `o` is finite at a point `z₀ ≠ 0`. -/
theorem IsIrreducible.evalENNReal_taboo_series_ne_top {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (d : ι → ℝ≥0∞) {z₀ : ℝ≥0∞} (hz₀ : z₀ ≠ 0)
    (hB : evalENNReal (weightedTabooSeries K o d) z₀ ≠ ⊤) (i : ι) :
    evalENNReal (PowerSeries.mk fun n => (taboo K {o} ^ n • d) i) z₀ ≠ ⊤ := by
  obtain ⟨m, hm⟩ := hK.exists_taboo_pow_ne_zero o i
  set c := (taboo K {o} ^ m) o i * z₀ ^ m
  have hc0 : c ≠ 0 := mul_ne_zero hm (pow_ne_zero m hz₀)
  have hle : c * evalENNReal (PowerSeries.mk fun n => (taboo K {o} ^ n • d) i) z₀ ≤
      evalENNReal (weightedTabooSeries K o d) z₀ := by
    rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
    calc ∑' n, c * (coeff n (PowerSeries.mk fun n => (taboo K {o} ^ n • d) i) * z₀ ^ n)
        ≤ ∑' n, (taboo K {o} ^ (n + m) • d) o * z₀ ^ (n + m) := ENNReal.tsum_le_tsum fun n => by
          rw [coeff_mk, pow_add z₀ n m]
          calc c * ((taboo K {o} ^ n • d) i * z₀ ^ n)
              = (taboo K {o} ^ m) o i * (taboo K {o} ^ n • d) i * (z₀ ^ n * z₀ ^ m) := by ring
            _ ≤ (taboo K {o} ^ (n + m) • d) o * (z₀ ^ n * z₀ ^ m) := by
              gcongr
              exact pow_apply_mul_le_pow_add_smul (taboo K {o}) d m n o i
      _ ≤ ∑' n, coeff n (weightedTabooSeries K o d) * z₀ ^ n := by
          simp only [coeff_weightedTabooSeries]
          exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective m)
            (fun n => (taboo K {o} ^ n • d) o * z₀ ^ n)
  intro htop
  rw [htop, ENNReal.mul_top hc0, top_le_iff] at hle
  exact hB hle

end NonnegKernel
