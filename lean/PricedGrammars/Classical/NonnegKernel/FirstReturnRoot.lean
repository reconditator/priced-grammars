/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.NonnegKernel.GlobalRate

/-!
# Locating the convergence norm from the first-return series

For a nonnegative kernel `K` on any index type and a state `o`, the convergence parameter
`R = 1/ρ` (`ρ` the convergence norm `NonnegKernel.convergenceNorm K o`) is located by the
first-return series `F_oo(z) = Σ_n f_n zⁿ` alone. If `F_oo(z*) = 1` at some point `z*`, then
`R = z*`, so `ρ = 1/z*`, and the state is R-recurrent; it is R-positive when `F_oo` is finite at
some point beyond `z*` (in particular when `z*` lies strictly inside the radius of `F_oo`). If
instead `F_oo` stays below one at its own radius `r`, then `R = r` and the state is R-transient.

## Main results

* `PowerSeries.evalENNReal_mul_le_of_coeff_zero` — a series with no constant term satisfies
  `a(t·z) ≤ t·a(z)` for `t ≤ 1`.
* `PowerSeries.tsum_natCast_mul_coeff_mul_pow_ne_top` — for `z < w` with `a(w) < ∞`, the
  derivative series `Σ_n n·aₙ·zⁿ` is finite.
* `NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one` — `F_oo(z*) = 1`
  gives `ρ = z*⁻¹`; no other hypothesis.
* `NonnegKernel.isRRecurrent_of_evalENNReal_firstReturnSeries_eq_one` — then `o` is R-recurrent.
* `NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one` — and R-positive when
  `F_oo(w) < ∞` for some `w > z*`; `NonnegKernel.isRPositive_of_lt_radiusENNReal` — when `z*` is
  below the radius of `F_oo`.
* `NonnegKernel.convergenceNorm_eq_inv_radiusENNReal_of_evalENNReal_lt_one` — `F_oo(r) < 1` at the
  radius `r` of `F_oo` gives `ρ = r⁻¹`; `NonnegKernel.isRTransient_of_evalENNReal_lt_one` — and
  R-transience.

## Modeling decisions

* Entries, series and points are in `[0, ∞]`; the kernel may have infinite entries and rows.
* Both locations read the renewal identity `P_oo = Σ_k F_ooᵏ`
  (`NonnegKernel.evalENNReal_transitionSeries_self`) against the radius of the transition series,
  the inverse convergence norm (`NonnegKernel.radiusENNReal_transitionSeries`).

## Scope

* A first-return series that reaches one only by jumping (finite and below one at its radius, then
  infinite) is the transient case. `F_oo(1/ρ) ≤ 1` always
  (`NonnegKernel.evalENNReal_firstReturnSeries_le_one`); the dichotomy of the two cases is not
  stated here.
* R-positivity is given by a sufficient condition; R-nullity is not characterised here.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.1.

## Tags

nonnegative kernel, first return, renewal, convergence parameter, R-recurrent, R-positive,
R-transient
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PowerSeries

/-- **A series without constant term is at most linear under contraction**: for `t ≤ 1`,
`a(t·z) ≤ t·a(z)`. -/
theorem evalENNReal_mul_le_of_coeff_zero {a : PowerSeries ℝ≥0∞} (ha : coeff 0 a = 0)
    {t : ℝ≥0∞} (ht : t ≤ 1) (z : ℝ≥0∞) : evalENNReal a (t * z) ≤ t * evalENNReal a z := by
  rw [evalENNReal_apply, evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ha, zero_mul, zero_mul, mul_zero]
  · calc coeff n a * (t * z) ^ n = t ^ n * (coeff n a * z ^ n) := by ring
      _ ≤ t * (coeff n a * z ^ n) := mul_le_mul' (pow_le_of_le_one zero_le ht hn.ne') le_rfl

/-- `n·tⁿ ≤ (1 − t)⁻¹` in `[0, ∞]`. -/
theorem natCast_mul_pow_le_inv (t : ℝ≥0∞) (n : ℕ) : (n : ℝ≥0∞) * t ^ n ≤ (1 - t)⁻¹ := by
  rcases le_or_gt t 1 with ht | ht
  · calc (n : ℝ≥0∞) * t ^ n = ∑ k ∈ Finset.range n, t ^ n := by simp
      _ ≤ ∑ k ∈ Finset.range n, t ^ k :=
          Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one zero_le ht
            (Finset.mem_range.1 hk).le
      _ ≤ ∑' k, t ^ k := ENNReal.sum_le_tsum _
      _ = (1 - t)⁻¹ := ENNReal.tsum_geometric t
  · rw [tsub_eq_zero_of_le ht.le, ENNReal.inv_zero]
    exact le_top

/-- **The derivative series below a point of finiteness**: for `z < w` with `a(w) < ∞`,
`Σ_n n·aₙ·zⁿ < ∞`. -/
theorem tsum_natCast_mul_coeff_mul_pow_ne_top {a : PowerSeries ℝ≥0∞} {z w : ℝ≥0∞} (hzw : z < w)
    (hw : evalENNReal a w ≠ ⊤) : ∑' n : ℕ, (n : ℝ≥0∞) * coeff n a * z ^ n ≠ ⊤ := by
  obtain ⟨v, hzv, hvw⟩ := exists_between hzw
  have hv0 : v ≠ 0 := (zero_le.trans_lt hzv).ne'
  have hvt : v ≠ ⊤ := hvw.ne_top
  have hv : evalENNReal a v ≠ ⊤ :=
    ne_top_of_le_ne_top hw (evalENNReal_mono_right a hvw.le)
  set t := z / v with ht
  have ht1 : t < 1 := (ENNReal.div_lt_iff (Or.inl hv0) (Or.inl hvt)).2 (by rwa [one_mul])
  have hzt : z = t * v := (ENNReal.div_mul_cancel hv0 hvt).symm
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ht1).ne')
    hv) ?_
  rw [evalENNReal_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [hzt, mul_pow]
  calc (n : ℝ≥0∞) * coeff n a * (t ^ n * v ^ n)
      = ((n : ℝ≥0∞) * t ^ n) * (coeff n a * v ^ n) := by ring
    _ ≤ (1 - t)⁻¹ * (coeff n a * v ^ n) := by gcongr; exact natCast_mul_pow_le_inv t n

end PowerSeries

namespace NonnegKernel

open PowerSeries

variable {ι : Type*}

/-- A point where the first-return series equals one is not `0`. -/
theorem ne_zero_of_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι} {o : ι}
    {z : ℝ≥0∞} (hz : evalENNReal (firstReturnSeries K o) z = 1) : z ≠ 0 := by
  rintro rfl
  rw [evalENNReal_zero_right, firstReturnSeries, coeff_zero_firstPassageSeries] at hz
  exact zero_ne_one hz

theorem ne_top_of_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι} {o : ι}
    {z : ℝ≥0∞} (hz : evalENNReal (firstReturnSeries K o) z = 1) : z ≠ ⊤ := by
  rintro rfl
  have hterm : ∀ n, coeff n (firstReturnSeries K o) * ⊤ ^ n = 0 := by
    intro n
    have hle : coeff n (firstReturnSeries K o) * ⊤ ^ n ≤ 1 :=
      hz ▸ ENNReal.le_tsum (f := fun n => coeff n (firstReturnSeries K o) * ⊤ ^ n) n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [firstReturnSeries, coeff_zero_firstPassageSeries, zero_mul]
    · rw [ENNReal.top_pow hn.ne'] at hle ⊢
      by_contra h
      have hc : coeff n (firstReturnSeries K o) ≠ 0 := fun hc => h (by rw [hc, zero_mul])
      rw [ENNReal.mul_top hc] at hle
      exact absurd hle (by simp)
  rw [evalENNReal_apply] at hz
  simp only [hterm, tsum_zero] at hz
  exact zero_ne_one hz

/-- **A root of `F_oo = 1` is the convergence parameter**: if `F_oo(z*) = 1`, then the
convergence norm at `o` is `z*⁻¹`; no other hypothesis. -/
theorem convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι}
    {o : ι} {z : ℝ≥0∞} (hz : evalENNReal (firstReturnSeries K o) z = 1) :
    convergenceNorm K o = z⁻¹ := by
  have hz0 := ne_zero_of_evalENNReal_firstReturnSeries_eq_one hz
  have hzt := ne_top_of_evalENNReal_firstReturnSeries_eq_one hz
  rw [← inv_inv (convergenceNorm K o)]
  congr 1
  refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
  · exact (evalENNReal_firstReturnSeries_lt_one K o hlt).ne hz
  · obtain ⟨w, hRw, hwz⟩ := exists_between hlt
    have htop := evalENNReal_eq_top_of_radiusENNReal_lt
      (by rwa [radiusENNReal_transitionSeries])
    rw [evalENNReal_transitionSeries_self, ENNReal.tsum_geometric, ENNReal.inv_eq_top,
      tsub_eq_zero_iff_le] at htop
    have ht1 : w / z < 1 := (ENNReal.div_lt_iff (Or.inl hz0) (Or.inl hzt)).2 (by rwa [one_mul])
    have hle := evalENNReal_mul_le_of_coeff_zero (a := firstReturnSeries K o)
      (coeff_zero_firstPassageSeries K o o) ht1.le z
    rw [ENNReal.div_mul_cancel hz0 hzt, hz, mul_one] at hle
    exact absurd (htop.trans hle) (not_le.2 ht1)

/-- **A root of `F_oo = 1` makes the state R-recurrent.** -/
theorem isRRecurrent_of_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι} {o : ι}
    {z : ℝ≥0∞} (hz : evalENNReal (firstReturnSeries K o) z = 1) : IsRRecurrent K o := by
  rw [isRRecurrent_iff, convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz,
    inv_inv, hz]

/-- **A root of `F_oo = 1` below a point of finiteness makes the state R-positive**: if
`F_oo(z*) = 1` and `F_oo(w) < ∞` for some `w > z*`, then `o` is R-positive. -/
theorem isRPositive_of_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι} {o : ι}
    {z w : ℝ≥0∞} (hz : evalENNReal (firstReturnSeries K o) z = 1) (hzw : z < w)
    (hw : evalENNReal (firstReturnSeries K o) w ≠ ⊤) : IsRPositive K o := by
  refine ⟨isRRecurrent_of_evalENNReal_firstReturnSeries_eq_one hz, ?_⟩
  rw [meanReturnTime, convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz,
    inv_inv]
  exact tsum_natCast_mul_coeff_mul_pow_ne_top hzw hw

/-- **A root of `F_oo = 1` strictly inside the radius makes the state R-positive**. -/
theorem isRPositive_of_lt_radiusENNReal {K : NonnegKernel ι} {o : ι} {z : ℝ≥0∞}
    (hz : evalENNReal (firstReturnSeries K o) z = 1)
    (hr : z < radiusENNReal (firstReturnSeries K o)) : IsRPositive K o := by
  obtain ⟨w, hzw, hwr⟩ := exists_between hr
  have hfin : ∀ n, coeff n (firstReturnSeries K o) ≠ ⊤ := fun n =>
    fun h => by
      have h1 : coeff n (firstReturnSeries K o) * z ^ n ≤ 1 := hz ▸ ENNReal.le_tsum n
      rw [h, ENNReal.top_mul
        (pow_ne_zero n (ne_zero_of_evalENNReal_firstReturnSeries_eq_one hz))] at h1
      exact ENNReal.one_ne_top (top_le_iff.1 h1)
  exact isRPositive_of_evalENNReal_firstReturnSeries_eq_one hz hzw
    (evalENNReal_ne_top_of_lt_radiusENNReal hfin hwr)

/-- **A first-return series below one at its radius**: if `F_oo(r) < 1` at the radius `r` of
`F_oo`, the convergence norm at `o` is `r⁻¹`; no other hypothesis. -/
theorem convergenceNorm_eq_inv_radiusENNReal_of_evalENNReal_lt_one {K : NonnegKernel ι}
    {o : ι}
    (h : evalENNReal (firstReturnSeries K o) (radiusENNReal (firstReturnSeries K o)) < 1) :
    convergenceNorm K o = (radiusENNReal (firstReturnSeries K o))⁻¹ := by
  set r := radiusENNReal (firstReturnSeries K o)
  rw [← inv_inv (convergenceNorm K o)]
  congr 1
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun w hrw => not_lt.1 fun hwR => ?_)
    (not_lt.1 fun hlt => ?_)
  · have htop : evalENNReal (firstReturnSeries K o) w = ⊤ :=
      evalENNReal_eq_top_of_radiusENNReal_lt hrw
    exact absurd (evalENNReal_firstReturnSeries_lt_one K o hwR) (by simp [htop])
  · obtain ⟨w, hRw, hwr⟩ := exists_between hlt
    have htop := evalENNReal_eq_top_of_radiusENNReal_lt
      (by rwa [radiusENNReal_transitionSeries])
    rw [evalENNReal_transitionSeries_self, ENNReal.tsum_geometric, ENNReal.inv_eq_top,
      tsub_eq_zero_iff_le] at htop
    exact absurd (htop.trans (evalENNReal_mono_right _ hwr.le)) (not_le.2 h)

/-- **A first-return series below one at its radius makes the state R-transient.** -/
theorem isRTransient_of_evalENNReal_lt_one {K : NonnegKernel ι} {o : ι}
    (h : evalENNReal (firstReturnSeries K o) (radiusENNReal (firstReturnSeries K o)) < 1) :
    IsRTransient K o := by
  rw [isRTransient_iff, convergenceNorm_eq_inv_radiusENNReal_of_evalENNReal_lt_one h, inv_inv]
  exact h

end NonnegKernel
