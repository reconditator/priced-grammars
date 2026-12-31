/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
import PricedGrammars.Classical.Analysis.ENNRealPowerSeriesAbelian
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRate

/-!
# Where the first-return series crosses one

A power series `a` with coefficients in `[0, ∞]` is continuous on `[0, w]` as soon as it is
finite at `w`, so it takes every value between `a(z)` and `a(w)` on `[z, w]`. For a nonnegative
kernel `K` and a state `o` this locates the crossings of the first-return series
`F_oo(z) = Σ_n f_n zⁿ` with one. If `F_oo` is finite below a point `r` and exceeds one at `r`, it
equals one at some `z* < r`, where it is finite beyond `z*`: the state is R-positive, with
convergence norm `1/z*`. At an R-transient state `F_oo` is below one at `1/ρ` (`ρ` the convergence
norm); it cannot be finite at any point beyond `1/ρ`, since it would then either stay below one
there, making the transition series finite beyond its radius, or cross one beyond `1/ρ`, moving the
convergence norm.

## Main results

* `PowerSeries.continuousOn_evalENNReal` — `a` is continuous on `[0, w]` when `a(w) < ∞`.
* `PowerSeries.exists_evalENNReal_eq` — the intermediate value theorem on `[z, w]` when
  `a(w) < ∞`.
* `PowerSeries.exists_lt_lt_evalENNReal` — for finite coefficients and `r ≠ 0`, `c < a(r)` gives
  a point `z < r` with `c < a(z)`.
* `NonnegKernel.exists_lt_evalENNReal_firstReturnSeries_eq_one`,
  `NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries` — if `F_oo(z) < ∞` for every
  `z < r` and `1 < F_oo(r)`, then `F_oo(z*) = 1` at some `z* < r`, and `o` is R-positive.
* `NonnegKernel.evalENNReal_firstReturnSeries_eq_top_of_isRTransient` — at an R-transient state
  `F_oo(z) = ∞` for every `z > 1/ρ`.

## Modeling decisions

* Points and values lie in `[0, ∞]`. Continuity is proved on the real form of the series, which
  converges uniformly on `[0, w]` when `a(w)` is finite (the Weierstrass test); a series finite at
  `∞` is constant.
* Only Mathlib and the first-return layer
  (`NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one`,
  `NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one`,
  `NonnegKernel.radiusENNReal_transitionSeries`) are used.

## Scope

* The crossing is shown to exist, not to be unique, and its value is not computed.
* R-positivity is given by a sufficient condition (the first-return series exceeds one at a point
  below which it is finite); a state where `F_oo` reaches exactly one at its radius is not
  classified here.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.1.

## Tags

power series, intermediate value theorem, nonnegative kernel, first return, R-positive,
R-transient
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PowerSeries

/-- A series finite at `∞` is its constant term at every point. -/
theorem evalENNReal_eq_coeff_zero_of_evalENNReal_top_ne_top {a : PowerSeries ℝ≥0∞}
    (h : evalENNReal a ⊤ ≠ ⊤) (z : ℝ≥0∞) : evalENNReal a z = coeff 0 a := by
  have hc : ∀ n, n ≠ 0 → coeff n a = 0 := by
    intro n hn
    by_contra hne
    have hle : coeff n a * ⊤ ^ n ≤ evalENNReal a ⊤ := ENNReal.le_tsum (f := fun n =>
      coeff n a * ⊤ ^ n) n
    rw [ENNReal.top_pow hn, ENNReal.mul_top hne] at hle
    exact h (top_le_iff.1 hle)
  rw [evalENNReal_apply, tsum_eq_single 0 fun n hn => by rw [hc n hn, zero_mul]]
  simp

/-- **Continuity below a point of finiteness**: if `a(w) < ∞`, then `a` is continuous on
`[0, w]`, by the one-sided limits `PowerSeries.tendsto_evalENNReal_nhdsLT` and
`PowerSeries.tendsto_evalENNReal_nhdsGT`. -/
theorem continuousOn_evalENNReal {a : PowerSeries ℝ≥0∞} {w : ℝ≥0∞} (hw : evalENNReal a w ≠ ⊤) :
    ContinuousOn (evalENNReal a) (Set.Iic w) := by
  intro z hz
  have hl : ContinuousWithinAt (evalENNReal a) (Set.Iic z) z :=
    continuousWithinAt_Iio_iff_Iic.1 (tendsto_evalENNReal_nhdsLT a z)
  rcases (Set.mem_Iic.1 hz).lt_or_eq with hzw | rfl
  · have hr : ContinuousWithinAt (evalENNReal a) (Set.Ici z) z :=
      continuousWithinAt_Ioi_iff_Ici.1 (tendsto_evalENNReal_nhdsGT a hzw hw)
    exact (continuousAt_iff_continuous_left_right.2 ⟨hl, hr⟩).continuousWithinAt
  · exact hl

/-- **The intermediate value theorem for a series**: if `z ≤ w`, `a(z) ≤ c ≤ a(w)` and
`a(w) < ∞`, then `a` takes the value `c` on `[z, w]`. -/
theorem exists_evalENNReal_eq {a : PowerSeries ℝ≥0∞} {z w c : ℝ≥0∞} (hzw : z ≤ w)
    (hz : evalENNReal a z ≤ c) (hc : c ≤ evalENNReal a w) (hw : evalENNReal a w ≠ ⊤) :
    ∃ y ∈ Set.Icc z w, evalENNReal a y = c :=
  intermediate_value_Icc hzw ((continuousOn_evalENNReal hw).mono Set.Icc_subset_Iic_self)
    ⟨hz, hc⟩

/-- **Approaching a value from below**: for finite coefficients and `r ≠ 0`, a value `c < a(r)`
is already exceeded at some `z < r`. -/
theorem exists_lt_lt_evalENNReal {a : PowerSeries ℝ≥0∞} {r c : ℝ≥0∞}
    (hfin : ∀ n, coeff n a ≠ ⊤) (hr : r ≠ 0) (hc : c < evalENNReal a r) :
    ∃ z < r, c < evalENNReal a z := by
  rw [evalENNReal_apply, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hc
  obtain ⟨N, hN⟩ := hc
  have hcont : Continuous fun z : ℝ≥0∞ => ∑ n ∈ Finset.range N, coeff n a * z ^ n :=
    continuous_finsetSum _ fun n _ =>
      (ENNReal.continuous_const_mul (hfin n)).comp (ENNReal.continuous_pow n)
  have hev : ∀ᶠ z in 𝓝[<] r, c < ∑ n ∈ Finset.range N, coeff n a * z ^ n :=
    (hcont.tendsto r).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hN)
  have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hr⟩
  obtain ⟨z, hzc, hzr⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨z, hzr, hzc.trans_le (ENNReal.sum_le_tsum _)⟩

end PowerSeries

namespace NonnegKernel

open PowerSeries

variable {ι : Type*}

/-- **The first-return series crosses one below a point where it exceeds one**: if
`F_oo(z) < ∞` for every `z < r` and `1 < F_oo(r)`, then `F_oo(z*) = 1` at some `z* < w < r` with
`F_oo(w) < ∞`. -/
theorem exists_lt_evalENNReal_firstReturnSeries_eq_one {K : NonnegKernel ι} {o : ι}
    {r : ℝ≥0∞} (hfin : ∀ z < r, evalENNReal (firstReturnSeries K o) z ≠ ⊤)
    (h1 : 1 < evalENNReal (firstReturnSeries K o) r) :
    ∃ z w, z < w ∧ w < r ∧ evalENNReal (firstReturnSeries K o) z = 1 ∧
      evalENNReal (firstReturnSeries K o) w ≠ ⊤ := by
  have h0 : evalENNReal (firstReturnSeries K o) 0 = 0 := by
    rw [evalENNReal_zero_right, firstReturnSeries, coeff_zero_firstPassageSeries]
  have hr : r ≠ 0 := by
    rintro rfl
    rw [h0] at h1
    exact not_lt_zero h1
  obtain ⟨v, hv0, hvr⟩ := exists_between (pos_iff_ne_zero.2 hr)
  have hcoeff : ∀ n, coeff n (firstReturnSeries K o) ≠ ⊤ := fun n htop =>
    ne_top_of_le_ne_top (hfin v hvr)
      (ENNReal.le_tsum (f := fun n => coeff n (firstReturnSeries K o) * v ^ n) n)
      (ENNReal.mul_eq_top.2 (Or.inr ⟨htop, pow_ne_zero n hv0.ne'⟩))
  obtain ⟨w, hwr, hw1⟩ := exists_lt_lt_evalENNReal hcoeff hr h1
  obtain ⟨z, hz, hz1⟩ := exists_evalENNReal_eq (zero_le (a := w)) (by rw [h0]; exact zero_le_one)
    hw1.le (hfin w hwr)
  refine ⟨z, w, lt_of_le_of_ne hz.2 fun h => ?_, hwr, hz1, hfin w hwr⟩
  rw [← h, hz1] at hw1
  exact lt_irrefl _ hw1

/-- **R-positivity from a crossing**: if the first-return series at `o` is finite below `r` and
exceeds one at `r`, then `o` is R-positive. -/
theorem isRPositive_of_one_lt_evalENNReal_firstReturnSeries {K : NonnegKernel ι} {o : ι}
    {r : ℝ≥0∞} (hfin : ∀ z < r, evalENNReal (firstReturnSeries K o) z ≠ ⊤)
    (h1 : 1 < evalENNReal (firstReturnSeries K o) r) : IsRPositive K o := by
  obtain ⟨z, w, hzw, -, hz, hw⟩ := exists_lt_evalENNReal_firstReturnSeries_eq_one hfin h1
  exact isRPositive_of_evalENNReal_firstReturnSeries_eq_one hz hzw hw

/-- **The first-return series diverges beyond the threshold at an R-transient state**: if `o` is
R-transient, then `F_oo(z) = ∞` for every `z > 1/ρ`, `ρ` the convergence norm at `o`. -/
theorem evalENNReal_firstReturnSeries_eq_top_of_isRTransient {K : NonnegKernel ι} {o : ι}
    (h : IsRTransient K o) {z : ℝ≥0∞} (hz : (convergenceNorm K o)⁻¹ < z) :
    evalENNReal (firstReturnSeries K o) z = ⊤ := by
  by_contra hne
  have hlt := (isRTransient_iff K o).1 h
  rcases lt_or_ge (evalENNReal (firstReturnSeries K o) z) 1 with h1 | h1
  · have htop := evalENNReal_eq_top_of_radiusENNReal_lt
      (by rwa [radiusENNReal_transitionSeries] : radiusENNReal (transitionSeries K o o) < z)
    rw [evalENNReal_transitionSeries_self, ENNReal.tsum_geometric, ENNReal.inv_eq_top,
      tsub_eq_zero_iff_le] at htop
    exact absurd htop (not_le.2 h1)
  · obtain ⟨y, hy, hy1⟩ := exists_evalENNReal_eq hz.le hlt.le h1 hne
    have hρ := convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hy1
    have hy' : (convergenceNorm K o)⁻¹ = y := by rw [hρ, inv_inv]
    rw [hy', hy1] at hlt
    exact lt_irrefl _ hlt

end NonnegKernel
