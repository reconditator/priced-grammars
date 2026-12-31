/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FirstReturnBeyondNorm
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.LeftInvariantMeasure
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# The taboo gap: one threshold, and a gap from a bounded Perron vector with a Doeblin point

For a nonnegative kernel `K` on an arbitrary type `ι` and a state `o`, the *taboo gap* at `o`
(`NonnegKernel.HasTabooGap`) asks that the growth rate `ρ_blk` of the taboo row sums
`g_m = ((taboo K {o})^m 𝟙)(o)` lie below the convergence norm `ρ` at `o` and that the column of `o`
be bounded, `sup_i K(i, o) < ∞`. The first-return coefficients are then at most
`sup_i K(i, o) · g_{n}`, so with finite `g_m` the first-return series `F_oo` converges beyond
`1/ρ`: `o` is R-recurrent and R-positive, `F_oo(1/ρ) = 1`, `F_oo′(1/ρ) < ∞`, the taboo row-sum
series is finite at `1/ρ`, the row growth rate at `o` is `ρ` and it is not attained. The taboo
measure of `o` at `1/ρ` is a left eigenvector at `ρ` of finite total mass.

A bounded Perron vector `K v = ρ v` (`0 < a ≤ v ≤ b < ∞`) with `ρ < ∞` and a Doeblin point,
`K^n(i, o) ≥ c` for all `i` at some `n ≥ 1`, gives the gap: `(taboo K {o})^n v ≤ ρ^n (1 − c″) v`
with `c″ = c a / (ρ^n b)`, hence `ρ_blk ≤ ρ (1 − c″)^{1/n}`, and the taboo gap at `o` when `c > 0`.

## Main results

* `NonnegKernel.coeff_succ_firstReturnSeries_le`,
  `NonnegKernel.evalENNReal_firstReturnSeries_le_iSup_mul` — `f_{n+1} ≤ (sup_i K(i,o)) g_n` and
  `F_oo(z) ≤ (sup_i K(i,o)) z g(z)`; no hypothesis.
* Under `HasTabooGap K o` and finite taboo row sums `g_m`:
  `NonnegKernel.HasTabooGap.inv_convergenceNorm_lt_radiusENNReal_firstReturnSeries`,
  `.evalENNReal_firstReturnSeries_eq_one`, `.evalENNReal_derivative_firstReturnSeries_ne_top`,
  `.isRPositive`, `.isRRecurrent`, `.convergenceNorm_ne_top`,
  `.evalENNReal_tabooRowSumSeries_ne_top`, `.rowGrowthRate_eq`,
  `.not_isRowGrowthRateAttained`, `.transpose_smul_firstPassageVector_eq`,
  `.tsum_firstPassageVector_transpose_ne_top`.
* `NonnegKernel.taboo_pow_smul_le_of_le_pow_apply` — the taboo contraction from a Perron vector
  and a Doeblin point.
* `NonnegKernel.coeffGrowthRate_tabooRowSumSeries_le_of_le_pow_apply` —
  `ρ_blk ≤ ρ (1 − c″)^{1/n}`.
* `NonnegKernel.BoundedPerronVector.coeffGrowthRate_tabooRowSumSeries_lt_radius` — `ρ_blk < ρ` at a
  Doeblin point with `c > 0`, for a bounded Perron vector of finite eigenvalue `ρ`.
* `NonnegKernel.BoundedPerronVector.hasTabooGap` — a bounded Perron vector of finite eigenvalue
  and a Doeblin point with `c > 0` give the taboo gap there.
* `NonnegKernel.coeff_tabooRowSumSeries_ne_top_of_smul_le`,
  `NonnegKernel.BoundedPerronVector.coeff_tabooRowSumSeries_ne_top` — finite taboo row sums.

## Modeling decisions

* Values lie in `[0, ∞]`. The finiteness of the taboo row sums is a hypothesis of its own
  (`∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤`): the taboo gap compares growth rates, which ignore
  finitely many infinite coefficients.
* The derivative is Mathlib's `PowerSeries.derivative`, evaluated by `PowerSeries.evalENNReal`.
* `c″ = c a / (ρ^n b)` uses the given bounds `a ≤ v ≤ b`; `1 − c″` is truncated subtraction.

## Scope

* Without finite taboo row sums nothing is claimed here.
* Irreducibility is not used; statements are at the state `o`.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Nummelin, *General Irreducible Markov Chains and Non-negative Operators*, Cambridge 1984, §5;
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.

## Tags

nonnegative kernel, taboo gap, R-positivity, first return, Doeblin, Perron vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace ENNReal

/-- `x / y * y ≤ x` in `[0, ∞]`, with no hypothesis. -/
theorem div_mul_le_self (x y : ℝ≥0∞) : x / y * y ≤ x := by
  rcases eq_or_ne y 0 with rfl | h0
  · rw [mul_zero]; exact bot_le
  rcases eq_or_ne y ⊤ with rfl | ht
  · rw [ENNReal.div_top, zero_mul]; exact bot_le
  rw [ENNReal.div_mul_cancel h0 ht]

end ENNReal

namespace PowerSeries

/-- **A geometric bound on the coefficients bounds the growth rate**: if
`coeff m a ≤ C xᵐ` for every `m` with `C < ∞`, then `coeffGrowthRate a ≤ x`. -/
theorem coeffGrowthRate_le_of_coeff_le_mul_pow {a : PowerSeries ℝ≥0∞} {C x : ℝ≥0∞}
    (hC : C ≠ ⊤) (h : ∀ m, coeff m a ≤ C * x ^ m) : coeffGrowthRate a ≤ x := by
  have hc : ∀ m, C⁻¹ * coeff m a ≤ x ^ m := fun m => by
    rcases eq_or_ne C 0 with h0 | h0
    · have := h m
      rw [h0, zero_mul, nonpos_iff_eq_zero] at this
      rw [this, mul_zero]; exact bot_le
    · calc C⁻¹ * coeff m a ≤ C⁻¹ * (C * x ^ m) := by gcongr; exact h m
        _ = x ^ m := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hC, one_mul]
  refine (ENNReal.limsup_rpow_le_of_le_shift (ENNReal.inv_ne_zero.2 hC) 0
    (fun m => ⟨0, le_rfl, by simpa using hc m⟩)).trans (le_of_eq ?_)
  rw [Filter.limsup_congr (Filter.eventually_atTop.2 ⟨1, fun m hm => by
    rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]⟩), Filter.limsup_const]

end PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **First returns through the column of `o`**: `f_{n+1} ≤ (sup_i K(i, o)) · g_n`, with `g_n` the
taboo row sum at `o` and `f_{n+1}` the first-return coefficient. -/
theorem coeff_succ_firstReturnSeries_le (K : NonnegKernel ι) (o : ι) (n : ℕ) :
    coeff (n + 1) (firstReturnSeries K o) ≤
      (⨆ i, K i o) * coeff n (tabooRowSumSeries K o) := by
  rw [firstReturnSeries, coeff_succ_firstPassageSeries, mul_apply, coeff_tabooRowSumSeries,
    NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [mul_one, mul_comm]
  exact mul_le_mul_left (le_iSup (fun i => K i o) j) _

/-- `F_oo(z) ≤ (sup_i K(i, o)) · z · g(z)`, with `F_oo` the first-return series and `g` the taboo
row-sum series; no hypothesis. -/
theorem evalENNReal_firstReturnSeries_le_iSup_mul (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    evalENNReal (firstReturnSeries K o) z ≤
      (⨆ i, K i o) * z * evalENNReal (tabooRowSumSeries K o) z := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, firstReturnSeries,
    coeff_zero_firstPassageSeries, zero_mul, zero_add, evalENNReal_apply,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  calc coeff (n + 1) (firstPassageSeries K o o) * z ^ (n + 1)
      ≤ (⨆ i, K i o) * coeff n (tabooRowSumSeries K o) * z ^ (n + 1) := by
        gcongr; exact coeff_succ_firstReturnSeries_le K o n
    _ = (⨆ i, K i o) * z * (coeff n (tabooRowSumSeries K o) * z ^ n) := by ring

namespace HasTabooGap

variable {K : NonnegKernel ι} {o : ι}

/-- Under the taboo gap at `o`, `1/ρ` lies below the radius of the taboo row-sum series, `ρ` the
convergence norm at `o`. -/
theorem inv_convergenceNorm_lt_radiusENNReal_tabooRowSumSeries (h : HasTabooGap K o) :
    (convergenceNorm K o)⁻¹ < radiusENNReal (tabooRowSumSeries K o) :=
  ENNReal.inv_lt_inv.2 h.1

/-- Under the taboo gap with finite taboo row sums, the first-return series is finite at every
point below the radius of the taboo row-sum series. -/
theorem evalENNReal_firstReturnSeries_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) {w : ℝ≥0∞}
    (hw : w < radiusENNReal (tabooRowSumSeries K o)) :
    evalENNReal (firstReturnSeries K o) w ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top h.2.ne hw.ne_top)
      (evalENNReal_ne_top_of_lt_radiusENNReal hfin hw))
    (evalENNReal_firstReturnSeries_le_iSup_mul K o w)

/-- Under the taboo gap at `o` with finite taboo row sums, the first-return series is finite at some
point `w` beyond `1/ρ`, `ρ` the convergence norm at `o`. -/
theorem exists_lt_evalENNReal_firstReturnSeries_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    ∃ w, (convergenceNorm K o)⁻¹ < w ∧ evalENNReal (firstReturnSeries K o) w ≠ ⊤ := by
  obtain ⟨w, h1, h2⟩ := exists_between h.inv_convergenceNorm_lt_radiusENNReal_tabooRowSumSeries
  exact ⟨w, h1, h.evalENNReal_firstReturnSeries_ne_top hfin h2⟩

/-- **The first-return series converges beyond `1/ρ`** under the taboo gap at `o` with finite taboo
row sums, `ρ` the convergence norm at `o`. -/
theorem inv_convergenceNorm_lt_radiusENNReal_firstReturnSeries (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    (convergenceNorm K o)⁻¹ < radiusENNReal (firstReturnSeries K o) := by
  obtain ⟨w, h1, h2⟩ := h.exists_lt_evalENNReal_firstReturnSeries_ne_top hfin
  exact h1.trans_le (le_radiusENNReal_of_evalENNReal_ne_top h2)

/-- **`F_oo(1/ρ) = 1`** under the taboo gap at `o` with finite taboo row sums, `F_oo` the
first-return series and `ρ` the convergence norm at `o`. -/
theorem evalENNReal_firstReturnSeries_eq_one (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    evalENNReal (firstReturnSeries K o) (convergenceNorm K o)⁻¹ = 1 := by
  obtain ⟨w, h1, h2⟩ := h.exists_lt_evalENNReal_firstReturnSeries_ne_top hfin
  exact evalENNReal_firstReturnSeries_inv_convergenceNorm_eq_one h1 h2

/-- **`F_oo′(1/ρ) < ∞`** under the taboo gap at `o` with finite taboo row sums, `F_oo` the
first-return series and `ρ` the convergence norm at `o`. -/
theorem evalENNReal_derivative_firstReturnSeries_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    evalENNReal (derivative ℝ≥0∞ (firstReturnSeries K o)) (convergenceNorm K o)⁻¹ ≠ ⊤ := by
  obtain ⟨w, h1, h2⟩ := h.exists_lt_evalENNReal_firstReturnSeries_ne_top hfin
  exact NonnegKernel.evalENNReal_derivative_firstReturnSeries_ne_top h1 h2

/-- **R-positivity** under the taboo gap with finite taboo row sums. -/
theorem isRPositive (h : HasTabooGap K o) (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    IsRPositive K o := by
  obtain ⟨w, h1, h2⟩ := h.exists_lt_evalENNReal_firstReturnSeries_ne_top hfin
  exact isRPositive_of_evalENNReal_firstReturnSeries_ne_top h1 h2

/-- R-recurrence under the taboo gap with finite taboo row sums. -/
theorem isRRecurrent (h : HasTabooGap K o) (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    IsRRecurrent K o :=
  (isRRecurrent_iff K o).2 (h.evalENNReal_firstReturnSeries_eq_one hfin)

/-- The convergence norm is finite under the taboo gap with finite taboo row sums. -/
theorem convergenceNorm_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) : convergenceNorm K o ≠ ⊤ :=
  convergenceNorm_ne_top_of_isRRecurrent (h.isRRecurrent hfin)

/-- The taboo row-sum series is finite at `1/ρ` under the taboo gap at `o` with finite taboo row
sums, `ρ` the convergence norm at `o`. -/
theorem evalENNReal_tabooRowSumSeries_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    evalENNReal (tabooRowSumSeries K o) (convergenceNorm K o)⁻¹ ≠ ⊤ :=
  evalENNReal_ne_top_of_lt_radiusENNReal hfin
    h.inv_convergenceNorm_lt_radiusENNReal_tabooRowSumSeries

/-- **One threshold**: the row growth rate at `o` is the convergence norm, under the taboo gap at
`o` with finite taboo row sums. -/
theorem rowGrowthRate_eq (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    rowGrowthRate K o = convergenceNorm K o := by
  rw [rowGrowthRate_eq_max K o hfin, max_eq_left h.1.le]

/-- **Never attained**: the row growth rate at `o` is not attained, under the taboo gap at `o` with
finite taboo row sums. -/
theorem not_isRowGrowthRateAttained (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) : ¬ IsRowGrowthRateAttained K o := by
  rw [isRowGrowthRateAttained_iff_lt_one_and_ne_top, h.rowGrowthRate_eq hfin,
    h.evalENNReal_firstReturnSeries_eq_one hfin]
  exact fun h' => (lt_irrefl _ h'.1)

/-- **The taboo measure is a left eigenvector at `ρ`** under the taboo gap at `o` with finite taboo
row sums: the first-passage vector of the transpose at `1/ρ`, `ρ` the convergence norm at `o`. -/
theorem transpose_smul_firstPassageVector_eq (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    transpose K • firstPassageVector (transpose K) o (convergenceNorm K o)⁻¹ =
      convergenceNorm K o • firstPassageVector (transpose K) o (convergenceNorm K o)⁻¹ :=
  transpose_smul_firstPassageVector_eq_of_isRRecurrent (h.isRRecurrent hfin)

/-- **The taboo measure has finite total mass** under the taboo gap at `o` with finite taboo row
sums: the first-passage vector of the transpose at `1/ρ`, `ρ` the convergence norm at `o`, has a
finite sum. -/
theorem tsum_firstPassageVector_transpose_ne_top (h : HasTabooGap K o)
    (hfin : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    ∑' i, firstPassageVector (transpose K) o (convergenceNorm K o)⁻¹ i ≠ ⊤ := by
  rw [tsum_firstPassageVector_transpose]
  exact h.evalENNReal_tabooRowSumSeries_ne_top hfin

end HasTabooGap

/-! ### A taboo gap from a bounded Perron vector and a Doeblin point -/


/-- **The taboo contraction**: if `K v ≤ ρ v`, `a ≤ v ≤ b` with `b < ∞`, `ρ < ∞`, and
`c ≤ K^n(i, o)` for every `i` with `n ≥ 1`, then `(taboo K {o})^n v ≤ ρ^n (1 − c a / (ρ^n b)) v`. -/
theorem taboo_pow_smul_le_of_le_pow_apply {K : NonnegKernel ι} {o : ι} {v : ι → ℝ≥0∞}
    {ρ a b c : ℝ≥0∞} {n : ℕ} (hv : K • v ≤ ρ • v) (ha : ∀ i, a ≤ v i) (hb : ∀ i, v i ≤ b)
    (hbt : b ≠ ⊤) (hρ : ρ ≠ ⊤) (hn : n ≠ 0) (hc : ∀ i, c ≤ (K ^ n) i o) :
    taboo K {o} ^ n • v ≤ (ρ ^ n * (1 - c * a / (ρ ^ n * b))) • v := by
  classical
  intro i
  set T := taboo K {o}
  have hvt : ∀ j, v j ≠ ⊤ := fun j => ne_top_of_le_ne_top hbt (hb j)
  have hKn : (K ^ n • v) i ≤ ρ ^ n * v i := by
    have := pow_smul_le_pow_smul_of_smul_le hv n i
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hsplit : (T ^ n • v) i + c * v o ≤ (K ^ n • v) i := by
    rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply, ENNReal.tsum_eq_add_tsum_ite o,
      ENNReal.tsum_eq_add_tsum_ite (f := fun j => (K ^ n) i j * v j) o,
      taboo_pow_apply_self_eq_zero K o i hn, zero_mul, zero_add, add_comm]
    gcongr with j
    · exact hc i
    · split_ifs
      · exact le_rfl
      · gcongr; exact pow_le_pow_of_le (taboo_le K {o}) n i j
  have hy : ρ ^ n * v i ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) (hvt i)
  have hcv : c * v o ≠ ⊤ := ne_top_of_le_ne_top hy (le_add_self.trans (hsplit.trans hKn))
  have hT : (T ^ n • v) i ≤ ρ ^ n * v i - c * v o :=
    ENNReal.le_sub_of_add_le_right hcv (hsplit.trans hKn)
  have hxy : c * a / (ρ ^ n * b) * (ρ ^ n * v i) ≤ c * v o :=
    calc c * a / (ρ ^ n * b) * (ρ ^ n * v i) ≤ c * a / (ρ ^ n * b) * (ρ ^ n * b) := by
          gcongr; exact hb i
      _ ≤ c * a := ENNReal.div_mul_le_self _ _
      _ ≤ c * v o := by gcongr; exact ha o
  rw [Pi.smul_apply, smul_eq_mul, mul_comm (ρ ^ n), mul_assoc,
    ENNReal.sub_mul fun _ _ => hy, one_mul]
  exact hT.trans (tsub_le_tsub_left hxy _)

/-- **The taboo growth rate under a bounded Perron vector and a Doeblin point**: if `K v ≤ ρ v`,
`a ≤ v ≤ b` with `0 < a`, `b < ∞`, `ρ < ∞`, and `c ≤ K^n(i, o)` for every `i` with `n ≥ 1`, then
`ρ_blk(o) ≤ ρ (1 − c a / (ρ^n b))^{1/n}`. -/
theorem coeffGrowthRate_tabooRowSumSeries_le_of_le_pow_apply {K : NonnegKernel ι} {o : ι}
    {v : ι → ℝ≥0∞} {ρ a b c : ℝ≥0∞} {n : ℕ} (hv : K • v ≤ ρ • v) (ha0 : a ≠ 0)
    (ha : ∀ i, a ≤ v i) (hb : ∀ i, v i ≤ b) (hbt : b ≠ ⊤) (hρ : ρ ≠ ⊤) (hn : n ≠ 0)
    (hc : ∀ i, c ≤ (K ^ n) i o) :
    coeffGrowthRate (tabooRowSumSeries K o) ≤
      ρ * (1 - c * a / (ρ ^ n * b)) ^ (1 / (n : ℝ)) := by
  set T := taboo K {o}
  set e := 1 - c * a / (ρ ^ n * b) with he
  set θ := e ^ (1 / (n : ℝ)) with hθ
  have hθn : θ ^ n = e := by
    rw [hθ, one_div, ENNReal.rpow_inv_natCast_pow hn]
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top hbt ((ha o).trans (hb o))
  have hTv : T • v ≤ ρ • v := (smul_mono_left (taboo_le K {o}) v).trans hv
  have hTn : T ^ n • v ≤ ((ρ * θ) ^ n) • v := by
    rw [mul_pow, hθn]
    exact taboo_pow_smul_le_of_le_pow_apply hv ha hb hbt hρ hn hc
  -- the coefficient bound along `m = n k + r`
  have hcoef : ∀ k r, coeff (n * k + r) (tabooRowSumSeries K o) ≤
      a⁻¹ * b * (ρ ^ r * (ρ * θ) ^ (n * k)) := by
    intro k r
    have hpow : T ^ (n * k + r) • v ≤ (ρ ^ r * (ρ * θ) ^ (n * k)) • v := by
      rw [show n * k + r = r + n * k by ring, pow_add, mul_smul, pow_mul, pow_mul]
      calc T ^ r • ((T ^ n) ^ k • v) ≤ T ^ r • (((ρ * θ) ^ n) ^ k • v) :=
            smul_mono_right _ (pow_smul_le_pow_smul_of_smul_le hTn k)
        _ = ((ρ * θ) ^ n) ^ k • (T ^ r • v) := smul_comm _ _ _
        _ ≤ ((ρ * θ) ^ n) ^ k • (ρ ^ r • v) := by
            intro i
            simp only [Pi.smul_apply, smul_eq_mul]
            gcongr
            simpa only [Pi.smul_apply, smul_eq_mul] using
              pow_smul_le_pow_smul_of_smul_le hTv r i
        _ = (ρ ^ r * ((ρ * θ) ^ n) ^ k) • v := by
            funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h1 : (fun _ : ι => (1 : ℝ≥0∞)) ≤ a⁻¹ • v := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc (1 : ℝ≥0∞) = a⁻¹ * a := (ENNReal.inv_mul_cancel ha0 hat).symm
        _ ≤ a⁻¹ * v i := by gcongr; exact ha i
    rw [coeff_tabooRowSumSeries]
    calc (T ^ (n * k + r) • fun _ => (1 : ℝ≥0∞)) o ≤ (T ^ (n * k + r) • (a⁻¹ • v)) o :=
          smul_mono_right _ h1 o
      _ = a⁻¹ * (T ^ (n * k + r) • v) o := by
          rw [smul_comm, Pi.smul_apply, smul_eq_mul]
      _ ≤ a⁻¹ * ((ρ ^ r * (ρ * θ) ^ (n * k)) * v o) := by
          gcongr; simpa only [Pi.smul_apply, smul_eq_mul] using hpow o
      _ ≤ a⁻¹ * ((ρ ^ r * (ρ * θ) ^ (n * k)) * b) := by gcongr; exact hb o
      _ = a⁻¹ * b * (ρ ^ r * (ρ * θ) ^ (n * k)) := by ring
  rcases eq_or_ne (ρ * θ) 0 with h0 | h0
  · -- the coefficients vanish from `n` on
    rw [h0]
    refine le_of_eq ?_
    rw [coeffGrowthRate, Filter.limsup_congr (Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩),
      Filter.limsup_const]
    have hm' : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
    have hk : m / n ≠ 0 := (Nat.div_pos hm (Nat.pos_of_ne_zero hn)).ne'
    have := hcoef (m / n) (m % n)
    rw [← hm', h0, zero_pow (mul_ne_zero hn hk), mul_zero, mul_zero,
      nonpos_iff_eq_zero] at this
    have hn' : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hn).trans_le hm
    rw [this, ENNReal.zero_rpow_of_pos (by positivity)]
  · have hρ0 : ρ ≠ 0 := left_ne_zero_of_mul h0
    have hθ0 : θ ≠ 0 := right_ne_zero_of_mul h0
    have hθ1 : θ ≤ 1 := by
      rw [hθ]; exact ENNReal.rpow_le_one tsub_le_self (by positivity)
    have hθt : θ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hθ1
    refine PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow
      (C := a⁻¹ * b * θ⁻¹ ^ n)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0) hbt)
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hθ0))) fun m => ?_
    have hm' : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
    have hr : m % n ≤ n := (Nat.mod_lt m (Nat.pos_of_ne_zero hn)).le
    rw [hm']
    refine (hcoef (m / n) (m % n)).trans ?_
    set X := (ρ * θ) ^ (n * (m / n))
    have hinv : θ⁻¹ ^ (m % n) * θ ^ (m % n) = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel hθ0 hθt, one_pow]
    calc a⁻¹ * b * (ρ ^ (m % n) * X)
        = a⁻¹ * b * (θ⁻¹ ^ (m % n) * (ρ * θ) ^ (n * (m / n) + m % n)) := by
          rw [pow_add, mul_pow ρ θ (m % n)]
          calc a⁻¹ * b * (ρ ^ (m % n) * X)
              = a⁻¹ * b * (ρ ^ (m % n) * X * (θ⁻¹ ^ (m % n) * θ ^ (m % n))) := by
                rw [hinv, mul_one]
            _ = _ := by ring
      _ ≤ a⁻¹ * b * θ⁻¹ ^ n * (ρ * θ) ^ (n * (m / n) + m % n) := by
          rw [mul_assoc (a⁻¹ * b)]
          gcongr
          · exact ENNReal.one_le_inv.2 hθ1

/-- Under `K v ≤ ρ v` with `a ≤ v`, `a ≠ 0`, `v o < ∞` and `ρ < ∞`, every taboo row sum at `o` is
finite. -/
theorem coeff_tabooRowSumSeries_ne_top_of_smul_le {K : NonnegKernel ι} {o : ι}
    {v : ι → ℝ≥0∞} {ρ a : ℝ≥0∞} (hv : K • v ≤ ρ • v) (ha0 : a ≠ 0) (ha : ∀ i, a ≤ v i)
    (hvo : v o ≠ ⊤) (hρ : ρ ≠ ⊤) (m : ℕ) : coeff m (tabooRowSumSeries K o) ≠ ⊤ := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top hvo (ha o)
  have h1 : (fun _ : ι => (1 : ℝ≥0∞)) ≤ a⁻¹ • v := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (1 : ℝ≥0∞) = a⁻¹ * a := (ENNReal.inv_mul_cancel ha0 hat).symm
      _ ≤ a⁻¹ * v i := by gcongr; exact ha i
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha0)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := m) hρ) hvo)) ?_
  calc coeff m (tabooRowSumSeries K o) ≤ (K ^ m • fun _ => (1 : ℝ≥0∞)) o :=
        coeff_tabooRowSumSeries_le K o m
    _ ≤ (K ^ m • (a⁻¹ • v)) o := smul_mono_right _ h1 o
    _ = a⁻¹ * (K ^ m • v) o := by rw [smul_comm, Pi.smul_apply, smul_eq_mul]
    _ ≤ a⁻¹ * (ρ ^ m * v o) := by
        gcongr; simpa only [Pi.smul_apply, smul_eq_mul] using
          pow_smul_le_pow_smul_of_smul_le hv m o

namespace BoundedPerronVector

variable {K : NonnegKernel ι} {o : ι} {n : ℕ} {c : ℝ≥0∞}

/-- The taboo row sums at any state are finite under a bounded Perron vector of finite
eigenvalue. -/
theorem coeff_tabooRowSumSeries_ne_top (P : K.BoundedPerronVector) (hρ : P.radius ≠ ⊤)
    (m : ℕ) : coeff m (tabooRowSumSeries K o) ≠ ⊤ := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  exact coeff_tabooRowSumSeries_ne_top_of_smul_le P.eq.le (by exact_mod_cast ha0.ne') ha
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (hb o)) hρ m

/-- **The taboo growth rate lies below the eigenvalue at a Doeblin point**: for a bounded Perron
vector of `K` with finite eigenvalue `ρ`, `n ≥ 1`, `c > 0` and `c ≤ K^n(i, o)` for every `i`,
`ρ_blk(o) < ρ`. -/
theorem coeffGrowthRate_tabooRowSumSeries_lt_radius (P : K.BoundedPerronVector)
    (hρ : P.radius ≠ ⊤) (hn : n ≠ 0) (hc0 : c ≠ 0) (hc : ∀ i, c ≤ (K ^ n) i o) :
    coeffGrowthRate (tabooRowSumSeries K o) < P.radius := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  set ρ := P.radius
  have ha0' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  -- the eigenvalue is positive
  have hρ0 : ρ ≠ 0 := by
    intro h0
    obtain ⟨i⟩ : Nonempty ι := ⟨o⟩
    have h1 : (K ^ n) i o * P.vec o ≤ (K ^ n • P.vec) i := by
      rw [NonnegKernel.smul_apply]
      exact ENNReal.le_tsum (f := fun j => (K ^ n) i j * P.vec j) o
    have h2 := pow_smul_le_pow_smul_of_smul_le P.eq.le n i
    rw [Pi.smul_apply, smul_eq_mul, show P.radius = 0 from h0, zero_pow hn, zero_mul] at h2
    have h3 : c * a ≤ 0 := (mul_le_mul' (hc i) (ha o)).trans (h1.trans h2)
    exact mul_ne_zero hc0 ha0' (nonpos_iff_eq_zero.1 h3)
  have hbound := coeffGrowthRate_tabooRowSumSeries_le_of_le_pow_apply P.eq.le ha0' ha hb hbt hρ
    hn hc
  have hpos : 0 < c * a / (ρ ^ n * b) :=
    ENNReal.div_pos (mul_ne_zero hc0 ha0') (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) hbt)
  have hlt1 : 1 - c * a / (ρ ^ n * b) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    hpos.ne'
  have hn' : (0 : ℝ) < 1 / (n : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  have hθ : (1 - c * a / (ρ ^ n * b)) ^ (1 / (n : ℝ)) < 1 := ENNReal.rpow_lt_one hlt1 hn'
  exact hbound.trans_lt ((ENNReal.mul_lt_mul_right hρ0 hρ hθ).trans_eq (mul_one ρ))

/-- **A Doeblin point of a bounded Perron vector has a taboo gap**: with a finite eigenvalue,
`n ≥ 1`, `c > 0` and `c ≤ K^n(i, o)` for every `i`, the taboo growth rate at `o` lies below the
convergence norm at `o`, and the column of `o` is bounded. -/
theorem hasTabooGap (P : K.BoundedPerronVector) (hρ : P.radius ≠ ⊤) (hn : n ≠ 0)
    (hc0 : c ≠ 0) (hc : ∀ i, c ≤ (K ^ n) i o) : HasTabooGap K o := by
  obtain ⟨a, ha0, ha⟩ := P.lower
  obtain ⟨b, hb⟩ := P.upper
  set ρ := P.radius
  have ha0' : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha0.ne'
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hblk := P.coeffGrowthRate_tabooRowSumSeries_lt_radius hρ hn hc0 hc
  -- the convergence norm is the eigenvalue
  have hmax := rowGrowthRate_eq_max K o (P.coeff_tabooRowSumSeries_ne_top hρ)
  rw [P.rowGrowthRate_eq o] at hmax
  have hconv : convergenceNorm K o = ρ := by
    rcases le_total (convergenceNorm K o) (coeffGrowthRate (tabooRowSumSeries K o)) with h | h
    · rw [max_eq_right h] at hmax; exact absurd hmax.symm hblk.ne
    · rw [max_eq_left h] at hmax; exact hmax.symm
  refine ⟨hconv ▸ hblk, ?_⟩
  -- the column of `o` is bounded by `ρ b / a`
  refine lt_of_le_of_lt (iSup_le fun i => ?_) (ENNReal.div_lt_top
    (ENNReal.mul_ne_top hρ hbt) ha0')
  rw [ENNReal.le_div_iff_mul_le (Or.inl ha0') (Or.inl ENNReal.coe_ne_top)]
  calc K i o * a ≤ K i o * P.vec o := by gcongr; exact ha o
    _ ≤ (K • P.vec) i := by
        rw [NonnegKernel.smul_apply]; exact ENNReal.le_tsum (f := fun j => K i j * P.vec j) o
    _ = ρ * P.vec i := by rw [P.eq, Pi.smul_apply, smul_eq_mul]
    _ ≤ ρ * b := by gcongr; exact hb i

end BoundedPerronVector

end NonnegKernel
