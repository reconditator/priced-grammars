/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Potential
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# The last-visit factorization of the row sums and the row growth rate

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`, entries in `[0, ∞]`) and a
state `o`, split every path from `o` at its last visit to `o`. The part before is a sequence of
excursions from `o` back to `o`; the part after never returns to `o`. As power series with
coefficients in `[0, ∞]` this reads
`∑ n, (K ^ n • 1) o zⁿ = B_o(z) / (1 - F_o(z))`, written without subtraction as
`rowSumSeries K o = renewalSeries (firstReturnSeries K o) * tabooRowSumSeries K o`:
the row-sum series is the product of the geometric series of the first-return series `F_o` and
the taboo row-sum series `B_o` (the row sums at `o` of the powers of the kernel with the
transitions into `o` deleted). Both factors have constant term one, so the product is finite at a
point exactly when both factors are, and its coefficient growth rate is the larger of theirs
when the coefficients are finite.

## Main results

* `NonnegKernel.rowSumSeries_eq_renewalSeries_mul` — the factorization, for every kernel and
  state; `NonnegKernel.rowSumSeries_eq_add_mul` — its subtraction-free renewal form
  `Σ = B_o + F_o · Σ`; `NonnegKernel.evalENNReal_rowSumSeries` — at every point `z ∈ [0, ∞]`,
  `Σ(z) = (1 - F_o(z))⁻¹ · B_o(z)` (truncated subtraction).
* `NonnegKernel.evalENNReal_rowSumSeries_ne_top_iff` — `Σ(z) < ∞` iff `F_o(z) < 1` and
  `B_o(z) < ∞`, at every `z`, for every kernel.
* `NonnegKernel.max_le_rowGrowthRate` — the larger of the convergence norm at `o` and the growth
  rate of `B_o` is at most the row growth rate at `o`, for every kernel.
* `NonnegKernel.rowGrowthRate_eq_max` — equality when every coefficient of `B_o` is finite;
  `NonnegKernel.rowGrowthRate_eq_max_of_pow_smul_ne_top` — in particular when every row sum
  `(K ^ n • 1) o` is finite.
* `NonnegKernel.isRowGrowthRateAttained_iff_lt_one_and_ne_top` — the row growth rate is attained
  at `o` iff `F_o(1/ρ) < 1` and `B_o(1/ρ) < ∞`, `ρ` the row growth rate at `o`, at every rate in
  `[0, ∞]`, for every kernel.
* `NonnegKernel.potential_one_ne_top_iff` — the potential of `1` at `o` is finite iff
  `F_o(1) < 1` and `B_o(1) < ∞`, for every kernel.
* Irreducible kernels: `NonnegKernel.IsIrreducible.potential_one_ne_top_iff` — finiteness of the
  potential of `1` is the same at every state;
  `NonnegKernel.IsIrreducible.isRowGrowthRateAttained_iff_lt_one_and_ne_top` — attainment at any
  state reads at any other state; `NonnegKernel.IsIrreducible.rowGrowthRate_eq_max` — when the
  row sums at one state are finite, the row growth rate (the same at every state) is the larger
  of the convergence norm and the growth rate of `B_j` at EVERY state `j`.
* `PowerSeries.coeffGrowthRate_mul` — for series with finite coefficients and nonzero constant
  terms the growth rate of a product is the larger growth rate;
  `PowerSeries.max_coeffGrowthRate_le_mul` — the lower bound, with no finiteness;
  `PowerSeries.evalENNReal_mul_ne_top_iff` — a product with nonzero constant terms is finite at
  a point iff both factors are.

## Modeling decisions

* The series `B_o` is `NonnegKernel.tabooRowSumSeries K o` and its growth rate, the taboo
  growth rate, is `PowerSeries.coeffGrowthRate (tabooRowSumSeries K o)`; the first-return series is
  `NonnegKernel.firstReturnSeries K o`; the potential of `1` is `NonnegKernel.potential K 1`, the
  value of the row-sum series at `1`.
* Attainment is `NonnegKernel.IsRowGrowthRateAttained`, the finiteness of the row-sum series at
  the inverse rate. At rate `∞` the inverse rate is `0`, both sides of the attainment criterion
  hold (`F_o(0) = 0`, `B_o(0) = 1`); at rate `0` the inverse rate is `∞` and the criterion reads
  the values at `∞`. The criterion is stated at every rate.

## Scope

* The equality of the row growth rate with the larger of the two rates needs finite coefficients
  of `B_o`; it is false without them. On three states `o, a, d` with `K o o = 1`, `K o a = 1`,
  `K a d = ∞` and every other entry `0`, `B_o = 1 + z + ∞ z²` has growth rate `0`, the convergence
  norm at `o` is `1`, while `(K ^ n • 1) o = ∞` for every `n ≥ 2`, so the row growth rate is `∞`.
  The example is `Counterexample.LastVisitFactorization.rowGrowthRate_ne_max`; a variant with
  finite entries and one infinite row is not formalized.
* Over the states of an irreducible kernel only the maximum is shown to be the same, under finite
  row sums at one state. Without that hypothesis it can differ between states, even with finite
  entries and one infinite row: `Counterexample.TabooGrowth.max_ne_max`.
* No statement about the value of either rate is made; the first-return series and the taboo row
  sums are not computed.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6 (last-exit
decompositions); W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I,
3rd ed., Wiley 1968, ch. XIII.

## Tags

nonnegative kernel, last exit, first return, taboo kernel, renewal, growth rate, potential
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter

namespace PowerSeries

theorem coeff_zero_le_evalENNReal (a : PowerSeries ℝ≥0∞) (z : ℝ≥0∞) :
    coeff 0 a ≤ evalENNReal a z := by
  rw [← evalENNReal_zero_right]
  exact evalENNReal_mono_right a zero_le

/-- **A product with nonzero constant terms is finite at a point iff both factors are.** -/
theorem evalENNReal_mul_ne_top_iff {a b : PowerSeries ℝ≥0∞} (ha : coeff 0 a ≠ 0)
    (hb : coeff 0 b ≠ 0) (z : ℝ≥0∞) :
    evalENNReal (a * b) z ≠ ⊤ ↔ evalENNReal a z ≠ ⊤ ∧ evalENNReal b z ≠ ⊤ := by
  have ha' : evalENNReal a z ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.2 ha) (coeff_zero_le_evalENNReal a z)).ne'
  have hb' : evalENNReal b z ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.2 hb) (coeff_zero_le_evalENNReal b z)).ne'
  rw [evalENNReal_mul, Ne, ENNReal.mul_eq_top]
  tauto

theorem coeffGrowthRate_le_mul_right (a : PowerSeries ℝ≥0∞) {b : PowerSeries ℝ≥0∞}
    (hb : coeff 0 b ≠ 0) : coeffGrowthRate a ≤ coeffGrowthRate (a * b) := by
  refine ENNReal.limsup_rpow_le_of_le_shift hb 0 fun n => ⟨0, le_rfl, ?_⟩
  rw [add_zero, coeff_mul, mul_comm]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 a * coeff p.2 b)
    (fun _ _ => zero_le) (a := (n, 0)) (Finset.mem_antidiagonal.2 (add_zero n))

/-- **The growth rate of a product is at least the larger growth rate**, for nonzero constant
terms and any coefficients in `[0, ∞]`. -/
theorem max_coeffGrowthRate_le_mul {a b : PowerSeries ℝ≥0∞} (ha : coeff 0 a ≠ 0)
    (hb : coeff 0 b ≠ 0) : max (coeffGrowthRate a) (coeffGrowthRate b) ≤ coeffGrowthRate (a * b) :=
  max_le (coeffGrowthRate_le_mul_right a hb)
    (mul_comm a b ▸ coeffGrowthRate_le_mul_right b ha)

/-- **The growth rate of a product is the larger growth rate**, for finite coefficients and
nonzero constant terms. -/
theorem coeffGrowthRate_mul {a b : PowerSeries ℝ≥0∞} (ha0 : coeff 0 a ≠ 0) (hb0 : coeff 0 b ≠ 0)
    (ha : ∀ n, coeff n a ≠ ⊤) (hb : ∀ n, coeff n b ≠ ⊤) :
    coeffGrowthRate (a * b) = max (coeffGrowthRate a) (coeffGrowthRate b) := by
  refine le_antisymm ?_ (max_coeffGrowthRate_le_mul ha0 hb0)
  have h := min_le_radiusENNReal_mul ha hb
  simp only [radiusENNReal] at h
  rcases le_total (coeffGrowthRate a) (coeffGrowthRate b) with hab | hab
  · rw [min_eq_right (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_right _ _)
  · rw [min_eq_left (ENNReal.inv_le_inv.2 hab), ENNReal.inv_le_inv] at h
    exact h.trans (le_max_left _ _)

end PowerSeries

namespace NonnegKernel

variable {ι : Type*}

theorem coeff_zero_tabooRowSumSeries (K : NonnegKernel ι) (o : ι) :
    coeff 0 (tabooRowSumSeries K o) = 1 := by
  rw [coeff_tabooRowSumSeries, pow_zero, one_smul]

theorem coeff_zero_transitionSeries_self (K : NonnegKernel ι) (o : ι) :
    coeff 0 (transitionSeries K o o) = 1 := by
  rw [coeff_transitionSeries, pow_zero, one_apply_self]

/-- **The last-visit factorization**: the row-sum series at `o` is the geometric (renewal)
series of the first-return series times the taboo row-sum series, `Σ = B_o / (1 - F_o)` in
subtraction-free form. -/
theorem rowSumSeries_eq_renewalSeries_mul (K : NonnegKernel ι) (o : ι) :
    rowSumSeries K o = renewalSeries (firstReturnSeries K o) * tabooRowSumSeries K o := by
  rw [rowSumSeries_eq_mul, transitionSeries_self_eq_renewalSeries]

/-- The last-visit factorization in renewal form: `Σ = B_o + F_o · Σ`. -/
theorem rowSumSeries_eq_add_mul (K : NonnegKernel ι) (o : ι) :
    rowSumSeries K o = tabooRowSumSeries K o + firstReturnSeries K o * rowSumSeries K o := by
  rw [rowSumSeries_eq_renewalSeries_mul]
  nth_rewrite 1 [renewalSeries_eq_one_add_mul]
  ring

/-- The last-visit factorization at a point: `Σ(z) = (1 - F_o(z))⁻¹ · B_o(z)`, with the truncated
subtraction of `[0, ∞]`. -/
theorem evalENNReal_rowSumSeries (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    evalENNReal (rowSumSeries K o) z =
      (1 - evalENNReal (firstReturnSeries K o) z)⁻¹ * evalENNReal (tabooRowSumSeries K o) z := by
  rw [rowSumSeries_eq_renewalSeries_mul, evalENNReal_mul, evalENNReal_renewalSeries_eq_inv]

/-- **The row-sum series is finite at `z` iff `F_o(z) < 1` and `B_o(z) < ∞`.** -/
theorem evalENNReal_rowSumSeries_ne_top_iff (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    evalENNReal (rowSumSeries K o) z ≠ ⊤ ↔
      evalENNReal (firstReturnSeries K o) z < 1 ∧ evalENNReal (tabooRowSumSeries K o) z ≠ ⊤ := by
  have h0 : coeff 0 (renewalSeries (firstReturnSeries K o)) ≠ 0 := by
    rw [← transitionSeries_self_eq_renewalSeries, coeff_zero_transitionSeries_self]
    exact one_ne_zero
  rw [rowSumSeries_eq_renewalSeries_mul, evalENNReal_mul_ne_top_iff h0
    (by rw [coeff_zero_tabooRowSumSeries]; exact one_ne_zero), Ne,
    evalENNReal_renewalSeries_eq_top_iff, not_le]

/-- **The row growth rate is at least the convergence norm and the taboo growth rate**, for every
kernel. -/
theorem max_le_rowGrowthRate (K : NonnegKernel ι) (o : ι) :
    max (convergenceNorm K o) (coeffGrowthRate (tabooRowSumSeries K o)) ≤ rowGrowthRate K o := by
  rw [rowGrowthRate_eq_coeffGrowthRate, convergenceNorm_eq_coeffGrowthRate, rowSumSeries_eq_mul]
  exact max_coeffGrowthRate_le_mul (by rw [coeff_zero_transitionSeries_self]; exact one_ne_zero)
    (by rw [coeff_zero_tabooRowSumSeries]; exact one_ne_zero)

/-- **The row growth rate is the larger of the convergence norm and the taboo growth rate**, when
every coefficient of the taboo row-sum series at `o` is finite. -/
theorem rowGrowthRate_eq_max (K : NonnegKernel ι) (o : ι)
    (hB : ∀ m, coeff m (tabooRowSumSeries K o) ≠ ⊤) :
    rowGrowthRate K o = max (convergenceNorm K o) (coeffGrowthRate (tabooRowSumSeries K o)) := by
  refine le_antisymm ?_ (max_le_rowGrowthRate K o)
  rcases eq_or_ne (convergenceNorm K o) ⊤ with h | h
  · rw [h, max_eq_left le_top]
    exact le_top
  rw [rowGrowthRate_eq_coeffGrowthRate, convergenceNorm_eq_coeffGrowthRate, rowSumSeries_eq_mul,
    coeffGrowthRate_mul (by rw [coeff_zero_transitionSeries_self]; exact one_ne_zero)
      (by rw [coeff_zero_tabooRowSumSeries]; exact one_ne_zero)
      (fun n => by rw [coeff_transitionSeries]; exact pow_apply_self_ne_top h n) hB]

theorem coeff_tabooRowSumSeries_le (K : NonnegKernel ι) (o : ι) (m : ℕ) :
    coeff m (tabooRowSumSeries K o) ≤ (K ^ m • fun _ => (1 : ℝ≥0∞)) o := by
  rw [coeff_tabooRowSumSeries]
  exact smul_mono_left (pow_le_pow_of_le (taboo_le K {o}) m) _ o

/-- The row growth rate is the larger of the two rates when every row sum `(K ^ n • 1) o` is
finite. -/
theorem rowGrowthRate_eq_max_of_pow_smul_ne_top (K : NonnegKernel ι) {o : ι}
    (h : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤) :
    rowGrowthRate K o = max (convergenceNorm K o) (coeffGrowthRate (tabooRowSumSeries K o)) :=
  rowGrowthRate_eq_max K o fun m => ne_top_of_le_ne_top (h m) (coeff_tabooRowSumSeries_le K o m)

/-- **Attainment of the row growth rate** at `o` iff `F_o(1/ρ) < 1` and `B_o(1/ρ) < ∞`, `ρ` the
row growth rate at `o`, at every rate. -/
theorem isRowGrowthRateAttained_iff_lt_one_and_ne_top (K : NonnegKernel ι) (o : ι) :
    IsRowGrowthRateAttained K o ↔
      evalENNReal (firstReturnSeries K o) (rowGrowthRate K o)⁻¹ < 1 ∧
        evalENNReal (tabooRowSumSeries K o) (rowGrowthRate K o)⁻¹ ≠ ⊤ :=
  (isRowGrowthRateAttained_iff K o).trans (evalENNReal_rowSumSeries_ne_top_iff K o _)

theorem potential_one_eq_evalENNReal_rowSumSeries (K : NonnegKernel ι) (i : ι) :
    potential K 1 i = evalENNReal (rowSumSeries K i) 1 := by
  simp only [potential_apply, evalENNReal_apply, coeff_rowSumSeries, one_pow, mul_one]
  rfl

/-- **The potential of `1` at `o` is finite iff `F_o(1) < 1` and `B_o(1) < ∞`.** -/
theorem potential_one_ne_top_iff (K : NonnegKernel ι) (o : ι) :
    potential K 1 o ≠ ⊤ ↔
      evalENNReal (firstReturnSeries K o) 1 < 1 ∧ evalENNReal (tabooRowSumSeries K o) 1 ≠ ⊤ := by
  rw [potential_one_eq_evalENNReal_rowSumSeries, evalENNReal_rowSumSeries_ne_top_iff]

namespace IsIrreducible

variable {K : NonnegKernel ι}

/-- **Finiteness of the potential of `1` is the same at every state** of an irreducible kernel. -/
theorem potential_one_ne_top_iff (hK : K.IsIrreducible) (i j : ι) :
    potential K 1 i ≠ ⊤ ↔ potential K 1 j ≠ ⊤ := by
  have key : ∀ i j, potential K 1 i ≠ ⊤ → potential K 1 j ≠ ⊤ := fun i j hi => by
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
    rw [potential_one_eq_evalENNReal_rowSumSeries] at hi ⊢
    have hle := mul_evalENNReal_rowSumSeries_le K a i j 1
    rw [one_pow, mul_one] at hle
    intro htop
    rw [htop, ENNReal.mul_top ha] at hle
    exact hi (top_le_iff.1 hle)
  exact ⟨key i j, key j i⟩

/-- At an irreducible kernel the attainment of the row growth rate at `i` reads at any state `j`:
`F_j(1/ρ) < 1` and `B_j(1/ρ) < ∞`. -/
theorem isRowGrowthRateAttained_iff_lt_one_and_ne_top (hK : K.IsIrreducible) (i j : ι) :
    IsRowGrowthRateAttained K i ↔
      evalENNReal (firstReturnSeries K j) (rowGrowthRate K j)⁻¹ < 1 ∧
        evalENNReal (tabooRowSumSeries K j) (rowGrowthRate K j)⁻¹ ≠ ⊤ :=
  (hK.isRowGrowthRateAttained_iff i j).trans
    (NonnegKernel.isRowGrowthRateAttained_iff_lt_one_and_ne_top K j)

/-- **At an irreducible kernel with finite row sums at one state, the row growth rate is the
larger of the convergence norm and the taboo growth rate at every state.** -/
theorem rowGrowthRate_eq_max (hK : K.IsIrreducible) {o : ι}
    (h : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤) (i j : ι) :
    rowGrowthRate K i = max (convergenceNorm K j) (coeffGrowthRate (tabooRowSumSeries K j)) := by
  rw [hK.rowGrowthRate_eq i j]
  refine rowGrowthRate_eq_max_of_pow_smul_ne_top K fun n htop => ?_
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero o j
  have hle := pow_apply_mul_le_pow_add_smul K (fun _ => (1 : ℝ≥0∞)) a n o j
  rw [htop, ENNReal.mul_top ha] at hle
  exact h (n + a) (top_le_iff.1 hle)

end IsIrreducible

end NonnegKernel
