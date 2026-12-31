/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.ENNRealPowerSeries
public import PricedGrammars.Classical.NonnegKernel.Potential

/-!
# Taboo kernels, first passage and the renewal identity

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) and a set `H`, the *taboo
kernel* `NonnegKernel.taboo K H` is `K` with every transition into `H` deleted (Chung's taboo
kernel `ₕP`). At a state `o` it carries the classical generating functions of the excursions from
`o`, as power series with coefficients in `[0, ∞]`:
* the transition series `P_ij(z) = ∑ n, (K ^ n) i j zⁿ`;
* the first-passage series `F_io(z)`, whose coefficient `n + 1` is the mass of the paths from `i`
  that reach `o` for the first time at step `n + 1`, and the first-return series `F_oo(z)`;
* the taboo row-sum series, whose coefficient `m` is the row sum at `o` of the `m`-th power of the
  taboo kernel (the total mass of the paths from `o` that have not come back to `o`; `1` at
  `m = 0`), and the row-sum series `∑ n, (K ^ n • 1) i zⁿ` of the powers.
The first-entrance and last-exit decompositions give, as identities of power series (hence of
their values at every `z ∈ [0, ∞]`), `P_io = F_io · P_oo` for `i ≠ o`, the renewal identity
`P_oo = 1 / (1 - F_oo)`, and `(row sums at o) = P_oo · (taboo row sums at o)`.

## Main definitions

* `NonnegKernel.taboo K H` — the kernel `K` with the transitions into `H` deleted.
* `NonnegKernel.transitionSeries K i j` — `∑ n, (K ^ n) i j Xⁿ`.
* `NonnegKernel.firstPassageSeries K o i` — the first-passage series from `i` to `o`;
  `NonnegKernel.firstReturnSeries K o` — the first-return series at `o`.
* `NonnegKernel.tabooRowSumSeries K o` — the series of the row sums at `o` of the powers of the
  taboo kernel.
* `NonnegKernel.rowSumSeries K i` — `∑ n, (K ^ n • 1) i Xⁿ`.

## Main results

* `NonnegKernel.pow_smul_eq_firstEntrance`, `NonnegKernel.pow_smul_eq_lastExit` — the
  first-entrance and last-exit decompositions of `K ^ n • y` at a state, with no hypothesis.
* `NonnegKernel.pow_apply_eq_firstPassage` — `(K ^ n) i o = (taboo K {o} ^ n) i o +
  ∑_{k < n} (first passage at k + 1) · (K ^ (n - 1 - k)) o o`.
* `NonnegKernel.transitionSeries_eq_firstPassageSeries_mul` — `P_io = F_io · P_oo` for `i ≠ o`;
  `NonnegKernel.transitionSeries_self_eq_one_add_mul` — `P_oo = 1 + F_oo · P_oo`.
* `NonnegKernel.transitionSeries_self_eq_renewalSeries` — **the renewal identity**:
  `P_oo` is the renewal series of `F_oo`; hence
  `NonnegKernel.evalENNReal_transitionSeries_self` — `P_oo(z) = ∑' k, F_oo(z) ^ k`.
* `NonnegKernel.rowSumSeries_eq_mul` — the row sums of the powers at `o` are `P_oo` times the
  taboo row sums.
* `NonnegKernel.green_apply_self_eq` — `green K o o = ∑' k, F_oo(1) ^ k = (1 - F_oo(1))⁻¹`;
  `NonnegKernel.green_apply_self_eq_top_iff` — `green K o o = ∞` iff `1 ≤ F_oo(1)`.

## Modeling decisions

* The taboo kernel lives on the full index type, so that it composes with `K`; it is not the
  restriction `NonnegKernel.restrict K Hᶜ` (which changes the index type), though the two carry the
  same entries between states outside `H`.
* Masses are sums in `[0, ∞]`: every identity holds for every kernel, with infinite entries and
  infinite row sums allowed; the coefficients of the series may be `∞`.
* The first-passage coefficient at `0` is `0`, also from `i = o` (a visit at time `0` is not a
  passage).

## Scope

* No probabilistic reading (hitting times, a Markov chain) is built: the coefficients are masses
  of paths of the kernel.
* Recurrence and the convergence norm are not treated here; the radius of the transition series
  is read in `PricedGrammars/Classical/NonnegKernel/GlobalRate.lean`.

## References

K. L. Chung, *Markov Chains with Stationary Transition Probabilities*, 2nd ed., Springer 1967,
§I.9 (taboo probabilities); D. Vere-Jones, *Geometric ergodicity in denumerable Markov chains*,
Quart. J. Math. 13 (1962); E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed.,
Springer 1981, ch. 6.

## Tags

nonnegative kernel, taboo kernel, first passage, first return, renewal identity, generating
function

-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-! ## The taboo kernel -/

/-- The **taboo kernel**: `K` with every transition into `H` deleted. -/
def taboo (K : NonnegKernel ι) (H : Set ι) : NonnegKernel ι := fun i j => Hᶜ.indicator (K i) j

theorem taboo_apply_of_mem (K : NonnegKernel ι) {H : Set ι} {j : ι} (hj : j ∈ H) (i : ι) :
    taboo K H i j = 0 :=
  Set.indicator_of_notMem (Set.notMem_compl_iff.2 hj) _

theorem taboo_apply_of_notMem (K : NonnegKernel ι) {H : Set ι} {j : ι} (hj : j ∉ H) (i : ι) :
    taboo K H i j = K i j :=
  Set.indicator_of_mem hj _

theorem taboo_le (K : NonnegKernel ι) (H : Set ι) : taboo K H ≤ K := fun i j => by
  by_cases hj : j ∈ H
  · rw [taboo_apply_of_mem K hj]
    exact zero_le
  · rw [taboo_apply_of_notMem K hj]

/-- Splitting the action at a state `o`: the taboo part and the step into `o`. -/
theorem smul_eq_taboo_smul_add (K : NonnegKernel ι) (o : ι) (y : ι → ℝ≥0∞) :
    K • y = taboo K {o} • y + fun i => K i o * y o := by
  classical
  funext i
  rw [Pi.add_apply, smul_apply, smul_apply, ENNReal.tsum_eq_add_tsum_ite o, add_comm]
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hj : j = o
  · rw [if_pos hj, taboo_apply_of_mem K (by simpa using hj), zero_mul]
  · rw [if_neg hj, taboo_apply_of_notMem K (by simpa using hj)]

/-- The action of `K ^ k` on the column `fun j => K j o * c`. -/
theorem pow_smul_column (K : NonnegKernel ι) (o : ι) (c : ℝ≥0∞) (k : ℕ) (i : ι) :
    (K ^ k • fun j => K j o * c) i = (K ^ (k + 1)) i o * c := by
  rw [smul_apply, pow_succ, mul_apply]
  calc ∑' j, (K ^ k) i j * (K j o * c) = ∑' j, (K ^ k) i j * K j o * c :=
        tsum_congr fun j => (mul_assoc _ _ _).symm
    _ = _ := ENNReal.tsum_mul_right

/-- The action of `L ^ k` on the column `fun j => K j o * c`, for any kernel `L`. -/
theorem smul_column (L K : NonnegKernel ι) (o : ι) (c : ℝ≥0∞) (i : ι) :
    (L • fun j => K j o * c) i = (L * K) i o * c := by
  rw [smul_apply, mul_apply]
  calc ∑' j, L i j * (K j o * c) = ∑' j, L i j * K j o * c :=
        tsum_congr fun j => (mul_assoc _ _ _).symm
    _ = _ := ENNReal.tsum_mul_right

/-- **The first-entrance decomposition**: split every path at its first step into `o`. -/
theorem pow_smul_eq_firstEntrance (K : NonnegKernel ι) (o : ι) (y : ι → ℝ≥0∞) (n : ℕ) :
    K ^ n • y = taboo K {o} ^ n • y +
      ∑ k ∈ Finset.range n, taboo K {o} ^ k • fun i => K i o * (K ^ (n - 1 - k) • y) o := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul K n y).2, smul_eq_taboo_smul_add K o]
    nth_rewrite 1 [ih]
    rw [smul_add, Finset.smul_sum, Finset.sum_range_succ', ← mul_smul, ← pow_succ', pow_zero,
      one_smul, Nat.sub_zero, Nat.add_sub_cancel, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← mul_smul, ← pow_succ']
    have : n - (k + 1) = n - 1 - k := by omega
    rw [this]

/-- **The last-exit decomposition**: split every path at its last visit to `o`. -/
theorem pow_smul_eq_lastExit (K : NonnegKernel ι) (o : ι) (y : ι → ℝ≥0∞) (n : ℕ) :
    K ^ n • y = taboo K {o} ^ n • y +
      ∑ k ∈ Finset.range n, K ^ k • fun i => K i o * (taboo K {o} ^ (n - 1 - k) • y) o := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul K n y).1, smul_eq_taboo_smul_add K o, smul_add, ih,
      ← (pow_succ_smul _ n y).1, Finset.sum_range_succ, add_assoc]
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [h0, pow_zero, one_smul]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.1 hk
    have : n + 1 - 1 - k = n - 1 - k + 1 := by omega
    rw [this, (pow_succ_smul _ (n - 1 - k) y).1]

/-! ## The series -/

/-- The **transition series** `∑ n, (K ^ n) i j Xⁿ`. -/
def transitionSeries (K : NonnegKernel ι) (i j : ι) : PowerSeries ℝ≥0∞ := mk fun n => (K ^ n) i j

/-- The **first-passage series** from `i` to `o`: coefficient `n + 1` is
`(taboo K {o} ^ n * K) i o`, the mass of the paths from `i` reaching `o` for the first time at
step `n + 1`; coefficient `0` is `0`. -/
def firstPassageSeries (K : NonnegKernel ι) (o i : ι) : PowerSeries ℝ≥0∞ :=
  X * mk fun n => (taboo K {o} ^ n * K) i o

/-- The **first-return series** at `o`. -/
def firstReturnSeries (K : NonnegKernel ι) (o : ι) : PowerSeries ℝ≥0∞ := firstPassageSeries K o o

/-- The **taboo row-sum series** at `o`: coefficient `m` is `(taboo K {o} ^ m • 1) o`, the row sum
at `o` of the `m`-th power of the taboo kernel. -/
def tabooRowSumSeries (K : NonnegKernel ι) (o : ι) : PowerSeries ℝ≥0∞ :=
  mk fun m => (taboo K {o} ^ m • fun _ => (1 : ℝ≥0∞)) o

/-- The **row-sum series** `∑ n, (K ^ n • 1) i Xⁿ` of the powers. -/
def rowSumSeries (K : NonnegKernel ι) (i : ι) : PowerSeries ℝ≥0∞ :=
  mk fun n => (K ^ n • fun _ => (1 : ℝ≥0∞)) i

theorem coeff_transitionSeries (K : NonnegKernel ι) (i j : ι) (n : ℕ) :
    coeff n (transitionSeries K i j) = (K ^ n) i j := coeff_mk _ _

theorem coeff_zero_firstPassageSeries (K : NonnegKernel ι) (o i : ι) :
    coeff 0 (firstPassageSeries K o i) = 0 := coeff_zero_X_mul _

theorem coeff_succ_firstPassageSeries (K : NonnegKernel ι) (o i : ι) (n : ℕ) :
    coeff (n + 1) (firstPassageSeries K o i) = (taboo K {o} ^ n * K) i o := by
  rw [firstPassageSeries, coeff_succ_X_mul, coeff_mk]

theorem coeff_tabooRowSumSeries (K : NonnegKernel ι) (o : ι) (m : ℕ) :
    coeff m (tabooRowSumSeries K o) = (taboo K {o} ^ m • fun _ => (1 : ℝ≥0∞)) o := coeff_mk _ _

theorem coeff_rowSumSeries (K : NonnegKernel ι) (i : ι) (n : ℕ) :
    coeff n (rowSumSeries K i) = (K ^ n • fun _ => (1 : ℝ≥0∞)) i := coeff_mk _ _

/-- **First passage, coefficientwise.** -/
theorem pow_apply_eq_firstPassage (K : NonnegKernel ι) (o i : ι) (n : ℕ) :
    (K ^ n) i o = (taboo K {o} ^ n) i o +
      ∑ k ∈ Finset.range n, (taboo K {o} ^ k * K) i o * (K ^ (n - 1 - k)) o o := by
  have h := congrFun (pow_smul_eq_firstEntrance K o (fun j => (1 : NonnegKernel ι) j o) n) i
  have hcol : ∀ (L : NonnegKernel ι) j, (L • fun j => (1 : NonnegKernel ι) j o) j = L j o :=
    fun L j => by rw [smul_apply]; exact tsum_mul_one o (L j)
  rw [hcol, Pi.add_apply, hcol, Finset.sum_apply] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_column, hcol]

theorem taboo_pow_apply_self_eq_zero (K : NonnegKernel ι) (o i : ι) {n : ℕ} (hn : n ≠ 0) :
    (taboo K {o} ^ n) i o = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, mul_apply]
  exact ENNReal.tsum_eq_zero.2 fun j => by
    rw [taboo_apply_of_mem K (Set.mem_singleton o), mul_zero]

/-- The coefficient form of the product `F_io · P_oo` of the first-passage series from `i` to `o`
and the transition series at `o`. -/
theorem coeff_firstPassageSeries_mul (K : NonnegKernel ι) (o i : ι) (n : ℕ) :
    coeff n (firstPassageSeries K o i * transitionSeries K o o) =
      ∑ k ∈ Finset.range n, (taboo K {o} ^ k * K) i o * (K ^ (n - 1 - k)) o o := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (firstPassageSeries K o i) * coeff q (transitionSeries K o o)),
    Finset.sum_range_succ', coeff_zero_firstPassageSeries, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_succ_firstPassageSeries, coeff_transitionSeries,
    show n - (k + 1) = n - 1 - k by omega]

/-- **First-passage decomposition**: `P_io = F_io · P_oo` for `i ≠ o`, where `P` is the transition
series and `F_io` the first-passage series from `i` to `o`. -/
theorem transitionSeries_eq_firstPassageSeries_mul (K : NonnegKernel ι) {o i : ι} (h : i ≠ o) :
    transitionSeries K i o = firstPassageSeries K o i * transitionSeries K o o := by
  ext n
  rw [coeff_firstPassageSeries_mul, coeff_transitionSeries, pow_apply_eq_firstPassage]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [one_apply_of_ne h]
  · rw [taboo_pow_apply_self_eq_zero K o i hn.ne', zero_add]

/-- The **renewal equation** at `o`: `P_oo = 1 + F_oo · P_oo`, where `P_oo` is the transition series
and `F_oo` the first-return series at `o`. -/
theorem transitionSeries_self_eq_one_add_mul (K : NonnegKernel ι) (o : ι) :
    transitionSeries K o o = 1 + firstReturnSeries K o * transitionSeries K o o := by
  ext n
  rw [map_add, firstReturnSeries, coeff_firstPassageSeries_mul, coeff_transitionSeries,
    pow_apply_eq_firstPassage, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [taboo_pow_apply_self_eq_zero K o o hn.ne', if_neg hn.ne']

/-- **The renewal identity**: the transition series at `o` is the renewal series of the
first-return series. -/
theorem transitionSeries_self_eq_renewalSeries (K : NonnegKernel ι) (o : ι) :
    transitionSeries K o o = renewalSeries (firstReturnSeries K o) :=
  eq_renewalSeries_of_eq_one_add_mul (coeff_zero_firstPassageSeries K o o)
    (transitionSeries_self_eq_one_add_mul K o)

/-- The renewal identity at a point: `P_oo(z) = ∑' k, F_oo(z) ^ k = (1 - F_oo(z))⁻¹`, where `P_oo`
is the transition series and `F_oo` the first-return series at `o`. -/
theorem evalENNReal_transitionSeries_self (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    evalENNReal (transitionSeries K o o) z = ∑' k, evalENNReal (firstReturnSeries K o) z ^ k := by
  rw [transitionSeries_self_eq_renewalSeries, evalENNReal_renewalSeries]

/-- **The last-exit identity**: the row sums of the powers at `o` are `P_oo` times the taboo row
sums, `P_oo` the transition series at `o`. -/
theorem rowSumSeries_eq_mul (K : NonnegKernel ι) (o : ι) :
    rowSumSeries K o = transitionSeries K o o * tabooRowSumSeries K o := by
  ext n
  rw [coeff_rowSumSeries, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q => coeff p (transitionSeries K o o) * coeff q (tabooRowSumSeries K o)),
    Finset.sum_range_succ', coeff_transitionSeries, coeff_tabooRowSumSeries, pow_zero,
    one_apply_self,
    one_mul, Nat.sub_zero, pow_smul_eq_lastExit K o _ n, Pi.add_apply, Finset.sum_apply, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [pow_smul_column, coeff_transitionSeries, coeff_tabooRowSumSeries,
    show n - (k + 1) = n - 1 - k by omega]

/-- The value of the transition series at `1` is the Green kernel. -/
theorem evalENNReal_transitionSeries_one (K : NonnegKernel ι) (i j : ι) :
    evalENNReal (transitionSeries K i j) 1 = green K i j := by
  simp [evalENNReal_apply, coeff_transitionSeries, green_apply]

/-- **The Green kernel at `(o, o)` from the first-return mass**: `green K o o = ∑' k, F_oo(1)^k`,
that is `(1 - F_oo(1))⁻¹`, `F_oo` the first-return series at `o`. -/
theorem green_apply_self_eq (K : NonnegKernel ι) (o : ι) :
    green K o o = ∑' k, evalENNReal (firstReturnSeries K o) 1 ^ k := by
  rw [← evalENNReal_transitionSeries_one, evalENNReal_transitionSeries_self]

theorem green_apply_self_eq_inv (K : NonnegKernel ι) (o : ι) :
    green K o o = (1 - evalENNReal (firstReturnSeries K o) 1)⁻¹ := by
  rw [green_apply_self_eq, ENNReal.tsum_geometric]

/-- `green K o o = ∞` exactly when the total first-return mass is at least one. -/
theorem green_apply_self_eq_top_iff (K : NonnegKernel ι) (o : ι) :
    green K o o = ⊤ ↔ 1 ≤ evalENNReal (firstReturnSeries K o) 1 := by
  rw [← evalENNReal_transitionSeries_one, transitionSeries_self_eq_renewalSeries,
    evalENNReal_renewalSeries_eq_top_iff]

end NonnegKernel
