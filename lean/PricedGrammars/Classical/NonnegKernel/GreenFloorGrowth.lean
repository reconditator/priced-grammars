/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Classical.NonnegKernel.TabooGap

/-!
# Row growth under a floor on the Green function, and under a uniform return to a finite set

For a nonnegative kernel `K` on an arbitrary type `ι`, three ways of bounding the row sums
`(K^k 𝟙)(i)` by returns to a small set of states.

*A floor on a Green column.* If `c ≤ G(j, o) = Σ_m K^m(j, o)` at every state `j`, then
`c (K^k 𝟙)(i) ≤ Σ_{m} K^{k+m}(i, o)` for every `k`: each unit of mass at time `k` carries at least
`c` expected visits to `o` afterwards. If moreover `G(o, o) < ∞` and `c > 0`, the row sums at `o`
are bounded by `G(o, o)/c`, so the row growth rate at `o` is at most one.

*A floor on the mass that reaches a state.* If from every state other than `o` the paths that reach
`o` for the first time carry mass at least `c > 0`, then the paths from `o` that stay off `o` for
`n ≥ 1` steps carry mass at most `F(o, o)/c`, with `F(o, o)` the first-return mass. So a
first-return mass at most one, the value one included, bounds the row growth rate at `o` by one.

*A uniform return.* If a finite set `F` collects, within `n₀` steps, mass at least `c > 0` from
every state, `c ≤ Σ_{j ≤ n₀} Σ_{S ∈ F} K^j(i, S)`, then at an irreducible kernel the row growth
rate equals the convergence norm at every state: the total mass grows no faster than the returns.

## Main results

* `NonnegKernel.potential_taboo_smul_le_potential` — `(taboo K H)`'s potential of `K d` is at most
  `K`'s potential of `d`; no hypothesis.
* `NonnegKernel.mul_pow_smul_one_le_tsum_pow_apply` — under `c ≤ G(·, o)`:
  `c (K^k 𝟙)(i) ≤ Σ_m K^{k+m}(i, o)`.
* `NonnegKernel.rowGrowthRate_le_one_of_le_green` — under `c ≤ G(·, o)`, `c ≠ 0` and
  `G(o, o) < ∞`: the row growth rate at `o` is at most one.
* `NonnegKernel.rowGrowthRate_le_one_of_le_potential_taboo` — first-passage mass to `o` at least
  `c ≠ 0` from every other state and `F(o, o) ≤ 1`: the row growth rate at `o` is at most one.
* `NonnegKernel.IsIrreducible.rowGrowthRate_eq_convergenceNorm_of_le_sum` — irreducible, a finite
  set `F`, `n₀` and `c ≠ 0` with `c ≤ Σ_{j ≤ n₀} Σ_{S ∈ F} K^j(i, S)` at every `i`: the row growth
  rate equals the convergence norm at every state.

## Modeling decisions

* Values lie in `[0, ∞]`; the Green function is `NonnegKernel.green`, the row sums are
  `K ^ k • 1`, the growth rates are `NonnegKernel.rowGrowthRate` (limsup of the `k`-th roots of
  the row sums) and `NonnegKernel.convergenceNorm`.
* The uniform return counts the steps `0, …, n₀` (the state itself at step `0` included).

## Scope

* The floor on the Green column is asked at every state, the floor on the first passages at every
  state other than `o`; each bound of the row growth rate is stated at `o` only (finiteness of
  `G(i, o)` at other states is not assumed).
* The uniform-return equality uses irreducibility (through a subinvariant vector at every rate
  above the convergence norm); without it only `convergenceNorm ≤ rowGrowthRate` holds in general.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.

## Tags

nonnegative kernel, Green function, first passage, row growth rate, convergence norm, uniform return
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- **The taboo potential of a first step is below the potential**: for every set `H` and source
`d`, `(taboo K H)`'s potential of `K • d` is at most `K`'s potential of `d`. -/
theorem potential_taboo_smul_le_potential (K : NonnegKernel ι) (H : Set ι) (d : ι → ℝ≥0∞) :
    (K.taboo H).potential (K • d) ≤ K.potential d := by
  have hP := K.potential_eq d
  have hKP : K • K.potential d ≤ K.potential d := by
    conv_rhs => rw [hP]
    exact le_add_self
  refine (potential_le_of_le _ ?_).trans hKP
  calc K • d + K.taboo H • (K • K.potential d) ≤ K • d + K • (K • K.potential d) :=
        add_le_add le_rfl (smul_mono_left (taboo_le K H) _)
    _ = K • K.potential d := by rw [← smul_add, ← hP]

/-- **A floor on a Green column bounds the row sums by the later visits**: if `c ≤ G(j, o)` at
every state `j`, then `c (K^k 𝟙)(i) ≤ Σ_m K^{k+m}(i, o)`. -/
theorem mul_pow_smul_one_le_tsum_pow_apply {K : NonnegKernel ι} {o : ι} {c : ℝ≥0∞}
    (h : ∀ j, c ≤ K.green j o) (k : ℕ) (i : ι) :
    c * (K ^ k • fun _ => (1 : ℝ≥0∞)) i ≤ ∑' m, (K ^ (k + m)) i o := by
  rw [smul_apply, ← ENNReal.tsum_mul_left]
  calc ∑' j, c * ((K ^ k) i j * 1) ≤ ∑' j, (K ^ k) i j * K.green j o :=
        ENNReal.tsum_le_tsum fun j => by rw [mul_one, mul_comm]; gcongr; exact h j
    _ = ∑' m, (K ^ (k + m)) i o := by
        simp_rw [green_apply, ← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun m => ?_
        rw [pow_add, mul_apply]

/-- **A floor on a Green column with a finite return series caps the row growth rate at one**: if
`c ≤ G(j, o)` at every state `j`, `c ≠ 0` and `G(o, o) < ∞`, then the row sums at `o` are at most
`G(o, o)/c` and the row growth rate at `o` is at most one. -/
theorem rowGrowthRate_le_one_of_le_green {K : NonnegKernel ι} {o : ι} {c : ℝ≥0∞}
    (h : ∀ j, c ≤ K.green j o) (hc : c ≠ 0) (hG : K.green o o ≠ ⊤) : K.rowGrowthRate o ≤ 1 := by
  rw [rowGrowthRate_eq_coeffGrowthRate]
  refine coeffGrowthRate_le_of_coeff_le_mul_pow (C := K.green o o / c)
    (ENNReal.div_ne_top hG hc) fun m => ?_
  rw [coeff_rowSumSeries, one_pow, mul_one, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inr hG),
    mul_comm]
  refine (mul_pow_smul_one_le_tsum_pow_apply h m o).trans ?_
  rw [green_apply]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective m) _

/-- The mass of the first passages from `o` back to `o`, read as a potential of the taboo kernel, is
the first-return mass. -/
theorem potential_taboo_smul_indicator_apply_self (K : NonnegKernel ι) (o : ι) :
    (K.taboo {o}).potential (K • ({o} : Set ι).indicator 1) o =
      (K.firstReturnSeries o).evalENNReal 1 := by
  have hcol : K • ({o} : Set ι).indicator (1 : ι → ℝ≥0∞) = fun j => K j o * 1 := funext fun j => by
    rw [smul_apply, tsum_eq_single o fun S hS => by
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hS), mul_zero]]
    simp
  have hsucc : ∀ n, (K.taboo {o} ^ n • fun j => K j o * 1) o =
      coeff (n + 1) (K.firstReturnSeries o) * 1 ^ (n + 1) := fun n => by
    rw [smul_column, firstReturnSeries, coeff_succ_firstPassageSeries, one_pow]
  have hzero : coeff 0 (K.firstReturnSeries o) * 1 ^ 0 = 0 := by
    rw [firstReturnSeries, coeff_zero_firstPassageSeries, zero_mul]
  calc (K.taboo {o}).potential (K • ({o} : Set ι).indicator 1) o
      = ∑' n, coeff (n + 1) (K.firstReturnSeries o) * 1 ^ (n + 1) := by
        rw [hcol, potential_apply]
        exact tsum_congr hsucc
    _ = (K.firstReturnSeries o).evalENNReal 1 := by
        rw [PowerSeries.evalENNReal_apply, tsum_eq_zero_add' (f := fun n =>
          coeff n (K.firstReturnSeries o) * 1 ^ n) ENNReal.summable, hzero, zero_add]

/-- **Under a floor on first passages the mass that stays off `o` is bounded by the returns**: if
from every state other than `o` the first passages to `o` carry mass at least `c`, then
`c (taboo K {o} ^ (n + 1) 𝟙)(o)` is at most the first-return mass at `o`, for every `n`. -/
theorem mul_taboo_pow_succ_smul_one_le {K : NonnegKernel ι} {o : ι} {c : ℝ≥0∞}
    (h : ∀ j, j ≠ o → c ≤ (K.taboo {o}).potential (K • ({o} : Set ι).indicator 1) j) (n : ℕ) :
    c * (K.taboo {o} ^ (n + 1) • fun _ => (1 : ℝ≥0∞)) o ≤
      (K.firstReturnSeries o).evalENNReal 1 := by
  rw [← potential_taboo_smul_indicator_apply_self]
  set T := K.taboo {o} with hTdef
  set E := T.potential (K • ({o} : Set ι).indicator 1) with hEdef
  have hE : T • E ≤ E := by
    conv_rhs => rw [hEdef, potential_eq]
    exact le_add_self
  have hpow : ∀ n, T ^ n • E ≤ E := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul]; exact (smul_mono_right _ hE).trans ih
  have hc : T • (fun _ => c) ≤ T • E := fun i => by
    rw [smul_apply, smul_apply]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j = o
    · rw [hTdef, taboo_apply_of_mem K (Set.mem_singleton_iff.2 hj), zero_mul, zero_mul]
    · exact mul_le_mul' le_rfl (h j hj)
  calc c * (T ^ (n + 1) • fun _ => (1 : ℝ≥0∞)) o = (T ^ (n + 1) • fun _ => c) o := by
        rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by rw [mul_one, mul_comm]
    _ ≤ (T ^ (n + 1) • E) o := by
        rw [pow_succ, mul_smul, mul_smul]
        exact smul_mono_right _ hc o
    _ ≤ E o := hpow _ o

/-- **A floor on first passages with first-return mass at most one caps the row growth rate at
one**: if from every state other than `o` the first passages to `o` carry mass at least `c ≠ 0`, and
the first-return mass at `o` is at most one, then the row growth rate at `o` is at most one. -/
theorem rowGrowthRate_le_one_of_le_potential_taboo {K : NonnegKernel ι} {o : ι} {c : ℝ≥0∞}
    (h : ∀ j, j ≠ o → c ≤ (K.taboo {o}).potential (K • ({o} : Set ι).indicator 1) j)
    (hc : c ≠ 0) (hF : (K.firstReturnSeries o).evalENNReal 1 ≤ 1) : K.rowGrowthRate o ≤ 1 := by
  have hC : max 1 c⁻¹ ≠ ⊤ := max_ne_top ENNReal.one_ne_top (ENNReal.inv_ne_top.2 hc)
  have hb : ∀ n, coeff n (K.tabooRowSumSeries o) ≤ max 1 c⁻¹ := fun n => by
    rw [coeff_tabooRowSumSeries]
    rcases n with _ | n
    · rw [pow_zero, one_smul]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]
      exact (mul_taboo_pow_succ_smul_one_le h n).trans hF
  rw [rowGrowthRate_eq_max K o fun n => ne_top_of_le_ne_top hC (hb n)]
  refine max_le ((evalENNReal_firstReturnSeries_one_le_one_iff K o).1 hF)
    (coeffGrowthRate_le_of_coeff_le_mul_pow hC fun n => ?_)
  rw [one_pow, mul_one]
  exact hb n

/-- **A uniform return to a finite set fixes the row growth rate at the convergence norm**: for an
irreducible kernel, a finite set `F`, a number of steps `n₀` and `c ≠ 0` with
`c ≤ Σ_{j ≤ n₀} Σ_{S ∈ F} K^j(i, S)` at every state `i`, the row growth rate equals the
convergence norm at every state. -/
theorem IsIrreducible.rowGrowthRate_eq_convergenceNorm_of_le_sum {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (F : Finset ι) (n₀ : ℕ) {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∀ i, c ≤ ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ F, (K ^ j) i S) (i : ι) :
    K.rowGrowthRate i = K.convergenceNorm i := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun r hr => ?_)
    (convergenceNorm_le_rowGrowthRate K i)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  obtain ⟨x, hx0, hxt, hx⟩ := hK.exists_smul_le_of_lt hr hrt
  have hpow := pow_smul_le_pow_smul_of_smul_le hx
  have hentry : ∀ m S, (K ^ m) i S ≤ r ^ m * (x i / x S) := fun m S => by
    rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (hx0 S)) (Or.inl (hxt S))]
    calc (K ^ m) i S * x S ≤ (K ^ m • x) i := by
          rw [smul_apply]; exact ENNReal.le_tsum (f := fun j => (K ^ m) i j * x j) S
      _ ≤ (r ^ m • x) i := hpow m i
      _ = r ^ m * x i := rfl
  set C : ℝ≥0∞ := ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ F, r ^ j * (x i / x S) with hCdef
  have hC : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hrt) (ENNReal.div_ne_top (hxt i) (hx0 S))
  rw [rowGrowthRate_eq_coeffGrowthRate]
  refine coeffGrowthRate_le_of_coeff_le_mul_pow (C := C / c) (ENNReal.div_ne_top hC hc)
    fun k => ?_
  rw [coeff_rowSumSeries, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hc)
      (Or.inr (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hrt))),
    mul_comm, smul_apply, ← ENNReal.tsum_mul_left]
  calc ∑' R, c * ((K ^ k) i R * 1)
      ≤ ∑' R, (K ^ k) i R * ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ F, (K ^ j) R S :=
        ENNReal.tsum_le_tsum fun R => by rw [mul_one, mul_comm]; gcongr; exact h R
    _ = ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ F, (K ^ (k + j)) i S := by
        simp_rw [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [pow_add, mul_apply]
    _ ≤ ∑ j ∈ Finset.range (n₀ + 1), ∑ S ∈ F, r ^ (k + j) * (x i / x S) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun S _ => hentry _ S
    _ = C * r ^ k := by
        rw [hCdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [pow_add]; ring

end NonnegKernel
