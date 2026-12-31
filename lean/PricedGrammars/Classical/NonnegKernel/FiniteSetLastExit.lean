/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible
import PricedGrammars.Classical.Analysis.CoeffGrowthRateBounds
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# The last exit from a finite set and the row growth rate

For a nonnegative kernel `K` on an arbitrary type and a finite set `B`, split every path from a
state `o` at its last step into `B`. The part before is any path from `o` to a state `b ∈ B`; the
part after never steps into `B` again. Write `T_{o b} = Σ_n (K^n)(o, b) zⁿ` for the transition
series and `B_x = Σ_n ((taboo K B)^n 𝟙)(x) zⁿ` for the taboo row-sum series of `B`. Then the row
sums satisfy `(K^n 𝟙)(o) ≤ [zⁿ] (B_o + Σ_{b ∈ B} T_{o b} B_b)`, and, when the row sums at `o` and
the taboo row sums at the states of `B` are finite, the row growth rate at `o` is at most the
largest growth rate of these finitely many series. At `B = {o}` this is the upper half of
`NonnegKernel.rowGrowthRate_eq_max_of_pow_smul_ne_top`.

## Main definitions

* `NonnegKernel.tabooSetRowSumSeries K B o` — the taboo row-sum series of a set `B` at `o`.

## Main results

* `NonnegKernel.pow_smul_eq_lastExit_sum` — the last-exit decomposition of `K^n • y` at a finite
  set, for every kernel.
* `NonnegKernel.rowGrowthRate_le_max_finset` — the row growth rate at `o` is at most the largest of
  the growth rates of `B_o`, of `T_{o b}` and of `B_b` over `b ∈ B`, when the row sums at `o` and
  the taboo row sums at the states of `B` are finite.
* `NonnegKernel.rowGrowthRate_eq_max_finset` — equality when moreover every state of `B` is
  reached from `o`.
* `NonnegKernel.IsIrreducible.rowGrowthRate_le_max_finset` — at an irreducible kernel, the row
  growth rate at `o` is at most the larger of the convergence norm at `o` and the taboo growth
  rates of `B` (same finiteness).
* `NonnegKernel.coeffGrowthRate_transitionSeries_le_convergenceNorm` — the entries `(K^n)(o, b)`
  grow at most at the convergence norm at `o` when `b` reaches `o`.

## Modeling decisions

* Growth rates are `PowerSeries.coeffGrowthRate` of series with coefficients in `[0, ∞]`; the row
  growth rate is `NonnegKernel.rowGrowthRate`.
* The taboo kernel `NonnegKernel.taboo K B` deletes the transitions into `B`; the taboo row sums
  from a state of `B` count the paths that leave it and never return to `B`.

## Scope

* The bound needs finite row sums at `o` and finite taboo row sums at the states of `B`; it is
  false without finiteness already at `B = {o}`
  (`Counterexample.LastVisitFactorization.rowGrowthRate_ne_max`).
* Only finite sets `B` are treated; no statement on the attainment of the rate.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6 (last-exit
decompositions).

## Tags

nonnegative kernel, last exit, taboo kernel, growth rate, finite set
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter

namespace NonnegKernel

variable {ι : Type*}

/-! ## The last-exit decomposition at a finite set -/

/-- The **taboo row-sum series** of a set `B` at `o`: coefficient `m` is
`((taboo K B) ^ m • 1)(o)`, the mass of the paths of length `m` from `o` that never step into
`B`. At `B = {o}` it is `NonnegKernel.tabooRowSumSeries K o`. -/
def tabooSetRowSumSeries (K : NonnegKernel ι) (B : Set ι) (o : ι) : PowerSeries ℝ≥0∞ :=
  mk fun m => (taboo K B ^ m • fun _ => (1 : ℝ≥0∞)) o

theorem coeff_tabooSetRowSumSeries (K : NonnegKernel ι) (B : Set ι) (o : ι) (m : ℕ) :
    coeff m (tabooSetRowSumSeries K B o) = (taboo K B ^ m • fun _ => (1 : ℝ≥0∞)) o :=
  coeff_mk _ _

theorem tabooSetRowSumSeries_singleton (K : NonnegKernel ι) (o : ι) :
    tabooSetRowSumSeries K {o} o = tabooRowSumSeries K o := rfl

/-- Splitting the action at a finite set `B`: the taboo part and the steps into `B`. -/
theorem smul_eq_taboo_smul_add_sum (K : NonnegKernel ι) (B : Finset ι) (y : ι → ℝ≥0∞) :
    K • y = taboo K B • y + ∑ b ∈ B, fun i => K i b * y b := by
  classical
  funext i
  rw [Pi.add_apply, Finset.sum_apply, smul_apply, smul_apply,
    ← Summable.tsum_add_tsum_compl (s := (B : Set ι)) ENNReal.summable ENNReal.summable,
    add_comm, Finset.tsum_subtype' B (fun j => K i j * y j)]
  congr 1
  rw [← Summable.tsum_add_tsum_compl (s := (B : Set ι)) (f := fun j => taboo K B i j * y j)
    ENNReal.summable ENNReal.summable]
  have h0 : ∑' j : (B : Set ι), taboo K B i j * y j = 0 :=
    ENNReal.tsum_eq_zero.2 fun j => by rw [taboo_apply_of_mem K j.2, zero_mul]
  rw [h0, zero_add]
  exact tsum_congr fun j => by rw [taboo_apply_of_notMem K j.2]

/-- **The last-exit decomposition at a finite set**: split every path at its last step into
`B`. -/
theorem pow_smul_eq_lastExit_sum (K : NonnegKernel ι) (B : Finset ι) (y : ι → ℝ≥0∞) (n : ℕ) :
    K ^ n • y = taboo K B ^ n • y +
      ∑ k ∈ Finset.range n, K ^ k • ∑ b ∈ B, fun i => K i b * (taboo K B ^ (n - 1 - k) • y) b := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul K n y).1, smul_eq_taboo_smul_add_sum K B, smul_add, ih,
      ← (pow_succ_smul _ n y).1, Finset.sum_range_succ, add_assoc]
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [h0, pow_zero, one_smul]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.1 hk
    have : n + 1 - 1 - k = n - 1 - k + 1 := by omega
    rw [this, (pow_succ_smul _ (n - 1 - k) y).1]

/-- The row sums at `o` are at most the coefficients of `B_o + Σ_{b ∈ B} T_{o b} B_b`, `T_{o b}` the
transition series and `B_x` the taboo row-sum series of `B`. -/
theorem pow_smul_one_le_coeff (K : NonnegKernel ι) (B : Finset ι) (o : ι) (n : ℕ) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≤
      coeff n (tabooSetRowSumSeries K B o +
        ∑ b ∈ B, transitionSeries K o b * tabooSetRowSumSeries K B b) := by
  rw [pow_smul_eq_lastExit_sum K B, Pi.add_apply, map_add, coeff_tabooSetRowSumSeries, map_sum]
  gcongr
  rw [Finset.sum_apply]
  simp_rw [Finset.smul_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [coeff_mul]
  -- the term with last step into `b` at time `k + 1` is the antidiagonal entry `(k + 1, n - 1 - k)`
  have hcol : ∀ k ∈ Finset.range n,
      (K ^ k • fun i => K i b * (taboo K B ^ (n - 1 - k) • fun _ => (1 : ℝ≥0∞)) b) o =
        coeff (k + 1) (transitionSeries K o b) * coeff (n - 1 - k) (tabooSetRowSumSeries K B b) :=
    fun k _ => by
      rw [pow_smul_column, coeff_transitionSeries, coeff_tabooSetRowSumSeries]
  rw [Finset.sum_congr rfl hcol]
  have hinj : ∀ k ∈ Finset.range n, (k + 1, n - 1 - k) ∈ Finset.antidiagonal n := fun k hk => by
    rw [Finset.mem_antidiagonal]; have := Finset.mem_range.1 hk; omega
  calc ∑ k ∈ Finset.range n,
        coeff (k + 1) (transitionSeries K o b) * coeff (n - 1 - k) (tabooSetRowSumSeries K B b)
      = ∑ p ∈ (Finset.range n).image (fun k => (k + 1, n - 1 - k)),
          coeff p.1 (transitionSeries K o b) * coeff p.2 (tabooSetRowSumSeries K B b) := by
        rw [Finset.sum_image fun k _ l _ h => by simpa using congrArg Prod.fst h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
        exact hinj k hk)

/-- **The last exit from a finite set bounds the row growth rate**: for a finite set `B` and a
state `o` with finite row sums, the row growth rate at `o` is at most the largest of the growth
rate of the paths from `o` that never step into `B` and, over `b ∈ B`, the growth rates of the
entries `(K ^ n) o b` and of the paths from `b` that never step into `B`. The taboo row sums at
the states of `B` are assumed finite. -/
theorem rowGrowthRate_le_max_finset (K : NonnegKernel ι) (B : Finset ι) {o : ι}
    (hK : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤)
    (hT : ∀ b ∈ B, ∀ m, (taboo K B ^ m • fun _ => (1 : ℝ≥0∞)) b ≠ ⊤) :
    rowGrowthRate K o ≤ max (coeffGrowthRate (tabooSetRowSumSeries K B o))
      (B.sup fun b => max (coeffGrowthRate (transitionSeries K o b))
        (coeffGrowthRate (tabooSetRowSumSeries K B b))) := by
  have hTo : ∀ m, coeff m (tabooSetRowSumSeries K B o) ≠ ⊤ := fun m => by
    rw [coeff_tabooSetRowSumSeries]
    exact ne_top_of_le_ne_top (hK m) (smul_mono_left (pow_le_pow_of_le (taboo_le K B) m) _ o)
  have hTr : ∀ b, ∀ m, coeff m (transitionSeries K o b) ≠ ⊤ := fun b m => by
    rw [coeff_transitionSeries]
    refine ne_top_of_le_ne_top (hK m) ?_
    rw [smul_apply]
    simpa using ENNReal.le_tsum (f := fun j => (K ^ m) o j * 1) b
  have hTb : ∀ b ∈ B, ∀ m, coeff m (tabooSetRowSumSeries K B b) ≠ ⊤ := fun b hb m => by
    rw [coeff_tabooSetRowSumSeries]; exact hT b hb m
  have hprod : ∀ b ∈ B, ∀ n,
      coeff n (transitionSeries K o b * tabooSetRowSumSeries K B b) ≠ ⊤ := fun b hb n => by
    rw [coeff_mul]
    exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top (hTr b _) (hTb b hb _)
  have hsum : ∀ n, coeff n (∑ b ∈ B, transitionSeries K o b * tabooSetRowSumSeries K B b) ≠ ⊤ :=
    fun n => by rw [map_sum]; exact ENNReal.sum_ne_top.2 fun b hb => hprod b hb n
  rw [rowGrowthRate_eq_coeffGrowthRate]
  refine (coeffGrowthRate_mono fun n => ?_).trans ((coeffGrowthRate_add_le hTo hsum).trans
    (max_le_max le_rfl ((coeffGrowthRate_sum_le B _ hprod).trans
      (Finset.sup_mono_fun fun b hb => coeffGrowthRate_mul_le (hTr b) (hTb b hb)))))
  rw [coeff_rowSumSeries]
  exact pow_smul_one_le_coeff K B o n

/-- **Equality at a finite set reached from `o`**: when every state of `B` is reached from `o`, the
row growth rate at `o` is the largest of the three rates of
`NonnegKernel.rowGrowthRate_le_max_finset`. Here the row sums at `o` and the taboo row sums at the
states of `B` are finite. -/
theorem rowGrowthRate_eq_max_finset (K : NonnegKernel ι) (B : Finset ι) {o : ι}
    (hK : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤)
    (hT : ∀ b ∈ B, ∀ m, (taboo K B ^ m • fun _ => (1 : ℝ≥0∞)) b ≠ ⊤)
    (hreach : ∀ b ∈ B, ∃ k, (K ^ k) o b ≠ 0) :
    rowGrowthRate K o = max (coeffGrowthRate (tabooSetRowSumSeries K B o))
      (B.sup fun b => max (coeffGrowthRate (transitionSeries K o b))
        (coeffGrowthRate (tabooSetRowSumSeries K B b))) := by
  refine le_antisymm (rowGrowthRate_le_max_finset K B hK hT) ?_
  rw [rowGrowthRate_eq_coeffGrowthRate]
  refine max_le (coeffGrowthRate_mono fun n => ?_) (Finset.sup_le fun b hb => max_le ?_ ?_)
  · rw [coeff_tabooSetRowSumSeries, coeff_rowSumSeries]
    exact smul_mono_left (pow_le_pow_of_le (taboo_le K B) n) _ o
  · refine coeffGrowthRate_mono fun n => ?_
    rw [coeff_transitionSeries, coeff_rowSumSeries, smul_apply]
    simpa using ENNReal.le_tsum (f := fun j => (K ^ n) o j * 1) b
  · obtain ⟨k, hk⟩ := hreach b hb
    refine ENNReal.limsup_rpow_le_of_le_shift hk k fun n => ⟨k, le_rfl, ?_⟩
    simp only [coeff_tabooSetRowSumSeries, coeff_rowSumSeries]
    refine le_trans ?_ (pow_apply_mul_le_pow_add_smul K _ k n o b)
    gcongr
    exact smul_mono_left (pow_le_pow_of_le (taboo_le K B) n) _ b

/-- The upper half of `NonnegKernel.rowGrowthRate_eq_max_of_pow_smul_ne_top` is the case
`B = {o}` of `NonnegKernel.rowGrowthRate_le_max_finset`. -/
example (K : NonnegKernel ι) {o : ι} (h : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤) :
    rowGrowthRate K o ≤ max (convergenceNorm K o) (coeffGrowthRate (tabooRowSumSeries K o)) := by
  classical
  have hT : ∀ b ∈ ({o} : Finset ι), ∀ m,
      (taboo K ({o} : Finset ι) ^ m • fun _ => (1 : ℝ≥0∞)) b ≠ ⊤ := fun b hb m => by
    rw [Finset.mem_singleton.1 hb]
    exact ne_top_of_le_ne_top (h m) (smul_mono_left (pow_le_pow_of_le (taboo_le K _) m) _ o)
  have := rowGrowthRate_le_max_finset K {o} h hT
  simp only [Finset.sup_singleton, Finset.coe_singleton, tabooSetRowSumSeries_singleton,
    ← convergenceNorm_eq_coeffGrowthRate] at this
  exact this.trans (max_le (le_max_right _ _) (max_le (le_max_left _ _) (le_max_right _ _)))

/-- A state `b` that reaches `o` bounds the growth of the entries `(K ^ n) o b` by the
convergence norm at `o`. -/
theorem coeffGrowthRate_transitionSeries_le_convergenceNorm (K : NonnegKernel ι) {o b : ι}
    (h : ∃ a, (K ^ a) b o ≠ 0) :
    coeffGrowthRate (transitionSeries K o b) ≤ convergenceNorm K o := by
  obtain ⟨a, ha⟩ := h
  rw [convergenceNorm_eq_coeffGrowthRate]
  refine ENNReal.limsup_rpow_le_of_le_shift ha a fun n => ⟨a, le_rfl, ?_⟩
  simp only [coeff_transitionSeries]
  rw [mul_comm, pow_add, mul_apply]
  exact ENNReal.le_tsum (f := fun j => (K ^ n) o j * (K ^ a) j o) b

/-- **At an irreducible kernel the row growth rate is at most the larger of the convergence norm and
the taboo growth rates of a finite set**, at every state `o` with finite row sums. Here the taboo
row sums at the states of `B` are finite. -/
theorem IsIrreducible.rowGrowthRate_le_max_finset {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (B : Finset ι) {o : ι} (hfin : ∀ n, (K ^ n • fun _ => (1 : ℝ≥0∞)) o ≠ ⊤)
    (hT : ∀ b ∈ B, ∀ m, (taboo K B ^ m • fun _ => (1 : ℝ≥0∞)) b ≠ ⊤) :
    rowGrowthRate K o ≤ max (convergenceNorm K o)
      (max (coeffGrowthRate (tabooSetRowSumSeries K B o))
        (B.sup fun b => coeffGrowthRate (tabooSetRowSumSeries K B b))) := by
  refine (NonnegKernel.rowGrowthRate_le_max_finset K B hfin hT).trans (max_le ?_ ?_)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · refine Finset.sup_le fun b hb => max_le ?_ ?_
    · exact (coeffGrowthRate_transitionSeries_le_convergenceNorm K
        (hK.exists_pow_apply_ne_zero b o)).trans (le_max_left _ _)
    · exact (Finset.le_sup (f := fun b => coeffGrowthRate (tabooSetRowSumSeries K B b)) hb).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end NonnegKernel
