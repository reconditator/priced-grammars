/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# Subinvariant vectors at the convergence norm

For a nonnegative kernel `K` on an arbitrary type `ι`, a state `o`, the convergence norm
`ρ = NonnegKernel.convergenceNorm K o` and the convergence parameter `R = ρ⁻¹`, the vector of
first-passage values `x i = F_io(R)` (`x o = 1`) is Vere-Jones' canonical `ρ`-subinvariant vector:
for an irreducible `K` with `ρ < ∞` it is positive and finite, `K • x ≤ ρ • x`, with equality
exactly at R-recurrence. For irreducible `K`, every `r > ρ` admits a positive finite
`r`-subinvariant vector and no `r < ρ` does, so `ρ` is the least `r` admitting one; if also `ρ < ∞`
and `K` is R-recurrent, a positive finite `ρ`-subinvariant vector is invariant and a multiple of
`x`.

## Main definitions

* `NonnegKernel.firstPassageVector K o z` — `i ↦ F_io(z)` off `o`, `1` at `o`.

## Main results

* `NonnegKernel.mul_smul_firstPassageVector` — the first-step identity
  `z * (K • firstPassageVector K o z) i = F_io(z)`, with no hypothesis.
* `NonnegKernel.evalENNReal_firstPassageSeries_mul_le` — **minimality**: `z • (K • y) ≤ y` gives
  `F_io(z) * y o ≤ y i`, with no hypothesis.
* `NonnegKernel.convergenceNorm_le_of_smul_le` — a vector with `K • x ≤ r • x`, positive and
  finite at `o`, forces `ρ ≤ r`; for any kernel.
* For irreducible `K` with `ρ < ∞`: `NonnegKernel.IsIrreducible.firstPassageVector_ne_zero`,
  `NonnegKernel.IsIrreducible.firstPassageVector_ne_top` (the latter for every irreducible `K`),
  `NonnegKernel.IsIrreducible.smul_firstPassageVector_le` (`K • x ≤ ρ • x`) and
  `NonnegKernel.IsIrreducible.smul_firstPassageVector_eq_iff` (equality iff R-recurrent).
* `NonnegKernel.IsIrreducible.exists_smul_le_of_lt` — for irreducible `K` and `ρ < r < ∞`, a
  positive finite `x` with `K • x ≤ r • x` (from the transition series at `r⁻¹`).
* `NonnegKernel.IsIrreducible.isLeast_convergenceNorm` — the variational form: for irreducible `K`,
  `ρ` is the least `r` admitting a positive finite `x` with `K • x ≤ r • x`;
  `NonnegKernel.IsIrreducible.exists_smul_le_self_iff` — a positive finite `x` with `K • x ≤ x`
  exists iff `ρ ≤ 1`.
* `NonnegKernel.IsIrreducible.eq_smul_firstPassageVector` — **uniqueness at R-recurrence**: for
  irreducible R-recurrent `K` with `ρ < ∞`, a finite `y` with `K • y ≤ ρ • y` is
  `y o • firstPassageVector K o R`, hence invariant
  (`NonnegKernel.IsIrreducible.smul_eq_of_smul_le`).

## Modeling decisions

* Vectors live in `[0, ∞]`; "positive finite" is `∀ i, x i ≠ 0 ∧ x i ≠ ∞`, written as two
  hypotheses.
* For irreducible `K`, `ρ > 0` (`NonnegKernel.IsIrreducible.convergenceNorm_ne_zero`), so
  `R < ∞`; `ρ < ∞` is a hypothesis where `R > 0` is used.

## Scope

* The left (measure) forms are not given in this module;
  `NonnegKernel.IsIrreducible.isLeast_convergenceNorm_transpose` and its companions give them
  through the transpose.
* Reducible kernels get only the statements that ask no irreducibility, such as the first-step
  identity, minimality and the bound `ρ ≤ r`.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.2–6.4.

## Tags

nonnegative kernel, subinvariant vector, convergence parameter, R-recurrence, first passage

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- The **first-passage vector** at `z`: `F_io(z)` at `i ≠ o` and `1` at `o`, where `F_io` is the
first-passage series from `i` to `o`. -/
def firstPassageVector (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) : ι → ℝ≥0∞ :=
  fun i => @ite _ (i = o) (Classical.dec _) 1 (evalENNReal (firstPassageSeries K o i) z)

theorem firstPassageVector_self (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    firstPassageVector K o z o = 1 := by
  simp [firstPassageVector]

theorem firstPassageVector_of_ne (K : NonnegKernel ι) {o i : ι} (h : i ≠ o) (z : ℝ≥0∞) :
    firstPassageVector K o z i = evalENNReal (firstPassageSeries K o i) z := by
  simp [firstPassageVector, h]

theorem evalENNReal_firstPassageSeries_eq (K : NonnegKernel ι) (o i : ι) (z : ℝ≥0∞) :
    evalENNReal (firstPassageSeries K o i) z = ∑' n, z ^ (n + 1) * (taboo K {o} ^ n * K) i o := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, coeff_zero_firstPassageSeries,
    zero_mul, zero_add]
  exact tsum_congr fun n => by rw [coeff_succ_firstPassageSeries, mul_comm]

/-- The taboo part of `K` applied to the first-passage values. -/
theorem taboo_smul_firstPassageVector (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) (i : ι) :
    (taboo K {o} • firstPassageVector K o z) i =
      ∑' n, z ^ (n + 1) * (taboo K {o} ^ (n + 1) * K) i o := by
  rw [smul_apply]
  calc ∑' j, taboo K {o} i j * firstPassageVector K o z j
      = ∑' j, taboo K {o} i j * ∑' n, z ^ (n + 1) * (taboo K {o} ^ n * K) j o :=
        tsum_congr fun j => by
          by_cases hj : j = o
          · subst hj; rw [taboo_apply_of_mem K (Set.mem_singleton j), zero_mul, zero_mul]
          · rw [firstPassageVector_of_ne K hj, evalENNReal_firstPassageSeries_eq]
    _ = ∑' n, ∑' j, z ^ (n + 1) * (taboo K {o} i j * (taboo K {o} ^ n * K) j o) := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n => tsum_congr fun j => by ring
    _ = _ := tsum_congr fun n => by
        rw [ENNReal.tsum_mul_left, pow_succ' (taboo K {o}) n, mul_assoc, mul_apply]

/-- **The first-step identity**: `z * (K • firstPassageVector K o z) i = F_io(z)`, where `F_io` is
the first-passage series from `i` to `o`. -/
theorem mul_smul_firstPassageVector (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) (i : ι) :
    z * (K • firstPassageVector K o z) i = evalENNReal (firstPassageSeries K o i) z := by
  rw [smul_eq_taboo_smul_add K o, Pi.add_apply, taboo_smul_firstPassageVector,
    firstPassageVector_self, mul_one, evalENNReal_firstPassageSeries_eq]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [zero_add, pow_one, pow_zero, one_mul, mul_add, ← ENNReal.tsum_mul_left, add_comm]
  congr 1
  exact tsum_congr fun n => by ring

/-- **Minimality of the first-passage values**: if `z * (K • y) i ≤ y i` for every `i`, then
`F_io(z) * y o ≤ y i`, where `F_io` is the first-passage series from `i` to `o`; for every kernel.
-/
theorem evalENNReal_firstPassageSeries_mul_le (K : NonnegKernel ι) (o : ι) {z : ℝ≥0∞}
    {y : ι → ℝ≥0∞} (hy : ∀ i, z * (K • y) i ≤ y i) (i : ι) :
    evalENNReal (firstPassageSeries K o i) z * y o ≤ y i := by
  have key : ∀ N i, ∑ n ∈ Finset.range N, z ^ (n + 1) * (taboo K {o} ^ n * K) i o * y o ≤ y i := by
    intro N
    induction N with
    | zero => intro i; simp
    | succ N ih =>
      intro i
      rw [Finset.sum_range_succ']
      have hstep : ∑ n ∈ Finset.range N,
          z ^ (n + 1 + 1) * (taboo K {o} ^ (n + 1) * K) i o * y o =
            z * ∑' j, taboo K {o} i j *
              ∑ n ∈ Finset.range N, z ^ (n + 1) * (taboo K {o} ^ n * K) j o * y o := by
        have hterm : ∀ n, z ^ (n + 1 + 1) * (taboo K {o} ^ (n + 1) * K) i o * y o =
            ∑' j, z * (taboo K {o} i j * (z ^ (n + 1) * (taboo K {o} ^ n * K) j o * y o)) := by
          intro n
          rw [pow_succ' (taboo K {o}) n, mul_assoc (taboo K {o}) (taboo K {o} ^ n) K, mul_apply,
            ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun j => by ring
        rw [Finset.sum_congr rfl fun n _ => hterm n,
          ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by simp only [Finset.mul_sum]
      rw [hstep, zero_add, pow_one, pow_zero, one_mul]
      calc z * ∑' j, taboo K {o} i j *
            ∑ n ∈ Finset.range N, z ^ (n + 1) * (taboo K {o} ^ n * K) j o * y o +
              z * K i o * y o
          ≤ z * ∑' j, taboo K {o} i j * y j + z * K i o * y o := by
            gcongr with j; exact ih j
        _ = z * (K • y) i := by
            rw [smul_eq_taboo_smul_add K o y, Pi.add_apply, smul_apply]; ring
        _ ≤ y i := hy i
  rw [evalENNReal_firstPassageSeries_eq, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_of_sum_range_le fun N => key N i

/-- **No subinvariant vector below the convergence norm**: if `K • x ≤ r • x` with `x o` positive
and finite, then `convergenceNorm K o ≤ r`; for any kernel. -/
theorem convergenceNorm_le_of_smul_le {K : NonnegKernel ι} {o : ι} {x : ι → ℝ≥0∞}
    {r : ℝ≥0∞} (hx : K • x ≤ r • x) (h0 : x o ≠ 0) (htop : x o ≠ ⊤) :
    convergenceNorm K o ≤ r := by
  have hpow : ∀ n, (K ^ n) o o ≤ r ^ n := fun n => by
    have h1 : (K ^ n) o o * x o ≤ (K ^ n • x) o := by
      rw [smul_apply]; exact ENNReal.le_tsum (f := fun j => (K ^ n) o j * x j) o
    have h2 := pow_smul_le_pow_smul_of_smul_le hx n o
    rw [Pi.smul_apply, smul_eq_mul] at h2
    exact (ENNReal.mul_le_mul_iff_left h0 htop).1 (h1.trans h2)
  refine limsup_le_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  calc (K ^ n) o o ^ (1 / (n : ℝ)) ≤ (r ^ n) ^ (1 / (n : ℝ)) :=
        ENNReal.rpow_le_rpow (hpow n) (by positivity)
    _ = r := by rw [one_div, ENNReal.pow_rpow_inv_natCast (by omega)]

/-! ## Irreducible kernels -/

/-- A state `i ≠ o` of an irreducible kernel reaches `o` by a first passage. -/
theorem IsIrreducible.exists_firstPassage_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o i : ι} (h : i ≠ o) : ∃ n, (taboo K {o} ^ n * K) i o ≠ 0 := by
  obtain ⟨m, hm⟩ := hK.exists_pow_apply_ne_zero i o
  rw [pow_apply_eq_firstPassage] at hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [one_apply_of_ne h] at hm
  rw [taboo_pow_apply_self_eq_zero K o i hm0, zero_add] at hm
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact ⟨k, left_ne_zero_of_mul hk⟩

/-- Every state of an irreducible kernel is reached from `o` by a path avoiding `o` after its
start. -/
theorem IsIrreducible.exists_taboo_pow_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (o i : ι) : ∃ m, (taboo K {o} ^ m) o i ≠ 0 := by
  by_contra hall
  simp only [ne_eq, not_exists, not_not] at hall
  obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero o i
  have hcol : ∀ (L : NonnegKernel ι) j, (L • fun l => (1 : NonnegKernel ι) l i) j = L j i :=
    fun L j => by rw [smul_apply]; exact tsum_mul_one i (L j)
  have hdec := congrFun (pow_smul_eq_lastExit K o (fun l => (1 : NonnegKernel ι) l i) n) o
  rw [hcol, Pi.add_apply, hcol, hall, zero_add, Finset.sum_apply] at hdec
  refine hn (hdec.trans (Finset.sum_eq_zero fun k _ => ?_))
  rw [pow_smul_column, hcol, hall, mul_zero]

/-- The first-return value dominates a taboo path to `i` followed by a first passage from `i`. -/
theorem taboo_pow_mul_evalENNReal_firstPassage_le (K : NonnegKernel ι) (o i : ι) (m : ℕ)
    (z : ℝ≥0∞) :
    (taboo K {o} ^ m) o i * z ^ m * evalENNReal (firstPassageSeries K o i) z ≤
      evalENNReal (firstReturnSeries K o) z := by
  refine PowerSeries.mul_pow_mul_evalENNReal_le (fun n => ?_) z
  rcases n with _ | q
  · rw [coeff_zero_firstPassageSeries, mul_zero]; exact zero_le
  · rw [firstReturnSeries, coeff_succ_firstPassageSeries, show q + 1 + m = q + m + 1 by omega,
      coeff_succ_firstPassageSeries, add_comm q m, pow_add, mul_assoc, mul_apply]
    exact ENNReal.le_tsum (f := fun l => (taboo K {o} ^ m) o l * (taboo K {o} ^ q * K) l o) i

/-- For an irreducible kernel the first-passage values at the convergence parameter `R`, the inverse
of the convergence norm at `o`, are finite. -/
theorem IsIrreducible.evalENNReal_firstPassageSeries_ne_top {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (o i : ι) :
    evalENNReal (firstPassageSeries K o i) (convergenceNorm K o)⁻¹ ≠ ⊤ := by
  set R := (convergenceNorm K o)⁻¹
  rcases eq_or_ne R 0 with hR | hR
  · rw [hR, evalENNReal_zero_right, coeff_zero_firstPassageSeries]; exact ENNReal.zero_ne_top
  by_cases hio : i = o
  · subst hio
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (evalENNReal_firstReturnSeries_le_one K i)
  obtain ⟨m, hm⟩ := hK.exists_taboo_pow_ne_zero o i
  intro htop
  have h := (taboo_pow_mul_evalENNReal_firstPassage_le K o i m R).trans
    (evalENNReal_firstReturnSeries_le_one K o)
  rw [htop, ENNReal.mul_top (mul_ne_zero hm (pow_ne_zero _ hR)), top_le_iff] at h
  exact ENNReal.one_ne_top h

/-- **The first-passage vector at `R` is finite** on an irreducible kernel, `R` the inverse of the
convergence norm at `o`. -/
theorem IsIrreducible.firstPassageVector_ne_top {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (o i : ι) : firstPassageVector K o (convergenceNorm K o)⁻¹ i ≠ ⊤ := by
  by_cases hio : i = o
  · subst hio; rw [firstPassageVector_self]; exact ENNReal.one_ne_top
  · rw [firstPassageVector_of_ne K hio]; exact hK.evalENNReal_firstPassageSeries_ne_top o i

/-- **The first-passage vector at `R` vanishes nowhere** on an irreducible kernel whose convergence
norm `ρ` at `o` is finite, `R = ρ⁻¹`. -/
theorem IsIrreducible.firstPassageVector_ne_zero {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (hρ : convergenceNorm K o ≠ ⊤) (i : ι) :
    firstPassageVector K o (convergenceNorm K o)⁻¹ i ≠ 0 := by
  by_cases hio : i = o
  · subst hio; rw [firstPassageVector_self]; exact one_ne_zero
  rw [firstPassageVector_of_ne K hio, evalENNReal_firstPassageSeries_eq]
  obtain ⟨n, hn⟩ := hK.exists_firstPassage_ne_zero hio
  intro h0
  rw [ENNReal.tsum_eq_zero] at h0
  exact mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.2 hρ)) hn (h0 n)

/-- For irreducible `K` with `ρ < ∞`, `(K • x) i = ρ * F_io(R)` for the first-passage vector `x` at
`R`, where `ρ` is the convergence norm at `o`, `R = ρ⁻¹` and `F_io` is the first-passage series from
`i` to `o`. -/
theorem IsIrreducible.smul_firstPassageVector_apply {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (hρ : convergenceNorm K o ≠ ⊤) (i : ι) :
    (K • firstPassageVector K o (convergenceNorm K o)⁻¹) i =
      convergenceNorm K o * evalENNReal (firstPassageSeries K o i) (convergenceNorm K o)⁻¹ := by
  rw [← mul_smul_firstPassageVector, ← mul_assoc,
    ENNReal.mul_inv_cancel (hK.convergenceNorm_ne_zero o) hρ, one_mul]

/-- **The canonical subinvariant vector**: for irreducible `K` with `ρ < ∞`, `K • x ≤ ρ • x` for the
first-passage vector `x` at `R`, where `ρ` is the convergence norm at `o` and `R = ρ⁻¹`. -/
theorem IsIrreducible.smul_firstPassageVector_le {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (hρ : convergenceNorm K o ≠ ⊤) :
    K • firstPassageVector K o (convergenceNorm K o)⁻¹ ≤
      convergenceNorm K o • firstPassageVector K o (convergenceNorm K o)⁻¹ := fun i => by
  rw [hK.smul_firstPassageVector_apply hρ, Pi.smul_apply, smul_eq_mul]
  by_cases hio : i = o
  · subst hio
    rw [firstPassageVector_self]
    exact mul_le_mul_right (evalENNReal_firstReturnSeries_le_one K i) _
  · rw [firstPassageVector_of_ne K hio]

/-- **Invariance exactly at R-recurrence**: for irreducible `K` whose convergence norm `ρ` at `o` is
finite, the first-passage vector at `ρ⁻¹` is `ρ`-invariant iff `K` is R-recurrent at `o`. -/
theorem IsIrreducible.smul_firstPassageVector_eq_iff {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (hρ : convergenceNorm K o ≠ ⊤) :
    K • firstPassageVector K o (convergenceNorm K o)⁻¹ =
      convergenceNorm K o • firstPassageVector K o (convergenceNorm K o)⁻¹ ↔ IsRRecurrent K o := by
  rw [NonnegKernel.isRRecurrent_iff]
  constructor
  · intro h
    have ho := congrFun h o
    rw [hK.smul_firstPassageVector_apply hρ, Pi.smul_apply, smul_eq_mul,
      firstPassageVector_self] at ho
    exact (ENNReal.mul_right_inj (hK.convergenceNorm_ne_zero o) hρ).1 ho
  · intro h
    funext i
    rw [hK.smul_firstPassageVector_apply hρ, Pi.smul_apply, smul_eq_mul]
    by_cases hio : i = o
    · subst hio
      rw [firstPassageVector_self]
      exact congrArg (convergenceNorm K i * ·) h
    · rw [firstPassageVector_of_ne K hio]

/-- The transition series `P` against `K`: `z * (K • P_{·o}(z)) i ≤ P_io(z)`. -/
theorem mul_smul_transitionSeries_le (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) (i : ι) :
    z * (K • fun j => evalENNReal (transitionSeries K j o) z) i ≤
      evalENNReal (transitionSeries K i o) z := by
  have h : z * (K • fun j => evalENNReal (transitionSeries K j o) z) i =
      ∑' n, (K ^ (n + 1)) i o * z ^ (n + 1) := by
    simp_rw [smul_apply, evalENNReal_apply, coeff_transitionSeries, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun n => ?_
    rw [pow_succ', mul_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun j => by ring
  rw [h, evalENNReal_apply]
  simp_rw [coeff_transitionSeries]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1)
    (fun m => (K ^ m) i o * z ^ m)

/-- **Above the convergence norm**: for irreducible `K` with convergence norm `ρ` at `o` and
`ρ < r < ∞` there is a positive finite `x` with `K • x ≤ r • x`. -/
theorem IsIrreducible.exists_smul_le_of_lt {K : NonnegKernel ι} (hK : K.IsIrreducible) {o : ι}
    {r : ℝ≥0∞} (hr : convergenceNorm K o < r) (hrtop : r ≠ ⊤) :
    ∃ x : ι → ℝ≥0∞, (∀ i, x i ≠ 0) ∧ (∀ i, x i ≠ ⊤) ∧ K • x ≤ r • x := by
  set z := r⁻¹ with hz
  have hz0 : z ≠ 0 := ENNReal.inv_ne_zero.2 hrtop
  have hr0 : r ≠ 0 := (lt_of_le_of_lt zero_le hr).ne'
  have hzR : z < (convergenceNorm K o)⁻¹ := ENNReal.inv_lt_inv.2 hr
  have hρ : convergenceNorm K o ≠ ⊤ := hr.ne_top
  refine ⟨fun j => evalENNReal (transitionSeries K j o) z, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨m, hm⟩ := hK.exists_pow_apply_ne_zero i o
    intro h0
    change evalENNReal (transitionSeries K i o) z = 0 at h0
    rw [evalENNReal_apply, ENNReal.tsum_eq_zero] at h0
    have := h0 m
    rw [coeff_transitionSeries] at this
    exact mul_ne_zero hm (pow_ne_zero _ hz0) this
  · change evalENNReal (transitionSeries K i o) z ≠ ⊤
    by_cases hio : i = o
    · subst hio; exact evalENNReal_transitionSeries_self_ne_top_of_lt K i hzR
    rw [transitionSeries_eq_firstPassageSeries_mul K hio, evalENNReal_mul]
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top (hK.evalENNReal_firstPassageSeries_ne_top o i)
      (evalENNReal_mono_right _ hzR.le)) (evalENNReal_transitionSeries_self_ne_top_of_lt K o hzR)
  · rw [Pi.smul_apply, smul_eq_mul]
    calc (K • fun j => evalENNReal (transitionSeries K j o) z) i
        = r * (z * (K • fun j => evalENNReal (transitionSeries K j o) z) i) := by
          rw [← mul_assoc, hz, ENNReal.mul_inv_cancel hr0 hrtop, one_mul]
      _ ≤ r * evalENNReal (transitionSeries K i o) z := by
          gcongr; exact mul_smul_transitionSeries_le K o z i

/-- **The variational form**: for irreducible `K`, the convergence norm is the least `r` admitting
a positive finite `x` with `K • x ≤ r • x`. -/
theorem IsIrreducible.isLeast_convergenceNorm {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (o : ι) :
    IsLeast {r | ∃ x : ι → ℝ≥0∞, (∀ i, x i ≠ 0) ∧ (∀ i, x i ≠ ⊤) ∧ K • x ≤ r • x}
      (convergenceNorm K o) := by
  refine ⟨?_, fun r ⟨x, hx0, hxtop, hx⟩ => convergenceNorm_le_of_smul_le hx (hx0 o) (hxtop o)⟩
  by_cases hρ : convergenceNorm K o = ⊤
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, fun _ => ENNReal.one_ne_top, fun i => ?_⟩
    rw [hρ, Pi.smul_apply, smul_eq_mul, mul_one]
    exact le_top
  · exact ⟨_, hK.firstPassageVector_ne_zero hρ, hK.firstPassageVector_ne_top o,
      hK.smul_firstPassageVector_le hρ⟩

/-- For irreducible `K`, a positive finite `x` with `K • x ≤ x` exists iff the convergence norm `ρ`
at `o` is at most `1`. -/
theorem IsIrreducible.exists_smul_le_self_iff {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (o : ι) :
    (∃ x : ι → ℝ≥0∞, (∀ i, x i ≠ 0) ∧ (∀ i, x i ≠ ⊤) ∧ K • x ≤ x) ↔ convergenceNorm K o ≤ 1 := by
  constructor
  · rintro ⟨x, hx0, hxtop, hx⟩
    exact convergenceNorm_le_of_smul_le (by rwa [one_smul]) (hx0 o) (hxtop o)
  · intro h
    obtain ⟨x, hx0, hxtop, hx⟩ := (hK.isLeast_convergenceNorm o).1
    refine ⟨x, hx0, hxtop, fun i => (hx i).trans ?_⟩
    rw [Pi.smul_apply, smul_eq_mul]
    calc convergenceNorm K o * x i ≤ 1 * x i := by gcongr
      _ = x i := one_mul _

/-- **Uniqueness at R-recurrence**: for irreducible R-recurrent `K` with `ρ < ∞`, a finite `y` with
`K • y ≤ ρ • y` is `y o` times the first-passage vector at `ρ⁻¹`, `ρ` the convergence norm at `o`
(positivity of `y` is not needed). -/
theorem IsIrreducible.eq_smul_firstPassageVector {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {o : ι} (hρ : convergenceNorm K o ≠ ⊤) (hrec : IsRRecurrent K o) {y : ι → ℝ≥0∞}
    (hytop : ∀ i, y i ≠ ⊤) (hy : K • y ≤ convergenceNorm K o • y) :
    y = y o • firstPassageVector K o (convergenceNorm K o)⁻¹ := by
  set ρ := convergenceNorm K o with hρdef
  set x := firstPassageVector K o ρ⁻¹ with hxdef
  have hρ0 : ρ ≠ 0 := hK.convergenceNorm_ne_zero o
  have hKx : K • x = ρ • x := (hK.smul_firstPassageVector_eq_iff hρ).2 hrec
  have hxtop : ∀ i, x i ≠ ⊤ := hK.firstPassageVector_ne_top o
  -- `y o • x ≤ y`
  have hmin : ∀ i, y o * x i ≤ y i := fun i => by
    by_cases hio : i = o
    · subst hio; rw [hxdef, firstPassageVector_self, mul_one]
    rw [hxdef, firstPassageVector_of_ne K hio, mul_comm]
    refine evalENNReal_firstPassageSeries_mul_le K o (fun j => ?_) i
    calc ρ⁻¹ * (K • y) j ≤ ρ⁻¹ * (ρ * y j) := by
          gcongr; simpa using hy j
      _ = y j := by rw [← mul_assoc, ENNReal.inv_mul_cancel hρ0 hρ, one_mul]
  set w : ι → ℝ≥0∞ := fun i => y i - y o * x i with hw
  have hyw : ∀ i, y i = y o * x i + w i := fun i => (add_tsub_cancel_of_le (hmin i)).symm
  have hfin : ∀ i, ρ * (y o * x i) ≠ ⊤ := fun i =>
    ENNReal.mul_ne_top hρ (ENNReal.mul_ne_top (hytop o) (hxtop i))
  have hKw : K • w ≤ ρ • w := fun i => by
    have h1 : (K • y) i = ρ * (y o * x i) + (K • w) i := by
      have : y = y o • x + w := funext fun j => by rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← hyw]
      conv_lhs => rw [this]
      rw [smul_add, smul_comm K (y o) x, hKx, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      ring
    have h2 := hy i
    rw [h1, Pi.smul_apply, smul_eq_mul, hyw i, mul_add] at h2
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.add_le_add_iff_left (hfin i)).1 h2
  have hwo : w o = 0 := by
    simp [hw, hxdef, firstPassageVector_self]
  have hw0 : ∀ k, w k = 0 := fun k => by
    obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero o k
    have h1 : (K ^ n) o k * w k ≤ (K ^ n • w) o := by
      rw [smul_apply]; exact ENNReal.le_tsum (f := fun j => (K ^ n) o j * w j) k
    have h2 := pow_smul_le_pow_smul_of_smul_le hKw n o
    rw [Pi.smul_apply, smul_eq_mul, hwo, mul_zero] at h2
    have := le_antisymm (h1.trans h2) zero_le
    exact (mul_eq_zero.1 this).resolve_left hn
  funext i
  rw [hyw i, hw0 i, add_zero, Pi.smul_apply, smul_eq_mul]

/-- At R-recurrence, a finite `ρ`-subinvariant vector of an irreducible kernel is `ρ`-invariant, `ρ`
the convergence norm at `o`, finite here. -/
theorem IsIrreducible.smul_eq_of_smul_le {K : NonnegKernel ι} (hK : K.IsIrreducible) {o : ι}
    (hρ : convergenceNorm K o ≠ ⊤) (hrec : IsRRecurrent K o) {y : ι → ℝ≥0∞}
    (hytop : ∀ i, y i ≠ ⊤) (hy : K • y ≤ convergenceNorm K o • y) :
    K • y = convergenceNorm K o • y := by
  rw [hK.eq_smul_firstPassageVector hρ hrec hytop hy, smul_comm,
    (hK.smul_firstPassageVector_eq_iff hρ).2 hrec, smul_comm]

end NonnegKernel
