/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.TabooGap

/-!
# The half-line kernel: a translation-invariant bounded-step kernel killed below zero

A *step measure* `a : ℤ →₀ ℝ≥0` gives mass `a_j` to the displacement `j`, for finitely many `j`.
Its *half-line kernel* is the kernel on `ℕ` with `K(m, n) = a_{n - m}`: a walk on the integers
with step weights `a_j`, from which every transition to a negative position has been deleted (the
walk is killed below zero). Its *step generating function* is the Laurent polynomial
`mp(z) = Σ_j a_j z^j`, read at `z > 0`. This module gives the action of the kernel as a finite sum,
the upper bounds of both growth rates by `mp`, and the comparisons between positions that the
identification of the rates (`NonnegKernel.convergenceNorm_halfLineKernel`,
`NonnegKernel.rowGrowthRate_halfLineKernel`) rests on.

## Main definitions

* `NonnegKernel.halfLineKernel a` — the half-line kernel of a step measure.
* `NonnegKernel.stepGenFun a z` — the step generating function `Σ_j a_j z^j`.
* `NonnegKernel.expTest z` — the exponential `l ↦ z^l` on `ℤ`, cut to `0` below zero.

## Main results

* `NonnegKernel.smul_halfLineKernel_apply` — `(K • F)(i) = Σ_j a_j F(i + j)` for a function `F`
  on `ℤ` vanishing below zero.
* `NonnegKernel.pow_smul_expTest_le` — `K^n (z^·) ≤ mp(z)^n z^·` at every `z > 0`.
* `NonnegKernel.convergenceNorm_halfLineKernel_le` — the convergence norm at every position is at
  most `mp(z)` for every `z > 0`.
* `NonnegKernel.rowGrowthRate_halfLineKernel_le` — the row growth rate at every position is at most
  `mp(z)` for every `z ≥ 1`.
* `NonnegKernel.pow_halfLineKernel_apply_le_add`,
  `NonnegKernel.pow_halfLineKernel_smul_one_le_add` — the entries of the powers and the row sums
  do not decrease when the positions are translated upward.
* `NonnegKernel.pow_halfLineKernel_apply_ge` — a monotone path of `k` steps `j` that ends at a
  position has mass at least `a_j^k`.
* `NonnegKernel.convergenceNorm_halfLineKernel_eq_of_steps` — with a step up and a step down of
  positive mass, the convergence norm is the same at every position.

## Modeling decisions

* The step measure is a finitely supported function `ℤ →₀ ℝ≥0`: bounded steps, finite masses.
  The kernel takes values in `[0, ∞]` through the coercion, so the general theory of
  `NonnegKernel` applies.
* Killing below zero is the deletion of the transitions to negative positions: the kernel lives on
  `ℕ`, and a function on `ℕ` is read on `ℤ` by a value at the negative integers (`0` for the
  action, `expTest`).
* `mp` is a real function of a real `z`, with integer powers; it is used at `z > 0` only.

## Scope

* Only upper bounds of the rates are proved here; their identification as infima of `mp` is
  `NonnegKernel.convergenceNorm_halfLineKernel` and `NonnegKernel.rowGrowthRate_halfLineKernel`.
* The step measure is translation invariant: no position-dependent steps.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6.

## Tags

nonnegative kernel, random walk, half-line, killing, convergence norm, generating function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter

namespace NonnegKernel

/-- The **half-line kernel** of a step measure `a : ℤ →₀ ℝ≥0`: the kernel on `ℕ` sending mass
`a (n - m)` from `m` to `n`, a translation-invariant kernel with finitely many steps from which
every transition to a negative position has been deleted. -/
def halfLineKernel (a : ℤ →₀ ℝ≥0) : NonnegKernel ℕ := fun m n => (a ((n : ℤ) - m) : ℝ≥0∞)

/-- The **step generating function** `z ↦ Σ_j a_j z^j` of a step measure, a Laurent polynomial
with nonnegative coefficients, read at `z > 0`. -/
def stepGenFun (a : ℤ →₀ ℝ≥0) (z : ℝ) : ℝ := a.sum fun j c => (c : ℝ) * z ^ j

variable {a : ℤ →₀ ℝ≥0}

theorem halfLineKernel_apply (a : ℤ →₀ ℝ≥0) (m n : ℕ) :
    halfLineKernel a m n = (a ((n : ℤ) - m) : ℝ≥0∞) := rfl

theorem stepGenFun_apply (a : ℤ →₀ ℝ≥0) (z : ℝ) :
    stepGenFun a z = ∑ j ∈ a.support, (a j : ℝ) * z ^ j := rfl

theorem stepGenFun_nonneg (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ stepGenFun a z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (NNReal.coe_nonneg _) (zpow_nonneg hz j)

/-- A sum over `ℕ` of a function on `ℤ` that vanishes on the negative integers is its sum over
`ℤ`. -/
theorem tsum_natCast_eq_tsum_int {F : ℤ → ℝ≥0∞} (hF : ∀ l < 0, F l = 0) :
    ∑' k : ℕ, F k = ∑' l : ℤ, F l := by
  refine Function.Injective.tsum_eq (f := F) Nat.cast_injective fun l hl => ?_
  have : 0 ≤ l := by
    by_contra h
    exact hl (hF l (not_le.1 h))
  exact ⟨l.toNat, Int.toNat_of_nonneg this⟩

/-- **The action of the half-line kernel** on a function vanishing at the negative positions:
`(K • F)(i) = Σ_j a_j F(i + j)`. -/
theorem smul_halfLineKernel_apply (a : ℤ →₀ ℝ≥0) {F : ℤ → ℝ≥0∞} (hF : ∀ l < 0, F l = 0)
    (i : ℕ) :
    (halfLineKernel a • fun k : ℕ => F k) i = ∑ j ∈ a.support, (a j : ℝ≥0∞) * F (i + j) := by
  rw [smul_apply]
  simp only [halfLineKernel_apply]
  rw [tsum_natCast_eq_tsum_int (F := fun l => (a (l - i) : ℝ≥0∞) * F l)
    fun l hl => by simp [hF l hl]]
  rw [← (Equiv.addLeft (i : ℤ)).tsum_eq]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  exact tsum_eq_sum fun j hj => by simp [Finsupp.notMem_support_iff.1 hj]

/-! ## Upper bounds by exponential test functions -/

/-- The exponential test function `n ↦ z ^ n` on `ℤ`, cut to `0` at the negative integers. -/
def expTest (z : ℝ) (l : ℤ) : ℝ≥0∞ := if 0 ≤ l then ENNReal.ofReal (z ^ l) else 0

theorem expTest_of_neg {z : ℝ} {l : ℤ} (hl : l < 0) : expTest z l = 0 := by
  simp [expTest, not_le.2 hl]

theorem expTest_natCast (z : ℝ) (k : ℕ) : expTest z k = ENNReal.ofReal (z ^ k) := by
  simp [expTest]

/-- **One step against an exponential**: `K (z^·) ≤ mp(z) z^·` at every `z > 0`. -/
theorem smul_expTest_le (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (i : ℕ) :
    (halfLineKernel a • fun k : ℕ => expTest z k) i ≤
      ENNReal.ofReal (stepGenFun a z) * expTest z i := by
  rw [smul_halfLineKernel_apply a (fun l hl => expTest_of_neg hl), expTest_natCast,
    ← ENNReal.ofReal_mul (stepGenFun_nonneg a hz.le), stepGenFun_apply, Finset.sum_mul]
  have hle : ∀ j ∈ a.support, (a j : ℝ≥0∞) * expTest z (i + j) ≤
      ENNReal.ofReal ((a j : ℝ) * z ^ j * z ^ (i : ℕ)) := fun j _ => by
    unfold expTest
    split_ifs
    · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), zpow_add₀ hz.ne',
        zpow_natCast]
      exact le_of_eq (by ring_nf)
    · simp
  refine (Finset.sum_le_sum hle).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]

/-- **Iterated exponential bound**: `K ^ n (z^·) ≤ mp(z)^n z^·` at every `z > 0`. -/
theorem pow_smul_expTest_le (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (n i : ℕ) :
    (halfLineKernel a ^ n • fun k : ℕ => expTest z k) i ≤
      ENNReal.ofReal (stepGenFun a z) ^ n * expTest z i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul _ n _).2]
    calc (halfLineKernel a • (halfLineKernel a ^ n • fun k : ℕ => expTest z k)) i
        ≤ (halfLineKernel a • fun k : ℕ => ENNReal.ofReal (stepGenFun a z) ^ n * expTest z k) i :=
          smul_mono_right _ (fun k => ih k) i
      _ = ENNReal.ofReal (stepGenFun a z) ^ n *
            (halfLineKernel a • fun k : ℕ => expTest z k) i := by
          rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun k => by ring
      _ ≤ ENNReal.ofReal (stepGenFun a z) ^ n *
            (ENNReal.ofReal (stepGenFun a z) * expTest z i) := by
          gcongr; exact smul_expTest_le a hz i
      _ = _ := by ring

/-- The return masses of the half-line kernel are at most `mp(z)^n` at every `z > 0`. -/
theorem pow_halfLineKernel_apply_self_le (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (n i : ℕ) :
    (halfLineKernel a ^ n) i i ≤ ENNReal.ofReal (stepGenFun a z) ^ n := by
  have h1 : (halfLineKernel a ^ n) i i * expTest z i ≤
      (halfLineKernel a ^ n • fun k : ℕ => expTest z k) i := by
    rw [smul_apply]
    exact ENNReal.le_tsum (f := fun k => (halfLineKernel a ^ n) i k * expTest z k) i
  have h0 : expTest z i ≠ 0 := by
    rw [expTest_natCast]; exact (ENNReal.ofReal_pos.2 (pow_pos hz i)).ne'
  have htop : expTest z i ≠ ⊤ := by rw [expTest_natCast]; exact ENNReal.ofReal_ne_top
  exact (ENNReal.mul_le_mul_iff_left h0 htop).1 (h1.trans (pow_smul_expTest_le a hz n i))

/-- **The convergence norm is at most `mp(z)`** at every `z > 0`. -/
theorem convergenceNorm_halfLineKernel_le (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (i : ℕ) :
    convergenceNorm (halfLineKernel a) i ≤ ENNReal.ofReal (stepGenFun a z) := by
  rw [convergenceNorm_eq_coeffGrowthRate]
  refine PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow (C := 1) ENNReal.one_ne_top
    fun n => ?_
  rw [coeff_transitionSeries, one_mul]
  exact pow_halfLineKernel_apply_self_le a hz n i

/-- **The row growth rate is at most `mp(z)`** at every `z ≥ 1`. -/
theorem rowGrowthRate_halfLineKernel_le (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 1 ≤ z) (i : ℕ) :
    rowGrowthRate (halfLineKernel a) i ≤ ENNReal.ofReal (stepGenFun a z) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rw [rowGrowthRate_eq_coeffGrowthRate]
  refine PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow (C := expTest z i)
    (by rw [expTest_natCast]; exact ENNReal.ofReal_ne_top) fun n => ?_
  rw [coeff_rowSumSeries, mul_comm]
  refine le_trans (smul_mono_right _ (fun k => ?_) i) (pow_smul_expTest_le a hz0 n i)
  rw [expTest_natCast, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hz)

/-! ## Translation, monotone paths and the return masses at different states -/

/-- **Translation upward does not decrease the entries of the powers**: the killing below zero
only removes paths, and a translated path stays further from zero. -/
theorem pow_halfLineKernel_apply_le_add (a : ℤ →₀ ℝ≥0) (s n : ℕ) (m k : ℕ) :
    (halfLineKernel a ^ n) m k ≤ (halfLineKernel a ^ n) (m + s) (k + s) := by
  induction n generalizing m with
  | zero =>
    by_cases h : m = k
    · subst h; simp
    · rw [pow_zero, one_apply_of_ne h]; exact zero_le
  | succ n ih =>
    rw [pow_succ', mul_apply, mul_apply]
    calc ∑' c, halfLineKernel a m c * (halfLineKernel a ^ n) c k
        ≤ ∑' c, halfLineKernel a (m + s) (c + s) * (halfLineKernel a ^ n) (c + s) (k + s) :=
          ENNReal.tsum_le_tsum fun c => by
            gcongr
            · exact le_of_eq (by simp only [halfLineKernel_apply]; push_cast; ring_nf)
            · exact ih c
      _ ≤ ∑' c, halfLineKernel a (m + s) c * (halfLineKernel a ^ n) c (k + s) :=
          ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective s)
            (fun c => halfLineKernel a (m + s) c * (halfLineKernel a ^ n) c (k + s))

/-- **A monotone path**: `k` steps of size `j` from `m` reach `m + k j` with mass at least
`a_j ^ k`, provided the end point is a position (the path then stays at positions). -/
theorem pow_halfLineKernel_apply_ge (a : ℤ →₀ ℝ≥0) (j : ℤ) (k : ℕ) :
    ∀ m n : ℕ, (n : ℤ) = m + k * j → (a j : ℝ≥0∞) ^ k ≤ (halfLineKernel a ^ k) m n := by
  induction k with
  | zero =>
    intro m n h
    have : n = m := by simpa using h
    subst this; simp
  | succ k ih =>
    intro m n h
    set p : ℕ := ((m : ℤ) + j).toNat with hp
    have hp' : (p : ℤ) = m + j := by
      rw [hp]; refine Int.toNat_of_nonneg ?_
      rcases le_or_gt 0 j with hj | hj
      · omega
      · have : (k : ℤ) * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hj.le
        push_cast at h; nlinarith
    rw [pow_succ' (halfLineKernel a), mul_apply, pow_succ' (a j : ℝ≥0∞)]
    refine le_trans ?_ (ENNReal.le_tsum p)
    gcongr
    · rw [halfLineKernel_apply, hp']; simp
    · exact ih p n (by rw [hp']; push_cast at h; linarith)

/-- **The convergence norm does not depend on the state** when the step measure has a step up
and a step down. -/
theorem convergenceNorm_halfLineKernel_eq_of_steps (a : ℤ →₀ ℝ≥0) {u d : ℕ} (hu : 0 < u)
    (hd : 0 < d) (hau : a u ≠ 0) (had : a (-(d : ℤ)) ≠ 0) (i j : ℕ) :
    convergenceNorm (halfLineKernel a) i = convergenceNorm (halfLineKernel a) j := by
  suffices h : ∀ i j : ℕ,
      convergenceNorm (halfLineKernel a) j ≤ convergenceNorm (halfLineKernel a) i from
    le_antisymm (h j i) (h i j)
  clear i j
  intro i j
  set K := halfLineKernel a
  set p : ℕ := i + j * d * u
  have hjp : j ≤ p := by
    have : j ≤ j * d * u := Nat.le_mul_of_pos_right _ hu |>.trans' (Nat.le_mul_of_pos_right _ hd)
    omega
  have hup : (a u : ℝ≥0∞) ^ (j * d) ≤ (K ^ (j * d)) i p :=
    pow_halfLineKernel_apply_ge a u (j * d) i p (by simp only [p]; push_cast; ring)
  have hdown : (a (-(d : ℤ)) : ℝ≥0∞) ^ (j * u) ≤ (K ^ (j * u)) p i :=
    pow_halfLineKernel_apply_ge a (-(d : ℤ)) (j * u) p i (by simp only [p]; push_cast; ring)
  have hc : (a u : ℝ≥0∞) ^ (j * d) * (a (-(d : ℤ)) : ℝ≥0∞) ^ (j * u) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hau)) (pow_ne_zero _ (by exact_mod_cast had))
  refine ENNReal.limsup_rpow_le_of_le_shift hc (j * d + j * u) fun n =>
    ⟨j * d + j * u, le_rfl, ?_⟩
  calc (a u : ℝ≥0∞) ^ (j * d) * (a (-(d : ℤ)) : ℝ≥0∞) ^ (j * u) * (K ^ n) j j
      ≤ (K ^ (j * d)) i p * (K ^ (j * u)) p i * (K ^ n) p p := by
        gcongr
        have h := pow_halfLineKernel_apply_le_add a (p - j) n j j
        rwa [Nat.add_sub_cancel' hjp] at h
    _ ≤ (K ^ (n + (j * d + j * u))) i i := pow_apply_mul_le_pow_add_apply K _ _ n i p

/-- **The return masses grow at least like `a_0 ^ n`** (the walker that stays put). -/
theorem pow_halfLineKernel_apply_self_ge (a : ℤ →₀ ℝ≥0) (n i : ℕ) :
    (a 0 : ℝ≥0∞) ^ n ≤ (halfLineKernel a ^ n) i i :=
  pow_halfLineKernel_apply_ge a 0 n i i (by simp)

/-- **The row sums do not decrease upward**: `(K ^ n 𝟙)(i) ≤ (K ^ n 𝟙)(i + s)`. -/
theorem pow_halfLineKernel_smul_one_le_add (a : ℤ →₀ ℝ≥0) (s n i : ℕ) :
    (halfLineKernel a ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i ≤
      (halfLineKernel a ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) (i + s) := by
  rw [smul_apply, smul_apply]
  calc ∑' m, (halfLineKernel a ^ n) i m * 1
      ≤ ∑' m, (halfLineKernel a ^ n) (i + s) (m + s) * 1 :=
        ENNReal.tsum_le_tsum fun m => by gcongr; exact pow_halfLineKernel_apply_le_add a s n i m
    _ ≤ ∑' m, (halfLineKernel a ^ n) (i + s) m * 1 :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective s)
          (fun m => (halfLineKernel a ^ n) (i + s) m * 1)

end NonnegKernel
