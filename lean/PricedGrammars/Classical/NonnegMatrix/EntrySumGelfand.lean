/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries

/-!
# Gelfand's formula for a nonnegative matrix, read on the sum of the entries

For a real matrix `A` with nonnegative entries, the `k`-th root of the sum of all entries of
`A^k` tends to the real spectral radius `ρ(A)`. The sum of the entries is a norm on nonnegative
matrices (it is the absolute-value sum there); it lies between the largest row sum of `A^k`,
which is the `L∞` operator norm, and `card V + 1` times it, so Gelfand's formula for that
operator norm transfers. One row of the powers has its own rate: the `k`-th root of the sum of the
row at `R` tends to the spectral radius of the block on the coordinates that `R` reaches.

## Main results

* `Matrix.tendsto_sum_pow_rpow_realRadius` — for `A ≥ 0` entrywise,
  `(Σ_{i,j} (A^k)(i,j))^{1/k} → ρ(A)` as `k → ∞`; `Matrix.realRadius_pow_le_sum_pow` — the sum of
  the entries of `A^k` is at least `ρ(A)^k`, for `k ≥ 1`.
* `Matrix.tendsto_sum_pow_apply_rpow` — for `M ≥ 0` entrywise and a coordinate `R`, with `r` the
  spectral radius of the block of `M` on `Matrix.reachFinset M R` (the coordinates `R` reaches, `R`
  included), `(Σ_j (M^k)(R,j))^{1/k} → r`; no irreducibility is assumed.
* `Matrix.exists_mul_componentRadius_reachFinset_pow_le` — some `c > 0` has
  `c r^k ≤ Σ_j (M^k)(R,j)` at every `k`.
* `Matrix.forwardClosed_reachFinset`, `Matrix.exists_sum_pow_blockOn_reachFinset_le`,
  `Matrix.sum_pow_apply_le_sum_pow_blockOn_reachFinset` — no positive entry leaves the reached
  coordinates, and the sum of the row at `R` is, up to a constant and at `k ≥ 1`, the sum of all the
  entries of the power of that block.

## Modeling decisions

* The radius is `Matrix.realRadius`, the spectral radius of the complexified matrix read as a
  real number; the root is the real power `x ^ (1 / k)`, so the `k = 0` term is the sum of the
  entries of the identity raised to the power `0`, which is irrelevant to the limit.
* No index type condition is imposed: on an empty index type every sum is `0` and so is the
  radius.

## Scope

* Nonnegativity of the entries is assumed: for a matrix with negative entries the plain sum of
  the entries is not a norm and the statement is not made.
* No rate of convergence of the roots is given. The bounds by the radius at a fixed `k` are the
  lower ones above; no upper bound of the sum of a row by a constant times `r^k` is claimed.

## Tags

spectral radius, Gelfand formula, nonnegative matrix, matrix powers
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Gelfand's formula on the sum of the entries.** For a real matrix with nonnegative entries,
the `k`-th root of the sum of all entries of `A^k` tends to the real spectral radius `ρ(A)`. The
sum of the entries is squeezed between the `L∞` operator norm of `A^k` and `card V + 1` times
it. -/
theorem tendsto_sum_pow_rpow_realRadius {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    Tendsto (fun k : ℕ => (∑ i, ∑ j, (A ^ k) i j) ^ ((1 : ℝ) / k)) atTop
      (𝓝 A.realRadius) := by
  have hG : Tendsto (fun k : ℕ => ‖A ^ k‖ ^ ((1 : ℝ) / k)) atTop (𝓝 A.realRadius) := by
    have h := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (A.map Complex.ofReal)
    have h' := (ENNReal.tendsto_toReal (spectralRadius_map_ofReal_ne_top A)).comp h
    refine h'.congr fun k => ?_
    have hn : ‖(A ^ k).map Complex.ofReal‖ = ‖A ^ k‖ :=
      congrArg NNReal.toReal (linfty_opNNNorm_map_ofReal (A ^ k))
    simp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), map_ofReal_pow, hn]
  have hc : Tendsto (fun k : ℕ => ((Fintype.card V : ℝ) + 1) ^ ((1 : ℝ) / k)) atTop (𝓝 1) := by
    have h := ((Real.continuousAt_const_rpow (a := (Fintype.card V : ℝ) + 1) (b := 0)
      (by positivity)).tendsto).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.rpow_zero] at h
    exact h
  have hup := hc.mul hG
  rw [one_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hG hup (fun k => ?_) (fun k => ?_)
  · have hpow := pow_apply_nonneg hA k
    have hS : 0 ≤ ∑ i, ∑ j, (A ^ k) i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpow i j
    have hle := linfty_opNNNorm_le_of_rowSum_le hS hpow fun i =>
      Finset.single_le_sum (f := fun i => ∑ j, (A ^ k) i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hpow i j) (Finset.mem_univ i)
    have hn : ‖A ^ k‖ ≤ ∑ i, ∑ j, (A ^ k) i j := by
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.coe_toReal, coe_nnnorm, ENNReal.toReal_ofReal hS] at h2
    exact Real.rpow_le_rpow (norm_nonneg _) hn (by positivity)
  · have hpow := pow_apply_nonneg hA k
    have hS : ∑ i, ∑ j, (A ^ k) i j ≤ ((Fintype.card V : ℝ) + 1) * ‖A ^ k‖ := by
      calc ∑ i, ∑ j, (A ^ k) i j ≤ ∑ _i : V, ‖A ^ k‖ :=
            Finset.sum_le_sum fun i _ => sum_apply_le_norm hpow i
        _ = (Fintype.card V : ℝ) * ‖A ^ k‖ := by simp
        _ ≤ ((Fintype.card V : ℝ) + 1) * ‖A ^ k‖ := by nlinarith [norm_nonneg (A ^ k)]
    have hS0 : 0 ≤ ∑ i, ∑ j, (A ^ k) i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpow i j
    calc (∑ i, ∑ j, (A ^ k) i j) ^ ((1 : ℝ) / k)
        ≤ (((Fintype.card V : ℝ) + 1) * ‖A ^ k‖) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow hS0 hS (by positivity)
      _ = ((Fintype.card V : ℝ) + 1) ^ ((1 : ℝ) / k) * ‖A ^ k‖ ^ ((1 : ℝ) / k) :=
          Real.mul_rpow (by positivity) (norm_nonneg _)

end Matrix

namespace Matrix

/-! ### The growth of one row of the powers -/

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- For a nonnegative matrix no positive entry leaves the set of coordinates that `R` reaches, `R`
included. -/
theorem forwardClosed_reachFinset (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    ForwardClosed M (reachFinset M R : Set V) := fun i hi j h => by
  refine Finset.mem_coe.2 (mem_reachFinset.2 (Or.inr ?_))
  rcases mem_reachFinset.1 (Finset.mem_coe.1 hi) with rfl | hR
  · exact reachable_of_apply_pos h
  · exact hR.trans hM (reachable_of_apply_pos h)

/-- One row of the powers of a nonnegative matrix dominates the whole block of its reach set: the
sum of all entries of the `n`-th power of the block is, at `n ≥ 1`, at most a constant times the
sum of the row of `M ^ n` at `R`. -/
theorem exists_sum_pow_blockOn_reachFinset_le (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ i, ∑ j, ((M.blockOn (reachFinset M R : Set V)) ^ n) i j ≤ C * ∑ j, (M ^ n) R j := by
  have hp : ∀ n i j, 0 ≤ (M ^ n) i j := fun n => pow_apply_nonneg hM n
  have hrow : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ j, ((M.blockOn (reachFinset M R : Set V)) ^ n) i j ≤ C * ∑ j, (M ^ n) R j := by
    intro i
    by_cases hi : i ∈ reachFinset M R
    · obtain ⟨a, ha⟩ : ∃ a, 0 < (M ^ a) R i := by
        rcases mem_reachFinset.1 hi with rfl | ⟨a, -, ha⟩
        · exact ⟨0, by simp⟩
        · exact ⟨a, ha⟩
      set K := ∑ l, ∑ j, (M ^ a) l j
      have hK : 0 ≤ K := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => hp a l j
      refine ⟨K / (M ^ a) R i, by positivity, fun n _ => ?_⟩
      simp_rw [pow_blockOn_apply_of_forwardClosed hM (forwardClosed_reachFinset hM R) n
        (Finset.mem_coe.2 hi)]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      calc (∑ j, (M ^ n) i j) * (M ^ a) R i = (M ^ a) R i * ∑ j, (M ^ n) i j := mul_comm _ _
        _ ≤ ∑ l, (M ^ a) R l * ∑ j, (M ^ n) l j :=
            Finset.single_le_sum (f := fun l => (M ^ a) R l * ∑ j, (M ^ n) l j)
              (fun l _ => mul_nonneg (hp a R l) (Finset.sum_nonneg fun j _ => hp n l j))
              (Finset.mem_univ i)
        _ = ∑ j, (M ^ (a + n)) R j := by
            simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_comm
        _ = ∑ l, (M ^ n) R l * ∑ j, (M ^ a) l j := by
            simp_rw [add_comm a n, pow_add, Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ l, (M ^ n) R l * K := by
            refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (hp n R l)
            exact Finset.single_le_sum (f := fun l => ∑ j, (M ^ a) l j)
              (fun l _ => Finset.sum_nonneg fun j _ => hp a l j) (Finset.mem_univ l)
        _ = K * ∑ j, (M ^ n) R j := by rw [← Finset.sum_mul, mul_comm]
    · refine ⟨0, le_rfl, fun n hn => ?_⟩
      rw [zero_mul]
      refine (Finset.sum_eq_zero fun j _ => ?_).le
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
      rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [blockOn, Matrix.of_apply, if_neg fun h => hi (Finset.mem_coe.1 h.1), zero_mul]
  choose C hC0 hC using hrow
  refine ⟨∑ i, C i + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hC0 i) one_pos,
    fun n hn => ?_⟩
  refine (Finset.sum_le_sum fun i _ => hC i n hn).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun j _ => hp n R j)

/-- The sum of the row at `R` of a power is at most the sum of all entries of the power of the block
of the reach set of `R`. Here `M` is entrywise nonnegative. -/
theorem sum_pow_apply_le_sum_pow_blockOn_reachFinset (hM : ∀ i j, 0 ≤ M i j) (R : V) (n : ℕ) :
    ∑ j, (M ^ n) R j ≤ ∑ i, ∑ j, ((M.blockOn (reachFinset M R : Set V)) ^ n) i j := by
  simp_rw [← pow_blockOn_apply_of_forwardClosed hM (forwardClosed_reachFinset hM R) n
    (Finset.mem_coe.2 (self_mem_reachFinset M R))]
  exact Finset.single_le_sum
    (f := fun i => ∑ j, ((M.blockOn (reachFinset M R : Set V)) ^ n) i j)
    (fun i _ => Finset.sum_nonneg fun j _ => pow_apply_nonneg (blockOn_nonneg hM _) n i j)
    (Finset.mem_univ R)

/-- **The growth rate of one row of the powers of a nonnegative matrix**: the `n`-th root of the sum
of the row at `R` of `M ^ n` tends to the spectral radius of the block of `M` on the coordinates `R`
reaches (`R` included). No irreducibility is assumed. -/
theorem tendsto_sum_pow_apply_rpow (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    Tendsto (fun n : ℕ => (∑ j, (M ^ n) R j) ^ ((1 : ℝ) / n)) atTop
      (𝓝 (M.componentRadius (reachFinset M R))) := by
  have hB := blockOn_nonneg hM (reachFinset M R : Set V)
  have hT := tendsto_sum_pow_rpow_realRadius hB
  obtain ⟨C, hC, hCle⟩ := exists_sum_pow_blockOn_reachFinset_le hM R
  have hroot : Tendsto (fun k : ℕ => (C⁻¹) ^ ((1 : ℝ) / k)) atTop (𝓝 1) := by
    have h := ((Real.continuousAt_const_rpow (a := C⁻¹) (b := 0)
      (by positivity)).tendsto).comp (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.rpow_zero] at h
    exact h
  have hlow := hroot.mul hT
  rw [one_mul] at hlow
  have hrow0 : ∀ n, 0 ≤ ∑ j, (M ^ n) R j := fun n =>
    Finset.sum_nonneg fun j _ => pow_apply_nonneg hM n R j
  have htot0 : ∀ n : ℕ, 0 ≤ ∑ i, ∑ j, ((M.blockOn (reachFinset M R : Set V)) ^ n) i j := fun n =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pow_apply_nonneg hB n i j
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hT ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← Real.mul_rpow (by positivity) (htot0 n)]
    refine Real.rpow_le_rpow (mul_nonneg (by positivity) (htot0 n)) ?_ (by positivity)
    rw [inv_mul_le_iff₀ hC]
    exact hCle n hn
  · exact Eventually.of_forall fun n =>
      Real.rpow_le_rpow (hrow0 n) (sum_pow_apply_le_sum_pow_blockOn_reachFinset hM R n)
        (by positivity)

/-- The sum of the entries of a power of a nonnegative matrix is at least that power of its spectral
radius. Here the exponent is at least one. -/
theorem realRadius_pow_le_sum_pow {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) (hn : 1 ≤ n) :
    A.realRadius ^ n ≤ ∑ i, ∑ j, (A ^ n) i j := by
  have hp : ∀ n i j, 0 ≤ (A ^ n) i j := fun n => pow_apply_nonneg hA n
  set t : ℕ → ℝ := fun n => ∑ i, ∑ j, (A ^ n) i j
  have ht0 : ∀ n, 0 ≤ t n := fun n =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp n i j
  have hsub : ∀ a b, t (a + b) ≤ t a * t b := fun a b => by
    calc t (a + b) = ∑ i, ∑ l, (A ^ a) i l * ∑ j, (A ^ b) l j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ i, ∑ l, (A ^ a) i l * t b := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left ?_ (hp a i l)
          exact Finset.single_le_sum (f := fun l => ∑ j, (A ^ b) l j)
            (fun l _ => Finset.sum_nonneg fun j _ => hp b l j) (Finset.mem_univ l)
      _ = t a * t b := by simp_rw [← Finset.sum_mul]; rfl
  have hpow : ∀ k, t (n * (k + 1)) ≤ t n ^ (k + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show n * (k + 1 + 1) = n * (k + 1) + n by ring, pow_succ]
      exact (hsub _ _).trans (mul_le_mul_of_nonneg_right ih (ht0 n))
  have hlim := (tendsto_sum_pow_rpow_realRadius hA).comp
    ((tendsto_id.const_mul_atTop' (Nat.lt_of_lt_of_le one_pos hn)).comp (tendsto_add_atTop_nat 1))
  have hle : A.realRadius ≤ t n ^ ((1 : ℝ) / n) := by
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    change t (n * (k + 1)) ^ ((1 : ℝ) / ((n * (k + 1) : ℕ) : ℝ)) ≤ _
    refine (Real.rpow_le_rpow (ht0 _) (hpow k) (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ht0 n)]
    congr 1
    push_cast
    field_simp
  calc A.realRadius ^ n ≤ (t n ^ ((1 : ℝ) / n)) ^ n :=
        pow_le_pow_left₀ (realRadius_nonneg A) hle n
    _ = t n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (ht0 n),
          one_div_mul_cancel (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)), Real.rpow_one]

/-- **The lower bound on one row**: for some `c > 0`, the sum of the row at `R` of `M ^ n` is at
least `c r ^ n` at every `n`, `r` the spectral radius of the block of `M` on the coordinates `R`
reaches. Here `M` is entrywise nonnegative. -/
theorem exists_mul_componentRadius_reachFinset_pow_le (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      c * M.componentRadius (reachFinset M R) ^ n ≤ ∑ j, (M ^ n) R j := by
  obtain ⟨C, hC, hCle⟩ := exists_sum_pow_blockOn_reachFinset_le hM R
  refine ⟨min 1 C⁻¹, lt_min one_pos (inv_pos.2 hC), fun n => ?_⟩
  have hr0 : 0 ≤ M.componentRadius (reachFinset M R) := realRadius_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∑ j, (M ^ 0) R j = 1 := by simp [Matrix.one_apply]
    rw [this, pow_zero, mul_one]
    exact min_le_left _ _
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg hr0 n)).trans ?_
    rw [inv_mul_le_iff₀ hC]
    exact (realRadius_pow_le_sum_pow (blockOn_nonneg hM _) n hn).trans (hCle n hn)

end Matrix
