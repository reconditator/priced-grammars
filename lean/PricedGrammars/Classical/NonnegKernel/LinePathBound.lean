/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# Nearest-neighbour lines in a nonnegative kernel: binomial return masses

A kernel `K` on an index type `ι` carries a *line* when an injective sequence `e : ℕ → ι` has
`K(e j, e (j+1)) ≥ a` (a step up) and `K(e (j+1), e j) ≥ b` (a step down) at every `j`. Counting the
paths with `i` steps up and `m − i` steps down gives the binomial bound
`C(m, i)·aⁱ·b^{m−i} ≤ K^m(e(s+m), e(s+2i))`. On the diagonal, `K^{2k}(x, x) ≥ C(2k, k)·(ab)^k`, and
`C(2k, k) ≥ 4^k/(2k+1)` turns this into the lower bound `4ab ≤ ρ²` for the convergence norm
`ρ = limsup_n K^n(o,o)^{1/n}` of an irreducible kernel; when moreover `0 < ab < ∞` and `ρ² ≤ 4ab`,
the return series diverges at `1/ρ` (R-recurrence), since `Σ_k C(2k, k)/4^k` diverges.

## Main results

* `NonnegKernel.choose_mul_pow_le_pow_apply` — the binomial path bound along a line.
* `NonnegKernel.pow_apply_self_le_convergenceNorm_pow` — `K^m(o,o) ≤ ρ(o)^m`, every kernel.
* `NonnegKernel.mul_le_convergenceNorm_sq` — for an irreducible kernel with
  `C(2k, k)·c^k ≤ K^{2k}(x_k, x_k)` at some state `x_k` for every `k`: `4c ≤ ρ(o)²` at every `o`.
* `NonnegKernel.isRRecurrent_of_choose_mul_pow_le` — `C(2k, k)·c^k ≤ K^{2k}(o,o)` for every `k`,
  with `0 < c < ∞` and `ρ(o)² ≤ 4c`, gives R-recurrence at `o`.
* `NonnegKernel.isIrreducible_of_int`, `NonnegKernel.isIrreducible_of_nat` — a kernel on `ℤ` or on
  `ℕ` with nonzero entries to both neighbours is irreducible.
* `ENNReal.le_of_forall_pow_le_affine_mul_pow` — `y^k ≤ (a + bk)·x^k` for every `k`, with `a, b`
  finite, forces `y ≤ x`.

## Modeling decisions

* Kernels are `NonnegKernel ι`, entries in `[0, ∞]`; the line is an injective sequence `e`, so the
  index type is arbitrary and the line may be a half-line of a larger index set.
* The binomial bound is stated with start `e (s + m)` so that no subtraction of indices occurs.

## Scope

* Only lower bounds on return masses are proved; no upper bound on `ρ` comes from a line (an upper
  bound needs a subinvariant vector, `NonnegKernel.convergenceNorm_le_of_smul_le`).
* R-recurrence is concluded only at the exact value `ρ² = 4c` read through the hypothesis
  `ρ² ≤ 4c`; R-positivity or R-nullity is not decided here.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.1–6.2.

## Tags

nonnegative kernel, convergence norm, nearest-neighbour walk, central binomial coefficient,
R-recurrence, irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter PowerSeries

namespace ENNReal

/-- **An affine factor does not change the order of powers**: if `y^k ≤ (a + b·k)·x^k` for every
`k`, with `a` and `b` finite, then `y ≤ x`. -/
theorem le_of_forall_pow_le_affine_mul_pow {x y a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ k : ℕ, y ^ k ≤ (a + b * k) * x ^ k) : y ≤ x := by
  by_contra hxy
  rw [not_le] at hxy
  have hx : x ≠ ⊤ := hxy.ne_top
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact absurd hxy (by simp)
  by_cases hy : y = ⊤
  · have h1 := h 1
    rw [hy, pow_one, pow_one, top_le_iff] at h1
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top hb (by simp)⟩) hx h1
  -- work in the real numbers
  set q : ℝ := x.toReal / y.toReal with hq
  have hyr : 0 < y.toReal := ENNReal.toReal_pos hy0 hy
  have hq0 : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg hyr.le
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hyr]
    exact (ENNReal.toReal_lt_toReal hx hy).2 hxy
  have hlim : Tendsto (fun k : ℕ => (a.toReal + b.toReal * k) * q ^ k) atTop (𝓝 0) := by
    have h1 := _root_.tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h2 := tendsto_self_mul_const_pow_of_lt_one hq0 hq1
    have := (h1.const_mul a.toReal).add (h2.const_mul b.toReal)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    ring
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have hbk : b * k ≠ ⊤ := ENNReal.mul_ne_top hb (ENNReal.natCast_ne_top k)
  have hreal : y.toReal ^ k ≤ (a.toReal + b.toReal * k) * x.toReal ^ k := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ha, hbk⟩)
      (ENNReal.pow_ne_top hx)) (h k)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add ha hbk, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_natCast] at this
  have hyk : 0 < y.toReal ^ k := pow_pos hyr k
  have : (a.toReal + b.toReal * k) * q ^ k ≥ 1 := by
    rw [hq, div_pow, ← mul_div_assoc, ge_iff_le, le_div_iff₀ hyk, one_mul]
    exact hreal
  linarith

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The binomial path bound along a line**: if `e` is injective, `a ≤ K(e j, e (j+1))` and
`b ≤ K(e (j+1), e j)` at every `j`, then the paths of length `m` from `e (s + m)` with `i` steps up
and `m − i` steps down give `C(m, i)·aⁱ·b^{m−i} ≤ K^m(e (s + m), e (s + 2i))`. -/
theorem choose_mul_pow_le_pow_apply {K : NonnegKernel ι} {e : ℕ → ι}
    (he : Function.Injective e) {a b : ℝ≥0∞} (hup : ∀ j, a ≤ K (e j) (e (j + 1)))
    (hdown : ∀ j, b ≤ K (e (j + 1)) (e j)) (m s i : ℕ) :
    (m.choose i : ℝ≥0∞) * a ^ i * b ^ (m - i) ≤ (K ^ m) (e (s + m)) (e (s + 2 * i)) := by
  classical
  induction m generalizing s i with
  | zero =>
    rcases i with _ | i
    · simp [one_apply_self]
    · simp
  | succ m ih =>
    rw [pow_succ, mul_apply]
    rcases i with _ | i
    · -- all steps down: the last step is from `e (s + 1)`
      have h1 := ih (s + 1) 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero,
        mul_zero, add_zero] at h1 ⊢
      calc b ^ (m + 1) = b ^ m * b := pow_succ b m
        _ ≤ (K ^ m) (e (s + (m + 1))) (e (s + 1)) * K (e (s + 1)) (e s) := by
          rw [show s + (m + 1) = s + 1 + m by ring]
          exact mul_le_mul' h1 (hdown s)
        _ ≤ _ := ENNReal.le_tsum (f := fun z => (K ^ m) (e (s + (m + 1))) z * K z (e s))
          (e (s + 1))
    · -- the last step is up from `e (s + 1 + 2i)` or down from `e (s + 2i + 3)`
      have hA := ih (s + 1) i
      have hB := ih (s + 1) (i + 1)
      have hstart : s + (m + 1) = s + 1 + m := by ring
      rw [hstart]
      have hne : e (s + 1 + 2 * i) ≠ e (s + 1 + 2 * (i + 1)) := fun h => by
        have := he h
        omega
      have htwo := ENNReal.sum_le_tsum (f := fun z =>
        (K ^ m) (e (s + 1 + m)) z * K z (e (s + 2 * (i + 1))))
        ({e (s + 1 + 2 * i), e (s + 1 + 2 * (i + 1))} : Finset ι)
      rw [Finset.sum_pair hne] at htwo
      refine le_trans ?_ htwo
      have hupA : a ≤ K (e (s + 1 + 2 * i)) (e (s + 2 * (i + 1))) := by
        have := hup (s + 1 + 2 * i)
        rwa [show s + 1 + 2 * i + 1 = s + 2 * (i + 1) by ring] at this
      have hdownB : b ≤ K (e (s + 1 + 2 * (i + 1))) (e (s + 2 * (i + 1))) := by
        have := hdown (s + 2 * (i + 1))
        rwa [show s + 2 * (i + 1) + 1 = s + 1 + 2 * (i + 1) by ring] at this
      rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, add_mul, Nat.add_sub_add_right]
      refine add_le_add ?_ ?_
      · calc (m.choose i : ℝ≥0∞) * a ^ (i + 1) * b ^ (m - i)
            = (m.choose i * a ^ i * b ^ (m - i)) * a := by ring
          _ ≤ _ := mul_le_mul' hA hupA
      · rcases Nat.lt_or_ge i m with him | him
        · calc (m.choose (i + 1) : ℝ≥0∞) * a ^ (i + 1) * b ^ (m - i)
              = (m.choose (i + 1) * a ^ (i + 1) * b ^ (m - (i + 1))) * b := by
                rw [show m - i = m - (i + 1) + 1 by omega, pow_succ]
                ring
            _ ≤ _ := mul_le_mul' hB hdownB
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp

/-- **A return mass is at most the power of the convergence norm**: `K^m(o,o) ≤ ρ(o)^m`. -/
theorem pow_apply_self_le_convergenceNorm_pow (K : NonnegKernel ι) (o : ι) (m : ℕ) :
    (K ^ m) o o ≤ convergenceNorm K o ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [one_apply_self]
  have h := pow_apply_self_rpow_le_convergenceNorm K o hm.ne'
  calc (K ^ m) o o = ((K ^ m) o o ^ (1 / (m : ℝ))) ^ m := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          one_div_mul_cancel (by exact_mod_cast hm.ne'), ENNReal.rpow_one]
    _ ≤ convergenceNorm K o ^ m := by gcongr

/-- **Central binomial return masses bound the convergence norm from below**: for an irreducible
kernel, if every even length `2k` has a state `x_k` with `C(2k, k)·c^k ≤ K^{2k}(x_k, x_k)`, then
`4c ≤ ρ(o)²` at every state `o`. -/
theorem mul_le_convergenceNorm_sq {K : NonnegKernel ι} (hK : K.IsIrreducible) {c : ℝ≥0∞}
    (h : ∀ k : ℕ, ∃ x, ((2 * k).choose k : ℝ≥0∞) * c ^ k ≤ (K ^ (2 * k)) x x) (o : ι) :
    4 * c ≤ convergenceNorm K o ^ 2 := by
  refine ENNReal.le_of_forall_pow_le_affine_mul_pow (a := 1) (b := 2) (by simp) (by simp)
    fun k => ?_
  obtain ⟨x, hx⟩ := h k
  have hcb : ((4 ^ k : ℕ) : ℝ≥0∞) ≤ ((2 * k + 1) * (2 * k).choose k : ℕ) :=
    Nat.cast_le.2 (Nat.four_pow_le_two_mul_add_one_mul_central_binom k)
  push_cast at hcb
  calc (4 * c) ^ k = 4 ^ k * c ^ k := mul_pow 4 c k
    _ ≤ (2 * k + 1) * (2 * k).choose k * c ^ k := by gcongr
    _ = (1 + 2 * k) * (((2 * k).choose k : ℝ≥0∞) * c ^ k) := by ring
    _ ≤ (1 + 2 * k) * (K ^ (2 * k)) x x := by gcongr
    _ ≤ (1 + 2 * k) * convergenceNorm K x ^ (2 * k) := by
        gcongr
        exact pow_apply_self_le_convergenceNorm_pow K x (2 * k)
    _ = (1 + 2 * (k : ℝ≥0∞)) * (convergenceNorm K o ^ 2) ^ k := by
        rw [hK.convergenceNorm_eq x o, ← pow_mul]

/-- **Central binomial return masses at the critical value give R-recurrence**: if
`C(2k, k)·c^k ≤ K^{2k}(o,o)` for every `k`, with `0 < c < ∞` and `ρ(o)² ≤ 4c`, then the return
series diverges at `1/ρ(o)`. -/
theorem isRRecurrent_of_choose_mul_pow_le {K : NonnegKernel ι} {o : ι} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) (h : ∀ k : ℕ, ((2 * k).choose k : ℝ≥0∞) * c ^ k ≤ (K ^ (2 * k)) o o)
    (hρ : convergenceNorm K o ^ 2 ≤ 4 * c) : IsRRecurrent K o := by
  rw [IsRRecurrent, isRTransient_iff_evalENNReal, not_not, evalENNReal_apply]
  set z := (convergenceNorm K o)⁻¹ with hz
  have hsub : ∑' k : ℕ, coeff (2 * k) (transitionSeries K o o) * z ^ (2 * k) ≤
      ∑' n, coeff n (transitionSeries K o o) * z ^ n :=
    ENNReal.tsum_comp_le_tsum_of_injective (fun a b hab => by simpa using hab)
      (fun n => coeff n (transitionSeries K o o) * z ^ n)
  refine top_le_iff.1 (le_trans ?_ hsub)
  rw [← ENNReal.tsum_inv_add_mul_eq_top (a := 1) (b := 2) (by simp) (by simp)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [coeff_transitionSeries]
  have hz2 : (4 * c)⁻¹ ≤ z ^ 2 := by
    rw [hz, ← ENNReal.inv_pow]
    exact ENNReal.inv_le_inv.2 hρ
  have hcb : ((4 ^ k : ℕ) : ℝ≥0∞) ≤ ((2 * k + 1) * (2 * k).choose k : ℕ) :=
    Nat.cast_le.2 (Nat.four_pow_le_two_mul_add_one_mul_central_binom k)
  push_cast at hcb
  have h4 : c * (4 * c)⁻¹ = 4⁻¹ := by
    rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel hc0 hct,
      mul_one]
  have hk : (1 + 2 * (k : ℝ≥0∞)) ≠ 0 := by simp
  have hkt : (1 + 2 * (k : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top k)⟩
  have key : (1 + 2 * (k : ℝ≥0∞))⁻¹ ≤ (2 * k).choose k * (4⁻¹) ^ k := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
    calc (1 + 2 * (k : ℝ≥0∞))⁻¹ * 4 ^ k
        ≤ (1 + 2 * (k : ℝ≥0∞))⁻¹ * ((2 * k + 1) * (2 * k).choose k) := by gcongr
      _ = (2 * k).choose k := by
        rw [← mul_assoc, show (2 * (k : ℝ≥0∞) + 1) = 1 + 2 * k by ring,
          ENNReal.inv_mul_cancel hk hkt, one_mul]
  calc (1 + 2 * (k : ℝ≥0∞))⁻¹
      ≤ (2 * k).choose k * (c * (4 * c)⁻¹) ^ k := by rw [h4]; exact key
    _ ≤ (2 * k).choose k * c ^ k * (z ^ 2) ^ k := by
        rw [mul_pow, ← mul_assoc]
        gcongr
    _ ≤ (K ^ (2 * k)) o o * z ^ (2 * k) := by
        rw [← pow_mul]
        gcongr
        exact h k

/-- **A kernel on `ℤ` with nonzero entries to both neighbours is irreducible.** -/
theorem isIrreducible_of_int {K : NonnegKernel ℤ} (hup : ∀ n, K n (n + 1) ≠ 0)
    (hdown : ∀ n, K (n + 1) n ≠ 0) : K.IsIrreducible := by
  have hu : ∀ (n : ℤ) (k : ℕ), Relation.TransGen (fun a b => K a b ≠ 0) n (n + k + 1) := by
    intro n k
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact Relation.TransGen.single (hup n)
    | succ k ih =>
      refine ih.tail ?_
      have := hup (n + k + 1)
      push_cast
      rwa [show n + (k + 1) + 1 = n + k + 1 + 1 by ring]
  have hd : ∀ (n : ℤ) (k : ℕ), Relation.TransGen (fun a b => K a b ≠ 0) (n + k + 1) n := by
    intro n k
    induction k with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact Relation.TransGen.single (hdown n)
    | succ k ih =>
      refine Relation.TransGen.head ?_ ih
      have := hdown (n + k + 1)
      push_cast
      rwa [show n + (k + 1) + 1 = n + k + 1 + 1 by ring]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨k, hk⟩ := Int.exists_add_of_le (show i + 1 ≤ j by omega)
    have := hu i k
    rwa [show i + k + 1 = j by omega] at this
  · exact (hu i 0).trans (by simpa using hd i 0)
  · obtain ⟨k, hk⟩ := Int.exists_add_of_le (show j + 1 ≤ i by omega)
    have := hd j k
    rwa [show j + k + 1 = i by omega] at this

/-- **A kernel on `ℕ` with nonzero entries to both neighbours is irreducible.** -/
theorem isIrreducible_of_nat {K : NonnegKernel ℕ} (hup : ∀ n, K n (n + 1) ≠ 0)
    (hdown : ∀ n, K (n + 1) n ≠ 0) : K.IsIrreducible := by
  have hu : ∀ n k : ℕ, Relation.TransGen (fun a b => K a b ≠ 0) n (n + k + 1) := by
    intro n k
    induction k with
    | zero => exact Relation.TransGen.single (hup n)
    | succ k ih => exact ih.tail (hup (n + k + 1))
  have hd : ∀ n k : ℕ, Relation.TransGen (fun a b => K a b ≠ 0) (n + k + 1) n := by
    intro n k
    induction k with
    | zero => exact Relation.TransGen.single (hdown n)
    | succ k ih => exact Relation.TransGen.head (hdown (n + k + 1)) ih
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hu i k
  · exact (hu i 0).trans (hd i 0)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hd j k

end NonnegKernel
