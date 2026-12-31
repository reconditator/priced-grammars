/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PricedGrammars.Classical.Convex.GradedPressure

/-!
# Sums of real powers

Calculus facts about sums of real powers. For finite weighted power sums
`ξ ↦ Σ_i a_i·w_i^ξ` with positive bases: smoothness in the exponent, the derivative of the sum
and of its logarithm (the log-partition), the monotonicity of the ratio of consecutive values
(the Lehmer ratios), and the Bregman form of the relative entropy between two members of the
family `a·w^ξ/Σ a·w^ξ`. For a nonnegative subpolynomial sequence (`log m_n / log n → 0`): its
partial sums grow at most like `M^{1+δ}` for every `δ > 0`, and the ratios of the partial sums
along the doubling grid to `(2^{k+1})^γ` are summable for `γ > 1`. Two order facts about
nonpositive real powers in `[0, ∞]`, the comparison `Σ fᵢ^c ≤ (Σ fᵢ)^c` (`c ≥ 1`) and Jensen's
inequality for a power of order in `[0, 1]` in `[0, ∞]`, and the arithmetic of `x^{p/q}` and of
real powers read through `ENNReal.ofReal`, and two facts about `x^n` whose exponent may vanish.

## Main results

* `Real.contDiff_sum_mul_rpow`, `Real.hasDerivAt_sum_mul_rpow` — a weighted
  power sum with positive bases is smooth in the exponent, with derivative
  `Σ_i a_i·w_i^ξ·ln w_i`.
* `Real.hasDerivAt_log_sum_mul_rpow` — the derivative of `ξ ↦ ln Σ a·w^ξ` is the family
  mean of `ln w` (positive weights and bases, nonempty index).
* `Real.monotone_log_sum_mul_rpow_sub` — `ξ ↦ ln Σ a·w^ξ − ln Σ a·w^{ξ−1}` is nondecreasing
  (positive weights and bases, nonempty index).
* `Real.sum_tilt_mul_log_ratio_eq` — the relative entropy of member `x` from member `y` is
  `F(y) − F(x) − (y − x)·F'(x)`, `F = ln Σ a·w^ξ` (positive weights and bases, nonempty index).

* `Real.sum_range_le_add_rpow` — partial sums of a nonnegative subpolynomial
  sequence are at most `C + M^{1+δ}`, for every `δ > 0`.
* `Real.summable_grid_div_rpow` — the doubling-grid ratios are summable for `γ > 1`.
* `ENNReal.rpow_le_rpow_of_nonpos`, `ENNReal.one_le_rpow_of_le_one` — a
  nonpositive exponent reverses the order of bases in `[0, ∞]`, and a base at most one has a
  power at least one.
* `ENNReal.tsum_rpow_le_rpow_tsum` — `∑ fᵢ^c ≤ (∑ fᵢ)^c` for `c ≥ 1`, in `[0, ∞]`.
* `ENNReal.sum_ofReal_mul_rpow_le` — Jensen's inequality for a power of order in `[0, 1]`, read
  in `ℝ≥0∞` on real data: the weighted mean of the powers is at most the power of the weighted
  mean.
* `ENNReal.ofReal_rpow_pos`, `ENNReal.ofReal_rpow_ne_top`, `ENNReal.toReal_ofReal_rpow`,
  `ENNReal.ofReal_ite_rpow` — a real power of the reading of a strictly positive real is positive
  and finite, `(ofReal x ^ β).toReal = x ^ β` for `x ≥ 0`, and a power at `β > 0` passes through
  an `if … then a else 0`.
* `Real.log_rpow_of_pos_imp`, `Real.rpow_pos_of_pos_imp` — `ln (x^n) = n·ln x` and `x^n > 0` for
  `n ≥ 0` when `x > 0` wherever `n > 0` (the exponent `0` needs nothing of the base).
* `Real.rpow_div_natCast_pow`, `Real.le_rpow_div_natCast_of_pow_le`,
  `Real.rpow_div_natCast_le_of_pow_le` — `(x^{p/q})^q = x^p` for `x > 0`, and comparing
  `u ≥ 0` with `x^{p/q}` by comparing `u^q` with `x^p`.

## Modeling decisions

* Finite sums run over a `Fintype` index; weights `a` and bases `w` are real functions, with the
  positivity each statement names. The subpolynomial hypothesis is the real limit
  `log (m n) / log n → 0` along `ℕ`, with Mathlib's conventions `log 0 = 0` and `x/0 = 0`.

## Scope

* Only positive bases are treated for the power sums; the order facts in `[0, ∞]` are for
  nonpositive exponents, plus the comparison `∑ fᵢ^c ≤ (∑ fᵢ)^c` at `c ≥ 1`, and Jensen's
  inequality is for orders in `[0, 1]` only. The partial-sum
  bound gives some constant `C ≥ 0`, not an explicit one.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.
* A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, *Clustering with Bregman divergences*, J.
  Mach. Learn. Res. 6 (2005), 1705–1749.

## Tags

real power, power sum, log-partition, Lehmer ratio, Bregman divergence, subpolynomial growth
-/

@[expose] public section

namespace Real

open Filter in
open scoped ENNReal Topology in
/-- **Partial sums of a subpolynomial sequence.** If `log (m n) / log n → 0` for a nonnegative
sequence, then for every `δ > 0` its partial sums are at most `C + M^{1+δ}`. -/
theorem sum_range_le_add_rpow {m : ℕ → ℝ} (hm : ∀ (i : ℕ), (0 : ℝ) ≤ m i)
    (hsize : Filter.Tendsto (fun n ↦ Real.log (m n) / Real.log (↑n : ℝ)) Filter.atTop (nhds (0 :
        ℝ)))
    {δ : ℝ} (hδ : (0 : ℝ) < δ) : ∃ C, (0 : ℝ) ≤ C ∧ ∀ (M : ℕ), ∑ i ∈ Finset.range M, m i ≤ C + (↑M :
    ℝ) ^ ((1 : ℝ) + δ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hsize.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 2))
  refine ⟨∑ i ∈ Finset.range K, m i, Finset.sum_nonneg fun i _ => hm i, fun M => ?_⟩
  have hle : ∀ i ∈ Finset.range M, m i ≤ (if i < K then m i else 0) + (M : ℝ) ^ δ := by
    intro i hi
    have hiM : (i : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.1 hi).le
    split_ifs with hiK
    · have := Real.rpow_nonneg (Nat.cast_nonneg M) δ
      linarith
    · obtain ⟨hlt, h2⟩ := hK i (not_lt.1 hiK)
      have h1 : (1 : ℝ) < i := by exact_mod_cast lt_of_lt_of_le one_lt_two h2
      have hL : 0 < Real.log i := Real.log_pos h1
      have hipow : m i ≤ (i : ℝ) ^ δ := by
        rcases (hm i).eq_or_lt with h0 | hpos
        · rw [← h0]
          exact Real.rpow_nonneg (by positivity) δ
        · have hlog : Real.log (m i) < δ * Real.log i := by
            rwa [div_lt_iff₀ hL] at hlt
          rw [← Real.log_rpow (by linarith)] at hlog
          exact ((Real.log_lt_log_iff hpos (by positivity)).1 hlog).le
      have := Real.rpow_le_rpow (by positivity) hiM hδ.le
      linarith
  calc ∑ i ∈ Finset.range M, m i
      ≤ ∑ i ∈ Finset.range M, ((if i < K then m i else 0) + (M : ℝ) ^ δ) :=
        Finset.sum_le_sum hle
    _ = ∑ i ∈ (Finset.range M).filter (· < K), m i + M * (M : ℝ) ^ δ := by
        rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range K, m i + (M : ℝ) ^ (1 + δ) := by
        refine add_le_add ?_ (le_of_eq (Real.rpow_one_add' (Nat.cast_nonneg M)
          (by linarith)).symm)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) fun i _ _ => hm i

open Filter in
open scoped ENNReal Topology in
/-- **The doubling-grid ratios are summable.** For a nonnegative
subpolynomial sequence and any exponent `γ > 1`, the ratios of its partial sums at `2^{k+1}`
to `(2^{k+1})^γ` form a summable series. -/
theorem summable_grid_div_rpow {m : ℕ → ℝ} (hm : ∀ (i : ℕ), (0 : ℝ) ≤ m i)
    (hsize : Filter.Tendsto (fun n ↦ Real.log (m n) / Real.log (↑n : ℝ)) Filter.atTop (nhds (0 :
        ℝ)))
    {γ : ℝ} (hγ : (1 : ℝ) < γ) : Summable fun k ↦ (∑ i ∈ Finset.range ((2 : ℕ) ^ (k + (1 : ℕ))), m
    i) / ((2 : ℝ) ^ (k + (1 : ℕ))) ^ γ := by
  set δ : ℝ := (γ - 1) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  obtain ⟨C, hC, hsum⟩ := sum_range_le_add_rpow hm hsize hδ
  have hr1 : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hδ)
  have hgeo : Summable fun k : ℕ => C * (1 / 2 : ℝ) ^ (k + 1) + (((2 : ℝ) ^ δ)⁻¹) ^ (k + 1) :=
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)).mul_left C).add
      ((summable_geometric_of_lt_one (by positivity) hr1).comp_injective (add_left_injective 1))
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeo
  · exact div_nonneg (Finset.sum_nonneg fun i _ => hm i) (by positivity)
  · set x : ℝ := (2 : ℝ) ^ (k + 1) with hxdef
    have hx1 : 1 ≤ x := one_le_pow₀ one_le_two
    have hx0 : 0 < x := by positivity
    have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx0 γ
    have hM := hsum (2 ^ (k + 1))
    push_cast at hM
    rw [← hxdef] at hM
    have hsplit : (C + x ^ (1 + δ)) / x ^ γ = C / x ^ γ + (x ^ δ)⁻¹ := by
      rw [add_div, ← Real.rpow_sub hx0, ← Real.rpow_neg hx0.le]
      congr 2
      rw [hδdef]
      ring
    have hC' : C / x ^ γ ≤ C * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [one_div, inv_pow, ← hxdef]
      exact inv_anti₀ hx0 (Real.self_le_rpow_of_one_le hx1 hγ.le)
    have hxδ : x ^ δ = ((2 : ℝ) ^ δ) ^ (k + 1) := by
      rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    calc (∑ i ∈ Finset.range (2 ^ (k + 1)), m i) / x ^ γ
        ≤ (C + x ^ (1 + δ)) / x ^ γ := div_le_div_of_nonneg_right hM hxγ.le
      _ = C / x ^ γ + (x ^ δ)⁻¹ := hsplit
      _ ≤ C * (1 / 2 : ℝ) ^ (k + 1) + (((2 : ℝ) ^ δ)⁻¹) ^ (k + 1) := by
        rw [hxδ, inv_pow]
        exact add_le_add hC' le_rfl

section

open Filter Topology
variable {ι : Type*} [Fintype ι]

/-- A weighted power sum with positive bases is `ContDiff ℝ ⊤` in the exponent. -/
theorem contDiff_sum_mul_rpow {a w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ContDiff ℝ ⊤ fun ξ : ℝ => ∑ i, a i * w i ^ ξ := by
  have : (fun ξ : ℝ => ∑ i, a i * w i ^ ξ) =
      fun ξ => ∑ i, a i * Real.exp (Real.log (w i) * ξ) := by
    funext ξ
    exact Finset.sum_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (hw i)]
  rw [this]
  exact ContDiff.sum fun i _ =>
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The derivative of `ξ ↦ Σ_i a_i·w_i^ξ` is `Σ_i a_i·w_i^ξ·ln w_i` (positive bases). -/
theorem hasDerivAt_sum_mul_rpow {ι : Type*} [Fintype ι] {a w : ι → ℝ}
    (hw : ∀ (i : ι), (0 : ℝ) < w i) (ξ : ℝ) : HasDerivAt (fun ξ ↦ ∑ i, a i * w i ^ ξ) (∑ i, a i * w
    i ^ ξ * Real.log (w i)) ξ := by
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((Real.hasStrictDerivAt_const_rpow (hw i) ξ).hasDerivAt.const_mul (a i)))
  simpa [mul_assoc] using this

/-- **The derivative of the log-partition** is the family mean of `ln w`:
`(Σ a·w^ξ·ln w)/(Σ a·w^ξ)`. Here the weights `a` and the bases `w` are positive. -/
theorem hasDerivAt_log_sum_mul_rpow {ι : Type*} [Fintype ι] [Nonempty ι] {a w : ι → ℝ}
    (ha : ∀ (i : ι), (0 : ℝ) < a i) (hw : ∀ (i : ι), (0 : ℝ) < w i) (ξ : ℝ) : HasDerivAt (fun ξ
        ↦ Real.log
    (∑ i, a i * w i ^ ξ)) ((∑ i, a i * w i ^ ξ * Real.log (w i)) / ∑ i, a i * w i ^ ξ) ξ :=
  (hasDerivAt_sum_mul_rpow hw ξ).log (sum_mul_rpow_pos ha hw ξ).ne'

/-- **Monotone Lehmer ratios**: `ξ ↦ ln Σ a·w^ξ − ln Σ a·w^{ξ−1}` is nondecreasing, by the convexity
of the log-partition. Here the weights `a` and the bases `w` are positive. -/
theorem monotone_log_sum_mul_rpow_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    {a w : ι → ℝ} (ha : ∀ (i : ι), (0 : ℝ) < a i) (hw : ∀ (i : ι), (0 : ℝ) < w i) : Monotone fun ξ
        ↦ Real.log
    (∑ i, a i * w i ^ ξ) - Real.log (∑ i, a i * w i ^ (ξ - (1 : ℝ))) := by
  set f : ℝ → ℝ := fun ξ => Real.log (∑ i, a i * w i ^ ξ) with hf_def
  have hf : ∀ ξ, HasDerivAt f (deriv f ξ) ξ := fun ξ =>
    (hasDerivAt_log_sum_mul_rpow ha hw ξ).differentiableAt.hasDerivAt
  have hg : ∀ ξ, HasDerivAt (fun ξ => f ξ - f (ξ - 1)) (deriv f ξ - deriv f (ξ - 1)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun ξ : ℝ => f (ξ - 1)) (deriv f (ξ - 1)) ξ := by
      exact (hf (ξ - 1)).comp_sub_const ξ 1
    exact (hf ξ).sub h1
  have hmono : MonotoneOn (deriv f) Set.univ :=
    (convexOn_log_sum_mul_rpow ha hw).monotoneOn_deriv fun x _ => (hf x).differentiableAt
  refine monotone_of_deriv_nonneg (fun ξ => (hg ξ).differentiableAt) fun ξ => ?_
  rw [(hg ξ).deriv, sub_nonneg]
  exact hmono (Set.mem_univ _) (Set.mem_univ _) (by linarith)

/-- **The Bregman form of the family's relative entropy**: the relative entropy of the member `x`
from the member `y` of `a·w^ξ/Σ a·w^ξ` is `F(y) − F(x) − (y − x)·F'(x)` with `F = ln Σ a·w^ξ`. Here
the weights `a` and the bases `w` are positive. -/
theorem sum_tilt_mul_log_ratio_eq {ι : Type*} [Fintype ι] [Nonempty ι] {a w : ι → ℝ}
    (ha : ∀ (i : ι), (0 : ℝ) < a i) (hw : ∀ (i : ι), (0 : ℝ) < w i) (x y : ℝ) : ∑ i, (a i * w i ^ x
    / ∑ j, a j * w j ^ x) * Real.log ((a i * w i ^ x / ∑ j, a j * w j ^ x) / (a i * w i ^ y / ∑ j, a
    j * w j ^ y)) = Real.log (∑ j, a j * w j ^ y) - Real.log (∑ j, a j * w j ^ x) - (y - x) * ((∑ i,
    a i * w i ^ x * Real.log (w i)) / ∑ i, a i * w i ^ x) := by
  have hSx := sum_mul_rpow_pos ha hw x
  have hSy := sum_mul_rpow_pos ha hw y
  have hterm : ∀ i, Real.log ((a i * w i ^ x / ∑ j, a j * w j ^ x) /
      (a i * w i ^ y / ∑ j, a j * w j ^ y)) =
      (x - y) * Real.log (w i) + (Real.log (∑ j, a j * w j ^ y) -
        Real.log (∑ j, a j * w j ^ x)) := by
    intro i
    have hai := ha i
    have hx := Real.rpow_pos_of_pos (hw i) x
    have hy := Real.rpow_pos_of_pos (hw i) y
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hSx.ne',
      Real.log_div (by positivity) hSy.ne', Real.log_mul hai.ne' hx.ne',
      Real.log_mul hai.ne' hy.ne', Real.log_rpow (hw i), Real.log_rpow (hw i)]
    ring
  set S := ∑ j, a j * w j ^ x with hS
  set C := Real.log (∑ j, a j * w j ^ y) - Real.log S with hC
  simp_rw [hterm]
  have e1 : ∀ i, (a i * w i ^ x / S) * ((x - y) * Real.log (w i) + C) =
      (x - y) / S * (a i * w i ^ x * Real.log (w i)) + C / S * (a i * w i ^ x) :=
    fun i => by ring
  simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS]
  field_simp
  ring

open Matrix in
open scoped BigOperators ENNReal NNReal in
/-- **A nonpositive real power reverses the order of its base** in `[0, ∞]`. -/
theorem _root_.ENNReal.rpow_le_rpow_of_nonpos {a b : ENNReal} {z : ℝ} (hab : a ≤ b)
    (hz : z ≤ (0 : ℝ)) : b ^ z ≤ a ^ z := by
  rw [← neg_neg z, ENNReal.rpow_neg a, ENNReal.rpow_neg b]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hab (by linarith))

open Matrix in
open scoped BigOperators ENNReal NNReal in
/-- **A power of a base at most one is at least one at a nonpositive exponent.** -/
theorem _root_.ENNReal.one_le_rpow_of_le_one {a : ENNReal} {z : ℝ} (ha : a ≤ (1 : ENNReal))
    (hz : z ≤ (0 : ℝ)) : (1 : ENNReal) ≤ a ^ z := by
  simpa using ENNReal.rpow_le_rpow_of_nonpos ha hz

end

end Real

namespace ENNReal

open Filter Set in
open scoped Topology BigOperators in
/-- **A power at least one of a total dominates the total of the powers**: `∑ fᵢ^c ≤ (∑ fᵢ)^c`
for `c ≥ 1`, for any family in `[0, ∞]` (no finiteness or positivity is assumed), from the
termwise bound `x^c ≤ x·T^{c-1}` with `T` the total. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (f : ι → ENNReal) {c : ℝ} (hc : (1 : ℝ) ≤ c) : ∑' (i :
    ι), f i ^ c ≤ (∑' (i : ι), f i) ^ c := by
  have hc0 : (0 : ℝ) ≤ c - 1 := by linarith
  have hsplit : ∀ x : ℝ≥0∞, x ^ c = x * x ^ (c - 1) := by
    intro x
    rw [show c = 1 + (c - 1) by ring, ENNReal.rpow_add_of_nonneg 1 (c - 1) zero_le_one hc0,
      ENNReal.rpow_one]
    ring_nf
  calc ∑' i, f i ^ c ≤ ∑' i, f i * (∑' j, f j) ^ (c - 1) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [hsplit (f i)]
        gcongr
        exact ENNReal.le_tsum i
    _ = (∑' i, f i) * (∑' j, f j) ^ (c - 1) := ENNReal.tsum_mul_right
    _ = (∑' i, f i) ^ c := (hsplit _).symm

open Filter in
open scoped BigOperators Topology in
/-- **A real power passes through a guarded value**: for `β > 0`,
`(ofReal (if c then a else 0)) ^ β` is `(ofReal a) ^ β` if `c` holds and `0` otherwise. -/
theorem ofReal_ite_rpow {β : ℝ} (hβ : (0 : ℝ) < β) (c : Prop) [Decidable c] (a : ℝ) : ENNReal.ofReal
    (if c then a else (0 : ℝ)) ^ β = if c then ENNReal.ofReal a ^ β else (0 : ENNReal) := by
  split_ifs
  · rfl
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hβ]

open Filter in
open scoped BigOperators Topology in
/-- **Jensen's inequality for a power of order in `[0, 1]`**, read in `ℝ≥0∞` on real data: for
weights `v ≥ 0` summing to one and points `z ≥ 0`, the weighted mean of the powers `z^β` is at
most the power of the weighted mean. -/
theorem sum_ofReal_mul_rpow_le {ι : Type*} (t : Finset ι) {v z : ι → ℝ}
    (hv : ∀ i ∈ t, (0 : ℝ) ≤ v i) (hv1 : ∑ i ∈ t, v i = (1 : ℝ)) (hz : ∀ i ∈ t, (0 : ℝ) ≤ z i)
    {β : ℝ} (h0 : (0 : ℝ) ≤ β) (h1 : β ≤ (1 : ℝ)) : ∑ i ∈ t, ENNReal.ofReal (v i) * ENNReal.ofReal
    (z i) ^ β ≤ ENNReal.ofReal (∑ i ∈ t, v i * z i) ^ β := by
  have hJ := (Real.concaveOn_rpow h0 h1).le_map_sum hv hv1 (p := z) (fun i hi => hz i hi)
  simp only [smul_eq_mul] at hJ
  rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hv i hi)
    (hz i hi)) h0]
  calc ∑ i ∈ t, ENNReal.ofReal (v i) * ENNReal.ofReal (z i) ^ β
      = ENNReal.ofReal (∑ i ∈ t, v i * z i ^ β) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (hv i hi)
          (Real.rpow_nonneg (hz i hi) _)]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ENNReal.ofReal_mul (hv i hi), ENNReal.ofReal_rpow_of_nonneg (hz i hi) h0]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hJ

end ENNReal

namespace Real

open Filter in
open scoped BigOperators Topology in
/-- **The `q`-th power of `x^{p/q}`**: `(x^{p/q})^q = x^p` for `x > 0` and natural numbers `p` and
`q ≠ 0`. -/
theorem rpow_div_natCast_pow {x : ℝ} (hx : (0 : ℝ) < x) (p : ℕ) {q : ℕ} (hq : q ≠ (0 : ℕ)) : (x ^
    ((↑p : ℝ) / (↑q : ℝ))) ^ q = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq),
    Real.rpow_natCast]

open Filter in
open scoped BigOperators ENNReal Topology in
/-- **Below a rational power**: `u^q ≤ x^p` gives `u ≤ x^{p/q}`, for `x > 0`, `u ≥ 0` and natural
numbers `p` and `q ≠ 0`. -/
theorem le_rpow_div_natCast_of_pow_le {x u : ℝ} (hx : (0 : ℝ) < x) (hu : (0 : ℝ) ≤ u) (p : ℕ)
    {q : ℕ} (hq : q ≠ (0 : ℕ)) (h : u ^ q ≤ x ^ p) : u ≤ x ^ ((↑p : ℝ) / (↑q : ℝ)) :=
  (pow_le_pow_iff_left₀ hu (by positivity) hq).1
    (by rw [Real.rpow_div_natCast_pow hx p hq]; exact h)

open Filter in
open scoped BigOperators ENNReal Topology in
/-- **Above a rational power**: `x^p ≤ u^q` gives `x^{p/q} ≤ u`, for `x > 0`, `u ≥ 0` and natural
numbers `p` and `q ≠ 0`. -/
theorem rpow_div_natCast_le_of_pow_le {x u : ℝ} (hx : (0 : ℝ) < x) (hu : (0 : ℝ) ≤ u) (p : ℕ)
    {q : ℕ} (hq : q ≠ (0 : ℕ)) (h : x ^ p ≤ u ^ q) : x ^ ((↑p : ℝ) / (↑q : ℝ)) ≤ u :=
  (pow_le_pow_iff_left₀ (by positivity) hu hq).1
    (by rw [Real.rpow_div_natCast_pow hx p hq]; exact h)

/-- The logarithm of a real power `x ^ n` with `n ≥ 0`, when `x > 0` wherever `n > 0`: at `n = 0`
both sides vanish whatever `x` is. -/
theorem log_rpow_of_pos_imp {x n : ℝ} (hn : 0 ≤ n) (h : 0 < n → 0 < x) :
    Real.log (x ^ n) = n * Real.log x := by
  rcases hn.lt_or_eq with hn' | hn'
  · exact Real.log_rpow (h hn') n
  · rw [← hn', Real.rpow_zero, Real.log_one, zero_mul]

/-- A real power `x ^ n` with `n ≥ 0` is positive when `x > 0` wherever `n > 0`: at `n = 0` it is
`1`. -/
theorem rpow_pos_of_pos_imp {x n : ℝ} (hn : 0 ≤ n) (h : 0 < n → 0 < x) : 0 < x ^ n := by
  rcases hn.lt_or_eq with hn' | hn'
  · exact Real.rpow_pos_of_pos (h hn') n
  · rw [← hn', Real.rpow_zero]; exact one_pos

end Real

namespace ENNReal

/-- A real power of the reading of a strictly positive real is finite. -/
theorem ofReal_rpow_ne_top {x : ℝ} (hx : (0 : ℝ) < x) (β : ℝ) : ENNReal.ofReal x ^ β ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg' (ENNReal.ofReal_pos.2 hx) ENNReal.ofReal_ne_top

/-- A positive real raised to any order is a positive value of `[0, ∞]`. -/
theorem ofReal_rpow_pos {x : ℝ} (hx : (0 : ℝ) < x) (β : ℝ) : (0 : ENNReal) < ENNReal.ofReal x ^ β :=
  ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hx) ENNReal.ofReal_ne_top

open scoped BigOperators in
/-- The real reading of `ofReal x ^ β` is `x ^ β` for `x ≥ 0`, at every real exponent (both
sides read `0 ^ β` as `0` for `β ≠ 0`, the infinite value `0 ^ β = ∞` at `β < 0` being read as
`0` by `toReal`). -/
theorem toReal_ofReal_rpow {x : ℝ} (hx : (0 : ℝ) ≤ x) (β : ℝ) : (ENNReal.ofReal x ^ β).toReal = x ^
    β := by
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hx]

end ENNReal
