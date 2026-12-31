/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Scales of polynomial order

Two scales of order `n ^ j`, the binomial coefficient `C(n + j, j)` and the power `(n + 1) ^ j`:
their ratios, their behaviour against geometric factors and along residue classes, the running sums
and a Stolz–Cesàro rule at the binomial scales.

## Main definitions

* `binomScale` — `C(n + j, j)`.
* `powScale` — `(n + 1) ^ j`.

## Main results

* `tendsto_div_binomScale_succ_of_sub`: Stolz–Cesàro at the binomial scales.
* `summable_pow_mul_of_ratio`, `tendsto_pow_mul_of_ratio`: a geometric factor beats a positive
  sequence of ratio tending to one.

## Modeling decisions

* The binomial scale is used for running sums, the power scale for residue classes.

## Scope

* Real sequences only; no matrix or branching process is involved.

## Tags

polynomial scale, binomial coefficient, Stolz–Cesàro
-/

@[expose] public section

open Filter
open scoped Topology

namespace Real

/-- A positive sequence of ratio tending to one, times a geometric factor `θⁿ` with `0 < θ < 1`, is
summable. -/
theorem summable_pow_mul_of_ratio {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {p : ℕ → ℝ}
    (hp : ∀ n, 0 < p n)
    (hr : Tendsto (fun n => p (n + 1) / p n) atTop (𝓝 1)) : Summable (fun n => θ ^ n * p n) := by
  refine summable_of_ratio_test_tendsto_lt_one hθ1
    (Eventually.of_forall fun n => (mul_pos (pow_pos hθ0 n) (hp n)).ne') ?_
  have h := hr.const_mul θ
  rw [mul_one] at h
  refine h.congr fun n => ?_
  rw [Real.norm_of_nonneg (mul_pos (pow_pos hθ0 _) (hp _)).le,
    Real.norm_of_nonneg (mul_pos (pow_pos hθ0 _) (hp _)).le, pow_succ, mul_div_assoc',
    div_eq_div_iff (hp n).ne' (mul_pos (pow_pos hθ0 n) (hp n)).ne']
  ring

/-- A positive sequence of ratio tending to one, times a geometric factor `θⁿ` with `0 < θ < 1`,
tends to zero. -/
theorem tendsto_pow_mul_of_ratio {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hr : Tendsto (fun n => p (n + 1) / p n) atTop (𝓝 1)) :
    Tendsto (fun n => θ ^ n * p n) atTop (𝓝 0) :=
  (summable_pow_mul_of_ratio hθ0 hθ1 hp hr).tendsto_atTop_zero

/-- The binomial scale `C(n + j, j)`, of order `n ^ j / j!`; the scale at critical height `j +
1`. -/
noncomputable def binomScale (j n : ℕ) : ℝ := ((n + j).choose j : ℝ)

/-- The binomial scale is positive. -/
theorem binomScale_pos (j n : ℕ) : 0 < binomScale j n := by
  rw [binomScale]; exact_mod_cast Nat.choose_pos (Nat.le_add_left j n)

/-- The binomial scale is at least one. -/
theorem one_le_binomScale (j n : ℕ) : 1 ≤ binomScale j n := by
  rw [binomScale]; exact_mod_cast Nat.choose_pos (Nat.le_add_left j n)

/-- At `j = 0` the binomial scale is one. -/
theorem binomScale_zero (n : ℕ) : binomScale 0 n = 1 := by simp [binomScale]

/-- The hockey stick: the binomial scale of the next order is the running sum. -/
theorem sum_range_succ_binomScale (j n : ℕ) : ∑ i ∈ Finset.range (n + 1), binomScale j i =
    binomScale (j + 1) n := by
  simp only [binomScale]
  rw [← Nat.cast_sum, Nat.sum_range_add_choose, add_assoc]

/-- The binomial scale increases with the order `j`. -/
theorem binomScale_le_binomScale_succ (j n : ℕ) : binomScale j n ≤ binomScale (j + 1) n := by
  rw [← sum_range_succ_binomScale]
  exact Finset.single_le_sum (f := fun i => binomScale j i) (fun i _ => (binomScale_pos j i).le)
    (Finset.self_mem_range_succ n)

/-- The sum of the first `n` binomial scales of order `j` is at most the scale of order `j + 1`. -/
theorem sum_range_binomScale_le (j n : ℕ) : ∑ i ∈ Finset.range n, binomScale j i ≤
    binomScale (j + 1) n := by
  rw [← sum_range_succ_binomScale]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    fun i _ _ => (binomScale_pos j i).le

/-- The binomial scale of order `j + 1` is at least `n + 1`. -/
theorem add_one_le_binomScale_succ (j n : ℕ) : (n : ℝ) + 1 ≤ binomScale (j + 1) n := by
  rw [← sum_range_succ_binomScale]
  calc (n : ℝ) + 1 = ∑ i ∈ Finset.range (n + 1), (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => one_le_binomScale j i

/-- The recursion in `n` of the binomial scale. -/
theorem binomScale_succ_mul (j n : ℕ) : binomScale j (n + 1) * ((n : ℝ) + 1) = binomScale j n *
    ((n : ℝ) + j + 1) := by
  have h := Nat.choose_mul_succ_eq (n + j) j
  have e : n + j + 1 - j = n + 1 := by omega
  rw [e] at h
  change ((n + 1 + j).choose j : ℝ) * ((n : ℝ) + 1) = ((n + j).choose j : ℝ) * ((n : ℝ) + j + 1)
  have e2 : n + 1 + j = n + j + 1 := by omega
  rw [e2]
  exact_mod_cast h.symm

/-- The recursion in the order `j` of the binomial scale. -/
theorem binomScale_mul_succ (j n : ℕ) : ((n : ℝ) + j + 1) * binomScale j n = binomScale (j + 1) n *
    ((j : ℝ) + 1) := by
  have h := Nat.add_one_mul_choose_eq (n + j) j
  change ((n : ℝ) + j + 1) * ((n + j).choose j : ℝ) =
    ((n + j + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1)
  exact_mod_cast h

/-- The ratio of consecutive binomial scales tends to one. -/
theorem tendsto_binomScale_succ_div (j : ℕ) :
    Tendsto (fun n => binomScale j (n + 1) / binomScale j n) atTop (𝓝 1) := by
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ)
  have h3 := h2.const_add 1
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun n => ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff (binomScale_pos j n).ne']
  have h := binomScale_succ_mul j n
  have e : (1 + (j : ℝ) * (1 / ((n : ℝ) + 1))) * binomScale j n =
      binomScale j n * ((n : ℝ) + j + 1) / ((n : ℝ) + 1) := by
    field_simp
    ring
  rw [e, ← h, mul_div_cancel_right₀ _ hn]

/-- The inverse ratio of consecutive binomial scales tends to one. -/
theorem tendsto_binomScale_div_succ (j : ℕ) :
    Tendsto (fun n => binomScale j n / binomScale j (n + 1)) atTop (𝓝 1) := by
  have := (tendsto_binomScale_succ_div j).inv₀ one_ne_zero
  rw [inv_one] at this
  exact this.congr fun n => by rw [inv_div]

/-- The binomial scale is negligible against the scale of the next order. -/
theorem tendsto_binomScale_div_binomScale_succ (j : ℕ) :
    Tendsto (fun n => binomScale j n / binomScale (j + 1) n) atTop (𝓝 0) := by
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((j : ℝ) + 1)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => div_nonneg (binomScale_pos j n).le (binomScale_pos _ n).le)
    (fun n => ?_) h2
  have h := binomScale_mul_succ j n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_iff₀ (binomScale_pos _ n)]
  have e : ((j : ℝ) + 1) * (1 / ((n : ℝ) + 1)) * binomScale (j + 1) n =
      ((n : ℝ) + j + 1) * binomScale j n / ((n : ℝ) + 1) := by
    rw [h]; ring
  rw [e, le_div_iff₀ hn]
  have := mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) (binomScale_pos j n).le
  linarith

/-- A geometric factor `θⁿ`, `0 < θ < 1`, times the binomial scale tends to zero. -/
theorem tendsto_pow_mul_binomScale {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℕ) :
    Tendsto (fun n => θ ^ n * binomScale j n) atTop (𝓝 0) :=
  tendsto_pow_mul_of_ratio hθ0 hθ1 (binomScale_pos j) (tendsto_binomScale_succ_div j)

/-- A geometric factor `θⁿ`, `0 < θ < 1`, times the square of the next binomial scale over the
present one tends to zero. -/
theorem tendsto_pow_mul_binomScale_sq_div {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (j : ℕ) :
    Tendsto (fun n => θ ^ n * (binomScale (j + 1) n ^ 2 / binomScale j n)) atTop (𝓝 0) := by
  refine tendsto_pow_mul_of_ratio hθ0 hθ1
    (fun n => div_pos (pow_pos (binomScale_pos _ n) 2) (binomScale_pos j n)) ?_
  have h1 :=
    ((tendsto_binomScale_succ_div (j + 1)).pow 2).div (tendsto_binomScale_succ_div j) one_ne_zero
  rw [one_pow, div_one] at h1
  refine h1.congr fun n => ?_
  have h6 := (binomScale_pos (j + 1) n).ne'
  have h7 := (binomScale_pos j n).ne'
  have h8 := (binomScale_pos j (n + 1)).ne'
  simp only [Pi.div_apply]
  field_simp

/-- **Stolz–Cesàro at the binomial scales.** -/
theorem tendsto_div_binomScale_succ_of_sub {a : ℕ → ℝ} {g : ℝ} (j : ℕ)
    (h : Tendsto (fun n => (a (n + 1) - a n) / binomScale j n) atTop (𝓝 g)) :
    Tendsto (fun n => a n / binomScale (j + 1) n) atTop (𝓝 g) := by
  have hf : (fun n => (a (n + 1) - a n) - g * binomScale j n) =o[atTop] fun n => binomScale j n :=
    by
    rw [Asymptotics.isLittleO_iff_tendsto fun n hn => absurd hn (binomScale_pos j n).ne']
    have h0 := h.sub_const g
    rw [sub_self] at h0
    refine h0.congr fun n => ?_
    have := (binomScale_pos j n).ne'
    field_simp
  have hSig : Tendsto (fun n => ∑ i ∈ Finset.range n, binomScale j i) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    calc (n : ℝ) = ∑ i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, binomScale j i := Finset.sum_le_sum fun i _ => one_le_binomScale j i
  have hs := hf.sum_range (fun n => (binomScale_pos j n).le) hSig
  have hsum : ∀ n, ∑ i ∈ Finset.range n, ((a (i + 1) - a i) - g * binomScale j i) =
      a n - a 0 - g * ∑ i ∈ Finset.range n, binomScale j i := fun n => by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.mul_sum]
  simp only [hsum] at hs
  have h2 := hs.tendsto_div_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n => (a (n + 1) - a 0) / binomScale (j + 1) n) atTop (𝓝 g) := by
    have h0 := h2.add_const g
    rw [zero_add] at h0
    refine h0.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [sum_range_succ_binomScale]
    have := (binomScale_pos (j + 1) n).ne'
    field_simp
    ring
  have hinv : Tendsto (fun n => a 0 / binomScale (j + 1) n) atTop (𝓝 0) := by
    have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |a 0|
    rw [mul_zero] at h5
    refine squeeze_zero_norm (fun n => ?_) h5
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (binomScale_pos _ n),
      div_le_iff₀ (binomScale_pos _ n)]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc |a 0| = |a 0| * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by field_simp
      _ ≤ |a 0| * (1 / ((n : ℝ) + 1)) * binomScale (j + 1) n :=
          mul_le_mul_of_nonneg_left (add_one_le_binomScale_succ j n) (by positivity)
  have h4 : Tendsto (fun n => a (n + 1) / binomScale (j + 1) n) atTop (𝓝 g) := by
    have h0 := h3.add hinv
    rw [add_zero] at h0
    exact h0.congr fun n => by ring
  have h5 : Tendsto (fun n => a (n + 1) / binomScale (j + 1) (n + 1)) atTop (𝓝 g) := by
    have h0 := h4.mul (tendsto_binomScale_div_succ (j + 1))
    rw [mul_one] at h0
    refine h0.congr fun n => ?_
    have h6 := (binomScale_pos (j + 1) n).ne'
    have h7 := (binomScale_pos (j + 1) (n + 1)).ne'
    field_simp
  exact (tendsto_add_atTop_iff_nat 1).1 h5

/-- The binomial scale over `n ^ k` tends to `1 / k!`. -/
theorem tendsto_binomScale_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => binomScale k n / (n : ℝ) ^ k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  induction k with
  | zero => simp [binomScale_zero]
  | succ k ih =>
    have h1 : Tendsto (fun n : ℕ => 1 + ((k : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) + 1)).const_add 1
      rwa [add_zero] at this
    have h2 := (ih.mul h1).div_const ((k : ℝ) + 1)
    have e : (1 / (k.factorial : ℝ) * 1) / ((k : ℝ) + 1) = 1 / ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have := (Nat.cast_pos.2 (Nat.factorial_pos k) : (0 : ℝ) < (k.factorial : ℝ)).ne'
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h3 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h5 := binomScale_mul_succ k n
    have h6 : binomScale (k + 1) n = ((n : ℝ) + k + 1) * binomScale k n / ((k : ℝ) + 1) := by
      rw [h5, mul_div_cancel_right₀ _ h4]
    rw [h6, pow_succ]
    field_simp
    ring

/-- The binomial scale in `m` over `(H m + r) ^ k` tends to `H ^ (-k) / k!`. -/
theorem tendsto_binomScale_div_pow_residue (k : ℕ) {H : ℕ} (hH : 0 < H) (r : ℕ) :
    Tendsto (fun m : ℕ => binomScale k m / ((H * m + r : ℕ) : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ) * ((H : ℝ)⁻¹) ^ k)) := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have h1 : Tendsto (fun m : ℕ => (H : ℝ) + (r : ℝ) / (m : ℝ)) atTop (𝓝 H) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).const_add (H : ℝ)
    rwa [add_zero] at this
  have h2 := h1.inv₀ hH'.ne'
  have h3 := (tendsto_binomScale_div_pow k).mul (h2.pow k)
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hd : (0 : ℝ) < (H : ℝ) * m + r :=
    add_pos_of_pos_of_nonneg (mul_pos hH' hm') (Nat.cast_nonneg r)
  have e1 : (H : ℝ) + (r : ℝ) / (m : ℝ) = ((H : ℝ) * m + r) / m := by
    field_simp
  rw [e1, inv_div, div_pow, Nat.cast_add, Nat.cast_mul]
  have h4 := (pow_pos hm' k).ne'
  have h5 := (pow_pos hd k).ne'
  field_simp

/-- The power scale `(n + 1) ^ j`. -/
noncomputable def powScale (j n : ℕ) : ℝ := ((n : ℝ) + 1) ^ j

/-- The power scale is positive. -/
theorem powScale_pos (j n : ℕ) : 0 < powScale j n := by unfold powScale; positivity

/-- The power scale is at least one. -/
theorem one_le_powScale (j n : ℕ) : 1 ≤ powScale j n :=
  one_le_pow₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

/-- The power scale is monotone in `n`. -/
theorem powScale_mono (j : ℕ) {i n : ℕ} (h : i ≤ n) : powScale j i ≤ powScale j n :=
  pow_le_pow_left₀ (by positivity) (by have : (i : ℝ) ≤ n := Nat.cast_le.2 h; linarith) j

/-- A fixed shift of the index does not change the power scale in the limit. -/
theorem tendsto_powScale_sub_div (j i : ℕ) :
    Tendsto (fun n : ℕ => powScale j (n - i) / powScale j n) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (i : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n : ℕ => (1 - (i : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ j) atTop (𝓝 1) := by
    have := (h0.const_sub 1).pow j
    simpa using this
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop i] with n hn
  unfold powScale
  rw [← div_pow]
  congr 1
  have hn' : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The ratio of consecutive power scales tends to one. -/
theorem tendsto_powScale_div_succ (j : ℕ) :
    Tendsto (fun n : ℕ => powScale j n / powScale j (n + 1)) atTop (𝓝 1) :=
  ((tendsto_powScale_sub_div j 1).comp (tendsto_add_atTop_nat 1)).congr fun n => by
    simp [Function.comp]

/-- The power scale times a geometric factor `σᵏ`, `0 < σ < 1`, is summable. -/
theorem summable_powScale_mul_pow (j : ℕ) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    Summable fun k => powScale j k * σ ^ k := by
  have hr : Tendsto (fun n => powScale j (n + 1) / powScale j n) atTop (𝓝 1) := by
    have h' := (tendsto_powScale_div_succ j).inv₀ one_ne_zero
    rw [inv_one] at h'
    exact h'.congr fun n => by rw [inv_div]
  exact (summable_pow_mul_of_ratio h0 h1 (powScale_pos j) hr).congr fun k => mul_comm _ _

/-- A fixed shift of the index does not change the binomial scale in the limit. -/
theorem tendsto_binomScale_add_div (k r : ℕ) :
    Tendsto (fun m : ℕ => binomScale k (m + r) / binomScale k m) atTop (𝓝 1) := by
  induction r with
  | zero => simpa using tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
      |>.congr fun m => (div_self (binomScale_pos k m).ne').symm
  | succ r ih =>
    have h := ((tendsto_binomScale_succ_div k).comp (tendsto_add_atTop_nat r)).mul ih
    rw [mul_one] at h
    refine h.congr fun m => ?_
    have := (binomScale_pos k (m + r)).ne'
    simp only [Function.comp]
    rw [← add_assoc, div_mul_div_cancel₀ this]

/-- The power scale at `m` over that at `H m + t` tends to `H ^ (-j)`. -/
theorem tendsto_powScale_div_residue (j : ℕ) {H : ℕ} (hH : 0 < H) (t : ℕ) :
    Tendsto (fun m : ℕ => powScale j m / powScale j (H * m + t)) atTop (𝓝 (((H : ℝ)⁻¹) ^ j)) := by
  have hH' : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have h1 : Tendsto (fun m : ℕ => (1 + (1 : ℝ) / (m : ℝ)) /
      ((H : ℝ) + ((t : ℝ) + 1) / (m : ℝ))) atTop (𝓝 ((H : ℝ)⁻¹)) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1).div
      ((tendsto_const_div_atTop_nhds_zero_nat ((t : ℝ) + 1)).const_add (H : ℝ))
      (by rw [add_zero]; exact hH'.ne')
    rwa [add_zero, add_zero, one_div] at h
  refine (h1.pow j).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hd : (0 : ℝ) < (H : ℝ) * m + t + 1 := by positivity
  have e : (1 + 1 / (m : ℝ)) / ((H : ℝ) + ((t : ℝ) + 1) / m) =
      ((m : ℝ) + 1) / ((H : ℝ) * m + t + 1) := by
    rw [div_eq_div_iff (by positivity) hd.ne']
    field_simp
    ring
  unfold powScale
  rw [e, div_pow]
  push_cast
  rfl

/-! ### A limit read some steps later -/

/-- If `a m` has limit `ℓ` at the scale `n ^ j ρ ^ n` along `n = H m + r`, then at the scale read
`K` steps later it has the limit `ℓ / ρ ^ (H K)`. Here `ρ > 0` and `H ≥ 1`. -/
theorem tendsto_div_order_shift {ρ : ℝ} (hρ : 0 < ρ) {H : ℕ} (hH : 0 < H) (j K r : ℕ) {a : ℕ → ℝ}
    {ℓ : ℝ} (h : Tendsto (fun m : ℕ => a m / (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)))
      atTop (𝓝 ℓ)) :
    Tendsto (fun m : ℕ => a m / (((H * (m + K) + r : ℕ) : ℝ) ^ j * ρ ^ (H * (m + K) + r)))
      atTop (𝓝 (ℓ * (ρ ^ (H * K))⁻¹)) := by
  have hto : Tendsto (fun m : ℕ => H * m + r) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hH).trans (Nat.le_add_right _ r))
      tendsto_id
  have h1 := ((tendsto_natCast_div_add_atTop ((H * K : ℕ) : ℝ)).comp hto).pow j
  have h2 := (h.mul h1).mul_const (ρ ^ (H * K))⁻¹
  rw [one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hn : (0 : ℝ) < ((H * m + r : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.mul_pos hH hm) (Nat.le_add_right _ r)
  have e : H * (m + K) + r = (H * m + r) + H * K := by ring
  have h3 : (0 : ℝ) < ((H * m + r : ℕ) : ℝ) + ((H * K : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg hn (Nat.cast_nonneg _)
  have h4 := pow_pos hρ (H * m + r)
  have h5 := pow_pos hρ (H * K)
  simp only [Function.comp_apply]
  rw [e, pow_add ρ (H * m + r) (H * K), Nat.cast_add (H * m + r) (H * K), div_pow]
  clear e h2 h1 hto h
  generalize H * m + r = x at *
  generalize H * K = y at *
  field_simp

/-! ### Binomial coefficients against the power scale -/

/-- `C(m, d)` over `(m + 1) ^ d` tends to `1 / d!`, and `C(m, i)` over it tends to zero for `i <
d`. -/
theorem tendsto_choose_div_powScale (d : ℕ) :
    Tendsto (fun m : ℕ => (m.choose d : ℝ) / powScale d m) atTop (𝓝 ((d.factorial : ℝ)⁻¹)) ∧
      ∀ i < d, Tendsto (fun m : ℕ => (m.choose i : ℝ) / powScale d m) atTop (𝓝 0) := by
  have h1 : ∀ d : ℕ, Tendsto (fun m : ℕ => (m.choose d : ℝ) / powScale d m) atTop
      (𝓝 ((d.factorial : ℝ)⁻¹)) := fun d => by
    have hne : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ d / d.factorial ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with m hm
      positivity
    have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).1 (isEquivalent_choose d)
    have h2 := ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow d).mul_const ((d.factorial : ℝ)⁻¹)
    rw [one_pow, one_mul] at h2
    have h3 := h.mul h2
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp only [Pi.div_apply, powScale]
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    have : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
    rw [div_pow]
    field_simp
  refine ⟨h1 d, fun i hi => ?_⟩
  have h2 : Tendsto (fun m : ℕ => (((m : ℝ) + 1)⁻¹) ^ (d - i)) atTop (𝓝 0) := by
    have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.pow (d - i)
    rwa [zero_pow (by omega)] at h
  have h3 := (h1 i).mul h2
  rw [mul_zero] at h3
  refine h3.congr fun m => ?_
  have hp : ((m : ℝ) + 1) ≠ 0 := by positivity
  unfold powScale
  rw [inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_sub_cancel' hi.le]

section

variable {H j : ℕ}

/-- The power scale at `H m + t` over that at `m` tends to `H ^ j`, for `H ≥ 1`. -/
theorem tendsto_powScale_mul_add_div (j : ℕ) (hH : 0 < H) (t : ℕ) :
    Tendsto (fun m : ℕ => powScale j (H * m + t) / powScale j m) atTop (𝓝 ((H : ℝ) ^ j)) := by
  have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hH.ne'
  have h := (tendsto_powScale_div_residue j hH t).inv₀ (pow_ne_zero j (inv_ne_zero hH'))
  rw [← inv_pow, inv_inv] at h
  exact h.congr fun m => by rw [inv_div]

end

end Real

namespace Filter

/-- The progression `H m + r`, `H ≥ 1`, tends to infinity. -/
theorem tendsto_mul_add_const_atTop {H : ℕ} (hH : 0 < H) (r : ℕ) :
    Tendsto (fun m : ℕ => H * m + r) atTop atTop :=
  tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hH).trans (Nat.le_add_right _ _))
    tendsto_id

end Filter

namespace Real

/-- The binomial scale in `m` over the power scale at `H m + r` tends to `H ^ (-k) / k!`. -/
theorem tendsto_binomScale_div_powScale_residue (k : ℕ) {H : ℕ} (hH : 0 < H) (r : ℕ) :
    Tendsto (fun m : ℕ => binomScale k m / powScale k (H * m + r)) atTop
      (𝓝 (1 / (k.factorial : ℝ) * ((H : ℝ)⁻¹) ^ k)) := by
  have hg := tendsto_mul_add_const_atTop hH r
  have h1 := tendsto_binomScale_div_pow_residue k hH r
  have h2 := ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hg).pow k
  have h3 := h1.mul h2
  rw [one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hN : (0 : ℝ) < ((H * m + r : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.add_pos_left (Nat.mul_pos hH hm) r)
  simp only [Function.comp, powScale]
  rw [div_pow, div_mul_div_comm, mul_comm (binomScale k m), mul_div_mul_left _ _ (pow_pos hN k).ne']

/-- A binomial scale of lower order is negligible against the power scale at `H m + r`, `H ≥ 1`. -/
theorem tendsto_binomScale_div_powScale_zero {k j : ℕ} (hkj : k < j) {H : ℕ} (hH : 0 < H) (r : ℕ) :
    Tendsto (fun m : ℕ => binomScale k m / powScale j (H * m + r)) atTop (𝓝 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hkj
  have hg := tendsto_mul_add_const_atTop hH r
  have h1 := tendsto_binomScale_div_powScale_residue k hH r
  have h2 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hg).pow (d + 1)
  have h3 := h1.mul h2
  rw [zero_pow (Nat.succ_ne_zero d), mul_zero] at h3
  refine h3.congr fun m => ?_
  simp only [Function.comp, powScale]
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add, Nat.add_assoc]

/-- The power scale at `H m + r` over `(H m + r) ^ j` tends to one, for `H ≥ 1`. -/
theorem tendsto_powScale_div_pow_residue (j : ℕ) {H : ℕ} (hH : 0 < H) (r : ℕ) :
    Tendsto (fun m : ℕ => powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j) atTop (𝓝 1) := by
  have h := (((tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_mul_add_const_atTop hH r)).inv₀
    one_ne_zero).pow j
  rw [inv_one, one_pow] at h
  refine h.congr fun m => ?_
  simp only [Function.comp, powScale, inv_div, div_pow]

end Real
