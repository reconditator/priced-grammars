/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import PricedGrammars.Classical.Probability.GeneratingFunctionTail

/-!
# The tail of a nonnegative discrete random variable from its Laplace transform

Let `p` be a family of nonnegative reals of sum one, the probabilities of the values of a family `X`
of nonnegative reals over the same index set. If `(1 − Σ_i p_i e^{−t X_i}) / t ^ a → c` as `t ↓ 0`,
with `0 < a < 1`, then `x ^ a Σ_{X_i > x} p_i → c / Γ(1 − a)` as `x → ∞` along the reals. The
statement is reduced to the integer part of `X`, whose generating function at `e^{−t}` lies between
the Laplace transform and `e^t` times it.

## Main definitions

* `Tauberian.floorMass` — the probability that the integer part of `X` is `n`.

## Main results

* `Tauberian.tendsto_rpow_mul_tsum_tail_of_laplace` — the statement above.

## Modeling decisions

* The variable is given by its values and their probabilities over an index type of any size. No
  lattice hypothesis is made on the values.
* The limit `c` may be zero; the conclusion then says that the tail is of smaller order than
  `x ^ {−a}`.

## Scope

* The exponent `a` lies strictly between zero and one.
* No rate is given, and the converse, from the tail to the transform, is not stated.

## Tags

Tauberian theorem, Laplace transform, regular variation, tail
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace Tauberian

variable {ι : Type*} {p X : ι → ℝ}

/-- The probability `Σ_{⌊X_i⌋ = n} p_i` that the integer part of `X` is `n`. The integer part is
`⌊X i⌋₊`, which is `0` at a negative value, and a sum that does not converge is `0`. -/
def floorMass (p X : ι → ℝ) (n : ℕ) : ℝ := ∑' i : (fun i => ⌊X i⌋₊) ⁻¹' {n}, p i

/-- The probability of an integer part is nonnegative when every `p i` is. -/
theorem floorMass_nonneg (hp : ∀ i, 0 ≤ p i) (n : ℕ) : 0 ≤ floorMass p X n :=
  tsum_nonneg fun i => hp i

/-- A summable sum `Σ_i p_i f(⌊X_i⌋)` is the sum over `n` of `f(n)` times the probability of the
integer part `n`. -/
theorem hasSum_floorMass_mul {f : ℕ → ℝ} (h : Summable fun i => p i * f ⌊X i⌋₊) :
    HasSum (fun n => floorMass p X n * f n) (∑' i, p i * f ⌊X i⌋₊) := by
  refine (h.hasSum.tsum_fiberwise fun i => ⌊X i⌋₊).congr_fun fun n => ?_
  rw [floorMass, ← tsum_mul_right]
  exact tsum_congr fun i => by rw [show ⌊X i⌋₊ = n from i.2]

/-- The probabilities of the integer parts are summable when the `p i` are. -/
theorem summable_floorMass (hps : Summable p) : Summable (floorMass p X) := by
  have := hasSum_floorMass_mul (p := p) (X := X) (f := fun _ => 1) (by simpa using hps)
  simpa using this.summable

/-- The probabilities of the integer parts above `n` sum to the probability that `⌊X⌋ > n`, for
nonnegative summable `p`. -/
theorem tsum_floorMass_tail (hp : ∀ i, 0 ≤ p i) (hps : Summable p) (n : ℕ) :
    ∑' k, floorMass p X (k + (n + 1)) = ∑' i, if n < ⌊X i⌋₊ then p i else 0 := by
  have hs : Summable fun i => p i * (if n < ⌊X i⌋₊ then (1 : ℝ) else 0) :=
    hps.of_nonneg_of_le (fun i => by split_ifs <;> simp [hp i]) fun i => by
      split_ifs <;> simp [hp i]
  have h := hasSum_floorMass_mul (X := X) (f := fun m => if n < m then (1 : ℝ) else 0) hs
  have h1 := h.summable.sum_add_tsum_nat_add (n + 1)
  rw [Finset.sum_eq_zero fun m hm => by
    rw [if_neg (by have := Finset.mem_range.1 hm; omega), mul_zero], zero_add, h.tsum_eq] at h1
  refine Eq.trans (tsum_congr fun k => ?_) (h1.trans (tsum_congr fun i => ?_))
  · rw [if_pos (by omega), mul_one]
  · rw [mul_ite, mul_one, mul_zero]

/-- **The tail of a discrete law from its Laplace transform at zero.** For probabilities `p` of sum
one and nonnegative values `X`, if `(1 − Σ_i p_i e^{−t X_i}) / t ^ a → c` as `t ↓ 0`, with
`0 < a < 1`, then `x ^ a Σ_{X_i > x} p_i → c / Γ(1 − a)` as the real `x` tends to infinity. -/
theorem tendsto_rpow_mul_tsum_tail_of_laplace (hp : ∀ i, 0 ≤ p i) (hps : HasSum p 1)
    (hX : ∀ i, 0 ≤ X i) {a c : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (h : Tendsto (fun t : ℝ => (1 - ∑' i, p i * Real.exp (-(t * X i))) / t ^ a) (𝓝[>] 0)
      (𝓝 c)) :
    Tendsto (fun x : ℝ => x ^ a * ∑' i, if x < X i then p i else 0) atTop
      (𝓝 (c / Real.Gamma (1 - a))) := by
  have hle1 : ∀ {t : ℝ}, 0 ≤ t → ∀ i, p i * Real.exp (-(t * X i)) ≤ p i := fun ht i =>
    mul_le_of_le_one_right (hp i) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (hX i))))
  have hsX : ∀ {t : ℝ}, 0 ≤ t → Summable fun i => p i * Real.exp (-(t * X i)) := fun ht =>
    hps.summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (Real.exp_pos _).le) (hle1 ht)
  have hsF : ∀ {t : ℝ}, 0 ≤ t → Summable fun i => p i * Real.exp (-t) ^ ⌊X i⌋₊ := fun ht =>
    hps.summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (pow_nonneg (Real.exp_pos _).le _))
      fun i => mul_le_of_le_one_right (hp i)
        (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)))
  -- the generating function of the integer part at `e^{−t}`
  have hG : Tendsto (fun t : ℝ => (1 - ∑' i, p i * Real.exp (-t) ^ ⌊X i⌋₊) / t ^ a) (𝓝[>] 0)
      (𝓝 c) := by
    have he : Tendsto (fun t : ℝ => (Real.exp t - 1) / t ^ a) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
        have h2 := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
        simpa using h2
      have h3 : Tendsto (fun t : ℝ => t ^ (1 - a)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (1 - a) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h4 := h1.mul h3
      rw [mul_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [Real.rpow_sub ht0, Real.rpow_one]
      field_simp
    have hlow := h.sub he
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow h ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
      have h1 : ∑' i, p i * Real.exp (-t) ^ ⌊X i⌋₊ ≤
          Real.exp t * ∑' i, p i * Real.exp (-(t * X i)) := by
        rw [← tsum_mul_left]
        refine (hsF ht0.le).tsum_le_tsum (fun i => ?_) ((hsX ht0.le).mul_left _)
        rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp i)
        nlinarith [Nat.lt_floor_add_one (X i)]
      have h2 : ∑' i, p i * Real.exp (-(t * X i)) ≤ 1 := by
        rw [← hps.tsum_eq]
        exact (hsX ht0.le).tsum_le_tsum (hle1 ht0.le) hps.summable
      nlinarith [Real.add_one_le_exp t]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ 1) (Real.rpow_nonneg ht0.le _)
      refine (hsX ht0.le).tsum_le_tsum (fun i => ?_) (hsF ht0.le)
      rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hp i)
      nlinarith [Nat.floor_le (hX i)]
  -- the same along `s ↑ 1`
  have hlog : Tendsto (fun s : ℝ => -Real.log s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuousAt_log one_ne_zero).neg.tendsto
      simp only [Pi.neg_apply, Real.log_one, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact neg_pos.2 (Real.log_neg hx.1 hx.2)
  have hratio : Tendsto (fun s : ℝ => (-Real.log s / (1 - s)) ^ a) (𝓝[<] 1) (𝓝 1) := by
    have h3 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
      (nhdsWithin_mono (1 : ℝ) fun x (hx : x < 1) => hx.ne)
    have h5 : Tendsto (fun s : ℝ => -Real.log s / (1 - s)) (𝓝[<] 1) (𝓝 1) := by
      refine h4.congr fun x => ?_
      rw [slope_def_field, Real.log_one, sub_zero, ← neg_sub x 1, neg_div_neg_eq]
    have := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h5
    rwa [Real.one_rpow] at this
  have hs : Tendsto (fun s : ℝ => (1 - ∑' n, floorMass p X n * s ^ n) / (1 - s) ^ a) (𝓝[<] 1)
      (𝓝 c) := by
    have h6 := (hG.comp hlog).mul hratio
    rw [mul_one] at h6
    refine h6.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    have hl : 0 < -Real.log s := neg_pos.2 (Real.log_neg hs.1 hs.2)
    have he : Real.exp (-(-Real.log s)) = s := by rw [neg_neg, Real.exp_log hs.1]
    have hsum := hsF hl.le
    rw [he] at hsum
    have := (hasSum_floorMass_mul (X := X) (f := fun n => s ^ n) hsum).tsum_eq
    simp only [Function.comp_apply]
    rw [he, this, Real.div_rpow hl.le (by linarith [hs.2]),
      div_mul_div_cancel₀ (Real.rpow_pos_of_pos hl a).ne']
  have hT := tendsto_rpow_mul_tsum_tail (floorMass_nonneg hp) (summable_floorMass hps.summable) ha
    ha1 hs
  simp only [tsum_floorMass_tail hp hps.summable] at hT
  -- from the integers to the reals
  set T : ℕ → ℝ := fun n => ∑' i, if n < ⌊X i⌋₊ then p i else 0 with hTdef
  have hind : ∀ P : ι → Prop, [DecidablePred P] → Summable fun i => if P i then p i else 0 :=
    fun P _ => hps.summable.of_nonneg_of_le (fun i => by split_ifs <;> simp [hp i]) fun i => by
      split_ifs <;> simp [hp i]
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hr1 : Tendsto (fun x : ℝ => (x / ⌊x⌋₊) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
    have h2 := h1.inv₀ one_ne_zero
    simp only [inv_div, inv_one] at h2
    have := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h2
    rwa [Real.one_rpow] at this
  have hr2 : Tendsto (fun x : ℝ => (x / (⌊x⌋₊ - 1 : ℕ)) ^ a) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x - 1 / x) atTop (𝓝 (1 - 0)) :=
      tendsto_nat_floor_div_atTop.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h1
    have h2 := h1.inv₀ one_ne_zero
    rw [inv_one] at h2
    have := (Real.continuousAt_rpow_const 1 a (Or.inr ha.le)).tendsto.comp h2
    rw [Real.one_rpow] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff x |>.2 hx
    simp only [Function.comp_apply]
    rw [Nat.cast_sub this, Nat.cast_one, ← sub_div, inv_div]
  have hlow := hr1.mul (hT.comp hfl)
  have hup := hr2.mul (hT.comp ((tendsto_sub_atTop_nat 1).comp hfl))
  rw [one_mul] at hlow hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hn : 0 < (⌊x⌋₊ : ℝ) := Nat.cast_pos.2 (Nat.floor_pos.2 hx)
    simp only [Function.comp_apply]
    rw [Real.div_rpow hx0.le hn.le, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn a).ne']
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
    refine (hind _).tsum_le_tsum (fun i => ?_) (hind _)
    by_cases h1 : ⌊x⌋₊ < ⌊X i⌋₊
    · rw [if_pos h1, if_pos ((Nat.floor_lt hx0.le).1 (Nat.lt_of_lt_of_le h1 le_rfl) |>.trans_le
        (Nat.floor_le (hX i)))]
    · rw [if_neg h1]
      split_ifs <;> simp [hp i]
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : 0 < x := by linarith
    have hf2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hn : 0 < ((⌊x⌋₊ - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    simp only [Function.comp_apply]
    rw [Real.div_rpow hx0.le hn.le, ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn a).ne']
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
    refine (hind _).tsum_le_tsum (fun i => ?_) (hind _)
    by_cases h1 : x < X i
    · have := Nat.floor_le_floor h1.le
      rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      split_ifs <;> simp [hp i]

end Tauberian
