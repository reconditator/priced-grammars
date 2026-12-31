/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import PricedGrammars.Classical.NonnegKernel.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Combinatorics.CatalanTail

/-!
# The nearest-neighbour kernel on the integers: powers and local decay

Let `K` be the nonnegative kernel on `ℤ` with `K(x, x + 1) = u`, `K(x, x − 1) = v` and no other
entries (`u, v ≥ 0` finite). A path of `n` steps with `k` steps up and `j` steps down has weight
`u^k v^j`, and there are `C(n, k)` of them, so `K^n(x, x + k − j) = C(j + k, k) u^k v^j`, and
`K^n(x, y) = 0` when `y` is not of that form. The row sums are `(u + v)^n`. Every entry is a
vanishing fraction of the row sum: `K^n(x, y)/(u + v)^n → 0` for fixed `x`, `y` — the local
probabilities of a random walk on `ℤ` with steps `±1` tend to zero, whatever the drift: the entry
`K^n(x, y)` over `(u + v)^n` is at most `2·2^{|y−x|}·C(2m, m)/4^m` with `m = ⌈n/2⌉`
(`Nat.choose_mul_pow_mul_pow_le`).

## Main results

* `NonnegKernel.smul_apply_of_nearestNeighbour` — `(K • y)(x) = u·y(x + 1) + v·y(x − 1)`.
* `NonnegKernel.pow_smul_one_of_nearestNeighbour` — the row sums of `K^n` are `(u + v)^n`.
* `NonnegKernel.pow_apply_add_sub_of_nearestNeighbour` —
  `K^{j+k}(x, x + k − j) = C(j+k, k) u^k v^j`.
* `NonnegKernel.pow_apply_eq_zero_of_nearestNeighbour` — `K^n(x, y) = 0` when no `j + k = n` has
  `y = x + k − j`.
* `NonnegKernel.tendsto_pow_apply_div_pow_of_nearestNeighbour` — `K^n(x, y)/(u + v)^n → 0` for
  all `x`, `y` (division in `[0, ∞]`).
* `Nat.choose_mul_pow_mul_pow_le` — `C(j+k, k) u^k v^j ≤ 2·2^{|k−j|}·(C(2m, m)/4^m)·(u + v)^{j+k}`,
  `m = ⌈(j+k)/2⌉`, for `u, v ≥ 0`.

## Modeling decisions

* The kernel is given by its entries through one hypothesis `hK`, so that any kernel with these
  entries (a mean kernel, a transition kernel) is covered; values in `[0, ∞]`, with `u`, `v`
  finite.

## Scope

* Only steps `±1` with weights independent of the state; the decay is stated as a limit, with the
  explicit central-binomial bound on one binomial term (`Nat.choose_mul_pow_mul_pow_le`), not as the
  sharp `n^{−1/2}` asymptotic.

## Tags

nonnegative kernel, random walk, nearest neighbour, binomial, local limit, integers
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace NonnegKernel

variable {K : NonnegKernel ℤ} {u v : ℝ≥0}

/-- **One step of the nearest-neighbour kernel** with weight `u` up and `v` down:
`(K • y)(x) = u·y(x + 1) + v·y(x − 1)`. -/
theorem smul_apply_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (y : ℤ → ℝ≥0∞) (x : ℤ) :
    (K • y) x = u * y (x + 1) + v * y (x - 1) := by
  rw [smul_apply]
  simp_rw [hK, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add]
  congr 1
  · exact tsum_ite_eq (x + 1) (fun z => (u : ℝ≥0∞) * y z)
  · exact tsum_ite_eq (x - 1) (fun z => (v : ℝ≥0∞) * y z)

/-- **The row sums of the powers** of the nearest-neighbour kernel with weight `u` up and `v` down
are `(u + v)^n`. -/
theorem pow_smul_one_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (n : ℕ) (x : ℤ) :
    (K ^ n • fun _ => (1 : ℝ≥0∞)) x = ((u + v : ℝ≥0) : ℝ≥0∞) ^ n := by
  induction n generalizing x with
  | zero => simp [one_smul]
  | succ n ih =>
    rw [(pow_succ_smul K n _).2, smul_apply_of_nearestNeighbour hK, ih, ih, ← add_mul, pow_succ,
      mul_comm, ENNReal.coe_add]

/-- One step at the left of a power of the nearest-neighbour kernel with weight `u` up and `v` down:
`K^{n+1}(x, y) = u·K^n(x + 1, y) + v·K^n(x − 1, y)`. -/
theorem pow_succ_apply_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (n : ℕ) (x y : ℤ) :
    (K ^ (n + 1)) x y = u * (K ^ n) (x + 1) y + v * (K ^ n) (x - 1) y := by
  rw [pow_succ', mul_apply]
  simp_rw [hK, add_mul, ite_mul, zero_mul]
  rw [ENNReal.tsum_add]
  congr 1
  · exact tsum_ite_eq (x + 1) (fun z => (u : ℝ≥0∞) * (K ^ n) z y)
  · exact tsum_ite_eq (x - 1) (fun z => (v : ℝ≥0∞) * (K ^ n) z y)

/-- **Unreachable entries vanish**: if no `j + k = n` has `y = x + k − j`, then `K^n(x, y) = 0` for
the nearest-neighbour kernel. -/
theorem pow_apply_eq_zero_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (n : ℕ) (x y : ℤ) (hy : ∀ j k : ℕ, j + k = n → y ≠ x + k - j) :
    (K ^ n) x y = 0 := by
  induction n generalizing x with
  | zero =>
    have h := hy 0 0 rfl
    simp only [Nat.cast_zero, add_zero, sub_zero] at h
    rw [pow_zero, one_apply, if_neg (Ne.symm h)]
  | succ n ih =>
    rw [pow_succ_apply_of_nearestNeighbour hK]
    rw [ih (x + 1) fun j k hjk h => hy j (k + 1) (by omega) (by rw [h]; push_cast; ring),
      ih (x - 1) fun j k hjk h => hy (j + 1) k (by omega) (by rw [h]; push_cast; ring),
      mul_zero, mul_zero, add_zero]

/-- The powers of the nearest-neighbour kernel with weight `u` up and `v` down:
`K^n(x, x + k − j) = C(n, k)·u^k·v^j` where `j + k = n`. -/
theorem pow_apply_add_sub_of_nearestNeighbour_aux
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (n : ℕ) :
    ∀ j k : ℕ, ∀ x : ℤ, j + k = n →
      (K ^ n) x (x + k - j) = (n.choose k : ℝ≥0∞) * (u : ℝ≥0∞) ^ k * (v : ℝ≥0∞) ^ j := by
  induction n with
  | zero =>
    intro j k x h
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := by omega
    simp
  | succ n ih =>
    intro j k x h
    rw [pow_succ_apply_of_nearestNeighbour hK]
    rcases k with _ | k
    · obtain rfl : j = n + 1 := by omega
      rw [pow_apply_eq_zero_of_nearestNeighbour hK n (x + 1) _ fun j' k' hjk h' => by omega,
        mul_zero, zero_add]
      have h2 := ih n 0 (x - 1) (by omega)
      rw [show x - 1 + ((0 : ℕ) : ℤ) - (n : ℤ) = x + ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) by
        push_cast; ring] at h2
      rw [h2]
      simp [pow_succ, mul_comm]
    rcases j with _ | j
    · obtain rfl : k = n := by omega
      rw [pow_apply_eq_zero_of_nearestNeighbour hK k (x - 1) _ fun j' k' hjk h' => by omega,
        mul_zero, add_zero]
      have h1 := ih 0 k (x + 1) (by omega)
      rw [show x + 1 + (k : ℤ) - ((0 : ℕ) : ℤ) = x + ((k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) by
        push_cast; ring] at h1
      rw [h1]
      simp [pow_succ, mul_comm]
    · have h1 := ih (j + 1) k (x + 1) (by omega)
      have h2 := ih j (k + 1) (x - 1) (by omega)
      rw [show x + 1 + (k : ℤ) - ((j + 1 : ℕ) : ℤ) = x + ((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by
        push_cast; ring] at h1
      rw [show x - 1 + ((k + 1 : ℕ) : ℤ) - (j : ℤ) = x + ((k + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) by
        push_cast; ring] at h2
      rw [h1, h2, Nat.choose_succ_succ', Nat.cast_add]
      ring

/-- **The powers of the nearest-neighbour kernel** with weight `u` up and `v` down: with `k` steps
up and `j` down, `K^{j+k}(x, x + k − j) = C(j + k, k)·u^k·v^j`. -/
theorem pow_apply_add_sub_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (j k : ℕ) (x : ℤ) :
    (K ^ (j + k)) x (x + k - j) =
      ((j + k).choose k : ℝ≥0∞) * (u : ℝ≥0∞) ^ k * (v : ℝ≥0∞) ^ j :=
  pow_apply_add_sub_of_nearestNeighbour_aux hK (j + k) j k x rfl

end NonnegKernel

namespace Nat

/-- `s^a t^{a+e} ≤ ((s+t)²/4)^a (s+t)^e` for `s, t ≥ 0`. -/
theorem pow_mul_pow_add_le (a e : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ a * t ^ (a + e) ≤ ((s + t) ^ 2 / 4) ^ a * (s + t) ^ e := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  gcongr
  · nlinarith [sq_nonneg (s - t)]
  · linarith

/-- **A binomial term against the central binomial coefficient**: for `u, v ≥ 0`,
`C(j+k, k) u^k v^j ≤ 2·2^{|k−j|}·(C(2m, m)/4^m)·(u + v)^{j+k}` with `m = ⌈(j+k)/2⌉`. -/
theorem choose_mul_pow_mul_pow_le (j k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((j + k).choose k : ℝ) * u ^ k * v ^ j ≤
      2 * 2 ^ ((k : ℤ) - j).natAbs *
        (((j + k + 1) / 2).centralBinom / 4 ^ ((j + k + 1) / 2) : ℝ) * (u + v) ^ (j + k) := by
  set m := (j + k + 1) / 2 with hm
  have hC : ((j + k).choose k : ℝ) ≤ m.centralBinom := by
    have h1 : (j + k).choose k ≤ (2 * m).choose k := Nat.choose_le_choose k (by omega)
    have h2 : (2 * m).choose k ≤ (2 * m).choose (2 * m / 2) := Nat.choose_le_middle k (2 * m)
    rw [show 2 * m / 2 = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h2
    exact_mod_cast h1.trans h2
  obtain ⟨a, e, hcase⟩ : ∃ a e : ℕ, (k = a ∧ j = a + e) ∨ (k = a + e ∧ j = a) := by
    rcases le_total k j with h | h
    · exact ⟨k, j - k, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨j, k - j, Or.inr ⟨by omega, rfl⟩⟩
  have hpow : u ^ k * v ^ j ≤ ((u + v) ^ 2 / 4) ^ a * (u + v) ^ e := by
    rcases hcase with ⟨hk, hj⟩ | ⟨hk, hj⟩ <;> rw [hk, hj]
    · exact pow_mul_pow_add_le a e hu hv
    · rw [mul_comm, add_comm u v]
      exact pow_mul_pow_add_le a e hv hu
  have hn : j + k = 2 * a + e := by rcases hcase with ⟨hk, hj⟩ | ⟨hk, hj⟩ <;> omega
  have he : ((k : ℤ) - j).natAbs = e := by
    rcases hcase with ⟨hk, hj⟩ | ⟨hk, hj⟩ <;> subst hk hj <;> push_cast <;> omega
  rw [he]
  have huv : 0 ≤ u + v := add_nonneg hu hv
  have hcb : (0 : ℝ) ≤ m.centralBinom := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ^ m ≤ 2 * 2 ^ e * 4 ^ a := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    calc (2 : ℝ) ^ (2 * m) ≤ 2 ^ (2 * a + e + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 * 2 ^ e * 2 ^ (2 * a) := by ring
  calc ((j + k).choose k : ℝ) * u ^ k * v ^ j = ((j + k).choose k : ℝ) * (u ^ k * v ^ j) := by
        ring
    _ ≤ m.centralBinom * (((u + v) ^ 2 / 4) ^ a * (u + v) ^ e) := by
        gcongr
    _ = m.centralBinom * (u + v) ^ (j + k) / 4 ^ a := by
        rw [hn, div_pow, ← pow_mul, pow_add]
        ring
    _ ≤ 2 * 2 ^ e * (m.centralBinom / 4 ^ m) * (u + v) ^ (j + k) := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : 0 ≤ (m.centralBinom : ℝ) * (u + v) ^ (j + k) / 4 ^ m := by positivity
        calc (m.centralBinom : ℝ) * (u + v) ^ (j + k) =
            (m.centralBinom * (u + v) ^ (j + k) / 4 ^ m) * 4 ^ m := by
              field_simp
          _ ≤ (m.centralBinom * (u + v) ^ (j + k) / 4 ^ m) * (2 * 2 ^ e * 4 ^ a) := by gcongr
          _ = _ := by ring

end Nat

namespace NonnegKernel

variable {K : NonnegKernel ℤ} {u v : ℝ≥0}

/-- **Local decay of the nearest-neighbour kernel**: every entry is a vanishing fraction of the row
sum, `K^n(x, y)/(u + v)^n → 0`, for all finite weights, `u` up and `v` down. -/
theorem tendsto_pow_apply_div_pow_of_nearestNeighbour
    (hK : ∀ x z, K x z = (if z = x + 1 then (u : ℝ≥0∞) else 0) + if z = x - 1 then (v : ℝ≥0∞)
      else 0) (x y : ℤ) :
    Tendsto (fun n => (K ^ n) x y / ((u + v : ℝ≥0) : ℝ≥0∞) ^ n) atTop (𝓝 0) := by
  set e := (y - x).natAbs with he
  set B : ℕ → ℝ := fun n =>
    2 * 2 ^ e * (((n + 1) / 2).centralBinom / 4 ^ ((n + 1) / 2) : ℝ) with hB
  have hBt : Tendsto B atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ => (n + 1) / 2) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩
    have := (Nat.tendsto_centralBinom_div_four_pow.comp hm).const_mul (2 * 2 ^ e)
    rw [mul_zero] at this
    exact this
  have hBt' : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal hBt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBt' (fun _ => zero_le)
    fun n => ?_
  by_cases h : ∃ j k : ℕ, j + k = n ∧ y = x + k - j
  · obtain ⟨j, k, rfl, rfl⟩ := h
    rw [pow_apply_add_sub_of_nearestNeighbour hK]
    refine ENNReal.div_le_of_le_mul ?_
    have hek : e = ((k : ℤ) - j).natAbs := by rw [he]; congr 1; ring
    have hle := Nat.choose_mul_pow_mul_pow_le j k u.2 v.2
    rw [← hek] at hle
    calc ((j + k).choose k : ℝ≥0∞) * (u : ℝ≥0∞) ^ k * (v : ℝ≥0∞) ^ j
        = ENNReal.ofReal (((j + k).choose k : ℝ) * (u : ℝ) ^ k * (v : ℝ) ^ j) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ← NNReal.coe_pow, ← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ENNReal.coe_pow, ENNReal.coe_pow]
      _ ≤ ENNReal.ofReal (B (j + k) * ((u : ℝ) + v) ^ (j + k)) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (B (j + k)) * ((u + v : ℝ≥0) : ℝ≥0∞) ^ (j + k) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ← NNReal.coe_add, ENNReal.ofReal_coe_nnreal]
  · push Not at h
    rw [pow_apply_eq_zero_of_nearestNeighbour hK n x y fun j k hjk => h j k hjk,
      ENNReal.zero_div]
    exact zero_le

end NonnegKernel
