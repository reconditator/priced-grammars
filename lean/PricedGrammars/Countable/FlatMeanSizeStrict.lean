/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FlatLaw
import PricedGrammars.Classical.Combinatorics.BoltzmannMeanMonotone

/-!
# The mean size of the flat law increases strictly

The flat law at `x` gives a finite derivation of `n` nodes a weight proportional to `x^n`. Its mean
size increases with `x`; here it is shown to increase strictly where the counting series is finite
at the larger value and the rule has derivations of two different sizes.

## Main results

* `Boltzmann.tsum_size_mul_pow_div_lt` — the mean of a size under the weights `x^size` increases
  strictly from `x` to `y`, for `0 < x < y < ∞` with a finite total weight at `y` and two indices of
  different sizes.
* `Boltzmann.tsum_size_mul_pow_ne_top` — it is finite below every point where the total weight is
  finite.
* `CountableSkeleton.flatMeanSize_lt_of_lt` — the mean size of the flat law increases strictly in
  `x > 0`, up to a point where the counting series of the rule is finite, at a rule with two
  derivations of different sizes.

## Modeling decisions

* Sizes are natural numbers over any index type; sums are in `[0, ∞]`. The counting series and the
  mean size are `CountableSkeleton.countingSeries` and `CountableSkeleton.flatMeanSize`.

## Scope

* The mean at the larger value may be infinite; the total weight there may not.

## Tags

flat law, counting series, mean size, strict monotonicity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Boltzmann

/-- **The exchange inequality is strict at two different sizes** `A ≠ B`, for `0 < x < y < ∞`. -/
theorem size_mul_pow_add_lt {x y : ℝ≥0∞} (hxy : x < y) (hx : x ≠ 0) (hy : y ≠ ⊤) {A B : ℕ}
    (hAB : A ≠ B) :
    (A : ℝ≥0∞) * x ^ A * y ^ B + B * x ^ B * y ^ A < A * y ^ A * x ^ B + B * y ^ B * x ^ A := by
  wlog h : A < B generalizing A B
  · have := this hAB.symm (by omega)
    calc (A : ℝ≥0∞) * x ^ A * y ^ B + B * x ^ B * y ^ A
        = B * x ^ B * y ^ A + A * x ^ A * y ^ B := add_comm _ _
      _ < B * y ^ B * x ^ A + A * y ^ A * x ^ B := this
      _ = _ := add_comm _ _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hd0 : d ≠ 0 := by omega
  have hxt : x ≠ ⊤ := ne_top_of_lt hxy
  have hy0 : y ≠ 0 := (pos_iff_ne_zero.2 hx |>.trans hxy).ne'
  have hd : x ^ d < y ^ d := ENNReal.pow_lt_pow_left hd0 hxy
  have e1 : (A : ℝ≥0∞) * x ^ A * y ^ (A + d) + ((A + d : ℕ) : ℝ≥0∞) * x ^ (A + d) * y ^ A
      = (A * (x * y) ^ A * y ^ d + A * (x * y) ^ A * x ^ d) + d * (x * y) ^ A * x ^ d := by
    push_cast; rw [mul_pow, pow_add, pow_add]; ring
  have e2 : (A : ℝ≥0∞) * y ^ A * x ^ (A + d) + ((A + d : ℕ) : ℝ≥0∞) * y ^ (A + d) * x ^ A
      = (A * (x * y) ^ A * y ^ d + A * (x * y) ^ A * x ^ d) + d * (x * y) ^ A * y ^ d := by
    push_cast; rw [mul_pow, pow_add, pow_add]; ring
  rw [e1, e2]
  have hpt : (x * y) ^ A ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.mul_ne_top hxt hy)
  refine ENNReal.add_lt_add_left ?_ ?_
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      hpt) (ENNReal.pow_ne_top hy), ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) hpt) (ENNReal.pow_ne_top hxt)⟩
  · refine (ENNReal.mul_lt_mul_iff_right ?_ ?_).2 hd
    · exact mul_ne_zero (Nat.cast_ne_zero.2 hd0) (pow_ne_zero _ (mul_ne_zero hx hy0))
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hpt

/-- **The size sum is finite below a point of finite total weight**: `Σ a_i x^{a_i} < ∞` for
`x < y` when `Σ y^{a_i} < ∞`. -/
theorem tsum_size_mul_pow_ne_top {ι : Type*} (a : ι → ℕ) {x y : ℝ≥0∞} (hxy : x < y)
    (htop : ∑' i, y ^ a i ≠ ⊤) : ∑' i, (a i : ℝ≥0∞) * x ^ a i ≠ ⊤ := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · have ha : ∀ i, a i = 0 := fun i => by
      by_contra hi
      exact ENNReal.ne_top_of_tsum_ne_top htop i (ENNReal.top_pow hi)
    simp [ha]
  have hy0 : y ≠ 0 := (zero_le.trans_lt hxy).ne'
  set r := x / y with hr
  have hr1 : r < 1 := (ENNReal.div_lt_iff (Or.inl hy0) (Or.inl hy)).2 (by rwa [one_mul])
  have hxr : x = r * y := (ENNReal.div_mul_cancel hy0 hy).symm
  have hsum : ∑' n : ℕ, r ^ n ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr1).ne'
  have hb : ∀ n : ℕ, (n : ℝ≥0∞) * r ^ n ≤ ∑' n : ℕ, r ^ n := fun n => by
    calc (n : ℝ≥0∞) * r ^ n = ∑ _k ∈ Finset.range n, r ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range n, r ^ k := Finset.sum_le_sum fun k hk =>
          pow_le_pow_right_of_le_one' hr1.le (Finset.mem_range.1 hk).le
      _ ≤ _ := ENNReal.sum_le_tsum _
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum htop) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  calc (a i : ℝ≥0∞) * x ^ a i = (a i * r ^ a i) * y ^ a i := by rw [hxr, mul_pow, mul_assoc]
    _ ≤ _ := by gcongr; exact hb _

/-- **The mean size increases strictly**: for `0 < x < y < ∞` with `Σ y^{a_i}` finite and two
indices of different sizes, the mean of `a` under the weights `x^{a_i}` is below its mean under
`y^{a_i}`. -/
theorem tsum_size_mul_pow_div_lt {ι : Type*} (a : ι → ℕ) {x y : ℝ≥0∞} (hxy : x < y)
    (hx : x ≠ 0) (hy : y ≠ ⊤) (htop : ∑' i, y ^ a i ≠ ⊤) {i j : ι} (hij : a i ≠ a j) :
    (∑' i, (a i : ℝ≥0∞) * x ^ a i) / ∑' i, x ^ a i <
      (∑' i, (a i : ℝ≥0∞) * y ^ a i) / ∑' i, y ^ a i := by
  have hy0 : y ≠ 0 := (zero_le.trans_lt hxy).ne'
  have hNx := tsum_size_mul_pow_ne_top a hxy htop
  have hCx : ∑' i, x ^ a i ≠ ⊤ := ne_top_of_le_ne_top htop
    (ENNReal.tsum_le_tsum fun i => pow_le_pow_left' hxy.le _)
  have hCx0 : ∑' i, x ^ a i ≠ 0 := fun h => pow_ne_zero _ hx (ENNReal.tsum_eq_zero.1 h i)
  have hCy0 : ∑' i, y ^ a i ≠ 0 := fun h => pow_ne_zero _ hy0 (ENNReal.tsum_eq_zero.1 h i)
  rw [ENNReal.div_lt_iff (Or.inl hCx0) (Or.inl hCx), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl hCy0) (Or.inl htop)]
  have key : ∀ u v : ℝ≥0∞, (∑' i, (a i : ℝ≥0∞) * u ^ a i) * ∑' i, v ^ a i =
      ∑' p : ι × ι, (a p.1 * u ^ a p.1 * v ^ a p.2) := fun u v => by
    rw [← ENNReal.tsum_mul_right, ENNReal.tsum_prod']
    exact tsum_congr fun i => by rw [← ENNReal.tsum_mul_left]
  have keys : ∀ u v : ℝ≥0∞, (∑' i, (a i : ℝ≥0∞) * u ^ a i) * ∑' i, v ^ a i =
      ∑' p : ι × ι, (a p.2 * u ^ a p.2 * v ^ a p.1) := fun u v => by
    rw [key, ← (Equiv.prodComm ι ι).tsum_eq]; rfl
  have h2 : 2 * ((∑' i, (a i : ℝ≥0∞) * x ^ a i) * ∑' i, y ^ a i) <
      2 * ((∑' i, (a i : ℝ≥0∞) * y ^ a i) * ∑' i, x ^ a i) := by
    rw [two_mul, two_mul]
    nth_rewrite 2 [keys]
    nth_rewrite 3 [keys]
    rw [key, key, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_lt_tsum (i := (i, j)) ?_ (fun p => ?_) ?_
    · rw [ENNReal.tsum_add, ← key, ← keys]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hNx htop, ENNReal.mul_ne_top hNx htop⟩
    · exact size_mul_pow_add_le hxy.le _ _
    · exact size_mul_pow_add_lt hxy hx hy hij
  exact lt_of_mul_lt_mul_left' h2

end Boltzmann

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The mean size of the flat law increases strictly** in `x > 0`, up to a point where the
counting series of the rule is finite, when the rule has two derivations of different sizes. -/
theorem flatMeanSize_lt_of_lt {x y : ℝ≥0∞} (hxy : x < y) (hx : x ≠ 0) {R : V}
    (htop : G.countingSeries y R ≠ ⊤) {τ τ' : G.Derivation R}
    (hne : τ.nodeCount ≠ τ'.nodeCount) : G.flatMeanSize x R < G.flatMeanSize y R := by
  rw [countingSeries_eq_tsum] at htop
  have hy : y ≠ ⊤ := by
    rintro rfl
    refine htop (top_unique ?_)
    refine le_trans ?_ (ENNReal.le_tsum τ)
    rw [ENNReal.top_pow (Nat.one_le_iff_ne_zero.1 τ.one_le_nodeCount)]
  rw [flatMeanSize_eq, flatMeanSize_eq]
  exact Boltzmann.tsum_size_mul_pow_div_lt (fun τ : G.Derivation R => τ.nodeCount) hxy hx hy htop
    hne

end CountableSkeleton

end PricedGrammars
