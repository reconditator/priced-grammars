/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.PolynomialScale
public import PricedGrammars.Classical.PolynomialSystem.Basic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits of a linear recursion with increments

A sequence of row vectors `Z n = z M ^ n + Σ_{k < n} δ k M ^ (n - 1 - k)` is normalised by a scale
`s n` times `ρ ^ n`. This module passes to the limit term by term, by dominated convergence for the
series of increments, from the limits of the normalised powers of `M`. It also treats the pairing of
`Z n` with vectors that `M` carries one step down, and the order of `x B ^ m` for a vector `x`
killed by a power of `B - 1`.

## Main results

* `tendsto_linearRecursion_div` — the limit of the normalised vectors along a filter.
* `abs_linearRecursion_div_le` — the uniform bound that goes with it.
* `sum_linearRecursion_eq` — the pairing with `Γ n` is the start plus a partial sum of increments.
* `tendsto_sum_linearRecursion` — these pairings converge for a set of indices closed under `M`,
  bounded `Γ` and summable increments.
* `tendsto_vecMul_pow_div_powScale` — the leading order of `x B ^ m` when `x (B - 1) ^ (d + 1) = 0`.

## Modeling decisions

* The increments `δ` are arbitrary vectors; the recursion is stated through its solved form.
* Vectors act on matrices from the left.

## Scope

* Finite index set and deterministic vectors.

## Tags

linear recursion, dominated convergence, matrix powers
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The normalised vector `Z n S / (s n ρ ^ n)` split into the term of the start and one term for
each increment. Here `ρ > 0` and `Z n = z M ^ n + Σ_{k<n} δ k M ^ (n − 1 − k)`. -/
theorem linearRecursion_div_eq {M : Matrix V V ℝ} {ρ : ℝ} (hρ : 0 < ρ) {z : V → ℝ} {δ : ℕ → V → ℝ}
    {Zr : ℕ → V → ℝ}
    (hZ : ∀ n, Zr n = z ᵥ* M ^ n + ∑ k ∈ Finset.range n, δ k ᵥ* M ^ (n - 1 - k))
    (s : ℕ → ℝ) (n : ℕ) (S : V) :
    Zr n S / (s n * ρ ^ n) = ∑ R, z R * ((M ^ n) R S / (s n * ρ ^ n)) +
      ∑ k ∈ Finset.range n, ∑ R, δ k R / ρ ^ (k + 1) *
        ((M ^ (n - (k + 1))) R S / (s n * ρ ^ (n - (k + 1)))) := by
  rw [hZ n]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun R _ => by ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Finset.mem_range.1 hk
    refine Finset.sum_congr rfl fun R _ => ?_
    have e1 : n - 1 - k = n - (k + 1) := by omega
    have e2 : ρ ^ n = ρ ^ (k + 1) * ρ ^ (n - (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    have h1 := pow_pos hρ (k + 1)
    have h2 := pow_pos hρ (n - (k + 1))
    rw [e1, e2]
    by_cases hs : s n = 0
    · simp [hs]
    · field_simp

/-- **The limit of a linear recursion with increments**: if `z` and `δ` vanish outside `U`, the
increments are summable against `ρ ^ -(k+1)`, the powers of `M` from `U` are bounded by
`K s n ρ ^ i` for `i ≤ n` and the normalised powers converge along `l` to `Λ i`, then the normalised
vectors converge to the pairing of `z` with `Λ 0` plus the series of the increments with `Λ (k+1)`.
Here `ρ > 0`, `Z n = z M ^ n + Σ_{k<n} δ k M ^ (n − 1 − k)`, every `s n` is positive, `K ≥ 0` and
`l ≤ atTop`.
-/
theorem tendsto_linearRecursion_div {M : Matrix V V ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set V}
    {z : V → ℝ} {δ : ℕ → V → ℝ} {Zr : ℕ → V → ℝ}
    (hZ : ∀ n, Zr n = z ᵥ* M ^ n + ∑ k ∈ Finset.range n, δ k ᵥ* M ^ (n - 1 - k))
    (hzU : ∀ R, R ∉ U → z R = 0) (hδU : ∀ k R, R ∉ U → δ k R = 0)
    (hsum : ∀ R, Summable fun k => |δ k R| / ρ ^ (k + 1))
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i)
    {l : Filter ℕ} (hl : l ≤ atTop) (Λ : ℕ → V → V → ℝ)
    (hlim : ∀ i, ∀ R ∈ U, ∀ S,
      Tendsto (fun n => (M ^ (n - i)) R S / (s n * ρ ^ (n - i))) l (𝓝 (Λ i R S)))
    (S : V) :
    Tendsto (fun n => Zr n S / (s n * ρ ^ n)) l
      (𝓝 (∑ R, z R * Λ 0 R S + ∑' k, ∑ R, δ k R / ρ ^ (k + 1) * Λ (k + 1) R S)) := by
  have hρn : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ n
  have h1 : Tendsto (fun n => ∑ R, z R * ((M ^ n) R S / (s n * ρ ^ n))) l
      (𝓝 (∑ R, z R * Λ 0 R S)) := by
    refine tendsto_finsetSum _ fun R _ => ?_
    by_cases hR : R ∈ U
    · have := (hlim 0 R hR S).const_mul (z R)
      simpa using this
    · simp only [hzU R hR, zero_mul]
      exact tendsto_const_nhds
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℝ, ∀ n k, f n k = if k < n then
      ∑ R, δ k R / ρ ^ (k + 1) * ((M ^ (n - (k + 1))) R S / (s n * ρ ^ (n - (k + 1)))) else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have h2 : Tendsto (fun n => ∑' k, f n k) l
      (𝓝 (∑' k, ∑ R, δ k R / ρ ^ (k + 1) * Λ (k + 1) R S)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun k => ∑ R, |δ k R| / ρ ^ (k + 1) * K) ?_ ?_ ?_
    · exact summable_sum fun R _ => (hsum R).mul_right K
    · intro k
      have hev : ∀ᶠ n in l, k < n := hl (eventually_gt_atTop k)
      have : Tendsto (fun n => ∑ R, δ k R / ρ ^ (k + 1) *
          ((M ^ (n - (k + 1))) R S / (s n * ρ ^ (n - (k + 1))))) l
          (𝓝 (∑ R, δ k R / ρ ^ (k + 1) * Λ (k + 1) R S)) := by
        refine tendsto_finsetSum _ fun R _ => ?_
        by_cases hR : R ∈ U
        · exact (hlim (k + 1) R hR S).const_mul _
        · simp only [hδU k R hR, zero_div, zero_mul]
          exact tendsto_const_nhds
      refine this.congr' ?_
      filter_upwards [hev] with n hn
      rw [hf, if_pos hn]
    · refine Eventually.of_forall fun n k => ?_
      rw [hf]
      split_ifs with hkn
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
        by_cases hR : R ∈ U
        · rw [abs_mul, abs_div, abs_of_pos (hρn (k + 1))]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (hρn _).le)
          rw [abs_div, abs_of_pos (mul_pos (hs n) (hρn _)), div_le_iff₀ (mul_pos (hs n) (hρn _))]
          have := hbound R hR S (n - (k + 1)) n (Nat.sub_le _ _)
          linarith
        · simp [hδU k R hR]
      · rw [norm_zero]
        exact Finset.sum_nonneg fun R _ =>
          mul_nonneg (div_nonneg (abs_nonneg _) (hρn _).le) hK
  have h3 := h1.add h2
  refine h3.congr fun n => ?_
  rw [linearRecursion_div_eq hρ hZ s n S]
  congr 1
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
    rw [hf, if_neg (by simpa using hk)])]
  exact Finset.sum_congr rfl fun k hk => by rw [hf, if_pos (Finset.mem_range.1 hk)]

/-- The normalised vectors are bounded by `K` times the total size of the start and of the
discounted increments. Here `ρ > 0`, `Z n = z M ^ n + Σ_{k<n} δ k M ^ (n − 1 − k)`, `z` and `δ`
vanish outside `U`, the series `Σ_k |δ k R| / ρ ^ (k+1)` converges at every `R`, every `s n` is
positive, `K ≥ 0`, and `|(M ^ i) R S| ≤ K s n ρ ^ i` for `R ∈ U` and `i ≤ n`. -/
theorem abs_linearRecursion_div_le {M : Matrix V V ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set V}
    {z : V → ℝ} {δ : ℕ → V → ℝ} {Zr : ℕ → V → ℝ}
    (hZ : ∀ n, Zr n = z ᵥ* M ^ n + ∑ k ∈ Finset.range n, δ k ᵥ* M ^ (n - 1 - k))
    (hzU : ∀ R, R ∉ U → z R = 0) (hδU : ∀ k R, R ∉ U → δ k R = 0)
    (hsum : ∀ R, Summable fun k => |δ k R| / ρ ^ (k + 1))
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i) (n : ℕ) (S : V) :
    |Zr n S / (s n * ρ ^ n)| ≤ K * (∑ R, |z R| + ∑ R, ∑' k, |δ k R| / ρ ^ (k + 1)) := by
  have hρn : ∀ n : ℕ, 0 < ρ ^ n := fun n => pow_pos hρ n
  have hent : ∀ R ∈ U, ∀ i, i ≤ n → |(M ^ i) R S / (s n * ρ ^ i)| ≤ K := fun R hR i hi => by
    rw [abs_div, abs_of_pos (mul_pos (hs n) (hρn _)), div_le_iff₀ (mul_pos (hs n) (hρn _))]
    have := hbound R hR S i n hi
    linarith
  rw [linearRecursion_div_eq hρ hZ s n S, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
    by_cases hR : R ∈ U
    · rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hent R hR n le_rfl) (abs_nonneg _)
    · simp [hzU R hR]
  · rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range n, |∑ R, δ k R / ρ ^ (k + 1) *
          ((M ^ (n - (k + 1))) R S / (s n * ρ ^ (n - (k + 1))))|
        ≤ ∑ k ∈ Finset.range n, ∑ R, K * (|δ k R| / ρ ^ (k + 1)) :=
          Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => by
              by_cases hR : R ∈ U
              · rw [abs_mul, abs_div, abs_of_pos (hρn (k + 1)), mul_comm]
                exact mul_le_mul_of_nonneg_right (hent R hR _ (Nat.sub_le _ _))
                  (div_nonneg (abs_nonneg _) (hρn _).le)
              · simp [hδU k R hR])
      _ = ∑ R, K * ∑ k ∈ Finset.range n, |δ k R| / ρ ^ (k + 1) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun R _ => by rw [Finset.mul_sum]
      _ ≤ ∑ R, K * ∑' k, |δ k R| / ρ ^ (k + 1) :=
          Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
            ((hsum R).sum_le_tsum _ fun k _ => div_nonneg (abs_nonneg _) (hρn _).le) hK

omit [DecidableEq V] in
/-- **The pairing with `Γ n` is a partial sum**: if the vectors vanish outside `U` and `M` carries
`Γ (i + 1)` to `ρ Γ i` on `U`, the sum `Σ_R Z n R Γ n R / ρ ^ n` is the start plus the sum of the
increments of the first `n` steps. Here `ρ > 0`. -/
theorem sum_linearRecursion_eq {M : Matrix V V ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set V}
    {Zr : ℕ → V → ℝ} (hZU : ∀ n R, R ∉ U → Zr n R = 0) {Γ : ℕ → V → ℝ}
    (hΓ : ∀ i, ∀ R ∈ U, ∑ T, M R T * Γ (i + 1) T = ρ * Γ i R) (n : ℕ) :
    ∑ R, Zr n R * Γ n R / ρ ^ n = ∑ R, Zr 0 R * Γ 0 R +
      ∑ k ∈ Finset.range n, ∑ R, (Zr (k + 1) - Zr k ᵥ* M) R / ρ ^ (k + 1) * Γ (k + 1) R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have key : ∑ R, (Zr n ᵥ* M) R * Γ (n + 1) R = ρ * ∑ T, Zr n T * Γ n T := by
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T ∈ U
      · simp only [mul_assoc]
        rw [← Finset.mul_sum, hΓ n T hT]
        ring
      · simp [hZU n T hT]
    have e1 : ∀ R, Zr (n + 1) R * Γ (n + 1) R / ρ ^ (n + 1) =
        (Zr n ᵥ* M) R * Γ (n + 1) R / ρ ^ (n + 1) +
          (Zr (n + 1) - Zr n ᵥ* M) R / ρ ^ (n + 1) * Γ (n + 1) R := fun R => by
      simp only [Pi.sub_apply]
      ring
    rw [Finset.sum_congr rfl fun R _ => e1 R, Finset.sum_add_distrib, ← Finset.sum_div, key,
      ← Finset.sum_div, pow_succ]
    congr 1
    have := (pow_pos hρ n).ne'
    field_simp

omit [DecidableEq V] in
/-- **The pairings converge**: for a set `U` closed under `M`, vectors vanishing outside `U`,
summable discounted increments and bounded `Γ` carried down by `M`, the sum
`Σ_R Z n R Γ n R / ρ ^ n` tends to the start plus the series of the increments. Here `ρ > 0`. -/
theorem tendsto_sum_linearRecursion {M : Matrix V V ℝ} {ρ : ℝ} (hρ : 0 < ρ) {U : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0)
    {Zr : ℕ → V → ℝ} (hZU : ∀ n R, R ∉ U → Zr n R = 0)
    (hsum : ∀ R, Summable fun k => |(Zr (k + 1) - Zr k ᵥ* M) R| / ρ ^ (k + 1))
    {Γ : ℕ → V → ℝ} (hΓ : ∀ i, ∀ R ∈ U, ∑ T, M R T * Γ (i + 1) T = ρ * Γ i R) {B : ℝ}
    (hB : ∀ i, ∀ R ∈ U, |Γ i R| ≤ B) :
    Tendsto (fun n => ∑ R, Zr n R * Γ n R / ρ ^ n) atTop
      (𝓝 (∑ R, Zr 0 R * Γ 0 R +
        ∑' k, ∑ R, (Zr (k + 1) - Zr k ᵥ* M) R / ρ ^ (k + 1) * Γ (k + 1) R)) := by
  have hδU : ∀ k R, R ∉ U → (Zr (k + 1) - Zr k ᵥ* M) R = 0 := fun k R hR => by
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, hZU (k + 1) R hR, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : T ∈ U
    · rw [hcl T hT R hR, mul_zero]
    · rw [hZU k T hT, zero_mul]
  have hs : Summable fun k => ∑ R, (Zr (k + 1) - Zr k ᵥ* M) R / ρ ^ (k + 1) * Γ (k + 1) R := by
    refine Summable.of_norm_bounded
      (g := fun k => ∑ R, |(Zr (k + 1) - Zr k ᵥ* M) R| / ρ ^ (k + 1) * |B|)
      (summable_sum fun R _ => (hsum R).mul_right |B|) fun k => ?_
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun R _ => ?_)
    by_cases hR : R ∈ U
    · rw [abs_mul, abs_div, abs_of_pos (pow_pos hρ (k + 1))]
      exact mul_le_mul_of_nonneg_left ((hB (k + 1) R hR).trans (le_abs_self B))
        (div_nonneg (abs_nonneg _) (pow_pos hρ _).le)
    · simp [hδU k R hR]
  refine (hs.hasSum.tendsto_sum_nat.const_add _).congr fun n => ?_
  exact (sum_linearRecursion_eq hρ hZU hΓ n).symm

/-- The entries of `(ρ⁻¹ M) ^ n` are those of `M ^ n` divided by `ρ ^ n`. -/
theorem inv_smul_pow_apply (M : Matrix V V ℝ) (ρ : ℝ) (n : ℕ) (R S : V) :
    ((ρ⁻¹ • M) ^ n) R S = (M ^ n) R S / ρ ^ n := by
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, inv_pow, div_eq_inv_mul]

omit [Fintype V] [DecidableEq V] in
/-- A nonnegative matrix divided by a positive number is nonnegative. -/
theorem inv_smul_apply_nonneg {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ i j, 0 ≤ (ρ⁻¹ • M) i j := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_pos.2 hρ).le (hMnn i j)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- A vector supported on a set closed under `M` stays supported on it under the powers of `M`. -/
theorem vecMul_pow_eq_zero_of_closed {U : Set V} (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0)
    {z : V → ℝ} (hz : ∀ R, R ∉ U → z R = 0) (n : ℕ) : ∀ S, S ∉ U → (z ᵥ* M ^ n) S = 0 := by
  induction n with
  | zero => intro S hS; simpa using hz S hS
  | succ n ih =>
    intro S hS
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    change ∑ R, (z ᵥ* M ^ n) R * M R S = 0
    refine Finset.sum_eq_zero fun R _ => ?_
    by_cases hR : R ∈ U
    · rw [hcl R hR S hS, mul_zero]
    · rw [ih R hR, zero_mul]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- A vector fixed on the left by the mean matrix is fixed by its powers. -/
theorem vecMul_pow_eq_of_vecMul_eq {ut : V → ℝ} (h : ut ᵥ* F.meanMatrix = ut) (m : ℕ) :
    ut ᵥ* F.meanMatrix ^ m = ut := by
  induction m with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The order of a vector killed by `(B - 1) ^ (d + 1)`**: `(x B ^ m)_S / (m + 1) ^ d` tends
to `(x (B - 1) ^ d)_S / d!`. -/
theorem tendsto_vecMul_pow_div_powScale (B : Matrix V V ℝ) {x : V → ℝ} {d : ℕ}
    (hx : x ᵥ* (B - 1) ^ (d + 1) = 0) (S : V) :
    Tendsto (fun m : ℕ => (x ᵥ* B ^ m) S / Real.powScale d m) atTop
      (𝓝 ((d.factorial : ℝ)⁻¹ * (x ᵥ* (B - 1) ^ d) S)) := by
  have hkill : ∀ i, d < i → x ᵥ* (B - 1) ^ i = 0 := fun i hi => by
    rw [show i = d + 1 + (i - (d + 1)) by omega, pow_add, ← Matrix.vecMul_vecMul, hx,
      Matrix.zero_vecMul]
  have hexp : ∀ m, d ≤ m → (x ᵥ* B ^ m) S =
      ∑ i ∈ Finset.range (d + 1), (m.choose i : ℝ) * (x ᵥ* (B - 1) ^ i) S := fun m hm => by
    have h1 : B ^ m = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) • (B - 1) ^ i := by
      conv_lhs => rw [show B = (B - 1) + 1 by rw [sub_add_cancel],
        (Commute.one_right (B - 1)).add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
    rw [h1, Matrix.vecMul_sum, Finset.sum_apply]
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Matrix.vecMul_smul, hkill i (by simpa using hi), smul_zero, Pi.zero_apply]
    · rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  have h2 : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (d + 1),
      (m.choose i : ℝ) / Real.powScale d m * (x ᵥ* (B - 1) ^ i) S) atTop
      (𝓝 ((d.factorial : ℝ)⁻¹ * (x ᵥ* (B - 1) ^ d) S)) := by
    have h3 := tendsto_finsetSum (Finset.range (d + 1)) fun i (hi : i ∈ Finset.range (d + 1)) =>
      (show Tendsto (fun m : ℕ => (m.choose i : ℝ) / Real.powScale d m * (x ᵥ* (B - 1) ^ i) S) atTop
        (𝓝 (if i = d then (d.factorial : ℝ)⁻¹ * (x ᵥ* (B - 1) ^ d) S else 0)) from by
        by_cases h : i = d
        · rw [if_pos h, h]
          exact (Real.tendsto_choose_div_powScale d).1.mul_const _
        · rw [if_neg h]
          have h4 := ((Real.tendsto_choose_div_powScale d).2 i (by
            have := Finset.mem_range.1 hi; omega)).mul_const ((x ᵥ* (B - 1) ^ i) S)
          rwa [zero_mul] at h4)
    rwa [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.self_mem_range_succ d)] at h3
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop d] with m hm
  rw [hexp m hm, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div]

end

end Matrix
