/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose

/-!
# A left eigenvector against powers and discounted potentials

For a nonnegative kernel `K` on an arbitrary type `ι` and a left eigenvector `u` at `ρ`
(`transpose K • u = ρ • u`, that is `u K = ρ u`), every function `x` satisfies
`⟨u, K x⟩ = ρ ⟨u, x⟩`, hence `⟨u, Kⁿ x⟩ = ρⁿ ⟨u, x⟩`, and the discounted potential
`Γ_s = Σ_n s^{-(n+1)} Kⁿ d` pairs as `⟨u, Γ_s⟩ = (Σ_n s^{-(n+1)} ρⁿ) ⟨u, d⟩`; for
`ρ < s` this is finite as soon as `⟨u, d⟩` is. The pairing is `⟨u, x⟩ = Σ_i u(i) x(i)` in `[0, ∞]`.

## Main results

* `NonnegKernel.tsum_mul_smul_eq_of_transpose_smul_eq` — `⟨u, K x⟩ = ρ ⟨u, x⟩`; no further
  hypothesis.
* `NonnegKernel.tsum_mul_pow_smul_eq_of_transpose_smul_eq` — `⟨u, Kⁿ x⟩ = ρⁿ ⟨u, x⟩`.
* `NonnegKernel.tsum_mul_discounted_eq_of_transpose_smul_eq` — the pairing of the discounted
  potential.
* `NonnegKernel.tsum_mul_discounted_ne_top_of_transpose_smul_eq` — finite for `ρ < s < ∞` and
  `⟨u, d⟩ < ∞`.

## Modeling decisions

* The discounted potential is written as the series `Σ_n s⁻¹^(n+1) (Kⁿ d)(i)`; no new object is
  defined.

## Scope

* Only identities and a finiteness criterion; no limit as `s` decreases to `ρ`.

## Tags

nonnegative kernel, left eigenvector, discounted potential, pairing
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*} {K : NonnegKernel ι} {u : ι → ℝ≥0∞} {ρ : ℝ≥0∞}

/-- **A left eigenvector against the kernel**: `⟨u, K x⟩ = ρ ⟨u, x⟩` when `u K = ρ u`. -/
theorem tsum_mul_smul_eq_of_transpose_smul_eq (hu : transpose K • u = ρ • u)
    (x : ι → ℝ≥0∞) : ∑' i, u i * (K • x) i = ρ * ∑' i, u i * x i := by
  calc ∑' i, u i * (K • x) i = ∑' i, ∑' j, u i * K i j * x j := by
        refine tsum_congr fun i => ?_
        rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by ring
    _ = ∑' j, (transpose K • u) j * x j := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun j => ?_
        rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun i => by rw [transpose_apply]; ring
    _ = ρ * ∑' i, u i * x i := by
        rw [hu, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- **A left eigenvector against the powers**: `⟨u, Kⁿ x⟩ = ρⁿ ⟨u, x⟩` when `u K = ρ u`. -/
theorem tsum_mul_pow_smul_eq_of_transpose_smul_eq (hu : transpose K • u = ρ • u) (n : ℕ)
    (x : ι → ℝ≥0∞) : ∑' i, u i * (K ^ n • x) i = ρ ^ n * ∑' i, u i * x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, tsum_mul_smul_eq_of_transpose_smul_eq hu, ih, pow_succ', mul_assoc]

/-- **The pairing of a left eigenvector with a discounted potential**:
`⟨u, Σ_n s^{-(n+1)} Kⁿ d⟩ = (Σ_n s^{-(n+1)} ρⁿ) ⟨u, d⟩` when `u K = ρ u`. -/
theorem tsum_mul_discounted_eq_of_transpose_smul_eq (hu : transpose K • u = ρ • u)
    (s : ℝ≥0∞) (d : ι → ℝ≥0∞) :
    ∑' i, u i * ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i =
      (∑' n : ℕ, s⁻¹ ^ (n + 1) * ρ ^ n) * ∑' i, u i * d i := by
  calc ∑' i, u i * ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i
      = ∑' n, s⁻¹ ^ (n + 1) * ∑' i, u i * (K ^ n • d) i := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun n => tsum_congr fun i => by ring
    _ = (∑' n : ℕ, s⁻¹ ^ (n + 1) * ρ ^ n) * ∑' i, u i * d i := by
        simp_rw [tsum_mul_pow_smul_eq_of_transpose_smul_eq hu, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun n => by ring

/-- **The pairing with a discounted potential is finite beyond `ρ`**: for `ρ < s < ∞` and
`⟨u, d⟩ < ∞`, when `u K = ρ u`. -/
theorem tsum_mul_discounted_ne_top_of_transpose_smul_eq (hu : transpose K • u = ρ • u)
    {s : ℝ≥0∞} (hρs : ρ < s) (hs : s ≠ ⊤) {d : ι → ℝ≥0∞} (hd : ∑' i, u i * d i ≠ ⊤) :
    ∑' i, u i * ∑' n, s⁻¹ ^ (n + 1) * (K ^ n • d) i ≠ ⊤ := by
  rw [tsum_mul_discounted_eq_of_transpose_smul_eq hu]
  refine ENNReal.mul_ne_top ?_ hd
  have hs0 : s ≠ 0 := (zero_le.trans_lt hρs).ne'
  have hq : ρ * s⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.div_lt_iff (Or.inl hs0) (Or.inl hs)).2 (by rwa [one_mul])
  have hgeo : ∑' n : ℕ, s⁻¹ ^ (n + 1) * ρ ^ n = s⁻¹ * ∑' n : ℕ, (ρ * s⁻¹) ^ n := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => by rw [mul_pow, pow_succ]; ring
  rw [hgeo, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hs0)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')

end NonnegKernel
