/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.NonnegKernel.RPositivity

/-!
# Vere-Jones' left invariant measure from the taboo sums, and the pairing with a resolvent

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`, entries in `[0, ∞]`), a
state `o` and a point `z ∈ [0, ∞]`, let `μ_z = firstPassageVector (transpose K) o z`: `1` at `o`
and, at `i ≠ o`, the value at `z` of the series of the masses of the paths of `K` from `o` to `i`
that do not return to `o` (the last-exit taboo sums). Splitting a path at its last step gives, for
every kernel, state and point, `z (μ_z K)(i) = μ_z(i)` at `i ≠ o` and `z (μ_z K)(o) = F_oo(z)`,
`F_oo` the first-return series. So `μ_z` is a left eigenvector at `z⁻¹` exactly when
`F_oo(z) = 1`; at an R-recurrent state and `z = 1 / ρ`, `ρ` the convergence norm, this is
Vere-Jones' R-invariant measure `μ K = ρ μ`, with no irreducibility. Its total mass is the taboo
row-sum series at `z`.

A left eigenvector `u` (`u K = ρ u`) pairs with every solution `Γ` of the resolvent equation
`d + K Γ = s Γ`: `s ⟨u, Γ⟩ = ⟨u, d⟩ + ρ ⟨u, Γ⟩`, hence `(s − ρ) ⟨u, Γ⟩ = ⟨u, d⟩` where `ρ` and
`⟨u, Γ⟩` are finite.

## Main results

* `NonnegKernel.mul_transpose_smul_firstPassageVector_of_ne`,
  `NonnegKernel.mul_transpose_smul_firstPassageVector_self` — the last-exit identities; no
  hypothesis.
* `NonnegKernel.mul_transpose_smul_firstPassageVector_eq_iff` — `z (μ_z K) = μ_z` iff
  `F_oo(z) = 1`; no hypothesis.
* `NonnegKernel.transpose_smul_firstPassageVector_eq_of_isRRecurrent` — at an R-recurrent state,
  `μ K = ρ μ` at `z = 1 / ρ`; no irreducibility.
* `NonnegKernel.tsum_firstPassageVector_transpose_mul` — paired with any vector `f ≥ 0`,
  `Σ_i μ_z(i) f(i) = Σ_n zⁿ (T^n f)(o)`, `T` the taboo kernel at `o`; no hypothesis.
* `NonnegKernel.tsum_firstPassageVector_transpose` — `Σ_i μ_z(i)` is the taboo row-sum series at
  `z`, the case `f = 𝟙`; no hypothesis.
* `NonnegKernel.mul_tsum_mul_eq_add_of_transpose_smul_eq` — the pairing identity in `[0, ∞]`, for
  a left eigenvector `u` at `ρ` and any solution `Γ` of `d + K Γ = s Γ`; no further hypothesis.
* `NonnegKernel.sub_mul_tsum_mul_eq_of_transpose_smul_eq` — `(s − ρ) ⟨u, Γ⟩ = ⟨u, d⟩`, for finite
  `ρ` and finite `⟨u, Γ⟩`.

## Modeling decisions

* A measure acts on the left as `transpose K • μ`, as in
  `PricedGrammars.Classical.NonnegKernel.Transpose`; the pairing is `⟨u, v⟩ = ∑' i, u i * v i`, a
  value in `[0, ∞]`.
* The left vector is `NonnegKernel.firstPassageVector` of the transpose; no new object is
  defined. Its total mass is compared with `NonnegKernel.tabooRowSumSeries`, whose coefficient
  `m` is the row sum at `o` of the `m`-th power of the taboo kernel.
* The pairing is stated for any `Γ` solving the resolvent equation with equality; the least such
  `Γ` is the discounted potential, but leastness is not used.

## Scope

* Summability of `μ` (finiteness of the taboo row-sum series at `1 / ρ`) is not asserted here.
* Uniqueness of the left eigenvector is not restated: at an irreducible R-recurrent kernel it is
  `NonnegKernel.IsIrreducible.eq_smul_firstPassageVector_transpose`.
* The subtraction form needs `ρ ≠ ∞` and `⟨u, Γ⟩ ≠ ∞`; without them only the additive form holds.

## References

D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967);
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §6.2–6.4.

## Tags

nonnegative kernel, R-invariant measure, last exit, taboo sums, R-recurrence, left eigenvector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-- The first-return series of the transpose is that of the kernel. -/
theorem firstReturnSeries_transpose (K : NonnegKernel ι) (o : ι) :
    firstReturnSeries (transpose K) o = firstReturnSeries K o := by
  simp only [firstReturnSeries, firstPassageSeries]
  congr 1
  ext n
  simp only [coeff_mk]
  exact transpose_taboo_pow_mul_apply K o o n

/-- **The last-exit identity off `o`**: `z (μ_z K)(i) = μ_z(i)` at `i ≠ o`, for every kernel and
point. -/
theorem mul_transpose_smul_firstPassageVector_of_ne (K : NonnegKernel ι) {o i : ι} (h : i ≠ o)
    (z : ℝ≥0∞) :
    z * (transpose K • firstPassageVector (transpose K) o z) i =
      firstPassageVector (transpose K) o z i := by
  rw [mul_smul_firstPassageVector, firstPassageVector_of_ne _ h]

/-- **The last-exit identity at `o`**: `z (μ_z K)(o) = F_oo(z)`, for every kernel and point. -/
theorem mul_transpose_smul_firstPassageVector_self (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    z * (transpose K • firstPassageVector (transpose K) o z) o =
      evalENNReal (firstReturnSeries K o) z := by
  rw [mul_smul_firstPassageVector, ← firstReturnSeries, firstReturnSeries_transpose]

/-- **The taboo measure is invariant exactly where the first return is certain**:
`z (μ_z K) = μ_z` iff `F_oo(z) = 1`; for every kernel, state and point. -/
theorem mul_transpose_smul_firstPassageVector_eq_iff (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    (∀ i, z * (transpose K • firstPassageVector (transpose K) o z) i =
        firstPassageVector (transpose K) o z i) ↔
      evalENNReal (firstReturnSeries K o) z = 1 := by
  constructor
  · intro h
    rw [← mul_transpose_smul_firstPassageVector_self, h o, firstPassageVector_self]
  · intro h i
    by_cases hi : i = o
    · subst hi
      rw [mul_transpose_smul_firstPassageVector_self, h, firstPassageVector_self]
    · exact mul_transpose_smul_firstPassageVector_of_ne K hi z

/-- **Vere-Jones' R-invariant measure**: at an R-recurrent state `o`, the taboo measure at
`z = 1 / ρ` satisfies `μ K = ρ μ`, `ρ` the convergence norm at `o`; no irreducibility. -/
theorem transpose_smul_firstPassageVector_eq_of_isRRecurrent {K : NonnegKernel ι} {o : ι}
    (h : IsRRecurrent K o) :
    transpose K • firstPassageVector (transpose K) o (convergenceNorm K o)⁻¹ =
      convergenceNorm K o • firstPassageVector (transpose K) o (convergenceNorm K o)⁻¹ := by
  set ρ := convergenceNorm K o with hρ
  have hρtop : ρ ≠ ⊤ := convergenceNorm_ne_top_of_isRRecurrent h
  have hF := (isRRecurrent_iff K o).1 h
  have hall := (mul_transpose_smul_firstPassageVector_eq_iff K o ρ⁻¹).2 hF
  have hρ0 : ρ ≠ 0 := by
    intro h0
    have ho := hall o
    rw [h0, ENNReal.inv_zero, firstPassageVector_self] at ho
    rcases eq_or_ne ((transpose K • firstPassageVector (transpose K) o ⊤) o) 0 with h1 | h1
    · rw [h1, mul_zero] at ho; exact zero_ne_one ho
    · rw [ENNReal.top_mul h1] at ho; exact ENNReal.top_ne_one ho
  funext i
  rw [Pi.smul_apply, smul_eq_mul, ← hall i, ← mul_assoc, ENNReal.mul_inv_cancel hρ0 hρtop,
    one_mul]

/-- **The taboo measure paired with a vector**: `Σ_i μ_z(i) f(i) = Σ_n zⁿ (T^n f)(o)` with
`μ_z = firstPassageVector (transpose K) o z` and `T` the taboo kernel at `o`; for every kernel,
state, point and vector. -/
theorem tsum_firstPassageVector_transpose_mul (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞)
    (f : ι → ℝ≥0∞) :
    ∑' i, firstPassageVector (transpose K) o z i * f i =
      ∑' n, z ^ n * (taboo K {o} ^ n • f) o := by
  classical
  set T := taboo K {o}
  set g : ι → ℝ≥0∞ := fun i => ∑' n, z ^ (n + 1) * (T ^ (n + 1)) o i * f i
  have hgo : g o = 0 := ENNReal.tsum_eq_zero.2 fun n => by
    rw [taboo_pow_apply_self_eq_zero K o o n.succ_ne_zero, mul_zero, zero_mul]
  have hsplit : ∑' i, firstPassageVector (transpose K) o z i * f i = f o + ∑' i, g i := by
    rw [ENNReal.tsum_eq_add_tsum_ite o, firstPassageVector_self, one_mul]
    congr 1
    refine tsum_congr fun i => ?_
    by_cases hi : i = o
    · rw [if_pos hi, hi, hgo]
    · rw [if_neg hi, firstPassageVector_transpose_of_ne K hi, ← ENNReal.tsum_mul_right]
  rw [hsplit, tsum_eq_zero_add' ENNReal.summable, pow_zero, one_mul, pow_zero, one_smul]
  congr 1
  simp only [g]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => ?_
  rw [smul_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by ring

/-- **The total mass of the taboo measure** is the taboo row-sum series at `z`:
`Σ_i μ_z(i) = Σ_m (taboo K {o})^m 𝟙 (o) zᵐ`; for every kernel, state and point. It is the case
`f = 𝟙` of `NonnegKernel.tsum_firstPassageVector_transpose_mul`. -/
theorem tsum_firstPassageVector_transpose (K : NonnegKernel ι) (o : ι) (z : ℝ≥0∞) :
    ∑' i, firstPassageVector (transpose K) o z i = evalENNReal (tabooRowSumSeries K o) z := by
  have h := tsum_firstPassageVector_transpose_mul K o z fun _ => 1
  simp only [mul_one] at h
  rw [h, evalENNReal_apply]
  refine tsum_congr fun n => ?_
  rw [coeff_tabooRowSumSeries, mul_comm]

/-- **The pairing of a left eigenvector with a resolvent solution**, in `[0, ∞]`: if `u K = ρ u` and
`d + K Γ = s Γ`, then `s ⟨u, Γ⟩ = ⟨u, d⟩ + ρ ⟨u, Γ⟩`. -/
theorem mul_tsum_mul_eq_add_of_transpose_smul_eq {K : NonnegKernel ι} {u d Γ : ι → ℝ≥0∞}
    {ρ s : ℝ≥0∞} (hu : transpose K • u = ρ • u) (hΓ : d + K • Γ = s • Γ) :
    s * ∑' i, u i * Γ i = ∑' i, u i * d i + ρ * ∑' i, u i * Γ i := by
  have hKΓ : ∑' i, u i * (K • Γ) i = ρ * ∑' i, u i * Γ i := by
    calc ∑' i, u i * (K • Γ) i = ∑' i, ∑' j, u i * K i j * Γ j := by
          refine tsum_congr fun i => ?_
          rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by ring
      _ = ∑' j, (transpose K • u) j * Γ j := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun j => ?_
          rw [NonnegKernel.smul_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun i => by rw [transpose_apply]; ring
      _ = ρ * ∑' i, u i * Γ i := by
          rw [hu, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by rw [Pi.smul_apply, smul_eq_mul]; ring
  rw [← hKΓ, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hi := congrFun hΓ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [← mul_add, hi]
  ring

/-- **The exact gap at the resolvent, countable form**: if `u K = ρ u`, `d + K Γ = s Γ`, `ρ < ∞` and
`⟨u, Γ⟩ < ∞`, then `(s − ρ) ⟨u, Γ⟩ = ⟨u, d⟩`. -/
theorem sub_mul_tsum_mul_eq_of_transpose_smul_eq {K : NonnegKernel ι} {u d Γ : ι → ℝ≥0∞}
    {ρ s : ℝ≥0∞} (hu : transpose K • u = ρ • u) (hΓ : d + K • Γ = s • Γ) (hρ : ρ ≠ ⊤)
    (hfin : ∑' i, u i * Γ i ≠ ⊤) :
    (s - ρ) * ∑' i, u i * Γ i = ∑' i, u i * d i := by
  have key := mul_tsum_mul_eq_add_of_transpose_smul_eq hu hΓ
  rw [ENNReal.sub_mul fun _ _ => hfin, key]
  exact ENNReal.add_sub_cancel_right (ENNReal.mul_ne_top hρ hfin)

end NonnegKernel
