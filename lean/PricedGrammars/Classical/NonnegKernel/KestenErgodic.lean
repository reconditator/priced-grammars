/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.NonnegKernel.DoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.KestenDoeblin
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic

/-!
# Doeblin's theorem in one statement, and Kesten's kernel under a Doeblin condition

For a stochastic kernel `P` on an arbitrary index type with a Doeblin condition
`P^n(i, j) ≥ c 𝔡(j)`, there is one invariant law `𝔦`: it is invariant, it is the only invariant
vector of total mass one, and the rows of the powers converge to it in total variation at the
geometric rate `2(1 − c)^{⌊m/n⌋}`. For a nonnegative kernel `K` with a bounded Perron vector at a
finite eigenvalue `ρ` and a Doeblin condition, Kesten's kernel `diag(v)⁻¹ K diag(v) / ρ` is
stochastic, satisfies a Doeblin condition with the same `n` and `𝔡`, and so carries all of this.

## Main results

* `NonnegKernel.IsDoeblin.exists_stationary_law` — a stochastic kernel with `(Dn)` has an invariant
  law, unique among invariant vectors of mass one, with the geometric total-variation bound.
* `NonnegKernel.BoundedPerronVector.kestenKernel_ergodic` — a bounded Perron vector at a finite
  eigenvalue and `(Dn)`: Kesten's kernel is stochastic, satisfies `(Dn)` with some constant, and
  has the invariant law of the previous statement.
* `NonnegKernel.BoundedPerronVector.eq_zero_of_radius_eq_zero` — a bounded Perron vector at the
  eigenvalue `0` forces the kernel to vanish.
* `NonnegKernel.BoundedPerronVector.exists_isDoeblin_iff_exists_isDoeblin_kestenKernel_of_ne_top`
  — at a finite eigenvalue (zero included), `(Dn)` holds for `K` iff it holds for Kesten's kernel.

## Modeling decisions

* Total variation is written in `[0, ∞]` as `Σ_j ((P^m(i, j) − 𝔦 j) + (𝔦 j − P^m(i, j)))` with
  truncated subtraction, which is `Σ_j |P^m(i, j) − 𝔦 j|`.
* The invariant law is a `PMF`; invariance is `Pᵀ 𝔦 = 𝔦` in the kernel action.

## Scope

* At the eigenvalue `0` both sides of the Doeblin equivalence fail (the kernel and Kesten's kernel
  vanish); at a positive finite one the two directions are
  `NonnegKernel.BoundedPerronVector.isDoeblin_kestenKernel` and
  `NonnegKernel.BoundedPerronVector.isDoeblin_of_isDoeblin_kestenKernel`.
* Only packaging of `NonnegKernel.IsDoeblin.exists_transpose_smul_eq`,
  `NonnegKernel.IsDoeblin.eq_of_transpose_smul_eq`, `NonnegKernel.IsDoeblin.tsum_abs_pow_apply_le`
  and of `NonnegKernel.BoundedPerronVector.tsum_kestenKernel_of_isDoeblin`,
  `NonnegKernel.BoundedPerronVector.isDoeblin_kestenKernel`. The Doeblin constant of Kesten's kernel
  is not computed.

## Tags

Doeblin condition, invariant law, total variation, Kesten kernel, bounded Perron vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **Doeblin's theorem.** A stochastic kernel with a Doeblin condition `P^n(i, j) ≥ c 𝔡(j)` has an
invariant law `𝔦`, the only invariant vector of total mass one, and every row of `P^m` is within
total variation `2(1 − c)^{⌊m/n⌋}` of `𝔦`. -/
theorem IsDoeblin.exists_stationary_law {P : NonnegKernel ι} {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι}
    (h1 : ∀ i, ∑' j, P i j = 1) (hD : P.IsDoeblin n c 𝔡) :
    ∃ 𝔦 : PMF ι, P.transpose • ⇑𝔦 = ⇑𝔦 ∧
      (∀ μ : ι → ℝ≥0∞, P.transpose • μ = μ → ∑' j, μ j = 1 → μ = ⇑𝔦) ∧
      ∀ (m : ℕ) (i : ι), ∑' j, ((P ^ m) i j - 𝔦 j + (𝔦 j - (P ^ m) i j)) ≤
        2 * (1 - c) ^ (m / n) := by
  obtain ⟨𝔦, h𝔦⟩ := hD.exists_transpose_smul_eq h1
  exact ⟨𝔦, h𝔦, fun μ hμ hμ1 => hD.eq_of_transpose_smul_eq h1 hμ h𝔦 (hμ1.trans 𝔦.tsum_coe.symm)
    𝔦.tsum_coe_ne_top, fun m i => hD.tsum_abs_pow_apply_le h1 h𝔦 𝔦.tsum_coe m i⟩

/-- **Kesten's kernel under a Doeblin condition.** For a bounded Perron vector `v` of `K` at a
finite eigenvalue `ρ` and a Doeblin condition on `K`, Kesten's kernel `diag(v)⁻¹ K diag(v) / ρ` is
stochastic, satisfies a Doeblin condition with the same `n` and `𝔡`, and has an invariant law, the
only invariant vector of mass one, approached by every row of its powers at a geometric rate in
total variation. -/
theorem BoundedPerronVector.kestenKernel_ergodic {K : NonnegKernel ι} (P : K.BoundedPerronVector)
    (hρ : P.radius ≠ ⊤) {n : ℕ} {c : ℝ≥0∞} {𝔡 : PMF ι} (hD : K.IsDoeblin n c 𝔡) :
    (∀ i, ∑' j, K.kestenKernel P.radius P.vec i j = 1) ∧
      ∃ c' : ℝ≥0∞, (K.kestenKernel P.radius P.vec).IsDoeblin n c' 𝔡 ∧
        ∃ 𝔦 : PMF ι, (K.kestenKernel P.radius P.vec).transpose • ⇑𝔦 = ⇑𝔦 ∧
          (∀ μ : ι → ℝ≥0∞, (K.kestenKernel P.radius P.vec).transpose • μ = μ →
            ∑' j, μ j = 1 → μ = ⇑𝔦) ∧
          ∀ (m : ℕ) (i : ι),
            ∑' j, (((K.kestenKernel P.radius P.vec) ^ m) i j - 𝔦 j +
              (𝔦 j - ((K.kestenKernel P.radius P.vec) ^ m) i j)) ≤ 2 * (1 - c') ^ (m / n) := by
  obtain ⟨c', hc'⟩ := P.isDoeblin_kestenKernel hρ hD
  exact ⟨P.tsum_kestenKernel_of_isDoeblin hρ hD, c', hc',
    hc'.exists_stationary_law (P.tsum_kestenKernel_of_isDoeblin hρ hD)⟩

/-- **A bounded Perron vector at eigenvalue zero forces the zero kernel**: `K v = 0` with `v > 0`
makes every entry of `K` vanish. -/
theorem BoundedPerronVector.eq_zero_of_radius_eq_zero {K : NonnegKernel ι}
    (P : K.BoundedPerronVector) (h : P.radius = 0) : K = 0 := by
  ext i j
  have hi := congrFun P.eq i
  rw [h, zero_smul, smul_apply, Pi.zero_apply] at hi
  exact (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 hi j)).resolve_right (P.vec_pos j).ne'

/-- **The Doeblin condition passes to and from Kesten's kernel at every finite eigenvalue.** For a
bounded Perron vector at a finite eigenvalue `ρ` (`ρ = 0` included), `K` satisfies `(Dn)` at
`(n, 𝔡)` with some constant iff Kesten's kernel does. -/
theorem BoundedPerronVector.exists_isDoeblin_iff_exists_isDoeblin_kestenKernel_of_ne_top
    {K : NonnegKernel ι} (P : K.BoundedPerronVector) (htop : P.radius ≠ ⊤) {n : ℕ}
    {𝔡 : PMF ι} :
    (∃ c, K.IsDoeblin n c 𝔡) ↔ ∃ c, (K.kestenKernel P.radius P.vec).IsDoeblin n c 𝔡 := by
  refine ⟨fun ⟨_, hc⟩ => P.isDoeblin_kestenKernel htop hc, fun ⟨c, hc⟩ => ?_⟩
  by_cases h0 : P.radius = 0
  · exfalso
    obtain ⟨j, hj⟩ := 𝔡.support_nonempty
    have hK := P.eq_zero_of_radius_eq_zero h0
    have hKes : K.kestenKernel P.radius P.vec = 0 := by
      ext i k
      simp [kestenKernel, doobTransform, hK]
    obtain ⟨hn, hc0, hle⟩ := hc
    have h1 := hle j j
    rw [hKes, zero_pow (by omega : n ≠ 0), zero_apply, nonpos_iff_eq_zero] at h1
    exact (mul_ne_zero hc0.ne' hj) h1
  · exact P.isDoeblin_of_isDoeblin_kestenKernel h0 htop hc

end NonnegKernel
