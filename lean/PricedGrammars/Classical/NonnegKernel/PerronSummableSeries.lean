/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.RealAction
public import PricedGrammars.Classical.NonnegKernel.Transpose
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# Real series against a bounded Perron vector are summable

Let `K` be a nonnegative kernel on an arbitrary index type `ι` with a bounded Perron vector
`K v = ρ v`, `0 < a ≤ v ≤ b < ∞` (`NonnegKernel.BoundedPerronVector`). Two families of real series
built from it converge absolutely against every bounded real vector `y`:

* the pairing `Σ_j u(j) y(j)` with a vector `u ≥ 0` normalised by `⟨u, v⟩ = 1` (since `v ≥ a`,
  the total mass of `u` is at most `1/a`);
* the row `Σ_j K^m(i, j) y(j)` of every power, when `ρ < ∞` (since `K^m 𝟙 ≤ ρ^m v / a`).

A real `tsum` reads `0` on a family that is not summable; these statements make the two series
genuine sums. The uniform geometric convergence of the normalised powers on signed vectors is
restated with the summability of its pairing beside it.

## Main results

* `ENNReal.summable_toReal_mul_of_tsum_ne_top` — a `[0, ∞]`-vector of finite total mass, read in
  `ℝ`, pairs summably with every bounded real vector.
* `NonnegKernel.BoundedPerronVector.summable_toReal_mul_of_tsum_mul_eq_one` — for `⟨u, v⟩ = 1` and
  `|y| ≤ B`, the family `j ↦ u(j) y(j)` is summable (no eigenvalue condition, no Doeblin condition
  `(Dn)`).
* `NonnegKernel.BoundedPerronVector.summable_toReal_pow_apply_mul` — for `ρ < ∞` and `|y| ≤ B`,
  every row `j ↦ K^m(i, j) y(j)` is summable (no `(Dn)`).
* `NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le_summable` — under `(Dn)` and
  `ρ < ∞`, `NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le` with the
  summability of the pairing `⟨u, y⟩` it reads.

## Modeling decisions

* The kernel, `u` and `v` are `[0, ∞]`-valued; the series are read in `ℝ` through `toReal`, the
  vector `y` is real. A bounded `y` is given by a real bound `B` on `|y|`.
* `u` is any `[0, ∞]`-valued vector with `Σ_j u(j) v(j) = 1`; it need not be an eigenvector for
  the first statement.

## Scope

* Boundedness of `y` is a hypothesis of both series statements.
* The pairing statement needs only the positive lower bound of `v`; the row statement assumes `ρ <
  ∞` as well.
* Nothing here is about the value of the sums; their limits are those of
  `NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le`.

## Tags

bounded Perron vector, summable, nonnegative kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace NonnegKernel

namespace BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι} (P : K.BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞}
  {𝔡 : PMF ι}

/-- A `[0, ∞]`-vector of finite total mass, read in `ℝ`, pairs summably with every bounded real
vector. -/
theorem _root_.ENNReal.summable_toReal_mul_of_tsum_ne_top {u : ι → ℝ≥0∞} (hu : ∑' j, u j ≠ ⊤)
    {y : ι → ℝ} {B : ℝ} (hy : ∀ j, |y j| ≤ B) : Summable fun j => (u j).toReal * y j := by
  refine Summable.of_norm_bounded ((ENNReal.summable_toReal hu).mul_right B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, ENNReal.abs_toReal]
  exact mul_le_mul_of_nonneg_left (hy j) ENNReal.toReal_nonneg

/-- **The pairing with a normalised vector is summable**: if `Σ_j u(j) v(j) = 1` for the bounded
Perron vector `v`, then for every real `y` with `|y| ≤ B` the family `j ↦ u(j) y(j)` is summable
(the mass of `u` is at most `1/a` for the lower bound `a` of `v`). -/
theorem summable_toReal_mul_of_tsum_mul_eq_one {u : ι → ℝ≥0∞}
    (hu1 : ∑' i, u i * P.vec i = 1) {y : ι → ℝ} {B : ℝ} (hy : ∀ j, |y j| ≤ B) :
    Summable fun j => (u j).toReal * y j := by
  obtain ⟨a, ha, hva⟩ := P.lower
  have hle : (∑' j, u j) * a ≤ 1 := by
    rw [← ENNReal.tsum_mul_right, ← hu1]
    exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (hva j) _
  have hsum : ∑' j, u j ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul (by exact_mod_cast ha.ne')] at hle
    exact absurd hle (by simp)
  exact ENNReal.summable_toReal_mul_of_tsum_ne_top hsum hy

/-- **Every row of every power is summable against a bounded vector**: for `ρ < ∞`, every `m`, every
`i` and every real `y` with `|y| ≤ B`, the family `j ↦ K^m(i, j) y(j)` is summable (the row mass
`(K^m 𝟙)(i)` is at most `ρ^m v(i)/a`). Here `v` is a bounded Perron vector of `K` of value `ρ` and
`a > 0` is a lower bound of `v`. -/
theorem summable_toReal_pow_apply_mul (hρ : P.radius ≠ ⊤) (m : ℕ) (i : ι) {y : ι → ℝ} {B : ℝ}
    (hy : ∀ j, |y j| ≤ B) : Summable fun j => ((K ^ m) i j).toReal * y j := by
  have h1 : (K ^ m • fun _ => (1 : ℝ≥0∞)) i ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 P.iInf_vec_ne_zero)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hρ) (P.vec_ne_top i))) (P.pow_smul_one_le m i)
  rw [smul_apply] at h1
  simp only [mul_one] at h1
  exact ENNReal.summable_toReal_mul_of_tsum_ne_top h1 hy

/-- **Uniform geometric convergence of the normalised powers on signed vectors, with the summable
pairing**: `NonnegKernel.BoundedPerronVector.exists_abs_realAction_pow_sub_le`, where for every
normalised left eigenvector `u` and every real `y` with `|y| ≤ B` the pairing `Σ_j u(j) y(j)` the
bound reads is a summable series. Here `K` has a bounded Perron vector of value `ρ < ∞` and
satisfies a Doeblin condition `(Dn)`. -/
theorem exists_abs_realAction_pow_sub_le_summable (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) :
    ∃ C g : ℝ, 0 ≤ C ∧ 0 ≤ g ∧ g < 1 ∧ ∀ u : ι → ℝ≥0∞, transpose K • u = P.radius • u →
      ∑' i, u i * P.vec i = 1 → ∀ (y : ι → ℝ) (B : ℝ), (∀ j, |y j| ≤ B) →
        (Summable fun j => (u j).toReal * y j) ∧ ∀ m : ℕ,
          RealSummable (K ^ m) y ∧ ∀ i, |realAction (K ^ m) y i -
            (P.radius ^ m * P.vec i).toReal * ∑' j, (u j).toReal * y j| ≤
              (P.radius ^ m).toReal * (C * g ^ m * B) := by
  obtain ⟨C, g, hC, hg0, hg, h⟩ := P.exists_abs_realAction_pow_sub_le hρ hD
  exact ⟨C, g, hC, hg0, hg, fun u hu hu1 y B hy =>
    ⟨P.summable_toReal_mul_of_tsum_mul_eq_one hu1 hy, h u hu hu1 y B hy⟩⟩

end BoundedPerronVector

end NonnegKernel

end
