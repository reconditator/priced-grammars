/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Moments
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Cauchy–Schwarz comparison of powers of mean matrices, at a parameter `t`

Three row functions `Q_a`, `Q_b`, `Q_c` on a countable skeleton are compared production by
production: at every production `p` of every rule there is a finite positive ratio `ρ(p)` with
`Q_c(p)·ρ(p) ≤ Q_a(p)` and `Q_c(p)/ρ(p) ≤ Q_b(p)` (with equality, `Q_c` is the geometric mean of
`Q_a` and `Q_b`). Then the powers of the three mean matrices compare, for every nonnegative vector
`f`, every power `n`, every rule and every finite positive `t`:
`2·(M_c^n f) ≤ t·(M_a^n f) + t⁻¹·(M_b^n f)`.
Minimised over `t`, this is `(M_c^n f)² ≤ (M_a^n f)·(M_b^n f)`, the Cauchy–Schwarz inequality over
the reference paths of length `n`, here obtained with no square root and no tree of paths: the
ratio is attached to the production, so a production with several references, a rule referred to
several times and rules with infinitely many productions pass through unchanged.

## Main results

* `ENNReal.two_le_add_inv_self` — `2 ≤ t + t⁻¹` for a finite nonzero `t` in `[0, ∞]`.
* `PricedGrammars.CountableSkeleton.two_mul_meanMatrix_pow_smul_le` — the inequality above, for
  any three row functions related by a finite positive ratio at every production, any `f`, any
  `n` and any finite positive `t`.

## Modeling decisions

* Values are in `[0, ∞]`; the row functions, the vector `f` and the sums are unrestricted, so the
  inequality holds also where some side is infinite.
* The ratio `ρ(p)` is asked finite and positive at every production; the two comparisons are
  inequalities, so a row below the geometric mean is covered.

## Scope

* The square form `(M_c^n f)² ≤ (M_a^n f)·(M_b^n f)` is not stated; only the form at a parameter
  `t` is proved.
* A ratio that vanishes or is infinite at some production is not covered.

## Tags

mean matrix, Cauchy–Schwarz inequality, geometric mean, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- `2 ≤ t + t⁻¹` at every finite nonzero `t`. -/
theorem two_le_add_inv_self {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ⊤) : 2 ≤ t + t⁻¹ := by
  lift t to ℝ≥0 using ht
  have ht' : t ≠ 0 := by simpa using ht0
  rw [← ENNReal.coe_inv ht']
  have h : (2 : ℝ≥0) ≤ t + t⁻¹ := by
    have hpos : (0 : ℝ) < t := by positivity
    rw [← NNReal.coe_le_coe]
    push_cast
    have h1 : (t : ℝ) + (t : ℝ)⁻¹ - 2 = ((t : ℝ) - 1) ^ 2 / t := by
      field_simp
      ring
    have h2 : 0 ≤ ((t : ℝ) - 1) ^ 2 / t := by positivity
    linarith
  exact_mod_cast h

end ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Cauchy–Schwarz for the powers of mean matrices, without square roots.** If at every
production the row `Qc` multiplied by a finite positive ratio is at most `Qa` and divided by it is
at most `Qb`, then `2·(M_c^n f) ≤ t·(M_a^n f) + t⁻¹·(M_b^n f)` at every rule, every vector `f`,
every power `n` and every finite positive `t`. -/
theorem two_mul_meanMatrix_pow_smul_le (Qa Qb Qc : ∀ R, G.Production R → ℝ≥0∞)
    (hQ : ∀ R (p : G.Production R), ∃ ρ : ℝ≥0∞, ρ ≠ 0 ∧ ρ ≠ ⊤ ∧
      Qc R p * ρ ≤ Qa R p ∧ Qc R p * ρ⁻¹ ≤ Qb R p) (f : V → ℝ≥0∞) (n : ℕ) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht : t ≠ ⊤) (R : V) :
    2 * (G.meanMatrix Qc ^ n • f) R ≤
      t * (G.meanMatrix Qa ^ n • f) R + t⁻¹ * (G.meanMatrix Qb ^ n • f) R := by
  induction n generalizing t R with
  | zero =>
    simp only [pow_zero, one_smul]
    calc 2 * f R ≤ (t + t⁻¹) * f R := by gcongr; exact ENNReal.two_le_add_inv_self ht0 ht
      _ = t * f R + t⁻¹ * f R := add_mul _ _ _
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n f).2, (NonnegKernel.pow_succ_smul _ n f).2,
      (NonnegKernel.pow_succ_smul _ n f).2]
    set g := G.meanMatrix Qc ^ n • f
    set u := G.meanMatrix Qa ^ n • f
    set v := G.meanMatrix Qb ^ n • f
    simp only [NonnegKernel.smul_apply, meanMatrix_apply]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun p => ?_
    obtain ⟨ρ, hρ0, hρt, ha, hb⟩ := hQ R p
    have hs0 : t * ρ ≠ 0 := mul_ne_zero ht0 hρ0
    have hst : t * ρ ≠ ⊤ := ENNReal.mul_ne_top ht hρt
    have hinv : (t * ρ)⁻¹ = t⁻¹ * ρ⁻¹ := ENNReal.mul_inv (Or.inl ht0) (Or.inl ht)
    have h := ih hs0 hst S
    calc 2 * (Qc R p * (G.mult R p S : ℝ≥0∞) * g S)
        = Qc R p * (G.mult R p S : ℝ≥0∞) * (2 * g S) := by ring
      _ ≤ Qc R p * (G.mult R p S : ℝ≥0∞) * (t * ρ * u S + (t * ρ)⁻¹ * v S) := by gcongr
      _ = t * (Qc R p * ρ * (G.mult R p S : ℝ≥0∞) * u S) +
            t⁻¹ * (Qc R p * ρ⁻¹ * (G.mult R p S : ℝ≥0∞) * v S) := by rw [hinv]; ring
      _ ≤ t * (Qa R p * (G.mult R p S : ℝ≥0∞) * u S) +
            t⁻¹ * (Qb R p * (G.mult R p S : ℝ≥0∞) * v S) := by gcongr

end CountableSkeleton

end PricedGrammars
