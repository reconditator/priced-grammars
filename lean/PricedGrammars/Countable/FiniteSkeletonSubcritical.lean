/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Solver.ExpectedChargeCertificates

/-!
# Subcritical survival read on a finite law

On a finite skeleton `G` and a proper law `Q`, the subcritical survival law has two
proofs: the finite one on the derivation tails (`Skeleton.tendsto_tsum_lt_height_rowsLaw_div_pow`,
`Skeleton.tsum_lt_height_rowsLaw_le_and_isTheta`, through the offspring system) and the countable
one on class D (`PricedGrammars.CountableSkeleton.subcritical_survival_of_isDoeblin`,
`PricedGrammars.CountableSkeleton.IsClassD.subcritical_survival_rate`), read at the law
`G.toProperLaw Q hQ` on `G.toCountableSkeleton`. This module identifies the objects the two
speak about: the tree-system iterates, the survival probabilities `1 − T^n(0)`, the scaled Perron
projections `⟨u, 1 − T^n(0)⟩ / ρ^n` and their infimum, the constant of both laws.

## Main results

* `PricedGrammars.Skeleton.one_sub_generatingMap_iterate_zero_toProperLaw` — the survival
  probabilities `1 − T^n(0)(R)` agree.
* `PricedGrammars.Skeleton.tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw`,
  `PricedGrammars.Skeleton.iInf_tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw` —
  for nonnegative `u` and `ρ > 0`, the scaled projections and their infimum agree.

All at a proper law; no spectral hypothesis.

## Modeling decisions

* The countable law is `G.toProperLaw Q hQ`, whose rows are `ofReal ∘ Q`; vectors and the
  radius are read through `ENNReal.ofReal`. Nothing forms or changes a row.
* The finite survival probability is the tree-system form `1 − T_Q^n(0)(R)`; its identity with the
  derivation tail `Q_R(height > n)` at `ρ(M_Q) < 1` is the finite library's
  `Skeleton.toReal_tsum_lt_height_rowsLaw` with
  `Skeleton.generatingMap_eq_evalReal_offspringSystem`.

## Scope

* The subcritical survival theorems themselves are not restated: both proofs stand. Reading the
  countable law on a finite law goes through the Perron data carried to the countable mean matrix
  (`NonnegKernel.exists_boundedPerronVector_ofMatrix`,
  `NonnegKernel.transpose_ofMatrix_smul_ofReal`, `Matrix.IsPrimitive.exists_isDoeblin_ofMatrix`
  with `Skeleton.meanMatrix_toCountableSkeleton`); that reading is not stated here.
* The finite theorems are stated at an irreducible mean matrix, periodic ones included, where
  no countable statement is read here; the countable law says more at a primitive one (the two-sided
  bound for every `n`, the convergence uniform in the rule).

## Tags

subcritical, survival probability, finite skeleton, countable skeleton, bridge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The survival probabilities agree**: on a skeleton, at a proper law, the mass
not finished by depth `n` on the countable skeleton, `1 − T^n(0)(R)`, is the finite one read in
`[0, ∞]`. -/
theorem one_sub_generatingMap_iterate_zero_toProperLaw {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (n : ℕ) (R : V) :
    1 - ((G.toCountableSkeleton).generatingMap (G.toProperLaw Q hQ).rows)^[n] 0 R =
      ENNReal.ofReal (1 - (G.generatingMap Q)^[n] 0 R) := by
  rw [generatingMap_iterate_zero_toProperLaw hQ n,
    ENNReal.ofReal_sub _ (CertifiedDecisions.generatingMap_iterate_le_mass hQ n R).1,
    ENNReal.ofReal_one]

/-- **The scaled projections agree**: on a skeleton, at a proper law, for a
nonnegative `u` and `ρ > 0`, the projection `⟨u, 1 − T^n(0)⟩ / ρ^n` on the countable skeleton (at
`ofReal ∘ u` and `ofReal ρ`) is the finite one read in `[0, ∞]`. -/
theorem tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {u : V → ℝ} (hu : ∀ R, 0 ≤ u R) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) :
    (∑' R, ENNReal.ofReal (u R) *
        (1 - ((G.toCountableSkeleton).generatingMap (G.toProperLaw Q hQ).rows)^[n] 0 R)) /
        ENNReal.ofReal ρ ^ n =
      ENNReal.ofReal ((∑ R, u R * (1 - (G.generatingMap Q)^[n] 0 R)) / ρ ^ n) := by
  have hy0 : ∀ R, 0 ≤ 1 - (G.generatingMap Q)^[n] 0 R := fun R =>
    sub_nonneg.mpr (generatingMap_iterate_zero_le_one hQ n R)
  simp only [one_sub_generatingMap_iterate_zero_toProperLaw hQ n]
  have hsum : ∑ R, ENNReal.ofReal (u R) * ENNReal.ofReal (1 - (G.generatingMap Q)^[n] 0 R) =
      ENNReal.ofReal (∑ R, u R * (1 - (G.generatingMap Q)^[n] 0 R)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ => mul_nonneg (hu R) (hy0 R)]
    exact Finset.sum_congr rfl fun R _ => (ENNReal.ofReal_mul (hu R)).symm
  rw [tsum_fintype, hsum, ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_div_of_pos (pow_pos hρ n)]

/-- **The subcritical constants agree**: on a skeleton, at a proper law, for a nonnegative `u` and
`ρ > 0`, the infimum over `n` of the scaled projections on the countable skeleton is the finite
infimum `⨅ n, ⟨u, 1 − T^n(0)⟩ / ρ^n` read in `[0, ∞]`. -/
theorem iInf_tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {u : V → ℝ} (hu : ∀ R, 0 ≤ u R) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (⨅ n, (∑' R, ENNReal.ofReal (u R) *
        (1 - ((G.toCountableSkeleton).generatingMap (G.toProperLaw Q hQ).rows)^[n] 0 R)) /
        ENNReal.ofReal ρ ^ n) =
      ENNReal.ofReal (⨅ n, (∑ R, u R * (1 - (G.generatingMap Q)^[n] 0 R)) / ρ ^ n) := by
  rw [ENNReal.ofReal_iInf]
  exact iInf_congr fun n =>
    tsum_mul_one_sub_generatingMap_iterate_zero_div_pow_toProperLaw hQ hu hρ n

end Skeleton

end PricedGrammars
