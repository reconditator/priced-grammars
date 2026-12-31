/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Transpose
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableInfiniteBlockMeanWitness
public import PricedGrammars.Witness.CountableLocalExtinctionCertificateWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Classical.NonnegKernel.LeftInvariantMeasure

/-!
# A witness: light-block without finite block means

On the skeleton `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}` (`k ≥ 0`, infinitely many productions), `d → ε`
under its strictly positive law (`PricedGrammars.CountableSkeleton.InfiniteBlockMeanWitness`), the
block means at `o` vanish from depth `3` on and are infinite at depth `2`. The law is light-block at
`o` in the sense of `CountableSkeleton.IsLightBlock` (block growth rate `0` below the local rate,
bounded column of `o`), yet the global rate at `o` is `∞` and differs from the local rate, and the
taboo measure of `o` at one over the local rate (the left vector of the light-block class) has
infinite total mass. So the one-threshold and summability statements of the light-block class need
finite block means (finitely many productions per rule give them).

The one-rule loop `o → ⟨o⟩` under its only law
(`PricedGrammars.CountableSkeleton.LocalExtinctionCertificateWitness`)
has one production, an irreducible mean matrix `1`, a strictly positive law, and is light-block at
`o` with local rate `1`; it never finishes. So the statement that a light-block law with local rate
at most one finishes (and the cell statement built on it) needs a productive skeleton.

## Main results

* `CountableSkeleton.InfiniteBlockMeanWitness.isLightBlock_law` — light-block at `o`.
* `CountableSkeleton.InfiniteBlockMeanWitness.globalRate_ne_localRate` — `ρ_glob(o) ≠ ρ_loc(o)`.
* `CountableSkeleton.InfiniteBlockMeanWitness.tsum_firstPassageVector_transpose_eq_top` — the
  taboo measure at `1/ρ_loc` has infinite total mass.
* `CountableSkeleton.LocalExtinctionCertificateWitness.loop_isLightBlock_not_isFinishing` — the
  loop: finitely many productions per rule, strictly positive, irreducible, light-block at local
  rate `1`, not productive, not finishing.

## Modeling decisions

* The skeleton and law are those of `PricedGrammars.CountableSkeleton.InfiniteBlockMeanWitness`; the
  skeleton is productive and the law strictly positive; the mean matrix is not irreducible (`d`
  reaches no rule).

## Scope

* The local rate at `o` is bracketed (`(0, 1/2]`), not computed.

## Tags

witness, countable skeleton, light-block, infinite mean, left eigenvector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteBlockMeanWitness

open Rule

/-- The local rate at `o` is positive. Here the law is the one on `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}`,
`d → ε`. -/
theorem localRate_law_ne_zero : skeleton.localRate law.rows o ≠ 0 := by
  rw [localRate_eq]
  intro h0
  have hle := evalENNReal_firstReturnSeries_le_one (skeleton.meanMatrix law.rows) o
  rw [h0, ENNReal.inv_zero] at hle
  have hc : coeff 1 (firstReturnSeries (skeleton.meanMatrix law.rows) o) = 2⁻¹ := by
    rw [firstReturnSeries, coeff_succ_firstPassageSeries, pow_zero, one_mul, meanMatrix_o]
    simp
  have h1 : coeff 1 (firstReturnSeries (skeleton.meanMatrix law.rows) o) * ⊤ ^ 1 ≤
      evalENNReal (firstReturnSeries (skeleton.meanMatrix law.rows) o) ⊤ := by
    rw [evalENNReal_apply]
    exact ENNReal.le_tsum (f := fun n => coeff n (firstReturnSeries _ o) * ⊤ ^ n) 1
  rw [hc, pow_one, ENNReal.mul_top (by simp)] at h1
  exact absurd (h1.trans hle) (by simp)

/-- **The law is light-block at `o`**: block growth rate `0` below the positive local rate, and the
column of `o` is at most `1/2`. Here the law is the one on `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}`,
`d → ε`. -/
theorem isLightBlock_law : skeleton.IsLightBlock law.rows o := by
  refine ⟨?_, ?_⟩
  · rw [← blockGrowthRate_eq, blockGrowthRate_law, ← localRate_eq]
    exact pos_iff_ne_zero.2 localRate_law_ne_zero
  · refine lt_of_le_of_lt (iSup_le fun i => ?_) (by simp : (2⁻¹ : ℝ≥0∞) < ⊤)
    cases i
    · rw [meanMatrix_o]; simp
    · rw [meanMatrix_a_of_ne (by simp)]; exact bot_le
    · rw [meanMatrix_d]; exact bot_le

/-- **The global rate at `o` is not the local rate** (it is `∞`, the local rate at most `1/2`). Here
the law is the one on `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}`, `d → ε`. -/
theorem globalRate_ne_localRate : skeleton.globalRate law.rows o ≠ skeleton.localRate law.rows o :=
  fun h => by
    have := localRate_law_le
    rw [← h, globalRate_law] at this
    exact absurd this (by simp)

/-- **The taboo measure of `o` at one over the local rate has infinite total mass.** Here the law is
the one on `o → ε | ⟨o⟩⟨a⟩`, `a → ⟨d⟩^{2^k}`, `d → ε`. -/
theorem tsum_firstPassageVector_transpose_eq_top :
    ∑' S, (transpose (skeleton.meanMatrix law.rows)).firstPassageVector o
      (skeleton.localRate law.rows o)⁻¹ S = ⊤ := by
  rw [tsum_firstPassageVector_transpose]
  have hz : (skeleton.localRate law.rows o)⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.inv_eq_zero]
    exact ne_top_of_le_ne_top (by simp) localRate_law_le
  have hc : coeff 2 (tabooRowSumSeries (skeleton.meanMatrix law.rows) o) = ⊤ := by
    rw [coeff_tabooRowSumSeries, (pow_succ_smul _ 1 _).2, pow_one, taboo_smul_apply_o,
      taboo_smul_apply_a, mul_one, ENNReal.mul_top (by simp)]
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = coeff 2 (tabooRowSumSeries (skeleton.meanMatrix law.rows) o) *
        (skeleton.localRate law.rows o)⁻¹ ^ 2 := by
        rw [hc, ENNReal.top_mul (pow_ne_zero 2 hz)]
    _ ≤ evalENNReal (tabooRowSumSeries (skeleton.meanMatrix law.rows) o)
        (skeleton.localRate law.rows o)⁻¹ := by
        rw [evalENNReal_apply]
        exact ENNReal.le_tsum
          (f := fun n => coeff n (tabooRowSumSeries _ o) * (skeleton.localRate law.rows o)⁻¹ ^ n) 2

end InfiniteBlockMeanWitness

namespace LocalExtinctionCertificateWitness

/-- **The loop is light-block at local rate one and does not finish**: one production per rule,
a strictly positive law, an irreducible mean matrix, light-block at its rule with local rate `1`,
an unproductive skeleton, and the finishing probabilities are not `1`. -/
theorem loop_isLightBlock_not_isFinishing :
    loop.HasFiniteProductions ∧ IsPositiveLaw loopLaw ∧ (loop.meanMatrix loopLaw.rows).IsIrreducible
        ∧
      loop.IsLightBlock loopLaw.rows () ∧ loop.localRate loopLaw.rows () = 1 ∧
      ¬ loop.Productive ∧ ¬ loop.IsFinishing loopLaw.rows := by
  have hloc : loop.localRate loopLaw.rows () = 1 := by
    rw [localRate_eq, convergenceNorm_eq_apply_of_subsingleton, meanMatrix_loop]
  have hT : taboo (loop.meanMatrix loopLaw.rows) {()} = 0 := by
    funext i j
    rw [taboo_apply_of_mem _ (Subsingleton.elim j () ▸ Set.mem_singleton ())]
    rfl
  refine ⟨fun _ => inferInstance, isPositiveLaw_loopLaw, fun i j => ?_, ⟨?_, ?_⟩, hloc,
    not_productive_loop, fun hfin => ?_⟩
  · refine Relation.TransGen.single ?_
    rw [Subsingleton.elim i (), Subsingleton.elim j (), meanMatrix_loop]
    exact one_ne_zero
  · rw [← localRate_eq, hloc, coeffGrowthRate]
    refine lt_of_le_of_lt (le_of_eq ((Filter.limsup_congr
      (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)).trans (Filter.limsup_const 0)))
      zero_lt_one
    rw [coeff_tabooRowSumSeries, hT, zero_pow (by omega), zero_smul]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact ENNReal.zero_rpow_of_pos (by positivity)
  · refine lt_of_le_of_lt (iSup_le fun i => ?_) (ENNReal.one_lt_top)
    rw [Subsingleton.elim i (), meanMatrix_loop]
  · have hfix : loop.generatingMap loopLaw.rows 0 = 0 := by
      funext R
      rw [generatingMap_apply]
      simp
    have h0 : loop.extinctionVector loopLaw.rows ≤ 0 := OrderHom.lfp_le_fixed _ hfix
    have := congrFun hfin ()
    have h0' := h0 ()
    rw [this] at h0'
    exact absurd h0' (by simp)

end LocalExtinctionCertificateWitness

end CountableSkeleton

end PricedGrammars
