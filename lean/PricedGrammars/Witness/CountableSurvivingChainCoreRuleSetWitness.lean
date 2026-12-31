/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainCoreRuleSet

/-!
# The surviving pass/stop chain inlined onto its start rule: a defective row

The pass/stop chain `R_n → ⟨R_{n+1}⟩ | a` at the law passing with probability `1 − 4^{−(n+1)}`
(`CountableSkeleton.PassStopChainsWitness.survivingLaw`), which survives from `R_0` with
probability in `[2/3, 45/64]`. No production references `R_0`: inlining onto `{R_0}` gives one
rule whose productions are the finite derivations from `R_0` (the paths), each carrying its mass,
and the row mass is the finishing probability, in `[19/64, 1/3]`: the inlined row is defective.

The law fails to finish at threshold rate one: the bounded Collatz–Wielandt number of its mean
matrix is one at every rule (from below through the bounded vector `1/Π_{k<n} p_k`, from above
through the `ℓ∞` spectral radius one), and the probability
that a node of `R_n` has exactly one child, `1 − 4^{−(n+1)}`, tends to one.

## Main results

* `rowMass_survivingLaw` — the row mass at `{R_0}` equals the finishing probabilities.
* `rowMass_survivingLaw_zero_mem`, `rowMass_survivingLaw_zero_lt_one`,
  `unfinishedMass_survivingLaw_zero_mem` — the row mass at `R_0` lies in `[19/64, 1/3]`, below
  one; the unfinished mass in `[2/3, 45/64]`.
* `boundedCollatzWielandt_survivingLaw` — the threshold rate `ρ_1c` is one at every rule.
* `survivingLaw_rows_true`, `tendsto_survivingLaw_rows_true` — the one-child probability at
  `R_n` is `1 − 4^{−(n+1)}`, tending to one.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The row of the inlined grammar** is read through `CountableSkeleton.derivationEquivBlock`
  (the blocks at `{R_0}` are the derivations, with their mass by
  `CountableSkeleton.derivMass_derivationToBlock`) and
  `CountableSkeleton.rowMass_eq_extinctionVector_of_mult_eq_zero`.
* **The one-child probability** at `R_n` is the probability of the production `true`, the only
  production with a child (exactly one, at `R_{n+1}`).

## Scope

This module is a witness: one hand-built law on one chain grammar with infinitely many rules;
nothing here is a result about every admissible grammar. The finishing probability is bracketed,
not computed.

## Tags

witness, countable skeleton, chain grammar, core rule set, row mass, threshold rate, survival
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingChainCoreRuleSetWitness

open PassStopChainsWitness

/-- **The row mass at `{R_0}` of the surviving law on the pass/stop chain equals the finishing
probabilities**: the blocks at `{R_0}` are the finite derivations. -/
theorem rowMass_survivingLaw :
    passStop.rowMass survivingLaw.rows {0} = passStop.extinctionVector survivingLaw.rows :=
  rowMass_eq_extinctionVector_of_mult_eq_zero (fun R p => chain_mult_eq_zero_of_mem _ R p) _

/-- **The unfinished mass at `R_0`** of the surviving law on the pass/stop chain, inlined onto
`{R_0}`, lies in `[2/3, 45/64]`. -/
theorem unfinishedMass_survivingLaw_zero_mem :
    ENNReal.ofReal (2 / 3) ≤ passStop.unfinishedMass survivingLaw.rows {0} 0 ∧
      passStop.unfinishedMass survivingLaw.rows {0} 0 ≤ ENNReal.ofReal (45 / 64) := by
  rw [unfinishedMass, rowMass_survivingLaw]
  exact ⟨two_thirds_le_one_sub_extinctionVector, one_sub_extinctionVector_le⟩

/-- **The row mass at `R_0`** of the surviving law on the pass/stop chain, inlined onto `{R_0}`,
lies in `[19/64, 1/3]`. -/
theorem rowMass_survivingLaw_zero_mem :
    ENNReal.ofReal (19 / 64) ≤ passStop.rowMass survivingLaw.rows {0} 0 ∧
      passStop.rowMass survivingLaw.rows {0} 0 ≤ ENNReal.ofReal (1 / 3) := by
  obtain ⟨hlo, hhi⟩ := unfinishedMass_survivingLaw_zero_mem
  have hle := rowMass_le_one survivingLaw {0} 0
  have hrm := rowMass_add_unfinishedMass survivingLaw {0} 0
  set r := passStop.rowMass survivingLaw.rows {0} 0
  set u := passStop.unfinishedMass survivingLaw.rows {0} 0
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hu : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self hrm)
  have hreal : r.toReal + u.toReal = 1 := by
    rw [← ENNReal.toReal_add hr hu, hrm, ENNReal.toReal_one]
  rw [← ENNReal.ofReal_toReal hu, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hhi
  rw [← ENNReal.ofReal_toReal hu, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hlo
  rw [← ENNReal.ofReal_toReal hr]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- **The inlined row at `R_0` of the surviving law on the pass/stop chain is defective**: its mass
is below one. -/
theorem rowMass_survivingLaw_zero_lt_one : passStop.rowMass survivingLaw.rows {0} 0 < 1 :=
  rowMass_survivingLaw_zero_mem.2.trans_lt (by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))

/-- **The one-child probability at `R_n`** of the surviving law on the pass/stop chain is
`1 − 4^{−(n+1)}`. -/
theorem survivingLaw_rows_true (n : ℕ) :
    survivingLaw.rows n true = ENNReal.ofReal (1 - ((4 : ℝ) ^ (n + 1))⁻¹) :=
  rfl

/-- **The one-child probabilities of the surviving law on the pass/stop chain tend to one.** -/
theorem tendsto_survivingLaw_rows_true :
    Tendsto (fun n => survivingLaw.rows n true) atTop (𝓝 1) := by
  simp only [survivingLaw_rows_true]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.tendsto_ofReal ?_
  have h4 : Tendsto (fun n : ℕ => ((4 : ℝ) ^ (n + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 4)).comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.sub h4

/-- The chain mean of the surviving law on the pass/stop chain at `R_n` is positive and finite; it
equals the pass probability at `R_n`
(`CountableSkeleton.PassStopChainsWitness.chainMean_survivingLaw`). -/
theorem chainMean_survivingLaw_pos_ne_top (n : ℕ) :
    chainMean (fun _ b => b.toNat) survivingLaw.rows n ≠ 0 ∧
      chainMean (fun _ b => b.toNat) survivingLaw.rows n ≠ ⊤ := by
  rw [survivingLaw, chainMean_passLaw]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))

/-- **The threshold rate of the surviving law on the pass/stop chain is one at every rule**, by a
comparison with the bounded vector `1/Π_{k<n} p_k`, `p_k` the pass probability at `R_k`, and the
mean matrix's `ℓ∞` spectral radius one.
-/
theorem boundedCollatzWielandt_survivingLaw (n : ℕ) :
    passStop.boundedCollatzWielandt survivingLaw.rows n = 1 := by
  rw [boundedCollatzWielandt_eq]
  set M := passStop.meanMatrix survivingLaw.rows
  set mn := chainMean (fun _ b => b.toNat) survivingLaw.rows
  have hP0 : ∀ k, ∏ i ∈ range k, mn i ≠ 0 := fun k =>
    prod_ne_zero_iff.mpr fun i _ => (chainMean_survivingLaw_pos_ne_top i).1
  have hPt : ∀ k, ∏ i ∈ range k, mn i ≠ ⊤ := fun k =>
    ENNReal.prod_ne_top fun i _ => (chainMean_survivingLaw_pos_ne_top i).2
  refine le_antisymm ?_ ?_
  · have hnorm : M.linftyNorm ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun k => ?_)
      have h := chain_tsum_meanMatrix_pow_apply (k := fun _ b => b.toNat) survivingLaw.rows 1 k
      rw [pow_one, prod_range_one, add_zero] at h
      rw [h, survivingLaw, chainMean_passLaw, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
    calc M.boundedCollatzWielandt n ≤ M.lowerRowGrowthRate n :=
          NonnegKernel.boundedCollatzWielandt_le_lowerRowGrowthRate M n
      _ ≤ M.rowGrowthRate n := NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate M n
      _ ≤ M.boundedSpectralRadius := NonnegKernel.rowGrowthRate_le_boundedSpectralRadius M n
      _ = 1 := by
          rw [NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius hnorm]
          exact linftySpectralRadius_survivingLaw
  · refine NonnegKernel.le_boundedCollatzWielandt (u := fun k => (∏ i ∈ range k, mn i)⁻¹)
      ?_ (ENNReal.inv_ne_zero.mpr (hPt n)) fun k => ?_
    · refine ne_top_of_le_ne_top (b := (ENNReal.ofReal (2 / 3))⁻¹) (by simp) (iSup_le fun k => ?_)
      exact ENNReal.inv_le_inv.mpr (two_thirds_le_prod k)
    · rw [one_smul, chain_meanMatrix_smul_apply, prod_range_succ,
        ENNReal.mul_inv (Or.inl (hP0 k)) (Or.inl (hPt k)), ← mul_assoc, mul_comm (mn k),
        mul_assoc, ENNReal.mul_inv_cancel (chainMean_survivingLaw_pos_ne_top k).1
          (chainMean_survivingLaw_pos_ne_top k).2, mul_one]

end SurvivingChainCoreRuleSetWitness

end CountableSkeleton

end PricedGrammars

end
