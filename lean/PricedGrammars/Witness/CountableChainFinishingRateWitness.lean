/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Witness.CountableChainFinishingWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.PolynomialGrowthRate
import PricedGrammars.Classical.NonnegKernel.GenerationMeans

/-!
# The end-mean-one chains have global rate one

On the chain `R_k → ε | ⟨R_{k+1}⟩ | ⟨R_{k+1}⟩⟨R_{k+1}⟩` of
`PricedGrammars.CountableSkeleton.ChainFinishingWitness` at the rows `(1/4, 1/2 − c/(k+5), 1/4 +
c/(k+5))`, `0 ≤ c ≤ 5/2`, the chain mean at `R_k` is `1 + c/(k+5)`. The mean number of nodes `j`
generations below `R_n` is `Π_{i<j} (1 + c/(n+i+5))`: at least one, and at most `((n+j+5)/(n+5))³`,
a polynomial in `j`. So the generation means grow at rate exactly one: the global rate is one at
every rule, for every `c` in the range — in particular at `c = 2`, where the law survives
(`CountableSkeleton.ChainFinishingWitness.isFinishing_endLaw_iff`) and has no bounded Perron vector.

## Main results

* `CountableSkeleton.ChainFinishingWitness.prod_le_pow_three` — the telescoping bound
  `Π_{i<j} (1 + c/(n+i+5)) ≤ ((n+j+5)/(n+5))³` for `0 ≤ c ≤ 3`.
* `CountableSkeleton.ChainFinishingWitness.globalRate_endLaw` — for `0 ≤ c ≤ 5/2`, the global rate
  of the end-mean-one law is one at every rule.

## Modeling decisions

* The global rate is `CountableSkeleton.globalRate`, the growth rate of the row sums of the powers
  of the mean matrix; on a chain those are the products of the chain means
  (`CountableSkeleton.chain_meanMatrix_pow_smul_apply`).

## Scope

A witness fact on one chain grammar (infinitely many rules) at the laws `endLaw c`. The rate is
not shown to be attained or not attained.

## Tags

witness, countable skeleton, chain, global rate, polynomial growth
-/

@[expose] public section

noncomputable section

open Filter Finset

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChainFinishingWitness

/-- **Telescoping bound on the chain-mean products**: for `0 ≤ c ≤ 3`,
`Π_{i<j} (1 + c/(n+i+5)) ≤ ((n+j+5)/(n+5))³`. -/
theorem prod_le_pow_three {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 3) (n j : ℕ) :
    ∏ i ∈ range j, (1 + c / ((n + i : ℕ) + 5 : ℝ)) ≤
      (((n : ℝ) + j + 5) / ((n : ℝ) + 5)) ^ 3 := by
  induction j with
  | zero => simp [div_self (by positivity : (n : ℝ) + 5 ≠ 0)]
  | succ j ih =>
    rw [prod_range_succ]
    have hm : (0 : ℝ) < (n : ℝ) + j + 5 := by positivity
    have hstep : 1 + c / ((n + j : ℕ) + 5 : ℝ) ≤
        (((n : ℝ) + j + 1 + 5) / ((n : ℝ) + j + 5)) ^ 3 := by
      push_cast
      rw [div_pow, le_div_iff₀ (by positivity), add_mul, div_mul_eq_mul_div,
        mul_div_assoc]
      have e : ((n : ℝ) + j + 5) ^ 3 / ((n : ℝ) + j + 5) = ((n : ℝ) + j + 5) ^ 2 := by
        field_simp
      rw [e]
      nlinarith [sq_nonneg ((n : ℝ) + j + 5)]
    calc (∏ i ∈ range j, (1 + c / ((n + i : ℕ) + 5 : ℝ))) * (1 + c / ((n + j : ℕ) + 5 : ℝ))
        ≤ (((n : ℝ) + j + 5) / ((n : ℝ) + 5)) ^ 3 *
            (((n : ℝ) + j + 1 + 5) / ((n : ℝ) + j + 5)) ^ 3 := by
          gcongr
      _ = (((n : ℝ) + ↑(j + 1) + 5) / ((n : ℝ) + 5)) ^ 3 := by
          rw [← mul_pow]
          congr 1
          push_cast
          field_simp
          ring

/-- **The end-mean-one chains have global rate one**: for `0 ≤ c ≤ 5/2` the law `endLaw c` has
global rate one at every rule. -/
theorem globalRate_endLaw {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 5 / 2) (n : ℕ) :
    endChain.globalRate (endLaw c hc0 hc1).rows n = 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  simp_rw [chain_meanMatrix_pow_smul_apply, mul_one, chainMean_endLaw]
  have hprod : ∀ j : ℕ, ∏ i ∈ range j, ENNReal.ofReal (1 + c / ((n + i : ℕ) + 5 : ℝ)) =
      ENNReal.ofReal (∏ i ∈ range j, (1 + c / ((n + i : ℕ) + 5 : ℝ))) := fun j =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity).symm
  simp_rw [hprod]
  refine le_antisymm ?_ ?_
  · refine ENNReal.limsup_rpow_one_div_le_one_of_le_pow (C := 1) (n + 4) 3 fun j => ?_
    refine ENNReal.ofReal_le_ofReal ((prod_le_pow_three hc0 (by linarith) n j).trans ?_)
    rw [one_mul]
    have h5 : (1 : ℝ) ≤ (n : ℝ) + 5 := by linarith [n.cast_nonneg (α := ℝ)]
    calc (((n : ℝ) + j + 5) / ((n : ℝ) + 5)) ^ 3 ≤ ((n : ℝ) + j + 5) ^ 3 := by
          gcongr
          exact div_le_self (by positivity) h5
      _ = ((j : ℝ) + ↑(n + 4) + 1) ^ 3 := by push_cast; ring
  · refine ENNReal.one_le_limsup_rpow_one_div one_pos 0 fun j => ENNReal.ofReal_le_ofReal ?_
    calc 1 / ((j : ℝ) + ((0 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          push_cast
          nlinarith [j.cast_nonneg (α := ℝ)]
      _ ≤ _ := Finset.one_le_prod fun i _ => le_add_of_nonneg_right (by positivity)

end ChainFinishingWitness

end CountableSkeleton

end PricedGrammars
