/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainOutcomes
public import PricedGrammars.Witness.RecursiveMarkovChainOutcomeWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CutTableDerivations
import PricedGrammars.Countable.RecursiveMarkovChainConditionedTotals

/-!
# The two-outlet chain conditioned on its outlet: expected sizes `26` and `17`

On the two-outlet chain of `RecursiveMarkovChain.TwoOutletWitness.chain` (inlet `e`, call vertices
`c`, `c₂`, outlets `x₁`, `x₂`), the chain conditioned on its outlet lives on the eight pairs of
positive outcome probability: `(e, xᵢ)`, `(c, xᵢ)`, `(c₂, xᵢ)` and `(xᵢ, xᵢ)`. Its mean matrix is
the mean matrix of the conditioned rows on the whole outcome skeleton: from `(e, x₁)` to
`(c, x₁)`, `(x₁, x₁)` with weights `2/3`, `1/3`; from `(c, x₁)` to `(e, x₁)`, `(c₂, x₁)`,
`(e, x₂)`, `(x₁, x₁)`, each with weight `1/2`; from `(c₂, x₁)` to `(e, x₁)`, `(x₁, x₁)`; from
`(e, x₂)` to `(c, x₂)`, `(x₂, x₂)` with weights `1/3`, `2/3`; from `(c, x₂)` to `(e, x₁)`,
`(c₂, x₂)`; from `(c₂, x₂)` to `(e, x₂)`, `(x₂, x₂)`; none from an outlet pair. The expected sizes
solve `size = 1 + M·size` there: `(26, 37, 28, 1)` at `(e, c, c₂, x₁)` conditioned on `x₁` and
`(17, 46, 19, 1)` at `(e, c, c₂, x₂)` conditioned on `x₂`.

## Main definitions

* `RecursiveMarkovChain.TwoOutletWitness.conditionedSizeTable` — the eight expected sizes.

## Main results

* `RecursiveMarkovChain.TwoOutletWitness.expectedSize_outletConditionedLaw_entry` — the expected
  sizes of the chain conditioned on its outlet are `26` from `(e, x₁)` and `17` from `(e, x₂)`.
* `RecursiveMarkovChain.TwoOutletWitness.kernel_entry_first`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_call_first`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_call_second_first`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_outlet_first`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_entry_second`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_call_first_second`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_call_second_second`,
  `RecursiveMarkovChain.TwoOutletWitness.kernel_outlet_second` — the conditioned mean matrix at
  the eight pairs, acting on any vector.
* `RecursiveMarkovChain.TwoOutletWitness.mem_positive_pairs` — every pair of positive outcome
  probability is one of those eight.
* `RecursiveMarkovChain.TwoOutletWitness.expectedSize_le_conditionedSizeTable` — the table is a
  supersolution, so it bounds the expected sizes.

## Modeling decisions

* **The law** is `RecursiveMarkovChain.outletConditionedLaw` (both outlets at once, on the pairs of
  positive outcome probability); its expected size is the potential of its mean matrix at one.
* **The kernel** is computed on the whole outcome skeleton through
  `CountableSkeleton.meanMatrix_tableConditionedLawOn_smul`; coefficients are `ℝ≥0` numbers read in
  `[0, ∞]`.
* **The values** come from the table as an upper bound (a supersolution) and from the eight
  equations `size = 1 + M·size`, solved in `ℝ` once the sizes are known to be finite.

## Scope

A witness: one chain. The six other expected sizes are proved in the course of the proof but not
stated.

## Tags

witness, recursive Markov chain, conditioned law, expected size, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace TwoOutletWitness

open CountableSkeleton

/-- The tree total of the outcome table at the pairs of the outlet part. Here the chain is the
two-outlet chain. -/
theorem outcomeTotal_table :
    chain.outcomeTotal (chain.pair 0 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 0 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 1 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 1 (some 4)) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 2 (some 3)) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 2 (some 4)) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
    chain.outcomeTotal (chain.pair 3 (some 3)) = 1 ∧
    chain.outcomeTotal (chain.pair 4 (some 4)) = 1 ∧
    chain.outcomeTotal (chain.pair 3 (some 4)) = 0 ∧
    chain.outcomeTotal (chain.pair 4 (some 3)) = 0 := by
  obtain ⟨h03, h04, h13, h14, h23, h24⟩ := outcomeTotal_values
  refine ⟨h03, h04, h13, h14, h23, h24, outcomeTotal_pair_self rfl, outcomeTotal_pair_self rfl,
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl) ?_,
    outcomeTotal_outlet_of_ne (by rw [pair_fst]; rfl) ?_⟩
  · rw [pair_fst, pair_snd_some (mem_outlets_four _)]; decide
  · rw [pair_fst, pair_snd_some (mem_outlets_three _)]; decide

/-- Arithmetic of coerced `ℝ≥0` coefficients in `[0, ∞]`. -/
theorem coe_mul_div_coe (a b c : ℝ≥0) (hc : c ≠ 0) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞) / (c : ℝ≥0∞) = ((a * b / c : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div hc, ENNReal.coe_mul]

/-- Arithmetic of coerced `ℝ≥0` coefficients in `[0, ∞]`. -/
theorem coe_div_coe (a c : ℝ≥0) (hc : c ≠ 0) :
    (a : ℝ≥0∞) / (c : ℝ≥0∞) = ((a / c : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_div hc]

/-- The conditioned mean matrix at `(e, x₁)`. Here the chain is the two-outlet chain. -/
theorem kernel_entry_first (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 0 (some 3)) =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 1 (some 3)) +
        ((1 / 3 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 3 (some 3)) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_ordinary _ _ (by rw [pair_fst]; rfl), tsum_fintype,
    Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_three _)]
  rw [h03, h13, h23, h33, h43, ← ENNReal.coe_one, ← ENNReal.coe_zero]
  simp (disch := norm_num) only [show chain.transition 0 = entryRow from rfl, entryRow_apply,
    coe_mul_div_coe]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The conditioned mean matrix at `(e, x₂)`. Here the chain is the two-outlet chain. -/
theorem kernel_entry_second (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 0 (some 4)) =
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 1 (some 4)) +
        ((2 / 3 : ℝ≥0) : ℝ≥0∞) * Y (chain.pair 4 (some 4)) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_ordinary _ _ (by rw [pair_fst]; rfl), tsum_fintype,
    Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_four _)]
  rw [h04, h14, h24, h34, h44, ← ENNReal.coe_one, ← ENNReal.coe_zero]
  simp (disch := norm_num) only [show chain.transition 0 = entryRow from rfl, entryRow_apply,
    coe_mul_div_coe]
  simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- The conditioned mean matrix at `(c, x₁)`. Here the chain is the two-outlet chain. -/
theorem kernel_call_first (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 1 (some 3)) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (Y (chain.pair 0 (some 3)) + Y (chain.pair 2 (some 3))) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (Y (chain.pair 0 (some 4)) + Y (chain.pair 3 (some 3))) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_three _)]; simp), tsum_fintype, Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_three _), mem_outlets_iff,
    show chain.inlet 1 = 0 from rfl, show ∀ w, chain.returnVertex 1 w =
      if (1 : Fin 5) = 1 then (if w = 3 then 2 else 3) else w from fun _ => rfl]
  simp only [Fin.reduceEq, Fin.isValue, true_or, or_true, or_self,
    ↓reduceIte, zero_mul, ENNReal.zero_div, zero_add, one_mul]
  rw [h03, h04, h13, h23, h33, ← ENNReal.coe_one, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  simp (disch := norm_num) only [coe_div_coe]
  norm_num

/-- The conditioned mean matrix at `(c₂, x₁)`. Here the chain is the two-outlet chain. -/
theorem kernel_call_second_first (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 2 (some 3)) =
      Y (chain.pair 0 (some 3)) + Y (chain.pair 3 (some 3)) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_three _)]; simp), tsum_fintype, Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_three _), mem_outlets_iff,
    show chain.inlet 2 = 0 from rfl, show ∀ w, chain.returnVertex 2 w =
      if (2 : Fin 5) = 1 then (if w = 3 then 2 else 3) else w from fun _ => rfl]
  simp only [Fin.reduceEq, Fin.isValue, true_or, or_true, or_self,
    ↓reduceIte, zero_mul, ENNReal.zero_div, zero_add, one_mul]
  simp only [h03, h04, h23, h33, h43, mul_zero, zero_mul,
    ENNReal.zero_div, add_zero, ← ENNReal.coe_one, ← ENNReal.coe_mul]
  simp (disch := norm_num) only [coe_div_coe]
  norm_num

/-- The conditioned mean matrix at `(x₁, x₁)`. Here the chain is the two-outlet chain. -/
theorem kernel_outlet_first (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 3 (some 3)) = 0 :=
  meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl)

/-- The conditioned mean matrix at `(c, x₂)`. Here the chain is the two-outlet chain. -/
theorem kernel_call_first_second (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 1 (some 4)) =
      Y (chain.pair 0 (some 3)) + Y (chain.pair 2 (some 4)) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_four _)]; simp), tsum_fintype, Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_four _), mem_outlets_iff,
    show chain.inlet 1 = 0 from rfl, show ∀ w, chain.returnVertex 1 w =
      if (1 : Fin 5) = 1 then (if w = 3 then 2 else 3) else w from fun _ => rfl]
  simp only [Fin.reduceEq, Fin.isValue, true_or, or_true, or_self,
    ↓reduceIte, zero_mul, ENNReal.zero_div, zero_add, one_mul]
  simp only [h03, h04, h14, h24, h34, mul_zero, zero_mul,
    ENNReal.zero_div, add_zero, ← ENNReal.coe_mul]
  simp (disch := norm_num) only [coe_div_coe]
  norm_num

/-- The conditioned mean matrix at `(c₂, x₂)`. Here the chain is the two-outlet chain. -/
theorem kernel_call_second_second (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 2 (some 4)) =
      Y (chain.pair 0 (some 4)) + Y (chain.pair 4 (some 4)) := by
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, h34, h43⟩ := outcomeTotal_table
  rw [meanMatrix_dualRows_smul_call _ _ (by rw [pair_fst]; rfl)
    (by rw [pair_snd_some (mem_outlets_four _)]; simp), tsum_fintype, Fin.sum_univ_five]
  simp only [pair_fst, pair_snd_some (mem_outlets_four _), mem_outlets_iff,
    show chain.inlet 2 = 0 from rfl, show ∀ w, chain.returnVertex 2 w =
      if (2 : Fin 5) = 1 then (if w = 3 then 2 else 3) else w from fun _ => rfl]
  simp only [Fin.reduceEq, Fin.isValue, true_or, or_true, or_self,
    ↓reduceIte, zero_mul, ENNReal.zero_div, zero_add, one_mul]
  simp only [h03, h04, h24, h44, h34, mul_zero, zero_mul,
    ENNReal.zero_div, zero_add, ← ENNReal.coe_one, ← ENNReal.coe_mul]
  simp (disch := norm_num) only [coe_div_coe]
  norm_num

/-- The conditioned mean matrix at `(x₂, x₂)`. Here the chain is the two-outlet chain. -/
theorem kernel_outlet_second (Y : chain.OutcomePair → ℝ≥0∞) :
    (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        (chain.pair 4 (some 4)) = 0 :=
  meanMatrix_dualRows_smul_outlet _ _ (by rw [pair_fst]; rfl)

/-! ### The expected sizes -/

/-- The pair `(e, x₁)` has positive outcome probability. Here the chain is the two-outlet chain. -/
theorem outcomeTotal_pos_entry_first : 0 < chain.outcomeTotal (chain.pair 0 (some 3)) := by
  rw [outcomeTotal_table.1]; norm_num

/-- The pair `(e, x₂)` has positive outcome probability. Here the chain is the two-outlet chain. -/
theorem outcomeTotal_pos_entry_second : 0 < chain.outcomeTotal (chain.pair 0 (some 4)) := by
  rw [outcomeTotal_table.2.1]; norm_num

/-- Every pair of positive outcome probability of the two-outlet chain is one of eight: the six
pairs `(v, x)` with `v ∈ {e, c, c₂}` and an outlet `x`, and the two pairs `(x, x)` of an outlet. -/
theorem mem_positive_pairs {R : chain.OutcomePair} (hpos : 0 < chain.outcomeTotal R) :
    R = chain.pair 0 (some 3) ∨ R = chain.pair 1 (some 3) ∨ R = chain.pair 2 (some 3) ∨
      R = chain.pair 3 (some 3) ∨ R = chain.pair 0 (some 4) ∨
      R = chain.pair 1 (some 4) ∨ R = chain.pair 2 (some 4) ∨
      R = chain.pair 4 (some 4) := by
  obtain ⟨⟨v, o⟩, ho⟩ := R
  obtain ⟨-, -, -, -, -, -, -, -, h34, h43⟩ := outcomeTotal_table
  cases o with
  | none => exact absurd (outcomeTotal_noReturn rfl) (ne_of_gt hpos)
  | some x =>
    have hR : (⟨(v, some x), ho⟩ : chain.OutcomePair) = chain.pair v (some x) :=
      (pair_of_isOutcome ho).symm
    rw [hR] at hpos ⊢
    rcases mem_outlets_iff.1 ho with rfl | rfl
    · match v with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 4 => exact absurd h43 (ne_of_gt hpos)
    · match v with
      | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | 3 => exact absurd h34 (ne_of_gt hpos)
      | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- The candidate expected sizes of the two-outlet chain conditioned on its outlet:
`(26, 37, 28, 1)` at `(e, c, c₂, x₁)` conditioned on `x₁` and `(17, 46, 19, 1)` at `(e, c, c₂, x₂)`
conditioned on `x₂`; zero elsewhere. -/
def conditionedSizeTable : Fin 5 → Option (Fin 5) → ℝ≥0
  | v, some 3 => ![26, 37, 28, 1, 0] v
  | v, some 4 => ![17, 46, 19, 0, 1] v
  | _, _ => 0

/-- The table read at a pair `(v, x₁)`. Here the pairs are those of the two-outlet chain. -/
theorem conditionedSizeTable_pair_three (v : Fin 5) :
    conditionedSizeTable (chain.pair v (some 3)).1.1 (chain.pair v (some 3)).1.2 =
      conditionedSizeTable v (some 3) := by
  rw [pair_fst, pair_snd_some (mem_outlets_three _)]

/-- The table read at a pair `(v, x₂)`. Here the pairs are those of the two-outlet chain. -/
theorem conditionedSizeTable_pair_four (v : Fin 5) :
    conditionedSizeTable (chain.pair v (some 4)).1.1 (chain.pair v (some 4)).1.2 =
      conditionedSizeTable v (some 4) := by
  rw [pair_fst, pair_snd_some (mem_outlets_four _)]

/-- The mean matrix of the two-outlet chain conditioned on its outlet is the conditioned mean matrix
on the whole outcome skeleton. -/
theorem meanMatrix_outletConditionedLaw_smul (Y : chain.OutcomePair → ℝ≥0∞)
    (R : {R | 0 < chain.outcomeTotal R}) :
    ((chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).meanMatrix
        chain.outletConditionedLaw.rows • fun S => Y S.1) R =
      (chain.outcomeSkeleton.meanMatrix
        (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • Y)
        R.1 :=
  meanMatrix_tableConditionedLawOn_smul _ _ Y R

/-- The table is a supersolution of `size = 1 + M·size`, so it bounds the expected sizes of the
two-outlet chain conditioned on its outlet. -/
theorem expectedSize_le_conditionedSizeTable :
    (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
        chain.outletConditionedLaw.rows ≤
      fun R => ((conditionedSizeTable R.1.1.1 R.1.1.2 : ℝ≥0) : ℝ≥0∞) := by
  refine NonnegKernel.potential_le_of_le _ fun R => ?_
  rw [Pi.add_apply, Pi.one_apply,
    meanMatrix_outletConditionedLaw_smul
      (fun S => ((conditionedSizeTable S.1.1 S.1.2 : ℝ≥0) : ℝ≥0∞)) R]
  rcases mem_positive_pairs R.2 with h | h | h | h | h | h | h | h <;> rw [h] <;>
    simp only [kernel_entry_first, kernel_call_first, kernel_call_second_first,
      kernel_outlet_first, kernel_entry_second, kernel_call_first_second,
      kernel_call_second_second, kernel_outlet_second, conditionedSizeTable_pair_three,
      conditionedSizeTable_pair_four] <;>
    simp only [conditionedSizeTable, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_cast <;> norm_num

/-- **The expected sizes of the two-outlet chain conditioned on its outlet**: `26` from `(e, x₁)`
and `17` from `(e, x₂)`. -/
theorem expectedSize_outletConditionedLaw_entry :
    (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
        chain.outletConditionedLaw.rows ⟨chain.pair 0 (some 3), outcomeTotal_pos_entry_first⟩ =
      26 ∧
    (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
        chain.outletConditionedLaw.rows ⟨chain.pair 0 (some 4), outcomeTotal_pos_entry_second⟩ =
      17 := by
  classical
  set Sz := (chain.outcomeSkeleton.componentSkeleton {R | 0 < chain.outcomeTotal R}).expectedSize
    chain.outletConditionedLaw.rows with hSz
  have hpot : ∀ R, Sz R = 1 + ((chain.outcomeSkeleton.componentSkeleton
      {R | 0 < chain.outcomeTotal R}).meanMatrix chain.outletConditionedLaw.rows • Sz) R :=
    fun R => congrFun (NonnegKernel.potential_eq _ 1) R
  obtain ⟨S, hS⟩ : ∃ S : chain.OutcomePair → ℝ≥0∞,
      S = fun P => if h : 0 < chain.outcomeTotal P then Sz ⟨P, h⟩ else 0 := ⟨_, rfl⟩
  have hSP : ∀ P (hP : 0 < chain.outcomeTotal P), S P = Sz ⟨P, hP⟩ := fun P hP => by
    rw [hS]; exact dif_pos hP
  have hSS : Sz = fun R => S R.1 := funext fun R => (hSP R.1 R.2).symm
  have heq : ∀ P (hP : 0 < chain.outcomeTotal P), S P = 1 + (chain.outcomeSkeleton.meanMatrix
      (chain.outcomeSkeleton.fixedPointDualRows chain.outcomeTable chain.outcomeTotal) • S) P := by
    intro P hP
    have h := hpot ⟨P, hP⟩
    rw [hSS] at h
    rw [← meanMatrix_outletConditionedLaw_smul S ⟨P, hP⟩]
    exact h
  have hle : ∀ P (hP : 0 < chain.outcomeTotal P),
      S P ≤ ((conditionedSizeTable P.1.1 P.1.2 : ℝ≥0) : ℝ≥0∞) := fun P hP => by
    rw [hSP P hP]
    exact expectedSize_le_conditionedSizeTable ⟨P, hP⟩
  obtain ⟨h03, h04, h13, h14, h23, h24, h33, h44, -, -⟩ := outcomeTotal_table
  have p03 : 0 < chain.outcomeTotal (chain.pair 0 (some 3)) := by rw [h03]; norm_num
  have p13 : 0 < chain.outcomeTotal (chain.pair 1 (some 3)) := by rw [h13]; norm_num
  have p23 : 0 < chain.outcomeTotal (chain.pair 2 (some 3)) := by rw [h23]; norm_num
  have p33 : 0 < chain.outcomeTotal (chain.pair 3 (some 3)) := by rw [h33]; norm_num
  have p04 : 0 < chain.outcomeTotal (chain.pair 0 (some 4)) := by rw [h04]; norm_num
  have p14 : 0 < chain.outcomeTotal (chain.pair 1 (some 4)) := by rw [h14]; norm_num
  have p24 : 0 < chain.outcomeTotal (chain.pair 2 (some 4)) := by rw [h24]; norm_num
  have p44 : 0 < chain.outcomeTotal (chain.pair 4 (some 4)) := by rw [h44]; norm_num
  have e03 := heq _ p03
  have e13 := heq _ p13
  have e23 := heq _ p23
  have e33 := heq _ p33
  have e04 := heq _ p04
  have e14 := heq _ p14
  have e24 := heq _ p24
  have e44 := heq _ p44
  rw [kernel_entry_first] at e03
  rw [kernel_call_first] at e13
  rw [kernel_call_second_first] at e23
  rw [kernel_outlet_first, add_zero] at e33
  rw [kernel_entry_second] at e04
  rw [kernel_call_first_second] at e14
  rw [kernel_call_second_second] at e24
  rw [kernel_outlet_second, add_zero] at e44
  have f03 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p03)
  have f13 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p13)
  have f23 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p23)
  have f04 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p04)
  have f14 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p14)
  have f24 := ne_top_of_le_ne_top ENNReal.coe_ne_top (hle _ p24)
  rw [← hSP _ outcomeTotal_pos_entry_first, ← hSP _ outcomeTotal_pos_entry_second]
  clear hSP hSS hS hle heq hpot
  generalize S (chain.pair 0 (some 3)) = a1 at *
  generalize S (chain.pair 1 (some 3)) = a2 at *
  generalize S (chain.pair 2 (some 3)) = a3 at *
  generalize S (chain.pair 3 (some 3)) = a4 at *
  generalize S (chain.pair 0 (some 4)) = b1 at *
  generalize S (chain.pair 1 (some 4)) = b2 at *
  generalize S (chain.pair 2 (some 4)) = b3 at *
  generalize S (chain.pair 4 (some 4)) = b4 at *
  subst e33 e44
  lift a1 to ℝ≥0 using f03
  lift a2 to ℝ≥0 using f13
  lift a3 to ℝ≥0 using f23
  lift b1 to ℝ≥0 using f04
  lift b2 to ℝ≥0 using f14
  lift b3 to ℝ≥0 using f24
  norm_cast at e03 e13 e23 e04 e14 e24 ⊢
  have r03 := congrArg NNReal.toReal e03
  have r13 := congrArg NNReal.toReal e13
  have r23 := congrArg NNReal.toReal e23
  have r04 := congrArg NNReal.toReal e04
  have r14 := congrArg NNReal.toReal e14
  have r24 := congrArg NNReal.toReal e24
  push_cast at r03 r13 r23 r04 r14 r24
  have hA : (a1 : ℝ) = 26 := by linarith
  have hB : (b1 : ℝ) = 17 := by linarith
  exact ⟨NNReal.eq (by rw [hA]; norm_num), NNReal.eq (by rw [hB]; norm_num)⟩

end TwoOutletWitness

end RecursiveMarkovChain

end PricedGrammars
