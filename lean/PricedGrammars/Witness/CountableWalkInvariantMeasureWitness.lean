/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FlowsAndUses
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# The symmetric binary walk: tree-law visitation is not unique below global rate one

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩`
(`n ∈ ℤ`) at the walk-family law `(mw, pw) = (4/5, 1/2)`, the row `(3/5, 1/10, 1/5, 1/10)` at
every level. Its mean matrix is `M(n, n ± 1) = 2/5`, symmetric, with row sums `4/5` (`ρ_∞ = 4/5`),
so the expected size is `5` from every rule and the tree-law visitation from every start is finite.
Yet `ϰ(n) = 2^n` is a finite invariant measure (and, `M` being symmetric, a harmonic function): the
visitation equation `v = 𝟙_s + Mᵀ v` has the solutions `Gr_Q(s, ·)` and `Gr_Q(s, ·) + 2^n`, the
iteration from `2^n` does not converge to `Gr_Q(s, ·)`, a solution of the equation need not lie
below `Gr_Q(s, ·)`, and the flow `(Gr_Q(s, ·) + 2^n)·Q` conserves flow with root mass `𝟙_s` while it
is no law's tree-law expected uses.

## Main definitions

* `CountableSkeleton.WalkInvariantMeasureWitness.walkLaw` — the walk-family law at `(4/5, 1/2)`.
* `CountableSkeleton.WalkInvariantMeasureWitness.twoPow` — `n ↦ 2^n` on `ℤ`.

## Main results

* `CountableSkeleton.WalkInvariantMeasureWitness.transpose_meanMatrix` — the mean matrix is
  symmetric.
* `CountableSkeleton.WalkInvariantMeasureWitness.isHarmonic_twoPow`,
  `CountableSkeleton.WalkInvariantMeasureWitness.twoPow_mem_invariantMeasureCone` — `2^n` is
  harmonic and a finite invariant measure.
* `CountableSkeleton.WalkInvariantMeasureWitness.expectedSize_walkLaw`,
  `CountableSkeleton.WalkInvariantMeasureWitness.treeLawVisitation_ne_top` — expected size `5`;
  finite tree-law visitation from every start.
* `CountableSkeleton.WalkInvariantMeasureWitness.treeLawVisitation_add_twoPow_eq` and
  `CountableSkeleton.WalkInvariantMeasureWitness.treeLawVisitation_add_twoPow_ne` — a second finite
  solution of the visitation equation;
  `CountableSkeleton.WalkInvariantMeasureWitness.not_le_treeLawVisitation` — it does not lie below
  the tree-law visitation;
  `CountableSkeleton.WalkInvariantMeasureWitness.tendsto_iterate_twoPow` — the iteration from
  `2^n` converges to it.
* `CountableSkeleton.WalkInvariantMeasureWitness.conservesFlow_flow`,
  `CountableSkeleton.WalkInvariantMeasureWitness.not_forall_treeLawExpectedUses_eq_flow` — the flow
  `(Gr_Q(s, ·) + 2^n)·Q` conserves flow with root mass `𝟙_s` and is no law's tree-law expected uses.

## Modeling decisions

* The skeleton and the family are the library's (`SurvivingOutputWitness.binaryWalk`,
  `SurvivingOutputWitness.familyLaw`); this module reads them at one parameter point.
* `2^n` is the integer power in `[0, ∞]`.

## Scope

This module is a witness at one parameter point, `(mw, pw) = (4/5, 1/2)`.

## Tags

witness, countable skeleton, walk grammar, invariant measure, tree-law visitation, non-uniqueness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkInvariantMeasureWitness

open SurvivingOutputWitness

/-- **The walk-family law at `(mw, pw) = (4/5, 1/2)`**: the row `(3/5, 1/10, 1/5, 1/10)`. -/
def walkLaw : binaryWalk.ProperLaw :=
  familyLaw (4 / 5) (1 / 2) (by rw [← NNReal.coe_le_coe]; norm_num)
    (by rw [← NNReal.coe_le_coe]; norm_num)

/-- **The vector `n ↦ 2^n`** on the levels. -/
def twoPow : ℤ → ℝ≥0∞ := fun n => 2 ^ n

theorem familyRow_values :
    familyRow (4 / 5) (1 / 2) = ![3 / 5, 1 / 10, 1 / 5, 1 / 10] := by
  funext i
  fin_cases i <;> apply NNReal.eq <;>
    simp [familyRow, NNReal.coe_sub (show (4 / 5 / 2 : ℝ≥0) ≤ 1 by
      rw [← NNReal.coe_le_coe]; norm_num)] <;> norm_num

theorem walkLaw_rows (n : ℤ) (p : Fin 4) :
    walkLaw.rows n p = ((![3 / 5, 1 / 10, 1 / 5, 1 / 10] : Fin 4 → ℝ≥0) p : ℝ≥0∞) := by
  rw [walkLaw, familyLaw_rows, familyRow_values]

/-- The mean of the walk at shift `j`: `2/5` at `j = ±1`, `0` elsewhere. Here the law is the
walk-family law at `(4/5, 1/2)`. -/
theorem walkMean_walkLaw (n j : ℤ) :
    walkMean (fun _ => shift) walkLaw.rows n j =
      if j = 1 ∨ j = -1 then ((2 / 5 : ℝ≥0) : ℝ≥0∞) else 0 := by
  rw [walkMean, tsum_fintype, Fin.sum_univ_four]
  simp only [walkLaw_rows]
  by_cases h1 : j = 1
  · subst h1
    simp only [one_div, Fin.isValue, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_div, ENNReal.coe_ofNat, shift, Int.reduceNeg, Finsupp.coe_zero,
      Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one, ENNReal.coe_inv,
      Finsupp.single_eq_same, Nat.cast_ofNat, zero_add, Matrix.cons_val, Finsupp.coe_add,
      Pi.add_apply, reduceCtorEq, Finsupp.single_eq_of_ne, add_zero, Nat.cast_one, mul_one,
      or_false, ↓reduceIte]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
    norm_num
  by_cases h2 : j = -1
  · subst h2
    simp only [one_div, Fin.isValue, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, ENNReal.coe_div, ENNReal.coe_ofNat, shift, Int.reduceNeg, Finsupp.coe_zero,
      Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one, ENNReal.coe_inv,
      reduceCtorEq, Finsupp.single_eq_of_ne, add_zero, Matrix.cons_val, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same, zero_add, Nat.cast_one, mul_one, Nat.cast_ofNat,
      or_true, ↓reduceIte]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp
    norm_num
  simp [shift, h1, h2]

/-- The entries of the mean matrix: `2/5` between neighbouring levels, `0` elsewhere. Here the law
is the walk-family law at `(4/5, 1/2)`. -/
theorem meanMatrix_walkLaw_apply (n m : ℤ) :
    binaryWalk.meanMatrix walkLaw.rows n m =
      if m - n = 1 ∨ m - n = -1 then ((2 / 5 : ℝ≥0) : ℝ≥0∞) else 0 := by
  have := walk_meanMatrix_apply_add (c := fun _ : ℤ => shift) walkLaw.rows n (m - n)
  rw [add_sub_cancel] at this
  exact this.trans (walkMean_walkLaw n (m - n))

/-- **The mean matrix is symmetric.** Here the law is the walk-family law at `(4/5, 1/2)`. -/
theorem transpose_meanMatrix :
    (binaryWalk.meanMatrix walkLaw.rows).transpose = binaryWalk.meanMatrix walkLaw.rows := by
  ext n m
  rw [NonnegKernel.transpose_apply, meanMatrix_walkLaw_apply, meanMatrix_walkLaw_apply]
  congr 1
  apply propext
  constructor <;> rintro (h | h) <;> omega

/-- **`2^n` is harmonic**: `(2/5)·2^{n+1} + (2/5)·2^{n−1} = 2^n`. Here the law is the walk-family
law at `(4/5, 1/2)`. -/
theorem isHarmonic_twoPow : (binaryWalk.meanMatrix walkLaw.rows).IsHarmonic twoPow := by
  refine (walk_isHarmonic_iff_of_nearest WalkFamilyRatesWitness.isNearestLevel_shift _ _).2
    fun n => ?_
  rw [walkMean_walkLaw, walkMean_walkLaw]
  simp only [true_or, or_true, if_true, twoPow]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [ENNReal.zpow_add h2 ht, sub_eq_add_neg, ENNReal.zpow_add h2 ht, zpow_one, zpow_neg_one]
  calc ((2 / 5 : ℝ≥0) : ℝ≥0∞) * (2 ^ n * 2) + ((2 / 5 : ℝ≥0) : ℝ≥0∞) * (2 ^ n * 2⁻¹)
      = 2 ^ n * (((2 / 5 : ℝ≥0) : ℝ≥0∞) * 2 + ((2 / 5 : ℝ≥0) : ℝ≥0∞) * 2⁻¹) := by ring
    _ = 2 ^ n := by
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_inv two_ne_zero, ← ENNReal.coe_mul,
        ← ENNReal.coe_mul, ← ENNReal.coe_add]
      have : (2 / 5 * 2 + 2 / 5 * 2⁻¹ : ℝ≥0) = 1 := by
        apply NNReal.eq
        norm_num
      rw [this, ENNReal.coe_one, mul_one]

/-- **`2^n` is a finite invariant measure** of the mean matrix. Here the law is the walk-family law
at `(4/5, 1/2)`. -/
theorem twoPow_mem_invariantMeasureCone :
    twoPow ∈ binaryWalk.invariantMeasureCone walkLaw.rows := by
  refine ⟨?_, fun n => ?_⟩
  · rw [transpose_meanMatrix]
    exact isHarmonic_twoPow
  · exact ENNReal.zpow_ne_top two_ne_zero ENNReal.ofNat_ne_top n

theorem twoPow_ne_zero : twoPow ≠ 0 := fun h => by
  have := congrFun h 0
  simp [twoPow] at this

/-- **The expected size is `5` from every rule** (mean number of references `4/5`). Here the law is
the walk-family law at `(4/5, 1/2)`. -/
theorem expectedSize_walkLaw (n : ℤ) : binaryWalk.expectedSize walkLaw.rows n = 5 := by
  unfold walkLaw
  rw [expectedSize_eq_of_tsum_mul_refCount_eq (r := ((4 / 5 : ℝ≥0) : ℝ≥0∞))
    (tsum_familyLaw_mul_refCount _ _ _ _) n]
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_inv]
  · have : ((1 - 4 / 5 : ℝ≥0))⁻¹ = 5 := by
      rw [← NNReal.coe_inj]
      rw [NNReal.coe_inv, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    rw [this]
    rfl
  · intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)] at this
    norm_num at this

/-- **The tree-law visitation is finite from every start.** Here the law is the walk-family law at
`(4/5, 1/2)`. -/
theorem treeLawVisitation_ne_top (s n : ℤ) : binaryWalk.treeLawVisitation walkLaw.rows s n ≠ ⊤ := by
  have h := expectedSize_walkLaw s
  rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul] at h
  refine ne_top_of_le_ne_top (b := 5) ENNReal.ofNat_ne_top ?_
  rw [← h]
  simpa using ENNReal.le_tsum (f := fun n => binaryWalk.treeLawVisitation walkLaw.rows s n * 1) n

/-- **A second solution of the visitation equation** (`treeLawVisitation_add_twoPow_ne`):
`Gr_Q(s, ·) + 2^n`. Here `Q` is the walk-family law at `(4/5, 1/2)`. -/
theorem treeLawVisitation_add_twoPow_eq (s : ℤ) :
    binaryWalk.treeLawVisitation walkLaw.rows s + twoPow =
      Pi.single s 1 + (binaryWalk.meanMatrix walkLaw.rows).transpose •
        (binaryWalk.treeLawVisitation walkLaw.rows s + twoPow) :=
  treeLawVisitation_add_eq_single_add twoPow_mem_invariantMeasureCone

/-- **The two solutions differ**: the visitation equation has more than one solution, `Gr_Q(s, ·)`
and `Gr_Q(s, ·) + 2^n` (`treeLawVisitation_add_twoPow_eq`). Here `Q` is the walk-family law at
`(4/5, 1/2)`. -/
theorem treeLawVisitation_add_twoPow_ne (s : ℤ) :
    binaryWalk.treeLawVisitation walkLaw.rows s + twoPow ≠ binaryWalk.treeLawVisitation walkLaw.rows
        s := by
  intro h
  have h0 := congrFun h 0
  rw [Pi.add_apply] at h0
  have := (ENNReal.add_right_inj (WalkInvariantMeasureWitness.treeLawVisitation_ne_top s 0)).1
      (h0.trans (add_zero _).symm)
  simp [twoPow] at this

/-- **A solution of the visitation equation need not lie below the visitation.** The solution is
`Gr_Q(s, ·) + 2^n` (`treeLawVisitation_add_twoPow_eq`). Here `Q` is the walk-family law at
`(4/5, 1/2)`. -/
theorem not_le_treeLawVisitation (s : ℤ) :
    ¬ binaryWalk.treeLawVisitation walkLaw.rows s + twoPow ≤ binaryWalk.treeLawVisitation
        walkLaw.rows s :=
  fun h => treeLawVisitation_add_twoPow_ne s (le_antisymm h le_self_add)

/-- **The iteration from `2^n` converges to `Gr_Q(s, ·) + 2^n`, not to `Gr_Q(s, ·)`.** Here `Q` is
the walk-family law at `(4/5, 1/2)`. -/
theorem tendsto_iterate_twoPow (s n : ℤ) :
    Tendsto (fun k => (((binaryWalk.meanMatrix walkLaw.rows).transpose.affineOrderHom
        (Pi.single s 1))^[k] twoPow) n) atTop
      (𝓝 (binaryWalk.treeLawVisitation walkLaw.rows s n + twoPow n)) :=
  tendsto_iterate_treeLawVisitation_add twoPow_mem_invariantMeasureCone n

/-- **The flow `(Gr_Q(s, ·) + 2^n)·Q` conserves flow** with root mass `𝟙_s`. Here `Q` is the
walk-family law at `(4/5, 1/2)`. -/
theorem conservesFlow_flow (s : ℤ) :
    binaryWalk.ConservesFlow
      (fun n p => (binaryWalk.treeLawVisitation walkLaw.rows s n + twoPow n) * walkLaw.rows n p)
      (Pi.single s 1) :=
  conservesFlow_treeLawVisitation_add_mul twoPow_mem_invariantMeasureCone

/-- **The flow `(Gr_Q(s, ·) + 2^n)·Q` is no law's expected uses** (under the tree law). Here `Q` is
the walk-family law at `(4/5, 1/2)`. -/
theorem not_forall_treeLawExpectedUses_eq_flow (s : ℤ) (Q' : binaryWalk.ProperLaw) :
    ¬ ∀ n p, binaryWalk.treeLawExpectedUses Q'.rows s n p =
      (binaryWalk.treeLawVisitation walkLaw.rows s n + twoPow n) * walkLaw.rows n p :=
  not_forall_treeLawExpectedUses_eq_treeLawVisitation_add_mul twoPow_mem_invariantMeasureCone
      twoPow_ne_zero
    (WalkInvariantMeasureWitness.treeLawVisitation_ne_top s)

end WalkInvariantMeasureWitness

end CountableSkeleton

end PricedGrammars
