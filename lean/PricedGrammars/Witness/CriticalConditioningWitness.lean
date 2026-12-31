/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.LinearAlgebra.TransverseFloor
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Estimation.ResidualJacobianFactors
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Witness.ResidualJacobianFactorWitnesses

/-!
# Conditioning near criticality is not a function of the Perron root

On the two-rule skeleton `A → ⟨A,B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` at the unit charge, two curves of
share vectors (given as logits) drive the Perron root `ρ` of the mean matrix to `1` while the
gauge-quotient condition number of `J_res` behaves in two different ways: along one it stays
bounded while the resolvent `(I − M)⁻¹` blows up, along the other it grows like `¼·(1 − ρ)⁻⁴`.
So the conditioning of share coordinates near criticality is not a function of `ρ` alone.

## Main definitions

* `CriticalConditioning.criticalGraph` — the skeleton `A → ⟨A,B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩`.
* `CriticalConditioning.rows` — the output `(a, 1 − a)` at `A`, `(b, 1 − b)` at `B`.
* `CriticalConditioning.jacA`, `CriticalConditioning.jacB` — the nonzero off-unit entries of the
  solver Jacobian at that output.
* `CriticalConditioning.condProxy` — the closed form of `κ² + κ⁻² + 2` at that output.
* `CriticalConditioning.oneA`, `oneB`, `twoA`, `twoB` — the two curves of outputs.

## Main results

* `CriticalConditioning.realRadius_eq` — the real spectral radius of `!![a, a; b, 0]`
  (`a, b > 0`) is the positive root of `ρ² = aρ + ab`.
* `CriticalConditioning.hessian_bounds` — at every output `rows a b` with `0 < a, b < 1` and
  `1 − a − ab > 0`, the gauge-quotient condition number `κ²` of `J_res` satisfies `κ² ≥ 1` and
  `κ² + κ⁻² + 2 = condProxy a b`.
* `CriticalConditioning.curve_one` — along `a = 2/3 − e`, `b = (1 − e)/(2 − 3e)`,
  `e = 1/(k + 3)`: `trace M − ρ = −1/3` at every `k`, `ρ = 1 − e → 1`, `κ²` stays bounded, and
  the sum of the absolute entries of `(I − M)⁻¹` tends to `∞`.
* `CriticalConditioning.curve_two` — along `a = 1 − e − e²`, `b = e²(1 − e)/(1 − e − e²)`,
  `e = 1/(k + 2)`: `ρ = 1 − e → 1` and `κ²·(1 − ρ)⁴ → 1/4`.
* `CriticalConditioning.criticalConditioning_witness` — the two curves together.

## Modeling decisions

* The witness is at the unit charge (`cost = 0`, charge `1` on every production) on the full arm
  `cutIf false`, which is the skeleton itself; `true` is the referencing production and
  `false` the terminal one at both rules.
* The curves are sequences of logits: `Skeleton.exists_chart_softmaxShare_eq` realises each
  prescribed output as the chart output (the pricing output) of some share vector, through the
  expected charges `(1 + a)/(1 − a − ab)` and `(1 − a + b)/(1 − a − ab)`. Nothing here edits a
  probability: the outputs are named and the share vectors producing them are shown to exist.
* `ρ` is `Matrix.realRadius` of the mean matrix `M = !![a, a; b, 0]` of the output; its other
  eigenvalue
  is `trace M − ρ`. Each curve is parametrised by `ρ = 1 − e`, so `ρ` is exact, not estimated.
* The condition number of `J_res` on the gauge quotient is the ratio of the supremum and infimum of
  its squared gains there (`open Classical` supplies decidable equality on productions); it equals
  `κ((I − J)⁻¹·diag β)²` (`Skeleton.sSup_div_sInf_quotientGainSet_residualJacobian`), and
  for a `2×2` the identity `κ² + κ⁻² + 2 = ‖·‖_F⁴/det²`
  (`Matrix.GaussNewton.condSq_add_inv_add_two`, through
  `Matrix.GaussNewton.condSq_inv_mul_diagonal`) turns it into the rational function `condProxy`.
* The norm of `(I − M)⁻¹` is read as the sum of its absolute entries; on a fixed finite index every
  norm is equivalent to it, so divergence does not depend on the choice.

## Scope

* This is a witness: one skeleton, the unit charge, the full arm, and one sequence of logits per
  curve. It shows that `ρ → 1` alone does not determine the conditioning; it is not a law for
  general skeletons or charges.
* The bound along the first curve is the existence of a constant, not its value. The second
  curve's `1/4` is the limit along the particular curve chosen, whose second eigenvalue `−e²`
  tends to `0`; no claim is made about other curves.

## Tags

witness
-/
@[expose] public section

open scoped BigOperators

open Matrix Filter Topology

namespace PricedGrammars

namespace CriticalConditioning

open Skeleton Matrix.GaussNewton

/-! ### The real spectral radius and the resolvent of `!![a, a; b, 0]` -/

/-- The real spectral radius of `!![a, a; b, 0]` (`a, b > 0`) is the positive root `ρ` of
`ρ² = aρ + ab`. -/
theorem realRadius_eq {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (hρ : 0 < ρ)
    (h : ρ ^ 2 = a * ρ + a * b) :
    realRadius (!![a, a; b, 0] : Matrix (Fin 2) (Fin 2) ℝ) = ρ := by
  unfold realRadius
  rw [Matrix.spectralRadius_eq_of_mulVec_eq (v := ![ρ, b]) (c := ρ) ?_ ?_ ?_,
    ENNReal.toReal_ofReal hρ.le]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp [hρ, hb]
  · intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- The resolvent `(1 − M)⁻¹` of `M = !![a, a; b, 0]` has entries whose absolute values sum to
`(2 + b)/(1 − a − ab)` when `0 ≤ a < 1`, `0 ≤ b` and `1 − a − ab > 0`. -/
theorem sum_abs_inv_one_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hD : 0 < 1 - a - a * b) :
    ∑ R, ∑ S, |((1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, a; b, 0])⁻¹ R S| =
      (2 + b) / (1 - a - a * b) := by
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, a; b, 0])⁻¹ =
      !![1 / (1 - a - a * b), a / (1 - a - a * b); b / (1 - a - a * b),
        (1 - a) / (1 - a - a * b)] := by
    have h1M : (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![a, a; b, 0] = !![1 - a, -a; -b, 1] := by
      rw [Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine Matrix.inv_eq_right_inv ?_
    rw [h1M, Matrix.mul_fin_two, Matrix.one_fin_two]
    have hd0 := hD.ne'
    generalize hd : 1 - a - a * b = d at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.mk_zero, Fin.mk_one, Fin.isValue] <;>
      field_simp <;> subst hd <;> ring
  rw [hinv]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_nonneg (div_nonneg (by linarith) hD.le)]
  field_simp
  ring

/-! ### The skeleton `A → ⟨A,B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` -/

/-- **Witness skeleton** `A → ⟨A,B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` on `Fin 2` (`A = 0`, `B = 1`): at rule `0`
the production `true` references both rules once, at rule `1` it references rule `0` once; `false`
is terminal at both. -/
def criticalGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every rule of `criticalGraph` is productive (its terminal production). -/
theorem productive : criticalGraph.Productive := fun R =>
  IsProductive.step (G := criticalGraph) (R := R) false fun _ h => (h rfl).elim

/-- The unit charge of `criticalGraph` is positive. -/
theorem charge_pos : criticalGraph.IsPositiveCharge criticalGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of a rule of `criticalGraph`. -/
theorem sum_production (R : Fin 2) (f : criticalGraph.Production R → ℝ) : ∑ p, f p = f true + f
    false :=
  Fintype.sum_bool f

/-- The output rows of `criticalGraph`, `(a, 1 − a)` at `A` and `(b, 1 − b)` at `B`, reference
production first. -/
noncomputable def rows (a b : ℝ) : criticalGraph.ProdFun :=
  fun R p => if (show Bool from p) then (if R = 0 then a else b)
    else (if R = 0 then 1 - a else 1 - b)

/-- Every output pair with `0 < a, b < 1` and `1 − a − ab > 0` is the chart output of
`criticalGraph` at the unit charge at some logits. -/
theorem chart_exists {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hD : 0 < 1 - a - a * b) :
    ∃ η : criticalGraph.ProdFun,
      criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare η) = rows a b := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2), criticalGraph.mult R p S =
      if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0 := fun _ _ _ => rfl
  refine exists_chart_softmaxShare_eq charge_pos
    (x := ![(1 + a) / (1 - a - a * b), (1 - a + b) / (1 - a - a * b)])
    (fun R => ?_) (fun R p => ?_) (fun R => ?_) (fun R => ?_)
  · fin_cases R
    · exact div_pos (by linarith) hD
    · exact div_pos (by linarith) hD
  · fin_cases R <;> cases p <;> simp [rows] <;> linarith
  · rw [sum_production]
    fin_cases R <;> simp [rows]
  · rw [sum_production]
    have hd0 := hD.ne'
    fin_cases R <;> simp only [rows, prodCharge, unitCharge, mult_apply, Fin.sum_univ_two,
      one_ne_zero, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_one, zero_mul, one_mul, add_zero] <;>
      generalize hd : 1 - a - a * b = d at * <;> field_simp <;> subst hd <;> ring

/-- The solved charges at logits whose chart output is `rows a b`. Here the grammar is
`criticalGraph`, the charge the unit charge and `1 − a − ab > 0`. -/
theorem solvedCharges {η : criticalGraph.ProdFun} {a b : ℝ} (hD : 0 < 1 - a - a * b)
    (hP : criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare η) =
      rows a b) :
    criticalGraph.momentMap criticalGraph.unitCharge η 0 = (1 + a) / (1 - a - a * b) ∧
    criticalGraph.momentMap criticalGraph.unitCharge η 1 = (1 - a + b) / (1 - a - a * b) := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2), criticalGraph.mult R p S =
      if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0 := fun _ _ _ => rfl
  have hm : criticalGraph.IsShareVector (criticalGraph.softmaxShare η) :=
    ⟨fun R p => criticalGraph.softmaxShare_pos η R p,
      criticalGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
      hm.1 productive
  have hW := fun R =>
    chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq, sum_production, hP] at hW
  have h0 := hW 0
  have h1 := hW 1
  simp only [rows, prodCharge, unitCharge, mult_apply, Fin.sum_univ_two, Fin.isValue, if_true,
    Bool.false_eq_true, if_false, Fin.reduceEq, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
    add_zero, mul_one] at h0 h1
  have hD' := hD.ne'
  have hW0 : criticalGraph.momentMap criticalGraph.unitCharge η 0 =
      (1 + a) / (1 - a - a * b) := by
    rw [eq_div_iff hD']; linear_combination h0 + a * h1
  refine ⟨hW0, ?_⟩
  rw [h1, hW0]
  generalize hd : 1 - a - a * b = d at *
  field_simp
  subst hd
  ring

/-- The `(A, A)` (and `(A, B)`) entry of the solver Jacobian at the output `rows a b`, for
`criticalGraph` at the unit charge. -/
noncomputable def jacA (a b : ℝ) : ℝ := a * (1 + a) / (3 - a + b - a * b)

/-- The `(B, A)` entry of the solver Jacobian at the output `rows a b`, for `criticalGraph` at the
unit charge. -/
noncomputable def jacB (a b : ℝ) : ℝ := b * (1 - a + b) / (2 - a * b)

/-- `I − J` at logits whose chart output is `rows a b`. Here `J` is the solver Jacobian of
`criticalGraph` at the unit charge, and `0 < a < 1`, `0 < b` and `1 − a − ab > 0` hold. -/
theorem one_sub_jacobian {η : criticalGraph.ProdFun} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hD : 0 < 1 - a - a * b)
    (hP : criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare η) =
      rows a b) :
    1 - criticalGraph.solverJacobian criticalGraph.unitCharge (criticalGraph.softmaxShare η) =
      !![1 - jacA a b, -jacA a b; -jacB a b, 1] := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2), criticalGraph.mult R p S =
      if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0 := fun _ _ _ => rfl
  obtain ⟨hW0, hW1⟩ := solvedCharges hD hP
  have h3 : 3 - a + b - a * b ≠ 0 := by nlinarith
  have h2 : 2 - a * b ≠ 0 := by nlinarith
  have hD' := hD.ne'
  have h3' : 3 - a - a * b + b ≠ 0 := fun h => h3 (by linarith)
  have hs : 1 + ((1 + a) / (1 - a - a * b) + (1 - a + b) / (1 - a - a * b)) =
      (3 - a + b - a * b) / (1 - a - a * b) := by
    field_simp; ring
  have hs2 : 1 + (1 + a) / (1 - a - a * b) = (2 - a * b) / (1 - a - a * b) := by
    field_simp; ring
  ext i j
  rw [Matrix.sub_apply, solverJacobian_softmaxShare_apply productive charge_pos,
      sum_production]
  fin_cases i <;> fin_cases j <;>
    simp only [hP, rows, hW0, hW1, Fin.sum_univ_two, mult_apply, prodCharge, unitCharge, jacA,
      jacB, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
      Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul,
      one_mul, add_zero, zero_div, div_one, sub_right_inj, zero_sub, neg_inj, sub_zero] <;>
    (first | rw [hs] | rw [hs2]) <;> field_simp

/-- `det(I − J)` at the output `rows a b`, as a rational function of `a` and `b`. Here `J` is the
solver Jacobian of `criticalGraph` at the unit charge, and `2 − ab` and `3 − a + b − ab` are not
zero. -/
theorem one_sub_jacA_eq {a b : ℝ} (h2 : 2 - a * b ≠ 0) (h3 : 3 - a + b - a * b ≠ 0) :
    1 - jacA a b - jacA a b * jacB a b =
      2 * (a ^ 3 * b + a ^ 2 * b - a ^ 2 - a * b ^ 2 - 3 * a * b - 2 * a + b + 3) /
        ((2 - a * b) * (3 - a + b - a * b)) := by
  unfold jacA jacB
  field_simp
  ring

/-- `det(I − J) > 0` at every output `rows a b` with `0 < a, b < 1`, `1 − a − ab > 0`. Here `J` is
the solver Jacobian of `criticalGraph` at the unit charge. -/
theorem one_sub_jacA_pos {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hD : 0 < 1 - a - a * b) : 0 < 1 - jacA a b - jacA a b * jacB a b := by
  have h3 : 0 < 3 - a + b - a * b := by nlinarith
  have h2 : 0 < 2 - a * b := by nlinarith
  have hN : 0 < a ^ 3 * b + a ^ 2 * b - a ^ 2 - a * b ^ 2 - 3 * a * b - 2 * a + b + 3 := by
    have key : a * (a ^ 3 * b + a ^ 2 * b - a ^ 2 - a * b ^ 2 - 3 * a * b - 2 * a + b + 3) =
        ((1 - a - a * b) + a) * (1 + a) ^ 2 * (1 - a) - (1 - a - a * b) ^ 2 := by ring
    have hlt : (1 - a - a * b) ^ 2 < ((1 - a - a * b) + a) * (1 + a) ^ 2 * (1 - a) := by
      have e1 : (1 - a - a * b) ^ 2 < (1 - a - a * b) * (1 - a) := by
        rw [sq]; exact mul_lt_mul_of_pos_left (by nlinarith) hD
      have e2 : (1 - a - a * b) * (1 - a) ≤ ((1 - a - a * b) + a) * (1 + a) ^ 2 * (1 - a) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        nlinarith
      linarith
    have : 0 < a * (a ^ 3 * b + a ^ 2 * b - a ^ 2 - a * b ^ 2 - 3 * a * b - 2 * a + b + 3) := by
      rw [key]; linarith
    exact pos_of_mul_pos_right this ha0.le
  rw [one_sub_jacA_eq h2.ne' h3.ne']
  positivity

/-- The mean matrix of `criticalGraph` at the output `rows a b` is `!![a, a; b, 0]`. -/
theorem meanMatrix_rows (a b : ℝ) :
    criticalGraph.meanMatrix (rows a b) = !![a, a; b, 0] := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2), criticalGraph.mult R p S =
      if p then (if R = 0 then 1 else if S = 0 then 1 else 0) else 0 := fun _ _ _ => rfl
  ext i j
  rw [meanMatrix_apply, sum_production]
  fin_cases i <;> fin_cases j <;> simp [rows, mult_apply]

/-- The closed form of `κ² + κ⁻² + 2` for the gauge-quotient condition number `κ²` of
`criticalGraph` on the full arm, at the unit charge and the output `rows a b`:
`((r(1 + q²) + r⁻¹(p² + (1 − p)²))/(1 − p − pq))²` with `p = jacA a b`, `q = jacB a b` and
`r = a(1 − a)(2 + b)/(b(1 + a)(1 − b))`. -/
noncomputable def condProxy (a b : ℝ) : ℝ :=
  (a * (1 - a) * (2 + b) / (b * (1 + a) * (1 - b)) * (1 + jacB a b ^ 2) +
      (a * (1 - a) * (2 + b) / (b * (1 + a) * (1 - b)))⁻¹ *
        (jacA a b ^ 2 + (1 - jacA a b) ^ 2)) ^ 2 /
    (1 - jacA a b - jacA a b * jacB a b) ^ 2

open Classical in
/-- **The gauge-quotient condition number at the output `rows a b`**: it is at least `1`, and
`κ² + κ⁻² + 2 = condProxy a b`. Here `κ²` is taken on the full arm of `criticalGraph` at the unit
charge, at any logits whose chart output is `rows a b`, and `0 < a, b < 1` and `1 − a − ab > 0`
hold. -/
theorem hessian_bounds {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hD : 0 < 1 - a - a * b) {η : criticalGraph.ProdFun}
    (hP : criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare η) =
      rows a b) :
    1 ≤ sSup ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) /
      sInf ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) ∧
    sSup ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) /
      sInf ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) +
    (sSup ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) /
      sInf ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)))⁻¹ +
      2 = condProxy a b := by
  have hH : sSup ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) /
      sInf ((criticalGraph.cutIf false).quotientGainSet
        ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge η)) =
      condSq ((1 - criticalGraph.solverJacobian criticalGraph.unitCharge
          (criticalGraph.softmaxShare η))⁻¹ *
        diagonal (fun R => criticalGraph.chart criticalGraph.unitCharge
          (criticalGraph.softmaxShare η) R false *
            (criticalGraph.momentMap criticalGraph.unitCharge η R - 1))) :=
    sSup_div_sInf_quotientGainSet_residualJacobian (H := criticalGraph)
      charge_pos (t := fun _ => false) (r := fun _ => true) (fun _ => Bool.false_ne_true)
      (fun _ q => by cases q; exacts [Or.inl rfl, Or.inr rfl]) (fun _ _ => rfl) η
  obtain ⟨hW0, hW1⟩ := solvedCharges hD hP
  have hD' := hD.ne'
  have hβ : (fun R => criticalGraph.chart criticalGraph.unitCharge
      (criticalGraph.softmaxShare η) R false *
        (criticalGraph.momentMap criticalGraph.unitCharge η R - 1)) =
      ![a * (1 - a) * (2 + b) / (1 - a - a * b), b * (1 + a) * (1 - b) / (1 - a - a * b)] := by
    funext R
    fin_cases R
    · simp only [hP, rows, hW0, Fin.zero_eta, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        Matrix.cons_val_zero]
      generalize hd : 1 - a - a * b = d at *
      field_simp
      subst hd
      ring
    · simp only [hP, rows, hW1, Fin.mk_one, Fin.isValue, Bool.false_eq_true, ↓reduceIte,
        one_ne_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      generalize hd : 1 - a - a * b = d at *
      field_simp
      subst hd
      ring
  have hx : a * (1 - a) * (2 + b) / (1 - a - a * b) ≠ 0 :=
    (div_pos (by have := sub_pos.mpr ha1; positivity) hD).ne'
  have hy : b * (1 + a) * (1 - b) / (1 - a - a * b) ≠ 0 :=
    (div_pos (by have := sub_pos.mpr hb1; positivity) hD).ne'
  rw [hH, one_sub_jacobian ha0 ha1 hb0 hD hP, hβ]
  obtain ⟨h1, h2⟩ :=
    Matrix.GaussNewton.condSq_inv_mul_diagonal (one_sub_jacA_pos ha0 ha1 hb0 hb1 hD).ne' hx hy
  refine ⟨h1, h2.trans ?_⟩
  have hxy : a * (1 - a) * (2 + b) / (1 - a - a * b) / (b * (1 + a) * (1 - b) / (1 - a - a * b))
      = a * (1 - a) * (2 + b) / (b * (1 + a) * (1 - b)) := by
    rw [div_div_div_cancel_right₀ hD']
  rw [hxy, condProxy]

/-! ### The two curves -/

/-- The first curve: the output of `criticalGraph` at `A` is `(2/3 − e, 1/3 + e)`. -/
noncomputable def oneA (e : ℝ) : ℝ := 2 / 3 - e

/-- The first curve: the output of `criticalGraph` at `B` is `((1 − e)/(2 − 3e), …)`. -/
noncomputable def oneB (e : ℝ) : ℝ := (1 - e) / (2 - 3 * e)

/-- The second curve: the output of `criticalGraph` at `A` is `(1 − e − e², e + e²)`. -/
noncomputable def twoA (e : ℝ) : ℝ := 1 - e - e ^ 2

/-- The second curve: the output of `criticalGraph` at `B` is `(e²(1 − e)/(1 − e − e²), …)`. -/
noncomputable def twoB (e : ℝ) : ℝ := e ^ 2 * (1 - e) / (1 - e - e ^ 2)

/-- The first curve `(a, b)` of outputs of `criticalGraph` is admissible for `0 < e ≤ 1/3`, with
`1 − a − ab = 4e/3` and Perron root `1 − e`. -/
theorem one_facts {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 3) :
    0 < oneA e ∧ oneA e < 1 ∧ 0 < oneB e ∧ oneB e < 1 ∧
      1 - oneA e - oneA e * oneB e = 4 * e / 3 ∧
      (1 - e) ^ 2 = oneA e * (1 - e) + oneA e * oneB e := by
  have h2 : 0 < 2 - 3 * e := by linarith
  refine ⟨by unfold oneA; linarith, by unfold oneA; linarith,
    by unfold oneB; exact div_pos (by linarith) h2,
    by unfold oneB; rw [div_lt_one h2]; linarith, ?_, ?_⟩
  · unfold oneA oneB; field_simp; ring
  · unfold oneA oneB
    have h2' := h2.ne'
    generalize hd : 2 - 3 * e = d at *
    field_simp
    subst hd
    ring

/-- The second curve `(a, b)` of outputs of `criticalGraph` is admissible for `0 < e ≤ 1/2`, with
`1 − a − ab = e(1 + e²)` and Perron root `1 − e`. -/
theorem two_facts {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 2) :
    0 < twoA e ∧ twoA e < 1 ∧ 0 < twoB e ∧ twoB e < 1 ∧
      1 - twoA e - twoA e * twoB e = e * (1 + e ^ 2) ∧
      (1 - e) ^ 2 = twoA e * (1 - e) + twoA e * twoB e := by
  have h1 : 0 < 1 - e - e ^ 2 := by nlinarith
  have h2 : 0 < 1 - e := by linarith
  refine ⟨by unfold twoA; linarith, by unfold twoA; nlinarith,
    by unfold twoB; positivity,
    by unfold twoB; rw [div_lt_one h1]; nlinarith, ?_, ?_⟩
  · unfold twoA twoB; field_simp; ring
  · unfold twoA twoB; field_simp; ring

/-- Along the first curve of outputs of `criticalGraph` the closed form `condProxy` is continuous at
`e = 0`. -/
theorem continuousAt_condProxy_one :
    ContinuousAt (fun e => condProxy (oneA e) (oneB e)) 0 := by
  unfold condProxy jacA jacB oneA oneB
  fun_prop (disch := norm_num)

/-- Along the second curve of outputs of `criticalGraph`, `condProxy · e⁴ → 1/4` as `e → 0⁺`. -/
theorem tendsto_condProxy_two :
    Tendsto (fun e => condProxy (twoA e) (twoB e) * e ^ 4) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  let T : ℝ → ℝ := fun x => twoA x * (1 + x) * (2 + twoB x) * (1 - x - x ^ 2) /
    ((1 - x) * (1 + twoA x) * (1 - twoB x))
  let U : ℝ → ℝ := fun x => 2 * (((x * (1 + x ^ 2) + twoA x) * (1 + twoA x) ^ 2 * (1 + x) -
      x * (1 + x ^ 2) ^ 2) / twoA x) /
    ((2 - twoA x * twoB x) * (3 - twoA x + twoB x - twoA x * twoB x))
  let Φ : ℝ → ℝ := fun x => (T x * (1 + jacB (twoA x) (twoB x) ^ 2) +
      x ^ 2 / T x * (jacA (twoA x) (twoB x) ^ 2 + (1 - jacA (twoA x) (twoB x)) ^ 2)) ^ 2 /
    U x ^ 2
  have hcont : ContinuousAt Φ 0 := by
    simp only [Φ, T, U, twoA, twoB, jacA, jacB]
    fun_prop (disch := norm_num)
  have h0 : Φ 0 = 1 / 4 := by
    simp only [Φ, T, U, twoA, twoB, jacA, jacB]
    norm_num
  have hev : ∀ᶠ x in 𝓝[>] 0, Φ x = condProxy (twoA x) (twoB x) * x ^ 4 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hA0, hA1, hB0, hB1, hD, -⟩ := two_facts hx0 hx1.le
    have h2 : 0 < 2 - twoA x * twoB x := by nlinarith
    have h3 : 0 < 3 - twoA x + twoB x - twoA x * twoB x := by nlinarith
    have hm : 0 < 1 - x := by linarith
    have hq : 0 < 1 - x - x ^ 2 := by nlinarith
    have hT : 0 < T x := by
      have : 0 < 1 - twoB x := by linarith
      simp only [T]
      positivity
    have hr : twoA x * (1 - twoA x) * (2 + twoB x) / (twoB x * (1 + twoA x) * (1 - twoB x)) =
        T x / x := by
      have h1a : 1 - twoA x = x * (1 + x) := by unfold twoA; ring
      have : 0 < 1 - twoB x := by linarith
      simp only [T]
      rw [h1a, div_div, div_eq_div_iff (by positivity) (by positivity)]
      unfold twoB
      field_simp
    have hdz : 1 - jacA (twoA x) (twoB x) - jacA (twoA x) (twoB x) * jacB (twoA x) (twoB x) =
        x * U x := by
      rw [one_sub_jacA_eq h2.ne' h3.ne']
      simp only [U]
      rw [← hD]
      unfold twoA twoB
      field_simp
      ring
    have hU : 0 < U x := by
      have := one_sub_jacA_pos hA0 hA1 hB0 hB1 (by rw [hD]; positivity)
      rw [hdz] at this
      exact pos_of_mul_pos_right this hx0.le
    unfold condProxy
    rw [hr, hdz]
    simp only [Φ]
    field_simp
  rw [← h0]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

open Classical in
/-- **The first curve.** Along logits whose outputs are `(2/3 − e, 1/3 + e)` at `A` and
`((1 − e)/(2 − 3e), …)` at `B` with `e = 1/(k + 3)`, the mean matrix has second eigenvalue
`trace − ρ = −1/3` at every `k`, `ρ = 1 − e → 1`, the gauge-quotient condition number of `J_res`
stays bounded, and the entrywise sum of `|(I − M)⁻¹|` diverges. Here the grammar is `criticalGraph`,
the charge the unit charge, the condition number that of the full arm, `M` the mean matrix and `ρ`
its Perron root. The statement says that such logits exist; their outputs and the value `1 − e` of
`ρ` are those of the construction. -/
theorem curve_one :
    ∃ η : ℕ → criticalGraph.ProdFun,
      (∀ k, (criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
          (criticalGraph.softmaxShare (η k)))).trace - realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare (η k)))) =
          -1 / 3) ∧
      Tendsto (fun k => realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      (∃ K : ℝ, ∀ k, sSup ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k))) /
          sInf ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k)))
          ≤ K) ∧
      Tendsto (fun k => ∑ R, ∑ S, |((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))⁻¹ R S|) atTop atTop := by
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 3) with hedef
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he1 : ∀ k, e k ≤ 1 / 3 := fun k => by
    simp only [hedef]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hD : ∀ k, 0 < 1 - oneA (e k) - oneA (e k) * oneB (e k) := fun k => by
    rw [(one_facts (he0 k) (he1 k)).2.2.2.2.1]; have := he0 k; positivity
  have hc : ∀ k, ∃ η : criticalGraph.ProdFun, criticalGraph.chart criticalGraph.unitCharge
      (criticalGraph.softmaxShare η) = rows (oneA (e k)) (oneB (e k)) := fun k => by
    obtain ⟨h1, h2, h3, h4, -, -⟩ := one_facts (he0 k) (he1 k)
    exact chart_exists h1 h2 h3 h4 (hD k)
  choose η hη using hc
  have hM : ∀ k, criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
      (criticalGraph.softmaxShare (η k))) = !![oneA (e k), oneA (e k); oneB (e k), 0] :=
    fun k => by rw [hη k, meanMatrix_rows]
  have hρ : ∀ k, realRadius (criticalGraph.meanMatrix (criticalGraph.chart
      criticalGraph.unitCharge (criticalGraph.softmaxShare (η k)))) = 1 - e k := fun k => by
    obtain ⟨h1, -, h3, -, -, h6⟩ := one_facts (he0 k) (he1 k)
    rw [hM k]
    exact realRadius_eq h1 h3 (by linarith [he1 k]) h6
  refine ⟨η, fun k => ?_, ?_, ?_, ?_⟩
  · rw [hρ k, hM k, Matrix.trace_fin_two_of]
    unfold oneA
    ring
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    rw [sub_zero] at h
    exact h.congr fun k => (hρ k).symm
  · obtain ⟨K, hK⟩ := (continuousAt_condProxy_one.tendsto.comp hlim).bddAbove_range
    refine ⟨K - 2, fun k => ?_⟩
    obtain ⟨h1, h2, h3, h4, -, -⟩ := one_facts (he0 k) (he1 k)
    obtain ⟨hb1, hb2⟩ := hessian_bounds h1 h2 h3 h4 (hD k) (hη k)
    have := (Matrix.GaussNewton.le_and_ge_of_add_inv_add_two hb1 hb2).1
    have hKk : condProxy (oneA (e k)) (oneB (e k)) ≤ K := hK ⟨k, rfl⟩
    linarith
  · have hS : ∀ k, (3 / 2) * (e k)⁻¹ ≤ ∑ R, ∑ S, |((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
          (criticalGraph.softmaxShare (η k))))⁻¹ R S| := fun k => by
      obtain ⟨h1, h2, h3, -, h5, -⟩ := one_facts (he0 k) (he1 k)
      rw [hM k, sum_abs_inv_one_sub h1.le h2 h3.le (hD k), h5]
      have := he0 k
      rw [le_div_iff₀ (by positivity)]
      field_simp
      linarith
    exact tendsto_atTop_mono hS ((FactorWitness.tendsto_inv_atTop_of_pos he0 hlim).const_mul_atTop
      (by norm_num))

open Classical in
/-- **The second curve.** Along logits whose outputs are `(1 − e − e², e + e²)` at `A` and
`(e²(1 − e)/(1 − e − e²), …)` at `B` with `e = 1/(k + 2)`, `ρ = 1 − e → 1` and the gauge-quotient
condition number of `J_res` times `(1 − ρ)⁴` tends to `1/4`. Here the grammar is `criticalGraph`,
the charge the unit charge, the condition number that of the full arm and `ρ` the Perron root of the
mean matrix. The statement says that such logits exist; their outputs and the value `1 − e` of `ρ`
are those of the construction. -/
theorem curve_two :
    ∃ η : ℕ → criticalGraph.ProdFun,
      Tendsto (fun k => realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      Tendsto (fun k => (sSup ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k))) /
          sInf ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge
              (η k)))) *
          (1 - realRadius (criticalGraph.meanMatrix
            (criticalGraph.chart criticalGraph.unitCharge
              (criticalGraph.softmaxShare (η k))))) ^ 4) atTop (𝓝 (1 / 4)) := by
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with hedef
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  have he1 : ∀ k, e k ≤ 1 / 2 := fun k => by
    simp only [hedef]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hlim : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hD : ∀ k, 0 < 1 - twoA (e k) - twoA (e k) * twoB (e k) := fun k => by
    rw [(two_facts (he0 k) (he1 k)).2.2.2.2.1]; have := he0 k; positivity
  have hc : ∀ k, ∃ η : criticalGraph.ProdFun, criticalGraph.chart criticalGraph.unitCharge
      (criticalGraph.softmaxShare η) = rows (twoA (e k)) (twoB (e k)) := fun k => by
    obtain ⟨h1, h2, h3, h4, -, -⟩ := two_facts (he0 k) (he1 k)
    exact chart_exists h1 h2 h3 h4 (hD k)
  choose η hη using hc
  have hρ : ∀ k, realRadius (criticalGraph.meanMatrix (criticalGraph.chart
      criticalGraph.unitCharge (criticalGraph.softmaxShare (η k)))) = 1 - e k := fun k => by
    obtain ⟨h1, -, h3, -, -, h6⟩ := two_facts (he0 k) (he1 k)
    rw [hη k, meanMatrix_rows]
    exact realRadius_eq h1 h3 (by linarith [he1 k]) h6
  refine ⟨η, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    rw [sub_zero] at h
    exact h.congr fun k => (hρ k).symm
  · have hlim' : Tendsto e atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall he0⟩
    have hmain := tendsto_condProxy_two.comp hlim'
    have he4 : Tendsto (fun k => e k ^ 4) atTop (𝓝 0) := by
      simpa using hlim.pow 4
    have hlow : Tendsto (fun k => condProxy (twoA (e k)) (twoB (e k)) * e k ^ 4 -
        3 * e k ^ 4) atTop (𝓝 (1 / 4)) := by
      simpa using hmain.sub (he4.const_mul 3)
    have hup : Tendsto (fun k => condProxy (twoA (e k)) (twoB (e k)) * e k ^ 4 -
        2 * e k ^ 4) atTop (𝓝 (1 / 4)) := by
      simpa using hmain.sub (he4.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k => ?_) (fun k => ?_) <;>
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := two_facts (he0 k) (he1 k)
      obtain ⟨hb1, hb2⟩ := hessian_bounds h1 h2 h3 h4 (hD k) (hη k)
      obtain ⟨hl, hu⟩ := Matrix.GaussNewton.le_and_ge_of_add_inv_add_two hb1 hb2
      have hp : 0 ≤ e k ^ 4 := by have := he0 k; positivity
      simp only [hρ k, sub_sub_cancel]
      nlinarith

open Classical in
/-- **Conditioning near criticality is not a function of `ρ`**, on `criticalGraph` at the unit
charge, with the condition number of the full arm and `ρ` the Perron root of the mean matrix:
`curve_one` and `curve_two` together. -/
theorem criticalConditioning_witness :
    (∃ η : ℕ → criticalGraph.ProdFun,
      (∀ k, (criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
          (criticalGraph.softmaxShare (η k)))).trace - realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge (criticalGraph.softmaxShare (η k)))) =
          -1 / 3) ∧
      Tendsto (fun k => realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      (∃ K : ℝ, ∀ k, sSup ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k))) /
          sInf ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k)))
          ≤ K) ∧
      Tendsto (fun k => ∑ R, ∑ S, |((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          criticalGraph.meanMatrix (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))⁻¹ R S|) atTop atTop) ∧
    (∃ η : ℕ → criticalGraph.ProdFun,
      Tendsto (fun k => realRadius (criticalGraph.meanMatrix
          (criticalGraph.chart criticalGraph.unitCharge
            (criticalGraph.softmaxShare (η k))))) atTop (𝓝 1) ∧
      Tendsto (fun k => (sSup ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge (η k))) /
          sInf ((criticalGraph.cutIf false).quotientGainSet
            ((criticalGraph.cutIf false).residualJacobian criticalGraph.unitCharge
              (η k)))) *
          (1 - realRadius (criticalGraph.meanMatrix
            (criticalGraph.chart criticalGraph.unitCharge
              (criticalGraph.softmaxShare (η k))))) ^ 4) atTop (𝓝 (1 / 4))) :=
  ⟨curve_one, curve_two⟩

end CriticalConditioning

end PricedGrammars
