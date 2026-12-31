/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The branching skeleton where the component criterion is strict

On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε`, priced with the unit charge and equal shares, the
solved charge is the golden ratio, the branching production is drawn with probability
`p = (3 − √5)/4`, and the two orders read off the skeleton differ: the order at
which the block radius of the single component is one is `ln 2 / ln(1/p)`, while the order below
which the powered sums diverge is `ln 4 / ln(1/(p(1−p)))`, which is strictly larger.

The second order is computed from the powered system alone. At this skeleton the system is the
quadratic `y = p^β·y² + (1−p)^β`, whose least solution in `[0, ∞]` is finite exactly when the
discriminant `1 − 4·p^β·(1−p)^β` is nonnegative — a finite solution is a real root, and a real
root exists exactly then. So the powered sum is finite exactly at the orders with
`4·(p(1−p))^β ≤ 1`, and the discovery exponent is the order where that turns.

## Main definitions

* `BranchingDivergence.treeSkeleton` — the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε`.
* `BranchingDivergence.goldenSolvedCharge`, `BranchingDivergence.stayOutput` — the solved charge
  and the probability of the branching production.

## Main results

* `BranchingDivergence.exists_pricedGrammar` — the pricing exists at the unit charge and equal
  shares.
* `BranchingDivergence.solvedCharge_eq`, `BranchingDivergence.output_true_eq`,
  `BranchingDivergence.output_false_eq` — the solved charge and the two probabilities, at every
  such pricing.
* `BranchingDivergence.componentRadius_componentOrder` — the block radius of the single component is
  one at `ln 2 / ln(1/p)`.
* `BranchingDivergence.discoveryExponent_eq` — the discovery exponent is `ln 4 / ln(1/(p(1−p)))`.
* `BranchingDivergence.componentOrder_lt_discoveryExponent` — the strict inequality between the two
  orders.

## Modeling decisions

* **Pricing coordinates.** The pricing is read off the charge and the shares: the solved charge
  solves the harmonic fixed point, and the probabilities are its output. No probability is chosen.
* **The skeleton is the branching one.** Its single production `true` places two occurrences of
  the rule, which is what makes the powered system quadratic rather than affine — and is exactly
  the shape the component criterion does not decide.
* **The discovery exponent is computed through the powered system**, not through a count of
  derivations by size: the least-solution property of the powered sum turns the question into the
  solvability of a quadratic.

## Scope

This module is a witness: a hand-built skeleton showing that the reading of the discovery exponent
as a component's block-radius order,
`PricedGrammars.PoweredDivergence.exists_componentOrder_eq_discoveryExponent`, fails
without its hypothesis that every reachable production carries at most one reference; nothing here
is a result about every admissible grammar.

One skeleton, one charge and one share vector. Nothing here says anything about other branching
shapes, about the size of the gap in general, or about whether the component criterion is sharp on
some other branching skeleton.

## Tags

witness, branching skeleton, golden ratio, powered system, quadratic, discovery exponent,
spectral radius
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace BranchingDivergence

open Skeleton

/-! ### The skeleton and its constants -/

/-- **The branching skeleton**, with one rule, `A → ⟨A⟩⟨A⟩ | ε`: the production `true` places two
occurrences of the rule, the production `false` none. -/
def treeSkeleton : Skeleton Unit where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The golden solved charge**: the golden ratio `(1 + √5)/2`, the solved charge of the branching
skeleton at the unit charge and equal shares (`solvedCharge_eq`). -/
noncomputable def goldenSolvedCharge : ℝ := (1 + Real.sqrt 5) / 2

/-- **The branching probability** `(3 − √5)/4`: the probability of the branching production of the
branching skeleton at the unit charge and equal shares (`output_true_eq`). -/
noncomputable def stayOutput : ℝ := (3 - Real.sqrt 5) / 4

/-! ### Arithmetic of the golden ratio -/

/-- The square root of five lies between two and three. -/
theorem sqrt_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- The golden solved charge is positive. -/
theorem goldenSolvedCharge_pos : 0 < goldenSolvedCharge := by
  have h := sqrt_five_bounds.1
  rw [goldenSolvedCharge]
  linarith

/-- The golden solved charge `Γ̄` solves `Γ̄² = Γ̄ + 1`. -/
theorem goldenSolvedCharge_sq : goldenSolvedCharge ^ 2 = goldenSolvedCharge + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenSolvedCharge]
  nlinarith

/-- The branching probability lies strictly between zero and one half. -/
theorem stayOutput_bounds : 0 < stayOutput ∧ stayOutput < 1 / 2 := by
  have h := sqrt_five_bounds
  rw [stayOutput]
  constructor <;> linarith [h.1, h.2]

/-- The probability of the terminating production, one minus the branching probability, is
`(1 + √5)/4`. -/
theorem one_sub_stayOutput : 1 - stayOutput = (1 + Real.sqrt 5) / 4 := by
  rw [stayOutput]; ring

/-! ### The skeleton's readings -/

/-- The reference multiplicities of the branching skeleton: two at the branching production, none at
the terminating one. -/
@[simp] theorem treeSkeleton_mult (p : Bool) :
    treeSkeleton.mult () p () = if p then 2 else 0 := rfl

/-- The rule of the branching skeleton carries two productions. -/
@[simp] theorem treeSkeleton_n : treeSkeleton.n () = 2 := Fintype.card_bool

/-- The production charge of the branching skeleton at the unit charge and a value `x` of the rule:
`1 + 2x` at the branching production and `1` at the terminating one. -/
theorem prodCharge_eq (x : ℝ) (p : Bool) :
    treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => x) (R := ()) p
      = if p then 1 + 2 * x else 1 := by
  change treeSkeleton.unitCharge () p + ∑ S : Unit, (treeSkeleton.mult () p S : ℝ) * x = _
  cases p <;> simp [Skeleton.unitCharge, Finset.univ_unique]

/-- The charged operator of the branching skeleton at the unit charge and equal shares is
`x ↦ 2 / ((1 + 2x)⁻¹ + 1)`. -/
theorem chargedPhiAtShares_eq (x : ℝ) :
    treeSkeleton.chargedPhiAtShares treeSkeleton.unitCharge treeSkeleton.equalShares (fun _ => x) ()
      = 2 / ((1 + 2 * x)⁻¹ + 1) := by
  change ((treeSkeleton.n () : ℝ) /
    ∑ p : Bool, treeSkeleton.equalShares () p *
      (treeSkeleton.prodCharge treeSkeleton.unitCharge (fun _ => x) (R := ()) p)⁻¹) = _
  rw [treeSkeleton_n, Fintype.sum_bool]
  simp only [Skeleton.equalShares, Skeleton.unitCharge, one_mul, prodCharge_eq]
  norm_num

/-! ### The pricing and its solved charge -/

/-- **The golden solved charge is a fixed point of the charged operator** of the branching skeleton
at the unit charge and equal shares. -/
theorem isNonnegFixedPoint_goldenSolvedCharge :
    treeSkeleton.IsNonnegFixedPoint treeSkeleton.unitCharge treeSkeleton.equalShares
      (fun _ => goldenSolvedCharge) := by
  refine ⟨fun _ => goldenSolvedCharge_pos.le, fun R => ?_⟩
  cases R
  rw [chargedPhiAtShares_eq]
  have hpos : (0 : ℝ) < 1 + 2 * goldenSolvedCharge := by linarith [goldenSolvedCharge_pos]
  have hD : (0 : ℝ) < (1 + 2 * goldenSolvedCharge)⁻¹ + 1 := by positivity
  rw [div_eq_iff hD.ne']
  field_simp
  nlinarith [goldenSolvedCharge_sq]

/-- **Every nonnegative fixed point of the charged operator is the golden solved charge.** Here the
operator is that of the branching skeleton at the unit charge and equal shares. -/
theorem eq_goldenSolvedCharge_of_fixed {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (hfix : treeSkeleton.chargedPhiAtShares treeSkeleton.unitCharge treeSkeleton.equalShares
      (fun _ => Γ) () = Γ) : Γ = goldenSolvedCharge := by
  rw [chargedPhiAtShares_eq] at hfix
  have hpos : (0 : ℝ) < 1 + 2 * Γ := by linarith
  have hD : (0 : ℝ) < (1 + 2 * Γ)⁻¹ + 1 := by positivity
  rw [div_eq_iff hD.ne'] at hfix
  have hΓ2 : Γ ^ 2 = Γ + 1 := by
    field_simp at hfix
    nlinarith [hfix]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb := sqrt_five_bounds
  have hfac : (Γ - goldenSolvedCharge) * (Γ - (1 - Real.sqrt 5) / 2) = 0 := by
    rw [goldenSolvedCharge]
    nlinarith [hΓ2, h5]
  rcases mul_eq_zero.1 hfac with h | h
  · linarith
  · exfalso
    have : Γ = (1 - Real.sqrt 5) / 2 := by linarith
    rw [this] at hΓ
    linarith [hb.1]

/-- **The pricing exists** on the branching skeleton at the unit charge and equal shares. -/
theorem exists_pricedGrammar : ∃ P : treeSkeleton.PricedGrammar,
    P.charge = treeSkeleton.unitCharge ∧ P.shares = treeSkeleton.equalShares :=
  ⟨⟨treeSkeleton.unitCharge, treeSkeleton.equalShares, fun _ => goldenSolvedCharge,
    fun _ _ => one_pos, Skeleton.isShareVector_equalShares,
    isNonnegFixedPoint_goldenSolvedCharge⟩, rfl, rfl⟩

/-- **The solved charge is the golden ratio**, the golden solved charge. Here the pricing is that of
the branching skeleton at the unit charge and equal shares. -/
theorem solvedCharge_eq (P : treeSkeleton.PricedGrammar) (hc : P.charge = treeSkeleton.unitCharge)
    (hs : P.shares = treeSkeleton.equalShares) : P.solvedCharge () = goldenSolvedCharge := by
  have hfun : (fun _ : Unit => P.solvedCharge ()) = P.solvedCharge := funext fun u => by
      cases u; rfl
  have hfix := P.isFixedPoint.2 ()
  rw [hc, hs, ← hfun] at hfix
  exact eq_goldenSolvedCharge_of_fixed (P.isFixedPoint.1 ()) hfix

/-- **The branching production is drawn with probability `(3 − √5)/4`**, the branching probability.
Here the pricing is that of the branching skeleton at the unit charge and equal shares. -/
theorem output_true_eq (P : treeSkeleton.PricedGrammar) (hc : P.charge = treeSkeleton.unitCharge)
    (hs : P.shares = treeSkeleton.equalShares) : P.output () true = stayOutput := by
  have hfun : (fun _ : Unit => P.solvedCharge ()) = P.solvedCharge := funext fun u => by
      cases u; rfl
  have hw := solvedCharge_eq P hc hs
  have hcm : treeSkeleton.prodCharge P.charge P.solvedCharge (R :=
      ()) true = 1 + 2 * goldenSolvedCharge := by
    rw [hc, ← hfun, hw, prodCharge_eq]
    norm_num
  have hpo := Skeleton.pricingOutput_apply treeSkeleton P.charge P.shares P.solvedCharge ()
    (true : treeSkeleton.Production ())
  rw [Skeleton.PricedGrammar.output_eq, hpo, hcm, hs, hw, treeSkeleton_n]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb := sqrt_five_bounds
  simp only [Skeleton.equalShares, Skeleton.unitCharge,
      goldenSolvedCharge, stayOutput]
  have hne : (2 : ℝ) + Real.sqrt 5 ≠ 0 := by linarith [hb.1]
  field_simp
  push_cast
  linear_combination (4 : ℝ) * h5

/-- **The terminating production is drawn with the complementary probability**, one minus the
branching probability. Here the pricing is that of the branching skeleton at the unit charge and
equal shares. -/
theorem output_false_eq (P : treeSkeleton.PricedGrammar) (hc : P.charge = treeSkeleton.unitCharge)
    (hs : P.shares = treeSkeleton.equalShares) : P.output () false = 1 - stayOutput := by
  have hfun : (fun _ : Unit => P.solvedCharge ()) = P.solvedCharge := funext fun u => by
      cases u; rfl
  have hw := solvedCharge_eq P hc hs
  have hcm : treeSkeleton.prodCharge P.charge P.solvedCharge (R := ()) false = 1 := by
    rw [hc, ← hfun, hw, prodCharge_eq]
    norm_num
  have hpo := Skeleton.pricingOutput_apply treeSkeleton P.charge P.shares P.solvedCharge ()
    (false : treeSkeleton.Production ())
  rw [Skeleton.PricedGrammar.output_eq, hpo, hcm, hs, hw, treeSkeleton_n,
    one_sub_stayOutput]
  simp only [Skeleton.equalShares, Skeleton.unitCharge, goldenSolvedCharge]
  norm_num
  ring

/-! ### The block radius of the single component -/

/-- **The powered transfer matrix of the pricing** is `2·p^β` at every real order `β`, `p` the
branching probability. Here the pricing is that of the branching skeleton at the unit charge and
equal shares. -/
theorem poweredMatrix_apply (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares)
    (β : ℝ) : P.poweredMatrix β () () = 2 * stayOutput ^ β := by
  rw [Skeleton.PricedGrammar.poweredMatrix_eq]
  change ∑ p : Bool, P.output () p ^ β * ((treeSkeleton.mult () p () : ℕ) : ℝ) = _
  rw [Fintype.sum_bool, output_true_eq P hc hs, output_false_eq P hc hs]
  simp only [treeSkeleton_mult, if_true]
  norm_num
  ring

/-- **The principal block on the single component is the matrix itself**, for every real matrix
indexed by one rule. -/
theorem blockOn_singleton (A : Matrix Unit Unit ℝ) :
    A.blockOn ((({()} : Finset Unit) : Set Unit)) = A := by
  ext i j
  cases i
  cases j
  exact Matrix.blockOn_of_mem (by simp) (by simp)

/-- **The block radius of the single component** is `2·p^β` for the powered transfer matrix at every
real order `β`, `p` the branching probability. Here the pricing is that of the branching skeleton at
the unit charge and equal shares. -/
theorem componentRadius_poweredMatrix (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares)
    (β : ℝ) : Matrix.componentRadius (P.poweredMatrix β) {()} = 2 * stayOutput ^ β := by
  have hp0 : 0 < stayOutput := stayOutput_bounds.1
  have hc0 : (0 : ℝ) ≤ 2 * stayOutput ^ β := by positivity
  have hrow : ∀ i : Unit, ∑ j : Unit, (P.poweredMatrix β) i j = 2 * stayOutput ^ β := by
    intro i
    cases i
    rw [Finset.univ_unique]
    simp only [Finset.sum_singleton]
    exact poweredMatrix_apply P hc hs β
  have hnn : ∀ i j : Unit, 0 ≤ (P.poweredMatrix β) i j := by
    intro i j
    cases i
    cases j
    rw [poweredMatrix_apply P hc hs β]
    exact hc0
  rw [Matrix.componentRadius_eq, Matrix.realRadius, blockOn_singleton,
    Matrix.spectralRadius_eq_of_rowSum hnn hc0 hrow, ENNReal.toReal_ofReal hc0]

/-! ### The order where the block radius is one -/

/-- **The component order** `ln 2 / ln(1/p)`, `p` the branching probability: the order at which the
block radius of the single component is one (`componentRadius_componentOrder`). -/
noncomputable def componentOrder : ℝ := Real.log 2 / Real.log (1 / stayOutput)

/-- The logarithm of the reciprocal of the branching probability is positive. -/
theorem log_inv_stayOutput_pos : 0 < Real.log (1 / stayOutput) := by
  have hp0 : 0 < stayOutput := stayOutput_bounds.1
  have hp1 : stayOutput < 1 := lt_trans stayOutput_bounds.2 (by norm_num)
  rw [one_div, Real.log_inv, neg_pos]
  exact Real.log_neg hp0 hp1

/-- **At the component order `β` the value `2·p^β` is one**, `p` the branching probability. -/
theorem two_mul_rpow_componentOrder : 2 * stayOutput ^ componentOrder = 1 := by
  have hp0 : 0 < stayOutput := stayOutput_bounds.1
  have hlog : Real.log stayOutput ≠ 0 := by
    have := log_inv_stayOutput_pos
    rw [one_div, Real.log_inv, neg_pos] at this
    exact ne_of_lt this
  rw [componentOrder, one_div, Real.log_inv, Real.rpow_def_of_pos hp0]
  have hexp : Real.log stayOutput * (Real.log 2 / -Real.log stayOutput) = -Real.log 2 := by
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- **The block radius of the single component is one at the component order.** Here the pricing is
that of the branching skeleton at the unit charge and equal shares. -/
theorem componentRadius_componentOrder (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares) :
    Matrix.componentRadius (P.poweredMatrix componentOrder) {()} = 1 := by
  rw [componentRadius_poweredMatrix P hc hs, two_mul_rpow_componentOrder]

/-! ### The powered system of the pricing -/

/-- The powered weight `p^β` of the branching production is positive at every real order `β`, `p`
the branching probability. -/
theorem rpow_stayOutput_pos (β : ℝ) : 0 < stayOutput ^ β :=
  Real.rpow_pos_of_pos stayOutput_bounds.1 β

/-- The powered weight `(1 − p)^β` of the terminating production is positive at every real order
`β`, `p` the branching probability. -/
theorem rpow_one_sub_stayOutput_pos (β : ℝ) : 0 < (1 - stayOutput) ^ β := by
  refine Real.rpow_pos_of_pos ?_ β
  have := stayOutput_bounds.2
  linarith

/-- **The powered operator of the pricing is the quadratic** `y ↦ p^β·y² + (1−p)^β` at every real
order `β`, `p` the branching probability. Here the pricing is that of the branching skeleton at the
unit charge and equal shares. -/
theorem poweredStep_eq (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares)
    (β : ℝ) (Y : Unit → ℝ≥0∞) :
    treeSkeleton.poweredStep P.output β Y () =
      ENNReal.ofReal (stayOutput ^ β) * Y () ^ 2 + ENNReal.ofReal ((1 - stayOutput) ^ β) := by
  rw [treeSkeleton.poweredStep_apply P.output β Y]
  change ∑ p : Bool, ENNReal.ofReal (P.output () p) ^ β *
    ∏ S : Unit, Y S ^ treeSkeleton.mult () p S = _
  rw [Fintype.sum_bool, output_true_eq P hc hs, output_false_eq P hc hs,
    ENNReal.ofReal_rpow_of_pos stayOutput_bounds.1,
    ENNReal.ofReal_rpow_of_pos (by linarith [stayOutput_bounds.2] : (0 : ℝ) < 1 - stayOutput)]
  simp [Finset.univ_unique]

/-- **Where the quadratic `y = p^β·y² + (1−p)^β` has a real root the powered sum is finite**: at an
order `β ≥ 0` with `4·p^β·(1−p)^β ≤ 1`, `p` the branching probability. The smaller root is a
solution of the powered system, and the powered sum is its least solution. Here the pricing is that
of the branching skeleton at the unit charge and equal shares. -/
theorem poweredSum_ne_top_of_le (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares)
    {β : ℝ} (hβ : 0 ≤ β)
    (hd : 4 * (stayOutput ^ β * (1 - stayOutput) ^ β) ≤ 1) :
    treeSkeleton.poweredSum P.output β () ≠ ⊤ := by
  have ha : 0 < stayOutput ^ β := rpow_stayOutput_pos β
  have hb : 0 < (1 - stayOutput) ^ β := rpow_one_sub_stayOutput_pos β
  have hd0 : 0 ≤ 1 - 4 * (stayOutput ^ β * (1 - stayOutput) ^ β) := by linarith
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      r ^ 2 = 1 - 4 * (stayOutput ^ β * (1 - stayOutput) ^ β) := by
    refine ⟨Real.sqrt (1 - 4 * (stayOutput ^ β * (1 - stayOutput) ^ β)), Real.sqrt_nonneg _, ?_,
      Real.sq_sqrt hd0⟩
    nlinarith [Real.sq_sqrt hd0,
      Real.sqrt_nonneg (1 - 4 * (stayOutput ^ β * (1 - stayOutput) ^ β)), mul_pos ha hb]
  have hy0 : 0 ≤ (1 - r) / (2 * stayOutput ^ β) := div_nonneg (by linarith) (by linarith)
  have hfix : stayOutput ^ β * ((1 - r) / (2 * stayOutput ^ β)) ^ 2 + (1 - stayOutput) ^ β
      = (1 - r) / (2 * stayOutput ^ β) := by
    field_simp
    linear_combination hr2
  have hstep : treeSkeleton.poweredStep P.output β
      (fun _ => ENNReal.ofReal ((1 - r) / (2 * stayOutput ^ β)))
      = fun _ => ENNReal.ofReal ((1 - r) / (2 * stayOutput ^ β)) := by
    funext R
    cases R
    rw [poweredStep_eq P hc hs, ← ENNReal.ofReal_pow hy0, ← ENNReal.ofReal_mul ha.le,
      ← ENNReal.ofReal_add (by positivity) hb.le, hfix]
  have hle := BatchCollision.poweredSum_le_of_poweredStep_le P.output
    P.output_isProperLaw hβ (le_of_eq hstep) ()
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- **Where the quadratic `y = p^β·y² + (1−p)^β` has no real root the powered sum is infinite**: at
an order `β ≥ 0` with `4·p^β·(1−p)^β > 1`, `p` the branching probability. A finite powered sum would
be a real root. Here the pricing is that of the branching skeleton at the unit charge and equal
shares. -/
theorem poweredSum_eq_top_of_lt (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares)
    {β : ℝ} (hβ : 0 ≤ β)
    (hd : 1 < 4 * (stayOutput ^ β * (1 - stayOutput) ^ β)) :
    treeSkeleton.poweredSum P.output β () = ⊤ := by
  by_contra hne
  have ha : 0 < stayOutput ^ β := rpow_stayOutput_pos β
  have hb : 0 < (1 - stayOutput) ^ β := rpow_one_sub_stayOutput_pos β
  have hstep := congrFun (BatchCollision.poweredStep_poweredSum P.output
    P.output_isProperLaw hβ) ()
  rw [poweredStep_eq P hc hs] at hstep
  have hsq : treeSkeleton.poweredSum P.output β () ^ 2 ≠ ⊤ := by
    exact ENNReal.pow_ne_top hne
  have hterm : ENNReal.ofReal (stayOutput ^ β) * treeSkeleton.poweredSum P.output β () ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsq
  have htoReal := congrArg ENNReal.toReal hstep
  rw [ENNReal.toReal_add hterm ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le] at htoReal
  set y := (treeSkeleton.poweredSum P.output β ()).toReal with hy
  have hkey : (2 * stayOutput ^ β * y - 1) ^ 2
      = 1 - 4 * (stayOutput ^ β * (1 - stayOutput) ^ β) := by
    nlinarith [htoReal]
  nlinarith [sq_nonneg (2 * stayOutput ^ β * y - 1), hkey]

/-! ### The discovery exponent -/

/-- **The divergence order** `ln 4 / ln(1/(p·(1−p)))`, `p` the branching probability: the order
below which the powered sums of the branching skeleton diverge at the unit charge and equal shares
(`discoveryExponent_eq`). -/
noncomputable def divergenceOrder : ℝ :=
  Real.log 4 / Real.log (1 / (stayOutput * (1 - stayOutput)))

/-- The product `p·(1 − p)` of the two probabilities, `p` the branching probability, lies strictly
between zero and one. -/
theorem product_bounds : 0 < stayOutput * (1 - stayOutput) ∧ stayOutput * (1 - stayOutput) < 1 := by
  have h0 := stayOutput_bounds.1
  have h2 := stayOutput_bounds.2
  constructor
  · nlinarith
  · nlinarith

/-- The logarithm of the reciprocal of the product `p·(1 − p)` is positive, `p` the branching
probability. -/
theorem log_inv_product_pos : 0 < Real.log (1 / (stayOutput * (1 - stayOutput))) := by
  rw [one_div, Real.log_inv, neg_pos]
  exact Real.log_neg product_bounds.1 product_bounds.2

/-- **At the divergence order the power of the product `p·(1 − p)` is one quarter**, `p` the
branching probability. -/
theorem rpow_divergenceOrder : (stayOutput * (1 - stayOutput)) ^ divergenceOrder = 1 / 4 := by
  have hq0 : 0 < stayOutput * (1 - stayOutput) := product_bounds.1
  have hlog : Real.log (stayOutput * (1 - stayOutput)) ≠ 0 := by
    have := log_inv_product_pos
    rw [one_div, Real.log_inv, neg_pos] at this
    exact ne_of_lt this
  rw [divergenceOrder, one_div, Real.log_inv, Real.rpow_def_of_pos hq0]
  have hexp : Real.log (stayOutput * (1 - stayOutput)) *
      (Real.log 4 / -Real.log (stayOutput * (1 - stayOutput))) = -Real.log 4 := by
    field_simp
  rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  norm_num

/-- The divergence order is positive. -/
theorem divergenceOrder_pos : 0 < divergenceOrder := by
  rw [divergenceOrder]
  exact div_pos (Real.log_pos (by norm_num)) log_inv_product_pos

/-- **The quadratic `y = p^β·y² + (1−p)^β` has a real root exactly at or above the divergence
order**: `4·p^β·(1−p)^β ≤ 1` exactly when `β` is at least that order, `p` the branching probability.
-/
theorem four_mul_rpow_le_one_iff (β : ℝ) :
    4 * (stayOutput ^ β * (1 - stayOutput) ^ β) ≤ 1 ↔ divergenceOrder ≤ β := by
  have hp0 : (0 : ℝ) ≤ stayOutput := stayOutput_bounds.1.le
  have hq0 : (0 : ℝ) ≤ 1 - stayOutput := by linarith [stayOutput_bounds.2]
  rw [← Real.mul_rpow hp0 hq0]
  constructor
  · intro h
    have hle : (stayOutput * (1 - stayOutput)) ^ β ≤ (stayOutput * (1 - stayOutput)) ^
        divergenceOrder := by
      rw [rpow_divergenceOrder]
      linarith
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one product_bounds.1 product_bounds.2).1 hle
  · intro h
    have hle : (stayOutput * (1 - stayOutput)) ^ β ≤ (stayOutput * (1 - stayOutput)) ^
        divergenceOrder :=
      (Real.rpow_le_rpow_left_iff_of_base_lt_one product_bounds.1 product_bounds.2).2 h
    rw [rpow_divergenceOrder] at hle
    linarith

/-- **The discovery exponent of the pricing is the divergence order.** Here the pricing is that of
the branching skeleton at the unit charge and equal shares. -/
theorem discoveryExponent_eq (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares) :
    P.discoveryExponent () = divergenceOrder := by
  rw [Skeleton.PricedGrammar.discoveryExponent_eq, Skeleton.discoveryExponent_eq]
  have hset : {β : ℝ | 0 ≤ β ∧ treeSkeleton.poweredSum P.output β () ≠ ⊤}
      = Set.Ici divergenceOrder := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hβ0, hβ⟩
      by_contra hlt
      push Not at hlt
      refine hβ (poweredSum_eq_top_of_lt P hc hs hβ0 ?_)
      by_contra hle
      push Not at hle
      exact absurd ((four_mul_rpow_le_one_iff β).1 hle) (not_le.2 hlt)
    · intro hle
      have hβ0 : 0 ≤ β := le_trans divergenceOrder_pos.le hle
      exact ⟨hβ0, poweredSum_ne_top_of_le P hc hs hβ0 ((four_mul_rpow_le_one_iff β).2 hle)⟩
  rw [hset, csInf_Ici]

/-- **The component order is strictly below the divergence order**: the branching probability `p` is
strictly below one half, so `ln(1/p)` is larger than `ln(1/(1−p))`. -/
theorem componentOrder_lt_divergenceOrder : componentOrder < divergenceOrder := by
  have hp0 : 0 < stayOutput := stayOutput_bounds.1
  have hhalf : stayOutput < 1 / 2 := stayOutput_bounds.2
  have hq0 : 0 < 1 - stayOutput := by linarith
  have hL1 : 0 < Real.log (1 / stayOutput) := log_inv_stayOutput_pos
  have hL2 : 0 < Real.log (1 / (1 - stayOutput)) := by
    rw [one_div, Real.log_inv, neg_pos]
    exact Real.log_neg hq0 (by linarith)
  have hsplit : Real.log (1 / (stayOutput * (1 - stayOutput)))
      = Real.log (1 / stayOutput) + Real.log (1 / (1 - stayOutput)) := by
    rw [one_div, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_inv,
      Real.log_mul hp0.ne' hq0.ne']
    ring
  have hlt : Real.log (1 / (1 - stayOutput)) < Real.log (1 / stayOutput) := by
    refine Real.log_lt_log (by positivity) ?_
    exact (one_div_lt_one_div hq0 hp0).2 (by linarith)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [componentOrder, divergenceOrder, hsplit, hlog4, div_lt_div_iff₀ hL1 (by linarith)]
  nlinarith [hlt, hL1, hL2, hlog2]

/-! ### The packaged statement -/

/-- **On the branching skeleton the component order is strictly below the discovery exponent**: on
`A → ⟨A⟩⟨A⟩ | ε` at every pricing at the unit charge and equal shares,
`ln 2 / ln(1/p) < ln 4 / ln(1/(p(1−p)))` with `p = (3 − √5)/4`, the right side being the discovery
exponent. -/
theorem componentOrder_lt_discoveryExponent (P : treeSkeleton.PricedGrammar)
    (hc : P.charge = treeSkeleton.unitCharge) (hs : P.shares = treeSkeleton.equalShares) :
    Real.log 2 / Real.log (1 / ((3 - Real.sqrt 5) / 4)) < P.discoveryExponent () := by
  rw [discoveryExponent_eq P hc hs]
  exact componentOrder_lt_divergenceOrder

open Filter Topology in
/-- The branching skeleton is productive: its terminating production references no rule. -/
theorem treeSkeleton_productive :
    PricedGrammars.BranchingDivergence.treeSkeleton.Productive :=
  fun _ => IsProductive.step false fun _ h => (h rfl).elim

end BranchingDivergence

end PricedGrammars
