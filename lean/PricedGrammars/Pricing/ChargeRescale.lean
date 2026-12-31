/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput

/-!
# Rescaling a charge, and the normal form of a positive charge

Multiplying a charge `γ` by a scalar `a` and a state `x` by the same scalar multiplies every
production charge `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)` by `a`. Every object built from production
charges is homogeneous in the pair `(γ, x)`: the charged operator at shares `Φ_{γ,m}` has degree
one, while the pricing output, the mean matrix and the tangent map have degree zero. This file
proves these identities at a general real function `γ` in place of the charge and a general share
family `m` (no positivity or normalisation), carries them to the objects of the solve layer (fixed
points, super- and subsolutions, the structural bound, the scheduled iteration, the stopping rule,
the from-zero solve) and of an external law's readings (charge vector, accumulated charge,
production charges, and the chart in both directions), and records the normal form
`γ = γ_min·(1 + (γ/γ_min − 1))` of a positive charge `γ` with least charge `γ_min`, through which
the charged operator at `γ` is the step-charge operator of the normal-form skeleton, rescaled.

## Main results

* `ChargeRescale.prodChargeFun_smul_smul` — production charges have degree one:
  `(aγ)_{ax} = a·γ_x`. The same for the operator, `Φ_{aγ,m}(ax) = a·Φ_{γ,m}(x)`, is
  `Skeleton.chargedPhiAtShares_smul_smul`.
* `ChargeRescale.pricingOutput_smul_smul`, `ChargeRescale.meanMat_smul_smul`,
  `ChargeRescale.tangentMap_smul_smul` — the pricing output, its mean matrix and the tangent map
  have degree zero.
* `ChargeRescale.isNonnegFixedPoint_smul_iff`, `ChargeRescale.isSupersolution_smul_iff`,
  `ChargeRescale.isSubsolution_smul_iff` — at `a > 0`, `Γ̄` is a nonnegative fixed point (a
  supersolution, a subsolution) at `γ` iff `a·Γ̄` is one at `a·γ`.
* `ChargeRescale.structuralBound_smul` — `bnd_{aγ,m} = a·bnd_{γ,m}` at every rule and every `a`.
* `ChargeRescale.chargedIter_smul_smul`, `ChargeRescale.stopsAt_smul_iff` — the scheduled
  iteration from `a·x₀` at `a·γ` is `a` times the iteration from `x₀` at `γ`, state for state, and
  the stopping rule at tolerance `ε` there is the stopping rule at tolerance `ε/a` here.
* `ChargeRescale.chargedLfp_smul`, `ChargeRescale.chart_smul` — the from-zero solve
  scales (at `a ≥ 0`) and the chart is unchanged (at `a > 0`).
* `ChargeRescale.expectedCharge_smul`, `ChargeRescale.chartInv_smul` — the accumulated charge at
  an external law scales and the share vector the chart reads off the law is unchanged.
* `ChargeRescale.leastCharge_mul_one_add_normalCost`, `ChargeRescale.stepCharge_normalFormGraph`,
  `ChargeRescale.chargedPhiAtShares_eq_smul_normalFormGraph`,
  `ChargeRescale.isNonnegFixedPoint_iff_normalFormGraph` — the normal form: `γ = γ_min·(1 + cost)`,
  the step charge of the normal-form skeleton is `γ/γ_min`, `Φ_{γ,m}(x) = γ_min·Φ^{step}_m(x/γ_min)`
  on that skeleton, and `Γ` is a nonnegative fixed point at `γ` iff `Γ/γ_min` is a nonnegative
  step-charge fixed point there.
* `ChargeRescale.chartInv_smul_of_pos` — the invariance of the chart preimage under a positive scale
  of the charge.
* `Skeleton.prodChargeFun_const_apply` — at a constant state `x`, the production charge is
  `γ_x(p) = γ(p) + (Σ_S c_p(S))·x`.

## Modeling decisions

* **Rescaling is scalar multiplication of functions.** A rescaled charge is `a • γ` and a
  rescaled state `a • x` (pointwise products), so no new object is introduced.
* **Minimal hypotheses.** Production charges, the operator, the structural bound, the scheduled
  iteration and the law's charge vector and expected charge scale at every `a` (Lean's
  `0⁻¹ = 0` makes the operator vanish at `a = 0` on both sides); the identities of degree zero
  (output, mean matrix, tangent map, the shares the chart reads off a law) need `a ≠ 0`, and Lean's
  `a / 0 = 0` makes them hold at vanishing production charges as well; the from-zero
  solve scales at `a ≥ 0` (a real supremum); the statements that compare orders (nonnegativity,
  `≤`, tolerances) and the
  chart need `a > 0`. No positivity of the function `γ` in place of the charge or of the shares, no
  fairness of the schedule and no sign of the start is needed by any identity here.
* **The normal-form skeleton is read through the operator.** `normalFormGraph` has the same
  productions and multiplicities as the skeleton; every operator that does not read the `cost`
  field is definitionally the same on both, and only its step charge `1 + cost` carries `γ/γ_min`.

## Scope

Algebraic identities only. Nothing here proves that a fixed point exists, that the from-zero
solve is a fixed point, that the chart is a bijection, or any property of the step family; the
normal form transports statements about the step-charge operator of the normal-form skeleton to
the charge `γ`, but no such statement is proved here.

## Tags

rescaling, homogeneity, charge, normal form, chart
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ChargeRescale

open Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Production charges and the operator -/

/-- The production charge of the rescaled charge at the rescaled state is the rescaled production
charge. -/
theorem prodCharge_smul_smul (γ : G.ProdFun) (x : V → ℝ) (a : ℝ) {R : V} (p : G.Production R) :
    G.prodCharge (a • γ) (a • x) p = a * G.prodCharge γ x p := by
  simp only [prodCharge, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- **Production charges have degree one**: `(aγ)_{ax} = a·γ_x`. -/
theorem prodChargeFun_smul_smul (γ : G.ProdFun) (x : V → ℝ) (a : ℝ) :
    G.prodChargeFun (a • γ) (a • x) = a • G.prodChargeFun γ x := by
  funext R p
  exact prodCharge_smul_smul G γ x a p

/-- **The pricing output has degree zero**: `P_{aγ,m,ax} = P_{γ,m,x}`, at every `a ≠ 0`. -/
theorem pricingOutput_smul_smul (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.pricingOutput (a • γ) m (a • x) = G.pricingOutput γ m x := by
  funext R p
  rw [pricingOutput_apply, pricingOutput_apply, prodCharge_smul_smul]
  rw [show m R p * (a • x) R = a * (m R p * x R) by simp only [Pi.smul_apply, smul_eq_mul]; ring,
    show (G.n R : ℝ) * (a * G.prodCharge γ x p) = a * ((G.n R : ℝ) * G.prodCharge γ x p) by ring,
    mul_div_mul_left _ _ ha]

/-- **The mean matrix has degree zero**: `M_{aγ,m,ax} = M_{γ,m,x}`, at every `a ≠ 0`. -/
theorem meanMat_smul_smul (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.meanMat (a • γ) m (a • x) = G.meanMat γ m x := by
  unfold meanMat
  rw [pricingOutput_smul_smul G γ m x ha]

/-- **The tangent map has degree zero**: `D^{aγ}_{ax} = D^γ_x`, at every `a ≠ 0` and every
state (no positivity of the production charges is needed, by Lean's `a / 0 = 0`). -/
theorem tangentMap_smul_smul (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ} (ha : a ≠ 0) :
    G.tangentMap (a • γ) m (a • x) = G.tangentMap γ m x := by
  ext R S
  rw [tangentMap_apply, tangentMap_apply, Skeleton.chargedPhiAtShares_smul_smul]
  have hsum : ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge (a • γ) (a • x) p ^ 2
      = (a ^ 2)⁻¹ * ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ x p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [prodCharge_smul_smul, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [hsum, Pi.smul_apply, smul_eq_mul, mul_pow]
  field_simp

/-! ### Fixed points, super- and subsolutions -/

/-- **Fixed points scale**: at `a > 0`, `Γ` is a nonnegative fixed point of `Φ_{γ,m}` iff `a·Γ` is
one of `Φ_{aγ,m}`. -/
theorem isNonnegFixedPoint_smul_iff (γ m : G.ProdFun) (Γ : V → ℝ) {a : ℝ} (ha : 0 < a) :
    G.IsNonnegFixedPoint γ m Γ ↔ G.IsNonnegFixedPoint (a • γ) m (a • Γ) := by
  unfold IsNonnegFixedPoint
  rw [Skeleton.chargedPhiAtShares_smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left ha,
    mul_right_inj' ha.ne']

/-- **Supersolutions scale**: at `a > 0`, `y` is a supersolution of `Φ_{γ,m}` iff `a·y` is a
supersolution of `Φ_{aγ,m}`. -/
theorem isSupersolution_smul_iff (γ m : G.ProdFun) (y : V → ℝ) {a : ℝ} (ha : 0 < a) :
    G.IsSupersolution γ m y ↔ G.IsSupersolution (a • γ) m (a • y) := by
  unfold IsSupersolution
  rw [Skeleton.chargedPhiAtShares_smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left ha,
    mul_le_mul_iff_of_pos_left ha]

/-- **Subsolutions scale**: at `a > 0`, `x` is a subsolution of `Φ_{γ,m}` iff `a·x` is a
subsolution of `Φ_{aγ,m}`. -/
theorem isSubsolution_smul_iff (γ m : G.ProdFun) (x : V → ℝ) {a : ℝ} (ha : 0 < a) :
    G.IsSubsolution γ m x ↔ G.IsSubsolution (a • γ) m (a • x) := by
  unfold IsSubsolution
  rw [Skeleton.chargedPhiAtShares_smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left ha,
    mul_le_mul_iff_of_pos_left ha]

/-! ### The structural bound -/

/-- **The structural bound scales**: `B_{aγ,m}(R) = a·B_{γ,m}(R)` at every rule and every `a`
(both sides vanish at non-productive rules). -/
theorem structuralBound_smul (γ m : G.ProdFun) (a : ℝ) (R : V) :
    G.structuralBound (a • γ) m R = a * G.structuralBound γ m R := by
  induction hk : G.depth R using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    rw [structuralBound, structuralBound]
    split_ifs with h
    · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm a, mul_add a, Finset.mul_sum]
      congr 2
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hS : G.depth S.1 < k :=
        hk ▸ (G.exists_witness_production h).choose_spec S.1
          (Finset.mem_filter.mp S.2).2
      rw [ih _ hS S.1 rfl, mul_left_comm]
    · rw [mul_zero]

/-! ### The scheduled iteration and the stopping rule -/

section Iteration

variable [DecidableEq V]

/-- **The scheduled iteration scales state for state**: from `a·x₀` at `a·γ`, state `t` is `a`
times state `t` from `x₀` at `γ`, for every schedule and every `a`. -/
theorem chargedIter_smul_smul (γ m : G.ProdFun) (U : ℕ → Finset V) (x₀ : V → ℝ) (a : ℝ)
    (t : ℕ) : G.chargedIter (a • γ) m U (a • x₀) t = a • G.chargedIter γ m U x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext R
    rw [chargedIter_succ, Pi.smul_apply, chargedIter_succ, ih,
  Skeleton.chargedPhiAtShares_smul_smul]
    split_ifs <;> rfl

/-- **Stop windows scale**: at `a > 0`, `[s, t)` is a stop window at tolerance `ε` for the
iteration from `a·x₀` at `a·γ` iff it is one at tolerance `ε/a` for the iteration from `x₀` at
`γ`. -/
theorem isStopWindow_smul_iff (γ m : G.ProdFun) (U : ℕ → Finset V) (x₀ : V → ℝ) (ε : ℝ)
    {a : ℝ} (ha : 0 < a) (s t : ℕ) :
    G.IsStopWindow (a • γ) m U (a • x₀) ε s t ↔ G.IsStopWindow γ m U x₀ (ε / a) s t := by
  unfold IsStopWindow
  simp only [chargedIter_smul_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos ha, le_div_iff₀' ha]

/-- **The stopping rule is carried**: at `a > 0`, the rule at tolerance `ε` stops at `t` for the
iteration from `a·x₀` at `a·γ` iff the rule at tolerance `ε/a` stops at `t` for the iteration
from `x₀` at `γ`. -/
theorem stopsAt_smul_iff (γ m : G.ProdFun) (U : ℕ → Finset V) (x₀ : V → ℝ) (ε : ℝ)
    {a : ℝ} (ha : 0 < a) (t : ℕ) :
    G.StopsAt (a • γ) m U (a • x₀) ε t ↔ G.StopsAt γ m U x₀ (ε / a) t := by
  unfold StopsAt
  simp only [isStopWindow_smul_iff G γ m U x₀ ε ha]

end Iteration

/-! ### The from-zero solve and the chart -/

/-- The synchronous iterates from zero scale: `Φ_{aγ,m}^[k](0) = a·Φ_{γ,m}^[k](0)`. -/
theorem iterate_chargedPhiAtShares_smul_zero (γ m : G.ProdFun) (a : ℝ) (k : ℕ) :
    (G.chargedPhiAtShares (a • γ) m)^[k] (0 : V → ℝ) = a
        • (G.chargedPhiAtShares γ m)^[k] (0 : V → ℝ) := by
  induction k with
  | zero => exact (smul_zero a).symm
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Skeleton.chargedPhiAtShares_smul_smul]

/-- **The from-zero solve scales**: `Γ̄_{aγ,m} = a·Γ̄_{γ,m}` at every `a ≥ 0` (the junk value
`0` at unbounded coordinates is carried as well). -/
theorem chargedLfp_smul (γ m : G.ProdFun) {a : ℝ} (ha : 0 ≤ a) :
    G.chargedLfp (a • γ) m = a • G.chargedLfp γ m := by
  funext R
  rw [chargedLfp_apply, Pi.smul_apply, chargedLfp_apply, smul_eq_mul,
    Real.mul_iSup_of_nonneg ha]
  simp only [iterate_chargedPhiAtShares_smul_zero, Pi.smul_apply, smul_eq_mul]

/-- **The chart is unchanged by rescaling the charge**: `χ_{aγ} = χ_γ` at every `a > 0`. -/
theorem chart_smul (γ m : G.ProdFun) {a : ℝ} (ha : 0 < a) :
    G.chart (a • γ) m = G.chart γ m := by
  rw [chart_eq, chart_eq, chargedLfp_smul G γ m ha.le,
      pricingOutput_smul_smul G γ m _ ha.ne']

/-! ### An external law's readings and the shares the chart reads off it -/

/-- The charge vector of a law scales: `d^{aγ}_Q = a·d^γ_Q`. -/
theorem chargePerNode_smul (γ Q : G.ProdFun) (a : ℝ) :
    G.chargePerNode (a • γ) Q = a • G.chargePerNode γ Q := by
  funext R
  simp only [chargePerNode_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

section ExpectedCharge

variable [DecidableEq V]

/-- **The accumulated charge of a law scales**: `Γ̄^{aγ}_Q = a·Γ̄^γ_Q` at every `a`, for
every law `Q` (the junk value `0` of a non-summable series is carried as well). -/
theorem expectedCharge_smul (γ Q : G.ProdFun) (a : ℝ) :
    G.expectedCharge (a • γ) Q = a • G.expectedCharge γ Q := by
  funext R
  rw [expectedCharge_apply, Pi.smul_apply, expectedCharge_apply,
      chargePerNode_smul, smul_eq_mul]
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact tsum_mul_left

/-- The production charges of a law scale: `Γ̄^{aγ}_Q(·) = a·Γ̄^γ_Q(·)`. -/
theorem prodChargeAtExpected_smul (γ Q : G.ProdFun) (a : ℝ) :
    G.prodChargeAtExpected (a • γ) Q = a • G.prodChargeAtExpected γ Q := by
  unfold prodChargeAtExpected
  rw [expectedCharge_smul, prodChargeFun_smul_smul]

/-- **The share vector the chart reads off a law is unchanged by rescaling the charge**:
`χ⁻¹_{aγ}(Q) = χ⁻¹_γ(Q)` at every `a ≠ 0` and every law `Q`. -/
theorem chartInv_smul (γ Q : G.ProdFun) {a : ℝ} (ha : a ≠ 0) :
    G.chartInv (a • γ) Q = G.chartInv γ Q := by
  funext R p
  rw [chartInv_apply, chartInv_apply, prodChargeAtExpected_smul, expectedCharge_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (G.n R : ℝ) * Q R p * (a * G.prodChargeAtExpected γ Q R p)
      = a * ((G.n R : ℝ) * Q R p * G.prodChargeAtExpected γ Q R p) by ring,
    mul_div_mul_left _ _ ha]

end ExpectedCharge

/-! ### The normal form of a positive charge -/

section NormalForm

variable [Nonempty ((R : V) × G.Production R)]

/-- **The normal form**: a positive charge is `γ = γ_min·(1 + cost)` with `γ_min` its least charge
and `cost = γ/γ_min − 1` the normal-form cost. -/
theorem leastCharge_mul_one_add_normalCost {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (R : V)
    (p : G.Production R) : γ R p = G.leastCharge γ * (1 + G.normalCost γ R p) := by
  have hc : G.leastCharge γ ≠ 0 := ((leastCharge_pos_iff γ).2 hγ).ne'
  rw [normalCost_apply]
  field_simp
  ring

/-- The step charge `1 + cost` of the normal-form skeleton is `γ/γ_min`. Here `γ` is a positive
charge. -/
theorem stepCharge_normalFormGraph {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    (G.normalFormGraph hγ).stepCharge = (G.leastCharge γ)⁻¹ • γ := by
  have hc : G.leastCharge γ ≠ 0 := ((leastCharge_pos_iff γ).2 hγ).ne'
  have key : ∀ R (p : G.Production R), 1 + G.normalCost γ R p = (G.leastCharge γ)⁻¹ * γ R p := by
    intro R p
    rw [normalCost_apply]
    field_simp
    ring
  funext R p
  exact key R p

/-- **The charged operator through the normal form**: `Φ_{γ,m}(x) = γ_min·Φ^{step}_m(x/γ_min)`, the
step-charge operator of the normal-form skeleton, at every share family `m` and every state. Here
`γ` is a positive charge. -/
theorem chargedPhiAtShares_eq_smul_normalFormGraph {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (m : G.ProdFun) (x : V → ℝ) :
    G.chargedPhiAtShares γ m x = G.leastCharge γ •
      (G.normalFormGraph hγ).chargedPhiAtShares (G.normalFormGraph hγ).stepCharge m
        ((G.leastCharge γ)⁻¹ • x) := by
  have hc : G.leastCharge γ ≠ 0 := ((leastCharge_pos_iff γ).2 hγ).ne'
  rw [stepCharge_normalFormGraph]
  change _ = _ • G.chargedPhiAtShares ((G.leastCharge γ)⁻¹ • γ) m ((G.leastCharge γ)⁻¹ • x)
  rw [Skeleton.chargedPhiAtShares_smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **Fixed points through the normal form**: `Γ` is a nonnegative fixed point of `Φ_{γ,m}` iff
`Γ/γ_min` is a nonnegative fixed point of the step-charge operator of the normal-form skeleton. Here
`γ` is a positive charge. -/
theorem isNonnegFixedPoint_iff_normalFormGraph {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (m : G.ProdFun) (Γ : V → ℝ) :
    G.IsNonnegFixedPoint γ m Γ ↔
      (G.normalFormGraph hγ).IsNonnegFixedPoint (G.normalFormGraph hγ).stepCharge m
        ((G.leastCharge γ)⁻¹ • Γ) := by
  rw [stepCharge_normalFormGraph]
  exact isNonnegFixedPoint_smul_iff G γ m Γ (inv_pos.2 ((leastCharge_pos_iff γ).2 hγ))

open MeasureTheory Matrix in
open scoped ENNReal in
/-- The chart preimage does not change under a positive scale of the charge. -/
theorem chartInv_smul_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (γ Q : G.ProdFun) {a : ℝ} (ha : (0 : ℝ) < a) :
    G.chartInv (a • γ) Q = G.chartInv γ Q :=
  chartInv_smul G γ Q ha.ne'

end NormalForm

end ChargeRescale

/-- At a constant state `x` the production charge is `γ(p) + c_p·x`, with
`c_p` the number of references of `p`. -/
theorem Skeleton.prodChargeFun_const_apply {V : Type*} [Fintype V]
    (H : PricedGrammars.Skeleton V) (γ : H.ProdFun) (x : ℝ) (R : V) (p : H.Production R) :
    H.prodChargeFun γ (fun _ ↦ x) R p = γ R p + (∑ S, (↑(H.mult R p S) : ℝ)) * x := by
  rw [prodChargeFun_apply, Finset.sum_mul]

end PricedGrammars
