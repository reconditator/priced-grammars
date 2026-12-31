/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Witness.TiedBranchExponentWitness
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# A safe law whose size transform diverges at its radius of convergence, with `h_− = 0`

On the three-rule grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`
(`TiedBranchWitness.skeleton`, with `S = 0`, `A = 1`, `B = 2`), take the rows `(σ, 1 − σ)` at `S`,
`(θ_A, 1 − θ_A)` at `A` and `(θ_B/2, θ_B/2, (1 − θ_B)/3 ×3)` at `B`, with `σ ∈ (0, 1)` and
`0 < θ_B < θ_A < 1`. The law is proper, strictly positive and subcritical, with infinitely many
derivations from `S`; both cyclic components are linear. The size transform from `S` has its radius
of convergence at `1/θ_A` (the chain through `A` diverges there, the branch through `B` only at
`1/θ_B`) and is infinite at the radius; the pressure is affine near order one, so the tangent
intercept at one and the left tangent intercept both vanish.

## Main definitions

* `TiedBranchRadius.startRows` — the rows above, with the start row `(σ, 1 − σ)` free.

## Main results

* `TiedBranchRadius.tied_branch_radius_witness` — the law is safe with infinitely many
  derivations from the start, the radius of convergence is `1/θ_A`, the transform is infinite
  there, every cyclic component is linear, and `h(1) = h_− = 0`.

## Modeling decisions

* The rows are written once as `TiedBranchRadius.startRows`; the witness reads them as a law, and
  the pressure is computed through a pricing output with these rows at the unit charge
  (`Skeleton.exists_pricedGrammar_charge_output`), as in `TiedBranchWitness`.
* "Every cyclic component is linear" is: every rule whose component is not acyclic has a linear
  component (`Condensation.IsLinearComponent`).

## Scope

* A witness on one skeleton, at every `σ ∈ (0, 1)` and every `0 < θ_B < θ_A < 1`; nothing general
  is claimed here.

## Tags

witness, size transform, radius of convergence, tangent intercept
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace TiedBranchRadius

open TiedBranchWitness DerivationLaw

/-- **The rows of the witness with a free start row**: `(σ, 1 − σ)` at the start rule,
`(θ_A, 1 − θ_A)` at the second rule and `(θ_B/2, θ_B/2, (1 − θ_B)/3 ×3)` at the third, on the
three-rule grammar. -/
noncomputable def startRows (σ θA θB : ℝ) : skeleton.ProdFun :=
  fun R p => if R = 0 then (if p.val = 0 then σ else 1 - σ)
    else if R = 1 then (if p.val = 0 then θA else 1 - θA)
    else (if p.val ≤ 1 then θB / 2 else (1 - θB) / 3)

section Witness

variable {σ θA θB : ℝ}

variable (hσ0 : 0 < σ) (hσ1 : σ < 1) (h0 : 0 < θB) (h1 : θB < θA) (h2 : θA < 1)

include hσ0 hσ1 h0 h1 h2 in
/-- The witness's rows are strictly positive on the three-rule grammar. Here `0 < σ < 1` and
`0 < θ_B < θ_A < 1`. -/
theorem startRows_pos : skeleton.IsPositiveLaw (startRows σ θA θB) := by
  intro R p
  rw [startRows]
  split_ifs <;> linarith

include hσ0 hσ1 h0 h1 h2 in
/-- The witness's rows are a proper law of the three-rule grammar. Here `0 < σ < 1` and
`0 < θ_B < θ_A < 1`. -/
theorem startRows_properLaw : skeleton.IsProperLaw (startRows σ θA θB) := by
  have h0r : ∀ p : skeleton.Production 0,
      startRows σ θA θB 0 p = if p.val = 0 then σ else 1 - σ := fun p => by
    rw [startRows, if_pos rfl]
  have h1r : ∀ p : skeleton.Production 1,
      startRows σ θA θB 1 p = if p.val = 0 then θA else 1 - θA := fun p => by
    rw [startRows, if_neg (by decide), if_pos rfl]
  have h2r : ∀ p : skeleton.Production 2,
      startRows σ θA θB 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3 := fun p => by
    rw [startRows, if_neg (by decide), if_neg (by decide)]
  refine ⟨fun R p => (startRows_pos hσ0 hσ1 h0 h1 h2 R p).le, fun R => ?_⟩
  rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
  · rw [Fin.ext h (b := 0), sum_production_zero, h0r, h0r]
    norm_num [toOne, toTwo]
  · rw [Fin.ext h (b := 1), sum_production_one, h1r, h1r]
    norm_num [stayOne, exitOne]
  · rw [Fin.ext h (b := 2), sum_production_two, h2r, h2r, h2r, h2r, h2r]
    norm_num [stayTwoA, stayTwoB, exitTwoA, exitTwoB, exitTwoC]
    ring

include hσ0 hσ1 h0 h1 h2 in
/-- The rows are subcritical: they agree with the subcritical `TiedBranchWitness.rowsAll` off the
start rule, which no production references. Here the rows are the witness's on the three-rule
grammar, `0 < σ < 1` and `0 < θ_B < θ_A < 1`. -/
theorem startRows_subcritical : skeleton.IsSubcriticalLaw (startRows σ θA θB) := by
  refine Skeleton.isSubcriticalLaw_of_eq_off_unreferenced skeleton (r₀ := 0)
    (fun R e => TiedBranchExponent.mult_zero e) (Q := rowsAll θA θB)
    (fun R e => (rowsAll_pos h0 h1 h2 R e).le) (fun R e => (startRows_pos hσ0 hσ1 h0 h1 h2 R e).le)
    (fun R hR e => ?_) (rowsAll_subcritical h0 h1 h2)
  rw [startRows, rowsAll, if_neg hR, if_neg hR]

include hσ0 hσ1 h0 h1 h2 in
/-- **The pressure through a pricing output.** The rows are the output of a priced grammar at the
unit charge, so the pressure from the start is `max(β·ln θ_A, ln 2 + β·ln(θ_B/2))`, affine near
order one, with a vanishing tangent intercept there. Here the rows are the witness's on the
three-rule grammar, `0 < σ < 1` and `0 < θ_B < θ_A < 1`. -/
theorem pressure_startRows :
    (∀ β : ℝ, skeleton.pressure (startRows σ θA θB) 0 β =
      ((max (β * Real.log θA) (Real.log 2 + β * Real.log (θB / 2)) : ℝ) : EReal)) ∧
    (∀ᶠ β in 𝓝 (1 : ℝ), skeleton.realPressure (startRows σ θA θB) 0 β = β * Real.log θA) ∧
    skeleton.tangentIntercept (startRows σ θA θB) 0 1 = 0 := by
  have h1r : ∀ p : skeleton.Production 1,
      startRows σ θA θB 1 p = if p.val = 0 then θA else 1 - θA := fun p => by
    rw [startRows, if_neg (by decide), if_pos rfl]
  have h2r : ∀ p : skeleton.Production 2,
      startRows σ θA θB 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3 := fun p => by
    rw [startRows, if_neg (by decide), if_neg (by decide)]
  obtain ⟨P, -, hout⟩ := Skeleton.exists_pricedGrammar_charge_output
    skeleton_productive (γ := fun _ _ => 1) (fun _ _ => one_pos)
    (startRows_properLaw hσ0 hσ1 h0 h1 h2) (startRows_pos hσ0 hσ1 h0 h1 h2)
    (startRows_subcritical hσ0 hσ1 h0 h1 h2)
  have hA : ∀ p, P.output 1 p = if p.val = 0 then θA else 1 - θA := fun p => by
    rw [hout, h1r]
  have hB : ∀ p, P.output 2 p = if p.val ≤ 1 then θB / 2 else (1 - θB) / 3 := fun p => by
    rw [hout, h2r]
  obtain ⟨hpress, -, hev, htan⟩ := (tied_branch_intercept_witness θA θB h0 h1 h2).2 P hA hB
  refine ⟨fun β => ?_, ?_, ?_⟩
  · rw [← hout, ← P.pressure_eq]
    exact hpress β
  · rw [← hout, ← P.realPressure_eq]
    exact hev
  · rw [← hout, ← P.tangentIntercept_eq]
    exact htan

include hσ0 h0 h1 h2 in
/-- **At every `x ≥ 1/θ_A` the size transform from the start is infinite** at the witness's rows on
the three-rule grammar: the chain through the second rule alone contributes
`σ·(1 − θ_A)·x²·(x·θ_A)^k` at size `k + 2`. Here `0 < σ` and `0 < θ_B < θ_A < 1`. -/
theorem sizeTransform_eq_top_of_le {x : ℝ} (hx : θA⁻¹ ≤ x) :
    BranchingGap.sizeTransform skeleton (startRows σ θA θB) x 0 = ⊤ := by
  have h0r : ∀ p : skeleton.Production 0,
      startRows σ θA θB 0 p = if p.val = 0 then σ else 1 - σ := fun p => by
    rw [startRows, if_pos rfl]
  have h1r : ∀ p : skeleton.Production 1,
      startRows σ θA θB 1 p = if p.val = 0 then θA else 1 - θA := fun p => by
    rw [startRows, if_neg (by decide), if_pos rfl]
  have hθA : 0 < θA := h0.trans h1
  have hx0 : 0 < x := (inv_pos.2 hθA).trans_le hx
  have hxθ : 1 ≤ x * θA := by
    rw [← inv_mul_cancel₀ hθA.ne']
    exact mul_le_mul_of_nonneg_right hx hθA.le
  have hinj : Function.Injective TiedBranchSize.aDeriv := fun j k h => by
    have := congrArg nodeCount h
    rw [TiedBranchSize.nodeCount_aDeriv, TiedBranchSize.nodeCount_aDeriv] at this
    omega
  have hc : 0 < x ^ 2 * (σ * (1 - θA)) := by
    have : 0 < 1 - θA := by linarith
    positivity
  have hterm : ∀ k : ℕ, ENNReal.ofReal (x ^ 2 * (σ * (1 - θA))) ≤
      ENNReal.ofReal x ^ nodeCount (TiedBranchSize.aDeriv k) *
        ENNReal.ofReal ((TiedBranchSize.aDeriv k).prob (startRows σ θA θB)) := by
    intro k
    rw [TiedBranchSize.nodeCount_aDeriv, TiedBranchSize.prob_aDeriv, h0r, h1r, h1r,
      ← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [toOne, stayOne, exitOne, if_true, show (1 : ℕ) ≠ 0 by decide, if_false]
    have hk : 1 ≤ (x * θA) ^ k := one_le_pow₀ hxθ
    have hθ' : 0 ≤ 1 - θA := by linarith
    calc x ^ 2 * (σ * (1 - θA)) = x ^ 2 * (σ * (1 - θA)) * 1 := by ring
      _ ≤ x ^ 2 * (σ * (1 - θA)) * (x * θA) ^ k := by gcongr
      _ = x ^ (k + 2) * (σ * (θA ^ k * (1 - θA))) := by ring
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (x ^ 2 * (σ * (1 - θA))) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hc).ne').symm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal x ^ nodeCount (TiedBranchSize.aDeriv k) *
          ENNReal.ofReal ((TiedBranchSize.aDeriv k).prob (startRows σ θA θB)) :=
        ENNReal.tsum_le_tsum hterm
    _ ≤ BranchingGap.sizeTransform skeleton (startRows σ θA θB) x 0 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun τ => ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob (startRows σ θA θB)))

include hσ0 hσ1 h0 h1 h2 in
/-- **Below the reciprocal of `θ_A` the size transform from the start is finite** at every `x > 0`,
at the witness's rows on the three-rule grammar: the pressure at order one is `ln θ_A`, so
`x·θ_A < 1` makes the series converge. Here `0 < σ < 1` and `0 < θ_B < θ_A < 1`. -/
theorem sizeTransform_ne_top_of_lt {x : ℝ} (hx0 : 0 < x) (hx : x < θA⁻¹) :
    BranchingGap.sizeTransform skeleton (startRows σ θA θB) x 0 ≠ ⊤ := by
  have hθA : 0 < θA := h0.trans h1
  refine BranchingGap.sizeTransform_ne_top_of_pressure_le
    (startRows_properLaw hσ0 hσ1 h0 h1 h2) hx0 (t := Real.log θA) ?_ ?_
  · rw [(pressure_startRows hσ0 hσ1 h0 h1 h2).1 1, one_mul, one_mul]
    refine EReal.coe_le_coe_iff.2 (max_le le_rfl ?_)
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  · rw [← Real.log_mul hx0.ne' hθA.ne']
    refine Real.log_neg (by positivity) ?_
    calc x * θA < θA⁻¹ * θA := mul_lt_mul_of_pos_right hx hθA
      _ = 1 := inv_mul_cancel₀ hθA.ne'

include hσ0 hσ1 h0 h1 h2 in
/-- **The tied-branch grammar, start row free: no law at the radius of convergence.** At the rows
`startRows σ θA θB` with `σ ∈ (0, 1)` and `0 < θ_B < θ_A < 1`: the law is proper, strictly positive
and subcritical with infinitely many derivations from the start; the radius of convergence of the
size transform is `1/θ_A` and the transform is infinite there; every rule on a cycle has a linear
component; and the tangent intercept at one and the left tangent intercept both vanish. -/
theorem tied_branch_radius_witness :
    (skeleton.IsProperLaw (startRows σ θA θB) ∧ skeleton.IsPositiveLaw (startRows σ θA θB) ∧
      skeleton.IsSubcriticalLaw (startRows σ θA θB)) ∧
    Infinite (skeleton.Derivation 0) ∧
    skeleton.sizeWall (startRows σ θA θB) 0 = ENNReal.ofReal θA⁻¹ ∧
    BranchingGap.sizeTransform skeleton (startRows σ θA θB) θA⁻¹ 0 = ⊤ ∧
    (∀ R : Fin 3, ¬ Condensation.IsAcyclicComponent skeleton R →
      Condensation.IsLinearComponent skeleton R) ∧
    skeleton.tangentIntercept (startRows σ θA θB) 0 1 = 0 ∧
    skeleton.leftTangentIntercept (startRows σ θA θB) 0 = 0 := by
  have hθA : 0 < θA := h0.trans h1
  obtain ⟨-, hev, htan⟩ := pressure_startRows hσ0 hσ1 h0 h1 h2
  refine ⟨⟨startRows_properLaw hσ0 hσ1 h0 h1 h2, startRows_pos hσ0 hσ1 h0 h1 h2,
    startRows_subcritical hσ0 hσ1 h0 h1 h2⟩, ?_, ?_,
    sizeTransform_eq_top_of_le hσ0 h0 h1 h2 le_rfl, ?_, htan, ?_⟩
  · refine Infinite.of_injective TiedBranchSize.aDeriv fun j k h => ?_
    have := congrArg nodeCount h
    rw [TiedBranchSize.nodeCount_aDeriv, TiedBranchSize.nodeCount_aDeriv] at this
    omega
  · refine le_antisymm ?_ ?_
    · refine iSup_le fun x => iSup_le fun hx0 => iSup_le fun hZ => ?_
      refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => hZ ?_)
      exact sizeTransform_eq_top_of_le hσ0 h0 h1 h2 hlt.le
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy0, hwy, hyθ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
      have hypos : 0 < y := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hwy)
      have hyθ' : y < θA⁻¹ := (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hθA)).1 hyθ
      exact absurd (Skeleton.ofReal_le_sizeWall hypos
        (sizeTransform_ne_top_of_lt hσ0 hσ1 h0 h1 h2 hypos hyθ')) (not_le.2 hwy)
  · intro R hR
    rcases (by omega : R.val = 0 ∨ R.val = 1 ∨ R.val = 2) with h | h | h
    · exact absurd (Fin.ext h (b := 0) ▸ TiedBranchExponent.isAcyclicComponent_zero) hR
    · rw [Fin.ext h (b := 1)] at hR ⊢
      refine ⟨hR, fun S hS p => ?_⟩
      rw [TiedBranchExponent.component_one, Finset.mem_singleton] at hS
      subst hS
      rw [Condensation.stayMult, TiedBranchExponent.component_one, Finset.sum_singleton]
      rcases cover_one p with hp | hp <;> rw [Finset.mem_singleton.1 hp]
      · rw [mult_stayOne]; simp
      · rw [mult_exitOne]; simp
    · rw [Fin.ext h (b := 2)] at hR ⊢
      refine ⟨hR, fun S hS p => ?_⟩
      rw [TiedBranchExponent.component_two, Finset.mem_singleton] at hS
      subst hS
      rw [Condensation.stayMult, TiedBranchExponent.component_two, Finset.sum_singleton]
      rcases cover_two p with hp | hp
      · rcases Finset.mem_insert.1 hp with hp | hp
        · rw [hp, mult_stayTwoA]; simp
        · rw [Finset.mem_singleton.1 hp, mult_stayTwoB]; simp
      · rcases Finset.mem_insert.1 hp with hp | hp
        · rw [hp, mult_exitTwoA]; simp
        · rcases Finset.mem_insert.1 hp with hp | hp
          · rw [hp, mult_exitTwoB]; simp
          · rw [Finset.mem_singleton.1 hp, mult_exitTwoC]; simp
  · have hbase : HasDerivAt (fun y : ℝ => y * Real.log θA) (Real.log θA) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (Real.log θA)
    have hderiv := HasDerivAt.congr_of_eventuallyEq hbase hev
    have hone : skeleton.realPressure (startRows σ θA θB) 0 1 = Real.log θA := by
      rw [hev.self_of_nhds, one_mul]
    rw [Skeleton.leftTangentIntercept_eq, ConvexPressure.gapLeft,
      ConvexPressure.leftDeriv_eq_of_hasDerivAt hderiv, hone]
    ring

end Witness

end TiedBranchRadius

end PricedGrammars
