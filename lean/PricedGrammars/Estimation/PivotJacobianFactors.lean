/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Pricing.WitnessPivotCoordinates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Solver.SolverJacobianPricingOutput

/-!
# The factors of the pivot-coordinate Jacobian determinants

The Jacobian determinants of the chart, of the expected uses and of their composite in pivot
coordinates (`PricedGrammars.Estimation.PivotChartJacobian`,
`PricedGrammars.Estimation.PivotUsesJacobian`) are products of four kinds of factor: the growth
ratios `Γ̄(R)/Γ̄(p)`, the tree-law visitations `v_s(R)`, `det(I − M)` for the mean matrix `M` of the
pricing output and `det(I − J)` for the solver Jacobian `J`. This module shows that each factor is
positive, reads the growth ratio off the pricing output, and proves the two facts about the
witness pivots that the expected uses need: their reference matrix is nilpotent, and flow
conservation returns the pivot entries of a vector from the others.

## Main results

* `Matrix.det_one_sub_pos_of_realRadius_lt_one` — `det(I − A) > 0` for a nonnegative real matrix
  `A` of spectral radius below one.
* `Skeleton.chargedLfp_div_prodChargeFun_eq` — `Γ̄(R)/Γ̄(p) = n_R·P(p|R)/m_p`, and
  `Skeleton.chargedLfp_div_prodChargeFun_pos` — it is positive; on a productive
  skeleton, at a positive charge and a share vector.
* `Skeleton.det_one_sub_meanMatrix_chart_pos`, `Skeleton.det_one_sub_solverJacobian_pos` —
  `det(I − M) > 0` and `det(I − J) > 0` under the same hypotheses.
* `Skeleton.treeLawVisitation_chart_pos` — at an admissible grammar and a share vector the
  tree-law visitation of the pricing output from the start is positive at every rule.
* `Skeleton.isNilpotent_witnessReferenceMatrix` — the matrix `C(R, S) = c_{p^wit_R}(S)` of the
  witness pivots is nilpotent (productive skeleton).
* `Skeleton.eq_of_conservesFlow_of_witnessCoords_eq` — two vectors conserving flow with the same
  root mass and the same witness-pivot coordinates are equal (productive skeleton).

## Modeling decisions

* `Γ̄` is `Skeleton.chargedLfp`, `Γ̄(p)` is `Skeleton.prodChargeFun` at `Γ̄`, `P` is
  `Skeleton.chart`, `M` is `Skeleton.meanMatrix` of `P`, `J` is `Skeleton.solverJacobian`, `v_s` is
  `Skeleton.treeLawVisitation`. The determinant positivity is proved along the segment `t ↦ I − tA`,
  `t ∈ [0, 1]`, on which the determinant is continuous, never zero and equal to one at `t = 0`.
* The reference matrix of the witness pivots is stated with `Skeleton.witnessProduction`.

## Scope

Only the witness pivots' reference matrix is shown nilpotent; nothing is claimed about it at another
choice of pivots. The flow statement is uniqueness only: that every choice of off-pivot values is
the coordinate vector of a flow is not proved. The tree-law visitation positivity uses that every
rule is reachable from the start, which is part of admissibility.

## Tags

Jacobian determinant, spectral radius, nilpotent, flow conservation, witness production
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`det(I − A)` is positive** for a nonnegative matrix `A` of spectral radius below one. -/
theorem det_one_sub_pos_of_realRadius_lt_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : A.realRadius < 1) : 0 < (1 - A).det := by
  by_contra hle
  rw [not_lt] at hle
  set f : ℝ → ℝ := fun t => (1 - t • A).det with hf
  have hfc : Continuous f :=
    Continuous.matrix_det (continuous_const.sub (continuous_id.smul continuous_const))
  have h0 : f 0 = 1 := by simp [hf]
  have h1 : f 1 ≤ 0 := by simpa [hf] using hle
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hfc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [h0]; exact ⟨h1, zero_le_one⟩)
  rcases ht.1.eq_or_lt with h0t | htpos
  · rw [← h0t, h0] at hft
    exact one_ne_zero hft
  · have hρ : (t • A).realRadius < 1 := by
      rw [realRadius_smul_of_nonneg hA htpos]
      nlinarith [realRadius_nonneg A, ht.2]
    exact (isUnit_det_one_sub_of_realRadius_lt_one hρ).ne_zero hft

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The growth ratio read off the pricing output**: `Γ̄(R)/Γ̄(p) = n_R·P(p|R)/m_p`. Here `G` is
productive, `γ` a positive charge and `m` a share vector. -/
theorem chargedLfp_div_prodChargeFun_eq (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V)
    (p : G.Production R) :
    G.chargedLfp γ m R / G.prodChargeFun γ (G.chargedLfp γ m) R p =
      G.n R * G.chart γ m R p / m R p := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    hγ hm.1 hG
  have hΓ := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfix
  have hp := G.prodChargeFun_pos_of_nonneg hγ (fun S => (hΓ S).le) R p
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hmp := hm.1 R p
  rw [chart_eq, pricingOutput_apply]
  change _ = _ * (_ * _ / (_ * G.prodChargeFun γ (G.chargedLfp γ m) R p)) / _
  field_simp

/-- **The growth ratios are positive**: `Γ̄(R)/Γ̄(p) > 0` at a positive charge and a share vector.
Here `G` is productive. -/
theorem chargedLfp_div_prodChargeFun_pos (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V)
    (p : G.Production R) :
    0 < G.chargedLfp γ m R / G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    hγ hm.1 hG
  have hΓ := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfix
  exact div_pos (hΓ R) (G.prodChargeFun_pos_of_nonneg hγ (fun S => (hΓ S).le) R p)

variable [DecidableEq V]

/-- **Every rule is visited**: at an admissible grammar and a share vector, the tree-law visitation
`v_s` of the pricing output from the start `s` is positive at every rule. -/
theorem treeLawVisitation_chart_pos {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) :
    0 < G.treeLawVisitation (G.chart γ m) s R := by
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  refine (treeLawVisitation_pos_iff_mem_downClosure h1 h2 h3 s R).2 ?_
  rw [← Finset.mem_coe, coe_downClosure_eq_univ_of_isPreconditioned hadm.preconditioned]
  exact Set.mem_univ R

/-- **`det(I − M) > 0`** for the mean matrix `M` of the pricing output at a positive charge and a
share vector. Here `G` is productive. -/
theorem det_one_sub_meanMatrix_chart_pos (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    0 < (1 - G.meanMatrix (G.chart γ m)).det := by
  obtain ⟨h1, -, h3⟩ := ChargedChartBijection.chart_mem hG hγ hm
  refine Matrix.det_one_sub_pos_of_realRadius_lt_one (fun R S => ?_)
    ((Matrix.realRadius_lt_one_iff _).2 h3)
  exact Finset.sum_nonneg fun p _ => mul_nonneg (h1.1 R p) (Nat.cast_nonneg _)

/-- **`det(I − J) > 0`** for the solver Jacobian `J` at a positive charge and a share vector. Here
`G` is productive. -/
theorem det_one_sub_solverJacobian_pos (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    0 < (1 - G.solverJacobian γ m).det :=
  Matrix.det_one_sub_pos_of_realRadius_lt_one
    (ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm.1 R p).le) _)
    (G.realRadius_solverJacobian_lt_one hG γ m hγ hm)

/-- **The witness pivots' reference matrix is nilpotent** on a productive skeleton: the witness
production of a rule references only rules of smaller productive depth. -/
theorem isNilpotent_witnessReferenceMatrix (hG : G.Productive) :
    IsNilpotent (Matrix.of fun R S => (G.mult R (G.witnessProduction hG R) S : ℝ)) :=
  Matrix.isNilpotent_of_ne_zero_rank_lt G.depth fun R S h =>
    G.witnessProduction_spec hG S fun h0 => h (by simp [h0])

omit [DecidableEq V] in
/-- **Flow conservation returns the witness pivots**: two vectors conserving flow with the same root
mass and the same witness-pivot coordinates are equal. Here `G` is productive. -/
theorem eq_of_conservesFlow_of_witnessCoords_eq (hG : G.Productive)
    {a : V → ℝ} {N N' : G.ProdFun} (hN : G.ConservesFlow N a) (hN' : G.ConservesFlow N' a)
    (hc : G.witnessCoords hG N = G.witnessCoords hG N') : N = N' := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π : ∀ R, G.Production R, π = fun R => G.witnessProduction hG R :=
    ⟨_, rfl⟩
  have hoff : ∀ R (q : G.Production R), q ≠ π R → N R q = N' R q := fun R q hq =>
    congrFun hc ⟨⟨R, q⟩, by rw [hπ] at hq; exact hq⟩
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = fun R => N R (π R) - N' R (π R) := ⟨_, rfl⟩
  have hdiff : ∀ R (q : G.Production R), N R q - N' R q = if q = π R then x R else 0 := by
    intro R q
    split_ifs with h
    · rw [h, hx]
    · rw [hoff R q h, sub_self]
  obtain ⟨C, hC⟩ : ∃ C : Matrix V V ℝ, C = Matrix.of fun R S => (G.mult R (π R) S : ℝ) :=
    ⟨_, rfl⟩
  have hfix : ∀ R, x R = ∑ T, C T R * x T := by
    intro R
    have hb := hN.balance R
    have hb' := hN'.balance R
    simp only [ruleMass_apply, countInflow_apply] at hb hb'
    have hl : ∑ p, N R p - ∑ p, N' R p = x R := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hdiff R]
      simp
    have hr : (∑ T, ∑ q, N T q * (G.mult T q R : ℝ)) - ∑ T, ∑ q, N' T q * (G.mult T q R : ℝ)
        = ∑ T, C T R * x T := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul, hdiff T, ite_mul, zero_mul]
      simp [hC, mul_comm]
    linarith
  have hzero : (1 - Cᵀ) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    funext R
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact hfix R
  have hnil : IsNilpotent Cᵀ := by
    obtain ⟨k, hk⟩ := isNilpotent_witnessReferenceMatrix (G := G) hG
    refine ⟨k, ?_⟩
    rw [← Matrix.transpose_pow, hC, hπ, hk, Matrix.transpose_zero]
  have hdet : IsUnit (1 - Cᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1 hnil.isUnit_one_sub
  have hx0 : x = 0 := by
    have h := congrArg (fun y => (1 - Cᵀ)⁻¹ *ᵥ y) hzero
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] using h
  funext R q
  by_cases h : q = π R
  · have h1 := hdiff R q
    rw [if_pos h, hx0, Pi.zero_apply, sub_eq_zero] at h1
    exact h1
  · exact hoff R q h

end Skeleton

end PricedGrammars
