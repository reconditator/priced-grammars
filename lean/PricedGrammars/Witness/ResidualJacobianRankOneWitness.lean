/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PricedGrammars.Estimation.ResidualJacobianRangeFactors
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.ResidualJacobianFactors
import PricedGrammars.Estimation.ResidualJacobianRank
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Witness.ResidualJacobianFactorWitnesses

/-!
# Witness: the full resolvent condition number does not bound `J_res` from below

On every admissible skeleton, the squared condition number of `J_res` over its nonzero singular
values on the gauge quotient lies within the squared spread of the row norms of `κ(K_S)²`, with
`K_S` the columns of `K = (I − J)⁻¹` at the rules whose logit-source row is nonzero
(`Skeleton.cutIf_residualRangeCondSq_bounds`). This module is a labelled witness that
the full `κ(K)` cannot replace `κ(K_S)` on the lower side: on `A → ⟨B⟩ | a`, `B → ⟨A⟩` at the unit
charge, `J_res` has rank one and condition number one while `κ(K)` diverges.

## Main definitions

* `RankOneWitness.rankOneGraph` — the skeleton `A → ⟨B⟩ | a`, `B → ⟨A⟩` on `Fin 2`.

## Main results

* `RankOneWitness.rankOne_witness` — every output row `(1 − ε, ε)` at `A` (`0 < ε < 1`) is the
  chart output of some logits; along every sequence of such logits with `ε → 0`,
  `rank J_res = 1` and `residualRangeCondSq = 1` at every term, while `κ((I − J)⁻¹)² → ∞`.
* `RankOneWitness.solvedCharges`, `RankOneWitness.one_sub_jacobian`,
  `RankOneWitness.inv_sq_le_condSq_resolvent` — at the row `(1 − ε, ε)`, `0 < ε < 1`:
  `Γ̄(A) = (2 − ε)/ε`, `Γ̄(B) = 2/ε`, the explicit `I − J`, and `ε⁻² ≤ κ((I − J)⁻¹)²`.
* `RankOneWitness.rank_residualJacobian_eq_one`, `RankOneWitness.residualRangeCondSq_eq_one` —
  the two per-term facts.

## Modeling decisions

* The witness is at the unit charge (`cost = 0`, charge `1` on every production) and on the full
  arm `cutIf false`, which is the skeleton itself.
* The row of `A` lists `⟨B⟩` first and `a` second; the row of `B` is `(1)`, forced. Rows are
  reached through logits: `Skeleton.exists_chart_softmaxShare_eq` turns the explicit
  expected charges into logits whose chart output is the prescribed row.
* Only `A` has a nonzero logit-source row (`B` has one production), so `S = {A}` and the spread of
  the row norms is `1`.

## Scope

* This is a witness: one skeleton, at the unit charge, on the full arm only, along the output
  curve `(1 − ε, ε)` at `A`. The lower bound `ε⁻²` on `κ((I − J)⁻¹)²` is not claimed sharp.
* The guarded bound assumes `IsAdmissibleGrammar`; this module proves that the skeleton
  is productive and has a positive unit charge; its admissibility at rule `0` and the unit
  charge is `RankOneWitness.rankOneGraph_isAdmissibleGrammar` (`ResidualJacobianWitnessAdmissible`),
  and `RankOneWitness.rankOne_witness` itself carries no admissibility clause.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

open Matrix Filter Topology

namespace PricedGrammars

namespace RankOneWitness

open Skeleton Matrix.GaussNewton

/-- **Witness skeleton** `A → ⟨B⟩ | a`, `B → ⟨A⟩` on `Fin 2` (`A = 0`, `B = 1`): rule `0` has the
two productions `0 = ⟨B⟩` and `1 = a` (terminal); rule `1` has the one production `0 = ⟨A⟩`. -/
def rankOneGraph : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 2 else 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 then (if S = R then 0 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every rule of `rankOneGraph` is productive. -/
theorem productive : rankOneGraph.Productive := by
  have h0 : rankOneGraph.IsProductive 0 :=
    IsProductive.step (G := rankOneGraph) (R := 0) ⟨1, by decide⟩ fun _ h => (h rfl).elim
  intro R
  fin_cases R
  · exact h0
  · refine IsProductive.step (G := rankOneGraph) (R := 1) ⟨0, by decide⟩ fun S h => ?_
    fin_cases S
    · exact h0
    · exact (h rfl).elim

/-- The unit charge of `rankOneGraph` is positive. -/
theorem charge_pos : rankOneGraph.IsPositiveCharge rankOneGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of rule `0` of `rankOneGraph`. -/
theorem sum_production_zero (f : rankOneGraph.Production 0 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two f

/-- A sum over the one production of rule `1` of `rankOneGraph`. -/
theorem sum_production_one (f : rankOneGraph.Production 1 → ℝ) : ∑ p, f p = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one f

/-- Every production of rule `1` of `rankOneGraph` is its production `0`. -/
theorem production_one_eq (p : rankOneGraph.Production 1) : p = ⟨0, by decide⟩ :=
  Fin.ext (Nat.lt_one_iff.mp p.isLt)

/-- The production charge of `A → ⟨B⟩` at the unit charge is `1 + φ(1)`, `φ` the values at the
rules. Here the grammar is `rankOneGraph`. -/
theorem prodCharge_zero_zero (φ : Fin 2 → ℝ) :
    rankOneGraph.prodCharge rankOneGraph.unitCharge φ (R := 0) ⟨0, by decide⟩ = 1 + φ 1 := by
  simp [prodCharge, rankOneGraph, unitCharge, Fin.sum_univ_two]

/-- The production charge of `A → a` at the unit charge is `1`. Here the grammar is `rankOneGraph`.
-/
theorem prodCharge_zero_one (φ : Fin 2 → ℝ) :
    rankOneGraph.prodCharge rankOneGraph.unitCharge φ (R := 0) ⟨1, by decide⟩ = 1 := by
  simp [prodCharge, rankOneGraph, unitCharge]

/-- The production charge of `B → ⟨A⟩` at the unit charge is `1 + φ(0)`, `φ` the values at the
rules. Here the grammar is `rankOneGraph`. -/
theorem prodCharge_one_zero (φ : Fin 2 → ℝ) :
    rankOneGraph.prodCharge rankOneGraph.unitCharge φ (R := 1) ⟨0, by decide⟩ = 1 + φ 0 := by
  simp [prodCharge, rankOneGraph, unitCharge, Fin.sum_univ_two]

/-- The output row of rule `1` is `(1)`: its one production carries all the probability. Here the
grammar is `rankOneGraph` at the unit charge. -/
theorem chart_one (η : rankOneGraph.ProdFun) :
    rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 1 ⟨0, by decide⟩ =
      1 := by
  have h := (chart_softmaxShare_mem productive charge_pos η).1.2 1
  rwa [sum_production_one] at h

/-- The solved charges at logits whose output row at `A` is `(1 − ε, ε)`. Here the grammar is
`rankOneGraph` at the unit charge and `ε > 0`. -/
theorem solvedCharges {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    rankOneGraph.momentMap rankOneGraph.unitCharge η 0 = (2 - e) / e ∧
    rankOneGraph.momentMap rankOneGraph.unitCharge η 1 = 2 / e := by
  have hm : rankOneGraph.IsShareVector (rankOneGraph.softmaxShare η) :=
    ⟨fun R p => rankOneGraph.softmaxShare_pos η R p,
      rankOneGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
      hm.1 productive
  have hW := fun R =>
    chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq] at hW
  have h0 := hW 0
  have h1 := hW 1
  rw [sum_production_zero, hP, prodCharge_zero_zero, prodCharge_zero_one] at h0
  rw [sum_production_one, chart_one, prodCharge_one_zero] at h1
  simp only [if_true, one_ne_zero, if_false, mul_one] at h0
  have hW0 : rankOneGraph.momentMap rankOneGraph.unitCharge η 0 = (2 - e) / e := by
    rw [eq_div_iff he0.ne']
    rw [h1] at h0
    linear_combination h0
  refine ⟨hW0, ?_⟩
  rw [h1, hW0]
  field_simp
  ring

/-- `I − J` at logits whose output row at `A` is `(1 − ε, ε)`. Here the grammar is `rankOneGraph` at
the unit charge and `ε > 0`. -/
theorem one_sub_jacobian {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    1 - rankOneGraph.solverJacobian rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) =
      !![1, -((2 - e) * (1 - e) / (2 + e)); -1, 1] := by
  obtain ⟨hW0, hW1⟩ := solvedCharges he0 hP
  have h2 : (2 + e) ≠ 0 := by linarith
  have hR : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
  ext i j
  rw [Matrix.sub_apply, solverJacobian_softmaxShare_apply productive charge_pos]
  rcases hR i with rfl | rfl <;> rcases hR j with rfl | rfl
  · rw [sum_production_zero, prodCharge_zero_zero, prodCharge_zero_one]
    simp [rankOneGraph]
  · rw [sum_production_zero, prodCharge_zero_zero, prodCharge_zero_one, hP, hW0, hW1]
    simp [rankOneGraph]
    field_simp
    ring
  · rw [sum_production_one, prodCharge_one_zero, chart_one, hW0, hW1]
    simp [rankOneGraph]
    field_simp
    ring
  · rw [sum_production_one, prodCharge_one_zero]
    simp [rankOneGraph]

/-- The squared resolvent condition number at logits whose output row at `A` is `(1 − ε, ε)` is at
least `ε⁻²`. Here the grammar is `rankOneGraph` at the unit charge and `0 < ε < 1`. -/
theorem inv_sq_le_condSq_resolvent {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (he1 : e < 1)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    e⁻¹ ^ 2 ≤ condSq ((1 - rankOneGraph.solverJacobian rankOneGraph.unitCharge
      (rankOneGraph.softmaxShare η))⁻¹) := by
  set M := 1 - rankOneGraph.solverJacobian rankOneGraph.unitCharge
    (rankOneGraph.softmaxShare η) with hMdef
  have hdet := isUnit_det_one_sub_solverJacobian productive charge_pos η
  have hZ : M * M⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hback : ∀ z, M⁻¹ *ᵥ (M *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  have hJ : M = !![1, -((2 - e) * (1 - e) / (2 + e)); -1, 1] := one_sub_jacobian he0 hP
  set x := (2 - e) * (1 - e) / (2 + e) with hx
  have hx1 : 1 - x = e * (4 - e) / (2 + e) := by
    rw [hx]
    field_simp
    ring
  have hxpos : 0 < 1 - x := by
    rw [hx1]
    have : 0 < 4 - e := by linarith
    positivity
  have hu1 : M *ᵥ ![1, 0] = ![1, -1] := by
    rw [hJ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hu2 : M *ᵥ ![1, 1] = ![1 - x, 0] := by
    rw [hJ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have hne1 : M *ᵥ ![1, 0] ≠ 0 := by
    rw [hu1]
    exact TwoByTwo.vec_ne_zero (Or.inl one_ne_zero)
  have hne2 : M *ᵥ ![1, 1] ≠ 0 := by
    rw [hu2]
    exact TwoByTwo.vec_ne_zero (Or.inl hxpos.ne')
  have h := div_le_condSq hZ hne2 hne1
  rw [hback, hback, hu1, hu2] at h
  refine le_trans ?_ h
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hle : 1 - x ≤ 2 * e := by
    rw [hx1, div_le_iff₀ (by linarith)]
    nlinarith
  calc e⁻¹ ^ 2 = 4 / (2 * e) ^ 2 := by field_simp; ring
    _ ≤ 4 / ((1 - x) * (1 - x)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    _ = _ := by ring

/-- For `0 < ε < 1`, the output row `(1 − ε, ε)` at `A` is the chart output, at the unit charge, of
some logits. -/
theorem chart_exists {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    ∃ η : rankOneGraph.ProdFun,
      rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
        fun p => if p.val = 0 then 1 - e else e := by
  have hR : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
  set Q : rankOneGraph.ProdFun := fun R p => if R = 0 then (if p.val = 0 then 1 - e else e) else 1
    with hQ
  set x : Fin 2 → ℝ := ![(2 - e) / e, 2 / e] with hxdef
  have hx : ∀ R, 0 < x R := fun R => by
    rcases hR R with rfl | rfl
    · simp only [hxdef, Matrix.cons_val_zero]
      have : 0 < 2 - e := by linarith
      positivity
    · simp only [hxdef, Matrix.cons_val_one, Matrix.cons_val_zero]
      positivity
  have hQpos : ∀ R p, 0 < Q R p := fun R p => by
    rcases hR R with rfl | rfl
    · have : 0 < if p.val = 0 then 1 - e else e := by
        by_cases h : p.val = 0
        · rw [if_pos h]; linarith
        · rw [if_neg h]; exact he0
      simpa [hQ] using this
    · simp [hQ]
  have hQ1 : ∀ R, ∑ p, Q R p = 1 := fun R => by
    rcases hR R with rfl | rfl
    · rw [sum_production_zero]
      simp [hQ]
    · rw [sum_production_one]
      simp [hQ]
  have hmean : ∀ R, ∑ p, Q R p * rankOneGraph.prodCharge rankOneGraph.unitCharge x p = x R :=
    fun R => by
      rcases hR R with rfl | rfl
      · rw [sum_production_zero, prodCharge_zero_zero, prodCharge_zero_one]
        simp only [hQ, hxdef, if_true, one_ne_zero, if_false, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp
        ring
      · rw [sum_production_one, prodCharge_one_zero]
        simp only [hQ, hxdef, one_ne_zero, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp
        ring
  obtain ⟨η, hη⟩ := exists_chart_softmaxShare_eq charge_pos hx hQpos hQ1 hmean
  exact ⟨η, by rw [hη]; funext p; simp [hQ]⟩

/-- The two solved charges through the productions of `A` differ. Here the grammar is `rankOneGraph`
at the unit charge and the output row at `A` is `(1 − ε, ε)`, `ε > 0`. -/
theorem prodChargeFun_ne {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    rankOneGraph.prodChargeFun rankOneGraph.unitCharge
        (rankOneGraph.momentMap rankOneGraph.unitCharge η) 0 ⟨0, by decide⟩ ≠
      rankOneGraph.prodChargeFun rankOneGraph.unitCharge
        (rankOneGraph.momentMap rankOneGraph.unitCharge η) 0 ⟨1, by decide⟩ := by
  change rankOneGraph.prodCharge _ _ _ ≠ rankOneGraph.prodCharge _ _ _
  rw [prodCharge_zero_zero, prodCharge_zero_one, (solvedCharges he0 hP).2]
  have : 0 < 2 / e := by positivity
  linarith

/-- The logit source of `B` vanishes. Here the grammar is `rankOneGraph` at the unit charge. -/
theorem logitSource_one (η : rankOneGraph.ProdFun) (p : rankOneGraph.Production 1) :
    rankOneGraph.logitSource rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 1 p = 0 := by
  have h := sum_logitSource productive charge_pos η 1
  rw [sum_production_one] at h
  rwa [production_one_eq p]

/-- Only `A` carries a nonzero logit source. Here the grammar is `rankOneGraph` at the unit charge.
-/
theorem eq_zero_of_logitSource_ne {η : rankOneGraph.ProdFun} {R : Fin 2}
    (h : ∃ p, rankOneGraph.logitSource rankOneGraph.unitCharge
      (rankOneGraph.softmaxShare η) R p ≠ 0) : R = 0 := by
  have hR : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
  rcases hR R with rfl | rfl
  · rfl
  · obtain ⟨p, hp⟩ := h
    exact (hp (logitSource_one η p)).elim

open Classical in
/-- `J_res` has rank one at logits whose output row at `A` is `(1 − ε, ε)`. Here the grammar is
`rankOneGraph` at the unit charge and `ε > 0`. -/
theorem rank_residualJacobian_eq_one {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    (rankOneGraph.residualJacobian rankOneGraph.unitCharge η).rank = 1 := by
  rw [rank_residualJacobian productive charge_pos η, Finset.card_eq_one]
  refine ⟨0, Finset.ext fun R => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hR : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
  rcases hR R with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => ⟨_, _, prodChargeFun_ne he0 hP⟩⟩
  · refine ⟨fun ⟨p, q, h⟩ => (h (by rw [production_one_eq p, production_one_eq q])).elim, fun h
        => ?_⟩
    exact absurd h (by decide)

open Classical in
/-- `cond(J_res)² = 1` over its nonzero singular values on the gauge quotient, at logits whose
output row at `A` is `(1 − ε, ε)`. Here the grammar is `rankOneGraph` at the unit charge, on the
full arm, and `ε > 0`. -/
theorem residualRangeCondSq_eq_one {η : rankOneGraph.ProdFun} {e : ℝ} (he0 : 0 < e)
    (hP : rankOneGraph.chart rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 =
      fun p => if p.val = 0 then 1 - e else e) :
    residualRangeCondSq rankOneGraph false rankOneGraph.unitCharge η = 1 := by
  set M := 1 - rankOneGraph.solverJacobian rankOneGraph.unitCharge
    (rankOneGraph.softmaxShare η) with hMdef
  have hdet := isUnit_det_one_sub_solverJacobian productive charge_pos η
  have hZ : M * M⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hS0 : ∃ p, rankOneGraph.logitSource rankOneGraph.unitCharge
      (rankOneGraph.softmaxShare η) 0 p ≠ 0 :=
    (exists_logitSource_ne_zero_iff productive charge_pos η 0).mpr
      ⟨_, _, prodChargeFun_ne he0 hP⟩
  have hK : ∃ i, M⁻¹ i 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := congrFun (congrFun hZ 0) 0
    rw [mul_apply, one_apply_eq] at h1
    simp [h] at h1
  obtain ⟨i, hi⟩ := hK
  have hd : Real.sqrt (∑ p : rankOneGraph.Production 0, rankOneGraph.logitSource
      rankOneGraph.unitCharge (rankOneGraph.softmaxShare η) 0 p ^ 2) ≠ 0 := by
    obtain ⟨p, hp⟩ := hS0
    refine (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (fun q _ => sq_nonneg (rankOneGraph.logitSource rankOneGraph.unitCharge
        (rankOneGraph.softmaxShare η) 0 q)) (Finset.mem_univ p)))).ne'
  have hsub : Subsingleton {R : Fin 2 // ∃ p, rankOneGraph.logitSource rankOneGraph.unitCharge
      (rankOneGraph.softmaxShare η) R p ≠ 0} :=
    ⟨fun a b => Subtype.ext (by rw [eq_zero_of_logitSource_ne a.2, eq_zero_of_logitSource_ne b.2])⟩
  change sSup (rangeGainSet rankOneGraph
      (rankOneGraph.residualJacobian rankOneGraph.unitCharge η)) /
    sInf (rangeGainSet rankOneGraph
      (rankOneGraph.residualJacobian rankOneGraph.unitCharge η)) = 1
  rw [residualJacobian_eq_inv_mul productive charge_pos η,
    rangeGainSet_mul_blockRows hZ (sum_logitSource productive charge_pos η)]
  exact condSq_eq_one_of_subsingleton _ ⟨0, hS0⟩ ⟨i, by
    rw [mul_diagonal, submatrix_apply, id]
    exact mul_ne_zero hi hd⟩

open Classical in
/-- **Witness: the full resolvent condition number fails as a lower bound.** On `rankOneGraph`, that
is `A → ⟨B⟩ | a`, `B → ⟨A⟩` at the unit charge, every output row `(1 − ε, ε)` at `A` (`0 < ε < 1`)
is the chart output of some logits; along every sequence of such logits with `ε → 0`, `J_res` has
rank one and `cond(J_res)² = 1` over its nonzero singular values on the gauge quotient
(`residualRangeCondSq`, full arm) at every term, while `κ((I − J)⁻¹)² → ∞`. Here the only rule with
a nonzero logit-source row is `A` (`RankOneWitness.eq_zero_of_logitSource_ne`), so the row norms
have spread one, and no lower bound of `cond(J_res)²` by `κ((I − J)⁻¹)²` over the squared spread can
hold with the full resolvent in place of its column at `A`. -/
theorem rankOne_witness :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : rankOneGraph.ProdFun,
      rankOneGraph.chart rankOneGraph.unitCharge
          (rankOneGraph.softmaxShare η) 0 =
        fun p => if p.val = 0 then 1 - e else e) ∧
    ∀ (η : ℕ → rankOneGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, rankOneGraph.chart rankOneGraph.unitCharge
          (rankOneGraph.softmaxShare (η n)) 0 =
        fun p => if p.val = 0 then 1 - e n else e n) →
      (∀ n, (rankOneGraph.residualJacobian rankOneGraph.unitCharge (η n)).rank =
          1 ∧
        residualRangeCondSq rankOneGraph false rankOneGraph.unitCharge (η n) = 1) ∧
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - rankOneGraph.solverJacobian
          rankOneGraph.unitCharge (rankOneGraph.softmaxShare (η n)))⁻¹))
        atTop atTop := by
  refine ⟨fun e he0 he1 => chart_exists he0 he1, fun η e he hlim hP => ⟨fun n =>
    ⟨rank_residualJacobian_eq_one (he n).1 (hP n),
      residualRangeCondSq_eq_one (he n).1 (hP n)⟩, ?_⟩⟩
  have hlimκ : Tendsto (fun n => (e n)⁻¹ ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (FactorWitness.tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim)
  exact tendsto_atTop_mono (fun n => inv_sq_le_condSq_resolvent (he n).1 (he n).2 (hP n)) hlimκ

end RankOneWitness

end PricedGrammars
