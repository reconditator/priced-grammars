/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ResidualJacobianFactors
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Witnesses: each factor of the gauge-quotient condition number moves alone, and two cancel

On a grounded binary skeleton the condition number of `J_res` on the gauge quotient is the
condition number of `(I − J)⁻¹·diag β`, `β_R = P(t R|R)·(Γ̄(R) − γ(t R))`
(`Skeleton.cutIf_residualJacobian_factors`). Four labelled witness skeletons at the
unit charge, each with production `true` referencing rules and `false` terminal, show that each of
the three factors — the spread of `|Γ̄(R) − 1|`, the spread of the terminal outputs `P(t R|R)`,
and `κ((I − J)⁻¹)` — can diverge while the other two stay bounded, the condition number of `J_res`
diverging with it, and that two factors can diverge together while the condition number of `J_res`
stays bounded.

## Main definitions

* `FactorWitness.spreadSolvedChargeGraph` — `S → ⟨A,B⟩ | ⟨⟩, A → ⟨A⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩`.
* `FactorWitness.spreadPGraph` — `S → ⟨A⟩ | ⟨⟩, A → ⟨B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩`.
* `FactorWitness.resolventGraph` — `A → ⟨B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩`.
* `FactorWitness.cancelGraph` — `A → ⟨A,B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩`.
* `FactorWitness.Cancel.rows` — the chart output `(1/2, 1/2)` at `A`, `(1 − δ, δ)` at `B`.

## Main results

* `FactorWitness.SpreadSolvedCharge.spreadSolvedCharge_witness` — every output
  `(1/2,1/2), (1/2,1/2), (ε, 1 − ε)`, `0 < ε < 1`, is a chart output; along every sequence of logits
  realising it with `ε → 0`, `|Γ̄(A) − 1|/|Γ̄(B) − 1| → ∞`, the terminal-output ratios and
  `κ((I − J)⁻¹)²` stay bounded, and the condition number of `J_res` diverges.
* `FactorWitness.SpreadP.spreadP_witness` — the same with the output `(1/2,1/2), (1 − ε, ε),
  (1/2,1/2)`: `P(t|S)/P(t|A) → ∞`, the ratios of `|Γ̄(R) − 1|` and `κ((I − J)⁻¹)²` stay bounded,
  and the condition number of `J_res` diverges.
* `FactorWitness.Resolvent.resolvent_witness` — the output `(1 − ε, ε)` at both rules:
  `κ((I − J)⁻¹)² → ∞` (it is `ε⁻²`, `FactorWitness.Resolvent.condSq_resolvent`), both ratios stay
  bounded, and the condition number of `J_res` diverges.
* `FactorWitness.Cancel.cancel_witness` — along a sequence of logits built with `δ = 1/(n + 2)`,
  `P(t|B) → 0`, the terminal-output ratio and `κ((I − J)⁻¹)²` diverge, and the condition number of
  `J_res` stays bounded.
* `FactorWitness.exists_inv_one_sub_le`, `FactorWitness.tendsto_inv_atTop_of_pos` — two sequence
  facts used throughout.

## Modeling decisions

* Every witness is at the unit charge (`cost = 0`, charge `1` on every production) and on the full
  arm `cutIf false`, which is the skeleton itself.
* Share vectors are reached through logits: `Skeleton.exists_chart_softmaxShare_eq` turns the
  explicit expected charges into logits whose chart output is the prescribed one. Conversely, from a
  prescribed chart output the solved charges are read off `Γ̄(R) = Σ_p P(p|R)·Γ̄(p)`
  (`Skeleton.chargedLfp_eq_sum_chart_mul`), and `J` from
  `Skeleton.solverJacobian_softmaxShare_apply`; the resolvents are explicit inverses.
* The squared condition number of `J_res` is written as the ratio of the supremum and infimum of the
  gauge-quotient squared gains, with `open Classical` supplying decidable equality on productions;
  it is rewritten as `κ((I − J)⁻¹·diag β)²`. Upper bounds go through
  `Matrix.GaussNewton.condSq_le_sumSq_mul_sumSq`, lower bounds through
  `Matrix.GaussNewton.div_le_condSq_single`.
* "Bounded" is a uniform bound over the whole sequence; it uses that `(1 − ε)⁻¹` is bounded along
  a sequence `ε → 0` (`FactorWitness.exists_inv_one_sub_le`).

## Scope

* These are witnesses: one skeleton per claim, at the unit charge, on the full arm only, along
  the stated output curves. The cancelling witness exhibits one sequence of logits, not every
  sequence with `P(t|B) → 0`.
* The bounded clauses give existence of a constant, not its value; for the cancelling witness `126`,
  not optimised, bounds the product of the squared Frobenius norms of `(I − J)⁻¹·diag β` and of its
  inverse (`FactorWitness.Cancel.sumSq_bound`).
* The factorisation assumes `IsAdmissibleGrammar`; this module proves that each skeleton
  is productive; the admissibility of each at rule `0` and the unit charge is proved in
  `ResidualJacobianWitnessAdmissible`, and the four packaged witnesses themselves carry no
  admissibility clause.

## Tags

witness
-/
@[expose] public section

open scoped BigOperators

open Matrix Filter Topology

namespace PricedGrammars

namespace FactorWitness

open Skeleton Matrix.GaussNewton

/-- A real sequence tending to `0` keeps `(1 − e n)⁻¹` bounded above. -/
theorem exists_inv_one_sub_le {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∃ M, 0 < M ∧ ∀ n, (1 - e n)⁻¹ ≤ M := by
  have h : Tendsto (fun n => (1 - e n)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
    (tendsto_const_nhds.sub he).inv₀ (by norm_num)
  obtain ⟨M, hM⟩ := h.bddAbove_range
  exact ⟨max M 1, by positivity, fun n => (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩

/-- A positive real sequence tending to `0` has reciprocals tending to `+∞`. -/
theorem tendsto_inv_atTop_of_pos {e : ℕ → ℝ} (hpos : ∀ n, 0 < e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto (fun n => (e n)⁻¹) atTop atTop :=
  (tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall hpos⟩).inv_tendsto_nhdsGT_zero

/-- **Witness skeleton** `S → ⟨A,B⟩ | ⟨⟩, A → ⟨A⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` on `Fin 3` (`S = 0`, `A = 1`,
`B = 2`): production `true` is `⟨A,B⟩` at `S` and the self-reference at `A` and at `B`; `false` is
terminal at every rule. -/
def spreadSolvedChargeGraph : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then (if S = 0 then 0 else 1) else (if S = R then 1 else 0))
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

namespace SpreadSolvedCharge

/-- Every rule of `spreadSolvedChargeGraph` is productive (its terminal production). -/
theorem productive : spreadSolvedChargeGraph.Productive := fun R =>
  IsProductive.step (G := spreadSolvedChargeGraph) (R := R) false fun _ h => (h rfl).elim

/-- The unit charge of `spreadSolvedChargeGraph` is positive. -/
theorem charge_pos : spreadSolvedChargeGraph.IsPositiveCharge
    spreadSolvedChargeGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of a rule of `spreadSolvedChargeGraph`. -/
theorem sum_production (R : Fin 3) (f : spreadSolvedChargeGraph.Production R → ℝ) : ∑ p,
    f p = f true + f false :=
  Fintype.sum_bool f

/-- The production charge `γ_φ(p)` of the terminal production at the unit charge is `1`, whatever
the values `φ` at the rules. Here the grammar is `spreadSolvedChargeGraph`. -/
theorem prodCharge_false (φ : Fin 3 → ℝ) (R : Fin 3) :
    spreadSolvedChargeGraph.prodCharge spreadSolvedChargeGraph.unitCharge φ (R :=
        R) false = 1 := by
  simp [prodCharge, spreadSolvedChargeGraph, unitCharge]

/-- The production charge `γ_φ(p)` of the reference production at rule `0` is `1 + φ(1) + φ(2)`, `φ`
the values at the rules. Here the grammar is `spreadSolvedChargeGraph` at the unit charge. -/
theorem prodCharge_true_zero (φ : Fin 3 → ℝ) :
    spreadSolvedChargeGraph.prodCharge spreadSolvedChargeGraph.unitCharge φ (R :=
        0) true = 1 + φ 1 + φ 2 := by
  simp [prodCharge, spreadSolvedChargeGraph, unitCharge, Fin.sum_univ_three]; ring

/-- The production charge `γ_φ(p)` of the reference production at rule `1` is `1 + φ(1)`, `φ` the
values at the rules. Here the grammar is `spreadSolvedChargeGraph` at the unit charge. -/
theorem prodCharge_true_one (φ : Fin 3 → ℝ) :
    spreadSolvedChargeGraph.prodCharge spreadSolvedChargeGraph.unitCharge φ (R :=
        1) true = 1 + φ 1 := by
  simp [prodCharge, spreadSolvedChargeGraph, unitCharge]

/-- The production charge `γ_φ(p)` of the reference production at rule `2` is `1 + φ(2)`, `φ` the
values at the rules. Here the grammar is `spreadSolvedChargeGraph` at the unit charge. -/
theorem prodCharge_true_two (φ : Fin 3 → ℝ) :
    spreadSolvedChargeGraph.prodCharge spreadSolvedChargeGraph.unitCharge φ (R :=
        2) true = 1 + φ 2 := by
  simp [prodCharge, spreadSolvedChargeGraph, unitCharge]

/-- The solved charges at logits whose chart output gives the referencing production `1/2` at the
rules `0` and `1` and `e < 1` at rule `2`. Here the grammar is `spreadSolvedChargeGraph` at the unit
charge. -/
theorem solvedCharges {η : spreadSolvedChargeGraph.ProdFun} {e : ℝ} (he : e < 1)
    (hP : spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
        (spreadSolvedChargeGraph.softmaxShare η) =
      fun R p => if (show Bool from p) then (if R = 2 then e else 1 / 2)
        else (if R = 2 then 1 - e else 1 / 2)) :
    spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η 1 = 2 ∧
    spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η 2 = 1 / (1 - e) ∧
    spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η 0 = 2 + 1 / (2
        * (1 - e)) := by
  have hm : spreadSolvedChargeGraph.IsShareVector (spreadSolvedChargeGraph.softmaxShare η) :=
    ⟨fun R p => spreadSolvedChargeGraph.softmaxShare_pos η R p,
        spreadSolvedChargeGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
          hm.1 productive
  have hW := fun R => chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq, sum_production, hP] at hW
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  rw [prodCharge_true_zero, prodCharge_false] at h0
  rw [prodCharge_true_one, prodCharge_false] at h1
  rw [prodCharge_true_two, prodCharge_false] at h2
  simp only [Fin.isValue, one_div, if_true, Bool.false_eq_true, if_false, Fin.reduceEq,
    mul_one] at h0 h1 h2
  have he' : (1 - e) ≠ 0 := by linarith
  have hW1 : spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η 1
      = 2 := by linarith
  have hW2 : spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η 2 = 1
      / (1 - e) := by
    field_simp; linarith
  refine ⟨hW1, hW2, ?_⟩
  rw [h0, hW1, hW2]
  field_simp
  ring

/-- The solver Jacobian of the witness through its chart output and solved charges. Here the grammar
is `spreadSolvedChargeGraph` at the unit charge. -/
theorem jacobian_apply {η : spreadSolvedChargeGraph.ProdFun} (R S : Fin 3) :
    spreadSolvedChargeGraph.solverJacobian spreadSolvedChargeGraph.unitCharge
        (spreadSolvedChargeGraph.softmaxShare η) R S =
      spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η R *
        (spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
            (spreadSolvedChargeGraph.softmaxShare η) R true *
          (spreadSolvedChargeGraph.mult R true S : ℝ) /
          (1 + ∑ T, (spreadSolvedChargeGraph.mult R true T : ℝ) *
            spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge η T)) := by
  rw [solverJacobian_softmaxShare_apply productive charge_pos, sum_production]
  simp [prodCharge, unitCharge, spreadSolvedChargeGraph]

/-- `I − J`, entry by entry, at logits whose chart output gives the referencing production `1/2` at
the rules `0` and `1` and `e` at rule `2`, `0 < e < 1`. Here the grammar is
`spreadSolvedChargeGraph` at the unit charge. -/
theorem one_sub_jacobian {η : spreadSolvedChargeGraph.ProdFun} {e : ℝ} (he0 : 0 < e) (he : e < 1)
    (hP : spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
        (spreadSolvedChargeGraph.softmaxShare η) =
      fun R p => if (show Bool from p) then (if R = 2 then e else 1 / 2)
        else (if R = 2 then 1 - e else 1 / 2)) :
    1 - spreadSolvedChargeGraph.solverJacobian spreadSolvedChargeGraph.unitCharge
        (spreadSolvedChargeGraph.softmaxShare η) =
      !![1, -((5 - 4 * e) / (4 * (4 - 3 * e))), -((5 - 4 * e) / (4 * (4 - 3 * e)));
        0, 2 / 3, 0; 0, 0, 2 * (1 - e) / (2 - e)] := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadSolvedChargeGraph.mult R p S =
        if p then (if R = 0 then (if S = 0 then 0 else 1) else (if S = R then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  obtain ⟨hW1, hW2, hW0⟩ := solvedCharges he hP
  have h1 : (1 - e) ≠ 0 := by linarith
  have h2 : (2 - e) ≠ 0 := by linarith
  have h3 : (4 - 3 * e) ≠ 0 := by linarith
  have hx : 0 < (1 - e)⁻¹ := inv_pos.mpr (by linarith)
  have h4 : 1 + (2 + (1 - e)⁻¹) ≠ 0 := by positivity
  have hkey : 1 + (1 - e)⁻¹ = (2 - e) / (1 - e) := by field_simp; ring
  ext i j
  rw [Matrix.sub_apply, jacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hP, hW0, hW1, hW2, Fin.sum_univ_three, mult_apply, hkey] <;>
    field_simp <;> ring

open Classical in
/-- The squared gauge-quotient condition number of `J_res` on `spreadSolvedChargeGraph` at the unit
charge and on the full arm is `κ((I − J)⁻¹·diag β)²`, `β_R = P(false|R)·(Γ̄(R) − 1)`. -/
theorem hessian_eq (η : spreadSolvedChargeGraph.ProdFun) :
    sSup ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
        ((spreadSolvedChargeGraph.cutIf false).residualJacobian
            spreadSolvedChargeGraph.unitCharge η)) /
      sInf ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
        ((spreadSolvedChargeGraph.cutIf false).residualJacobian
            spreadSolvedChargeGraph.unitCharge η)) =
    condSq ((1 - spreadSolvedChargeGraph.solverJacobian spreadSolvedChargeGraph.unitCharge
        (spreadSolvedChargeGraph.softmaxShare η))⁻¹ *
      diagonal (fun R =>
          spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
              (spreadSolvedChargeGraph.softmaxShare η)
        R false * (spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge
            η R - 1))) :=
  sSup_div_sInf_quotientGainSet_residualJacobian (H :=
      spreadSolvedChargeGraph) charge_pos
    (t := fun _ => false) (r := fun _ => true) (fun _ => Bool.false_ne_true)
    (fun _ q => by cases q; exacts [Or.inl rfl, Or.inr rfl]) (fun _ _ => rfl) η

/-- **The explicit inverse of `I − J`** on `spreadSolvedChargeGraph`, stated as a matrix identity:
for all `c` and all `d ≠ 0`, `[[1, −c, −c], [0, 2/3, 0], [0, 0, d]]` times
`[[1, 3c/2, c/d], [0, 3/2, 0], [0, 0, 1/d]]` is the identity (the form of `I − J` is
`FactorWitness.SpreadSolvedCharge.one_sub_jacobian`). -/
theorem resolvent_mul (c d : ℝ) (hd : d ≠ 0) :
    (!![1, -c, -c; 0, 2 / 3, 0; 0, 0, d] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1, 3 * c / 2, c * d⁻¹; 0, 3 / 2, 0; 0, 0, d⁻¹] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hd]
  ring

/-- For `0 < e < 1`, the output that gives the referencing production `1/2` at the rules `0` and `1`
and `e` at rule `2` is the chart output of `spreadSolvedChargeGraph`, at the unit charge, of some
logits. -/
theorem chart_exists {e : ℝ} (he0 : 0 < e) (he : e < 1) :
    ∃ η : spreadSolvedChargeGraph.ProdFun,
      spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 2 then e else 1 / 2)
          else (if R = 2 then 1 - e else 1 / 2) := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadSolvedChargeGraph.mult R p S =
        if p then (if R = 0 then (if S = 0 then 0 else 1) else (if S = R then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  have h1 : (1 - e) ≠ 0 := by linarith
  refine exists_chart_softmaxShare_eq charge_pos
    (x := ![2 + 1 / (2 * (1 - e)), 2, 1 / (1 - e)]) (fun R => ?_) (fun R p => ?_) (fun R => ?_)
    (fun R => ?_)
  · have : 0 < 1 - e := by linarith
    have hA : 0 < 2 + 1 / (2 * (1 - e)) := by positivity
    have hB : 0 < 1 / (1 - e) := by positivity
    fin_cases R
    · exact hA
    · exact two_pos
    · exact hB
  · fin_cases R <;> cases p <;> simp <;> linarith
  · rw [sum_production]
    fin_cases R <;> simp <;> norm_num
  · rw [sum_production]
    fin_cases R <;> simp [prodCharge, unitCharge, mult_apply, Fin.sum_univ_three] <;> field_simp <;>
      ring

/-- For `c ∈ [0, 1]` and `d ∈ (0, 1]`, the squared Frobenius norms of `[[1, −c, −c], [0, 2/3, 0],
[0, 0, d]]` and of its inverse have product at most `(11/2 + 2d⁻²)·5`. -/
theorem sumSq_bound {c d : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1) :
    (∑ i, ∑ j, (!![1, 3 * c / 2, c * d⁻¹; 0, 3 / 2, 0; 0, 0, d⁻¹] : Matrix (Fin 3) (Fin 3) ℝ) i j
        ^ 2) *
      (∑ i, ∑ j, (!![1, -c, -c; 0, 2 / 3, 0; 0, 0, d] : Matrix (Fin 3) (Fin 3) ℝ) i j ^ 2) ≤
    (11 / 2 + 2 * d⁻¹ ^ 2) * 5 := by
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  have hdi : 0 < d⁻¹ := inv_pos.mpr hd0
  have h1 : (c * d⁻¹) ^ 2 ≤ d⁻¹ ^ 2 := by
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hc2
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · nlinarith
  · nlinarith

open Classical in
/-- **Witness: the spread of `|Γ̄(R) − γ(t R)|` diverges alone.** On `spreadSolvedChargeGraph`, that
is `S → ⟨A,B⟩ | ⟨⟩, A → ⟨A⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` at the unit charge, every output
`(1/2, 1/2), (1/2, 1/2), (ε, 1 − ε)` is the chart output of some logits for `0 < ε < 1`; along every
sequence of such logits with `ε → 0`, `|Γ̄(A) − 1|/|Γ̄(B) − 1| → ∞`, the ratios of the terminal
outputs and `κ((I − J)⁻¹)²` stay bounded, and the gauge-quotient condition number of `J_res`
diverges. -/
theorem spreadSolvedCharge_witness :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : spreadSolvedChargeGraph.ProdFun,
      spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 2 then e else 1 / 2)
          else (if R = 2 then 1 - e else 1 / 2)) ∧
    ∀ (η : ℕ → spreadSolvedChargeGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) =
        fun R p => if (show Bool from p) then (if R = 2 then e n else 1 / 2)
          else (if R = 2 then 1 - e n else 1 / 2)) →
      Tendsto (fun n
          => |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge
              (η n) 1 - 1| /
          |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge (η n) 2
              - 1|) atTop atTop ∧
      (∃ K : ℝ, ∀ n R R', spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) R false /
        spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) R' false ≤ K) ∧
      (∃ K : ℝ, ∀ n, Matrix.GaussNewton.condSq ((1 - spreadSolvedChargeGraph.solverJacobian
          spreadSolvedChargeGraph.unitCharge (spreadSolvedChargeGraph.softmaxShare (η
              n)))⁻¹) ≤ K) ∧
      Tendsto (fun n =>
        sSup ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
            ((spreadSolvedChargeGraph.cutIf false).residualJacobian
                spreadSolvedChargeGraph.unitCharge (η n))) /
          sInf ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
            ((spreadSolvedChargeGraph.cutIf false).residualJacobian
                spreadSolvedChargeGraph.unitCharge (η n))))
        atTop atTop := by
  refine ⟨fun e he0 he => chart_exists he0 he, fun η e he hlim hP => ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_inv_one_sub_le hlim
  have hW := fun n => solvedCharges (he n).2 (hP n)
  -- the coupling `c` and the decay `d` of the resolvent at step `n`
  have hcd : ∀ n, 0 ≤ (5 - 4 * e n) / (4 * (4 - 3 * e n)) ∧
      (5 - 4 * e n) / (4 * (4 - 3 * e n)) ≤ 1 ∧ 0 < 2 * (1 - e n) / (2 - e n) ∧
      2 * (1 - e n) / (2 - e n) ≤ 1 ∧ (2 * (1 - e n) / (2 - e n))⁻¹ ≤ M := fun n => by
    obtain ⟨h0, h1⟩ := he n
    have h3 : 0 < 4 - 3 * e n := by linarith
    have h2 : 0 < 2 - e n := by linarith
    have h1' : 0 < 1 - e n := by linarith
    refine ⟨div_nonneg (by linarith) (by positivity), ?_, by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one h2]; linarith
    · refine le_trans ?_ (hM n)
      rw [inv_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) h1']
      nlinarith
  have hJ := fun n => one_sub_jacobian (he n).1 (he n).2 (hP n)
  have hZX := fun n => resolvent_mul ((5 - 4 * e n) / (4 * (4 - 3 * e n)))
    (2 * (1 - e n) / (2 - e n)) (hcd n).2.2.1.ne'
  have hX := fun n => Matrix.inv_eq_right_inv (hZX n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the spread of `|Γ̄ − 1|`
    have hval : ∀ n, |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge
        (η n) 1 - 1| /
        |spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge (η n) 2 - 1|
            = (e n)⁻¹ + -1 := fun n => by
      obtain ⟨h0, h1⟩ := he n
      have h1' : 0 < 1 - e n := by linarith
      rw [(hW n).1, (hW n).2.1]
      have hB : 1 / (1 - e n) - 1 = e n / (1 - e n) := by field_simp; ring
      rw [hB, abs_of_pos (show (0 : ℝ) < e n / (1 - e n) by positivity)]
      norm_num
      field_simp
      ring
    exact (tendsto_atTop_add_const_right _ (-1)
      (tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim)).congr fun n => (hval n).symm
  · -- the spread of the terminal outputs
    refine ⟨2 + M, fun n R R' => ?_⟩
    obtain ⟨h0, h1⟩ := he n
    have h1' : 0 < 1 - e n := by linarith
    have hMn : (1 - e n)⁻¹ ≤ M := hM n
    have hq : 2⁻¹ / (1 - e n) ≤ 2 + M := by
      rw [div_eq_mul_inv, ← mul_inv]
      calc (2 * (1 - e n))⁻¹ ≤ (1 - e n)⁻¹ := by
            rw [inv_le_inv₀ (by positivity) h1']; linarith
        _ ≤ 2 + M := by linarith
    rw [hP n]
    fin_cases R <;> fin_cases R' <;> simp [div_self h1'.ne'] <;> linarith [hq]
  · -- `κ((I − J)⁻¹)²` stays bounded
    refine ⟨(11 / 2 + 2 * M ^ 2) * 5, fun n => ?_⟩
    obtain ⟨hc0, hc1, hd0, hd1, hdM⟩ := hcd n
    rw [hJ n, hX n]
    refine (condSq_le_sumSq_mul_sumSq (hZX n)).trans ((sumSq_bound hc0 hc1 hd0 hd1).trans ?_)
    have : (2 * (1 - e n) / (2 - e n))⁻¹ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (inv_pos.mpr hd0).le hdM 2
    nlinarith
  · -- the condition number of `J_res` diverges
    have hlow : ∀ n, 9 / (32 * M ^ 2) * (e n)⁻¹ ^ 2 ≤
        sSup ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
            ((spreadSolvedChargeGraph.cutIf false).residualJacobian
                spreadSolvedChargeGraph.unitCharge (η n))) /
          sInf ((spreadSolvedChargeGraph.cutIf false).quotientGainSet
            ((spreadSolvedChargeGraph.cutIf false).residualJacobian
                spreadSolvedChargeGraph.unitCharge (η n)))
        := fun n => by
      obtain ⟨h0, h1⟩ := he n
      have h1' : 0 < 1 - e n := by linarith
      have hβ : (fun R => spreadSolvedChargeGraph.chart spreadSolvedChargeGraph.unitCharge
          (spreadSolvedChargeGraph.softmaxShare (η n)) R false *
            (spreadSolvedChargeGraph.momentMap spreadSolvedChargeGraph.unitCharge (η
                n) R - 1)) =
          ![1 / 2 * (1 + 1 / (2 * (1 - e n))), 1 / 2, e n] := by
        funext R
        fin_cases R <;> simp [hP n, (hW n).1, (hW n).2.1, (hW n).2.2] <;> field_simp <;> ring
      have hβ0 : ∀ i, (![1 / 2 * (1 + 1 / (2 * (1 - e n))), 1 / 2, e n] : Fin 3 → ℝ) i ≠ 0 := by
        intro i
        fin_cases i
        · exact (by positivity : (0 : ℝ) < 1 / 2 * (1 + 1 / (2 * (1 - e n)))).ne'
        · exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
        · exact h0.ne'
      rw [hessian_eq, hJ n, hX n, hβ]
      refine le_trans ?_ (div_le_condSq_single
        (diagonal_inv_mul_mul_mul_diagonal (hZX n) hβ0) 1 2)
      obtain ⟨hc0, hc1, hd0, hd1, hdM⟩ := hcd n
      generalize (5 - 4 * e n) / (4 * (4 - 3 * e n)) = c at *
      generalize 2 * (1 - e n) / (2 - e n) = d at *
      simp only [Fin.sum_univ_three, mul_diagonal, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const,
        zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      clear hP hW hJ hZX hX hcd hM hβ hβ0
      generalize e n = x at *
      have hy : 0 < d⁻¹ := inv_pos.mpr hd0
      generalize d⁻¹ = y at *
      have hnum : 9 / 16 ≤ (3 * c / 2 * (1 / 2)) ^ 2 + (3 / 2 * (1 / 2)) ^ 2 := by
        nlinarith [sq_nonneg (3 * c / 2 * (1 / 2))]
      have hden0 : 0 < (c * y * x) ^ 2 + (y * x) ^ 2 := by positivity
      have hden : (c * y * x) ^ 2 + (y * x) ^ 2 ≤ 2 * M ^ 2 * x ^ 2 := by
        have hc2 : c ^ 2 ≤ 1 := by nlinarith
        have hy2 : y ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hy.le hdM 2
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have : (c * y * x) ^ 2 ≤ y ^ 2 * x ^ 2 := by
          rw [mul_pow, mul_pow]
          nlinarith [mul_nonneg (sq_nonneg y) hx2]
        nlinarith [mul_le_mul_of_nonneg_right hy2 hx2]
      calc 9 / (32 * M ^ 2) * x⁻¹ ^ 2 = 9 / 16 / (2 * M ^ 2 * x ^ 2) := by
            field_simp; ring
        _ ≤ ((3 * c / 2 * (1 / 2)) ^ 2 + (3 / 2 * (1 / 2)) ^ 2) / (2 * M ^ 2 * x ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden0 hden
    refine tendsto_atTop_mono hlow ?_
    exact ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim)).const_mul_atTop (by positivity)

end SpreadSolvedCharge

/-- **Witness skeleton** `S → ⟨A⟩ | ⟨⟩, A → ⟨B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` on `Fin 3` (`S = 0`, `A = 1`,
`B = 2`): production `true` references the next rule once (`B` itself at `B`); `false` is terminal
at every rule. -/
def spreadPGraph : Skeleton (Fin 3) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

namespace SpreadP

/-- Every rule of `spreadPGraph` is productive (its terminal production). -/
theorem productive : spreadPGraph.Productive := fun R =>
  IsProductive.step (G := spreadPGraph) (R := R) false fun _ h => (h rfl).elim

/-- The unit charge of `spreadPGraph` is positive. -/
theorem charge_pos : spreadPGraph.IsPositiveCharge spreadPGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of a rule of `spreadPGraph`. -/
theorem sum_production (R : Fin 3) (f : spreadPGraph.Production R → ℝ) : ∑ p, f p = f true + f false
    :=
  Fintype.sum_bool f

/-- The production charge `γ_φ(p)` of the terminal production at the unit charge is `1`, whatever
the values `φ` at the rules. Here the grammar is `spreadPGraph`. -/
theorem prodCharge_false (φ : Fin 3 → ℝ) (R : Fin 3) :
    spreadPGraph.prodCharge spreadPGraph.unitCharge φ (R := R) false = 1 := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge]

/-- The production charge `γ_φ(p)` of the reference production at rule `0` is `1 + φ(1)`, `φ` the
values at the rules. Here the grammar is `spreadPGraph` at the unit charge. -/
theorem prodCharge_true_zero (φ : Fin 3 → ℝ) :
    spreadPGraph.prodCharge spreadPGraph.unitCharge φ (R := 0) true = 1 + φ 1 := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge, Fin.sum_univ_three]

/-- The production charge `γ_φ(p)` of the reference production at rule `1` is `1 + φ(2)`, `φ` the
values at the rules. Here the grammar is `spreadPGraph` at the unit charge. -/
theorem prodCharge_true_one (φ : Fin 3 → ℝ) :
    spreadPGraph.prodCharge spreadPGraph.unitCharge φ (R := 1) true = 1 + φ 2 := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge, Fin.sum_univ_three]

/-- The production charge `γ_φ(p)` of the reference production at rule `2` is `1 + φ(2)`, `φ` the
values at the rules. Here the grammar is `spreadPGraph` at the unit charge. -/
theorem prodCharge_true_two (φ : Fin 3 → ℝ) :
    spreadPGraph.prodCharge spreadPGraph.unitCharge φ (R := 2) true = 1 + φ 2 := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge, Fin.sum_univ_three]

/-- The solved charges at logits whose chart output gives the referencing production `1/2` at the
rules `0` and `2` and `1 − e` at rule `1`. Here the grammar is `spreadPGraph` at the unit charge. -/
theorem solvedCharges {η : spreadPGraph.ProdFun} {e : ℝ}
    (hP : spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
      fun R p => if (show Bool from p) then (if R = 1 then 1 - e else 1 / 2)
        else (if R = 1 then e else 1 / 2)) :
    spreadPGraph.momentMap spreadPGraph.unitCharge η 2 = 2 ∧
    spreadPGraph.momentMap spreadPGraph.unitCharge η 1 = 3 - 2 * e ∧
    spreadPGraph.momentMap spreadPGraph.unitCharge η 0 = (5 - 2 * e) / 2 := by
  have hm : spreadPGraph.IsShareVector (spreadPGraph.softmaxShare η) :=
    ⟨fun R p => spreadPGraph.softmaxShare_pos η R p, spreadPGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
          hm.1 productive
  have hW := fun R => chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq, sum_production, hP] at hW
  have h0 := hW 0
  have h1 := hW 1
  have h2 := hW 2
  rw [prodCharge_true_zero, prodCharge_false] at h0
  rw [prodCharge_true_one, prodCharge_false] at h1
  rw [prodCharge_true_two, prodCharge_false] at h2
  simp only [Fin.isValue, one_div, if_true, Bool.false_eq_true, if_false, Fin.reduceEq,
    mul_one] at h0 h1 h2
  have hW2 : spreadPGraph.momentMap spreadPGraph.unitCharge η 2 = 2 := by linarith
  have hW1 : spreadPGraph.momentMap spreadPGraph.unitCharge η 1 = 3 - 2 * e := by
    rw [h1, hW2]; ring
  refine ⟨hW2, hW1, ?_⟩
  rw [h0, hW1]
  ring

/-- The solver Jacobian of the witness through its chart output and solved charges. Here the grammar
is `spreadPGraph` at the unit charge. -/
theorem jacobian_apply {η : spreadPGraph.ProdFun} (R S : Fin 3) :
    spreadPGraph.solverJacobian spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) R S =
      spreadPGraph.momentMap spreadPGraph.unitCharge η R *
        (spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) R true *
          (spreadPGraph.mult R true S : ℝ) /
          (1 + ∑ T, (spreadPGraph.mult R true T : ℝ) *
            spreadPGraph.momentMap spreadPGraph.unitCharge η T)) := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  rw [solverJacobian_softmaxShare_apply productive charge_pos, sum_production]
  simp [prodCharge, unitCharge, mult_apply]

/-- `I − J`, entry by entry, at logits whose chart output gives the referencing production `1/2` at
the rules `0` and `2` and `1 − e` at rule `1`, `0 < e < 1`. -/
theorem one_sub_jacobian {η : spreadPGraph.ProdFun} {e : ℝ} (he0 : 0 < e) (he : e < 1)
    (hP : spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
      fun R p => if (show Bool from p) then (if R = 1 then 1 - e else 1 / 2)
        else (if R = 1 then e else 1 / 2)) :
    1 - spreadPGraph.solverJacobian spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
      !![1, -((5 - 2 * e) / (4 * (4 - 2 * e))), 0; 0, 1, -((3 - 2 * e) * (1 - e) / 3);
        0, 0, 2 / 3] := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  obtain ⟨hW2, hW1, hW0⟩ := solvedCharges hP
  have h3 : (4 - 2 * e) ≠ 0 := by linarith
  have h4 : 1 + (3 - 2 * e) ≠ 0 := by linarith
  ext i j
  rw [Matrix.sub_apply, jacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hP, hW0, hW1, hW2, Fin.sum_univ_three, mult_apply] <;>
    field_simp <;> ring

open Classical in
/-- The squared gauge-quotient condition number of `J_res` on `spreadPGraph` at the unit charge and
on the full arm is `κ((I − J)⁻¹·diag β)²`, `β_R = P(false|R)·(Γ̄(R) − 1)`. -/
theorem hessian_eq (η : spreadPGraph.ProdFun) :
    sSup ((spreadPGraph.cutIf false).quotientGainSet
        ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge η)) /
      sInf ((spreadPGraph.cutIf false).quotientGainSet
        ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge η)) =
    condSq ((1 - spreadPGraph.solverJacobian spreadPGraph.unitCharge
        (spreadPGraph.softmaxShare η))⁻¹ *
      diagonal (fun R => spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η)
        R false * (spreadPGraph.momentMap spreadPGraph.unitCharge η R - 1))) :=
  sSup_div_sInf_quotientGainSet_residualJacobian (H := spreadPGraph) charge_pos
    (t := fun _ => false) (r := fun _ => true) (fun _ => Bool.false_ne_true)
    (fun _ q => by cases q; exacts [Or.inl rfl, Or.inr rfl]) (fun _ _ => rfl) η

/-- **The matrix inverse used for `I − J`** on `spreadPGraph`: for all `a` and `b`,
`[[1, −a, 0], [0, 1, −b], [0, 0, 2/3]]` times `[[1, a, 3ab/2], [0, 1, 3b/2], [0, 0, 3/2]]` is the
identity. -/
theorem resolvent_mul (a b : ℝ) :
    (!![1, -a, 0; 0, 1, -b; 0, 0, 2 / 3] : Matrix (Fin 3) (Fin 3) ℝ) *
      !![1, a, 3 * a * b / 2; 0, 1, 3 * b / 2; 0, 0, 3 / 2] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- For `0 < e < 1`, the output that gives the referencing production `1/2` at the rules `0` and `2`
and `1 − e` at rule `1` is the chart output of `spreadPGraph`, at the unit charge, of some logits.
-/
theorem chart_exists {e : ℝ} (he0 : 0 < e) (he : e < 1) :
    ∃ η : spreadPGraph.ProdFun,
      spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 1 then 1 - e else 1 / 2)
          else (if R = 1 then e else 1 / 2) := by
  have mult_apply : ∀ (R : Fin 3) (p : Bool) (S : Fin 3),
      spreadPGraph.mult R p S =
        if p then (if S.val = min (R.val + 1) 2 then 1 else 0) else 0 :=
    fun _ _ _ => rfl
  refine exists_chart_softmaxShare_eq charge_pos
    (x := ![(5 - 2 * e) / 2, 3 - 2 * e, 2]) (fun R => ?_) (fun R p => ?_) (fun R => ?_)
    (fun R => ?_)
  · fin_cases R
    · exact (by linarith : (0 : ℝ) < (5 - 2 * e) / 2)
    · exact (by linarith : (0 : ℝ) < 3 - 2 * e)
    · exact two_pos
  · fin_cases R <;> cases p <;> simp <;> linarith
  · rw [sum_production]
    fin_cases R <;> simp <;> norm_num
  · rw [sum_production]
    fin_cases R <;> simp [prodCharge, unitCharge, mult_apply, Fin.sum_univ_three] <;> ring

/-- For `a, b ∈ [0, 1]`, the squared Frobenius norms of `[[1, −a, 0], [0, 1, −b], [0, 0, 2/3]]` and
of its inverse have product at most `50`. -/
theorem sumSq_bound {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (∑ i, ∑ j, (!![1, a, 3 * a * b / 2; 0, 1, 3 * b / 2; 0, 0, 3 / 2] :
        Matrix (Fin 3) (Fin 3) ℝ) i j ^ 2) *
      (∑ i, ∑ j, (!![1, -a, 0; 0, 1, -b; 0, 0, 2 / 3] : Matrix (Fin 3) (Fin 3) ℝ) i j ^ 2) ≤
    10 * 5 := by
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  have hab : a * b ≤ 1 := by nlinarith
  have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  apply mul_le_mul _ _ (by positivity) (by norm_num)
  · nlinarith
  · nlinarith

open Classical in
/-- **Witness: the spread of the terminal outputs diverges alone.** On `spreadPGraph`, that is
`S → ⟨A⟩ | ⟨⟩, A → ⟨B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` at the unit charge, every output
`(1/2, 1/2), (1 − ε, ε), (1/2, 1/2)` is the chart output of some logits for `0 < ε < 1`; along every
sequence of such logits with `ε → 0`, `P(t|S)/P(t|A) → ∞`, the ratios of `|Γ̄(R) − 1|` and
`κ((I − J)⁻¹)²` stay bounded, and the gauge-quotient condition number of `J_res` diverges. -/
theorem spreadP_witness :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : spreadPGraph.ProdFun,
      spreadPGraph.chart spreadPGraph.unitCharge (spreadPGraph.softmaxShare η) =
        fun R p => if (show Bool from p) then (if R = 1 then 1 - e else 1 / 2)
          else (if R = 1 then e else 1 / 2)) ∧
    ∀ (η : ℕ → spreadPGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) =
        fun R p => if (show Bool from p) then (if R = 1 then 1 - e n else 1 / 2)
          else (if R = 1 then e n else 1 / 2)) →
      Tendsto (fun n => spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) 0 false /
        spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) 1 false) atTop atTop ∧
      (∃ K : ℝ, ∀ n R R',
        |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1| /
          |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R' - 1| ≤ K) ∧
      (∃ K : ℝ, ∀ n, Matrix.GaussNewton.condSq ((1 - spreadPGraph.solverJacobian
          spreadPGraph.unitCharge (spreadPGraph.softmaxShare (η n)))⁻¹) ≤ K) ∧
      Tendsto (fun n =>
        sSup ((spreadPGraph.cutIf false).quotientGainSet
            ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge (η n))) /
          sInf ((spreadPGraph.cutIf false).quotientGainSet
            ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge (η n))))
        atTop atTop := by
  refine ⟨fun e he0 he => chart_exists he0 he, fun η e he hlim hP => ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_inv_one_sub_le hlim
  have hW := fun n => solvedCharges (hP n)
  have hab : ∀ n, 0 ≤ (5 - 2 * e n) / (4 * (4 - 2 * e n)) ∧
      (5 - 2 * e n) / (4 * (4 - 2 * e n)) ≤ 1 ∧ 0 ≤ (3 - 2 * e n) * (1 - e n) / 3 ∧
      (3 - 2 * e n) * (1 - e n) / 3 ≤ 1 := fun n => by
    obtain ⟨h0, h1⟩ := he n
    have h3 : 0 < 4 - 2 * e n := by linarith
    refine ⟨div_nonneg (by linarith) (by positivity), ?_,
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num), ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one (by norm_num)]; nlinarith
  have hJ := fun n => one_sub_jacobian (he n).1 (he n).2 (hP n)
  have hZX := fun n => resolvent_mul ((5 - 2 * e n) / (4 * (4 - 2 * e n)))
    ((3 - 2 * e n) * (1 - e n) / 3)
  have hX := fun n => Matrix.inv_eq_right_inv (hZX n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the spread of the terminal outputs
    have hval : ∀ n, spreadPGraph.chart spreadPGraph.unitCharge
        (spreadPGraph.softmaxShare (η n)) 0 false /
        spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) 1 false = 2⁻¹ * (e n)⁻¹ := fun n => by
      rw [hP n]
      simp [div_eq_mul_inv]
    exact ((tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim).const_mul_atTop
      (by norm_num)).congr fun n => (hval n).symm
  · -- the spread of `|Γ̄ − 1|`
    refine ⟨2 * (2 + M), fun n R R' => ?_⟩
    obtain ⟨h0, h1⟩ := he n
    have hMn : (1 - e n)⁻¹ ≤ M := hM n
    have hR3 : ∀ R : Fin 3, R = 0 ∨ R = 1 ∨ R = 2 := by decide
    have hnum : ∀ R, |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1| ≤ 2 := by
      intro R
      rcases hR3 R with rfl | rfl | rfl
      · rw [(hW n).2.2, abs_le]; constructor <;> linarith
      · rw [(hW n).2.1, abs_le]; constructor <;> linarith
      · rw [(hW n).1, abs_le]; constructor <;> norm_num
    have hden : ∀ R, 0 < |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1| ∧
        |spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1|⁻¹ ≤ 2 + M := by
      intro R
      rcases hR3 R with rfl | rfl | rfl
      · rw [(hW n).2.2, abs_of_pos (by linarith)]
        refine ⟨by linarith, ?_⟩
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      · rw [(hW n).2.1, abs_of_pos (by linarith)]
        refine ⟨by linarith, ?_⟩
        have h1' : 0 < 1 - e n := by linarith
        calc (3 - 2 * e n - 1)⁻¹ = 2⁻¹ * (1 - e n)⁻¹ := by rw [← mul_inv]; ring_nf
          _ ≤ 2 + M := by nlinarith [inv_pos.mpr h1']
      · rw [(hW n).1]
        norm_num
        linarith
    rw [div_eq_mul_inv]
    exact mul_le_mul (hnum R) (hden R').2 (inv_nonneg.mpr (hden R').1.le) (by norm_num)
  · -- `κ((I − J)⁻¹)²` stays bounded
    refine ⟨10 * 5, fun n => ?_⟩
    obtain ⟨ha0, ha1, hb0, hb1⟩ := hab n
    rw [hJ n, hX n]
    exact (condSq_le_sumSq_mul_sumSq (hZX n)).trans (sumSq_bound ha0 ha1 hb0 hb1)
  · -- the condition number of `J_res` diverges
    have hlow : ∀ n, 1 / 128 * (e n)⁻¹ ^ 2 ≤
        sSup ((spreadPGraph.cutIf false).quotientGainSet
            ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge (η n))) /
          sInf ((spreadPGraph.cutIf false).quotientGainSet
            ((spreadPGraph.cutIf false).residualJacobian spreadPGraph.unitCharge (η n)))
        := fun n => by
      obtain ⟨h0, h1⟩ := he n
      have hβ : (fun R => spreadPGraph.chart spreadPGraph.unitCharge
          (spreadPGraph.softmaxShare (η n)) R false *
            (spreadPGraph.momentMap spreadPGraph.unitCharge (η n) R - 1)) =
          ![(3 - 2 * e n) / 4, e n * (2 - 2 * e n), 1 / 2] := by
        have hR3 : ∀ R : Fin 3, R = 0 ∨ R = 1 ∨ R = 2 := by decide
        funext R
        rcases hR3 R with rfl | rfl | rfl <;>
          simp only [hP n, (hW n).1, (hW n).2.1, (hW n).2.2, Bool.false_eq_true, if_false,
            Fin.isValue, Fin.reduceEq, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
      have hβ0 : ∀ i, (![(3 - 2 * e n) / 4, e n * (2 - 2 * e n), 1 / 2] : Fin 3 → ℝ) i ≠ 0 := by
        intro i
        fin_cases i
        · exact (by linarith : (0 : ℝ) < (3 - 2 * e n) / 4).ne'
        · exact (mul_pos h0 (by linarith : (0 : ℝ) < 2 - 2 * e n)).ne'
        · exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
      rw [hessian_eq, hJ n, hX n, hβ]
      refine le_trans ?_ (div_le_condSq_single
        (diagonal_inv_mul_mul_mul_diagonal (hZX n) hβ0) 0 1)
      obtain ⟨ha0, ha1, -, -⟩ := hab n
      generalize (5 - 2 * e n) / (4 * (4 - 2 * e n)) = a at *
      simp only [Fin.sum_univ_three, mul_diagonal, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_fin_const,
        zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      clear hP hW hJ hZX hX hab hM hβ hβ0
      generalize e n = x at *
      have hnum : 1 / 16 ≤ (1 * ((3 - 2 * x) / 4)) ^ 2 := by nlinarith
      have hden0 : 0 < (a * (x * (2 - 2 * x))) ^ 2 + (1 * (x * (2 - 2 * x))) ^ 2 := by
        have : 0 < x * (2 - 2 * x) := mul_pos h0 (by linarith)
        positivity
      have hden : (a * (x * (2 - 2 * x))) ^ 2 + (1 * (x * (2 - 2 * x))) ^ 2 ≤ 8 * x ^ 2 := by
        have hy : 0 ≤ x * (2 - 2 * x) := (mul_pos h0 (by linarith)).le
        have hy2 : x * (2 - 2 * x) ≤ 2 * x := by nlinarith
        have hy3 : (x * (2 - 2 * x)) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        rw [mul_pow, one_mul]
        nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg (x * (2 - 2 * x)))]
      calc 1 / 128 * x⁻¹ ^ 2 = 1 / 16 / (8 * x ^ 2) := by field_simp; ring
        _ ≤ (1 * ((3 - 2 * x) / 4)) ^ 2 / (8 * x ^ 2) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden0 hden
    refine tendsto_atTop_mono hlow ?_
    exact ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim)).const_mul_atTop (by norm_num)

end SpreadP

/-- **Witness skeleton** `A → ⟨B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` on `Fin 2`: production `true` references the
other rule once, `false` is terminal. -/
def resolventGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if S = R then 0 else 1) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

namespace Resolvent

/-- Every rule of `resolventGraph` is productive (its terminal production). -/
theorem productive : resolventGraph.Productive := fun R =>
  IsProductive.step (G := resolventGraph) (R := R) false fun _ h => (h rfl).elim

/-- The unit charge of `resolventGraph` is positive. -/
theorem charge_pos : resolventGraph.IsPositiveCharge resolventGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of a rule of `resolventGraph`. -/
theorem sum_production (R : Fin 2) (f : resolventGraph.Production R → ℝ) : ∑ p, f p = f true + f
    false :=
  Fintype.sum_bool f

/-- The production charge `γ_φ(p)` of the terminal production at the unit charge is `1`, whatever
the values `φ` at the rules. Here the grammar is `resolventGraph`. -/
theorem prodCharge_false (φ : Fin 2 → ℝ) (R : Fin 2) :
    resolventGraph.prodCharge resolventGraph.unitCharge φ (R := R) false = 1 := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge]

/-- The production charge `γ_φ(p)` of the reference production at rule `0` is `1 + φ(1)`, `φ` the
values at the rules. Here the grammar is `resolventGraph` at the unit charge. -/
theorem prodCharge_true_zero (φ : Fin 2 → ℝ) :
    resolventGraph.prodCharge resolventGraph.unitCharge φ (R := 0) true = 1 + φ 1 := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge, Fin.sum_univ_two]

/-- The production charge `γ_φ(p)` of the reference production at rule `1` is `1 + φ(0)`, `φ` the
values at the rules. Here the grammar is `resolventGraph` at the unit charge. -/
theorem prodCharge_true_one (φ : Fin 2 → ℝ) :
    resolventGraph.prodCharge resolventGraph.unitCharge φ (R := 1) true = 1 + φ 0 := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  simp [prodCharge, mult_apply, unitCharge, Fin.sum_univ_two]

/-- The solved charges at logits whose chart output gives the referencing production `1 − e` at both
rules, `0 < e < 1`. Here the grammar is `resolventGraph` at the unit charge. -/
theorem solvedCharges {η : resolventGraph.ProdFun} {e : ℝ} (he0 : 0 < e) (he : e < 1)
    (hP : resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
      fun _ p => if (show Bool from p) then 1 - e else e) :
    resolventGraph.momentMap resolventGraph.unitCharge η 0 = 1 / e ∧
    resolventGraph.momentMap resolventGraph.unitCharge η 1 = 1 / e := by
  have hm : resolventGraph.IsShareVector (resolventGraph.softmaxShare η) :=
    ⟨fun R p => resolventGraph.softmaxShare_pos η R p,
      resolventGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
          hm.1 productive
  have hW := fun R => chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq, sum_production, hP] at hW
  have h0 := hW 0
  have h1 := hW 1
  rw [prodCharge_true_zero, prodCharge_false] at h0
  rw [prodCharge_true_one, prodCharge_false] at h1
  simp only [if_true, Bool.false_eq_true, if_false, mul_one] at h0 h1
  have hsym : resolventGraph.momentMap resolventGraph.unitCharge η 0 =
      resolventGraph.momentMap resolventGraph.unitCharge η 1 := by
    have : (2 - e) * (resolventGraph.momentMap resolventGraph.unitCharge η 0 -
        resolventGraph.momentMap resolventGraph.unitCharge η 1) = 0 := by linear_combination h0 - h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hW0 : resolventGraph.momentMap resolventGraph.unitCharge η 0 = 1 / e := by
    rw [eq_div_iff he0.ne']
    rw [← hsym] at h0
    linarith
  exact ⟨hW0, hsym ▸ hW0⟩

/-- The solver Jacobian of the witness through its chart output and solved charges. Here the grammar
is `resolventGraph` at the unit charge. -/
theorem jacobian_apply {η : resolventGraph.ProdFun} (R S : Fin 2) :
    resolventGraph.solverJacobian resolventGraph.unitCharge (resolventGraph.softmaxShare η) R S =
      resolventGraph.momentMap resolventGraph.unitCharge η R *
        (resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) R true *
          (resolventGraph.mult R true S : ℝ) /
          (1 + ∑ T, (resolventGraph.mult R true T : ℝ) *
            resolventGraph.momentMap resolventGraph.unitCharge η T)) := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  rw [solverJacobian_softmaxShare_apply productive charge_pos, sum_production]
  simp [prodCharge, unitCharge, mult_apply]

/-- `I − J`, entry by entry, at logits whose chart output gives the referencing production `1 − e`
at both rules, `0 < e < 1`. Here the grammar is `resolventGraph` at the unit charge. -/
theorem one_sub_jacobian {η : resolventGraph.ProdFun} {e : ℝ} (he0 : 0 < e) (he : e < 1)
    (hP : resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
      fun _ p => if (show Bool from p) then 1 - e else e) :
    1 - resolventGraph.solverJacobian resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
      !![1, -((1 - e) / (1 + e)); -((1 - e) / (1 + e)), 1] := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  obtain ⟨hW0, hW1⟩ := solvedCharges he0 he hP
  have h3 : (1 + e) ≠ 0 := by linarith
  ext i j
  rw [Matrix.sub_apply, jacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hP, hW0, hW1, Fin.sum_univ_two, mult_apply] <;>
    field_simp <;> ring

open Classical in
/-- The squared gauge-quotient condition number of `J_res` on `resolventGraph` at the unit charge
and on the full arm is `κ((I − J)⁻¹·diag β)²`, `β_R = P(false|R)·(Γ̄(R) − 1)`. -/
theorem hessian_eq (η : resolventGraph.ProdFun) :
    sSup ((resolventGraph.cutIf false).quotientGainSet
        ((resolventGraph.cutIf false).residualJacobian resolventGraph.unitCharge η)) /
      sInf ((resolventGraph.cutIf false).quotientGainSet
        ((resolventGraph.cutIf false).residualJacobian resolventGraph.unitCharge η)) =
    condSq ((1 - resolventGraph.solverJacobian resolventGraph.unitCharge
        (resolventGraph.softmaxShare η))⁻¹ *
      diagonal (fun R => resolventGraph.chart resolventGraph.unitCharge
        (resolventGraph.softmaxShare η) R false *
          (resolventGraph.momentMap resolventGraph.unitCharge η R - 1))) :=
  sSup_div_sInf_quotientGainSet_residualJacobian (H := resolventGraph)
    charge_pos (t := fun _ => false) (r := fun _ => true) (fun _ => Bool.false_ne_true)
    (fun _ q => by cases q; exacts [Or.inl rfl, Or.inr rfl]) (fun _ _ => rfl) η

/-- **The explicit inverse of `I − J`** on `resolventGraph`, stated as a matrix identity: for
`e > 0`, `[[1, −(1 − e)/(1 + e)], [−(1 − e)/(1 + e), 1]]` (the form of `I − J` in
`FactorWitness.Resolvent.one_sub_jacobian`) times the matrix with diagonal entries `(1 + e)²/(4e)`
and other entries `(1 − e)(1 + e)/(4e)` is the identity. -/
theorem resolvent_mul {e : ℝ} (he0 : 0 < e) :
    (!![1, -((1 - e) / (1 + e)); -((1 - e) / (1 + e)), 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![(1 + e) ^ 2 / (4 * e), (1 - e) * (1 + e) / (4 * e);
        (1 - e) * (1 + e) / (4 * e), (1 + e) ^ 2 / (4 * e)] = 1 := by
  have h3 : (1 + e) ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    ring

/-- **The squared condition number of the resolvent** of `resolventGraph` at the unit charge and the
output `(1 − e, e)`, `0 < e < 1`, is `e⁻²`; the statement is for the explicit inverse matrix of
`FactorWitness.Resolvent.resolvent_mul`. -/
theorem condSq_resolvent {e : ℝ} (he0 : 0 < e) (he : e < 1) :
    condSq (!![(1 + e) ^ 2 / (4 * e), (1 - e) * (1 + e) / (4 * e);
        (1 - e) * (1 + e) / (4 * e), (1 + e) ^ 2 / (4 * e)] : Matrix (Fin 2) (Fin 2) ℝ) =
      e⁻¹ ^ 2 := by
  have h1 : 0 < 1 - e := by linarith
  have he' : e ≠ 0 := he0.ne'
  rw [TwoByTwo.condSq_symm (by positivity)]
  have hs : (1 + e) ^ 2 / (4 * e) + (1 - e) * (1 + e) / (4 * e) = (1 + e) / (2 * e) := by
    field_simp; ring
  have hd : (1 + e) ^ 2 / (4 * e) - (1 - e) * (1 + e) / (4 * e) = (1 + e) / 2 := by
    field_simp; ring
  have hpos : (1 + e) ≠ 0 := by linarith
  have h2 : (1 + e) ^ 2 / (2 * e) ^ 2 / ((1 + e) ^ 2 / 2 ^ 2) = 1 / e ^ 2 := by
    field_simp
  rw [hs, hd, div_pow, div_pow, h2, one_div, inv_pow]

/-- For `0 < e < 1`, the output that gives the referencing production `1 − e` at both rules is the
chart output of `resolventGraph`, at the unit charge, of some logits. -/
theorem chart_exists {e : ℝ} (he0 : 0 < e) (he : e < 1) :
    ∃ η : resolventGraph.ProdFun,
      resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
        fun _ p => if (show Bool from p) then 1 - e else e := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      resolventGraph.mult R p S =
        if p then (if S = R then 0 else 1) else 0 :=
    fun _ _ _ => rfl
  refine exists_chart_softmaxShare_eq charge_pos
    (x := ![1 / e, 1 / e]) (fun R => ?_) (fun R p => ?_) (fun R => ?_) (fun R => ?_)
  · fin_cases R
    · exact one_div_pos.mpr he0
    · exact one_div_pos.mpr he0
  · cases p
    · exact he0
    · exact (by linarith : (0 : ℝ) < 1 - e)
  · rw [sum_production]
    simp
  · rw [sum_production]
    fin_cases R <;> simp [prodCharge, unitCharge, mult_apply, Fin.sum_univ_two] <;> field_simp <;>
      ring

open Classical in
/-- **Witness: the resolvent condition number diverges alone.** On `resolventGraph`, that is
`A → ⟨B⟩ | ⟨⟩, B → ⟨A⟩ | ⟨⟩` at the unit charge, every output `(1 − ε, ε)` at both rules is the
chart output of some logits for `0 < ε < 1`; along every sequence of such logits with `ε → 0`,
`κ((I − J)⁻¹)² → ∞` while the ratios of the terminal outputs and of `|Γ̄(R) − 1|` stay bounded, and
the gauge-quotient condition number of `J_res` diverges. -/
theorem resolvent_witness :
    (∀ e : ℝ, 0 < e → e < 1 → ∃ η : resolventGraph.ProdFun,
      resolventGraph.chart resolventGraph.unitCharge (resolventGraph.softmaxShare η) =
        fun _ p => if (show Bool from p) then 1 - e else e) ∧
    ∀ (η : ℕ → resolventGraph.ProdFun) (e : ℕ → ℝ), (∀ n, 0 < e n ∧ e n < 1) →
      Tendsto e atTop (𝓝 0) →
      (∀ n, resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) =
        fun _ p => if (show Bool from p) then 1 - e n else e n) →
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - resolventGraph.solverJacobian
          resolventGraph.unitCharge (resolventGraph.softmaxShare (η n)))⁻¹))
        atTop atTop ∧
      (∃ K : ℝ, ∀ n R R', resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) R false /
        resolventGraph.chart resolventGraph.unitCharge
          (resolventGraph.softmaxShare (η n)) R' false ≤ K) ∧
      (∃ K : ℝ, ∀ n R R',
        |resolventGraph.momentMap resolventGraph.unitCharge (η n) R - 1| /
          |resolventGraph.momentMap resolventGraph.unitCharge (η n) R' - 1| ≤ K) ∧
      Tendsto (fun n =>
        sSup ((resolventGraph.cutIf false).quotientGainSet
            ((resolventGraph.cutIf false).residualJacobian resolventGraph.unitCharge
              (η n))) /
          sInf ((resolventGraph.cutIf false).quotientGainSet
            ((resolventGraph.cutIf false).residualJacobian resolventGraph.unitCharge
              (η n))))
        atTop atTop := by
  refine ⟨fun e he0 he => chart_exists he0 he, fun η e he hlim hP => ?_⟩
  have hW := fun n => solvedCharges (he n).1 (he n).2 (hP n)
  have hJ := fun n => one_sub_jacobian (he n).1 (he n).2 (hP n)
  have hX := fun n => Matrix.inv_eq_right_inv (resolvent_mul (he n).1)
  have hκ : ∀ n, Matrix.GaussNewton.condSq ((1 - resolventGraph.solverJacobian
      resolventGraph.unitCharge (resolventGraph.softmaxShare (η n)))⁻¹) = (e n)⁻¹ ^ 2 :=
    fun n => by rw [hJ n, hX n, condSq_resolvent (he n).1 (he n).2]
  have hlimκ : Tendsto (fun n => (e n)⁻¹ ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_inv_atTop_of_pos (fun n => (he n).1) hlim)
  refine ⟨hlimκ.congr fun n => (hκ n).symm, ⟨1, fun n R R' => ?_⟩, ⟨1, fun n R R' => ?_⟩, ?_⟩
  · rw [hP n]
    simp [div_self (he n).1.ne']
  · have hR2 : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
    have hWR : ∀ R, resolventGraph.momentMap resolventGraph.unitCharge (η n) R = 1 / e n := by
      intro R
      rcases hR2 R with rfl | rfl
      exacts [(hW n).1, (hW n).2]
    have hne : 1 / e n - 1 ≠ 0 := by
      have : 1 < 1 / e n := by rw [lt_div_iff₀ (he n).1]; linarith [(he n).2]
      linarith
    rw [hWR, hWR, div_self (abs_ne_zero.mpr hne)]
  · refine hlimκ.congr fun n => ?_
    obtain ⟨h0, h1⟩ := he n
    have hβ : (fun R => resolventGraph.chart resolventGraph.unitCharge
        (resolventGraph.softmaxShare (η n)) R false *
          (resolventGraph.momentMap resolventGraph.unitCharge (η n) R - 1)) =
        fun _ => 1 - e n := by
      have hR2 : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
      funext R
      rcases hR2 R with rfl | rfl <;>
        simp only [hP n, (hW n).1, (hW n).2, Bool.false_eq_true, if_false] <;>
        field_simp
    rw [hessian_eq, hJ n, hX n, hβ]
    have hD : (!![(1 + e n) ^ 2 / (4 * e n), (1 - e n) * (1 + e n) / (4 * e n);
          (1 - e n) * (1 + e n) / (4 * e n), (1 + e n) ^ 2 / (4 * e n)] :
            Matrix (Fin 2) (Fin 2) ℝ) * diagonal (fun _ => 1 - e n) =
        !![(1 + e n) ^ 2 / (4 * e n) * (1 - e n),
            (1 - e n) * (1 + e n) / (4 * e n) * (1 - e n);
          (1 - e n) * (1 + e n) / (4 * e n) * (1 - e n),
            (1 + e n) ^ 2 / (4 * e n) * (1 - e n)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1' : 0 < 1 - e n := by linarith
    rw [hD, TwoByTwo.condSq_symm_mul (by positivity) h1'.ne', condSq_resolvent h0 h1]

end Resolvent

/-- **Witness skeleton** `A → ⟨A,B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` on `Fin 2` (`A = 0`, `B = 1`): production
`true` references both rules once at `A` and `B` once at `B`; `false` is terminal. -/
def cancelGraph : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

namespace Cancel

/-- Every rule of `cancelGraph` is productive (its terminal production). -/
theorem productive : cancelGraph.Productive := fun R =>
  IsProductive.step (G := cancelGraph) (R := R) false fun _ h => (h rfl).elim

/-- The unit charge of `cancelGraph` is positive. -/
theorem charge_pos : cancelGraph.IsPositiveCharge cancelGraph.unitCharge :=
  fun _ _ => one_pos

/-- A sum over the two productions of a rule of `cancelGraph`. -/
theorem sum_production (R : Fin 2) (f : cancelGraph.Production R → ℝ) : ∑ p, f p = f true + f false
    :=
  Fintype.sum_bool f

/-- The chart rows of `cancelGraph` used along the witness sequence: `(1/2, 1/2)` at `A`,
`(1 − δ, δ)` at `B`. -/
noncomputable def rows (δ : ℝ) : cancelGraph.ProdFun :=
  fun R p => if (show Bool from p) then (if R = 1 then 1 - δ else 1 / 2)
    else (if R = 1 then δ else 1 / 2)

/-- For `0 < δ < 1`, the output `rows δ` is the chart output of `cancelGraph`, at the unit charge,
of some logits. -/
theorem chart_exists {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1) :
    ∃ η : cancelGraph.ProdFun,
      cancelGraph.chart cancelGraph.unitCharge (cancelGraph.softmaxShare η) = rows δ := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      cancelGraph.mult R p S =
        if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  refine exists_chart_softmaxShare_eq charge_pos
    (x := ![2 + 1 / δ, 1 / δ]) (fun R => ?_) (fun R p => ?_) (fun R => ?_) (fun R => ?_)
  · fin_cases R
    · exact (by positivity : (0 : ℝ) < 2 + 1 / δ)
    · exact one_div_pos.mpr hδ0
  · fin_cases R <;> cases p <;> simp [rows] <;> linarith
  · rw [sum_production]
    fin_cases R <;> simp [rows]
    norm_num
  · rw [sum_production]
    fin_cases R <;> simp [rows, prodCharge, unitCharge, mult_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring

/-- The solved charges at logits whose chart output is `rows δ`, `δ > 0`. Here the grammar is
`cancelGraph` at the unit charge. -/
theorem solvedCharges {η : cancelGraph.ProdFun} {δ : ℝ} (hδ0 : 0 < δ)
    (hP : cancelGraph.chart cancelGraph.unitCharge (cancelGraph.softmaxShare η) = rows δ) :
    cancelGraph.momentMap cancelGraph.unitCharge η 1 = 1 / δ ∧
    cancelGraph.momentMap cancelGraph.unitCharge η 0 = 2 + 1 / δ := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      cancelGraph.mult R p S =
        if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  have hm : cancelGraph.IsShareVector (cancelGraph.softmaxShare η) :=
    ⟨fun R p => cancelGraph.softmaxShare_pos η R p, cancelGraph.softmaxShare_isShareNormalized η⟩
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp charge_pos
          hm.1 productive
  have hW := fun R => chargedLfp_eq_sum_chart_mul charge_pos hm.isClosedShare hfix R
  simp only [← momentMap_eq, sum_production, hP] at hW
  have h0 := hW 0
  have h1 := hW 1
  simp only [rows, prodCharge, unitCharge, mult_apply, Fin.sum_univ_two, Fin.isValue, if_true,
    Bool.false_eq_true, if_false, Fin.reduceEq, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
    add_zero, zero_add, mul_one] at h0 h1
  have hW1 : cancelGraph.momentMap cancelGraph.unitCharge η 1 = 1 / δ := by
    rw [eq_div_iff hδ0.ne']; linarith
  refine ⟨hW1, ?_⟩
  linarith

/-- The solver Jacobian of the witness through its chart output and solved charges. Here the grammar
is `cancelGraph` at the unit charge. -/
theorem jacobian_apply {η : cancelGraph.ProdFun} (R S : Fin 2) :
    cancelGraph.solverJacobian cancelGraph.unitCharge (cancelGraph.softmaxShare η) R S =
      cancelGraph.momentMap cancelGraph.unitCharge η R *
        (cancelGraph.chart cancelGraph.unitCharge (cancelGraph.softmaxShare η) R true *
          (cancelGraph.mult R true S : ℝ) /
          (1 + ∑ T, (cancelGraph.mult R true T : ℝ) *
            cancelGraph.momentMap cancelGraph.unitCharge η T)) := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      cancelGraph.mult R p S =
        if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  rw [solverJacobian_softmaxShare_apply productive charge_pos, sum_production]
  simp [prodCharge, unitCharge, mult_apply]

/-- `I − J`, entry by entry, at logits whose chart output is `rows δ`, `δ > 0`. Here the grammar is
`cancelGraph` at the unit charge. -/
theorem one_sub_jacobian {η : cancelGraph.ProdFun} {δ : ℝ} (hδ0 : 0 < δ)
    (hP : cancelGraph.chart cancelGraph.unitCharge (cancelGraph.softmaxShare η) = rows δ) :
    1 - cancelGraph.solverJacobian cancelGraph.unitCharge (cancelGraph.softmaxShare η) =
      !![(4 * δ + 3) / (2 * (3 * δ + 2)), -((2 * δ + 1) / (2 * (3 * δ + 2)));
        0, 2 * δ / (1 + δ)] := by
  have mult_apply : ∀ (R : Fin 2) (p : Bool) (S : Fin 2),
      cancelGraph.mult R p S =
        if p then (if R = 0 then 1 else (if S = 1 then 1 else 0)) else 0 :=
    fun _ _ _ => rfl
  obtain ⟨hW1, hW0⟩ := solvedCharges hδ0 hP
  have h3 : (3 * δ + 2) ≠ 0 := by linarith
  have h4 : (1 + δ) ≠ 0 := by linarith
  ext i j
  rw [Matrix.sub_apply, jacobian_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hP, rows, hW0, hW1, Fin.sum_univ_two, mult_apply] <;>
    field_simp <;> ring

open Classical in
/-- The squared gauge-quotient condition number of `J_res` on `cancelGraph` at the unit charge and
on the full arm is `κ((I − J)⁻¹·diag β)²`, `β_R = P(false|R)·(Γ̄(R) − 1)`. -/
theorem hessian_eq (η : cancelGraph.ProdFun) :
    sSup ((cancelGraph.cutIf false).quotientGainSet
        ((cancelGraph.cutIf false).residualJacobian cancelGraph.unitCharge η)) /
      sInf ((cancelGraph.cutIf false).quotientGainSet
        ((cancelGraph.cutIf false).residualJacobian cancelGraph.unitCharge η)) =
    condSq ((1 - cancelGraph.solverJacobian cancelGraph.unitCharge
        (cancelGraph.softmaxShare η))⁻¹ *
      diagonal (fun R => cancelGraph.chart cancelGraph.unitCharge (cancelGraph.softmaxShare η)
        R false * (cancelGraph.momentMap cancelGraph.unitCharge η R - 1))) :=
  sSup_div_sInf_quotientGainSet_residualJacobian (H := cancelGraph) charge_pos
    (t := fun _ => false) (r := fun _ => true) (fun _ => Bool.false_ne_true)
    (fun _ q => by cases q; exacts [Or.inl rfl, Or.inr rfl]) (fun _ _ => rfl) η

/-- **The explicit inverse of `I − J`** on `cancelGraph`, stated as a matrix identity: for `p ≠ 0`
and `q ≠ 0`, `[[p, −a], [0, q]]` times `[[1/p, a/(pq)], [0, 1/q]]` is the identity (the form of
`I − J` is `FactorWitness.Cancel.one_sub_jacobian`). -/
theorem resolvent_mul {p q a : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (!![p, -a; 0, q] : Matrix (Fin 2) (Fin 2) ℝ) * !![p⁻¹, a * p⁻¹ * q⁻¹; 0, q⁻¹] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq]
  field_simp
  ring

/-- For `δ > 0`, `p ∈ [1/2, 1]`, `q ∈ [δ, 2δ]`, `a ∈ [0, 1/2]`, `b0 ∈ [1/(2δ), 1/δ]` and `b1 ∈ [1/2,
1]`, the squared Frobenius norms of `[[p, −a], [0, q]]⁻¹·diag(b0, b1)` and of its inverse have
product at most `126`. -/
theorem sumSq_bound {δ p q a b0 b1 : ℝ} (hδ : 0 < δ) (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1)
    (hq1 : δ ≤ q) (hq2 : q ≤ 2 * δ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (hb01 : 1 / (2 * δ) ≤ b0)
    (hb02 : b0 ≤ 1 / δ) (hb11 : 1 / 2 ≤ b1) (hb12 : b1 ≤ 1) :
    (∑ i, ∑ j, ((!![p⁻¹, a * p⁻¹ * q⁻¹; 0, q⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) *
        diagonal ![b0, b1]) i j ^ 2) *
      (∑ i, ∑ j, (diagonal (![b0, b1])⁻¹ * (!![p, -a; 0, q] : Matrix (Fin 2) (Fin 2) ℝ)) i j ^ 2)
      ≤ 126 := by
  simp only [Fin.sum_univ_two, mul_diagonal, diagonal_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Pi.inv_apply, zero_mul, mul_zero]
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < b0 := lt_of_lt_of_le (by positivity) hb01
  have hb1 : 0 < b1 := by linarith
  have key : ∀ {u v U V : ℝ}, 0 ≤ u → 0 ≤ v → u ≤ U → v ≤ V → (u * v) ^ 2 ≤ (U * V) ^ 2 :=
    fun hu hv huU hvV =>
      pow_le_pow_left₀ (mul_nonneg hu hv) (mul_le_mul huU hvV hv (hu.trans huU)) 2
  have hpi : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
  have hqi : q⁻¹ ≤ 1 / δ := by rw [one_div, inv_le_inv₀ hq0 hδ]; exact hq1
  have hb0i : b0⁻¹ ≤ 2 * δ := by
    rw [inv_le_comm₀ hb0 (by positivity), ← one_div]; exact hb01
  have hb1i : b1⁻¹ ≤ 2 := by rw [inv_le_comm₀ hb1 two_pos]; linarith
  have e1 : (p⁻¹ * b0) ^ 2 ≤ (2 * (1 / δ)) ^ 2 := key (by positivity) hb0.le hpi hb02
  have e2 : (a * p⁻¹ * q⁻¹ * b1) ^ 2 ≤ (1 / 2 * 2 * (1 / δ) * 1) ^ 2 :=
    key (by positivity) hb1.le (mul_le_mul (mul_le_mul ha1 hpi (by positivity) (by norm_num)) hqi
      (by positivity) (by positivity)) hb12
  have e3 : (q⁻¹ * b1) ^ 2 ≤ (1 / δ * 1) ^ 2 := key (by positivity) hb1.le hqi hb12
  have f1 : (b0⁻¹ * p) ^ 2 ≤ (2 * δ * 1) ^ 2 := key (by positivity) hp0.le hb0i hp2
  have f2 : (b0⁻¹ * -a) ^ 2 ≤ (2 * δ * (1 / 2)) ^ 2 := by
    rw [mul_neg, neg_sq]; exact key (by positivity) ha0 hb0i ha1
  have f3 : (b1⁻¹ * q) ^ 2 ≤ (2 * (2 * δ)) ^ 2 := key (by positivity) hq0.le hb1i hq2
  have hS1 : (p⁻¹ * b0) ^ 2 + (a * p⁻¹ * q⁻¹ * b1) ^ 2 + ((0 : ℝ) ^ 2 + (q⁻¹ * b1) ^ 2) ≤
      6 * (1 / δ) ^ 2 := by nlinarith
  have hS2 : (b0⁻¹ * p) ^ 2 + (b0⁻¹ * -a) ^ 2 + ((0 : ℝ) ^ 2 + (b1⁻¹ * q) ^ 2) ≤ 21 * δ ^ 2 := by
    nlinarith
  calc _ ≤ 6 * (1 / δ) ^ 2 * (21 * δ ^ 2) :=
        mul_le_mul hS1 hS2 (by positivity) (by positivity)
    _ = 126 := by field_simp; ring

open Classical in
/-- **Witness: two factors cancel.** On `cancelGraph`, that is `A → ⟨A,B⟩ | ⟨⟩, B → ⟨B⟩ | ⟨⟩` at the
unit charge, there is a sequence of logits, built with chart rows `(1/2, 1/2)` at `A` and
`(1 − δ, δ)` at `B`, `δ = 1/(n + 2)`, along which the terminal output of `B` tends to `0`, the ratio
of the terminal outputs and `κ((I − J)⁻¹)²` diverge together, and the squared gauge-quotient
condition number of `J_res` stays bounded. -/
theorem cancel_witness :
    ∃ η : ℕ → cancelGraph.ProdFun,
      Tendsto (fun n => cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 1 false) atTop (𝓝 0) ∧
      Tendsto (fun n => cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 0 false /
        cancelGraph.chart cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)) 1 false) atTop atTop ∧
      Tendsto (fun n => Matrix.GaussNewton.condSq ((1 - cancelGraph.solverJacobian
          cancelGraph.unitCharge (cancelGraph.softmaxShare (η n)))⁻¹))
        atTop atTop ∧
      ∃ K : ℝ, ∀ n,
        sSup ((cancelGraph.cutIf false).quotientGainSet
            ((cancelGraph.cutIf false).residualJacobian cancelGraph.unitCharge (η n))) /
          sInf ((cancelGraph.cutIf false).quotientGainSet
            ((cancelGraph.cutIf false).residualJacobian cancelGraph.unitCharge (η n)))
          ≤ K := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hδdef
  have hδ0 : ∀ n, 0 < δ n := fun n => by positivity
  have hδ2 : ∀ n, δ n ≤ 1 / 2 := fun n => by
    simp only [hδdef]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun n => (δ n)⁻¹) atTop atTop := tendsto_inv_atTop_of_pos hδ0 hlim
  choose η hη using fun n => chart_exists (hδ0 n) (by linarith [hδ2 n])
  have hP1 : ∀ n, cancelGraph.chart cancelGraph.unitCharge
      (cancelGraph.softmaxShare (η n)) 1 false = δ n := fun n => by
    rw [hη n]; simp [rows]
  have hP0 : ∀ n, cancelGraph.chart cancelGraph.unitCharge
      (cancelGraph.softmaxShare (η n)) 0 false = 1 / 2 := fun n => by
    rw [hη n]; simp [rows]
  -- the entries of `I − J` and their ranges
  have hrange : ∀ n, 1 / 2 ≤ (4 * δ n + 3) / (2 * (3 * δ n + 2)) ∧
      (4 * δ n + 3) / (2 * (3 * δ n + 2)) ≤ 1 ∧ δ n ≤ 2 * δ n / (1 + δ n) ∧
      2 * δ n / (1 + δ n) ≤ 2 * δ n ∧ 0 ≤ (2 * δ n + 1) / (2 * (3 * δ n + 2)) ∧
      (2 * δ n + 1) / (2 * (3 * δ n + 2)) ≤ 1 / 2 := fun n => by
    have h0 := hδ0 n
    have h2 := hδ2 n
    refine ⟨?_, ?_, ?_, ?_, by positivity, ?_⟩
    · rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hJ := fun n => one_sub_jacobian (hδ0 n) (hη n)
  have hZX := fun n => resolvent_mul (a := (2 * δ n + 1) / (2 * (3 * δ n + 2)))
    (lt_of_lt_of_le (by norm_num) (hrange n).1).ne'
    (lt_of_lt_of_le (hδ0 n) (hrange n).2.2.1).ne'
  have hX := fun n => Matrix.inv_eq_right_inv (hZX n)
  refine ⟨η, ?_, ?_, ?_, ⟨126, fun n => ?_⟩⟩
  · exact hlim.congr fun n => (hP1 n).symm
  · refine (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun n => ?_
    rw [hP0 n, hP1 n]
    ring
  · -- `κ((I − J)⁻¹)²` diverges
    have hlow : ∀ n, 1 / 16 * (δ n)⁻¹ ^ 2 ≤ Matrix.GaussNewton.condSq
        ((1 - cancelGraph.solverJacobian cancelGraph.unitCharge
          (cancelGraph.softmaxShare (η n)))⁻¹) := fun n => by
      rw [hJ n, hX n]
      refine le_trans ?_ (div_le_condSq_single (hZX n) 1 0)
      obtain ⟨hp1, hp2, hq1, hq2, -, -⟩ := hrange n
      have h0 := hδ0 n
      generalize (4 * δ n + 3) / (2 * (3 * δ n + 2)) = p at *
      generalize 2 * δ n / (1 + δ n) = q at *
      generalize (2 * δ n + 1) / (2 * (3 * δ n + 2)) = a at *
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hp0 : 0 < p := by linarith
      have hq0 : 0 < q := by linarith
      have hqi : 1 / (2 * δ n) ≤ q⁻¹ := by
        rw [one_div, inv_le_inv₀ (by positivity) hq0]; exact hq2
      rw [le_div_iff₀ (by positivity)]
      have hp2' : p⁻¹ ^ 2 ≤ 4 := by
        have : p⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp0 two_pos]; linarith
        nlinarith [inv_pos.mpr hp0]
      have hq2' : (1 / (2 * δ n)) ^ 2 ≤ q⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hqi 2
      have : 1 / 16 * (δ n)⁻¹ ^ 2 * 4 = (1 / (2 * δ n)) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (a * p⁻¹ * q⁻¹), sq_nonneg (δ n)⁻¹]
    exact tendsto_atTop_mono hlow
      (((tendsto_pow_atTop two_ne_zero).comp hinv).const_mul_atTop (by norm_num))
  · -- the condition number of `J_res` stays bounded
    have h0 := hδ0 n
    have h2 := hδ2 n
    have hβ : (fun R => cancelGraph.chart cancelGraph.unitCharge
        (cancelGraph.softmaxShare (η n)) R false *
          (cancelGraph.momentMap cancelGraph.unitCharge (η n) R - 1)) =
        ![(1 + δ n) / (2 * δ n), 1 - δ n] := by
      obtain ⟨hW1, hW0⟩ := solvedCharges h0 (hη n)
      have hR2 : ∀ R : Fin 2, R = 0 ∨ R = 1 := by decide
      funext R
      rcases hR2 R with rfl | rfl
      · rw [hP0 n, hW0]
        simp only [Matrix.cons_val_zero]
        field_simp
        ring
      · rw [hP1 n, hW1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp
    have hβ0 : ∀ i, (![(1 + δ n) / (2 * δ n), 1 - δ n] : Fin 2 → ℝ) i ≠ 0 := by
      intro i
      fin_cases i
      · exact (by positivity : (0 : ℝ) < (1 + δ n) / (2 * δ n)).ne'
      · exact (by linarith : (0 : ℝ) < 1 - δ n).ne'
    rw [hessian_eq, hJ n, hX n, hβ]
    refine (condSq_le_sumSq_mul_sumSq (diagonal_inv_mul_mul_mul_diagonal (hZX n) hβ0)).trans ?_
    obtain ⟨hp1, hp2, hq1, hq2, ha0, ha1⟩ := hrange n
    refine sumSq_bound h0 hp1 hp2 hq1 hq2 ha0 ha1 ?_ ?_ (by linarith) (by linarith)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) h0]; nlinarith

end Cancel

end FactorWitness

end PricedGrammars
