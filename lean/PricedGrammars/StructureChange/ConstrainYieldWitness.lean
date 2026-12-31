/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# A witness: constraining by the yield is not the conditional law

The grammar `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a`, constrained by the automaton recording whether
the yield is `a`, gives `s_a → ⟨T_a⟩ | ⟨U_a⟩`, `T_a → a`, `U_a → a`. At the unit charge and equal
shares the constrained grammar prices the two productions of `s_a` at `1/2` each, while the law of
the input grammar conditioned on the yield being `a` gives them `1/3` and `2/3`; the conditional
share vector realising the conditional law at the carried unit charge is `(2/3, 4/3)`.

## Main definitions

* `YieldConstraintWitness.yieldGraph`, `yieldAutomaton` — the grammar and the automaton.
* `YieldConstraintWitness.YieldRule`, `ruleSa`, `ruleTa`, `ruleUa` — the rules of the constrained
  grammar and its copies `s_a`, `T_a`, `U_a`.

## Main results

* `YieldConstraintWitness.not_isConstrainRefused_zero` — the constraint is not refused (the fresh
  start of the product skeleton derives within the transitions).
* `YieldConstraintWitness.reachSet_constrained`, `YieldConstraintWitness.n_constrained` — the
  shape of the constrained grammar: its rules are the fresh start, `s_a`, `T_a`, `U_a`.
* `YieldConstraintWitness.chart_constrained_S_true` — its pricing at the unit charge and equal
  shares, `1/2` at each production of `s_a`.
* `YieldConstraintWitness.sum_conditionalRows_zero`,
  `YieldConstraintWitness.sum_conditionalRows_one` — the conditional rows.
* `YieldConstraintWitness.sum_conditionalShares_zero`,
  `YieldConstraintWitness.sum_conditionalShares_one` — the conditional share vector.
* `YieldConstraintWitness.n_constrained_nat` — the production counts `2`, `1`, `1` of the copies
  `(s, a)`, `(T, a)`, `(U, a)`, in `ℕ`.

## Modeling decisions

* **The constrained grammar is the restriction along the transitions**: the product skeleton with
  a fresh start restricted along the transition kept family, on the copies reached from the fresh
  start along kept productive productions; the copies `s_b`, `T_b`, `U_b` of the product skeleton
  are not among its rules (`reachSet_constrained`).
* **Everything is computed from the definitions**: the from-zero solves by exhibiting
  their fixed point, the evaluation probabilities by the iterates of the evaluation operator, the
  expected charges of the law by the affine equation.

## Scope

One hand-built witness; it shows that the constrained grammar at equal shares is not the
conditional law, nothing more.

## Tags

witness, tree automaton, constraint, conditional law, equal shares
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace YieldConstraintWitness

open Skeleton Skeleton.TreeAutomaton

/-- **The witness skeleton**: rules `s = 0`, `T = 1`, `U = 2`; `s → ⟨T⟩ | ⟨U⟩` (productions `0`,
`1`), `T → a | b` (productions `0`, `1`), `U → a`. -/
def yieldGraph : Skeleton (Fin 3) where
  Production R := Fin (![2, 2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ S = 1) ∨ (R = 0 ∧ p.val = 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The yield automaton** of the witness: the state is `a` (`true`) when the yield is `a` and `b`
(`false`) otherwise, and `a` is the only accepting state; the production `T → b` yields `b`, every
other terminal yields `a`, and a production with children is `a` iff all its children are. -/
def yieldAutomaton : yieldGraph.TreeAutomaton Bool where
  step R p c := !(decide (R = 1 ∧ p.val = 1)) && decide (∀ x, c x = true)
  accepting := {true}

/-- The production counts of the witness. -/
theorem n_yieldGraph (R : Fin 3) : yieldGraph.n R = ![2, 2, 1] R := Fintype.card_fin _

/-- The multiplicities of the witness. -/
theorem mult_yieldGraph (R : Fin 3) (p : yieldGraph.Production R) (S : Fin 3) :
    yieldGraph.mult R p S =
      if (R = 0 ∧ (p : Fin (![2, 2, 1] R)).val = 0 ∧ S = 1) ∨
        (R = 0 ∧ (p : Fin (![2, 2, 1] R)).val = 1 ∧ S = 2) then 1 else 0 := rfl

/-- The production `s → ⟨T⟩` of the witness. -/
def pST : yieldGraph.Production 0 := (0 : Fin 2)

/-- The production `s → ⟨U⟩` of the witness. -/
def pSU : yieldGraph.Production 0 := (1 : Fin 2)

/-- The production `T → a` of the witness. -/
def pTa : yieldGraph.Production 1 := (0 : Fin 2)

/-- The production `T → b` of the witness. -/
def pTb : yieldGraph.Production 1 := (1 : Fin 2)

/-- The production `U → a` of the witness. -/
def pUa : yieldGraph.Production 2 := (0 : Fin 1)

/-- A sum over the productions of `s` in the witness. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : yieldGraph.Production 0 → M) :
    ∑ p, f p = f pST + f pSU := Fin.sum_univ_two f

/-- A sum over the productions of `T` in the witness. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : yieldGraph.Production 1 → M) :
    ∑ p, f p = f pTa + f pTb := Fin.sum_univ_two f

/-- A sum over the productions of `U` in the witness. -/
theorem sum_production_two {M : Type*} [AddCommMonoid M] (f : yieldGraph.Production 2 → M) :
    ∑ p, f p = f pUa := Fin.sum_univ_one f

/-- The charged operator of the witness at the rule `s`, at the unit charge and equal shares: `2` at
the vector `(2, 1, 1)`. -/
theorem chargedPhiAtShares_yieldGraph_zero :
    yieldGraph.chargedPhiAtShares yieldGraph.unitCharge yieldGraph.equalShares ![2, 1,
        1] 0 = 2 := by
  simp only [chargedPhiAtShares, prodCharge, n_yieldGraph, sum_production_zero, mult_yieldGraph,
    Fin.sum_univ_three]
  norm_num [pST, pSU, unitCharge, equalShares, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]

/-- The charged operator of the witness at the rule `T`, at the unit charge and equal shares: `1` at
the vector `(2, 1, 1)`. -/
theorem chargedPhiAtShares_yieldGraph_one :
    yieldGraph.chargedPhiAtShares yieldGraph.unitCharge yieldGraph.equalShares ![2, 1,
        1] 1 = 1 := by
  simp only [chargedPhiAtShares, prodCharge, n_yieldGraph, sum_production_one, mult_yieldGraph,
    Fin.sum_univ_three]
  norm_num [pTa, pTb, unitCharge, equalShares, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]

/-- The charged operator of the witness at the rule `U`, at the unit charge and equal shares: `1` at
the vector `(2, 1, 1)`. -/
theorem chargedPhiAtShares_yieldGraph_two :
    yieldGraph.chargedPhiAtShares yieldGraph.unitCharge yieldGraph.equalShares ![2, 1,
        1] 2 = 1 := by
  simp only [chargedPhiAtShares, prodCharge, n_yieldGraph, sum_production_two, mult_yieldGraph,
    Fin.sum_univ_three]
  norm_num [pUa, unitCharge, equalShares, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]

/-- The from-zero solves of the witness at the unit charge and equal shares. -/
theorem chargedLfp_yieldGraph :
    yieldGraph.chargedLfp yieldGraph.unitCharge yieldGraph.equalShares = ![2, 1, 1] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) ⟨fun R => by fin_cases R <;> norm_num, fun R => ?_⟩
  fin_cases R
  · exact chargedPhiAtShares_yieldGraph_zero
  · exact chargedPhiAtShares_yieldGraph_one
  · exact chargedPhiAtShares_yieldGraph_two

/-- The pricing output of the witness at the unit charge and equal shares. -/
theorem chart_yieldGraph (R : Fin 3) (p : yieldGraph.Production R) :
    yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares R p = ![1 / 2, 1 / 2, 1] R := by
  rw [chart_eq, chargedLfp_yieldGraph, pricingOutput_apply]
  simp only [prodCharge, n_yieldGraph, Fin.sum_univ_three, mult_yieldGraph]
  fin_cases R
  · change Fin 2 at p
    fin_cases p <;> norm_num [unitCharge, equalShares, Matrix.cons_val_two]
  · change Fin 2 at p
    fin_cases p <;> norm_num [unitCharge, equalShares, Matrix.cons_val_two]
  · change Fin 1 at p
    fin_cases p
    norm_num [unitCharge, equalShares, Matrix.cons_val_two]

section References

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

/-- A sum over the state tuples of a production with no child occurrence. -/
theorem sum_filter_prod_of_isEmpty {R : V} (p : G.Production R)
    [IsEmpty (Σ S, Fin (G.mult R p S))] (β : V → Q → ℝ) (q : Q) :
    ∑ c ∈ Finset.univ.filter
        (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
      ∏ x : Σ S, Fin (G.mult R p S), β x.1 (c x) =
      if 𝒜.step R p isEmptyElim = q then 1 else 0 := by
  rw [Finset.sum_filter, Fintype.sum_subsingleton _ isEmptyElim]
  simp

/-- A sum over the state tuples of a production with exactly one child occurrence. -/
theorem sum_filter_prod_of_subsingleton {R : V} (p : G.Production R) (x₀ : Σ S, Fin (G.mult R p S))
    (h : ∀ x, x = x₀) (β : V → Q → ℝ) (q : Q) :
    ∑ c ∈ Finset.univ.filter
        (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
      ∏ x : Σ S, Fin (G.mult R p S), β x.1 (c x) =
      ∑ v : Q, if 𝒜.step R p (fun _ => v) = q then β x₀.1 v else 0 := by
  have : Subsingleton (Σ S, Fin (G.mult R p S)) := ⟨fun a b => (h a).trans (h b).symm⟩
  let e : ReplicatingDuplication.ValueTuple G (fun _ => Q) p ≃ Q :=
    { toFun := fun c => c x₀
      invFun := fun v _ => v
      left_inv := fun c => funext fun x => by rw [h x]
      right_inv := fun _ => rfl }
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun c => ?_
  rw [Fintype.prod_subsingleton _ x₀]
  have hc : c = fun _ => c x₀ := funext fun x => by rw [h x]
  simp only [e, Equiv.coe_fn_mk]
  rw [← hc]

variable [Nonempty Q]

/-- A multiplicity-weighted sum over the rules referenced by a replicated production of the
constrained grammar, at a vector read on the copies, is the sum over its child occurrences. Here the
constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem sum_constrainedGrammar_mult_mul_some (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (x : Σ _ : V, Q) (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s)
      none (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨some x, h⟩) (f : Option (Σ _ : V, Q) → ℝ) :
    ∑ S, ((𝒜.constrainedGrammar s hs).mult ⟨some x, h⟩ e S : ℝ) * f S.1 =
      ∑ z : Σ S, Fin (G.mult x.1 e.1.1 S), f (some ⟨z.1, e.1.2 z⟩) := by
  rw [𝒜.sum_constrainedGrammar_mult_mul s hs ⟨some x, h⟩ e f, Fintype.sum_option]
  change ((0 : ℕ) : ℝ) * _ + ∑ w, ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult
    x e.1 w : ℝ) * f (some w) = _
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact TreeAutomaton.sum_replicateGraph_mult_mul x e.1 fun w => f (some w)

/-- A multiplicity-weighted sum over the rule referenced by a fresh start production of the
constrained grammar, at a vector read on the copies, is the value at that copy. Here the constraint
of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem sum_constrainedGrammar_mult_mul_none (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (e : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs))
    (f : Option (Σ _ : V, Q) → ℝ) :
    ∑ S, ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) e S : ℝ) * f S.1 =
      f (some ⟨s, e.1⟩) := by
  rw [𝒜.sum_constrainedGrammar_mult_mul s hs _ e f,
    Finset.sum_eq_single (some ⟨s, e.1⟩)]
  · have h1 : (productStart G Q s).mult none (e.1 : Q) (some ⟨s, e.1⟩) = 1 := by
      exact (Skeleton.addStart_mult_none _ _ _ _).trans (if_pos rfl)
    change ((productStart G Q s).mult none (e.1 : Q) (some ⟨s, e.1⟩) : ℝ) * _ = _
    rw [h1, Nat.cast_one, one_mul]
  · intro y _ hne
    have h0 : (productStart G Q s).mult none (e.1 : Q) y = 0 := by
      exact (Skeleton.addStart_mult_none _ _ _ _).trans (if_neg hne)
    change ((productStart G Q s).mult none (e.1 : Q) y : ℝ) * _ = 0
    rw [h0, Nat.cast_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end References

/-- The productions of `T` and `U` have no child occurrence in the witness. -/
theorem isEmpty_ref {R : Fin 3} (hR : R ≠ 0) (p : yieldGraph.Production R) :
    IsEmpty (Σ S, Fin (yieldGraph.mult R p S)) :=
  ⟨fun x => by
    have h : yieldGraph.mult R p x.1 = 0 := by rw [mult_yieldGraph]; simp [hR]
    exact (h ▸ x.2).elim0⟩

/-- The one child occurrence of the production `s → ⟨T⟩` of the witness. -/
def refT : Σ S, Fin (yieldGraph.mult 0 pST S) := ⟨1, ⟨0, by decide⟩⟩

/-- The one child occurrence of the production `s → ⟨U⟩` of the witness. -/
def refU : Σ S, Fin (yieldGraph.mult 0 pSU S) := ⟨2, ⟨0, by decide⟩⟩

/-- The production `s → ⟨T⟩` of the witness has exactly one child occurrence. -/
theorem eq_refT (x : Σ S, Fin (yieldGraph.mult 0 pST S)) : x = refT := by
  obtain ⟨S, i⟩ := x
  fin_cases S
  · exact (i : Fin 0).elim0
  · have hlt : (i : ℕ) < 1 := i.2
    have : i = ⟨0, by decide⟩ := Fin.ext (by simp only; omega)
    subst this; rfl
  · exact (i : Fin 0).elim0

/-- The production `s → ⟨U⟩` of the witness has exactly one child occurrence. -/
theorem eq_refU (x : Σ S, Fin (yieldGraph.mult 0 pSU S)) : x = refU := by
  obtain ⟨S, i⟩ := x
  fin_cases S
  · exact (i : Fin 0).elim0
  · exact (i : Fin 0).elim0
  · have hlt : (i : ℕ) < 1 := i.2
    have : i = ⟨0, by decide⟩ := Fin.ext (by simp only; omega)
    subst this; rfl

/-- The transition at a production with no child occurrence. -/
theorem step_of_isEmpty {R : Fin 3} (p : yieldGraph.Production R)
    [IsEmpty (Σ S, Fin (yieldGraph.mult R p S))]
    (c : ReplicatingDuplication.ValueTuple yieldGraph (fun _ => Bool) p) :
    yieldAutomaton.step R p c = !(decide (R = 1 ∧ (p : Fin (![2, 2, 1] R)).val = 1)) := by
  change (!(decide (R = 1 ∧ (p : Fin (![2, 2, 1] R)).val = 1)) && decide (∀ x, c x = true)) = _
  rw [decide_eq_true fun x => isEmptyElim x, Bool.and_true]

/-- The transitions of `s` read the state of the child, for the yield automaton of the witness. -/
theorem step_zero (p : yieldGraph.Production 0) (v : Bool) :
    yieldAutomaton.step 0 p (fun _ => v) = v := by
  change Fin 2 at p
  fin_cases p <;> cases v <;> decide

/-- **The evaluation operator of the witness** at `s`. -/
theorem evalOp_yield_zero (P : yieldGraph.ProdFun) (β : Fin 3 → Bool → ℝ) (q : Bool) :
    yieldAutomaton.evalOp P β 0 q = P 0 pST * β 1 q + P 0 pSU * β 2 q := by
  unfold TreeAutomaton.evalOp
  rw [sum_production_zero, sum_filter_prod_of_subsingleton _ _ refT eq_refT,
    sum_filter_prod_of_subsingleton _ _ refU eq_refU, Fintype.sum_bool, Fintype.sum_bool]
  simp only [step_zero]
  cases q <;> simp [refT, refU]

/-- **The evaluation operator of the witness** at `T`. -/
theorem evalOp_yield_one (P : yieldGraph.ProdFun) (β : Fin 3 → Bool → ℝ) (q : Bool) :
    yieldAutomaton.evalOp P β 1 q =
      P 1 pTa * (if q = true then 1 else 0) + P 1 pTb * (if q = false then 1 else 0) := by
  unfold TreeAutomaton.evalOp
  rw [sum_production_one]
  have h0 := isEmpty_ref (R := 1) (by decide) pTa
  have h1 := isEmpty_ref (R := 1) (by decide) pTb
  rw [sum_filter_prod_of_isEmpty _ pTa, sum_filter_prod_of_isEmpty _ pTb]
  have ha : yieldAutomaton.step 1 pTa isEmptyElim = true := by
    rw [step_of_isEmpty]; decide
  have hb : yieldAutomaton.step 1 pTb isEmptyElim = false := by
    rw [step_of_isEmpty]; decide
  rw [ha, hb]
  cases q <;> simp

/-- **The evaluation operator of the witness** at `U`. -/
theorem evalOp_yield_two (P : yieldGraph.ProdFun) (β : Fin 3 → Bool → ℝ) (q : Bool) :
    yieldAutomaton.evalOp P β 2 q = P 2 pUa * (if q = true then 1 else 0) := by
  unfold TreeAutomaton.evalOp
  rw [sum_production_two]
  have h0 := isEmpty_ref (R := 2) (by decide) pUa
  rw [sum_filter_prod_of_isEmpty _ pUa]
  have ha : yieldAutomaton.step 2 pUa isEmptyElim = true := by
    rw [step_of_isEmpty]; decide
  rw [ha]
  cases q <;> simp

/-- **The evaluation probabilities of the witness** at the unit charge and equal shares:
`β(s, a) = 3/4`, `β(s, b) = 1/4`, `β(T, ·) = 1/2`, `β(U, a) = 1`, `β(U, b) = 0`. -/
noncomputable def yieldBeta : Fin 3 → Bool → ℝ :=
  ![fun q => if q then 3 / 4 else 1 / 4, fun _ => 1 / 2, fun q => if q then 1 else 0]

/-- The evaluation operator of the witness at its pricing output at the unit charge and equal
shares. -/
theorem evalOp_chart_yield (β : Fin 3 → Bool → ℝ) :
    yieldAutomaton.evalOp (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) β =
      ![fun q => 1 / 2 * β 1 q + 1 / 2 * β 2 q, fun _ => 1 / 2,
        fun q => if q then 1 else 0] := by
  have h0 : ∀ q, yieldAutomaton.evalOp (yieldGraph.chart yieldGraph.unitCharge
      yieldGraph.equalShares) β 0 q = 1 / 2 * β 1 q + 1 / 2 * β 2 q := fun q => by
    rw [evalOp_yield_zero, chart_yieldGraph, chart_yieldGraph]
    simp
  have h1 : ∀ q, yieldAutomaton.evalOp (yieldGraph.chart yieldGraph.unitCharge
      yieldGraph.equalShares) β 1 q = 1 / 2 := fun q => by
    rw [evalOp_yield_one, chart_yieldGraph, chart_yieldGraph]
    cases q <;> norm_num
  have h2 : ∀ q, yieldAutomaton.evalOp (yieldGraph.chart yieldGraph.unitCharge
      yieldGraph.equalShares) β 2 q = if q then 1 else 0 := fun q => by
    rw [evalOp_yield_two, chart_yieldGraph]
    cases q <;> norm_num [Matrix.cons_val_two]
  funext R q
  fin_cases R
  · exact h0 q
  · exact h1 q
  · exact h2 q

/-- **The evaluation probabilities of the witness** at the unit charge and equal shares are the
values `yieldBeta`. -/
theorem evalProb_chart_yield :
    yieldAutomaton.evalProb (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) =
      yieldBeta := by
  set P := yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares with hP
  have hfix : yieldAutomaton.evalOp P yieldBeta = yieldBeta := by
    rw [hP, evalOp_chart_yield]
    funext R q
    fin_cases R <;> cases q <;>
      norm_num [yieldBeta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have h2 : (yieldAutomaton.evalOp P)^[2] 0 = yieldBeta := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [hP, evalOp_chart_yield, evalOp_chart_yield]
    funext R q
    fin_cases R <;> cases q <;>
      norm_num [yieldBeta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hβ0 : ∀ R q, 0 ≤ yieldBeta R q := by
    intro R q; fin_cases R <;> cases q <;> norm_num [yieldBeta]
  have hP0 : ∀ R p, 0 ≤ P R p := by
    intro R p; rw [hP, chart_yieldGraph]; fin_cases R <;> norm_num
  have hle : ∀ k, (∀ R q, 0 ≤ ((yieldAutomaton.evalOp P)^[k] 0) R q) ∧
      ∀ R q, ((yieldAutomaton.evalOp P)^[k] 0) R q ≤ yieldBeta R q := by
    intro k
    induction k with
    | zero => exact ⟨fun _ _ => le_rfl, hβ0⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun R q => le_trans ?_ (yieldAutomaton.evalOp_mono hP0 (fun _ _ => le_rfl) ih.1 R q),
        fun R q => ?_⟩
      · unfold TreeAutomaton.evalOp
        exact Finset.sum_nonneg fun p _ => mul_nonneg (hP0 _ _) (Finset.sum_nonneg fun c _ =>
          Finset.prod_nonneg fun x _ => le_rfl)
      · rw [← hfix]
        exact yieldAutomaton.evalOp_mono hP0 ih.1 ih.2 R q
  funext R q
  rw [TreeAutomaton.evalProb_apply]
  refine le_antisymm (ciSup_le fun k => (hle k).2 R q) ?_
  refine le_ciSup_of_le ⟨yieldBeta R q, ?_⟩ 2 (by rw [h2])
  rintro _ ⟨k, rfl⟩
  exact (hle k).2 R q

/-! ### The replicated productions of the witness -/

/-- The replicated production of the copy `⟨s, q⟩` of the witness over a production `p` of `s`, its
child carrying the state `q`. -/
def eS (p : yieldGraph.Production 0) (q : Bool) :
    (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨0, q⟩ :=
  ⟨p, fun _ => q⟩

/-- The replicated production `eS p q` of the witness is a transition into `q`. -/
theorem eS_mem (p : yieldGraph.Production 0) (q : Bool) :
    eS p q ∈ yieldAutomaton.transitionMask ⟨0, q⟩ :=
  (yieldAutomaton.mem_transitionMask 0 q p _).2 (step_zero p q)

/-- The state tuple of a production of `T` or `U` in the witness, which has no child occurrence. -/
def emptyTuple {R : Fin 3} (hR : R ≠ 0) (p : yieldGraph.Production R) :
    ReplicatingDuplication.ValueTuple yieldGraph (fun _ => Bool) p :=
  fun x => ((isEmpty_ref hR p).false x).elim

/-- The replicated production `T → a` of the copy `⟨T, a⟩` of the witness. -/
def eTa : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨1, true⟩ :=
  ⟨pTa, emptyTuple (by decide) pTa⟩

/-- The replicated production `eTa` of the witness is a transition into `a`. -/
theorem eTa_mem : eTa ∈ yieldAutomaton.transitionMask ⟨1, true⟩ :=
  (yieldAutomaton.mem_transitionMask 1 true pTa _).2 (by
    have := isEmpty_ref (R := 1) (by decide) pTa
    rw [step_of_isEmpty]; decide)

/-- The replicated production `T → b` of the copy `⟨T, b⟩` of the witness. -/
def eTb : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨1, false⟩ :=
  ⟨pTb, emptyTuple (by decide) pTb⟩

/-- The replicated production `eTb` of the witness is a transition into `b`. -/
theorem eTb_mem : eTb ∈ yieldAutomaton.transitionMask ⟨1, false⟩ :=
  (yieldAutomaton.mem_transitionMask 1 false pTb _).2 (by
    have := isEmpty_ref (R := 1) (by decide) pTb
    rw [step_of_isEmpty]; decide)

/-- The replicated production `U → a` of the copy `⟨U, a⟩` of the witness. -/
def eUa : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨2, true⟩ :=
  ⟨pUa, emptyTuple (by decide) pUa⟩

/-- The replicated production `eUa` of the witness is a transition into `a`. -/
theorem eUa_mem : eUa ∈ yieldAutomaton.transitionMask ⟨2, true⟩ :=
  (yieldAutomaton.mem_transitionMask 2 true pUa _).2 (by
    have := isEmpty_ref (R := 2) (by decide) pUa
    rw [step_of_isEmpty]; decide)

/-- Every production of `s` in the witness has exactly one child occurrence. -/
theorem exists_ref_zero (p : yieldGraph.Production 0) :
    ∃ x₀ : Σ S, Fin (yieldGraph.mult 0 p S), ∀ x, x = x₀ := by
  change Fin 2 at p
  fin_cases p
  · exact ⟨refT, eq_refT⟩
  · exact ⟨refU, eq_refU⟩

/-- In the witness, every transition of a copy `⟨s, q⟩` is `eS p q`, `p` its production of `s`. -/
theorem eq_eS {q : Bool}
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨0, q⟩)
    (he : e ∈ yieldAutomaton.transitionMask ⟨0, q⟩) : e = eS e.1 q := by
  obtain ⟨p, c⟩ := e
  have hstep : yieldAutomaton.step 0 p c = q := (yieldAutomaton.mem_transitionMask 0 q p c).1 he
  have hc : ∀ x, c x = q := by
    obtain ⟨x₀, hx⟩ := exists_ref_zero p
    intro x
    have hcx : c = fun _ => c x₀ := funext fun y => by rw [hx y]
    rw [hcx, step_zero] at hstep
    rw [hx x, hstep]
  change (⟨p, c⟩ : Σ p : yieldGraph.Production 0, _) = ⟨p, fun _ => q⟩
  rw [show c = fun _ => q from funext hc]

/-- The only transition of `⟨T, a⟩` in the witness is `eTa`. -/
theorem eq_eTa
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨1, true⟩)
    (he : e ∈ yieldAutomaton.transitionMask ⟨1, true⟩) : e = eTa := by
  obtain ⟨p, c⟩ := e
  have hstep : yieldAutomaton.step 1 p c = true :=
    (yieldAutomaton.mem_transitionMask 1 true p c).1 he
  have := isEmpty_ref (R := 1) (by decide) p
  rw [step_of_isEmpty] at hstep
  have hp : p = pTa := by
    change Fin 2 at p
    fin_cases p
    · rfl
    · exact absurd hstep (by decide)
  subst hp
  change (⟨pTa, c⟩ : Σ p : yieldGraph.Production 1, _) = ⟨pTa, emptyTuple (by decide) pTa⟩
  rw [show c = emptyTuple (by decide) pTa from funext fun x => isEmptyElim x]

/-- The only transition of `⟨T, b⟩` in the witness is `eTb`. -/
theorem eq_eTb
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨1, false⟩)
    (he : e ∈ yieldAutomaton.transitionMask ⟨1, false⟩) : e = eTb := by
  obtain ⟨p, c⟩ := e
  have hstep : yieldAutomaton.step 1 p c = false :=
    (yieldAutomaton.mem_transitionMask 1 false p c).1 he
  have := isEmpty_ref (R := 1) (by decide) p
  rw [step_of_isEmpty] at hstep
  have hp : p = pTb := by
    change Fin 2 at p
    fin_cases p
    · exact absurd hstep (by decide)
    · rfl
  subst hp
  change (⟨pTb, c⟩ : Σ p : yieldGraph.Production 1, _) = ⟨pTb, emptyTuple (by decide) pTb⟩
  rw [show c = emptyTuple (by decide) pTb from funext fun x => isEmptyElim x]

/-- The only replicated production of `⟨U, a⟩` in the witness is `eUa`. -/
theorem eq_eUa
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨2, true⟩) :
    e = eUa := by
  obtain ⟨p, c⟩ := e
  have := isEmpty_ref (R := 2) (by decide) p
  have hp : p = pUa := by
    change Fin 1 at p
    fin_cases p
    rfl
  subst hp
  change (⟨pUa, c⟩ : Σ p : yieldGraph.Production 2, _) = ⟨pUa, emptyTuple (by decide) pUa⟩
  rw [show c = emptyTuple (by decide) pUa from funext fun x => isEmptyElim x]

/-! ### Mask-productive copies and kept productions -/

/-- The copy referenced by a replicated production of the witness is the copy of its child
occurrence. -/
theorem exists_of_stateGraph_mult_ne_zero {x y : Σ _ : Fin 3, Bool}
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production x)
    (h : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult x e y ≠ 0) :
    ∃ z : Σ S, Fin (yieldGraph.mult x.1 e.1 S), y = ⟨z.1, e.2 z⟩ := by
  obtain ⟨z, hz⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 e (y := some y) h
  exact ⟨z, Option.some_injective _ hz⟩

/-- The copy `⟨T, a⟩` of the witness derives within the transitions. -/
theorem isMaskProductive_T_true :
    (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
      (some ⟨1, true⟩) :=
  .step (p := eTa) eTa_mem fun y hy => by
    obtain ⟨z, -⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 eTa hy
    exact ((isEmpty_ref (R := 1) (by decide) pTa).false z).elim

/-- The copy `⟨T, b⟩` of the witness derives within the transitions. -/
theorem isMaskProductive_T_false :
    (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
      (some ⟨1, false⟩) :=
  .step (p := eTb) eTb_mem fun y hy => by
    obtain ⟨z, -⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 eTb hy
    exact ((isEmpty_ref (R := 1) (by decide) pTb).false z).elim

/-- The copy `⟨U, a⟩` of the witness derives within the transitions. -/
theorem isMaskProductive_U_true :
    (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
      (some ⟨2, true⟩) :=
  .step (p := eUa) eUa_mem fun y hy => by
    obtain ⟨z, -⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 eUa hy
    exact ((isEmpty_ref (R := 2) (by decide) pUa).false z).elim

/-- The copy `⟨U, b⟩` of the witness does not derive within the transitions: none of its replicated
productions is a transition. -/
theorem not_isMaskProductive_U_false :
    ¬ (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
      (some ⟨2, false⟩) := by
  intro h
  cases h with
  | step e he _ =>
    have hstep : yieldAutomaton.step 2 e.1 e.2 = false :=
      (yieldAutomaton.mem_transitionMask 2 false e.1 e.2).1 he
    have := isEmpty_ref (R := 2) (by decide) e.1
    rw [step_of_isEmpty] at hstep
    simp at hstep

/-- The child copy of `eS pST  q` in the witness is `⟨T, q⟩`. -/
theorem child_eS_T {q : Bool} {y : Σ _ : Fin 3, Bool}
    (hy : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult ⟨0, q⟩ (eS pST q) y
      ≠ 0) : y = ⟨1, q⟩ := by
  obtain ⟨z, rfl⟩ := exists_of_stateGraph_mult_ne_zero (eS pST q) hy
  rw [eq_refT z]
  rfl

/-- The child copy of `eS pSU  q` in the witness is `⟨U, q⟩`. -/
theorem child_eS_U {q : Bool} {y : Σ _ : Fin 3, Bool}
    (hy : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult ⟨0, q⟩ (eS pSU q) y
      ≠ 0) : y = ⟨2, q⟩ := by
  obtain ⟨z, rfl⟩ := exists_of_stateGraph_mult_ne_zero (eS pSU q) hy
  rw [eq_refU z]
  rfl

/-- The copy `⟨s, a⟩` of the witness derives within the transitions. -/
theorem isMaskProductive_S_true :
    (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
      (some ⟨0, true⟩) :=
  .step (p := eS pSU true) (eS_mem pSU true) fun y hy => by
    obtain ⟨z, rfl⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 (eS pSU true) hy
    rw [eq_refU z]
    exact isMaskProductive_U_true

/-- A transition at a copy of the witness is a kept productive production of the product skeleton
when every copy it references derives within the transitions. -/
theorem mem_keptProductiveMask_of {x : Σ _ : Fin 3, Bool}
    (e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production x)
    (he : e ∈ yieldAutomaton.transitionMask x)
    (h : ∀ y, (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult x e y ≠ 0 →
      (productStart yieldGraph Bool 0).IsMaskProductive (yieldAutomaton.constraintKept 0)
        (some y)) :
    (e : (productStart yieldGraph Bool 0).Production (some x)) ∈
      (productStart yieldGraph Bool 0).keptProductiveMask (yieldAutomaton.constraintKept 0)
        (some x) := by
  refine ((productStart yieldGraph Bool 0).mem_keptProductiveMask _).2 ⟨he, fun S hS => ?_⟩
  cases S with
  | none => exact absurd rfl hS
  | some y => exact h y hS

/-- The start production of the product skeleton of the witness is a kept productive production. -/
theorem mem_keptProductiveMask_none (e : {q // q ∈ yieldAutomaton.accepting}) :
    (e.1 : (productStart yieldGraph Bool 0).Production none) ∈
      (productStart yieldGraph Bool 0).keptProductiveMask
        (yieldAutomaton.constraintKept 0) none := by
  refine ((productStart yieldGraph Bool 0).mem_keptProductiveMask _).2
    ⟨e.2, fun S hS => ?_⟩
  have hq : e.1 = true := Finset.mem_singleton.1 e.2
  have hS' : S = some ⟨0, e.1⟩ := by
    by_contra hne
    exact hS (by
      change (if S = some (TreeAutomaton.stateTarget 0 e.1) then 1 else 0) = 0
      exact if_neg hne)
  rw [hS', hq]
  exact isMaskProductive_S_true

/-- **The constraint of the witness is not refused**: the fresh start of the product skeleton
derives within the transitions. -/
theorem not_isConstrainRefused_zero : ¬ yieldAutomaton.IsConstrainRefused 0 :=
  (yieldAutomaton.not_isConstrainRefused_iff 0).2
    (.step (p := (true : (productStart yieldGraph Bool 0).Production none))
      (Finset.mem_singleton_self _)
      (((productStart yieldGraph Bool 0).mem_keptProductiveMask _).1
        (mem_keptProductiveMask_none ⟨true, Finset.mem_singleton_self _⟩)).2)

/-- `s_b → ⟨U_b⟩` is not a kept productive production of the product skeleton of the witness. -/
theorem eS_pSU_false_not_mem :
    (eS pSU false : (productStart yieldGraph Bool 0).Production (some ⟨0, false⟩)) ∉
      (productStart yieldGraph Bool 0).keptProductiveMask (yieldAutomaton.constraintKept 0)
        (some ⟨0, false⟩) := by
  intro h
  have h' := ((productStart yieldGraph Bool 0).mem_keptProductiveMask _).1 h
  have hm := TreeAutomaton.productStart_mult_ne_zero 0 (x := ⟨0, false⟩) (eS pSU false) refU
  exact not_isMaskProductive_U_false (h'.2 _ hm)

/-- Both replicated productions of `s_a` are kept productive productions of the product skeleton of
the witness. -/
theorem eS_true_mem (p : yieldGraph.Production 0) :
    (eS p true : (productStart yieldGraph Bool 0).Production (some ⟨0, true⟩)) ∈
      (productStart yieldGraph Bool 0).keptProductiveMask (yieldAutomaton.constraintKept 0)
        (some ⟨0, true⟩) := by
  change Fin 2 at p
  fin_cases p
  · exact mem_keptProductiveMask_of _ (eS_mem _ _) fun y hy => by
      rw [child_eS_T hy]; exact isMaskProductive_T_true
  · exact mem_keptProductiveMask_of _ (eS_mem _ _) fun y hy => by
      rw [child_eS_U hy]; exact isMaskProductive_U_true

/-- A transition of the copy `s_a` of the witness references `T_a` or `U_a`. -/
theorem child_of_S_true
    {e : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).Production ⟨0, true⟩}
    (he : e ∈ yieldAutomaton.transitionMask ⟨0, true⟩) {y : Σ _ : Fin 3, Bool}
    (hy : (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult ⟨0, true⟩ e y ≠ 0) :
    y = ⟨1, true⟩ ∨ y = ⟨2, true⟩ := by
  rw [eq_eS e he] at hy
  generalize e.1 = p at hy
  change Fin 2 at p
  fin_cases p
  · exact Or.inl (child_eS_T hy)
  · exact Or.inr (child_eS_U hy)

/-- A kept productive production at a copy of the witness is a transition. -/
private theorem mem_transitionMask_of_mem {x : Σ _ : Fin 3, Bool}
    {e : (productStart yieldGraph Bool 0).Production (some x)}
    (he : e ∈ (productStart yieldGraph Bool 0).keptProductiveMask (yieldAutomaton.constraintKept 0)
      (some x)) : e ∈ yieldAutomaton.transitionMask x :=
  (((productStart yieldGraph Bool 0).mem_keptProductiveMask _).1 he).1

/-! ### The rules of the constrained grammar -/

/-- **The rules of the constrained grammar of the witness**: the fresh start, `s_a`, `T_a`, `U_a`.
-/
theorem reachSet_constrained :
    (productStart yieldGraph Bool 0).keptReachSet (yieldAutomaton.constraintKept 0) none
        (yieldAutomaton.isMaskProductive_of_not_isConstrainRefused not_isConstrainRefused_zero) =
      {none, some ⟨0, true⟩, some ⟨1, true⟩, some ⟨2, true⟩} := by
  ext y
  rw [(productStart yieldGraph Bool 0).mem_keptReachSet (yieldAutomaton.constraintKept 0)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @step T S _ q hq hm ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · have hq' : q = true := Finset.mem_singleton.1
          (((productStart yieldGraph Bool 0).mem_keptProductiveMask _).1 hq).1
        have hS : S = some ⟨0, q⟩ := by
          by_contra hne
          exact hm ((Skeleton.addStart_mult_none _ _ _ _).trans (if_neg hne))
        rw [hS, hq']
        exact Or.inr (Or.inl rfl)
      · cases S with
        | none => exact absurd rfl hm
        | some y =>
          rcases child_of_S_true (mem_transitionMask_of_mem hq) hm with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      · cases S with
        | none => exact absurd rfl hm
        | some y =>
          obtain ⟨z, -⟩ := exists_of_stateGraph_mult_ne_zero (x := ⟨1, true⟩) (y := y) q hm
          exact ((isEmpty_ref (R := 1) (by decide) _).false z).elim
      · cases S with
        | none => exact absurd rfl hm
        | some y =>
          obtain ⟨z, -⟩ := exists_of_stateGraph_mult_ne_zero (x := ⟨2, true⟩) (y := y) q hm
          exact ((isEmpty_ref (R := 2) (by decide) _).false z).elim
  · have h0 : CountFlow.UsedReaches (productStart yieldGraph Bool 0)
        (fun T q => q ∈ (productStart yieldGraph Bool 0).keptProductiveMask
          (yieldAutomaton.constraintKept 0) T) none (some ⟨0, true⟩) :=
      CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
        (true : (productStart yieldGraph Bool 0).Production none)
        (mem_keptProductiveMask_none ⟨true, Finset.mem_singleton_self _⟩) (by
          change (if some (⟨0, true⟩ : Σ _ : Fin 3, Bool) =
            some (TreeAutomaton.stateTarget 0 true) then 1
              else 0) ≠ 0
          split_ifs with h
          · exact one_ne_zero
          · exact absurd rfl h)
    rintro (rfl | rfl | rfl | rfl)
    · exact CountFlow.UsedReaches.refl
    · exact h0
    · exact CountFlow.UsedReaches.step h0 (eS pST true) (eS_true_mem pST)
        (TreeAutomaton.productStart_mult_ne_zero 0 (eS pST true) refT)
    · exact CountFlow.UsedReaches.step h0 (eS pSU true) (eS_true_mem pSU)
        (TreeAutomaton.productStart_mult_ne_zero 0 (eS pSU true) refU)

/-- **The rules of the constrained grammar of the witness**: the copies reached from the fresh start
along kept productive productions. -/
abbrev YieldRule : Type := yieldAutomaton.ConstrainedRule 0 not_isConstrainRefused_zero

/-- The copy `s_a` as a rule of the constrained grammar of the witness. -/
abbrev ruleSa : YieldRule := ⟨some ⟨0, true⟩, by rw [reachSet_constrained]; simp⟩

/-- The copy `T_a` as a rule of the constrained grammar of the witness. -/
abbrev ruleTa : YieldRule := ⟨some ⟨1, true⟩, by rw [reachSet_constrained]; simp⟩

/-- The copy `U_a` as a rule of the constrained grammar of the witness. -/
abbrev ruleUa : YieldRule := ⟨some ⟨2, true⟩, by rw [reachSet_constrained]; simp⟩

/-- A statement about every rule of the constrained grammar of the witness, from its four rules one
by one. -/
theorem forall_rule {P : YieldRule → Prop}
    (h : P (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) ∧ P ruleSa ∧ P ruleTa ∧
      P ruleUa) : ∀ y, P y := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rintro ⟨y, hy⟩
  have hy' := hy
  rw [reachSet_constrained] at hy'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
  rcases hy' with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### The kept productions -/

/-- The kept production `s_a → ⟨T_a⟩` of the constrained grammar of the witness. -/
def kST : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa :=
  ⟨eS pST true, eS_true_mem pST⟩

/-- The kept production `s_a → ⟨U_a⟩` of the constrained grammar of the witness. -/
def kSU : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa :=
  ⟨eS pSU true, eS_true_mem pSU⟩

/-- The kept production `T_a → a` of the constrained grammar of the witness. -/
def kTa : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleTa :=
  ⟨eTa, mem_keptProductiveMask_of _ eTa_mem fun y hy => by
    obtain ⟨z, -⟩ := exists_of_stateGraph_mult_ne_zero eTa hy
    exact ((isEmpty_ref (R := 1) (by decide) pTa).false z).elim⟩

/-- The kept production `U_a → a` of the constrained grammar of the witness. -/
def kUa : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleUa :=
  ⟨eUa, mem_keptProductiveMask_of _ eUa_mem fun y hy => by
    obtain ⟨z, -⟩ := exists_of_stateGraph_mult_ne_zero eUa hy
    exact ((isEmpty_ref (R := 2) (by decide) pUa).false z).elim⟩

/-- The kept start production of the constrained grammar of the witness. -/
def kStart : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production
    (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) :=
  ⟨true, mem_keptProductiveMask_none ⟨true, Finset.mem_singleton_self _⟩⟩

/-- A sum over the productions of `s_a` in the constrained grammar of the witness. -/
theorem sum_S_true {M : Type*} [AddCommMonoid M]
    (f : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa → M) :
    ∑ e, f e = f kST + f kSU := by
  let E : yieldGraph.Production 0 ≃
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa :=
    { toFun := fun p => ⟨eS p true, eS_true_mem p⟩
      invFun := fun e => e.1.1
      left_inv := fun _ => rfl
      right_inv := fun e => Subtype.ext (eq_eS e.1 (mem_transitionMask_of_mem e.2)).symm }
  rw [← Fintype.sum_equiv E (fun p => f (E p)) f fun _ => rfl, sum_production_zero]
  rfl

/-- A sum over the productions of `T_a` in the constrained grammar of the witness. -/
theorem sum_T_true {M : Type*} [AddCommMonoid M]
    (f : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleTa → M) :
    ∑ e, f e = f kTa := by
  have : Subsingleton
      ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleTa) :=
    ⟨fun a b => Subtype.ext ((eq_eTa a.1 (mem_transitionMask_of_mem a.2)).trans
      (eq_eTa b.1 (mem_transitionMask_of_mem b.2)).symm)⟩
  exact Fintype.sum_subsingleton _ kTa

/-- A sum over the productions of `U_a` in the constrained grammar. -/
theorem sum_U_true {M : Type*} [AddCommMonoid M]
    (f : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleUa → M) :
    ∑ e, f e = f kUa := by
  have : Subsingleton
      ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleUa) :=
    ⟨fun a b => Subtype.ext ((eq_eUa a.1).trans (eq_eUa b.1).symm)⟩
  exact Fintype.sum_subsingleton _ kUa

/-- A sum over the start productions of the constrained grammar of the witness. -/
theorem sum_start {M : Type*} [AddCommMonoid M]
    (f : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production
      (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) → M) :
    ∑ e, f e = f kStart := by
  have : Subsingleton ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production
      (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero)) :=
    ⟨fun a b => Subtype.ext
      ((Finset.mem_singleton.1 ((mem_keptProductiveMask _ _).1 a.2).1).trans
        (Finset.mem_singleton.1 ((mem_keptProductiveMask _ _).1 b.2).1).symm)⟩
  exact Fintype.sum_subsingleton _ kStart

/-! ### Referenced rules of the kept productions -/

/-- A sum over the child occurrence of `s → ⟨T⟩` in the witness. -/
theorem sum_refT {M : Type*} [AddCommMonoid M]
    (f : (Σ S, Fin (yieldGraph.mult 0 pST S)) → M) : ∑ z, f z = f refT :=
  Fintype.sum_eq_single refT fun x hx => absurd (eq_refT x) hx

/-- A sum over the child occurrence of `s → ⟨U⟩` in the witness. -/
theorem sum_refU {M : Type*} [AddCommMonoid M]
    (f : (Σ S, Fin (yieldGraph.mult 0 pSU S)) → M) : ∑ z, f z = f refU :=
  Fintype.sum_eq_single refU fun x hx => absurd (eq_refU x) hx

/-- A product over the child occurrence of `s → ⟨T⟩` in the witness. -/
theorem prod_refT (f : (Σ S, Fin (yieldGraph.mult 0 pST S)) → ℝ) : ∏ z, f z = f refT :=
  Fintype.prod_eq_single refT fun x hx => absurd (eq_refT x) hx

/-- A product over the child occurrence of `s → ⟨U⟩` in the witness. -/
theorem prod_refU (f : (Σ S, Fin (yieldGraph.mult 0 pSU S)) → ℝ) : ∏ z, f z = f refU :=
  Fintype.prod_eq_single refU fun x hx => absurd (eq_refU x) hx

open Classical in
/-- A vector on the rules of the constrained grammar of the witness read on all copies, `0` off the
grammar. -/
private noncomputable def onCopies (f : YieldRule → ℝ) : Option (Σ _ : Fin 3, Bool) → ℝ :=
  fun y => if hy : y ∈ (productStart yieldGraph Bool 0).keptReachSet
    (yieldAutomaton.constraintKept 0) none
    (yieldAutomaton.isMaskProductive_of_not_isConstrainRefused not_isConstrainRefused_zero)
    then f ⟨y, hy⟩ else 0

private theorem onCopies_val (f : YieldRule → ℝ) (S : YieldRule) : onCopies f S.1 = f S :=
  dif_pos S.2

private theorem sum_mult_mul_onCopies (R : YieldRule)
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production R)
    (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult R e S : ℝ) * f S =
      ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult R e S : ℝ) *
        onCopies f S.1 :=
  Finset.sum_congr rfl fun S _ => by rw [onCopies_val]

/-- In the constrained grammar of the witness, `s_a → ⟨T_a⟩` references `T_a` once and nothing else.
-/
theorem msum_kST (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ruleSa kST S : ℝ) *
      f S = f ruleTa := by
  rw [sum_mult_mul_onCopies]
  exact (sum_constrainedGrammar_mult_mul_some yieldAutomaton 0 not_isConstrainRefused_zero
    ⟨0, true⟩ ruleSa.2 kST (onCopies f)).trans ((sum_refT _).trans (onCopies_val f ruleTa))

/-- In the constrained grammar of the witness, `s_a → ⟨U_a⟩` references `U_a` once and nothing else.
-/
theorem msum_kSU (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ruleSa kSU S : ℝ) *
      f S = f ruleUa := by
  rw [sum_mult_mul_onCopies]
  exact (sum_constrainedGrammar_mult_mul_some yieldAutomaton 0 not_isConstrainRefused_zero
    ⟨0, true⟩ ruleSa.2 kSU (onCopies f)).trans ((sum_refU _).trans (onCopies_val f ruleUa))

/-- In the constrained grammar of the witness, a production of a copy of `T` or `U` references
nothing. -/
theorem msum_childless {x : Σ _ : Fin 3, Bool} (hx : x.1 ≠ 0)
    (h : some x ∈ (productStart yieldGraph Bool 0).keptReachSet (yieldAutomaton.constraintKept 0)
      none (yieldAutomaton.isMaskProductive_of_not_isConstrainRefused not_isConstrainRefused_zero))
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ⟨some x, h⟩)
    (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ⟨some x, h⟩ e S :
      ℝ) * f S = 0 := by
  rw [sum_mult_mul_onCopies]
  refine (sum_constrainedGrammar_mult_mul_some yieldAutomaton 0 not_isConstrainRefused_zero x h e
    (onCopies f)).trans ?_
  exact Fintype.sum_eq_zero _ fun z =>
    ((isEmpty_ref hx e.1.1).false z).elim

/-- In the constrained grammar of the witness, `T_a → a` references nothing. -/
theorem msum_kTa (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ruleTa kTa S : ℝ) *
      f S = 0 :=
  msum_childless (x := ⟨1, true⟩) (by decide) ruleTa.2 kTa f

/-- In the constrained grammar of the witness, `U_a → a` references nothing. -/
theorem msum_kUa (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ruleUa kUa S : ℝ) *
      f S = 0 :=
  msum_childless (x := ⟨2, true⟩) (by decide) ruleUa.2 kUa f

/-- The start production of the constrained grammar of the witness references `s_a` once and nothing
else. -/
theorem msum_kStart (f : YieldRule → ℝ) :
    ∑ S, ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult
      (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) kStart S : ℝ) * f S =
      f ruleSa := by
  rw [sum_mult_mul_onCopies]
  exact (sum_constrainedGrammar_mult_mul_none yieldAutomaton 0 not_isConstrainRefused_zero
    kStart (onCopies f)).trans (onCopies_val f ruleSa)

/-- The production count of a rule of the constrained grammar of the witness as a sum. -/
theorem n_eq_sum (y : YieldRule) :
    ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n y : ℝ) =
      ∑ _e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production y,
        (1 : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- The production counts of the constrained grammar of the witness: `1` at the start, `2` at `s_a`,
`1` at `T_a` and `U_a`. -/
theorem n_constrained :
    ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n
      (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) : ℝ) = 1 ∧
    ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleSa : ℝ) = 2 ∧
    ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleTa : ℝ) = 1 ∧
    ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleUa : ℝ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n_eq_sum, sum_start]
  · rw [n_eq_sum, sum_S_true]; norm_num
  · rw [n_eq_sum, sum_T_true]
  · rw [n_eq_sum, sum_U_true]

/-! ### The pricing of the constrained grammar at equal shares -/

/-- **The from-zero solve of the constrained grammar of the witness** at the unit charge and equal
shares (and, coincidentally, the expected charge of the conditional rows at the carried unit
charge): `3` at the start, `2` at `s_a`, `1` at `T_a` and `U_a`. -/
noncomputable def yieldChargedLfp (y : YieldRule) : ℝ :=
  match y.1 with
  | none => 3
  | some x => ![2, 1, 1] x.1

/-- The values of `yieldChargedLfp` at the four rules of the constrained grammar of the witness. -/
theorem yieldChargedLfp_rules :
    yieldChargedLfp (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) = 3 ∧
      yieldChargedLfp ruleSa = 2 ∧ yieldChargedLfp ruleTa = 1 ∧ yieldChargedLfp ruleUa = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The closed form `yieldChargedLfp` is a nonnegative fixed point of the charged operator of the
constrained grammar of the witness at the unit charge and equal shares. -/
theorem isNonnegFixedPoint_yieldChargedLfp :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).IsNonnegFixedPoint
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).unitCharge
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).equalShares
      yieldChargedLfp := by
  obtain ⟨h0, h1, h2, h3⟩ := n_constrained
  obtain ⟨v0, v1, v2, v3⟩ := yieldChargedLfp_rules
  refine ⟨forall_rule ⟨?_, ?_, ?_, ?_⟩, forall_rule ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [v0]; norm_num
  · rw [v1]; norm_num
  · rw [v2]; norm_num
  · rw [v3]; norm_num
  · rw [chargedPhiAtShares, h0, sum_start]
    simp only [prodCharge, msum_kStart, unitCharge, equalShares]
    rw [v0, v1]; norm_num
  · rw [chargedPhiAtShares, h1, sum_S_true]
    simp only [prodCharge, msum_kST, msum_kSU, unitCharge, equalShares]
    rw [v1, v2, v3]; norm_num
  · rw [chargedPhiAtShares, h2, sum_T_true]
    simp only [prodCharge, msum_kTa, unitCharge, equalShares]
    rw [v2]; norm_num
  · rw [chargedPhiAtShares, h3, sum_U_true]
    simp only [prodCharge, msum_kUa, unitCharge, equalShares]
    rw [v3]; norm_num

/-- The from-zero solves of the constrained grammar of the witness at the unit charge and equal
shares. -/
theorem chargedLfp_constrained :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).chargedLfp
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).unitCharge
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).equalShares =
      yieldChargedLfp :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) isNonnegFixedPoint_yieldChargedLfp

/-- The productions of `s_a` in the constrained grammar of the witness are `kST` and `kSU`. -/
theorem S_true_cases
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa) :
    e = kST ∨ e = kSU := by
  have he := eq_eS e.1 (mem_transitionMask_of_mem e.2)
  generalize hq : e.1.1 = p at he
  change Fin 2 at p
  fin_cases p
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext he)

/-- **The constrained grammar of the witness prices both productions of `s_a` at `1/2`** at the unit
charge and equal shares. -/
theorem chart_constrained_S_true
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa) :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).chart
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).unitCharge
      (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).equalShares ruleSa e =
      1 / 2 := by
  obtain ⟨-, v1, v2, v3⟩ := yieldChargedLfp_rules
  rw [chart_eq, chargedLfp_constrained, pricingOutput_apply, n_constrained.2.1]
  rcases S_true_cases e with rfl | rfl
  · simp only [prodCharge, msum_kST, unitCharge, equalShares]
    rw [v1, v2]; norm_num
  · simp only [prodCharge, msum_kSU, unitCharge, equalShares]
    rw [v1, v3]; norm_num

/-- The conditional rows of the witness are nonnegative on the product skeleton. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem conditionalRawRows_nonneg (y : Option (Σ _ : Fin 3, Bool))
    (e : (productStart yieldGraph Bool 0).Production y) :
    0 ≤ yieldAutomaton.conditionalRawRows 0
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) y e := by
  have hβ : ∀ R q, 0 ≤ yieldAutomaton.evalProb
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) R q := by
    intro R q
    rw [evalProb_chart_yield]
    fin_cases R <;> cases q <;>
      norm_num [yieldBeta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hP : ∀ R p, 0 ≤ yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares R p := by
    intro R p; rw [chart_yieldGraph]; fin_cases R <;> norm_num [Matrix.cons_val_two]
  cases y with
  | none => exact div_nonneg (hβ _ _) (Finset.sum_nonneg fun q _ => hβ _ _)
  | some x =>
    exact div_nonneg (mul_nonneg (hP _ _) (Finset.prod_nonneg fun _ _ => hβ _ _)) (hβ _ _)

/-! ### The conditional rows of the witness -/

/-- The conditional row of the start production is `1`. Here the law conditioned is the pricing
output of the witness at the unit charge and equal shares. -/
theorem condRows_kStart :
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)
      (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) kStart = 1 := by
  change yieldAutomaton.evalProb (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)
      0 true / ∑ q' ∈ ({true} : Finset Bool), yieldAutomaton.evalProb
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) 0 q' = 1
  rw [Finset.sum_singleton, evalProb_chart_yield]
  norm_num [yieldBeta]

/-- The conditional row of `s_a → ⟨T_a⟩` is `1/3`. Here the law conditioned is the pricing output of
the witness at the unit charge and equal shares. -/
theorem condRows_kST :
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleSa kST = 1 / 3 := by
  change yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares 0 pST *
      (∏ y : Σ S, Fin (yieldGraph.mult 0 pST S), yieldAutomaton.evalProb
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) y.1 true) /
      yieldAutomaton.evalProb (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)
        0 true = 1 / 3
  rw [prod_refT, evalProb_chart_yield, chart_yieldGraph]
  norm_num [yieldBeta, refT]

/-- The conditional row of `s_a → ⟨U_a⟩` is `2/3`. Here the law conditioned is the pricing output of
the witness at the unit charge and equal shares. -/
theorem condRows_kSU :
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleSa kSU = 2 / 3 := by
  change yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares 0 pSU *
      (∏ y : Σ S, Fin (yieldGraph.mult 0 pSU S), yieldAutomaton.evalProb
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) y.1 true) /
      yieldAutomaton.evalProb (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)
        0 true = 2 / 3
  rw [prod_refU, evalProb_chart_yield, chart_yieldGraph]
  norm_num [yieldBeta, refU, Matrix.cons_val_two]

/-- The conditional row of a production of a copy of `T` or `U` is its probability divided by the
evaluation probability of the copy. Here the law conditioned is the pricing output of the witness at
the unit charge and equal shares. -/
theorem condRows_childless {x : Σ _ : Fin 3, Bool} (hx : x.1 ≠ 0)
    (h : some x ∈ (productStart yieldGraph Bool 0).keptReachSet (yieldAutomaton.constraintKept 0)
      none (yieldAutomaton.isMaskProductive_of_not_isConstrainRefused not_isConstrainRefused_zero))
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production
      ⟨some x, h⟩) :
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ⟨some x, h⟩ e =
      yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares x.1 e.1.1 /
      yieldAutomaton.evalProb (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)
        x.1 x.2 := by
  change _ * (∏ y : Σ S, Fin (yieldGraph.mult x.1 e.1.1 S), _) / _ = _
  rw [Fintype.prod_eq_one _ fun z => ((isEmpty_ref hx e.1.1).false z).elim, mul_one]

/-- The conditional rows of the childless productions `T_a → a` and `U_a → a` are `1`. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem condRows_kTa_kUa :
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleTa kTa = 1 ∧
    yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleUa kUa = 1 := by
  refine ⟨(condRows_childless (x := ⟨1, true⟩) (by decide) ruleTa.2 kTa).trans ?_,
    (condRows_childless (x := ⟨2, true⟩) (by decide) ruleUa.2 kUa).trans ?_⟩ <;>
  rw [evalProb_chart_yield, chart_yieldGraph] <;> norm_num [yieldBeta, Matrix.cons_val_two]

/-! ### The conditional rows read by the chart -/

/-- The charge vector `d^γ_Q` of the conditional rows `Q` at the carried unit charge `γ` (start
charge `1`): `1` at every rule. Here the law conditioned is the pricing output of the witness at the
unit charge and equal shares. -/
theorem chargePerNode_cases :
    let d := (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).chargePerNode
      (yieldAutomaton.constrainedProdFun 0 not_isConstrainRefused_zero yieldGraph.unitCharge
        fun _ => 1)
      (yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares))
    d (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) = 1 ∧ d ruleSa = 1 ∧
      d ruleTa = 1 ∧ d ruleUa = 1 := by
  obtain ⟨hTa, hUa⟩ := condRows_kTa_kUa
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [d, chargePerNode_apply]
  · rw [sum_start, condRows_kStart]
    change (1 : ℝ) * 1 = 1
    norm_num
  · rw [sum_S_true, condRows_kST, condRows_kSU]
    simp only [TreeAutomaton.constrainedProdFun_some, unitCharge]
    norm_num
  · rw [sum_T_true, hTa]
    simp only [TreeAutomaton.constrainedProdFun_some, unitCharge]
    norm_num
  · rw [sum_U_true, hUa]
    simp only [TreeAutomaton.constrainedProdFun_some, unitCharge]
    norm_num

/-- The mean matrix of the conditional rows applied to a vector, rule by rule. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem meanMatrix_cases (f : YieldRule → ℝ) :
    let M := ((yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).meanMatrix
      (yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares))).mulVec f
    M (yieldAutomaton.constrainedStart 0 not_isConstrainRefused_zero) = f ruleSa ∧
      M ruleSa = 1 / 3 * f ruleTa + 2 / 3 * f ruleUa ∧ M ruleTa = 0 ∧ M ruleUa = 0 := by
  intro M
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [M, mulVec_meanMatrix_apply]
  · rw [sum_start, msum_kStart, condRows_kStart, one_mul]
  · rw [sum_S_true, msum_kST, msum_kSU, condRows_kST, condRows_kSU]
  · rw [sum_T_true, msum_kTa, mul_zero]
  · rw [sum_U_true, msum_kUa, mul_zero]

/-- The conditional rows of the witness are nonnegative on the constrained grammar. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem conditionalRows_nonneg (y : YieldRule)
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production y) :
    0 ≤ yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
      (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) y e :=
  conditionalRawRows_nonneg y.1 e.1

/-- **The conditional rows of the witness are subcritical** on the constrained grammar. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem isSubcriticalLaw_conditionalRows_yield :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).IsSubcriticalLaw
      (yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)) := by
  obtain ⟨v0, v1, v2, v3⟩ := yieldChargedLfp_rules
  rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le _ conditionalRows_nonneg]
  refine ⟨fun y => yieldChargedLfp y + 1, forall_rule ⟨?_, ?_, ?_, ?_⟩, forall_rule ?_⟩
  · simp only [v0]; norm_num
  · simp only [v1]; norm_num
  · simp only [v2]; norm_num
  · simp only [v3]; norm_num
  · obtain ⟨m0, m1, m2, m3⟩ := meanMatrix_cases (fun y => yieldChargedLfp y + 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [m0]; simp only [v0, v1]; norm_num
    · rw [m1]; simp only [v1, v2, v3]; norm_num
    · rw [m2]; simp only [v2]; norm_num
    · rw [m3]; simp only [v3]; norm_num

/-- **The expected charges of the conditional rows** at the carried unit charge (start charge `1`)
are `yieldChargedLfp`: `3` at the start, `2` at `s_a`, `1` at `T_a` and `U_a`. Here the law
conditioned is the pricing output of the witness at the unit charge and equal shares. -/
theorem expectedCharge_yield :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).expectedCharge
      (yieldAutomaton.constrainedProdFun 0 not_isConstrainRefused_zero yieldGraph.unitCharge
        fun _ => 1)
      (yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares)) = yieldChargedLfp := by
  refine ((affine_iff_eq_expectedCharge _ isSubcriticalLaw_conditionalRows_yield
      yieldChargedLfp).1
    (forall_rule ?_)).symm
  obtain ⟨v0, v1, v2, v3⟩ := yieldChargedLfp_rules
  obtain ⟨d0, d1, d2, d3⟩ := chargePerNode_cases
  obtain ⟨m0, m1, m2, m3⟩ := meanMatrix_cases yieldChargedLfp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d0, m0, v0, v1]; norm_num
  · rw [d1, m1, v1, v2, v3]; norm_num
  · rw [d2, m2, v2]; norm_num
  · rw [d3, m3, v3]; norm_num

/-! ### The shape of the constrained grammar -/

/-- A replicated production of the constrained grammar of the witness references copies only. -/
theorem exists_of_constrainedGrammar_mult_ne_zero {x : Σ _ : Fin 3, Bool}
    {h : some x ∈ (productStart yieldGraph Bool 0).keptReachSet (yieldAutomaton.constraintKept 0)
      none (yieldAutomaton.isMaskProductive_of_not_isConstrainRefused not_isConstrainRefused_zero)}
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ⟨some x, h⟩)
    {S : YieldRule}
    (hm : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).mult ⟨some x, h⟩ e S ≠
      0) :
    ∃ y, S.1 = some y ∧
      (ReplicatingDuplication.replicateGraph yieldGraph fun _ => Bool).mult x e.1 y ≠ 0 := by
  obtain ⟨S, hS⟩ := S
  cases S with
  | none => exact absurd rfl hm
  | some y => exact ⟨y, rfl, hm⟩

/-! ### The witness -/

open scoped Classical in
/-- At the start copy `s_a`, the conditional share at the carried unit charge (start charge `1`) is
twice the conditional row given the yield `a`. Here the shares and the rows are those of the witness
at the unit charge and equal shares. -/
theorem conditionalShares_eq_two_mul_conditionalRows
    (e : (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).Production ruleSa) :
    yieldAutomaton.conditionalShares 0 not_isConstrainRefused_zero yieldGraph.unitCharge
        yieldGraph.equalShares (fun _ => 1) ruleSa e =
      2 * yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleSa e := by
  obtain ⟨-, h1, -⟩ := n_constrained
  obtain ⟨-, v1, v2, v3⟩ := yieldChargedLfp_rules
  rw [TreeAutomaton.conditionalShares, chartInv_apply,
      prodChargeAtExpected_apply, expectedCharge_yield,
    h1]
  rcases S_true_cases e with rfl | rfl
  · rw [msum_kST]
    simp only [TreeAutomaton.constrainedProdFun_some, unitCharge]
    rw [v1, v2]; norm_num
  · rw [msum_kSU]
    simp only [TreeAutomaton.constrainedProdFun_some, unitCharge]
    rw [v1, v3]; norm_num

open scoped Classical in
/-- **Given the yield `a`, the production `s → ⟨T⟩` of the witness has conditional row `1/3`** at
the unit charge and equal shares. -/
theorem sum_conditionalRows_zero :
    (∑ e ∈ Finset.univ.filter fun e : (yieldAutomaton.constrainedGrammar 0
          not_isConstrainRefused_zero).Production ruleSa => e.1.1 = (0 : Fin 2),
      yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleSa e) = 1 / 3 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [Finset.sum_filter, sum_S_true]
  split_ifs with ha hb hb
  · exact absurd hb hne
  · rw [condRows_kST, add_zero]
  · exact absurd rfl ha
  · exact absurd rfl ha

open scoped Classical in
/-- **Given the yield `a`, the production `s → ⟨U⟩` of the witness has conditional row `2/3`** at
the unit charge and equal shares. -/
theorem sum_conditionalRows_one :
    (∑ e ∈ Finset.univ.filter fun e : (yieldAutomaton.constrainedGrammar 0
          not_isConstrainRefused_zero).Production ruleSa => e.1.1 = (1 : Fin 2),
      yieldAutomaton.conditionalRows 0 not_isConstrainRefused_zero
        (yieldGraph.chart yieldGraph.unitCharge yieldGraph.equalShares) ruleSa e) = 2 / 3 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [Finset.sum_filter, sum_S_true]
  split_ifs with ha hb hb
  · exact absurd ha hne.symm
  · exact absurd ha hne.symm
  · rw [condRows_kSU, zero_add]
  · exact absurd rfl hb

open scoped Classical in
/-- **The conditional share of `s → ⟨T⟩` of the witness is `2/3`** at the carried unit charge (start
charge `1`) and equal shares. -/
theorem sum_conditionalShares_zero :
    (∑ e ∈ Finset.univ.filter fun e : (yieldAutomaton.constrainedGrammar 0
          not_isConstrainRefused_zero).Production ruleSa => e.1.1 = (0 : Fin 2),
      yieldAutomaton.conditionalShares 0 not_isConstrainRefused_zero yieldGraph.unitCharge
        yieldGraph.equalShares (fun _ => 1) ruleSa e) = 2 / 3 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [Finset.sum_filter, sum_S_true]
  split_ifs with ha hb hb
  · exact absurd hb hne
  · rw [conditionalShares_eq_two_mul_conditionalRows, condRows_kST]; norm_num
  · exact absurd rfl ha
  · exact absurd rfl ha

open scoped Classical in
/-- **The conditional share of `s → ⟨U⟩` of the witness is `4/3`** at the carried unit charge (start
charge `1`) and equal shares. -/
theorem sum_conditionalShares_one :
    (∑ e ∈ Finset.univ.filter fun e : (yieldAutomaton.constrainedGrammar 0
          not_isConstrainRefused_zero).Production ruleSa => e.1.1 = (1 : Fin 2),
      yieldAutomaton.conditionalShares 0 not_isConstrainRefused_zero yieldGraph.unitCharge
        yieldGraph.equalShares (fun _ => 1) ruleSa e) = 4 / 3 := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  rw [Finset.sum_filter, sum_S_true]
  split_ifs with ha hb hb
  · exact absurd ha hne.symm
  · exact absurd ha hne.symm
  · rw [conditionalShares_eq_two_mul_conditionalRows, condRows_kSU]; norm_num
  · exact absurd rfl hb

/-- **The production counts of the constrained grammar of the witness, in `ℕ`.** In the grammar
constrained by the yield automaton from `s`, the copies `(0, true)`, `(1, true)`, `(2, true)` carry
`2`, `1` and `1` productions. -/
theorem n_constrained_nat :
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleSa = 2 ∧
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleTa = 1 ∧
    (yieldAutomaton.constrainedGrammar 0 not_isConstrainRefused_zero).n ruleUa = 1 := by
  obtain ⟨-, h0, h1, h2⟩ := n_constrained
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2⟩

end YieldConstraintWitness

end PricedGrammars
