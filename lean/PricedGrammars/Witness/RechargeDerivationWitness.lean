/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ProductionChargeMonotonicity

/-!
# A witness: cutting charges can make a derivation less likely

On the acyclic grammar `S → ⟨T⟩⟨R⟩`, `T → ⟨R⟩ | a`, `R → b | c` (start `S`) at equal shares, the
derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` is priced exactly at three charges. At the charge `100`
on `R → c` and `1` elsewhere, `P(t) = 15050/20301`. Cutting `R → b` to a tenth of its charge and
the other two productions of `t` to `99/100` of theirs gives `P(t) = 120100000/219418199`, which is
smaller. Cutting `R → b` alone, to any charge `x` with `0 < x < 1`, also lowers `P(t)`: `R → b` is
drawn more often at `R`, but `R` gets cheaper, so `T → ⟨R⟩` takes probability from `T → a`.

## Main definitions

* `RechargeDerivationWitness.graph` — the skeleton, on `Fin 3` (`S = 0`, `T = 1`, `R = 2`).
* `RechargeDerivationWitness.charge`, `RechargeDerivationWitness.cutCharge`,
  `RechargeDerivationWitness.singleCharge` — the three charges.
* `RechargeDerivationWitness.solvedCharge` — the solved charges at a positive charge, solved
  bottom up (`solvedChargeR`, `solvedChargeT`).
* `RechargeDerivationWitness.derivation` — the derivation `t`.

## Main results

* `RechargeDerivationWitness.isNonnegFixedPoint_solvedCharge` — at every charge positive
  on every production, the bottom-up vector is the nonnegative fixed point at equal shares.
* `RechargeDerivationWitness.isAdmissibleGrammar` — the grammar is admissible at `S` at every such
  charge.
* `RechargeDerivationWitness.derivation_values` — admissibility at `charge` and `cutCharge`, the
  applications of `t`, and its two exact probabilities.
* `RechargeDerivationWitness.cutCharge_lowers_derivation` — the cut lowers `P(t)`.
* `RechargeDerivationWitness.singleCharge_lowers_derivation` — for every `x` with `0 < x < 1`, the
  charge `x` on `R → b` alone raises the chart of `R → b`, lowers that of `T → a`, and lowers
  `P(t)`.
* `RechargeDerivationWitness.factorCharge_not_monotone` — for the derivation `R → b`: a cut by
  `e^{−z₁}` with every other charge raised by `e^{z₁}` raises its probability, and a later cut of
  every charge by `e^{−z₂}` returns it to its start.

## Modeling decisions

* The probabilities are the chart at the charge and equal shares: the pricing output at the
  from-zero solve, which is read at the bottom-up vector because the chart reads any nonnegative
  fixed point.
* Productions are indexed by `Fin n_R`; `S` has the one production `0`, the productions of `T` are
  `0 = ⟨R⟩`, `1 = a`, those of `R` are `0 = b`, `1 = c`. The skeleton carries no traversal cost.
* The derivation `t` is built with an unused child at `S` (the production of `S` references `S`
  zero times); its applications are exactly the three productions of `t`.

## Scope

One labelled witness grammar at three charges (one of them a one-parameter family on `(0, 1)`) and
at the two-factor charges `factorCharge`. It
shows that lowering the charges of the productions a derivation uses can lower that derivation's
probability; it says nothing about other grammars or other share vectors.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace RechargeDerivationWitness

open Skeleton

/-- The witness skeleton `S → ⟨T⟩⟨R⟩`, `T → ⟨R⟩ | a`, `R → b | c` on `Fin 3` (`S = 0`, `T = 1`,
`R = 2`; the productions of `T` are `0 = ⟨R⟩`, `1 = a`, those of `R` are `0 = b`, `1 = c`). -/
abbrev graph : Skeleton (Fin 3) where
  Production := fun R => Fin (if R = 0 then 1 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 ∧ (S = 1 ∨ S = 2) then 1
    else if R = 1 ∧ p.val = 0 ∧ S = 2 then 1
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The charge `100` on `R → c` and `1` on every other production of the witness. -/
noncomputable abbrev charge : graph.ProdFun :=
  fun R p => if R = 2 ∧ p.val = 1 then 100 else 1

/-- The cut charge: `1/10` on `R → b`, `100` on `R → c`, `1` on `T → ⟨R⟩`, `99/100` on `S → ⟨T⟩⟨R⟩`
and `T → a`, on the witness. -/
noncomputable abbrev cutCharge : graph.ProdFun :=
  fun R p =>
    if R = 2 ∧ p.val = 0 then 1 / 10
    else if R = 2 then 100
    else if R = 1 ∧ p.val = 0 then 1
    else 99 / 100

/-- The charge `x` on `R → b`, and `charge` on every other production of the witness. -/
noncomputable abbrev singleCharge (x : ℝ) : graph.ProdFun :=
  fun R p => if R = 2 ∧ p.val = 0 then x else charge R p

/-- The solved charge of `R` on the witness, at equal shares and a charge `γ`: the harmonic mean of
the charges of `b` and `c`. -/
noncomputable def solvedChargeR (γ : graph.ProdFun) : ℝ :=
  2 / ((γ 2 (0 : Fin 2))⁻¹ + (γ 2 (1 : Fin 2))⁻¹)

/-- The solved charge of `T` on the witness, at equal shares and a charge `γ`. -/
noncomputable def solvedChargeT (γ : graph.ProdFun) : ℝ :=
  2 / ((γ 1 (0 : Fin 2) + solvedChargeR γ)⁻¹ + (γ 1 (1 : Fin 2))⁻¹)

/-- The solved-charge vector of the witness, at equal shares and a charge `γ`, solved bottom up. -/
noncomputable def solvedCharge (γ : graph.ProdFun) : Fin 3 → ℝ :=
  ![γ 0 (0 : Fin 1) + solvedChargeT γ + solvedChargeR γ, solvedChargeT γ,
    solvedChargeR γ]

/-- **The bottom-up solution is the fixed point**: at every charge positive on every production, the
bottom-up vector of the witness is a nonnegative fixed point at equal shares. -/
theorem isNonnegFixedPoint_solvedCharge (γ : graph.ProdFun)
    (hγ : graph.IsPositiveCharge γ) :
    graph.IsNonnegFixedPoint γ graph.equalShares (solvedCharge γ) := by
  have hR : 0 < solvedChargeR γ := by
    have := hγ 2 (0 : Fin 2)
    have := hγ 2 (1 : Fin 2)
    unfold solvedChargeR; positivity
  have hT : 0 < solvedChargeT γ := by
    have := hγ 1 (0 : Fin 2)
    have := hγ 1 (1 : Fin 2)
    unfold solvedChargeT; positivity
  have h00 := hγ 0 (0 : Fin 1)
  refine ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · change 0 ≤ γ 0 ⟨0, _⟩ + solvedChargeT γ + solvedChargeR γ
      positivity
    · exact hT.le
    · exact hR.le
  · fin_cases R
    · simp only [chargedPhiAtShares, n, Fin.zero_eta, Fin.isValue, ↓reduceIte, Fintype.card_unique,
        Nat.cast_one, ↓dreduceIte, Finset.univ_unique, Fin.default_eq_zero,
        equalShares, unitCharge, prodCharge, true_and, zero_ne_one, Fin.val_eq_zero, false_and,
        Nat.cast_ite, CharP.cast_eq_zero, solvedCharge, ite_mul, one_mul, zero_mul,
        Fin.sum_univ_three, Fin.reduceEq, or_self, or_false, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_add, or_true, Matrix.cons_val, Finset.sum_singleton,
        div_inv_eq_mul]
      ring
    · simp only [chargedPhiAtShares, n, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        Fintype.card_fin, Nat.cast_ofNat, ↓dreduceIte, equalShares, unitCharge,
        prodCharge, false_and, Fin.val_eq_zero_iff, true_and, Nat.cast_ite, Nat.cast_one,
        CharP.cast_eq_zero, solvedCharge, ite_mul, one_mul, zero_mul, Fin.sum_univ_two,
        Finset.sum_ite_eq', Finset.mem_univ, Matrix.cons_val, Finset.sum_const_zero, add_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rfl
    · simp only [chargedPhiAtShares, n, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Fintype.card_fin, Nat.cast_ofNat, ↓dreduceIte, equalShares,
        unitCharge, prodCharge, false_and, Fin.val_eq_zero_iff, CharP.cast_eq_zero, solvedCharge,
        zero_mul, Finset.sum_const_zero, add_zero, one_mul, Fin.sum_univ_two, Matrix.cons_val]
      rfl

/-- At a positive charge, the chart of the witness at equal shares is the pricing output at the
bottom-up vector. -/
theorem chart_eq_solvedCharge (γ : graph.ProdFun) (hγ : graph.IsPositiveCharge γ) :
    graph.chart γ graph.equalShares =
      graph.pricingOutput γ graph.equalShares (solvedCharge γ) :=
  ChargedLfp.chart_eq_pricingOutput hγ isShareVector_equalShares.1
    (isNonnegFixedPoint_solvedCharge γ hγ)

/-- The chart of `R → b` on the witness, at a positive charge `γ` and equal shares, is the solved
charge of `R` over twice the charge of `R → b`. -/
theorem chart_two_zero (γ : graph.ProdFun) (hγ : graph.IsPositiveCharge γ) :
    graph.chart γ graph.equalShares 2 (0 : Fin 2) =
      solvedChargeR γ / (2 * γ 2 (0 : Fin 2)) := by
  rw [chart_eq_solvedCharge γ hγ]
  simp [prodCharge, solvedCharge, equalShares, unitCharge, Skeleton.n]

/-- The chart of `T → a` on the witness, at a positive charge `γ` and equal shares, is the solved
charge of `T` over twice the charge of `T → a`. -/
theorem chart_one_one (γ : graph.ProdFun) (hγ : graph.IsPositiveCharge γ) :
    graph.chart γ graph.equalShares 1 (1 : Fin 2) =
      solvedChargeT γ / (2 * γ 1 (1 : Fin 2)) := by
  rw [chart_eq_solvedCharge γ hγ]
  simp [prodCharge, solvedCharge, equalShares, unitCharge, Skeleton.n]

/-- **Admissibility**: the witness is admissible at `S` at every charge positive on every
production. -/
theorem isAdmissibleGrammar (γ : graph.ProdFun) (hγ : graph.IsPositiveCharge γ) :
    graph.IsAdmissibleGrammar 0 γ := by
  refine ⟨fun R => ?_,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ
      isShareVector_equalShares (isNonnegFixedPoint_solvedCharge γ hγ),
    hγ.isActiveCharge 0⟩
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨0, by decide⟩ : graph.Production
        0)
      trivial (by decide)
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (⟨0, by decide⟩ : graph.Production
        0)
      trivial (by decide)

/-- A derivation from each rule: `T → a` at `T`, `R → b` at `R`, and at `S` the derivation
`S → ⟨T⟩⟨R⟩` with these two below it. -/
def childDeriv : ∀ S : Fin 3, graph.Derivation S
  | 0 => .node (0 : Fin 1) fun S =>
      match S with
      | 0 => fun i => Fin.elim0 (Fin.cast (by decide) i)
      | 1 => fun _ => childlessDeriv (1 : Fin 2) (by decide)
      | 2 => fun _ => childlessDeriv (0 : Fin 2) (by decide)
  | 1 => childlessDeriv (1 : Fin 2) (by decide)
  | 2 => childlessDeriv (0 : Fin 2) (by decide)

/-- The derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` of the witness, from `S`. -/
def derivation : graph.Derivation 0 :=
  .node (0 : Fin 1) fun S _ => childDeriv S

/-- On the witness, the applications of the derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` are
`S → ⟨T⟩⟨R⟩`, `T → a`, `R → b`, so its probability under rows `Q` is the product of the three rows
there. -/
theorem derivation_uses_prob :
    derivation.uses = {⟨0, (0 : Fin 1)⟩, ⟨1, (1 : Fin 2)⟩, ⟨2, (0 : Fin 2)⟩} ∧
      ∀ Q : graph.ProdFun,
        derivation.prob Q = Q 0 (0 : Fin 1) * (Q 1 (1 : Fin 2) * Q 2 (0 : Fin 2)) := by
  have hc : ∀ {R : Fin 3} (p : graph.Production R) (h : ∀ U, graph.mult R p U = 0),
      (childlessDeriv p h).uses = {⟨R, p⟩} :=
    fun p h => Derivation.uses_node_of_mult_eq_zero p h _
  have hu : derivation.uses = {⟨0, (0 : Fin 1)⟩, ⟨1, (1 : Fin 2)⟩, ⟨2, (0 : Fin 2)⟩} := by
    unfold derivation
    rw [Derivation.uses_node_const]
    simp only [Fin.isValue, true_and, zero_ne_one, ↓dreduceIte, Fin.val_eq_zero, false_and,
      ↓reduceIte, childDeriv, Fin.reduceEq, or_self, and_false, and_self, Fin.cast_eq_self,
      or_false, or_true, ite_smul, one_smul, zero_nsmul, Fin.sum_univ_three, hc,
      Multiset.zero_add, Multiset.singleton_add, Multiset.insert_eq_cons]
  refine ⟨hu, fun Q => ?_⟩
  rw [Derivation.prob_eq, hu]
  simp only [Fin.isValue, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

/-- The probability of the derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` under the chart of the
witness at a positive charge and equal shares is the product of the charts of `T → a` and `R → b`:
the production of `S` is drawn with probability one. -/
theorem prob_derivation_chart (γ : graph.ProdFun) (hγ : graph.IsPositiveCharge γ) :
    derivation.prob (graph.chart γ graph.equalShares) =
      graph.chart γ graph.equalShares 1 (1 : Fin 2) *
        graph.chart γ graph.equalShares 2 (0 : Fin 2) := by
  rw [derivation_uses_prob.2, chart_eq_one_of_n_eq_one (isAdmissibleGrammar γ hγ).productive hγ
      isShareVector_equalShares.1 (by decide), one_mul]

theorem isPositiveCharge_charge : graph.IsPositiveCharge charge := by
  intro R p
  unfold charge
  positivity

theorem isPositiveCharge_cutCharge : graph.IsPositiveCharge cutCharge := by
  intro R p
  unfold cutCharge
  positivity

theorem isPositiveCharge_singleCharge {x : ℝ} (hx : 0 < x) :
    graph.IsPositiveCharge (singleCharge x) := by
  intro R p
  unfold singleCharge charge
  positivity

/-- **The exact values**: the witness is admissible at `S` at both charges, and the derivation
`t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` has probability `15050/20301` at `charge` and `120100000/219418199`
at `cutCharge`, at equal shares. -/
theorem derivation_values :
    graph.IsAdmissibleGrammar 0 charge ∧
    graph.IsAdmissibleGrammar 0 cutCharge ∧
    ∃ t : graph.Derivation 0,
      t.uses = {⟨0, (0 : Fin 1)⟩, ⟨1, (1 : Fin 2)⟩, ⟨2, (0 : Fin 2)⟩} ∧
      t.prob (graph.chart charge graph.equalShares) = 15050 / 20301 ∧
      t.prob (graph.chart cutCharge graph.equalShares) = 120100000 / 219418199 := by
  refine ⟨isAdmissibleGrammar _ isPositiveCharge_charge,
    isAdmissibleGrammar _ isPositiveCharge_cutCharge, derivation, derivation_uses_prob.1, ?_, ?_⟩
  · rw [prob_derivation_chart _ isPositiveCharge_charge, chart_one_one _ isPositiveCharge_charge,
      chart_two_zero _ isPositiveCharge_charge]
    norm_num (config := {decide := true}) [solvedChargeT, solvedChargeR, charge]
  · rw [prob_derivation_chart _ isPositiveCharge_cutCharge,
      chart_one_one _ isPositiveCharge_cutCharge, chart_two_zero _ isPositiveCharge_cutCharge]
    norm_num (config := {decide := true}) [solvedChargeT, solvedChargeR, cutCharge]

/-- **The cut lowers the derivation**: on the witness at equal shares the derivation
`t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` is less likely at `cutCharge` than at `charge`, though every
production `t` uses is cheaper. -/
theorem cutCharge_lowers_derivation :
    ∃ t : graph.Derivation 0,
      t.uses = {⟨0, (0 : Fin 1)⟩, ⟨1, (1 : Fin 2)⟩, ⟨2, (0 : Fin 2)⟩} ∧
      t.prob (graph.chart cutCharge graph.equalShares) <
        t.prob (graph.chart charge graph.equalShares) := by
  obtain ⟨-, -, t, ht, h1, h2⟩ := derivation_values
  exact ⟨t, ht, by rw [h1, h2]; norm_num⟩

/-- **Cutting one production alone lowers the derivation**: for `0 < x < 1`, on the witness at equal
shares, when `charge` is changed to `x` on `R → b` alone, `R → b` is drawn more often at `R`,
`T → a` less often at `T`, and the derivation `t = (S → ⟨T⟩⟨R⟩, T → a, R → b)` is less likely. -/
theorem singleCharge_lowers_derivation :
    ∀ x : ℝ, 0 < x → x < 1 →
      ∃ t : graph.Derivation 0,
        t.uses = {⟨0, (0 : Fin 1)⟩, ⟨1, (1 : Fin 2)⟩, ⟨2, (0 : Fin 2)⟩} ∧
        graph.chart charge graph.equalShares 2 (0 : Fin 2) <
          graph.chart (singleCharge x) graph.equalShares 2 (0 : Fin 2) ∧
        graph.chart (singleCharge x) graph.equalShares 1 (1 : Fin 2) <
          graph.chart charge graph.equalShares 1 (1 : Fin 2) ∧
        t.prob (graph.chart (singleCharge x) graph.equalShares) <
          t.prob (graph.chart charge graph.equalShares) := by
  intro x hx0 hx1
  have hc := isPositiveCharge_charge
  have hs := isPositiveCharge_singleCharge hx0
  have hbc : graph.chart charge graph.equalShares 2 (0 : Fin 2) = 100 / 101 := by
    rw [chart_two_zero _ hc]
    norm_num (config := {decide := true}) [solvedChargeR, charge]
  have hac : graph.chart charge graph.equalShares 1 (1 : Fin 2) = 301 / 402 := by
    rw [chart_one_one _ hc]
    norm_num (config := {decide := true}) [solvedChargeT, solvedChargeR, charge]
  have e20 : singleCharge x 2 (0 : Fin 2) = x := by
    simp (config := {decide := true}) [singleCharge]
  have e21 : singleCharge x 2 (1 : Fin 2) = 100 := by
    simp (config := {decide := true}) [singleCharge, charge]
  have e10 : singleCharge x 1 (0 : Fin 2) = 1 := by
    simp (config := {decide := true}) [singleCharge, charge]
  have e11 : singleCharge x 1 (1 : Fin 2) = 1 := by
    simp (config := {decide := true}) [singleCharge, charge]
  have hRs : solvedChargeR (singleCharge x) = 200 * x / (100 + x) := by
    rw [solvedChargeR, e20, e21]
    field_simp
    ring
  have hbs : graph.chart (singleCharge x) graph.equalShares 2 (0 : Fin 2) = 100 / (100 + x) := by
    rw [chart_two_zero _ hs, hRs, e20]
    field_simp
    ring
  have has : graph.chart (singleCharge x) graph.equalShares 1 (1 : Fin 2) =
      (100 + 201 * x) / (200 + 202 * x) := by
    rw [chart_one_one _ hs, solvedChargeT, hRs, e10, e11]
    field_simp
    ring
  refine ⟨derivation, derivation_uses_prob.1, ?_, ?_, ?_⟩
  · rw [hbc, hbs]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · rw [has, hac, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [prob_derivation_chart _ hc, prob_derivation_chart _ hs, hbc, hac, hbs, has,
      div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (sub_pos.mpr hx1) (show (0 : ℝ) < 1959800 - 60802 * x by linarith)]

/-- The charge that puts the factor `a` on `R → b` and the factor `f` on every other production of
the witness, each multiplying `charge`. -/
noncomputable abbrev factorCharge (a f : ℝ) : graph.ProdFun :=
  fun T p => (if T = 2 ∧ p.val = 0 then a else f) * charge T p

/-- The derivation `R → b` of the witness applies `R → b` once and nothing else, so its probability
is the row there. -/
theorem childDeriv_two_uses_prob :
    (childDeriv 2).uses = {⟨2, (0 : Fin 2)⟩} ∧
      ∀ Q : graph.ProdFun, (childDeriv 2).prob Q = Q 2 (0 : Fin 2) := by
  have hu : (childDeriv 2).uses = {⟨2, (0 : Fin 2)⟩} :=
    Derivation.uses_node_of_mult_eq_zero _ (by decide) _
  refine ⟨hu, fun Q => ?_⟩
  rw [Derivation.prob_eq, hu, Multiset.map_singleton, Multiset.prod_singleton]

/-- **Factors chosen afresh at each `z` break the monotonicity.** On the witness at equal shares,
starting from `charge`, the derivation `R → b` uses the one production `R → b`. At `z₁ > 0` cut
`R → b` by `e^{−z₁}` and raise every other production by `e^{z₁}`; at `z₂` cut every production by
`e^{−z₂}`. The second re-charge is a uniform rescale, and the probability of the derivation at `z₂`
is its starting value `100/101`, below its value at `z₁`. -/
theorem factorCharge_not_monotone {z₁ : ℝ} (hz : 0 < z₁) (z₂ : ℝ) :
    (childDeriv 2).prob (graph.chart charge graph.equalShares) = 100 / 101 ∧
    (childDeriv 2).prob (graph.chart (factorCharge (Real.exp (-z₂)) (Real.exp (-z₂)))
      graph.equalShares) = 100 / 101 ∧
    100 / 101 < (childDeriv 2).prob (graph.chart (factorCharge (Real.exp (-z₁)) (Real.exp z₁))
      graph.equalShares) := by
  simp only [childDeriv_two_uses_prob.2]
  have hpos : ∀ {a f : ℝ}, 0 < a → 0 < f → graph.IsPositiveCharge (factorCharge a f) := by
    intro a f ha hf T p
    refine mul_pos ?_ (isPositiveCharge_charge T p)
    by_cases h : T = 2 ∧ p.val = 0
    · rwa [if_pos h]
    · rwa [if_neg h]
  have h0 := Real.exp_pos (-z₁)
  have h1 := Real.exp_pos z₁
  have h2 := Real.exp_pos (-z₂)
  have hlt : Real.exp (-z₁) < Real.exp z₁ := Real.exp_lt_exp.2 (by linarith)
  have hsol : ∀ a f : ℝ, solvedChargeR (factorCharge a f) = 2 / (a⁻¹ + (f * 100)⁻¹) := fun a f => by
    have h3 : factorCharge a f 2 (0 : Fin 2) = a :=
      (congrArg₂ (· * ·) (if_pos ⟨rfl, rfl⟩) (if_neg (by simp))).trans (mul_one a)
    have h4 : factorCharge a f 2 (1 : Fin 2) = f * 100 :=
      congrArg₂ (· * ·) (if_neg fun h => Nat.one_ne_zero h.2) (if_pos ⟨rfl, rfl⟩)
    rw [solvedChargeR, h3, h4]
  have hval : ∀ a f : ℝ, 0 < a → 0 < f →
      graph.chart (factorCharge a f) graph.equalShares 2 (0 : Fin 2) =
        f * 100 / (f * 100 + a) := fun a f ha hf => by
    have h3 : factorCharge a f 2 (0 : Fin 2) = a :=
      (congrArg₂ (· * ·) (if_pos ⟨rfl, rfl⟩) (if_neg (by simp))).trans (mul_one a)
    rw [chart_two_zero _ (hpos ha hf), hsol, h3]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h5 : factorCharge 1 1 = charge := by
      funext T p
      simp [factorCharge]
    rw [← h5, hval 1 1 one_pos one_pos]
    norm_num
  · rw [hval _ _ h2 h2]
    field_simp
    norm_num
  · rw [hval _ _ h0 h1, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

end RechargeDerivationWitness

end PricedGrammars
