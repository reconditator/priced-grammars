/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.DerivationLaw.Moments.PricedChargeVariance
import PricedGrammars.DerivationLaw.Moments.PricedCumulantSystem
import PricedGrammars.Pricing.ReferencelessRulePricing

/-!
# Witnesses for the cumulant sources of the accumulated charge

The cumulant sources `b_k` of the accumulated charge (`PricedGrammar.partitionSource` at the
charge) are computed exactly on small skeletons at equal shares. The witnesses show that the
third source takes either sign and can vanish while the variance source does not; that the third
source is not a function of the multiset of solved charges through the productions of a rule nor of
its pricing row; that the fourth source survives at a rule whose productions all have the same
solved charge through them; and that the fourth source separates two rules with the same mean row.
At the terminal rules of the skeletons the witnesses read the cumulants and the third source through
the terminal-rule lemmas of `PricedGrammars.DerivationLaw.Moments.PricedCumulantSystem`.

## Main definitions

* `CumulantSourceWitness.oneRule` — one rule with `k` terminal productions, for a positive `k`
  (`[NeZero k]`; `oneRule_prod_nonempty`: the rule keeps a production).
* `CumulantSourceWitness.fiveRule` — rules `0`, `1` with two terminal productions each, rule `2`
  with `2 → ⟨0⟩ | ⟨1⟩`, rule `3` with `3 → ⟨1⟩ | ⟨0⟩`, rule `4` with `4 → ⟨0⟩⟨1⟩ | ε`.
* `CumulantSourceWitness.thirdNegCharge`, `thirdPosCharge`, `thirdZeroCharge`,
  `marginalCharge`, `fourthCharge` — the charges at which the witnesses are priced.

## Main results

* `CumulantSourceWitness.thirdNeg_partitionSource`,
  `CumulantSourceWitness.thirdPos_partitionSource`,
  `CumulantSourceWitness.thirdZero_partitionSource_varSource` — on one rule with terminal
  productions at equal shares: charges `(1,2,2,2)` give `b_3 = −6/125`, charges `(2,1,1,1)` give
  `b_3 = 30/343`, charges `(1,2,2)` give `b_3 = 0` with variance source `1/4`; each is priced
  (`CumulantSourceWitness.exists_thirdNeg`, `exists_thirdPos`, `exists_thirdZero`).
* `CumulantSourceWitness.marginal_values` — at `marginalCharge` and equal shares, rules `2` and
  `3` have the same solved charges through their productions `{5/2, 7/2}` in the same production
  order, the same pricing row and the same variance source `35/144`, and third sources `−343/864`
  and `413/864`.
* `CumulantSourceWitness.fourth_values` — at `fourthCharge` and equal shares, both productions
  of rule `2` have solved charge `5/2` through them, `b_4(2) = 27/100`, the second cumulants at
  rules `0` and `1` are `3/4` and `3/20`, rules `2` and `4` have the same mean row, and their fourth
  sources differ by `27/80` in absolute value.
* `CumulantSourceWitness.cumulantSource_witnesses` — all of the above, with the existence of each
  priced grammar.

## Modeling decisions

* Every witness is a priced grammar at a fixed positive charge and the equal shares `m ≡ 1`;
  its solved charge, the solved charges through its productions, pricing row, mean matrix and
  sources are outputs of that pricing, and each value is stated at every priced grammar with that
  charge and those shares. The existence of such a priced grammar is proved separately, so no value
  is vacuous.
* The skeletons carry zero cost; the charge alone prices them.
* The sources are read through `PricedGrammar.partitionSource_eq_rowCumulants` and
  `PricedGrammar.partitionSource_charge_shareGap`: the third source as the third central moment of
  the solved charge through the production plus three times its covariance with the offspring
  aggregate of second cumulants, and the fourth source at a rule with equal solved charges through
  its productions as three times the variance of that offspring aggregate.
* At a terminal rule (a rule whose productions carry no reference) the witnesses use the lemmas
  `Skeleton.PricedGrammar.cumulantVector_eq_partitionSource_of_forall_mult_eq_zero`
  (the cumulant of order `k ≥ 2` is its source),
  `Skeleton.PricedGrammar.partitionSource_three_of_forall_mult_eq_zero` (the third source
  is the third central moment of the charge under the row) and
  `Skeleton.PricedGrammar.prodSolvedCharge_eq_charge_of_forall_mult_eq_zero` (the solved
  charge through a production is the charge).

## Scope

* The module states no general lemma: everything in `CumulantSourceWitness` is about the
  literal skeletons and charges named there and proves nothing beyond them.
* The witnesses exhibit behaviour of the sources; they give no bound and no characterisation of
  when a source vanishes or takes a sign.
* They guard the general formulas for the sources,
  `Skeleton.PricedGrammar.partitionSource_eq_rowCumulants` and
  `Skeleton.PricedGrammar.partitionSource_charge_shareGap`: no sign for the third source, no
  reading of it from the solved charges through the productions of a rule or from its pricing row
  alone, and no vanishing of the fourth source at equal solved charges through its productions
  follows from them.

## Tags

witness, cumulant, partition source, third source, fourth source
-/

@[expose] public section

open scoped BigOperators
open Matrix

namespace PricedGrammars

namespace CumulantSourceWitness

open Skeleton Skeleton.PricedGrammar

/-- **One rule with `k` terminal productions** (production `p : Fin k`), zero cost, for a
positive `k`. -/
abbrev oneRule (k : ℕ) [NeZero k] : Skeleton Unit where
  Production _ := Fin k
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rule of the one-rule skeleton keeps a production. -/
theorem oneRule_prod_nonempty (k : ℕ) [NeZero k] (R : Unit) :
    Nonempty ((oneRule k).Production R) :=
  inferInstanceAs (Nonempty (Fin k))

/-- The pricing row of the one-rule skeleton at equal shares: `P(p) ∝ 1/γ(p)`, with `γ` the charge.
-/
theorem oneRule_output {k : ℕ} [NeZero k] (P : (oneRule k).PricedGrammar)
    (hs : P.shares = (oneRule k).equalShares) (p : Fin k) :
    P.output () p = (P.charge () p)⁻¹ / ∑ q, (P.charge () q)⁻¹ := by
  rw [output_eq, pricingOutput_of_forall_mult_eq_zero _ (fun _ _ => rfl)
    (P.chargedPhiAtShares_solvedCharge ()), hs]
  simp [equalShares, unitCharge]

/-- The third source of the one-rule skeleton at equal shares, as a sum over the row. -/
theorem oneRule_third {k : ℕ} [NeZero k] (P : (oneRule k).PricedGrammar)
    (hs : P.shares = (oneRule k).equalShares) :
    P.partitionSource P.charge 3 () =
      ∑ p : Fin k, (P.charge () p)⁻¹ / (∑ q, (P.charge () q)⁻¹) *
        (P.charge () p - ∑ q : Fin k, (P.charge () q)⁻¹ / (∑ q', (P.charge () q')⁻¹) *
          P.charge () q) ^ 3 := by
  rw [partitionSource_three_of_forall_mult_eq_zero P (fun _ _ => rfl),
    productionCentralThird, pricedAvg, pricedAvg]
  simp only [oneRule_output P hs]

/-- **The charge `(1, 2, 2, 2)`** on one rule with four terminal productions. -/
def thirdNegCharge : (oneRule 4).ProdFun :=
  fun (_ : Unit) (p : Fin 4) => if p = 0 then 1 else 2

/-- **The charge `(2, 1, 1, 1)`** on one rule with four terminal productions. -/
def thirdPosCharge : (oneRule 4).ProdFun :=
  fun (_ : Unit) (p : Fin 4) => if p = 0 then 2 else 1

/-- **The charge `(1, 2, 2)`** on one rule with three terminal productions. -/
def thirdZeroCharge : (oneRule 3).ProdFun :=
  fun (_ : Unit) (p : Fin 3) => if p = 0 then 1 else 2

/-- The one-rule skeleton is priced at every positive charge and equal shares. -/
theorem oneRule_exists {k : ℕ} [NeZero k] (γ : (oneRule k).ProdFun)
    (hγ : (oneRule k).IsPositiveCharge γ) :
    ∃ P : (oneRule k).PricedGrammar, P.charge = γ ∧ P.shares = (oneRule k).equalShares := by
  have hpos : 0 < ∑ q : Fin k, (γ () q)⁻¹ :=
    Finset.sum_pos (fun q _ => inv_pos.mpr (hγ () q)) ⟨⟨0, NeZero.pos k⟩, Finset.mem_univ _⟩
  refine ⟨⟨γ, (oneRule k).equalShares, fun _ => k / ∑ q : Fin k, (γ () q)⁻¹, hγ,
    isShareVector_equalShares, ⟨fun _ => by positivity, fun R => ?_⟩⟩, rfl, rfl⟩
  rw [chargedPhiAtShares_apply]
  simp [prodCharge, equalShares, unitCharge, Skeleton.n]

/-- **The charge `(1, 2, 2, 2)` is priced**: one rule with four terminal productions has a priced
grammar at this charge and equal shares. -/
theorem exists_thirdNeg :
    ∃ P : (oneRule 4).PricedGrammar,
      P.charge = thirdNegCharge ∧ P.shares = (oneRule 4).equalShares :=
  oneRule_exists _ fun _ p => by simp only [thirdNegCharge]; split_ifs <;> norm_num

/-- **A negative third source.** At the charge `(1, 2, 2, 2)` on one rule with four terminal
productions and equal shares, the third source is `b_3 = −6/125`. -/
theorem thirdNeg_partitionSource (P : (oneRule 4).PricedGrammar) (hc : P.charge = thirdNegCharge)
    (hs : P.shares = (oneRule 4).equalShares) : P.partitionSource P.charge 3 () = -(6 / 125) := by
  rw [oneRule_third P hs, hc]
  simp [thirdNegCharge, Fin.sum_univ_four]
  norm_num

/-- **The charge `(2, 1, 1, 1)` is priced**: one rule with four terminal productions has a priced
grammar at this charge and equal shares. -/
theorem exists_thirdPos :
    ∃ P : (oneRule 4).PricedGrammar,
      P.charge = thirdPosCharge ∧ P.shares = (oneRule 4).equalShares :=
  oneRule_exists _ fun _ p => by simp only [thirdPosCharge]; split_ifs <;> norm_num

/-- **A positive third source.** At the charge `(2, 1, 1, 1)` on one rule with four terminal
productions and equal shares, the third source is `b_3 = 30/343`. -/
theorem thirdPos_partitionSource (P : (oneRule 4).PricedGrammar) (hc : P.charge = thirdPosCharge)
    (hs : P.shares = (oneRule 4).equalShares) : P.partitionSource P.charge 3 () = 30 / 343 := by
  rw [oneRule_third P hs, hc]
  simp [thirdPosCharge, Fin.sum_univ_four]
  norm_num

/-- **The charge `(1, 2, 2)` is priced**: one rule with three terminal productions has a priced
grammar at this charge and equal shares. -/
theorem exists_thirdZero :
    ∃ P : (oneRule 3).PricedGrammar,
      P.charge = thirdZeroCharge ∧ P.shares = (oneRule 3).equalShares :=
  oneRule_exists _ fun _ p => by simp only [thirdZeroCharge]; split_ifs <;> norm_num

/-- **The third source vanishes while the variance source does not.** At the charge `(1, 2, 2)`
on one rule with three terminal productions and equal shares, `b_3 = 0` and the variance source
is `1/4`. -/
theorem thirdZero_partitionSource_varSource (P : (oneRule 3).PricedGrammar)
    (hc : P.charge = thirdZeroCharge) (hs : P.shares = (oneRule 3).equalShares) :
    P.partitionSource P.charge 3 () = 0 ∧
      (oneRule 3).varSource P.output P.charge (P.statMean P.charge) () = 1 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [oneRule_third P hs, hc]
    simp [thirdZeroCharge, Fin.sum_univ_three]
    norm_num
  · rw [varSource_charge_eq_pricedCov P,
      funext (prodSolvedCharge_eq_charge_of_forall_mult_eq_zero P (R := ()) fun _ _ => rfl),
      pricedCov]
    simp only [pricedAvg, oneRule_output P hs, hc]
    simp [thirdZeroCharge, Fin.sum_univ_three]
    norm_num

/-- **The five-rule skeleton**: rules `0` and `1` with two terminal productions each, rule `2`
with `2 → ⟨0⟩ | ⟨1⟩`, rule `3` with `3 → ⟨1⟩ | ⟨0⟩`, and rule `4` with `4 → ⟨0⟩⟨1⟩ | ε`
(production `true` first, `false` second), zero cost. -/
abbrev fiveRule : Skeleton (Fin 5) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if (R = 2 ∧ p = true ∧ S = 0) ∨ (R = 2 ∧ p = false ∧ S = 1) ∨
      (R = 3 ∧ p = true ∧ S = 1) ∨ (R = 3 ∧ p = false ∧ S = 0) ∨
      (R = 4 ∧ p = true ∧ (S = 0 ∨ S = 1)) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The charge of the marginal witness**: rule `0` at `(3, 1)`, rule `1` at `(2, 6/5)`, rules
`2` and `3` at `(1, 2)`, rule `4` at `(1, 1)`. -/
noncomputable def marginalCharge : fiveRule.ProdFun :=
  fun (R : Fin 5) (p : Bool) =>
    if R = 0 then (if p then 3 else 1)
    else if R = 1 then (if p then 2 else 6 / 5)
    else if R = 2 ∨ R = 3 then (if p then 1 else 2)
    else 1

/-- **The charge of the fourth-source witness**: rule `0` at `(3, 1)`, rule `1` at `(2, 6/5)`,
rule `4` at `(1, 4)`, rules `2` and `3` at `(1, 1)`. -/
noncomputable def fourthCharge : fiveRule.ProdFun :=
  fun (R : Fin 5) (p : Bool) =>
    if R = 0 then (if p then 3 else 1)
    else if R = 1 then (if p then 2 else 6 / 5)
    else if R = 4 then (if p then 1 else 4)
    else 1

/-- Rules `0` and `1` of the five-rule skeleton are terminal. -/
theorem fiveRule_terminal {R : Fin 5} (hR : R = 0 ∨ R = 1) (p : Bool) (S : Fin 5) :
    fiveRule.mult R p S = 0 := by
  rcases hR with rfl | rfl <;> simp

/-- The production charges of the five-rule skeleton at a charge and a
state. -/
theorem fiveRule_prodChargeFun (γ : fiveRule.ProdFun) (Γ : Fin 5 → ℝ) :
    fiveRule.prodChargeFun γ Γ 0 true = γ 0 true ∧ fiveRule.prodChargeFun γ Γ 0 false
        = γ 0 false ∧
    fiveRule.prodChargeFun γ Γ 1 true = γ 1 true ∧ fiveRule.prodChargeFun γ Γ 1 false
        = γ 1 false ∧
    fiveRule.prodChargeFun γ Γ 2 true = γ 2 true + Γ 0 ∧
    fiveRule.prodChargeFun γ Γ 2 false = γ 2 false + Γ 1 ∧
    fiveRule.prodChargeFun γ Γ 3 true = γ 3 true + Γ 1 ∧
    fiveRule.prodChargeFun γ Γ 3 false = γ 3 false + Γ 0 ∧
    fiveRule.prodChargeFun γ Γ 4 true = γ 4 true + Γ 0 + Γ 1 ∧
    fiveRule.prodChargeFun γ Γ 4 false = γ 4 false := by
  simp only [prodChargeFun_apply, Fin.sum_univ_five]
  norm_num
  ring

/-- The charged operator of the five-rule skeleton at equal shares. -/
theorem fiveRule_chargedPhiAtShares (γ : fiveRule.ProdFun) (Γ : Fin 5 → ℝ) (R : Fin 5) :
    fiveRule.chargedPhiAtShares γ fiveRule.equalShares Γ R =
      2 / ((fiveRule.prodChargeFun γ Γ R true)⁻¹
          + (fiveRule.prodChargeFun γ Γ R false)⁻¹) := by
  rw [chargedPhiAtShares_apply]
  rw [show (fiveRule.n R : ℝ) = 2 by simp [Skeleton.n]]
  simp only [equalShares, unitCharge, one_mul, Fintype.sum_bool]
  rfl

/-- The pricing row of the five-rule skeleton at equal shares: `P(p|R) = Γ̄(R)/(2·Γ̄(p))`. Here
`Γ̄(R)` is the solved charge of the rule `R` and `Γ̄(p)` the solved charge through its production
`p`. -/
theorem fiveRule_output (P : fiveRule.PricedGrammar) (hs : P.shares = fiveRule.equalShares)
    (R : Fin 5) (p : Bool) : P.output R p = P.solvedCharge R / (2
        * P.prodSolvedCharge R p) := by
  rw [output_eq, pricingOutput_apply, hs]
  rw [show (fiveRule.n R : ℝ) = 2 by simp [Skeleton.n]]
  simp only [equalShares, unitCharge, one_mul]
  rfl

/-- The solved charge of a priced five-rule skeleton at equal shares is the harmonic mean of the
solved charges through its productions. -/
theorem fiveRule_solvedCharge_eq (P : fiveRule.PricedGrammar) (hs : P.shares
    = fiveRule.equalShares)
    (R : Fin 5) :
    P.solvedCharge R = 2 / ((P.prodSolvedCharge R true)⁻¹
        + (P.prodSolvedCharge R false)⁻¹) := by
  have h := P.chargedPhiAtShares_solvedCharge R
  rw [hs, fiveRule_chargedPhiAtShares] at h
  exact h.symm

/-- **The terminal rules.** On the five-rule skeleton at equal shares with rule `0` charged `(3, 1)`
and rule `1` charged `(2, 6/5)`: both solved charges are `3/2`, the second cumulants are `3/4` and
`3/20`, the third cumulants `3/4` and `3/100`. -/
theorem leaf_values (P : fiveRule.PricedGrammar) (hs : P.shares = fiveRule.equalShares)
    (h0 : ∀ p, P.charge 0 p = if p then 3 else 1)
    (h1 : ∀ p, P.charge 1 p = if p then 2 else 6 / 5) :
    P.solvedCharge 0 = 3 / 2 ∧ P.solvedCharge 1 = 3 / 2 ∧
      P.cumulantVector P.charge 2 0 = 3 / 4 ∧ P.cumulantVector P.charge 2 1 = 3 / 20 ∧
      P.cumulantVector P.charge 3 0 = 3 / 4 ∧ P.cumulantVector P.charge 3 1 = 3 / 100 := by
  obtain ⟨a0, b0, a1, b1, -⟩ := fiveRule_prodChargeFun P.charge P.solvedCharge
  have hp0 : ∀ p, P.prodSolvedCharge 0 p = if p then 3 else 1 := by
    intro p; rw [← h0]; cases p
    · exact b0
    · exact a0
  have hp1 : ∀ p, P.prodSolvedCharge 1 p = if p then 2 else 6 / 5 := by
    intro p; rw [← h1]; cases p
    · exact b1
    · exact a1
  have w0 : P.solvedCharge 0 = 3 / 2 := by
    rw [fiveRule_solvedCharge_eq P hs, hp0, hp0]; norm_num
  have w1 : P.solvedCharge 1 = 3 / 2 := by
    rw [fiveRule_solvedCharge_eq P hs, hp1, hp1]; norm_num
  have hc2 : ∀ R : Fin 5, (R = 0 ∨ R = 1) → P.cumulantVector P.charge 2 R =
      fiveRule.pricedCov P.output R (P.prodSolvedCharge R) (P.prodSolvedCharge R) := by
    intro R hR
    rw [cumulantVector_eq_partitionSource_of_forall_mult_eq_zero P
      (fiveRule_terminal hR) _ le_rfl,
      (partitionSource_eq_rowCumulants P P.charge R).1,
      condStat_charge_eq_prodSolvedCharge P]
  have hc3 : ∀ R : Fin 5, (R = 0 ∨ R = 1) → P.cumulantVector P.charge 3 R =
      fiveRule.productionCentralThird P.output R (P.prodSolvedCharge R) := by
    intro R hR
    rw [cumulantVector_eq_partitionSource_of_forall_mult_eq_zero P
      (fiveRule_terminal hR) _ (by norm_num),
      partitionSource_three_of_forall_mult_eq_zero P (fiveRule_terminal hR)]
    congr 1
    funext p
    exact (prodSolvedCharge_eq_charge_of_forall_mult_eq_zero P (fiveRule_terminal hR) p).symm
  refine ⟨w0, w1, ?_, ?_, ?_, ?_⟩
  · rw [hc2 0 (Or.inl rfl)]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, hp0, w0]
    norm_num
  · rw [hc2 1 (Or.inr rfl)]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, hp1, w1]
    norm_num
  · rw [hc3 0 (Or.inl rfl)]
    simp only [productionCentralThird, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, hp0, w0]
    norm_num
  · rw [hc3 1 (Or.inr rfl)]
    simp only [productionCentralThird, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, hp1, w1]
    norm_num

/-- The reference sums of the five-rule skeleton against a vector on the rules. -/
theorem fiveRule_offspring (κ : Fin 5 → ℝ) :
    ∑ S, (fiveRule.mult 2 true S : ℝ) * κ S = κ 0 ∧
    ∑ S, (fiveRule.mult 2 false S : ℝ) * κ S = κ 1 ∧
    ∑ S, (fiveRule.mult 3 true S : ℝ) * κ S = κ 1 ∧
    ∑ S, (fiveRule.mult 3 false S : ℝ) * κ S = κ 0 ∧
    ∑ S, (fiveRule.mult 4 true S : ℝ) * κ S = κ 0 + κ 1 ∧
    ∑ S, (fiveRule.mult 4 false S : ℝ) * κ S = 0 := by
  simp only [Fin.sum_univ_five]
  norm_num

/-- The five-rule skeleton is priced at `marginalCharge` and equal shares. -/
theorem exists_marginal : ∃ P : fiveRule.PricedGrammar,
    P.charge = marginalCharge ∧ P.shares = fiveRule.equalShares := by
  refine ⟨⟨marginalCharge, fiveRule.equalShares, ![3 / 2, 3 / 2, 35 / 12, 35 / 12, 8 / 5],
    fun R p => ?_, isShareVector_equalShares, ⟨fun R => ?_, fun R => ?_⟩⟩, rfl, rfl⟩
  · fin_cases R <;> cases p <;> simp [marginalCharge]
  · fin_cases R <;> simp <;> norm_num
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ :=
      fiveRule_prodChargeFun marginalCharge ![3 / 2, 3 / 2, 35 / 12, 35 / 12, 8 / 5]
    rw [fiveRule_chargedPhiAtShares]
    fin_cases R
    · simp only [Fin.zero_eta, Fin.isValue] at *
      rw [a0, b0]; simp [marginalCharge]; norm_num
    · simp only [Fin.mk_one, Fin.isValue] at *
      rw [a1, b1]; simp [marginalCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a2, b2]; simp [marginalCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a3, b3]; simp [marginalCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a4, b4]; simp [marginalCharge]; norm_num

/-- The five-rule skeleton is priced at `fourthCharge` and equal shares. -/
theorem exists_fourth : ∃ P : fiveRule.PricedGrammar,
    P.charge = fourthCharge ∧ P.shares = fiveRule.equalShares := by
  refine ⟨⟨fourthCharge, fiveRule.equalShares, ![3 / 2, 3 / 2, 5 / 2, 5 / 2, 4],
    fun R p => ?_, isShareVector_equalShares, ⟨fun R => ?_, fun R => ?_⟩⟩, rfl, rfl⟩
  · fin_cases R <;> cases p <;> simp [fourthCharge]
  · fin_cases R <;> simp <;> norm_num
  · obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ :=
      fiveRule_prodChargeFun fourthCharge ![3 / 2, 3 / 2, 5 / 2, 5 / 2, 4]
    rw [fiveRule_chargedPhiAtShares]
    fin_cases R
    · simp only [Fin.zero_eta, Fin.isValue] at *
      rw [a0, b0]; simp [fourthCharge]; norm_num
    · simp only [Fin.mk_one, Fin.isValue] at *
      rw [a1, b1]; simp [fourthCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a2, b2]; simp [fourthCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a3, b3]; simp [fourthCharge]; norm_num
    · simp only [Fin.reduceFinMk, Fin.isValue] at *
      rw [a4, b4]; simp [fourthCharge]; norm_num

/-- **The third source is not read off the solved charges through a rule's productions or the row.**
On the five-rule skeleton at `marginalCharge` and equal shares, rules `2` and `3` have solved
charges through their productions `{5/2, 7/2}` in the same production order, the same pricing row
and the same variance source `35/144`, while their third sources are `−343/864` and `413/864`. -/
theorem marginal_values (P : fiveRule.PricedGrammar) (hc : P.charge = marginalCharge)
    (hs : P.shares = fiveRule.equalShares) :
    ({P.prodSolvedCharge 2 true, P.prodSolvedCharge 2 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
      ({P.prodSolvedCharge 3 true, P.prodSolvedCharge 3 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
      P.output 2 true = P.output 3 true ∧ P.output 2 false = P.output 3 false ∧
      fiveRule.varSource P.output P.charge (P.statMean P.charge) 2 = 35 / 144 ∧
      fiveRule.varSource P.output P.charge (P.statMean P.charge) 3 = 35 / 144 ∧
      P.partitionSource P.charge 3 2 = -(343 / 864) ∧
      P.partitionSource P.charge 3 3 = 413 / 864 := by
  obtain ⟨w0, w1, k0, k1, -, -⟩ := leaf_values P hs
    (fun p => by rw [hc]; simp [marginalCharge]) (fun p => by rw [hc]; simp [marginalCharge])
  obtain ⟨-, -, -, -, a2, b2, a3, b3, -, -⟩ := fiveRule_prodChargeFun P.charge P.solvedCharge
  have p2t : P.prodSolvedCharge 2 true = 5 / 2 := by
    refine a2.trans ?_; rw [w0, hc]; simp [marginalCharge]; norm_num
  have p2f : P.prodSolvedCharge 2 false = 7 / 2 := by
    refine b2.trans ?_; rw [w1, hc]; simp [marginalCharge]; norm_num
  have p3t : P.prodSolvedCharge 3 true = 5 / 2 := by
    refine a3.trans ?_; rw [w1, hc]; simp [marginalCharge]; norm_num
  have p3f : P.prodSolvedCharge 3 false = 7 / 2 := by
    refine b3.trans ?_; rw [w0, hc]; simp [marginalCharge]; norm_num
  have w2 : P.solvedCharge 2 = 35 / 12 := by
    rw [fiveRule_solvedCharge_eq P hs, p2t, p2f]; norm_num
  have w3 : P.solvedCharge 3 = 35 / 12 := by
    rw [fiveRule_solvedCharge_eq P hs, p3t, p3f]; norm_num
  obtain ⟨u2t, u2f, u3t, u3f, -, -⟩ := fiveRule_offspring (P.cumulantVector P.charge 2)
  have hthird : ∀ R, P.partitionSource P.charge 3 R = fiveRule.productionCentralThird P.output R
      (P.prodSolvedCharge R) + 3 * fiveRule.pricedCov P.output R (P.prodSolvedCharge R)
        (P.offspringAggregate P.charge 2 R) := by
    intro R
    rw [(partitionSource_eq_rowCumulants P P.charge R).2.1,
      condStat_charge_eq_prodSolvedCharge P]
  refine ⟨by rw [p2t, p2f], by rw [p3t, p3f], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fiveRule_output P hs, fiveRule_output P hs, p2t, p3t, w2, w3]
  · rw [fiveRule_output P hs, fiveRule_output P hs, p2f, p3f, w2, w3]
  · rw [varSource_charge_eq_pricedCov P]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, p2t, p2f, w2]
    norm_num
  · rw [varSource_charge_eq_pricedCov P]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, p3t, p3f, w3]
    norm_num
  · have hb : P.offspringAggregate P.charge 2 2 = fun p => if p then 3 / 4 else 3 / 20 := by
      funext p
      cases p
      · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2f, k1]; rfl
      · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2t, k0]; rfl
    rw [hthird, hb]
    simp only [productionCentralThird, pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs,
      p2t, p2f, w2, if_true, Bool.false_eq_true, if_false]
    norm_num
  · have hb : P.offspringAggregate P.charge 2 3 = fun p => if p then 3 / 20 else 3 / 4 := by
      funext p
      cases p
      · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u3f, k0]; rfl
      · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u3t, k1]; rfl
    rw [hthird, hb]
    simp only [productionCentralThird, pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs,
      p3t, p3f, w3, if_true, Bool.false_eq_true, if_false]
    norm_num

/-- **The fourth source survives equal solved charges through the productions and separates equal
mean rows.** On the five-rule skeleton at `fourthCharge` and equal shares, both productions of rule
`2` have solved charge `5/2` through them and the fourth source `b_4(2) = 27/100`; the second
cumulants of rules `0` and `1` are `3/4` and `3/20`; rules `2` and `4` have the same mean row, and
their fourth sources differ by `27/80` in absolute value. -/
theorem fourth_values (P : fiveRule.PricedGrammar) (hc : P.charge = fourthCharge)
    (hs : P.shares = fiveRule.equalShares) :
    P.prodSolvedCharge 2 true = 5 / 2 ∧ P.prodSolvedCharge 2 false = 5 / 2 ∧
      P.partitionSource P.charge 4 2 = 27 / 100 ∧
      P.cumulantVector P.charge 2 0 = 3 / 4 ∧ P.cumulantVector P.charge 2 1 = 3 / 20 ∧
      (∀ S : Fin 5, P.meanMat 2 S = P.meanMat 4 S) ∧
      |P.partitionSource P.charge 4 2 - P.partitionSource P.charge 4 4| = 27 / 80 := by
  obtain ⟨w0, w1, k0, k1, -, -⟩ := leaf_values P hs
    (fun p => by rw [hc]; simp [fourthCharge]) (fun p => by rw [hc]; simp [fourthCharge])
  obtain ⟨-, -, -, -, a2, b2, -, -, a4, b4⟩ := fiveRule_prodChargeFun P.charge P.solvedCharge
  have p2t : P.prodSolvedCharge 2 true = 5 / 2 := by
    refine a2.trans ?_; rw [w0, hc]; simp [fourthCharge]; norm_num
  have p2f : P.prodSolvedCharge 2 false = 5 / 2 := by
    refine b2.trans ?_; rw [w1, hc]; simp [fourthCharge]; norm_num
  have p4t : P.prodSolvedCharge 4 true = 4 := by
    refine a4.trans ?_; rw [w0, w1, hc]; simp [fourthCharge]; norm_num
  have p4f : P.prodSolvedCharge 4 false = 4 := by
    refine b4.trans ?_; rw [hc]; simp [fourthCharge]
  have w2 : P.solvedCharge 2 = 5 / 2 := by
    rw [fiveRule_solvedCharge_eq P hs, p2t, p2f]; norm_num
  have w4 : P.solvedCharge 4 = 4 := by
    rw [fiveRule_solvedCharge_eq P hs, p4t, p4f]; norm_num
  obtain ⟨u2t, u2f, -, -, u4t, u4f⟩ := fiveRule_offspring (P.cumulantVector P.charge 2)
  have hb2 : P.offspringAggregate P.charge 2 2 = fun p => if p then 3 / 4 else 3 / 20 := by
    funext p
    cases p
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2f, k1]; rfl
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u2t, k0]; rfl
  have hb4 : P.offspringAggregate P.charge 2 4 = fun p => if p then 9 / 10 else 0 := by
    funext p
    cases p
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u4f]; rfl
    · rw [offspringAggregate_eq, offspringAggregate_apply, ← cumulantVector_eq, u4t, k0, k1];
          norm_num
  have hfour : ∀ R : Fin 5, P.prodSolvedCharge R true = P.prodSolvedCharge R false →
      P.partitionSource P.charge 4 R = 3 * fiveRule.pricedCov P.output R
        (P.offspringAggregate P.charge 2 R) (P.offspringAggregate P.charge 2 R) := by
    intro R h
    refine (partitionSource_charge_shareGap P R).2.2.2 (fun p q => ?_) |>.2.2
    cases p <;> cases q <;> simp [h]
  have e2 : P.partitionSource P.charge 4 2 = 27 / 100 := by
    rw [hfour 2 (p2t.trans p2f.symm), hb2]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, p2t, p2f, w2,
      if_true, Bool.false_eq_true, if_false]
    norm_num
  have e4 : P.partitionSource P.charge 4 4 = 243 / 400 := by
    rw [hfour 4 (p4t.trans p4f.symm), hb4]
    simp only [pricedCov, pricedAvg, Fintype.sum_bool, fiveRule_output P hs, p4t, p4f, w4,
      if_true, Bool.false_eq_true, if_false]
    norm_num
  refine ⟨p2t, p2f, e2, k0, k1, fun S => ?_, ?_⟩
  · rw [meanMat_eq, meanMat_apply, meanMat_apply, ← output_eq]
    simp only [Fintype.sum_bool, fiveRule_output P hs, p2t, p2f, p4t, p4f, w2, w4]
    fin_cases S <;> norm_num
  · rw [e2, e4]
    norm_num [abs_of_neg]

/-- **Witnesses for the cumulant sources**, all at equal shares: the conjunction of
`exists_thirdNeg`, `thirdNeg_partitionSource`, `exists_thirdPos`, `thirdPos_partitionSource`,
`exists_thirdZero`, `thirdZero_partitionSource_varSource`, `exists_marginal`, `marginal_values`,
`exists_fourth` and `fourth_values`. -/
theorem cumulantSource_witnesses :
    ((∃ P : (oneRule 4).PricedGrammar,
        P.charge = thirdNegCharge ∧ P.shares = (oneRule 4).equalShares) ∧
      (∀ P : (oneRule 4).PricedGrammar, P.charge = thirdNegCharge →
        P.shares = (oneRule 4).equalShares → P.partitionSource P.charge 3 () = -(6 / 125)) ∧
      (∃ P : (oneRule 4).PricedGrammar,
        P.charge = thirdPosCharge ∧ P.shares = (oneRule 4).equalShares) ∧
      (∀ P : (oneRule 4).PricedGrammar, P.charge = thirdPosCharge →
        P.shares = (oneRule 4).equalShares → P.partitionSource P.charge 3 () = 30 / 343) ∧
      (∃ P : (oneRule 3).PricedGrammar,
        P.charge = thirdZeroCharge ∧ P.shares = (oneRule 3).equalShares) ∧
      ∀ P : (oneRule 3).PricedGrammar, P.charge = thirdZeroCharge →
        P.shares = (oneRule 3).equalShares →
        P.partitionSource P.charge 3 () = 0 ∧
          (oneRule 3).varSource P.output P.charge (P.statMean P.charge) () = 1 / 4) ∧
    ((∃ P : fiveRule.PricedGrammar,
        P.charge = marginalCharge ∧ P.shares = fiveRule.equalShares) ∧
      ∀ P : fiveRule.PricedGrammar, P.charge = marginalCharge →
        P.shares = fiveRule.equalShares →
        ({P.prodSolvedCharge 2 true,
            P.prodSolvedCharge 2 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
          ({P.prodSolvedCharge 3 true,
              P.prodSolvedCharge 3 false} : Multiset ℝ) = {5 / 2, 7 / 2} ∧
          P.output 2 true = P.output 3 true ∧ P.output 2 false = P.output 3 false ∧
          fiveRule.varSource P.output P.charge (P.statMean P.charge) 2 = 35 / 144 ∧
          fiveRule.varSource P.output P.charge (P.statMean P.charge) 3 = 35 / 144 ∧
          P.partitionSource P.charge 3 2 = -(343 / 864) ∧
          P.partitionSource P.charge 3 3 = 413 / 864) ∧
    (∃ P : fiveRule.PricedGrammar,
      P.charge = fourthCharge ∧ P.shares = fiveRule.equalShares) ∧
    ∀ P : fiveRule.PricedGrammar, P.charge = fourthCharge →
      P.shares = fiveRule.equalShares →
      P.prodSolvedCharge 2 true = 5 / 2 ∧ P.prodSolvedCharge 2 false = 5 / 2 ∧
        P.partitionSource P.charge 4 2 = 27 / 100 ∧
        P.cumulantVector P.charge 2 0 = 3 / 4 ∧ P.cumulantVector P.charge 2 1 = 3 / 20 ∧
        (∀ S : Fin 5, P.meanMat 2 S = P.meanMat 4 S) ∧
        |P.partitionSource P.charge 4 2 - P.partitionSource P.charge 4 4| = 27 / 80 :=
  ⟨⟨exists_thirdNeg, thirdNeg_partitionSource, exists_thirdPos, thirdPos_partitionSource,
      exists_thirdZero, thirdZero_partitionSource_varSource⟩,
    ⟨exists_marginal, marginal_values⟩, exists_fourth, fourth_values⟩

end CumulantSourceWitness

end PricedGrammars
