/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarProductCharge
public import PricedGrammars.Witness.ComponentSpreadWitness
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Skeleton.ComponentShape

/-!
# Witness: a family that reads the surcharges moves the pricing of a grammar's own product

The product of an admissible grammar with itself along the identity prices as the grammar does under
the step charge and under every naming-invariant family whose charge does not read the surcharges
(`Skeleton.Synchronization.diag_product_theory`). The product's surcharge is `1 + 2c` where the
grammar's is `c`, so a family that reads the surcharges and the components together sees other data.
The family here charges `1`, plus the surcharge, plus the number of other components that hold a
child; it satisfies the contract of a cost family. On `S → ⟨B⟩ | b`, with surcharges `0` and `1`,
and `B → c | c'`, the first entry of the row of `S` is `2/5` on the grammar and `4/9` on its product
with itself, at equal shares.

## Main definitions

* `ProductSurchargeFamilyWitness.family`: the family that adds the count of components to the step
  charge.
* `ProductSurchargeFamilyWitness.grammar`: the witness skeleton.

## Main results

* `ProductSurchargeFamilyWitness.satisfiesContract`: the family satisfies the contract.
* `ProductSurchargeFamilyWitness.chart_diag_product_ne`: the two rows, and that they differ.

## Modeling decisions

* **The count of components** is read off the component-spread charge `1/(1 + k)`
  (`ComponentSpreadWitness.charge`) as its inverse minus one.
* **The rule `B`** has two terminal productions, so that every rule of the skeleton has two.

## Scope

One family and one skeleton. The product is priced here at the family read afresh on it; the sum of
the factors' charges is another charge and is not treated.

## Tags

product, synchronisation, cost family, surcharge, components, witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ProductSurchargeFamilyWitness

open Skeleton Condensation

universe u

/-- **The family**: `1`, plus the surcharge, plus the number of distinct components, other than the
component of the rule, that hold a child of the production. -/
noncomputable def family : UniformCostFamily.{u} where
  family _ _ _ :=
    { charge := fun G R p => G.stepCharge R p + ((ComponentSpreadWitness.charge G R p)⁻¹ - 1) }

/-- The count of components that the family adds to the step charge is nonnegative. -/
theorem inv_charge_sub_one_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (R : V)
    (p : G.Production R) : 0 ≤ (ComponentSpreadWitness.charge G R p)⁻¹ - 1 := by
  rw [ComponentSpreadWitness.charge, one_div, inv_inv]
  simp

/-- **The family satisfies the contract of a cost family**: ticket, locality, naming invariance and
merge invariance. -/
theorem satisfiesContract : family.{u}.SatisfiesContract := by
  have h1 := UniformCostFamily.step_satisfiesContract.{u}
  have h2 := ComponentSpreadWitness.satisfiesContract.{u}
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ G s _ _
    refine IsPositiveCharge.isActiveCharge (fun R p => ?_) s
    exact add_pos_of_pos_of_nonneg (by
      change 0 < 1 + G.cost R p
      linarith [G.cost_nonneg R p]) (inv_charge_sub_one_nonneg G R p)
  · intro V _ _ V' _ _ G G' hG hG' R R' a p
    have e1 := h1.isLocal V V' G G' hG hG' R R' a p
    have e2 := h2.isLocal V V' G G' hG hG' R R' a p
    exact congrArg₂ (fun a b : ℝ => a + (b⁻¹ - 1)) e1 e2
  · intro V _ _ V' _ _ G G' s s' hG hG' e R p
    have e1 := h1.isNamingInvariant V V' G G' s s' hG hG' e R p
    have e2 := h2.isNamingInvariant V V' G G' s s' hG hG' e R p
    exact congrArg₂ (fun a b : ℝ => a + (b⁻¹ - 1)) e1 e2
  · intro V _ _ V' _ _ G G' s s' hG hG' μ hμ R p
    have e1 := h1.isMergeInvariant V V' G G' s s' hG hG' μ hμ R p
    have e2 := h2.isMergeInvariant V V' G G' s s' hG hG' μ hμ R p
    exact congrArg₂ (fun a b : ℝ => a + (b⁻¹ - 1)) e1 e2

/-- **The witness skeleton** `S → ⟨B⟩ | b`, `B → c | c'`: rule `0` is `S`, rule `1` is `B`; the
first production of `S` references `B` once, and the second carries surcharge `1`. -/
def grammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 1 then 1 else 0
  cost R p := if R = 0 ∧ p = 1 then 1 else 0
  cost_nonneg R p := by split_ifs <;> norm_num

/-- The multiplicities of the witness skeleton. -/
theorem grammar_mult (R p S : Fin 2) :
    grammar.mult R p S = if R = 0 ∧ p = 0 ∧ S = 1 then 1 else 0 := rfl

/-- The surcharges of the witness skeleton. -/
theorem grammar_cost (R p : Fin 2) : grammar.cost R p = if R = 0 ∧ p = 1 then 1 else 0 := rfl

/-- Every rule of the witness skeleton has two productions. -/
theorem grammar_n (R : Fin 2) : grammar.n R = 2 := rfl

/-- No rule of the witness skeleton reaches itself. -/
theorem grammar_isAcyclicComponent (R : Fin 2) : IsAcyclicComponent grammar R := by
  refine (isAcyclicComponent_iff_not_reach_self grammar R).2 ?_
  have h0 : ∀ {R p S : Fin 2}, grammar.mult R p S ≠ 0 → R = 0 ∧ S = 1 := by
    intro R p S h
    rw [grammar_mult] at h
    by_contra hc
    exact h (if_neg fun h' => hc ⟨h'.1, h'.2.2⟩)
  have key : ∀ {R S : Fin 2}, ReachByStep grammar R S → R = 0 ∧ S = 1 := by
    intro R S h
    induction h with
    | single h =>
      obtain ⟨p, hp⟩ := h
      exact h0 hp
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := h
      exact ⟨ih.1, (h0 hp).2⟩
  intro h
  exact absurd ((key h).1.symm.trans (key h).2) (by decide)

/-- Every rule of the witness skeleton is productive. -/
theorem grammar_productive : grammar.Productive := fun _ =>
  .step (1 : Fin 2) fun S h => absurd (by rw [grammar_mult]; simp) h

/-- **The witness skeleton is admissible** at the unit charge, from `S`. -/
theorem grammar_isAdmissibleGrammar : grammar.IsAdmissibleGrammar 0 grammar.unitCharge where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 2) trivial (by decide)
  productive := grammar_productive
  activeCharge := IsPositiveCharge.isActiveCharge (fun _ _ => one_pos) 0

/-- On the witness skeleton the count of components that the family adds to the step charge is `1`
at the production of `S` that references `B` and `0` elsewhere. -/
theorem inv_charge_sub_one (R p : Fin 2) :
    (ComponentSpreadWitness.charge grammar R p)⁻¹ - 1 = if R = 0 ∧ p = 0 then 1 else 0 := by
  refine (congrArg (fun x : ℝ => x⁻¹ - 1)
    (ComponentSpreadWitness.charge_of_forall_isAcyclicComponent grammar
      grammar_isAcyclicComponent R p)).trans ?_
  rw [one_div, inv_inv, add_sub_cancel_left]
  have h : (Finset.univ.filter fun S => grammar.mult R p S ≠ 0) =
      if R = 0 ∧ p = 0 then {1} else ∅ := by
    revert R p
    decide
  rw [h]
  split_ifs <;> simp

/-- The family's charge on the witness skeleton. -/
theorem family_charge_grammar (R p : Fin 2) :
    (family.family (Fin 2)).charge grammar R p =
      1 + (if R = 0 ∧ p = 1 then 1 else 0) + if R = 0 ∧ p = 0 then 1 else 0 :=
  congrArg (fun x => grammar.stepCharge R p + x) (inv_charge_sub_one R p)

/-- On the witness skeleton at equal shares, for a charge that is `a > 0` at the production of `S`
that references `B`, `c > 0` at the other production of `S` and `b > 0` on both productions of `B`,
the row of `S` at the production that references `B` is `c/(a + b + c)`. -/
theorem chart_equalShares {γ : grammar.ProdFun} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h00 : γ (0 : Fin 2) (0 : Fin 2) = a) (h01 : γ (0 : Fin 2) (1 : Fin 2) = c)
    (h1 : ∀ p, γ (1 : Fin 2) p = b) :
    grammar.chart γ grammar.equalShares (0 : Fin 2) (0 : Fin 2) = c / (a + b + c) := by
  have hγ : grammar.IsPositiveCharge γ := by
    intro R p
    change Fin 2 at p
    fin_cases R <;> fin_cases p
    · exact h00 ▸ ha
    · exact h01 ▸ hc
    · exact (h1 _) ▸ hb
    · exact (h1 _) ▸ hb
  set Γ : Fin 2 → ℝ := fun R => if R = 0 then 2 * (a + b) * c / (a + b + c) else b with hΓ
  have hfix : grammar.chargedLfp γ grammar.equalShares = Γ := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ (isShareVector_equalShares).1
      ⟨fun R => ?_, fun R => ?_⟩
    · fin_cases R
      · exact (by positivity : (0 : ℝ) ≤ 2 * (a + b) * c / (a + b + c))
      · exact hb.le
    · rw [chargedPhiAtShares, grammar_n]
      change (2 : ℕ) / ∑ p : Fin 2, 1 * (grammar.prodCharge γ Γ (R := R) p)⁻¹ = Γ R
      rw [Fin.sum_univ_two]
      fin_cases R
      · simp [prodCharge, grammar_mult, h00, h01, hΓ]
        field_simp
        ring
      · have h1' : ∀ p : Fin 2, grammar.prodCharge γ Γ (R := (1 : Fin 2)) p = b := fun p => by
          simpa [prodCharge, grammar_mult] using h1 p
        change (2 : ℕ) / (1 * (grammar.prodCharge γ Γ (R := (1 : Fin 2)) (0 : Fin 2))⁻¹ +
          1 * (grammar.prodCharge γ Γ (R := (1 : Fin 2)) (1 : Fin 2))⁻¹) = b
        rw [h1', h1']
        field_simp
        norm_num
  change 1 * grammar.chargedLfp γ grammar.equalShares 0 /
    ((2 : ℕ) * grammar.prodCharge γ (grammar.chargedLfp γ grammar.equalShares) (R := 0)
      (0 : Fin 2)) = _
  rw [hfix]
  simp [prodCharge, grammar_mult, h00, hΓ]
  field_simp

/-- **A family satisfying the contract that prices the product of a grammar with itself otherwise
than the grammar.** On the witness skeleton at equal shares, the row of the start at the production
that references `B` is `2/5` under the family's charge on the grammar and `4/9` under the family's
charge on the product of the grammar with itself along the identity, read across the renaming of the
two. So the product of an admissible grammar prices as the grammar under the naming-invariant
families whose charge does not read the surcharges (`Skeleton.Synchronization.diag_product_theory`),
and not under every family. -/
theorem chart_diag_product_ne :
    ∃ e : GrammarIso.Iso grammar ((Synchronization.diag grammar).product 0 0
        (Synchronization.diag_not_isProductRefused grammar grammar_productive 0)),
      e.vmap 0 = (Synchronization.diag grammar).productStart 0 0
        (Synchronization.diag_not_isProductRefused grammar grammar_productive 0) ∧
      grammar.chart ((family.family (Fin 2)).charge grammar) grammar.equalShares
        (0 : Fin 2) (0 : Fin 2) = 2 / 5 ∧
      ((Synchronization.diag grammar).product 0 0
        (Synchronization.diag_not_isProductRefused grammar grammar_productive 0)).chart
          ((family.family _).charge ((Synchronization.diag grammar).product 0 0
            (Synchronization.diag_not_isProductRefused grammar grammar_productive 0)))
          (equalShares _) (e.vmap 0) (e.emap 0 (0 : Fin 2)) = 4 / 9 := by
  obtain ⟨e, hs, hcost, -, -, hfam⟩ :=
    Synchronization.diag_product_theory grammar 0 _ grammar_isAdmissibleGrammar
  have hk := (hfam ComponentSpreadWitness.family
    ComponentSpreadWitness.satisfiesContract.isNamingInvariant (fun _ _ _ _ _ _ => rfl)).1
  refine ⟨e, hs, ?_, ?_⟩
  · rw [chart_equalShares (a := 2) (b := 1) (c := 2) two_pos one_pos two_pos]
    · norm_num
    · exact (family_charge_grammar 0 0).trans (by norm_num)
    · exact (family_charge_grammar 0 1).trans (by norm_num)
    · exact fun p => (family_charge_grammar 1 p).trans (by norm_num)
  · have hval : ∀ (R p : Fin 2), (family.family _).charge
        ((Synchronization.diag grammar).product 0 0
          (Synchronization.diag_not_isProductRefused grammar grammar_productive 0))
          (e.vmap R) (e.emap R p) =
        2 + 2 * (if R = 0 ∧ p = 1 then 1 else 0) + if R = 0 ∧ p = 0 then 1 else 0 := by
      intro R p
      have h1 := hcost R p
      have h2 := hk R p
      change ComponentSpreadWitness.charge _ (e.vmap R) (e.emap R p) =
        ComponentSpreadWitness.charge grammar R p at h2
      change 1 + Skeleton.cost _ (e.vmap R) (e.emap R p) +
        ((ComponentSpreadWitness.charge _ (e.vmap R) (e.emap R p))⁻¹ - 1) = _
      rw [h1, h2, inv_charge_sub_one, grammar_cost]
      ring
    refine (chart_comap e.vmap.injective (fun u q v => e.mult_eq u q v)
      (fun _ _ T _ => e.vmap.surjective T) _ _ 0 (0 : Fin 2)).symm.trans ?_
    refine (chart_equalShares (a := 3) (b := 2) (c := 4) (by norm_num) (by norm_num) (by norm_num)
      ?_ ?_ ?_).trans (by norm_num)
    · exact (hval 0 0).trans (by norm_num)
    · exact (hval 0 1).trans (by norm_num)
    · exact fun p => (hval 1 p).trans (by norm_num)

end ProductSurchargeFamilyWitness

end PricedGrammars
