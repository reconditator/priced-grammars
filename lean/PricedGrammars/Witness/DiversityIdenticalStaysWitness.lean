/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Diversity.DiversityLevelFairness
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversitySingleRule
import PricedGrammars.Diversity.DiversityTicket

/-!
# Two identical stays keep level fairness: the witness `A → ⟨A⟩ | ⟨A⟩ | a`

On the one-rule skeleton `A → ⟨A⟩ | ⟨A⟩ | a` (two identical stays, one exit, every cost zero),
computed at the Diversity base: the component of `A` is `{A}`, cyclic, with nothing below it; the
base solved charge solves `3/Γ̄ = 2/(1 + Γ̄) + 1`, so `Γ̄_D(A) = √3`; a derivation is a chain of
stays closed by the exit, so there are `2^j` derivations with `j` stays; and, both stays having
the same stay factor, all of them have one base probability.

It attains the equal-factor case of the level-fairness criterion
`Skeleton.diversityBase_levelFair_iff` with two stays rather than one.

## Main definitions

* `Skeleton.IdenticalStaysWitness.identicalStays` — the skeleton `A → ⟨A⟩ | ⟨A⟩ | a`.
* `Skeleton.IdenticalStaysWitness.chainDeriv` — the derivation applying a list of stays in
  order, then the exit.

## Main results

* `Skeleton.IdenticalStaysWitness.identicalStays_solvedCharge` — `Γ̄_D(A) = √3`.
* `Skeleton.IdenticalStaysWitness.natCard_stayCount_eq` — for every `j`, exactly `2^j`
  derivations from `A` have stay count `j`.
* `Skeleton.IdenticalStaysWitness.identicalStays_levelFair` — derivations from `A` with
  equal stay counts have equal base probabilities.
* `Skeleton.IdenticalStaysWitness.identicalStays_not_isAcyclicComponent` — the component of
  `A` is cyclic (it is `{A}`, with nothing cyclic strictly below, by
  `Condensation.component_eq_singleton_of_fin_one` and
  `Condensation.isAcyclicStrictlyBelow_of_fin_one`).

## Modeling decisions

* **Pricing coordinates only.** The probabilities are the rows of the Diversity base (Diversity
  field, equal shares); the solved charge is identified from the fixed-point equation of the
  base, and level fairness from the stay factors of the single-rule factorisation
  (`Skeleton.diversityBase_levelFair_iff`).
* **Counting by a bijection.** The derivations with `j` stays are put in bijection with the
  lists of size `j` over the two stays, by `chainDeriv`.

## Scope

One explicit skeleton: a witness that a component with two stays can still be level fair when the
stays have equal factors. Nothing general is claimed here beyond the statements cited.

## Tags

witness, Diversity base, level fairness, stay count
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace IdenticalStaysWitness

/-- The skeleton `A → ⟨A⟩ | ⟨A⟩ | a`: one rule; productions `0` and `1` are the two identical
stays `⟨A⟩`, production `2` is the exit `a`. -/
abbrev identicalStays : Skeleton (Fin 1) where
  Production := fun _ => Fin 3
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun _ p _ => if p.val < 2 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- Each stay of `A → ⟨A⟩ | ⟨A⟩ | a` references the rule once. -/
theorem identicalStays_mult_stay (R U : Fin 1) (b : Fin 2) :
    identicalStays.mult R (Fin.castSucc b : Fin 3) U = 1 :=
  if_pos b.isLt

/-- The skeleton `A → ⟨A⟩ | ⟨A⟩ | a` is productive. -/
theorem identicalStays_productive : identicalStays.Productive := fun _ =>
  .step (2 : Fin 3) fun _ h => absurd rfl h

/-- The derivation that applies the stays listed, in order, and then the exit, in
`A → ⟨A⟩ | ⟨A⟩ | a`. -/
def chainDeriv (R : Fin 1) : List (Fin 2) → identicalStays.Derivation R
  | [] => childlessDeriv (G := identicalStays) (2 : Fin 3) (fun _ => rfl)
  | b :: l => singleChildDeriv (G := identicalStays) (S := R) (Fin.castSucc b : Fin 3)
      (fun U hU => absurd (Subsingleton.elim U R) hU) (chainDeriv R l)

/-- The stay count of `chainDeriv R l` in `A → ⟨A⟩ | ⟨A⟩ | a` is the length of `l`. -/
theorem stayCount_chainDeriv (R : Fin 1) (l : List (Fin 2)) :
    identicalStays.stayCount (chainDeriv R l) = l.length := by
  induction l with
  | nil =>
    rw [chainDeriv, childlessDeriv, stayCount_node]
    have : IsEmpty (Σ U : Fin 1, Fin (identicalStays.mult R (2 : Fin 3) U)) :=
      ⟨fun c => (Fin.cast (rfl : identicalStays.mult R (2 : Fin 3) c.1 = 0) c.2).elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      if_neg (by rw [Condensation.isStay_iff_of_fin_one]; simp)]
    rfl
  | cons b l ih =>
    rw [chainDeriv, singleChildDeriv, stayCount_node, Fintype.sum_eq_single
      ⟨R, ⟨0, by rw [identicalStays_mult_stay]; omega⟩⟩ fun c hc => absurd
        (eq_single_occurrence (fun U hU => absurd (Subsingleton.elim U R) hU)
          (identicalStays_mult_stay R R b) c) hc,
      if_pos ((Condensation.isStay_iff_of_fin_one _ _ _).2
        (by rw [identicalStays_mult_stay]; omega))]
    simp [ih, add_comm]

/-- Every derivation of `A → ⟨A⟩ | ⟨A⟩ | a` is a chain of stays closed by the exit. -/
theorem exists_chainDeriv_eq {R : Fin 1} (τ : identicalStays.Derivation R) :
    ∃ l, chainDeriv R l = τ := by
  induction τ with
  | @node R p ch ih =>
    have hR : ∀ U : Fin 1, U ≠ R → identicalStays.mult R p U = 0 :=
      fun U hU => absurd (Subsingleton.elim U R) hU
    fin_cases p
    · obtain ⟨l, hl⟩ := ih R ⟨0, by simp⟩
      refine ⟨0 :: l, ?_⟩
      rw [node_eq_singleChildDeriv _ hR (by simp) ch, ← hl]
      rfl
    · obtain ⟨l, hl⟩ := ih R ⟨0, by simp⟩
      refine ⟨1 :: l, ?_⟩
      rw [node_eq_singleChildDeriv _ hR (by simp) ch, ← hl]
      rfl
    · exact ⟨[], (node_eq_childlessDeriv _ (fun _ => rfl) ch).symm⟩

/-- Distinct lists of stays give distinct derivations of `A → ⟨A⟩ | ⟨A⟩ | a`. -/
theorem chainDeriv_injective (R : Fin 1) : Function.Injective (chainDeriv R) := by
  intro l l' h
  have hlen := congrArg identicalStays.stayCount h
  rw [stayCount_chainDeriv, stayCount_chainDeriv] at hlen
  induction l generalizing l' with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons b l ih =>
    cases l' with
    | nil => exact absurd hlen (by simp)
    | cons b' l' =>
      obtain ⟨hp, hch⟩ := Derivation.node.inj h
      have hb : b = b' := Fin.castSucc_injective _ hp
      subst hb
      have hc := congrFun (congrFun (eq_of_heq hch) R)
        ⟨0, by rw [identicalStays_mult_stay]; omega⟩
      simp only [dite_true] at hc
      rw [ih hc (by simpa using hlen)]

/-- **The count**: there are `2^j` derivations from `A` with `j` stays in `A → ⟨A⟩ | ⟨A⟩ | a`. -/
theorem natCard_stayCount_eq (j : ℕ) :
    Nat.card {τ : identicalStays.Derivation 0 // identicalStays.stayCount τ = j} = 2 ^ j := by
  let e : List.Vector (Fin 2) j ≃
      {τ : identicalStays.Derivation 0 // identicalStays.stayCount τ = j} :=
    Equiv.ofBijective (fun l => ⟨chainDeriv 0 l.1, by rw [stayCount_chainDeriv, l.2]⟩)
      ⟨fun l l' h => Subtype.ext (chainDeriv_injective 0 (congrArg Subtype.val h)),
        fun τ => by
          obtain ⟨l, hl⟩ := exists_chainDeriv_eq τ.1
          refine ⟨⟨l, ?_⟩, Subtype.ext hl⟩
          rw [← stayCount_chainDeriv 0 l, hl, τ.2]⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, card_vector, Fintype.card_fin]

/-- **The solved charge of `A → ⟨A⟩ | ⟨A⟩ | a` at the Diversity base is `√3`**, the positive root of
`3/Γ̄ = 2/(1 + Γ̄) + 1`. -/
theorem identicalStays_solvedCharge :
    identicalStays.diversityBase.solvedCharge 0 = Real.sqrt 3 := by
  have h := identicalStays.diversityBase_solvedCharge_mul_sum_inv_of_fin_one
    identicalStays_productive 0
  have hΓ := (identicalStays.diversityChargedLfp_isNonnegFixedPoint_and_pos
    identicalStays_productive identicalStays.diversityExportVector_pos
    identicalStays.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  change _ * ∑ p : Fin 3, _ = _ at h
  rw [Fin.sum_univ_three] at h
  have hn : (identicalStays.n 0 : ℝ) = 3 := by simp [Skeleton.n]
  rw [hn] at h
  set Γ := identicalStays.diversityBase.solvedCharge 0
  have hsq : Γ ^ 2 = 3 := by
    simp at h
    field_simp at h
    nlinarith
  rw [← hsq, Real.sqrt_sq hΓ.le]

/-- **Level fairness**: derivations from `A` with the same stay count in `A → ⟨A⟩ | ⟨A⟩ | a` have
the same Diversity base probability, both stays having the same stay factor. -/
theorem identicalStays_levelFair (j : ℕ) (τ τ' : identicalStays.Derivation 0)
    (hτ : identicalStays.stayCount τ = j) (hτ' : identicalStays.stayCount τ' = j) :
    τ.prob identicalStays.diversityBase.rows = τ'.prob identicalStays.diversityBase.rows := by
  have hone : ∀ q : identicalStays.Production 0, Condensation.IsStay identicalStays 0 q →
      identicalStays.mult 0 q 0 = 1 := fun q hq => by
    rw [Condensation.isStay_iff_of_fin_one] at hq
    dsimp only at hq ⊢
    split_ifs at hq ⊢ <;> simp_all
  refine (identicalStays.diversityBase_levelFair_iff identicalStays_productive 0
    (Condensation.isAcyclicStrictlyBelow_of_fin_one _ 0)
    (Condensation.component_eq_singleton_of_fin_one _ 0)).2 (fun s s' hs hs' => ?_) j τ τ' hτ hτ'
  rw [Condensation.stayMult_eq_of_fin_one, Condensation.stayMult_eq_of_fin_one,
    stayGain_diversityExportVector_of_fin_one, stayGain_diversityExportVector_of_fin_one, hone s hs,
    hone s' hs']

/-- The component of `A` in `A → ⟨A⟩ | ⟨A⟩ | a` is cyclic: the stays reference `A` from `A`. -/
theorem identicalStays_not_isAcyclicComponent :
    ¬ Condensation.IsAcyclicComponent identicalStays 0 :=
  (Condensation.not_isAcyclicComponent_iff_of_fin_one _ 0).2 ⟨(0 : Fin 3), by simp⟩

end IdenticalStaysWitness

end Skeleton

end PricedGrammars
