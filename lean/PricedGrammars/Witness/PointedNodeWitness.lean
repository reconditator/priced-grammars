/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
import PricedGrammars.Pricing.PricedOutputCharacterization

/-!
# A uniform node of a drawn derivation is not visitation-weighted

On the two-rule skeleton `s → e | ⟨A⟩`, `A → a`, priced at the unit charge and equal shares, the
pointed law and the uniform node of a drawn derivation label the marked node differently.

## Main definitions

* `PointedNodeWitness.skeleton` — the skeleton on `Fin 2`: rule `s = 0` with the exit `0` and the
  reference `1` to `A = 1`, and rule `A = 1` with one terminal production.

## Main results

* `PointedNodeWitness.exists_pricedGrammar` — the pricing exists at the unit charge and equal
  shares.
* `PointedNodeWitness.pointed_node_witness` — at every such pricing: `Γ̄(A) = 1`, `Γ̄(s) = 4/3`,
  the row of `s` is `(2/3, 1/3)`, the tree-law visitation from `s` is `(1, 1/3)`, the expected size
  is `4/3`, the pointed law labels the marked node `(3/4, 1/4)`, and a uniform node of a drawn
  derivation is labelled `(5/6, 1/6)`.

## Modeling decisions

* **The probabilities are the output of the pricing.** The solved charge is the nonnegative fixed
  point of the charged operator at the unit charge and equal shares, and the row of `s` is read
  from it; no probability is chosen.
* **The derivations are not enumerated.** Every derivation from `s` has exactly one `s`-node and
  at most one `A`-node; with the tree-law visitation and the expected size from
  `PointedDerivations`, this is enough to evaluate every sum.

## Scope

One skeleton, one charge and one share vector: a labelled witness that the uniform-node label law
differs from the normalised tree-law visitation when the size varies. It says nothing about how
large the difference is elsewhere.

## Tags

witness, pointed derivation, uniform node, tree-law visitation, size-biased law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace PointedNodeWitness

open Skeleton

/-- **The pointed-node witness skeleton** `s → e | ⟨A⟩`, `A → a` on `Fin 2`: rule `s = 0` has the
exit `0` and the reference `1` to `A = 1`; rule `A = 1` has one terminal production `0`. -/
def skeleton : Skeleton (Fin 2) where
  Production R := Fin (![2, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if R = 0 ∧ S = 1 ∧ (((show Fin (![2, 1] R) from p) : ℕ) = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- A sum over the productions of `s` in the pointed-node witness skeleton is the sum of its exit
and its reference terms. -/
theorem sum_production_zero (f : skeleton.Production 0 → ℝ) : ∑ p, f p = f (0 : Fin 2) + f (1 : Fin
    2) :=
  Fin.sum_univ_two f

/-- The production charge of the exit of `s` in the pointed-node witness skeleton at the unit charge
is `1`. -/
theorem prodCharge_exit (x : Fin 2 → ℝ) :
    skeleton.prodCharge skeleton.unitCharge x (R := 0) (0 : Fin 2) = 1 := by
  simp [prodCharge, unitCharge, skeleton]

/-- The production charge of the reference of `s` to `A` in the pointed-node witness skeleton at the
unit charge is `1 + x(A)`. -/
theorem prodCharge_ref (x : Fin 2 → ℝ) :
    skeleton.prodCharge skeleton.unitCharge x (R := 0) (1 : Fin 2) = 1 + x 1 := by
  simp [prodCharge, unitCharge, skeleton]

/-- The production charge of the terminal production of `A` in the pointed-node witness skeleton at
the unit charge is `1`. -/
theorem prodCharge_term (x : Fin 2 → ℝ) (p : skeleton.Production 1) :
    skeleton.prodCharge skeleton.unitCharge x p = 1 := by
  simp [prodCharge, unitCharge, skeleton]

/-- The charged operator of the pointed-node witness skeleton at `s`, at the unit charge and equal
shares. -/
theorem chargedPhiAtShares_zero (x : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares x 0 =
      2 / (1 + (1 + x 1)⁻¹) := by
  have hn : skeleton.n 0 = 2 := rfl
  rw [chargedPhiAtShares, hn, sum_production_zero, prodCharge_exit, prodCharge_ref]
  simp [equalShares, unitCharge]

/-- The charged operator of the pointed-node witness skeleton at `A`, at the unit charge and equal
shares. -/
theorem chargedPhiAtShares_one (x : Fin 2 → ℝ) :
    skeleton.chargedPhiAtShares skeleton.unitCharge skeleton.equalShares x 1 = 1 := by
  have hn : skeleton.n 1 = 1 := rfl
  rw [chargedPhiAtShares]
  simp only [prodCharge_term, equalShares, unitCharge, inv_one, mul_one, Finset.sum_const,
    Finset.card_univ]
  rw [← Skeleton.n, hn]
  norm_num

/-- **The pricing exists** on the pointed-node witness skeleton at the unit charge and equal shares.
-/
theorem exists_pricedGrammar : ∃ P : skeleton.PricedGrammar,
    P.charge = skeleton.unitCharge ∧ P.shares = skeleton.equalShares := by
  refine ⟨⟨skeleton.unitCharge, skeleton.equalShares, ![4 / 3, 1], fun _ _ => one_pos,
    isShareVector_equalShares, ⟨fun R => by fin_cases R <;> norm_num, fun R => ?_⟩⟩, rfl, rfl⟩
  fin_cases R
  · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, chargedPhiAtShares_zero]
    norm_num
  · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, chargedPhiAtShares_one]
    rfl

/-- **The solved charges** of every pricing of the pointed-node witness skeleton at the unit charge
and equal shares: `Γ̄(A) = 1` and `Γ̄(s) = 4/3`. -/
theorem solvedCharge_eq (P : skeleton.PricedGrammar) (hc : P.charge = skeleton.unitCharge)
    (hs : P.shares = skeleton.equalShares) : P.solvedCharge 1 = 1 ∧ P.solvedCharge 0
        = 4 / 3 := by
  have h1 := P.isFixedPoint.2 1
  have h0 := P.isFixedPoint.2 0
  rw [hc, hs, chargedPhiAtShares_one] at h1
  rw [hc, hs, chargedPhiAtShares_zero, ← h1] at h0
  refine ⟨h1.symm, ?_⟩
  rw [← h0]
  norm_num

/-- **The row of `s`** at every pricing of the pointed-node witness skeleton at the unit charge and
equal shares is `(2/3, 1/3)`. -/
theorem output_eq (P : skeleton.PricedGrammar) (hc : P.charge = skeleton.unitCharge)
    (hs : P.shares = skeleton.equalShares) :
    P.output 0 (0 : Fin 2) = 2 / 3 ∧ P.output 0 (1 : Fin 2) = 1 / 3 := by
  obtain ⟨h1, h0⟩ := solvedCharge_eq P hc hs
  have hn : (skeleton.n 0 : ℝ) = 2 := by rw [show skeleton.n 0 = 2 from rfl]; norm_num
  constructor
  · refine (pricingOutput_apply skeleton P.charge P.shares P.solvedCharge 0 (0 : Fin 2)).trans ?_
    rw [hc, hs, prodCharge_exit, h0, hn]
    simp [equalShares, unitCharge]
    norm_num
  · refine (pricingOutput_apply skeleton P.charge P.shares P.solvedCharge 0 (1 : Fin 2)).trans ?_
    rw [hc, hs, prodCharge_ref, h0, h1, hn]
    simp [equalShares, unitCharge]
    norm_num

/-- A derivation from `A` in the pointed-node witness skeleton carries the single label `A`. -/
theorem labels_of_eq_one {S : Fin 2} (σ : skeleton.Derivation S) (hS : S = 1) :
    σ.labels = {S} := by
  cases σ with
  | node q ch =>
    subst hS
    have : IsEmpty (Σ T : Fin 2, Fin (skeleton.mult 1 q T)) :=
      ⟨fun c => (Fin.cast (show skeleton.mult 1 q c.1 = 0 by simp [skeleton]) c.2).elim0⟩
    simp [Derivation.labels_node]

/-- Every child of a node at `s` in the pointed-node witness skeleton is at `A`. -/
theorem fst_eq_one {p : skeleton.Production 0} (c : Σ T : Fin 2, Fin (skeleton.mult 0 p T)) :
    c.1 = 1 := by
  obtain ⟨T, i⟩ := c
  fin_cases T
  · exact (Fin.cast (show skeleton.mult 0 p 0 = 0 by simp [skeleton]) i).elim0
  · rfl

/-- **The labels of a derivation from `s`** in the pointed-node witness skeleton: exactly one
`s`-node and at most one `A`-node. -/
theorem visitCount_zero (τ : skeleton.Derivation 0) :
    τ.visitCount 0 = 1 ∧ τ.visitCount 1 ≤ 1 := by
  cases τ with
  | node p ch =>
    have hl : ∀ c : Σ T : Fin 2, Fin (skeleton.mult 0 p T), (ch c.1 c.2).labels = {1} :=
      fun c => by rw [labels_of_eq_one _ (fst_eq_one c), fst_eq_one c]
    simp only [Derivation.visitCount, Derivation.labels_node, Multiset.count_cons,
      Multiset.count_sum', hl]
    have hcard : Fintype.card (Σ T : Fin 2, Fin (skeleton.mult 0 p T)) ≤ 1 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, Fin.sum_univ_two]
      simp only [skeleton]
      split_ifs <;> simp_all
    simpa using hcard

/-- **A uniform node of a drawn derivation is not visitation-weighted.** On the pointed-node witness
skeleton `s → e | ⟨A⟩`, `A → a`, a pricing exists at the unit charge and equal shares, and at every
such pricing: `Γ̄(A) = 1`, `Γ̄(s) = 4/3`, the row of `s` is `(2/3, 1/3)`, the tree-law visitation
from `s` is `(1, 1/3)`, the expected size is `4/3`; the pointed law labels the marked node `s` and
`A` with probabilities `3/4` and `1/4`, while a uniform node of a derivation drawn from the law is
labelled `s` and `A` with probabilities `5/6` and `1/6`. -/
theorem pointed_node_witness :
    (∃ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge ∧ P.shares = skeleton.equalShares) ∧
    ∀ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge → P.shares = skeleton.equalShares →
      P.solvedCharge 1 = 1 ∧ P.solvedCharge 0 = 4 / 3 ∧
      P.output 0 (0 : Fin 2) = 2 / 3 ∧ P.output 0 (1 : Fin 2) = 1 / 3 ∧
      skeleton.treeLawVisitation P.output 0 0 = 1 ∧
      skeleton.treeLawVisitation P.output 0 1 = 1 / 3 ∧
      HasSum (fun τ : skeleton.Derivation 0 =>
        τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ)) (4 / 3) ∧
      HasSum (fun τ : skeleton.Derivation 0 =>
          τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) / (4 / 3) *
            ((τ.visitCount 0 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) (3 / 4) ∧
      HasSum (fun τ : skeleton.Derivation 0 =>
          τ.prob P.output * (DerivationLaw.nodeCount τ : ℝ) / (4 / 3) *
            ((τ.visitCount 1 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) (1 / 4) ∧
      HasSum (fun τ : skeleton.Derivation 0 =>
          τ.prob P.output * ((τ.visitCount 0 : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
        (5 / 6) ∧
      HasSum (fun τ : skeleton.Derivation 0 =>
          τ.prob P.output * ((τ.visitCount 1 : ℝ) / (DerivationLaw.nodeCount τ : ℝ)))
        (1 / 6) := by
  refine ⟨exists_pricedGrammar, fun P hc hs => ?_⟩
  obtain ⟨h1, h0⟩ := solvedCharge_eq P hc hs
  obtain ⟨ho0, ho1⟩ := output_eq P hc hs
  have hD : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hp := Skeleton.isProperLaw_of_isDrawnRows hD
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hD
  have hone := hasSum_prob_one hp hsub 0
  have hV1 := hasSum_prob_mul_visitCount hp hsub 0 1
  have hv0 : skeleton.treeLawVisitation P.output 0 0 = 1 := by
    refine (hasSum_prob_mul_visitCount hp hsub 0 0).unique ?_
    convert hone using 2 with τ
    rw [(visitCount_zero τ).1, Nat.cast_one, mul_one]
  have hsum : ∑ R, skeleton.treeLawVisitation P.output 0 R = 4 / 3 := by
    rw [sum_treeLawVisitation_eq_expectedCharge_unitCharge hp hsub 0, ← hc,
      PricedOutputCharacterization.expectedCharge_output P 0, h0]
  have hv1 : skeleton.treeLawVisitation P.output 0 1 = 1 / 3 := by
    rw [Fin.sum_univ_two, hv0] at hsum
    linarith
  have hN := hasSum_prob_mul_nodeCount hp hsub 0
  rw [hsum] at hN
  have hL := (pointed_label_law hp hsub 0).2
  rw [hsum] at hL
  have hsplit : ∀ τ : skeleton.Derivation 0,
      (DerivationLaw.nodeCount τ : ℝ) = 1 + (τ.visitCount 1 : ℝ) := fun τ => by
    rw [← sum_visitCount_eq_nodeCount τ, Fin.sum_univ_two,
      (visitCount_zero τ).1]
    push_cast
    ring
  have hU0 : (fun τ : skeleton.Derivation 0 =>
      τ.prob P.output * ((τ.visitCount 0 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) =
      fun τ => τ.prob P.output - τ.prob P.output * (τ.visitCount 1 : ℝ) / 2 := by
    funext τ
    rw [hsplit, (visitCount_zero τ).1]
    have hle := (visitCount_zero τ).2
    interval_cases (τ.visitCount 1) <;> push_cast <;> ring
  have hU1 : (fun τ : skeleton.Derivation 0 =>
      τ.prob P.output * ((τ.visitCount 1 : ℝ) / (DerivationLaw.nodeCount τ : ℝ))) =
      fun τ => τ.prob P.output * (τ.visitCount 1 : ℝ) / 2 := by
    funext τ
    rw [hsplit]
    have hle := (visitCount_zero τ).2
    interval_cases (τ.visitCount 1) <;> push_cast <;> ring
  refine ⟨h1, h0, ho0, ho1, hv0, hv1, hN, ?_, ?_, ?_, ?_⟩
  · rw [show (3 / 4 : ℝ) = 1 / (4 / 3) by norm_num, ← hv0]
    exact hL 0
  · rw [show (1 / 4 : ℝ) = 1 / 3 / (4 / 3) by norm_num, ← hv1]
    exact hL 1
  · rw [hU0, show (5 / 6 : ℝ) = 1 - 1 / 3 / 2 by norm_num, ← hv1]
    exact hone.sub (hV1.div_const 2)
  · rw [hU1, show (1 / 6 : ℝ) = 1 / 3 / 2 by norm_num, ← hv1]
    exact hV1.div_const 2

end PointedNodeWitness

end PricedGrammars
