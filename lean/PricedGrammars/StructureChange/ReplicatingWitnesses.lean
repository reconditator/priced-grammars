/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Two witnesses: annotating a rule moves the pricing

Replicating a rule by a set of values multiplies the productions that reference it. Two small
grammars show that this moves the pricing of the rules above the annotated one.

* **Equal shares move the pricing.** On `s → ⟨R⟩⟨R⟩ | b`, `R → a | a'` at the unit charge and
  equal shares, `P(b) = 3/4`. Give `R` two values: `s → ⟨R⟩⟨R⟩` has four replicas, and at the
  unit charge and equal shares of the replicated grammar `P(b) = 3/7`, the four replicas carrying
  `4/7` together.
* **The Diversity base moves the pricing.** On the acyclic chain `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`,
  `R → a | a'`, the Diversity field at `T` counts the derivations of `T`, three, and the base row
  of `s → ⟨T⟩` is `3/4`. Give `R` two values: the copy of `T` has five derivations, and the base
  row of the replica of `s → ⟨T⟩` is `5/6`.

So pricing the annotated grammar afresh, at equal shares or at the Diversity base, does not return
the pricing of the rules above the annotated rule; `LawRoundTripPricing` and
`ChangeEmphasisVanishing` read these two grammars.

## Main results

* `ReplicatingWitnesses.replicaPair_witness` — the equal-share witness.
* `ReplicatingWitnesses.replicaChain_witness` — the Diversity witness.

## Modeling decisions

* **The replicated grammar is priced through the base.** Its unit charge is the pulled-back unit
  charge and its equal shares are the refined shares of the shares proportional to the replica count
  (`ReplicatingPricing.tiedShareLift_replicaShares`), so the summed replica chart is a chart of the
  base grammar (`ReplicatingPricing.sum_chart_replicate`). The Diversity witness reads the Diversity
  field and rows as derivation counts on an acyclic part
  (`Skeleton.diversityExportVector_eq_natCard_of_isAcyclicBelow`).

## Scope

Two concrete grammars, each a labelled witness; no general claim is made here.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingWitnesses

open Skeleton ReplicatingDuplication ReplicatingPricing ReplicatingDerivationCount

/-! ### Equal shares move the pricing -/

/-- **The pair skeleton** `s → ⟨R⟩⟨R⟩ | b`, `R → a | a'`: rules `s = 0`, `R = 1`; production `0` of
`s` references `R` twice, every other production is terminal. -/
def replicaPairGraph : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The value sets of the pair skeleton: one value at `s`, two at `R`. -/
abbrev replicaPairValues (R : Fin 2) : Type := Fin (![0, 1] R + 1)

/-- The charged operator of the pair skeleton at a rule, written out at any charge and shares. -/
theorem replicaPair_chargedPhiAtShares (γ m : replicaPairGraph.ProdFun) (x : Fin 2
    → ℝ) (R : Fin 2) :
    replicaPairGraph.chargedPhiAtShares γ m x R =
      2 / (m R (0 : Fin 2) * (γ R (0 : Fin 2) + (if R = 0 then 2 else 0) * x 1)⁻¹ +
        m R (1 : Fin 2) * (γ R (1 : Fin 2))⁻¹) := by
  have hn : replicaPairGraph.n R = 2 := Fintype.card_fin 2
  change ((replicaPairGraph.n R : ℝ) /
    ∑ p : Fin 2, m R p * (replicaPairGraph.prodCharge γ x p)⁻¹) = _
  rw [hn, Fin.sum_univ_two]
  simp only [prodCharge, Fin.sum_univ_two]
  fin_cases R <;> simp [replicaPairGraph]

/-- The pricing output of the pair skeleton, written out at any charge, shares and values at the
rules. -/
theorem replicaPair_pricingOutput (γ m : replicaPairGraph.ProdFun) (x : Fin 2 → ℝ) (R : Fin 2)
    (p : Fin 2) :
    replicaPairGraph.pricingOutput γ m x R p =
      m R p * x R / (2 * (γ R p + (if R = 0 ∧ p = 0 then 2 else 0) * x 1)) := by
  have hn : replicaPairGraph.n R = 2 := Fintype.card_fin 2
  change m R p * x R / ((replicaPairGraph.n R : ℝ) * replicaPairGraph.prodCharge γ x p) = _
  rw [hn]
  simp only [prodCharge, Fin.sum_univ_two]
  fin_cases R <;> fin_cases p <;> simp [replicaPairGraph]

/-- Shares on the pair skeleton: `(a, b)` at `s`, `(1, 1)` at `R`. -/
def pairShares (a b : ℝ) : replicaPairGraph.ProdFun :=
  fun R (p : Fin 2) => if R = 0 then (if p = 0 then a else b) else 1

/-- The chart of the pair skeleton at the unit charge and shares `(a, b)` at `s`, `(1, 1)` at `R`,
is the pricing output there at the values `x₀` at `s` and `1` at `R`. Here `a` and `b` are positive,
and `x₀ = 2 / (a/3 + b)`. -/
theorem replicaPair_chart (a b x₀ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hfix : 2 / (a * (1 + 2)⁻¹ + b * 1⁻¹) = x₀) :
    replicaPairGraph.chart replicaPairGraph.unitCharge (pairShares a b) =
      replicaPairGraph.pricingOutput replicaPairGraph.unitCharge (pairShares a b) ![x₀, 1] := by
  have hx₀ : 0 ≤ x₀ := hfix ▸ by positivity
  rw [chart_eq]
  congr 1
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun R p => ?_) ⟨fun R => ?_, fun R => ?_⟩
  · simp only [pairShares]
    split_ifs
    · exact ha
    · exact hb
    · exact one_pos
  · fin_cases R <;> simp [hx₀]
  · rw [replicaPair_chargedPhiAtShares]
    fin_cases R
    · simpa [unitCharge, pairShares] using hfix
    · simp [pairShares]
      norm_num

/-- Equal shares on the pair skeleton are `(1, 1)` at `s` and `(1, 1)` at `R`. -/
theorem pair_equalShares : replicaPairGraph.equalShares = pairShares 1 1 := by
  funext R p
  simp only [equalShares, unitCharge, pairShares]
  split_ifs <;> rfl

/-- The shares proportional to the replica count on the pair skeleton with two values at `R`:
`(8/5, 2/5)` at `s`, `(1, 1)` at `R`. -/
theorem pair_replicaShares :
    replicaShares replicaPairGraph replicaPairValues = pairShares (8 / 5) (2 / 5) := by
  funext R p
  have hn : replicaPairGraph.n R = 2 := Fintype.card_fin 2
  unfold replicaShares
  rw [hn]
  change (2 : ℝ) * _ / ∑ p' : Fin 2, _ = _
  revert p
  change ∀ p : Fin 2, _
  intro p
  fin_cases R <;> fin_cases p <;>
    simp [pairShares, replicaPairGraph, Fin.sum_univ_two, Fin.prod_univ_two] <;> norm_num

/-- The chart of the pair skeleton at the unit charge and equal shares is the pricing output there
at the values `3/2` at `s` and `1` at `R`. -/
theorem pair_chart_equalShares :
    replicaPairGraph.chart replicaPairGraph.unitCharge replicaPairGraph.equalShares =
      replicaPairGraph.pricingOutput replicaPairGraph.unitCharge (pairShares 1 1) ![3 / 2, 1] := by
  rw [pair_equalShares]
  exact replicaPair_chart 1 1 (3 / 2) one_pos one_pos (by norm_num)

/-- The chart of the pair skeleton at the unit charge and the shares proportional to the replica
count, with two values at `R`, is the pricing output at the unit charge and the shares `(8/5, 2/5)`
at `s`, `(1, 1)` at `R`, at the values `15/7` at `s` and `1` at `R`. -/
theorem pair_chart_replicaShares :
    replicaPairGraph.chart replicaPairGraph.unitCharge
        (replicaShares replicaPairGraph replicaPairValues) =
      replicaPairGraph.pricingOutput replicaPairGraph.unitCharge (pairShares (8 / 5) (2 / 5))
        ![15 / 7, 1] := by
  rw [pair_replicaShares]
  exact replicaPair_chart (8 / 5) (2 / 5) (15 / 7) (by norm_num) (by norm_num) (by norm_num)

/-- **Equal shares move the pricing.** At the unit charge and equal shares, `P(b) = 3/4` on the pair
skeleton `s → ⟨R⟩⟨R⟩ | b`, `R → a | a'`; after giving `R` two values, the replicated grammar at its
own unit charge and equal shares gives `P(b) = 3/7` at the copy of `s`, and the four replicas of
`s → ⟨R⟩⟨R⟩` carry `4/7`. -/
theorem replicaPair_witness :
    replicaPairGraph.chart replicaPairGraph.unitCharge replicaPairGraph.equalShares 0
        (1 : Fin 2) = 3 / 4 ∧
    (∑ c : ValueTuple replicaPairGraph replicaPairValues (1 : Fin 2),
      (replicateGraph replicaPairGraph replicaPairValues).chart
        (replicateGraph replicaPairGraph replicaPairValues).unitCharge
        (replicateGraph replicaPairGraph replicaPairValues).equalShares
        ⟨0, 0⟩ ⟨(1 : Fin 2), c⟩) = 3 / 7 ∧
    (∑ c : ValueTuple replicaPairGraph replicaPairValues (0 : Fin 2),
      (replicateGraph replicaPairGraph replicaPairValues).chart
        (replicateGraph replicaPairGraph replicaPairValues).unitCharge
        (replicateGraph replicaPairGraph replicaPairValues).equalShares
        ⟨0, 0⟩ ⟨(0 : Fin 2), c⟩) = 4 / 7 := by
  have h1 := replicaPair_pricingOutput replicaPairGraph.unitCharge (pairShares 1 1) ![3 / 2, 1]
    0 1
  have h2 := replicaPair_pricingOutput replicaPairGraph.unitCharge (pairShares (8 / 5) (2 / 5))
    ![15 / 7, 1] 0 1
  have h3 := replicaPair_pricingOutput replicaPairGraph.unitCharge (pairShares (8 / 5) (2 / 5))
    ![15 / 7, 1] 0 0
  norm_num [pairShares, unitCharge] at h1 h2 h3
  exact ⟨(congrFun (congrFun pair_chart_equalShares 0) (1 : Fin 2)).trans h1,
    (sum_chart_equalShares_replicate replicaPairGraph replicaPairValues 0 0 (1 : Fin 2)).trans
      ((congrFun (congrFun pair_chart_replicaShares 0) (1 : Fin 2)).trans h2),
    (sum_chart_equalShares_replicate replicaPairGraph replicaPairValues 0 0 (0 : Fin 2)).trans
      ((congrFun (congrFun pair_chart_replicaShares 0) (0 : Fin 2)).trans h3)⟩

/-! ### The Diversity base moves the pricing -/

/-- The acyclic chain `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`, `R → a | a'`: rules `s = 0`, `T = 1`,
`R = 2`; production `0` of `s` and of `T` references the next rule, every other production is
terminal. -/
def replicaChainGraph : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R ≠ 2 ∧ p = 0 ∧ S.val = R.val + 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The value sets of the chain: one value at `s` and `T`, two at `R`. -/
abbrev replicaChainValues (R : Fin 3) : Type := Fin (![0, 0, 1] R + 1)

/-- The chain is acyclic: its rules are ranked by the distance to its end. -/
theorem chain_isAcyclic : replicaChainGraph.IsAcyclic := by
  refine ⟨fun R => 3 - R.val, fun R p S h => ?_⟩
  have key : ∀ q : Fin 2, replicaChainGraph.mult R q S ≠ 0 → R ≠ 2 ∧ S.val = R.val + 1 := by
    intro q hq
    by_contra hc
    exact hq (if_neg fun h' => hc ⟨h'.1, h'.2.2⟩)
  obtain ⟨hR, hS⟩ := key p h
  have : R.val < 2 := by
    rcases Nat.lt_or_ge R.val 2 with h' | h'
    · exact h'
    · exact absurd (Fin.ext (by omega)) hR
  change 3 - S.val < 3 - R.val
  omega

/-- The chain is productive: production `1` of every rule is terminal. -/
theorem chain_productive : replicaChainGraph.Productive := fun R =>
  .step (1 : Fin 2) fun S h => absurd (by
    change (if R ≠ 2 ∧ (1 : Fin 2) = 0 ∧ S.val = R.val + 1 then 1 else 0) = 0
    simp) h

/-- The chain has finitely many derivations from every rule. -/
theorem chain_finite (R : Fin 3) : Finite (replicaChainGraph.Derivation R) :=
  DerivationCount.finite_derivation_of_isAcyclic _ chain_isAcyclic R

/-- The derivation count of the chain at a rule, written out. -/
theorem chain_card (R : Fin 3) :
    Nat.card (replicaChainGraph.Derivation R) =
      ∑ p : Fin 2, ∏ S : Fin 3, Nat.card (replicaChainGraph.Derivation S) ^
        (if R ≠ 2 ∧ p = 0 ∧ S.val = R.val + 1 then 1 else 0) := by
  have := chain_finite
  exact natCard_derivation _

/-- **The derivation counts of the chain**: `2` at `R`, `3` at `T`, `4` at `s`. -/
theorem chain_card_values :
    Nat.card (replicaChainGraph.Derivation 2) = 2 ∧
      Nat.card (replicaChainGraph.Derivation 1) = 3 ∧
      Nat.card (replicaChainGraph.Derivation 0) = 4 := by
  have h2 : Nat.card (replicaChainGraph.Derivation 2) = 2 := by
    rw [chain_card]; simp
  have h1 : Nat.card (replicaChainGraph.Derivation 1) = 3 := by
    rw [chain_card]; simp [Fin.sum_univ_two, Fin.prod_univ_three, h2]
  have h0 : Nat.card (replicaChainGraph.Derivation 0) = 4 := by
    rw [chain_card]; simp [Fin.sum_univ_two, Fin.prod_univ_three, h1]
  exact ⟨h2, h1, h0⟩

/-- The replicated chain, with two values at `R`, has finitely many derivations from every copy. -/
theorem chainRep_finite (y : Σ R : Fin 3, replicaChainValues R) :
    Finite ((replicateGraph replicaChainGraph replicaChainValues).Derivation y) :=
  DerivationCount.finite_derivation_of_isAcyclic _
    (isAcyclic_replicate _ _ chain_isAcyclic) y

/-- The derivation count of the replicated chain at a copy, written out, given the common counts
of the copies below. -/
theorem chainRep_card (N : Fin 3 → ℕ) {R : Fin 3}
    (hN : ∀ y : (Σ S : Fin 3, replicaChainValues S),
      (∃ p : replicaChainGraph.Production R, replicaChainGraph.mult R p y.1 ≠ 0) →
        Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation y) = N y.1)
    (j : replicaChainValues R) :
    Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation ⟨R, j⟩) =
      ∑ p : Fin 2, (∏ S : Fin 3, Fintype.card (replicaChainValues S) ^
          (if R ≠ 2 ∧ p = 0 ∧ S.val = R.val + 1 then 1 else 0)) *
        ∏ S : Fin 3, N S ^ (if R ≠ 2 ∧ p = 0 ∧ S.val = R.val + 1 then 1 else 0) := by
  have := chainRep_finite
  exact natCard_derivation_replicate _ _ N hN j

/-- A reference of the chain from `R` lands at `R + 1`. -/
theorem chain_ref {R : Fin 3} {S : Fin 3} (h : ∃ p : replicaChainGraph.Production R,
    replicaChainGraph.mult R p S ≠ 0) : S.val = R.val + 1 := by
  obtain ⟨p, hp⟩ := h
  by_contra hc
  exact hp (if_neg fun h' => hc h'.2.2)

/-- **The derivation counts of the replicated chain**, with two values at `R`: `2` at each copy of
`R`, `5` at the copy of `T`, `6` at the copy of `s`. -/
theorem chainRep_card_values :
    (∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
        ⟨2, k⟩) = 2) ∧
      (∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
        ⟨1, k⟩) = 5) ∧
      ∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
        ⟨0, k⟩) = 6 := by
  have h2 : ∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
      ⟨2, k⟩) = 2 := fun k => by
    rw [chainRep_card (fun _ => 0) (fun y hy => absurd (chain_ref hy) (by omega)) k]
    simp
  have h1 : ∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
      ⟨1, k⟩) = 5 := fun k => by
    rw [chainRep_card (fun _ => 2) (fun y hy => by
      obtain ⟨S, k'⟩ := y
      have hS : S = 2 := Fin.ext (chain_ref hy)
      subst hS
      exact h2 k') k]
    simp [Fin.sum_univ_two, Fin.prod_univ_three]
  have h0 : ∀ k, Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation
      ⟨0, k⟩) = 6 := fun k => by
    rw [chainRep_card (fun _ => 5) (fun y hy => by
      obtain ⟨S, k'⟩ := y
      have hS : S = 1 := Fin.ext (chain_ref hy)
      subst hS
      exact h1 k') k]
    simp [Fin.sum_univ_two, Fin.prod_univ_three]
  exact ⟨h2, h1, h0⟩

/-- **The Diversity base moves the pricing.** On the chain `s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`,
`R → a | a'`, giving `R` two values raises the Diversity field at `T` from `3` to `5` and moves
the base row of `s → ⟨T⟩` from `3/4` to `5/6` (summed over its replicas). -/
theorem replicaChain_witness :
    replicaChainGraph.diversityExportVector 1 = 3 ∧
    (replicateGraph replicaChainGraph replicaChainValues).diversityExportVector ⟨1, 0⟩ = 5 ∧
    replicaChainGraph.diversityBase.rows 0 (0 : Fin 2) = 3 / 4 ∧
    (∑ c : ValueTuple replicaChainGraph replicaChainValues (0 : Fin 2),
      (replicateGraph replicaChainGraph replicaChainValues).diversityBase.rows ⟨0, 0⟩
        ⟨(0 : Fin 2), c⟩) = 5 / 6 := by
  have hA := isAcyclicBelow_of_isAcyclic _ chain_isAcyclic chain_productive
  have hA' := isAcyclicBelow_of_isAcyclic _
    (isAcyclic_replicate _ replicaChainValues chain_isAcyclic)
    (productive_replicate _ replicaChainValues chain_productive)
  have hP' := productive_replicate _ replicaChainValues chain_productive
  obtain ⟨h2, h1, h0⟩ := chain_card_values
  obtain ⟨h2', h1', h0'⟩ := chainRep_card_values
  have := chain_finite
  have := chainRep_finite
  have hroot : Nat.card {τ : replicaChainGraph.Derivation 0 //
      ∃ ch, τ = Derivation.node (0 : Fin 2) ch} = 3 := by
    refine (natCard_rootedDeriv _ _).trans ?_
    change ∏ S : Fin 3, Nat.card (replicaChainGraph.Derivation S) ^
      (if (0 : Fin 3) ≠ 2 ∧ (0 : Fin 2) = 0 ∧ S.val = (0 : Fin 3).val + 1 then 1 else 0) = 3
    simp [Fin.prod_univ_three, h1]
  have hroot' : ∀ c : ValueTuple replicaChainGraph replicaChainValues (0 : Fin 2),
      Nat.card {τ : (replicateGraph replicaChainGraph replicaChainValues).Derivation ⟨0, 0⟩ //
        ∃ ch, τ = Derivation.node (⟨(0 : Fin 2), c⟩ :
          (replicateGraph replicaChainGraph replicaChainValues).Production ⟨0, 0⟩) ch} = 5 := by
    intro c
    have hN : ∀ y : (Σ S : Fin 3, replicaChainValues S),
        (∃ p : replicaChainGraph.Production 0, replicaChainGraph.mult 0 p y.1 ≠ 0) →
          Nat.card ((replicateGraph replicaChainGraph replicaChainValues).Derivation y) =
            (fun _ => 5) y.1 := fun y hy => by
      obtain ⟨S, k'⟩ := y
      have hS : S = 1 := Fin.ext (chain_ref hy)
      subst hS
      exact h1' k'
    have key := natCard_rootedDeriv_replicate replicaChainGraph replicaChainValues
      (fun _ => 5) hN 0 (0 : Fin 2) c
    refine key.trans ?_
    change ∏ S : Fin 3, 5 ^
      (if (0 : Fin 3) ≠ 2 ∧ (0 : Fin 2) = 0 ∧ S.val = (0 : Fin 3).val + 1 then 1 else 0) = 5
    simp [Fin.prod_univ_three]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diversityExportVector_eq_natCard_of_isAcyclicBelow _ chain_productive (hA 1),
        h1]
    norm_num
  · rw [diversityExportVector_eq_natCard_of_isAcyclicBelow _ hP' (hA' ⟨1, 0⟩), h1' 0]
    norm_num
  · refine (diversityBase_rows_eq_card_div_of_isAcyclicBelow _ chain_productive
      (hA 0) (0 : Fin 2)).trans ?_
    rw [hroot, h0]
    norm_num
  · have hrow : ∀ c : ValueTuple replicaChainGraph replicaChainValues (0 : Fin 2),
        (replicateGraph replicaChainGraph replicaChainValues).diversityBase.rows ⟨0, 0⟩
          ⟨(0 : Fin 2), c⟩ = 5 / 6 := by
      intro c
      refine (diversityBase_rows_eq_card_div_of_isAcyclicBelow _ hP' (hA' ⟨0, 0⟩) _).trans ?_
      rw [hroot' c, h0' 0]
      norm_num
    have hq : Fintype.card (ValueTuple replicaChainGraph replicaChainValues (R := 0)
        (0 : Fin 2)) = 1 := by
      refine (card_valueTuple _ _ _).trans ?_
      change ∏ S : Fin 3, Fintype.card (replicaChainValues S) ^
        (if (0 : Fin 3) ≠ 2 ∧ (0 : Fin 2) = 0 ∧ S.val = (0 : Fin 3).val + 1 then 1 else 0) = 1
      simp [Fin.prod_univ_three]
    rw [Finset.sum_congr rfl fun c _ => hrow c, Finset.sum_const, Finset.card_univ, hq, one_smul]

end ReplicatingWitnesses

end PricedGrammars
