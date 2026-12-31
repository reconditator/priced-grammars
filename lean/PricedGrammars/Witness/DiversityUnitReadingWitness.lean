/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.Diversity.DiversityPricing
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.DerivationLaw.Enumeration.DerivationCardinals
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.Diversity.DiversityUnitReading
import PricedGrammars.StructureChange.ReplicatingDerivationCount

/-!
# Witnesses: equal sizes and equal totals are different conditions

Whether the Diversity base agrees with the unit charge's equal-share pricing on an acyclic part is
decided by the total size carried by each production (the sizes of the derivations rooted at it,
summed), not by the sizes of single derivations. Two small grammars show that neither condition
implies the other.

They guard the criterion `Skeleton.diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow`,
which reads equal totals: equal sizes neither suffice for agreement nor are needed for it.

## Main results

* `Skeleton.nodeCount_node_eq_of_const`, `Skeleton.nodeCount_eq_of_forall_production`,
  `Skeleton.tsum_nodeCount_rooted_of_const` — sizes and totals read off fixed reference
  sizes.
* On `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b`, acyclic below `R`
  (`Skeleton.UnitReadingWitness.equalSizes_isAcyclicBelow`):
  `Skeleton.UnitReadingWitness.equalSizes_nodeCount` — every derivation from `R` has size
  two; `Skeleton.UnitReadingWitness.equalSizes_total_zero`,
  `Skeleton.UnitReadingWitness.equalSizes_total_one` — the totals through `⟨A⟩` and `⟨B⟩`
  are four and two; `Skeleton.UnitReadingWitness.equalSizes_not_rows_eq_chart` — the base
  does not agree with the unit charge's equal-share pricing.
* On `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`, `D → d`, `B → b | b′`, acyclic below `R`
  (`Skeleton.UnitReadingWitness.equalTotals_isAcyclicBelow`):
  `Skeleton.UnitReadingWitness.equalTotals_nodeCount_zero`,
  `Skeleton.UnitReadingWitness.equalTotals_nodeCount_zero_one` — the derivations through
  `⟨A⟩` have size four and those through `⟨B⟩` size two;
  `Skeleton.UnitReadingWitness.equalTotals_total_zero`,
  `Skeleton.UnitReadingWitness.equalTotals_total_one` — both totals are four;
  `Skeleton.UnitReadingWitness.equalTotals_rows_eq_chart` — the base agrees with the unit
  charge's equal-share pricing on the reach of `R`.

## Modeling decisions

* **Size is the node count.** A size is the number of production applications of a derivation.
* **Agreement through the criterion.** Agreement and disagreement are read through
  `diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow`, so no row is computed by hand.

## Scope

These are witnesses: two hand-built acyclic grammars showing that equal derivation sizes are neither
sufficient nor necessary for the agreement read by
`Skeleton.diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow`; apart from the three size
lemmas, nothing here is a result about every admissible grammar.

## Tags

witness, Diversity base, unit charge, total size
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The size of a derivation whose references have fixed sizes.** If every derivation from each
reference `U` of `p` has size `k U`, the derivation rooted at `p` has size
`1 + Σ_U c_p(U)·k U`. -/
theorem nodeCount_node_eq_of_const {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : V → ℕ)
    (hk : ∀ U, G.mult R p U ≠ 0 → ∀ σ : G.Derivation U, nodeCount σ = k U) :
    nodeCount (Derivation.node p ch) = 1 + ∑ U, G.mult R p U * k U := by
  rw [nodeCount_node, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_congr rfl fun i _ => hk U (Nat.pos_iff_ne_zero.mp i.pos) (ch U i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Every derivation from a rule has the same size** when every production of the rule has
references of fixed sizes adding up to the same total. -/
theorem nodeCount_eq_of_forall_production {S : V} (k : V → ℕ) (c : ℕ)
    (hk : ∀ q : G.Production S, ∀ U, G.mult S q U ≠ 0 → ∀ σ : G.Derivation U, nodeCount σ = k U)
    (hc : ∀ q : G.Production S, 1 + ∑ U, G.mult S q U * k U = c) (σ : G.Derivation S) :
    nodeCount σ = c := by
  cases σ with
  | node q ch => rw [G.nodeCount_node_eq_of_const q ch k (hk q), hc q]

/-- **The total size through a production of fixed-size derivations** is the size times the
number of derivations rooted at the production. -/
theorem tsum_nodeCount_rooted_of_const {R : V} (p : G.Production R) (k : ℕ)
    (hk : ∀ τ : G.Derivation R, (∃ ch, τ = Derivation.node p ch) → nodeCount τ = k) :
    ∑' τ : {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch}, (nodeCount τ.1 : ℝ) =
      Nat.card {τ : G.Derivation R // ∃ ch, τ = Derivation.node p ch} * k := by
  rw [tsum_congr fun τ => by rw [hk τ.1 τ.2], tsum_const, nsmul_eq_mul]

namespace UnitReadingWitness

/-- WITNESS grammar, equal sizes: `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b` — rule `0` is `R`
(production `0` is `⟨A⟩`, production `1` is `⟨B⟩`), rule `1` is `A`, rule `2` is `B`. -/
abbrev equalSizes : Skeleton (Fin 3) where
  Production := fun R => Fin (if R = 2 then 1 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ ((p.val = 0 ∧ S = 1) ∨ (p.val = 1 ∧ S = 2)) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The equal-sizes grammar is ranked: `R` above `A` and `B`. -/
theorem equalSizes_isAcyclic : equalSizes.IsAcyclic := by
  refine ⟨fun R => if R = 0 then 1 else 0, fun R p S h => ?_⟩
  fin_cases R <;> fin_cases S <;> simp_all

/-- The equal-sizes grammar is productive. -/
theorem equalSizes_productive : equalSizes.Productive :=
  productive_of_isAcyclic _ equalSizes_isAcyclic

/-- Every rule of the equal-sizes grammar has finitely many derivations. -/
instance equalSizes_finite (S : Fin 3) : Finite (equalSizes.Derivation S) :=
  DerivationCount.finite_derivation_of_isAcyclic _ equalSizes_isAcyclic S

/-- In the equal-sizes grammar a derivation from `A` or `B` applies one production. -/
theorem equalSizes_nodeCount_leaf {S : Fin 3} (hS : S ≠ 0) (σ : equalSizes.Derivation S) :
    nodeCount σ = 1 :=
  nodeCount_eq_of_forall_production _ (fun _ => 0) 1
    (fun q U h => absurd (by simp [hS]) h) (fun q => by simp) σ

/-- In the equal-sizes grammar every derivation from `R` applies two productions. -/
theorem equalSizes_nodeCount (τ : equalSizes.Derivation 0) : nodeCount τ = 2 := by
  refine nodeCount_eq_of_forall_production _ (fun _ => 1) 2
    (fun q U h σ => equalSizes_nodeCount_leaf (fun hU => h (by simp [hU])) σ) (fun q => ?_) τ
  fin_cases q <;> simp

/-- In the equal-sizes grammar `A` has two derivations. -/
theorem equalSizes_card_one : Nat.card (equalSizes.Derivation 1) = 2 := by
  rw [natCard_derivation _]
  simp

/-- In the equal-sizes grammar `B` has one derivation. -/
theorem equalSizes_card_two : Nat.card (equalSizes.Derivation 2) = 1 := by
  rw [natCard_derivation _]
  simp

/-- The total size through `⟨A⟩` in the equal-sizes grammar is four. -/
theorem equalSizes_total_zero :
    ∑' τ : {τ : equalSizes.Derivation 0 //
        ∃ ch, τ = Derivation.node (0 : equalSizes.Production 0) ch}, (nodeCount τ.1 : ℝ) = 4 := by
  rw [tsum_nodeCount_rooted_of_const _ _ 2 fun τ _ => equalSizes_nodeCount τ,
    natCard_rootedDeriv]
  simp [equalSizes_card_one]
  norm_num

/-- The total size through `⟨B⟩` in the equal-sizes grammar is two. -/
theorem equalSizes_total_one :
    ∑' τ : {τ : equalSizes.Derivation 0 //
        ∃ ch, τ = Derivation.node (1 : equalSizes.Production 0) ch}, (nodeCount τ.1 : ℝ) = 2 := by
  rw [tsum_nodeCount_rooted_of_const _ _ 2 fun τ _ => equalSizes_nodeCount τ,
    natCard_rootedDeriv]
  simp [equalSizes_card_two]

/-- The equal-sizes grammar is acyclic below `R`. -/
theorem equalSizes_isAcyclicBelow : Condensation.IsAcyclicBelow equalSizes 0 :=
  isAcyclicBelow_of_isAcyclic _ equalSizes_isAcyclic equalSizes_productive 0

/-- **Equal sizes do not give agreement.** On `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b`, every
derivation from `R` has size two (`equalSizes_nodeCount`), yet the Diversity base's rows differ
from the unit charge's equal-share pricing somewhere on the reach of `R`. -/
theorem equalSizes_not_rows_eq_chart :
    ¬ ∀ T ∈ Condensation.downClosure equalSizes 0, ∀ p : equalSizes.Production T,
        equalSizes.diversityBase.rows T p =
          equalSizes.chart equalSizes.unitCharge equalSizes.equalShares T p := by
  intro h
  rw [diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow _ equalSizes_productive
    0 equalSizes_isAcyclicBelow] at h
  have h01 := h 0 ((Condensation.mem_downClosure _ 0 0).mpr (Or.inl rfl)) 0 1
  rw [equalSizes_total_zero, equalSizes_total_one] at h01
  norm_num at h01

/-- WITNESS grammar, equal totals: `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`, `D → d`, `B → b | b′` —
rule `0` is `R` (production `0` is `⟨A⟩`, production `1` is `⟨B⟩`), rule `1` is `A`, rule `2` is
`B`, rule `3` is `C`, rule `4` is `D`. -/
abbrev equalTotals : Skeleton (Fin 5) where
  Production := fun R => Fin (if R = 0 ∨ R = 2 then 2 else 1)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if (R = 0 ∧ ((p.val = 0 ∧ S = 1) ∨ (p.val = 1 ∧ S = 2))) ∨ (R = 1 ∧ S = 3) ∨
        (R = 3 ∧ S = 4) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The equal-totals grammar is ranked. -/
theorem equalTotals_isAcyclic : equalTotals.IsAcyclic := by
  refine ⟨![3, 2, 0, 1, 0], fun R p S h => ?_⟩
  fin_cases R <;> fin_cases S <;> simp_all

/-- The equal-totals grammar is productive. -/
theorem equalTotals_productive : equalTotals.Productive :=
  productive_of_isAcyclic _ equalTotals_isAcyclic

/-- Every rule of the equal-totals grammar has finitely many derivations. -/
instance equalTotals_finite (S : Fin 5) : Finite (equalTotals.Derivation S) :=
  DerivationCount.finite_derivation_of_isAcyclic _ equalTotals_isAcyclic S

/-- In the equal-totals grammar a derivation from `D` applies one production. -/
theorem equalTotals_nodeCount_four (σ : equalTotals.Derivation 4) : nodeCount σ = 1 :=
  nodeCount_eq_of_forall_production _ (fun _ => 0) 1
    (fun q U h => absurd (by simp) h) (fun q => by simp) σ

/-- In the equal-totals grammar a derivation from `B` applies one production. -/
theorem equalTotals_nodeCount_two (σ : equalTotals.Derivation 2) : nodeCount σ = 1 :=
  nodeCount_eq_of_forall_production _ (fun _ => 0) 1
    (fun q U h => absurd (by simp) h) (fun q => by simp) σ

/-- In the equal-totals grammar a derivation from `C` applies two productions. -/
theorem equalTotals_nodeCount_three (σ : equalTotals.Derivation 3) : nodeCount σ = 2 := by
  refine nodeCount_eq_of_forall_production _ (fun _ => 1) 2
    (fun q U h σ => ?_) (fun q => by fin_cases q; simp) σ
  obtain rfl : U = 4 := by simpa using h
  exact equalTotals_nodeCount_four σ

/-- In the equal-totals grammar a derivation from `A` applies three productions. -/
theorem equalTotals_nodeCount_one (σ : equalTotals.Derivation 1) : nodeCount σ = 3 := by
  refine nodeCount_eq_of_forall_production _ (fun _ => 2) 3
    (fun q U h σ => ?_) (fun q => by fin_cases q; simp) σ
  obtain rfl : U = 3 := by simpa using h
  exact equalTotals_nodeCount_three σ

/-- In the equal-totals grammar a derivation from `R` through `⟨A⟩` applies four productions. -/
theorem equalTotals_nodeCount_zero (τ : equalTotals.Derivation 0)
    (hτ : ∃ ch, τ = Derivation.node (0 : equalTotals.Production 0) ch) : nodeCount τ = 4 := by
  obtain ⟨ch, rfl⟩ := hτ
  rw [nodeCount_node_eq_of_const _ _ ch (fun _ => 3) fun U h σ => ?_]
  · simp
  · obtain rfl : U = 1 := by simpa using h
    exact equalTotals_nodeCount_one σ

/-- In the equal-totals grammar a derivation from `R` through `⟨B⟩` applies two productions. -/
theorem equalTotals_nodeCount_zero_one (τ : equalTotals.Derivation 0)
    (hτ : ∃ ch, τ = Derivation.node (1 : equalTotals.Production 0) ch) : nodeCount τ = 2 := by
  obtain ⟨ch, rfl⟩ := hτ
  rw [nodeCount_node_eq_of_const _ _ ch (fun _ => 1) fun U h σ => ?_]
  · simp
  · obtain rfl : U = 2 := by simpa using h
    exact equalTotals_nodeCount_two σ

/-- In the equal-totals grammar `D` has one derivation. -/
theorem equalTotals_card_four : Nat.card (equalTotals.Derivation 4) = 1 := by
  rw [natCard_derivation _]
  simp

/-- In the equal-totals grammar `C` has one derivation. -/
theorem equalTotals_card_three : Nat.card (equalTotals.Derivation 3) = 1 := by
  rw [natCard_derivation _]
  simp [equalTotals_card_four]

/-- In the equal-totals grammar `A` has one derivation. -/
theorem equalTotals_card_one : Nat.card (equalTotals.Derivation 1) = 1 := by
  rw [natCard_derivation _]
  simp [equalTotals_card_three]

/-- In the equal-totals grammar `B` has two derivations. -/
theorem equalTotals_card_two : Nat.card (equalTotals.Derivation 2) = 2 := by
  rw [natCard_derivation _]
  simp

/-- The total size through `⟨A⟩` in the equal-totals grammar is four. -/
theorem equalTotals_total_zero :
    ∑' τ : {τ : equalTotals.Derivation 0 //
        ∃ ch, τ = Derivation.node (0 : equalTotals.Production 0) ch}, (nodeCount τ.1 : ℝ) = 4 := by
  rw [tsum_nodeCount_rooted_of_const _ _ 4 equalTotals_nodeCount_zero, natCard_rootedDeriv]
  simp [equalTotals_card_one]

/-- The total size through `⟨B⟩` in the equal-totals grammar is four. -/
theorem equalTotals_total_one :
    ∑' τ : {τ : equalTotals.Derivation 0 //
        ∃ ch, τ = Derivation.node (1 : equalTotals.Production 0) ch}, (nodeCount τ.1 : ℝ) = 4 := by
  rw [tsum_nodeCount_rooted_of_const _ _ 2 equalTotals_nodeCount_zero_one, natCard_rootedDeriv]
  simp [equalTotals_card_two]
  norm_num

/-- The total size through either production of `B` is one. -/
theorem equalTotals_total_two (p : equalTotals.Production 2) :
    ∑' τ : {τ : equalTotals.Derivation 2 // ∃ ch, τ = Derivation.node p ch},
      (nodeCount τ.1 : ℝ) = 1 := by
  rw [tsum_nodeCount_rooted_of_const _ _ 1 fun τ _ => equalTotals_nodeCount_two τ,
    natCard_rootedDeriv]
  simp

/-- The equal-totals grammar is acyclic below `R`. -/
theorem equalTotals_isAcyclicBelow : Condensation.IsAcyclicBelow equalTotals 0 :=
  isAcyclicBelow_of_isAcyclic _ equalTotals_isAcyclic equalTotals_productive 0

/-- **Agreement without equal sizes.** On `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`, `D → d`,
`B → b | b′`, the derivations through `⟨A⟩` and `⟨B⟩` have different sizes
(`equalTotals_nodeCount_zero`, `equalTotals_nodeCount_zero_one`), and the Diversity base's rows
equal the unit charge's equal-share pricing on the reach of `R`. -/
theorem equalTotals_rows_eq_chart :
    ∀ T ∈ Condensation.downClosure equalTotals 0, ∀ p : equalTotals.Production T,
      equalTotals.diversityBase.rows T p =
        equalTotals.chart equalTotals.unitCharge equalTotals.equalShares T p := by
  rw [diversityBase_eq_chart_unitCharge_iff_of_isAcyclicBelow _ equalTotals_productive
    0 equalTotals_isAcyclicBelow]
  intro T _ p q
  fin_cases T
  · have h4 : ∀ r : equalTotals.Production 0,
        ∑' τ : {τ : equalTotals.Derivation 0 // ∃ ch, τ = Derivation.node r ch},
          (nodeCount τ.1 : ℝ) = 4 := by
      intro r
      fin_cases r
      · exact equalTotals_total_zero
      · exact equalTotals_total_one
    exact (h4 p).trans (h4 q).symm
  · fin_cases p; fin_cases q; rfl
  · exact (equalTotals_total_two p).trans (equalTotals_total_two q).symm
  · fin_cases p; fin_cases q; rfl
  · fin_cases p; fin_cases q; rfl

end UnitReadingWitness

end Skeleton

end PricedGrammars
