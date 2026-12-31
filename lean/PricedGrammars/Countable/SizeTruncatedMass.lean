/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.DrawLaw

/-!
# The size-truncated mass of a countable skeleton

For a row function `Q` and a size `n`, the **size-truncated mass** at a rule `R` is the mass
`Σ_{|τ| ≤ n} mass(τ)` of the finite derivations from `R` with at most `n` nodes. A derivation with
at most `n + 1` nodes has children with at most `n` nodes each, so the size-truncated masses are a
subsolution of the tree system one size down; at a rule whose productions carry at most one
reference the inequality is an equality. The total mass of the finite derivations is the supremum
of the size-truncated masses.

## Main results

* `CountableSkeleton.nodeCount_node_childrenEquiv_symm` — the size at a node built from
  children indexed by the references of its production is one plus their sizes.
* `CountableSkeleton.tsum_ite_nodeCount_le_succ_le_generatingMap` — the size-truncated mass at
  size `n + 1` is at most the tree system applied to the size-truncated masses at size `n`; any
  row function.
* `CountableSkeleton.tsum_ite_nodeCount_le_succ_eq_generatingMap` — equality at a rule each of
  whose productions has at most one reference.
* `CountableSkeleton.tsum_eq_iSup_tsum_ite_nodeCount_le` — a series over the derivations from a
  rule is the supremum of its truncations to the derivations with at most `n` nodes.
* `CountableSkeleton.tsum_ite_nodeCount_le_add_tsum_ite_lt_nodeCount` — the derivations with at
  most `n` nodes and those with more than `n` nodes split a series.

## Modeling decisions

* The size of a derivation is its node count `CountableSkeleton.Derivation.nodeCount`; the
  truncation is written with an `if`, in `[0, ∞]`, as the height truncation of
  `CountableSkeleton.tsum_ite_height_le_derivMass`.

## Scope

Only the mass of derivations with at most `n` nodes is treated; the size-truncated masses are not
computed in closed form. At a rule with a production of two or more references only the inequality
of the one-step relation is stated: the sizes of the children add up, which a product of
size-truncated masses does not see.

## Tags

countable skeleton, derivation, size, truncation, tree system
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The size at a node built from children indexed by the references of its production. -/
theorem nodeCount_node_childrenEquiv_symm {R : V} (p : G.Production R)
    (c : ∀ x : Σ S : (G.mult R p).support, Fin (G.mult R p S), G.Derivation x.1.1) :
    (Derivation.node p ((G.childrenEquiv p).symm c)).nodeCount = 1 + ∑ x, (c x).nodeCount := by
  rw [Derivation.nodeCount_node_eq_sum_ref, Equiv.apply_symm_apply]

/-- **The size-truncated masses are a subsolution one size down**: the mass of the derivations
from `R` with at most `n + 1` nodes is at most the tree system applied to the masses of the
derivations with at most `n` nodes; any row function. -/
theorem tsum_ite_nodeCount_le_succ_le_generatingMap (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    (R : V) :
    ∑' τ : G.Derivation R, (if τ.nodeCount ≤ n + 1 then G.derivMass Q τ else 0) ≤
      G.generatingMap Q
        (fun S => ∑' τ : G.Derivation S, if τ.nodeCount ≤ n then G.derivMass Q τ else 0) R := by
  rw [tsum_derivation_eq, generatingMap_apply]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← tsum_prod_ref p fun S τ => if τ.nodeCount ≤ n then G.derivMass Q τ else 0,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, nodeCount_node_childrenEquiv_symm]
  split_ifs with h
  · gcongr with x
    rw [if_pos]
    exact le_trans (Finset.single_le_sum (f := fun y => (c y).nodeCount)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)) (by omega)
  · exact zero_le

/-- **Equality at a rule of linear productions**: where every production of `R` carries at most
one reference, the mass of the derivations from `R` with at most `n + 1` nodes is the tree system
applied to the masses of the derivations with at most `n` nodes. -/
theorem tsum_ite_nodeCount_le_succ_eq_generatingMap (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    {R : V} (hR : ∀ p : G.Production R, G.refCount p ≤ 1) :
    ∑' τ : G.Derivation R, (if τ.nodeCount ≤ n + 1 then G.derivMass Q τ else 0) =
      G.generatingMap Q
        (fun S => ∑' τ : G.Derivation S, if τ.nodeCount ≤ n then G.derivMass Q τ else 0) R := by
  rw [tsum_derivation_eq, generatingMap_apply]
  refine tsum_congr fun p => ?_
  rw [← tsum_prod_ref p fun S τ => if τ.nodeCount ≤ n then G.derivMass Q τ else 0,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun c => ?_
  have hcard : Fintype.card (Σ S : (G.mult R p).support, Fin (G.mult R p S)) ≤ 1 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (G.mult R p).support fun S => G.mult R p S]
    exact hR p
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hcard
  rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply, nodeCount_node_childrenEquiv_symm]
  rcases isEmpty_or_nonempty (Σ S : (G.mult R p).support, Fin (G.mult R p S)) with he | hne
  · simp
  · obtain ⟨x⟩ := hne
    rw [Fintype.sum_subsingleton _ x, Fintype.prod_subsingleton _ x]
    by_cases h : (c x).nodeCount ≤ n
    · rw [if_pos (by omega), Fintype.prod_subsingleton _ x, if_pos h]
    · rw [if_neg (by omega), Fintype.prod_subsingleton _ x, if_neg h, mul_zero]

/-- A series over the derivations from a rule is the supremum of its truncations to the
derivations with at most `n` nodes. -/
theorem tsum_eq_iSup_tsum_ite_nodeCount_le {R : V} (f : G.Derivation R → ℝ≥0∞) :
    ∑' τ, f τ = ⨆ n : ℕ, ∑' τ, if τ.nodeCount ≤ n then f τ else 0 := by
  rw [← ENNReal.tsum_iSup_of_monotone fun τ => ?_]
  · refine tsum_congr fun τ => le_antisymm ?_ (iSup_le fun n => ?_)
    · exact le_iSup_of_le τ.nodeCount (if_pos le_rfl).ge
    · split_ifs <;> simp
  · intro m n hmn
    dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega

/-- **Small and large derivations split a series**: the terms of the derivations with at most `n`
nodes and those of the derivations with more than `n` nodes add up to the whole series. -/
theorem tsum_ite_nodeCount_le_add_tsum_ite_lt_nodeCount {R : V} (f : G.Derivation R → ℝ≥0∞)
    (n : ℕ) :
    (∑' τ, if τ.nodeCount ≤ n then f τ else 0) + (∑' τ, if n < τ.nodeCount then f τ else 0) =
      ∑' τ, f τ := by
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun τ => ?_
  by_cases h : τ.nodeCount ≤ n
  · rw [if_pos h, if_neg (by omega), add_zero]
  · rw [if_neg h, if_pos (by omega), zero_add]

end CountableSkeleton

end PricedGrammars
