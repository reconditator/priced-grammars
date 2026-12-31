/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.ProductionGrouping
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.Classical.Combinatorics.FinCardSum
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.StructureChange.GroupingCarriedLaw

/-!
# Grouping productions: charges, accumulated charges and the pricing of the carried law

Grouping a set `K` of productions of a rule `R` under a fresh rule `X` (a `Grouping`) copies the
members to `X`, keeps every other production, and adds `R → ⟨X⟩` (surcharge `0`, one reference).
This file reads off what a charge of the data gives on the grouped skeleton, how the accumulated
charge of a derivation moves along the tree map, and that a pricing of a productive `G`, carried
along the tree map, is the pricing of the grouped skeleton at exactly one share vector, at every
positive charge.

## Main results

* `Grouping.charge_copy`, `Grouping.charge_kept`, `Grouping.charge_groupProduction` — a charge
  `φ (surcharge, reference count)` gives each copy the charge of its member, each kept production
  its own charge, and `R → ⟨X⟩` the charge `φ 0 1`.
* `Grouping.derivCharge_embed` — for charges agreeing on the copies and the kept productions, the
  accumulated charge of the image rises by the charge of `R → ⟨X⟩` per use of a grouped production;
  `Grouping.derivCharge_cost_embed`, `Grouping.derivCharge_stepCharge_embed` — the surcharge is kept
  and the step charge rises by one per use.
* `Grouping.existsUnique_chart_eq_carriedLaw` — the carried law of a pricing of a productive `G`, at
  a positive charge and a share vector, is the pricing of the grouped skeleton at exactly one share
  vector, at every positive charge.
* `Grouping.prob_embed_carriedLaw_chart` — the carried law of a pricing of an admissible grammar at
  a share vector gives every embedded derivation its old likelihood.

## Modeling decisions

* **The data a charge reads.** A charge "of the data" is a function `φ : ℝ → ℕ → ℝ` of the
  production's surcharge and its number of references, the same `φ` on both types of rules, as for
  `Factoring.charge_old_of_not_isFactored` and its siblings.
* **Pricing coordinates.** The carried law is a target; what is installed on the grouped skeleton is
  the share vector whose chart it is, never the rows themselves.

## Scope

Charges that read only the surcharge and the reference count, the accumulated charges along the tree
map, and the unique share vector of the carried law. Nothing about the Diversity base.

## Tags

structure change, grouping, data charge, accumulated charge, carried law, share vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Grouping

variable {V : Type} [Fintype V] {G : Skeleton V} (g : G.Grouping)

/-- A copy has the reference count of its member. -/
theorem sum_graph_mult_copy (e : g.graph.Production none) :
    ∑ S, g.graph.mult none e S = ∑ S, G.mult e.1.1 e.1.2 S := by
  rw [Fintype.sum_option]
  simp

/-- A kept production has its reference count in `G`. -/
theorem sum_graph_mult_kept {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    ∑ S, g.graph.mult (some R) (g.keptProduction q h) S = ∑ S, G.mult R q S := by
  rw [Fintype.sum_option]
  simp

/-- The grouping production `R → ⟨X⟩` has one reference. -/
theorem sum_graph_mult_groupProduction : ∑ S, g.graph.mult (some g.rule) g.groupProduction S = 1
    := by
  rw [Fintype.sum_option]
  simp [groupProduction]

/-- **Under a grouping every copy has the charge of its member**, for families both charging
`φ (surcharge, reference count)` for one `φ`. -/
theorem charge_copy (F : CostFamily (Option V)) (F₀ : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (hF₀ : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (e : g.graph.Production none) : F.charge g.graph none e = F₀.charge G e.1.1 e.1.2 := by
  rw [hF, hF₀, g.sum_graph_mult_copy, g.graph_cost_copy]

/-- **Under a grouping every kept production keeps its charge**, for families both charging
`φ (surcharge, reference count)` for one `φ`. -/
theorem charge_kept (F : CostFamily (Option V)) (F₀ : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (hF₀ : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q) :
    F.charge g.graph (some R) (g.keptProduction q h) = F₀.charge G R q := by
  rw [hF, hF₀, g.sum_graph_mult_kept, g.graph_cost_kept]

/-- **Under a grouping the grouping production `R → ⟨X⟩` is charged `φ 0 1`**, for a family
charging `φ (surcharge, reference count)`. -/
theorem charge_groupProduction (F : CostFamily (Option V)) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    F.charge g.graph (some g.rule) g.groupProduction = φ 0 1 := by
  rw [hF, g.sum_graph_mult_groupProduction]
  rfl

/-- **The accumulated charge along the tree map.** For a charge `γ'` of the grouped skeleton that
agrees with a charge `γ` of `G` on the copies (with their members) and on the kept productions, the
accumulated charge of the image of a derivation is its accumulated charge plus the charge of the
grouping production `R → ⟨X⟩` per use of a grouped production. -/
theorem derivCharge_embed (γ' : g.graph.ProdFun) (γ : G.ProdFun)
    (hcopy : ∀ e : g.graph.Production none, γ' none e = γ e.1.1 e.1.2)
    (hkept : ∀ {R : V} (q : G.Production R) (h : ¬ g.IsGrouped R q),
      γ' (some R) (g.keptProduction q h) = γ R q) :
    ∀ {R : V} (τ : G.Derivation R), BlockLift.derivCharge γ' (g.embed τ) =
      BlockLift.derivCharge γ τ + γ' (some g.rule) g.groupProduction * g.useCount τ := by
  intro R τ
  induction τ with
  | @node R q ch ih =>
    classical
    rw [BlockLift.derivCharge_node, useCount_node]
    by_cases h : g.IsGrouped R q
    · have hR : R = g.rule := g.rule_eq_of_mem h
      subst hR
      rw [g.embed_node_of_isGrouped q h, BlockLift.derivCharge_node, Fintype.sum_option,
        Finset.sum_of_card_one (g.graph_mult_groupProductionOf_none _) _,
            BlockLift.derivCharge_node,
        Fintype.sum_option, Finset.sum_of_card_zero (g.graph_mult_copy_none _) _, if_pos h]
      have hs' : ∀ S : V, ∑ k : Fin (g.graph.mult (some g.rule)
          (g.groupProductionOf (g.rule_eq_of_mem h)) (some S)), BlockLift.derivCharge γ'
            ((fun k : Fin 0 => (k.elim0 : g.graph.Derivation (some S))) k) = 0 :=
        fun S => Finset.sum_of_card_zero rfl _
      simp only [hs', Finset.sum_const_zero, add_zero]
      change γ' (some g.rule) g.groupProduction + (γ' none (g.copyProduction q h) + (0 + ∑ S : V,
        ∑ k : Fin (G.mult g.rule q S), BlockLift.derivCharge γ' (g.embed (ch S k)))) = _
      rw [hcopy]
      simp only [ih, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_add, Nat.cast_one,
        Nat.cast_sum]
      have hc : γ (g.copyProduction q h).1.1 (g.copyProduction q h).1.2 = γ g.rule q := rfl
      rw [hc]
      ring
    · rw [g.embed_node_of_not_isGrouped q h, BlockLift.derivCharge_node, Fintype.sum_option,
        Finset.sum_of_card_zero (g.graph_mult_kept_none q h) _, if_neg h, hkept]
      change γ R q + (0 + ∑ S : V, ∑ k : Fin (G.mult R q S),
        BlockLift.derivCharge γ' (g.embed (ch S k))) = _
      simp only [ih, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_add, Nat.cast_zero,
        Nat.cast_sum]
      ring

/-- **The tree map keeps the accumulated surcharge.** -/
theorem derivCharge_cost_embed {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge g.graph.cost (g.embed τ) = BlockLift.derivCharge G.cost τ := by
  rw [g.derivCharge_embed g.graph.cost G.cost (fun e => g.graph_cost_copy e)
    (fun q h => g.graph_cost_kept q h)]
  simp [groupProduction]

/-- **Under the step charge the accumulated charge rises by one per use of a grouped
production.** -/
theorem derivCharge_stepCharge_embed {R : V} (τ : G.Derivation R) :
    BlockLift.derivCharge g.graph.stepCharge (g.embed τ) =
      BlockLift.derivCharge G.stepCharge τ + g.useCount τ := by
  rw [BlockLift.derivCharge_stepCharge, BlockLift.derivCharge_stepCharge, g.nodeCount_embed,
    g.derivCharge_cost_embed]
  push_cast
  ring

/-- **The carried law of a pricing is the pricing of the grouped skeleton at exactly one share
vector**, at every positive charge of the grouped skeleton: the carried law of `G.chart γ m`
(`γ` positive, `m` a share vector, `G` productive) is proper, positive and
subcritical, hence in the image of the chart bijection. -/
theorem existsUnique_chart_eq_carriedLaw (hp : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {γ' : g.graph.ProdFun}
    (hγ' : g.graph.IsPositiveCharge γ') :
    ∃! m' : g.graph.ProdFun, g.graph.IsShareVector m' ∧
      g.graph.chart γ' m' = g.carriedLaw (G.chart γ m) := by
  classical
  obtain ⟨hQ, hpos, hsub⟩ := ChargedChartBijection.chart_mem hp hγ hm
  exact existsUnique_chart_eq_of_isSubcriticalLaw (g.graph_productive hp)
    (g.isProperLaw_carriedLaw hQ (g.groupedMass_pos hpos).ne') (g.isPositiveLaw_carriedLaw hpos)
    (g.isSubcriticalLaw_carriedLaw hQ hpos hsub) hγ'

/-- **The carried law of a pricing gives every embedded derivation its old likelihood**: at an
admissible grammar and a share vector `m`, the embedding of a derivation of `G` into the grouped
skeleton has, under the carried law of the pricing of `G` at `(γ, m)`, the likelihood it had. -/
theorem prob_embed_carriedLaw_chart (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (τ : G.Derivation R) :
    (g.embed τ).prob (g.carriedLaw (G.chart γ m)) = τ.prob (G.chart γ m) := by
  classical
  obtain ⟨_, hpos, _⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact g.prob_embed_carriedLaw _ (g.groupedMass_pos hpos).ne' τ

end Grouping

end Skeleton

end PricedGrammars
