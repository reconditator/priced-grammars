/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Factoring
import PricedGrammars.StructureChange.ChangeEmphasisVanishing

/-!
# Factoring a production: the charges read off the content

Factoring a production `p` of a rule `R` through a fresh rule `M` (a `Factoring`) splits the
references of `p` into a kept part, which stays at `R`, and a moved part, handed to `M`'s one
production. This file reads off what any charge that depends only on a production's surcharge
and its number of references gives on the factored skeleton, from the reference counts of
`Factoring` (`sum_graph_mult_factored`, `sum_graph_mult_none`,
`sum_graph_mult_factored_eq_of_sum_moved_eq_one`) and
`ProdCorrespondence.sum_graph_mult_of_not_isFactored` (every other production keeps its
reference count).

## Main results

* `Factoring.charge_old_of_not_isFactored`, `Factoring.charge_factored`,
  `Factoring.charge_none`, `Factoring.charge_factored_eq` — for a charge `φ (surcharge, reference
  count)`, read by one `φ` on the old and on the factored skeleton: every production other than the
  factored one keeps its charge; the factored production is charged `φ (surcharge of p, 1 + Σ
  kept)`; the fresh production `φ (0, Σ moved)`; and the factored production keeps the charge of `p`
  when one reference is moved or when `φ` ignores the reference count.

## Modeling decisions

* **The data a charge reads.** A charge "of the data" is a function `φ : ℝ → ℕ → ℝ` of the
  production's surcharge and its number of references `Σ_S c_p(S)`, the same `φ` on every
  skeleton over both types of rules. Nothing else of a production is modelled.
* **No charge is copied.** The charge of the factored skeleton is the family's own charge on it;
  the statements compare values, they do not carry a charge across.

## Scope

The consequence of the reference counts for charges that are functions of the surcharge and the
reference count only. Nothing is said about a family whose charge reads more of the skeleton (a
charge solved on the whole skeleton, such as the Diversity charge).

## Tags

structure change, factoring, fresh rule, reference count, data charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace Factoring

/-- **Under a factoring every production other than the factored one keeps its charge**, for
families both charging `φ (surcharge, reference count)` for one `φ`. -/
theorem charge_old_of_not_isFactored {V : Type*} [Fintype V] {G : Skeleton V}
    (f : G.Factoring) (F : CostFamily (Option V)) (F₀ : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (hF₀ : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (R : V) (p : G.Production R) (h : ¬ f.IsFactored R p) :
    F.charge f.graph (some R) (f.oldProduction p) = F₀.charge G R p := by
  rw [hF, hF₀, f.graph_cost_some, ProdCorrespondence.sum_graph_mult_of_not_isFactored f h]

/-- **Under a factoring the factored production is charged `φ (surcharge of p, 1 + Σ kept)`**, for a
family charging `φ (surcharge, reference count)`. Here `p` is the factored production and `Σ kept`
the number of its kept references. -/
theorem charge_factored {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)
    (F : CostFamily (Option V)) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    F.charge f.graph (some f.rule) (f.oldProduction f.prod) =
      φ (G.cost f.rule f.prod) (1 + ∑ S, f.kept S) := by
  rw [hF, f.graph_cost_some, f.sum_graph_mult_factored]

/-- **Under a factoring the fresh production is charged `φ (0, Σ moved)`**, for a family charging
`φ (surcharge, reference count)`, with `Σ moved` the number of moved references. -/
theorem charge_none {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)
    (F : CostFamily (Option V)) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (u : f.graph.Production none) : F.charge f.graph none u = φ 0 (∑ S, f.moved S) := by
  rw [hF, f.graph_cost_none, f.sum_graph_mult_none]

/-- **The factored production keeps the charge it has in `G`** when exactly one reference is moved
or when `φ` ignores the reference count (families both charging `φ (surcharge, reference count)`).
-/
theorem charge_factored_eq {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)
    (F : CostFamily (Option V)) (F₀ : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton (Option V)) (R : Option V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (hF₀ : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F₀.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S))
    (h : ∑ S, f.moved S = 1 ∨ ∀ (x : ℝ) (k k' : ℕ), φ x k = φ x k') :
    F.charge f.graph (some f.rule) (f.oldProduction f.prod) = F₀.charge G f.rule f.prod := by
  rw [hF, hF₀, f.graph_cost_some]
  rcases h with h | h
  · rw [f.sum_graph_mult_factored_eq_of_sum_moved_eq_one h]
  · exact h _ _ _

end Factoring

end Skeleton

end PricedGrammars
