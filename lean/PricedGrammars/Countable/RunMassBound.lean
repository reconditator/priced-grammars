/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LabeledCopy
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LivePartDerivations

/-!
# The run-mass size bound on the rooted labelled copy

Let `w` be a row function on a countable skeleton `G` and `v` a table on the rooted labelled copy
of `G` by countable value sets (a weight on the labels of every replicated production). The
*product table* gives the replicated production `⟨p, c⟩` at `⟨R, a⟩` the weight `w(p)·v(⟨p, c⟩)`.
Its fibre mass factors: the fibre mass of `τ` at `a` is `w(τ)` times the fibre mass of `τ` at `a`
under `v` — the sum, over the labellings (runs) of `τ` from `a`, of the products of the label
weights. So where those run masses are at most one, the size-weighted total of the product table
from every copy `⟨R, a⟩` is at most the size-weighted total of `w` from `R`: an exchange of sums in
`[0, ∞]`, with no bound on the number of values.

## Main definitions

* `CountableSkeleton.LabeledCopy.productTable` — the product table `w(p)·v(⟨p, c⟩)`.

## Main results

* `CountableSkeleton.LabeledCopy.fiberMass_productTable` — the fibre mass of the product table is
  `w(τ)` times the run mass of `v`.
* `CountableSkeleton.LabeledCopy.tsum_derivMass_mul_nodeCount_productTable_le` — the run-mass
  size bound: where every run mass is at most one, the size-weighted total from every copy is at
  most the size-weighted total of `w` from its rule.

## Modeling decisions

* **Runs as labellings.** A run on `τ` from `a` is a labelling of the nodes of `τ` by values,
  `a` at the root; the run mass is the fibre mass of `τ` at `a` under the label weights
  (`CountableSkeleton.LabeledCopy.fiberMass`). A synchroniser whose labels are not value tuples
  enters through the table that sums its label weights over the labels giving the same child
  values.
* **The root row** of the product table is the start weight of `v`; the bound is stated from the
  copies.

## Scope

The bound is one-sided; finiteness of the size-weighted total of `w` is a hypothesis of its use,
not derived here.

## Tags

labelled copy, run, synchroniser, size-weighted total, fibre mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v w

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

variable (Φ) in
/-- **The product table** of a row function `w` of `G` and a table `v` on the rooted labelled copy:
`w(p)·v(⟨p, c⟩)` at a copy, the start weight of `v` at the root. -/
def productTable (s : V) (w : ∀ R, G.Production R → ℝ≥0∞)
    (v : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) :
    ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞
  | none, a => v none a
  | some x, e => w x.1 (e : ReplicatedProduction G Φ x.1).1 * v (some x) e

/-- **The fibre mass of the product table factors**: it is `w(τ)` times the run mass of `τ` at `a`
under `v`. -/
theorem fiberMass_productTable (s : V) (w : ∀ R, G.Production R → ℝ≥0∞)
    (v : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞) {R : V} (τ : G.Derivation R) (a : Φ R) :
    fiberMass s (productTable Φ s w v) τ a = G.derivMass w τ * fiberMass s v τ a := by
  induction τ with
  | @node R p ch ih =>
    rw [fiberMass_node, fiberMass_node, G.derivMass_node_eq_prod_ref, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    have h : ∀ z, fiberMass s (productTable Φ s w v) (G.childrenEquiv p ch z) (c z) =
        G.derivMass w (G.childrenEquiv p ch z) * fiberMass s v (G.childrenEquiv p ch z) (c z) :=
      fun z => ih z.1.1 z.2 (c z)
    simp_rw [h, Finset.prod_mul_distrib]
    change w R p * v (some ⟨R, a⟩) ⟨p, c⟩ * _ = _
    ring

/-- **The run-mass size bound**: if the run mass of every derivation of `G` at every value is at
most one, then from every copy `⟨R, a⟩` the size-weighted total of the product table is at most the
size-weighted total of `w` from `R`. -/
theorem tsum_derivMass_mul_nodeCount_productTable_le (s : V) (w : ∀ R, G.Production R → ℝ≥0∞)
    (v : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    (hv : ∀ (R : V) (τ : G.Derivation R) (a : Φ R), fiberMass s v τ a ≤ 1) (R : V) (a : Φ R) :
    ∑' τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
        (rootedCopy G Φ s).derivMass (productTable Φ s w v) τ' * (τ'.nodeCount : ℝ≥0∞) ≤
      ∑' τ : G.Derivation R, G.derivMass w τ * (τ.nodeCount : ℝ≥0∞) := by
  have hcount := tsum_derivMass_mul_accumulatedCharge_some G.unitCharge s 1
    (productTable Φ s w v) R a
  have hunit : ∀ τ' : (rootedCopy G Φ s).Derivation (some ⟨R, a⟩),
      τ'.accumulatedCharge (copyCharge Φ G.unitCharge s 1) = τ'.nodeCount := by
    intro τ'
    have : copyCharge Φ G.unitCharge s 1 = (rootedCopy G Φ s).unitCharge := by
      funext x e
      cases x <;> rfl
    rw [this, Derivation.accumulatedCharge_unitCharge]
  simp_rw [hunit, Derivation.accumulatedCharge_unitCharge] at hcount
  rw [hcount]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [fiberMass_productTable]
  exact mul_le_mul' (mul_le_of_le_one_right' (hv R τ a)) le_rfl

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
