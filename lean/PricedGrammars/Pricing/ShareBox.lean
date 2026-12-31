/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.ShareSlice

/-!
# The share box and the compactness of the closed share vectors

Every share vector of a skeleton is nonnegative and at most the production count of its rule at
every production. This file names that box of production functions and proves that the closed
share vectors (nonnegative, summing to the production count at every rule)
form a compact set inside it.

## Main definitions

* `Skeleton.shareBox` — the production functions with every entry in `[0, n_R]`.

## Main results

* `Skeleton.isCompact_shareBox` — the share box is compact.
* `Skeleton.isClosed_setOf_isClosedShare` — the closed share vectors form a closed set.
* `Skeleton.IsClosedShare.mem_shareBox` — a closed share vector lies in the share box.
* `Skeleton.isCompact_setOf_isClosedShare` — the closed share vectors form a compact set.

## Modeling decisions

* **Production functions as a finite product.** `G.ProdFun` carries the product topology of a
  finite product of copies of `ℝ`; the box is a product of closed intervals.
* **Share vectors, not rows.** The statements are about share vectors, the pricing coordinates;
  no probability row is formed.

## Scope

Topology of the closed share vectors only, on every skeleton.
Nothing here says anything about the pricing output at a closed share vector.

## Tags

share simplex, share box, compactness
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- The box the shares of every logit vector live in (`Skeleton.softmaxShare_mem_shareBox`):
nonnegative and at most the out-degree at every production. -/
def shareBox (G : Skeleton V) : Set G.ProdFun :=
  Set.univ.pi fun R => Set.univ.pi fun _ : G.Production R => Set.Icc (0 : ℝ) (G.n R : ℝ)

/-- The share box is compact. -/
theorem isCompact_shareBox (G : Skeleton V) : IsCompact (shareBox G) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

/-- The closed share vectors form a closed set of production functions. -/
theorem isClosed_setOf_isClosedShare (G : Skeleton V) :
    IsClosed {m : G.ProdFun | G.IsClosedShare m} := by
  have h1 : IsClosed {m : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ m R p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun R => isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply R))
  have h2 : IsClosed {m : G.ProdFun | G.IsShareNormalized m} := by
    simp only [IsShareNormalized, Set.ofPred_forall]
    exact isClosed_iInter fun R =>
      isClosed_eq (continuous_finsetSum _ fun p _ =>
        (continuous_apply p).comp (continuous_apply R)) continuous_const
  exact h1.inter h2

/-- A closed share vector lies in the share box. -/
theorem IsClosedShare.mem_shareBox {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun} (h : G.IsClosedShare m) : m ∈
    G.shareBox := by
  intro R _ p _
  refine ⟨h.1 R p, ?_⟩
  rw [← h.2 R]
  exact Finset.single_le_sum (fun q _ => h.1 R q) (Finset.mem_univ p)

/-- The closed share vectors form a compact set of production functions. -/
theorem isCompact_setOf_isClosedShare (G : Skeleton V) :
    IsCompact {m : G.ProdFun | G.IsClosedShare m} :=
  (isCompact_shareBox G).of_isClosed_subset (isClosed_setOf_isClosedShare G)
    fun _ h => IsClosedShare.mem_shareBox h

end Skeleton

end PricedGrammars
