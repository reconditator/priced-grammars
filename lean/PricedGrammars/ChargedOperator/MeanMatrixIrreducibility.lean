/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Pricing.SizeBiasedIrreducible
import PricedGrammars.Pricing.SizeBiasedShares

/-!
# When the mean matrix is irreducible

Two readings of Mathlib's `Matrix.IsIrreducible` on the mean matrix `M_Q` of a finite skeleton: a
rule that no production references makes `M_Q` reducible at every law; and, on a nonempty rule set,
at a strictly positive law `M_Q` is irreducible exactly when the set of all rules is one cyclic
component.

## Main results

* `Skeleton.not_isIrreducible_meanMatrix_of_forall_mult_eq_zero` — if no production of any rule
  references the rule `s`, then `M_Q` is not irreducible, for any real values `Q`.
* `Skeleton.isIrreducible_meanMatrix_iff_univ_mem_cycComponents` — on a nonempty rule set, at a
  strictly positive law `Q`: `M_Q` is irreducible iff the set of all rules is a cyclic component
  (`Condensation.cycComponents`). It joins `Skeleton.univ_mem_cycComponents_of_isIrreducible`
  (which needs no positivity) and `Skeleton.isClass_meanMatrix` at the component of all rules.

## Modeling decisions

* **Irreducibility** is Mathlib's: nonnegative entries and every ordered pair of rules joined by a
  path of positive length through positive entries. A rule with no incoming positive entry lies
  on no such path ending at it, whatever the other entries are.
* **One cyclic component** is read as `Finset.univ ∈ Condensation.cycComponents G`: the component
  of some rule that is not acyclic is the set of all rules.

## Scope

* Finite skeletons only. The equivalence assumes a strictly positive law, used for the direction
  from the component to irreducibility, and a nonempty rule set, used for the converse (on an
  empty rule set the matrix is irreducible and there is no component).

## Tags

mean matrix, irreducible, cyclic component, dependency graph
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

/-- **A rule that nothing references makes the mean matrix reducible**: if no production of any
rule references `s`, the mean matrix of any `Q` is not irreducible. -/
theorem not_isIrreducible_meanMatrix_of_forall_mult_eq_zero {V : Type*} [Fintype V]
    (G : Skeleton V) (Q : G.ProdFun) (s : V)
    (hs : ∀ (R : V) (p : G.Production R), G.mult R p s = 0) :
    ¬ (G.meanMatrix Q).IsIrreducible := by
  intro h
  obtain ⟨p, hp⟩ := h.connected s s
  let := (G.meanMatrix Q).toQuiver
  cases p with
  | nil => exact lt_irrefl 0 hp
  | cons _ e =>
    have he := e.down
    rw [meanMatrix_apply] at he
    simp [hs] at he

/-- **Irreducible exactly at one cyclic component.** On a nonempty rule set, at a strictly
positive law `Q`, the mean matrix is irreducible iff the set of all rules is a cyclic component. -/
theorem isIrreducible_meanMatrix_iff_univ_mem_cycComponents {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : Skeleton V) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    (G.meanMatrix Q).IsIrreducible ↔ Finset.univ ∈ Condensation.cycComponents G := by
  refine ⟨fun h => (univ_mem_cycComponents_of_isIrreducible h).1, fun hC => ?_⟩
  refine (Matrix.isIrreducible_iff_stronglyConnectedOn_univ
    (G.meanMatrix_nonneg fun R p => (hQ R p).le)).2 ?_
  simpa using (isClass_meanMatrix hQ hC).connected

end Skeleton

end PricedGrammars
