/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
import PricedGrammars.DerivationLaw.Census.GradedCensusStratum

/-!
# Fibres of a statistic that bounds the node count are finite

A statistic of complete derivations has finite fibres as soon as its value bounds the node
count: a fiber sits inside a node-count sublevel set, and those are finite for an arbitrary
skeleton by `DerivationLaw.GradedCensusStratum.finite_nodeCount_le`. No finiteness
of the derivation type is needed, so the statement holds at grammars with infinitely many
derivations.

## Main results

* `finite_derivation_of_nodeCount_le` — the node-count sublevel set is a finite
  type, for every skeleton and every budget (also the instance
  `DerivationSizeCount.instFiniteDerivLe`).
* `finite_fiber_of_nodeCount_le` — **the general discharge**: a statistic whose
  value bounds the node count has finite fibres.
* `finite_fiber_nodeCount` — the node count has finite fibres, for every skeleton,
  with no further hypothesis.

## Modeling decisions

* **The grade** is `DerivationLaw.nodeCount`, the number of nodes of a complete
  derivation. A statistic such as the vector of production counts
  (`ResidualLedger.prodCount` for one named production) grades a derivation in this sense:
  the counts of a derivation sum to its node count.
* **The bound is a function, not a numeral.** `finite_fiber_of_nodeCount_le` takes a bound
  `B : κ → ℕ` and the pointwise inequality `nodeCount t ≤ B (f t)`, so the same lemma serves
  the node count itself (bound: the identity) and any statistic whose value bounds it.

## Scope

* Fibre finiteness is proved only for statistics that bound the node count; nothing here covers a
  statistic without such a bound.
* The production-count vector is not formalised here; its fiber finiteness follows from
  `finite_fiber_of_nodeCount_le` once the bound is supplied, but is not stated as a theorem.
* No entropy or chain-rule statement is made in this module.

## Tags

skeleton, derivation tree, fiber, production count, total progeny, finiteness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V]

/-! ### Fibres of a bounding statistic -/

/-- **The node-count sublevel set is a finite type**, for an arbitrary skeleton
and an arbitrary budget: the subtype reading of the stratum
finiteness. -/
theorem finite_derivation_of_nodeCount_le (G : Skeleton V)
    (N : ℕ) (s : V) :
    Finite {t : G.Derivation s // nodeCount t ≤ N} :=
  (GradedCensusStratum.finite_nodeCount_le (G := G) N s).to_subtype

/-- **The general discharge.** A statistic whose value bounds the node count of
every derivation carrying it has finite fibres — no finiteness of the derivation
type is required. -/
theorem finite_fiber_of_nodeCount_le (G : Skeleton V) {s : V}
    {κ : Type*} (f : G.Derivation s → κ) (B : κ → ℕ)
    (hB : ∀ t : G.Derivation s, nodeCount t ≤ B (f t)) (k : κ) :
    Finite {t : G.Derivation s // f t = k} := by
  have hfin : Finite {t : G.Derivation s // nodeCount t ≤ B k} :=
    finite_derivation_of_nodeCount_le G (B k) s
  refine Finite.of_injective
    (fun t : {t : G.Derivation s // f t = k} =>
      (⟨t.1, le_of_le_of_eq (hB t.1) (congrArg B t.2)⟩ :
        {t : G.Derivation s // nodeCount t ≤ B k})) ?_
  intro a b hab
  exact Subtype.ext
    (congrArg (fun u : {t : G.Derivation s // nodeCount t ≤ B k} => u.1) hab)

/-- Every fiber of the node count itself is finite. -/
theorem finite_fiber_nodeCount (G : Skeleton V) {s : V} (n : ℕ) :
    Finite {t : G.Derivation s // nodeCount t = n} :=
  finite_fiber_of_nodeCount_le G nodeCount id (fun _ => le_rfl) n

end Skeleton

open PricedGrammars.DerivationLaw in
/-- The derivations of a rule of at most a given size form a finite type. -/
instance DerivationSizeCount.instFiniteDerivLe {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (R : V) (n : ℕ) :
    Finite {τ : G.Derivation R // PricedGrammars.DerivationLaw.nodeCount τ ≤ n} :=
  Skeleton.finite_derivation_of_nodeCount_le G n R

end PricedGrammars
