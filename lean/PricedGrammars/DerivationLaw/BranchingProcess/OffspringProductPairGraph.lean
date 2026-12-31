/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PairGraphWitness
public import PricedGrammars.Skeleton.Derivations -- shake: keep (variable)

/-!
# The empty reference sets of the pair witness grammar

The productions at rule `1` of the pair witness grammar `OffspringProduct.pairGraph`
(`PricedGrammars.DerivationLaw.BranchingProcess.PairGraphWitness`) are terminal, so their
reference sets are empty. The product identity over the references `OffspringProduct.prod_pow_mult`
is in `PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct`.

It guards no hypothesis; the empty reference sets are read by
`Laps.TwoExitRuleWitness.prob_annotateWith_stopDeriv`.

## Main definitions

* `OffspringProduct.finElim` — elimination of an index into a reference set of vanishing
  multiplicity.

## Main results

* `OffspringProduct.pairOffspringOneEmpty` — a production at rule `1` of
  `OffspringProduct.pairGraph` has no reference.

## Modeling decisions

* The reference set of a production is the sigma type `Σ S, Fin (mult R p S)`; it is empty exactly
  when every multiplicity vanishes.

## Scope

* One structural fact about one witness grammar; no law on its derivations is treated here.

## Tags

witness, witness grammar, references
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace OffspringProduct

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

variable {τ : Finset (G.Derivation s)} {ν f : G.Derivation s → ℝ} {θ : ℝ}

/-! ### The empty reference sets of the pair witness grammar -/

/-- An index into a reference set of vanishing multiplicity is impossible. -/
def finElim {n : ℕ} (h : n = 0) (i : Fin n) {α : Sort*} : α :=
  absurd (lt_of_lt_of_le i.isLt (le_of_eq h)) (Nat.not_lt_zero _)

/-- A production at rule `1` of the pair witness grammar has no reference. -/
theorem pairOffspringOneEmpty (q : pairGraph.Production 1) :
    IsEmpty (Σ S : Fin 2, Fin (pairGraph.mult 1 q S)) :=
  ⟨fun c => finElim (pairGraph_mult_of_one c.1) c.2⟩

end OffspringProduct

end PricedGrammars
