/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.SingleExitExhaustion

/-!
# The limit of the rule truncation does not depend on the indexing

The rule truncation at a level holds every rule of larger index at `∞`; its least fixed points
decrease in the level, and their infimum is the limit of the rule truncation. Holding more rules at
`∞` raises the least fixed point, so two indexings whose levels are finite, each level of one lying
in some level of the other, give one limit. Nothing is asked of the charge or of the shares.

## Main results

* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_of_finite_levels` — on every countable
  skeleton, at every charge and all shares, two indexings of the rules with finite levels give the
  same limit of the rule truncation.

## Modeling decisions

* The limit is the infimum over the levels of the least fixed points of
  `CountableSkeleton.layerPhiAtShares` with the rules beyond the level held at `∞`.

## Scope

* Under the positive rule floor `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_of_finite` says
  the same and is a case of this; that floor is not needed for it.

## Tags

countable skeleton, rule truncation, least fixed point, indexing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- One indexing's limit lies below the other's: the limit of the rule truncation for any indexing
`e` lies below the limit for an indexing `e'` with finite levels, since every level of `e'`, a
finite set, lies in a level of `e`. -/
theorem iInf_lfp_layerPhiAtShares_top_le_of_finite_levels (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (e : V → ℕ) {e' : V → ℕ}
    (he' : ∀ N, {S | e' S ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) ≤
      ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e' S} fun _ ↦ ⊤) := by
  refine le_iInf fun N => ?_
  obtain ⟨M, hM⟩ := ((he' N).image e).bddAbove
  refine (iInf_le _ M).trans (lfp_layerPhiAtShares_top_mono_set γ m fun S hS => ?_)
  by_contra h
  have h' : e' S ≤ N := not_lt.mp h
  exact absurd (hM ⟨S, h', rfl⟩) (not_le.mpr hS)

/-- **The limit of the rule truncation is the same at every indexing with finite levels**, on every
countable skeleton, at every charge and all shares. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_of_finite_levels (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {e e' : V → ℕ} (he : ∀ N, {S | e S ≤ N}.Finite)
    (he' : ∀ N, {S | e' S ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e S} fun _ ↦ ⊤) =
      ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {S | N < e' S} fun _ ↦ ⊤) :=
  le_antisymm (iInf_lfp_layerPhiAtShares_top_le_of_finite_levels γ m e he')
    (iInf_lfp_layerPhiAtShares_top_le_of_finite_levels γ m e' he)

end CountableSkeleton

end PricedGrammars
