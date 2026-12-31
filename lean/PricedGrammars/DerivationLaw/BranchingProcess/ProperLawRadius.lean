/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.BranchingProcess.ReducibleSurvival

/-!
# A proper law of total mass one has radius at most one

If the derivation masses of a proper law sum to one from every rule, the spectral radius of its mean
matrix is at most one.

## Main results

* `Skeleton.spectralRadius_le_one_of_tsum_ofReal_prob_eq_one` — for a proper law whose
  derivation masses sum to one from every rule, the spectral radius of the mean matrix is at most
  one.

## Modeling decisions

* The masses are the products of the row entries over a derivation, summed in `ℝ≥0∞`.

## Scope

* An upper bound `≤ 1` only; strict subcriticality is not concluded.

## Tags

spectral radius, proper law, mean matrix
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open PricedGrammars.DerivationLaw PricedGrammars.BranchingGap in
open scoped ENNReal in
/-- **A proper law of total mass one has spectral radius at most one.** If the derivation masses
of a proper law sum to one from every rule, the spectral radius of its mean matrix is at most
one: a radius above one would let the total mass of some rule fall below one (reducible
survival). On an empty rule type the mean matrix has empty spectrum. -/
theorem spectralRadius_le_one_of_tsum_ofReal_prob_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hmass : ∀ (R : V), ∑' (τ : G.Derivation R), ENNReal.ofReal
        (PricedGrammars.Skeleton.Derivation.prob P τ) = (1 : ENNReal)) :
    spectralRadius ℂ ((G.meanMatrix P).map Complex.ofReal) ≤ (1 : ENNReal) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (G.isSubcriticalLaw_of_isEmpty P).le
  · refine not_lt.1 fun hlt => ?_
    obtain ⟨R₀, hR₀⟩ := exists_mass_lt_one_of_spectralRadius (G.rowsLaw P hP)
      (by rwa [meanMatrix_prodProb_rowsLaw])
    have hm : mass (G.rowsLaw P hP) R₀ = 1 :=
      (tsum_congr fun τ => weight_rowsLaw P hP τ).trans (hmass R₀)
    exact lt_irrefl (1 : ℝ≥0∞) (hm ▸ hR₀)

end PricedGrammars.Skeleton
