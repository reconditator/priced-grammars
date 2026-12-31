/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# The cut solve is class-local in the charge and in the shares

The cut skeleton `Condensation.cutGraph G` keeps only the references that stay inside the component
of a production's rule. Its from-zero solve at a rule therefore reads the charge and the shares
only on the productions of the rules of that component. That locality in both arguments at once is
another module's lemma (`Skeleton.cutGraph_chargedLfp_congr_charge_shares` of
`ComponentPassSolve`). This file reads it off the Diversity pricing: two Diversity pricings whose
charges and shares agree on the productions of a component have the same from-zero solve on the
component, the same rows at its rules and the same mean-matrix rows at its rules.

## Main results

* `Skeleton.diversityPricing_congr_on_component` — the Diversity from-zero solve, rows and
  mean-matrix
  rows at the rules of `C(R)` depend only on the charge and the shares on the productions of `C(R)`.

## Modeling decisions

* **Locality is read through the iterates** (in `ComponentPassSolve`). The from-zero solve is
  the supremum of the iterates from `0`; each iterate at a rule reads only rules reachable in the
  cut skeleton, and those stay in the component (`Skeleton.mem_component_of_cutGraph_reach`).
* **No positivity, productivity or fixed-point hypothesis.** The statements hold for arbitrary
  charges and share functions, junk values included.
* **The mean-matrix rows agree at every column.** A rule of the component has the same rows in both
  pricings, so its whole mean-matrix row agrees, not only the block on the component.

## Scope

Pure locality: nothing here says what the common values are, nor that they are a fixed point.
Agreement is hypothesised on the component itself; agreement of the export vectors outside the
component is neither needed nor used.

## Tags

diversity, cut skeleton, component locality, decoupling, shares
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Decoupling of the Diversity pricing.** Two Diversity pricings, at export vectors `pool`,
`pool'` and shares `m`, `m'`, whose charges and shares agree on the productions of the rules of
`C = C(R)`, have the same from-zero solve on `C`, the same rows at the rules of `C`, and the same
mean-matrix rows at the rules of `C`. -/
theorem diversityPricing_congr_on_component {pool pool' : V → ℝ} {m m' : G.ProdFun} {R : V}
    (hγ : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      Condensation.charge G pool S q = Condensation.charge G pool' S q)
    (hmC : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S, m S q = m' S q) :
    (∀ S ∈ Condensation.component G R,
        G.diversityChargedLfp pool m S = G.diversityChargedLfp pool' m' S) ∧
    (∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows pool m S q = G.diversityRows pool' m' S q) ∧
    (∀ S ∈ Condensation.component G R, ∀ T,
      G.diversityMean pool m S T = G.diversityMean pool' m' S T) := by
  have hW : ∀ S ∈ Condensation.component G R,
      G.diversityChargedLfp pool m S = G.diversityChargedLfp pool' m' S := by
    intro S hS
    have hc := Condensation.component_eq_of_mem G hS
    exact G.cutGraph_chargedLfp_congr_charge_shares
      (fun T hT p => hγ T (hc ▸ hT) p) (fun T hT p => hmC T (hc ▸ hT) p)
  have hP : ∀ S ∈ Condensation.component G R, ∀ q : G.Production S,
      G.diversityRows pool m S q = G.diversityRows pool' m' S q := by
    intro S hS q
    have hc := Condensation.component_eq_of_mem G hS
    have hin : G.diversityInSum pool m S q = G.diversityInSum pool' m' S q := by
      rw [diversityInSum_apply, diversityInSum_apply]
      exact Finset.sum_congr rfl fun T hT => by rw [hW T (hc ▸ hT)]
    rw [diversityRows_apply, diversityRows_apply, diversityProdCharge_eq_charge_add_inSum,
      diversityProdCharge_eq_charge_add_inSum, hin, hγ S hS q, hmC S hS q, hW S hS]
  refine ⟨hW, hP, fun S hS T => ?_⟩
  rw [diversityMean_apply, diversityMean_apply]
  exact Finset.sum_congr rfl fun q _ => by rw [hP S hS q]

end Skeleton

end PricedGrammars
