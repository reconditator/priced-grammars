/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet
public import PricedGrammars.Countable.RecursiveMarkovChainStackRun
import PricedGrammars.Countable.RecursiveMarkovChainEveryOutletPriced
import PricedGrammars.Countable.RecursiveMarkovChainPriced

/-!
# A recursive Markov chain with priced rows returns on its stack

At a charge with a charge floor on a productive skeleton, a share profile prices a strictly positive
law. Read as the rows of a recursive Markov chain, that law gives a chain whose run on stack
configurations returns with probability one from every vertex: when the profile sits on the vertex
skeleton at every outlet, with finitely many outlets returned by at each call; and when it sits on
the vertex skeleton, with at most one outlet in every routine.

## Main results

* `RecursiveMarkovChain.stackRun_returnPaths_pricedLaw_everyOutlet` — at a share profile on the
  vertex skeleton at every outlet, where every call returns by finitely many outlets, the run of the
  chain with the priced rows returns with probability one from every vertex.
* `RecursiveMarkovChain.stackRun_returnPaths_pricedLaw` — the same at a share profile on the vertex
  skeleton of a chain with at most one outlet in every routine.

## Modeling decisions

* **The priced rows** are those of the law priced at the least fixed point `Γ̄_sp`, read on the
  chain's vertices by `RecursiveMarkovChain.ofVertexLaw`. No row of the given chain is changed.
* **The run** is `RecursiveMarkovChain.stackRun` of the chain with those rows, and returning is
  `RecursiveMarkovChain.returnPaths`.

## Scope

* The productivity of the skeleton and the charge floor are assumed.
* Without `RecursiveMarkovChain.AtMostOneOutlet` the second result fails: at
  `RecursiveMarkovChain.ChosenOutletWitness.exists_shareProfile_returnPaths_lt_extinct` a share
  profile on the vertex skeleton prices a chain whose run returns with probability `37/163`.

## Tags

recursive Markov chain, stack configuration, share profile, priced law, charge floor, return
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}

/-- **Every share profile at every outlet prices a chain whose run returns.** Let every call return
by finitely many outlets, the vertex skeleton at every outlet be productive, `γ` a charge on it with
a charge floor and `sp` a share profile on it. The run on stack configurations of the chain with the
priced rows returns with probability one from every vertex. -/
theorem stackRun_returnPaths_pricedLaw_everyOutlet (h𝔣 : 𝔠.FiniteReturns)
    (hP : (𝔠.everyOutletSkeleton h𝔣).Productive)
    {γ : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0}
    (hfl : (𝔠.everyOutletSkeleton h𝔣).HasChargeFloor γ)
    {sp : ∀ v, (𝔠.everyOutletSkeleton h𝔣).Production v → ℝ≥0∞}
    (hsp : (𝔠.everyOutletSkeleton h𝔣).IsShareProfile sp) (v : V) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    let 𝔠' := 𝔠.ofVertexLaw (𝔠.everyOutletLawToVertex h𝔣 h.pricedLaw)
    𝔠'.stackRun v 𝔠'.returnPaths = 1 :=
  (stackRun_returnPaths v).trans ((pricedLaw_everyOutlet_returns h𝔣 hP hfl hsp).2 v).2.1

/-- The finishing probabilities of the vertex law of the chain read from a strictly positive law are
the law's own. -/
theorem extinctionVector_vertexLaw_ofVertexLaw (Q : 𝔠.vertexSkeleton.ProperLaw)
    (hQ : IsPositiveLaw Q) :
    (𝔠.ofVertexLaw Q).vertexSkeleton.extinctionVector (𝔠.ofVertexLaw Q).vertexLaw.rows =
      𝔠.vertexSkeleton.extinctionVector Q.rows := by
  have key : ∀ {G G' : CountableSkeleton V}, G = G' → ∀ (L : G.ProperLaw) (L' : G'.ProperLaw),
      L ≍ L' → G.extinctionVector L.rows = G'.extinctionVector L'.rows := by
    rintro G _ rfl L L' h
    rw [eq_of_heq h]
  exact key (vertexSkeleton_ofVertexLaw Q hQ) _ _ (vertexLaw_ofVertexLaw Q hQ)

/-- **With at most one outlet in every routine, every share profile on the vertex skeleton prices a
chain whose run returns.** On a productive vertex skeleton, at a charge with a charge floor, the run
on stack configurations of the chain with the priced rows returns with probability one from every
vertex. -/
theorem stackRun_returnPaths_pricedLaw (h1 : 𝔠.AtMostOneOutlet)
    (hP : 𝔠.vertexSkeleton.Productive) {γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0}
    (hfl : 𝔠.vertexSkeleton.HasChargeFloor γ)
    {sp : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0∞}
    (hsp : 𝔠.vertexSkeleton.IsShareProfile sp) (v : V) :
    let h := isSolvedCharge_chargedLfp_of_hasChargeFloor hP hsp hfl
    (𝔠.ofVertexLaw h.pricedLaw).stackRun v (𝔠.ofVertexLaw h.pricedLaw).returnPaths = 1 := by
  intro h
  obtain ⟨hpos, hfin⟩ := 𝔠.pricedLaw_tree_finite_of_hasChargeFloor hP hfl hsp
  have h1' : (𝔠.ofVertexLaw h.pricedLaw).AtMostOneOutlet := h1
  rw [stackRun_returnPaths_eq_extinctionVector h1',
    extinctionVector_vertexLaw_ofVertexLaw _ hpos, ← productionArrayLaw_extinct]
  exact (hfin v).1

end RecursiveMarkovChain

end PricedGrammars

end
