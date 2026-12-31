/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.RecursiveMarkovChainFiniteSkeleton
import PricedGrammars.Countable.RecursiveMarkovChainCriterion
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# A recursive Markov chain with at most one outlet per routine: the facts of its vertex law
together

Let `𝔠` be a recursive Markov chain on countably many vertices, `Q^𝔠` its vertex law on the vertex
skeleton and `q` the finishing probabilities of `Q^𝔠`. This module states, each as one theorem, the
facts of the vertex law that the library proves in several declarations: the tree system of `Q^𝔠`
is the chain's system of equations and `q` its least solution, reached by the iterates from zero,
the `n`-th iterate the probability of height at most `n`; returning with probability one at
finitely many vertices, by the spectral radius and by the linear systems; and `q` read in the
outcome table.

## Main results

* `RecursiveMarkovChain.vertexLaw_equations_whole` — at most one outlet per routine: the
  chain's equations, `q` the least solution in `[0, 1]`, the iterates and the heights.
* `RecursiveMarkovChain.vertexLaw_returns_whole` — finitely many vertices: `q(v) = 1` iff every
  vertex reached can finish and the spectral radius on the reached vertices is at most one; a
  vertex reaching one that cannot finish returns with probability below one; where every vertex
  can finish, `q ≡ 1` iff the spectral radius is at most one iff the first linear system is
  feasible on every cyclic component; the radius is below one iff the second one is.
* `RecursiveMarkovChain.vertexLaw_outcomeProb_whole` — at most one outlet per routine:
  `q(v) = ot(v, x)` when the routine of `v` has the outlet `x`, and `q(v) = 0` when it has none.

## Modeling decisions

* The theorems are conjunctions of the library's declarations, with their hypotheses.

## Scope

* The returning criterion is at finitely many vertices (vertices in `Type`, a `Fintype`); at
  countably many vertices it does not carry
  (`PricedGrammars/Witness/RecursiveMarkovChainWitness.lean`).

## Tags

recursive Markov chain, vertex law, finishing probabilities, spectral radius, linear feasibility
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology
open MarkedGaltonWatson (generation)

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {Rt : Type*}

/-- **The chain's equations**, whole: at most one outlet per routine, the tree system of the vertex
law is `s(v) = Σ_{v′} tr(v, v′)s(v′)` at an ordinary vertex, `s(x) = 1` at an outlet,
`s(c) = s(il(c))s(rv(c, x))` at a call vertex (`s(il(c))` when the called routine has no outlet);
the finishing probabilities are its least solution in `[0, 1]`, the limit of its iterates from zero,
and the `n`-th iterate at `v` is the probability that the tree from `v` has height at most `n`. -/
theorem vertexLaw_equations_whole {V : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    (h1 : 𝔠.AtMostOneOutlet) :
    (∀ s : V → ℝ≥0∞,
      (∀ v, 𝔠.kind v = .ordinary →
        𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s v = ∑' w, 𝔠.transition v w * s w) ∧
      (∀ x, 𝔠.kind x = .outlet → 𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s x = 1) ∧
      (∀ c x, 𝔠.kind c = .call → x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)) →
        𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c =
          s (𝔠.inlet c) * s (𝔠.returnVertex c x)) ∧
      (∀ c, 𝔠.kind c = .call → 𝔠.outlets (𝔠.routine (𝔠.inlet c)) = ∅ →
        𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c = s (𝔠.inlet c))) ∧
    IsLeast {s | s ≤ 1 ∧ 𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s = s}
        (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows) ∧
      (∀ v, Tendsto (fun n => (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0 v) atTop
        (𝓝 (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v))) ∧
      ∀ n v, 𝔠.vertexLaw.productionArrayLaw {ω | generation 𝔠.vertexSkeleton.mult n v ω = ∅} =
        (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0 v :=
  ⟨generatingMap_vertexLaw_eq_equations h1, vertexLaw_equations⟩

open scoped Classical in
/-- **Returning with probability one at finitely many vertices**, whole: `q(v) = 1` iff every vertex
reached from `v` can finish and the mean matrix on the vertices reached from `v` has spectral radius
at most one; a vertex that reaches one that cannot finish has `q(v) < 1`; where every vertex can
finish, `q ≡ 1` iff the spectral radius of the mean matrix is at most one, iff the system
`{y ≥ 𝟙, M y ≤ y}` is feasible on every cyclic component of the finite vertex skeleton; and the
spectral radius is below one iff `{y ≥ 0, y − M y ≥ 𝟙}` is feasible on every cyclic component. Here
`q` is the vector of the finishing probabilities of the vertex law; with at most one outlet per
routine `q(v)` is the probability that the chain returns from `v`
(`RecursiveMarkovChain.vertexLaw_outcomeProb_whole`). -/
theorem vertexLaw_returns_whole {V : Type} [Fintype V] {𝔠 : RecursiveMarkovChain V Rt} :
    (∀ v, 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v = 1 ↔
      (∀ w, 𝔠.vertexSkeleton.Reach v w → 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w) ∧
        spectralRadius ℂ ((Matrix.of fun R S : 𝔠.vertexSkeleton.reachSet v =>
          (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R.1 S.1).toReal).map Complex.ofReal) ≤ 1) ∧
    (∀ v w, 𝔠.vertexSkeleton.Reach v w →
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w = 0 →
        𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v < 1) ∧
    ((∀ v, 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v) →
      (𝔠.vertexSkeleton.IsFinishing 𝔠.vertexLaw.rows ↔
        spectralRadius ℂ ((Matrix.of fun R S : V =>
          (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R S).toReal).map Complex.ofReal) ≤ 1)) ∧
    ((∀ v, 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v) →
      (𝔠.vertexSkeleton.IsFinishing 𝔠.vertexLaw.rows ↔
        ∀ C ∈ Condensation.cycComponents 𝔠.finiteVertexSkeleton, ∃ y : V → ℝ,
          (∀ R ∈ C, 1 ≤ y R) ∧ ∀ R ∈ C, ∑ S ∈ C,
            𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw R S * y S ≤ y R)) ∧
    ((𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw).realRadius ≤ 1 ↔
      ∀ C ∈ Condensation.cycComponents 𝔠.finiteVertexSkeleton, ∃ y : V → ℝ,
        (∀ R ∈ C, 1 ≤ y R) ∧ ∀ R ∈ C, ∑ S ∈ C,
          𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw R S * y S ≤ y R) ∧
    ((𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw).realRadius < 1 ↔
      ∀ C ∈ Condensation.cycComponents 𝔠.finiteVertexSkeleton, ∃ y : V → ℝ,
        (∀ R ∈ C, 0 ≤ y R) ∧ ∀ R ∈ C, 1 ≤ y R - ∑ S ∈ C,
          𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw R S * y S) :=
  ⟨vertexLaw_returns_iff.1, vertexLaw_returns_iff.2.1, vertexLaw_returns_iff.2.2,
    vertexLaw_returns_iff_linearSystems⟩

/-- **One outlet in the outcome table**, whole: at most one outlet per routine, the finishing
probabilities of the vertex law are `q(v) = ot(v, x)` when the routine of `v` has the outlet `x`,
and `q(v) = 0` when it has none. -/
theorem vertexLaw_outcomeProb_whole {V : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    (h1 : 𝔠.AtMostOneOutlet) :
    (∀ v x, x ∈ 𝔠.outlets (𝔠.routine v) →
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v =
        𝔠.outcomeProb (𝔠.pair v (some x))) ∧
    (∀ v, 𝔠.outlets (𝔠.routine v) = ∅ →
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v = 0) :=
  ⟨fun _ _ hx => extinctionVector_vertexLaw_eq_outcomeProb h1 hx,
    fun _ he => extinctionVector_vertexLaw_eq_zero h1 he⟩

end RecursiveMarkovChain

end PricedGrammars
