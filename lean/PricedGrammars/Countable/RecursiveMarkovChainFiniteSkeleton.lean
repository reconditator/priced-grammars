/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.RecursiveMarkovChain
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Countable.RecursiveMarkovChainCriterion
import PricedGrammars.Pricing.CyclicBlockRadius

/-!
# A recursive Markov chain on finitely many vertices: the finite vertex skeleton

Let `𝔠` be a recursive Markov chain on a finite set of vertices. Its vertex skeleton has finitely
many rules and finitely many productions at each: it is a finite skeleton
(`RecursiveMarkovChain.finiteVertexSkeleton`), whose countable form is the vertex skeleton
(`RecursiveMarkovChain.toCountableSkeleton_finiteVertexSkeleton`), and the vertex law read in `ℝ`
(`RecursiveMarkovChain.finiteVertexLaw`) has the mean matrix of the vertex law. So the linear
systems that decide the spectral radius of a finite skeleton block by block apply: where every
vertex can finish, the finishing probabilities `q` of the vertex law are all one (with at most one
outlet per routine: the chain returns with probability one from every vertex) iff, on every cyclic
component of the finite vertex skeleton, the system `{y ≥ 𝟙, M y ≤ y}` is feasible; and the spectral
radius is below one iff `{y ≥ 0, y − M y ≥ 𝟙}` is feasible on every cyclic component.

## Main definitions

* `RecursiveMarkovChain.finiteVertexSkeleton` — the vertex skeleton as a finite skeleton.
* `RecursiveMarkovChain.finiteVertexLaw` — the vertex law read in `ℝ`.

## Main results

* `RecursiveMarkovChain.toCountableSkeleton_finiteVertexSkeleton` — the countable form of the
  finite vertex skeleton is the vertex skeleton.
* `RecursiveMarkovChain.meanMatrix_finiteVertexLaw` — its mean matrix is the vertex law's mean
  matrix read in `ℝ`.
* `RecursiveMarkovChain.vertexLaw_returns_iff_linearSystems` — where every vertex can finish
  (`q > 0` everywhere), `q ≡ 1` iff the first linear system is feasible on every cyclic component;
  the spectral radius is at most one, resp. below one, iff the first, resp. the second, system is
  feasible on every cyclic component.

## Modeling decisions

* The vertices form a `Fintype` in `Type` (the finite skeleton's productions live in `Type`); a
  production of a vertex is a step of the vertex skeleton, with the surcharge zero.
* The law is read in `ℝ` by `ENNReal.toReal`; the vertex law's rows are at most one, so nothing is
  lost.

## Scope

* Finitely many vertices only; at countably many vertices the criterion does not carry
  (`PricedGrammars/Witness/RecursiveMarkovChainWitness.lean`).

## Tags

recursive Markov chain, vertex skeleton, finite skeleton, spectral radius, linear feasibility
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {Rt : Type*}

theorem vertexRow_ne_top {V : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V] (v : V)
    (p : 𝔠.vertexSkeleton.Production v) : 𝔠.vertexRow v p ≠ ⊤ := by
  unfold vertexRow
  split_ifs
  · exact PMF.apply_ne_top _ _
  · exact ENNReal.one_ne_top

variable {V : Type} (𝔠 : RecursiveMarkovChain V Rt) [Fintype V]

open scoped Classical in
/-- **The finite vertex skeleton** of a chain on finitely many vertices: the vertex skeleton as a
finite skeleton, with the surcharge zero. -/
def finiteVertexSkeleton : Skeleton V where
  Production v := {v' : V // 𝔠.IsVertexStep v v'}
  eFin _ := inferInstance
  nonempty v := let ⟨v', hv'⟩ := 𝔠.exists_isVertexStep v; ⟨⟨v', hv'⟩⟩
  mult v p := 𝔠.vertexMult v p.1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The vertex law read in `ℝ`** on the finite vertex skeleton. -/
def finiteVertexLaw : 𝔠.finiteVertexSkeleton.ProdFun :=
  fun v p => (𝔠.vertexRow v p).toReal

variable {𝔠}

/-- **The countable form of the finite vertex skeleton is the vertex skeleton.** -/
theorem toCountableSkeleton_finiteVertexSkeleton :
    𝔠.finiteVertexSkeleton.toCountableSkeleton = 𝔠.vertexSkeleton := by
  simp only [Skeleton.toCountableSkeleton, vertexSkeleton, finiteVertexSkeleton]
  congr
  funext v p
  exact Finsupp.equivFunOnFinite_symm_coe _

/-- The vertex law read in `ℝ` is strictly positive. -/
theorem isPositiveLaw_finiteVertexLaw : 𝔠.finiteVertexSkeleton.IsPositiveLaw 𝔠.finiteVertexLaw :=
  fun v p => ENNReal.toReal_pos (isPositiveLaw_vertexLaw v p).ne' (vertexRow_ne_top v p)

/-- **The mean matrix of the finite vertex skeleton is the vertex law's mean matrix** read in
`ℝ`. -/
theorem meanMatrix_finiteVertexLaw :
    𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw =
      Matrix.of fun R S => (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R S).toReal := by
  ext R S
  let _ : Fintype (𝔠.vertexSkeleton.Production R) :=
    𝔠.finiteVertexSkeleton.instFintypeProduction R
  rw [Skeleton.meanMatrix, Matrix.of_apply, Matrix.of_apply, CountableSkeleton.meanMatrix_apply,
    tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rfl
  · intro p _
    exact ENNReal.mul_ne_top (vertexRow_ne_top R p) (ENNReal.natCast_ne_top _)

/-- **Returning with probability one, decided by linear systems** (finitely many vertices): where
every vertex can finish, the vertex law finishes from every vertex (with at most one outlet per
routine: the chain returns with probability one from every vertex) iff the system `{y ≥ 𝟙, M y ≤ y}`
is feasible on every cyclic component of the finite vertex skeleton; and the spectral radius of the
mean matrix is at most one, resp. below one, iff the first, resp. the second, system
`{y ≥ 0, y − M y ≥ 𝟙}` is feasible on every cyclic component. -/
theorem vertexLaw_returns_iff_linearSystems [DecidableEq V] :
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
          𝔠.finiteVertexSkeleton.meanMatrix 𝔠.finiteVertexLaw R S * y S) := by
  have h1 := Skeleton.realRadius_meanMatrix_le_one_iff_forall_subinvariant
    (isPositiveLaw_finiteVertexLaw (𝔠 := 𝔠))
  have h2 := Skeleton.realRadius_meanMatrix_lt_one_iff_forall_gap
    (isPositiveLaw_finiteVertexLaw (𝔠 := 𝔠))
  refine ⟨fun hpos => ?_, h1, h2⟩
  rw [(vertexLaw_returns_iff (𝔠 := 𝔠)).2.2 hpos, ← h1, ← meanMatrix_finiteVertexLaw,
    Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, ENNReal.ofReal_one]
  exact ⟨fun h => by convert h, fun h => by convert h⟩

end RecursiveMarkovChain

end PricedGrammars
