/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PooledPart
import PricedGrammars.Countable.PooledPartInfiniteUnion

/-!
# The pooled estimate from finitely many parts of the references

The average of the pooled production charges at a rule `R` is the average charge of its productions
plus a sum over the rules that `R` references. When these rules are covered by finitely many sets,
and almost surely the part of the sum through each set converges to its value under the law, the
pooled estimate of independent draws converges almost surely at every production of `R`. This is
proved for a law that finishes from the start, jointly independent draws, a positive charge and a
visited rule `R` of finite expected charge. The sets may be of different kinds, each served by its
own criterion.

## Main results

* `CountableSkeleton.pooledPartConsistent_iUnion_of_finite` — finitely many sets through which the
  pooled part is strongly consistent have a union through which it is.
* `CountableSkeleton.ae_tendsto_pooledEstimate_of_parts` — the almost sure convergence of the pooled
  estimate at every production of `R` from finitely many such sets that cover its references.

## Modeling decisions

* The covering is asked only of the rules `S` with `M_Q(R, S) ≠ 0`, `M_Q(R, S)` the expected number
  of references from `R` to `S` (`CountableSkeleton.meanMatrix`): almost surely no draw takes a
  production from `R` that references another rule.
* The sets may overlap and may hold rules that `R` does not reference.

## Scope

* `R` is a visited rule of finite expected charge; nothing is asked of the expected charge from the
  start. The parts are finitely many.

## Tags

pooled estimate, strong consistency, independent draws, referenced rules
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))
  (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
  {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ) {R : V}
  (hv : G.treeLawVisitation Q.rows s R ≠ 0) (hfin : G.expectedCharge γ Q.rows R ≠ ⊤)
include hm hlaw hind hγ hv hfin

/-- Finitely many sets of rules through which the pooled part is strongly consistent have a union
through which it is. Here `R` is a visited rule of finite expected charge, the charge is positive on
every production, and the draws are jointly independent derivations from `s`, each with the law of
`Q`, which finishes from `s`. -/
theorem pooledPartConsistent_iUnion_of_finite {ι : Type*} [Finite ι] {U : ι → Set V}
    (h : ∀ i, PooledPartConsistent γ Q P Y R (U i)) :
    PooledPartConsistent γ Q P Y R (⋃ i, U i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ t : Finset ι, PooledPartConsistent γ Q P Y R (⋃ i ∈ t, U i) := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      simpa using pooledPartConsistent_of_finite Q hs hm hlaw hind hγ hv hfin Set.finite_empty
    | insert i t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact PooledPartConsistent.union Q hs hm hlaw hind hγ hv hfin (h i) ih
  simpa using key Finset.univ

/-- **The pooled estimate from finitely many parts**: at a visited rule `R` of finite expected
charge, where finitely many sets cover the rules that `R` references with positive probability and
the pooled part through each is strongly consistent, almost surely the pooled estimate tends to the
exact read-off at every production of `R`. Here the charge is positive on every production, and the
draws are jointly independent derivations from `s`, each with the law of `Q`, which finishes from
`s`. -/
theorem ae_tendsto_pooledEstimate_of_parts (m0 : ∀ R, G.Production R → ℝ≥0∞) {ι : Type*} [Finite ι]
    {U : ι → Set V} (h : ∀ i, PooledPartConsistent γ Q P Y R (U i))
    (hcov : ∀ S, G.meanMatrix Q.rows R S ≠ 0 → ∃ i, S ∈ U i) :
    ∀ᵐ ω ∂P, ∀ p : G.Production R, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => Y i ω) n).pooledEstimate γ m0 R p) atTop
      (𝓝 (G.chartInv γ Q R p)) := by
  have h1 := pooledPartConsistent_iUnion_of_finite Q hs hm hlaw hind hγ hv hfin h
  have h2 : PooledPartConsistent γ Q P Y R (⋃ i, U i)ᶜ :=
    pooledPartConsistent_of_tsum_sqrt_ne_top Q hs hm hlaw hind hγ hv hfin (by
      rw [ENNReal.tsum_eq_zero.2 fun S => ?_]
      · exact ENNReal.zero_ne_top
      · have h0 : G.meanMatrix Q.rows R S = 0 := by
          by_contra hne
          exact S.2 (Set.mem_iUnion.2 (hcov S hne))
        rw [h0, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num)])
  have h3 := PooledPartConsistent.union Q hs hm hlaw hind hγ hv hfin h1 h2
  rw [Set.union_compl_self] at h3
  filter_upwards [ae_tendsto_pooledEstimate_of_pooledPart Q hs hm hlaw hind hγ hv hfin m0 h3]
    with ω hω using hω.2

end CountableSkeleton

end PricedGrammars
