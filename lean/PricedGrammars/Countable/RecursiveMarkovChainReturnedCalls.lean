/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.TreeTransform
public import PricedGrammars.Countable.RecursiveMarkovChainNoReturn

/-!
# The returned calls of the no-return line are trees of the chain conditioned on its outlet

Let `𝔠` be a recursive Markov chain on countably many vertices, `Q^oc` its outcome law on the
pairs with `ot > 0` and `Q_x` the chain conditioned on its outlet
(`RecursiveMarkovChain.outletConditionedLaw`), on the pairs of the outlet part with `ot > 0`. From
a pair of the outlet part the tree of `Q^oc` never leaves the outlet part, and there the two laws
have the same rows; so, read over the pairs, the tree law of `Q^oc` from such a pair is the tree
law of `Q_x` from it. With the product formula of the no-return line
(`RecursiveMarkovChain.productionArrayLaw_noReturnLineCylinder`) this states the returned calls
whole: given the productions applied along the line they are independent, each a tree of the law
of the chain conditioned on its outlet, from its pair.

## Main results

* `RecursiveMarkovChain.map_extendTree_treeLaw_outcomeLaw` — from a pair `(v, x)` with
  `ot(v, x) > 0`, the tree law of the outcome law, read over the pairs, is the tree law of the
  chain conditioned on its outlet, read over the pairs.
* `RecursiveMarkovChain.returnedCalls` — the returned calls of the no-return line: the product
  formula given the productions along the line, every returned call at a pair of the outlet part,
  and its tree of the law of the chain conditioned on its outlet.

## Modeling decisions

* **Read over the pairs.** The two tree laws live on trees labelled by two different sets of
  pairs (`ot > 0` and the outlet part with `ot > 0`); both are read over all pairs by
  `MarkedGaltonWatson.extendTree`, and compared there.
* The comparison goes through the process on all pairs with the rows of each law on its own set
  and a point mass elsewhere, which from a pair of the outlet part is never read.

## Scope

* The independence is the product formula of a joint probability, the elementary form of
  conditional independence given the discrete sequence of productions along the line.

## Tags

recursive Markov chain, outcome law, no-return line, returned call, conditioned law, tree law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open MarkedGaltonWatson (extendTree treeLaw)
open scoped MarkedGaltonWatson

namespace PricedGrammars

open scoped CountableSkeleton.ProductionSpace

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

open scoped Classical in
/-- The row measure of a proper law on the sub-skeleton of a set `A` of rules, extended to every
rule by a point mass off `A`. -/
def extendedRowMeasure {W : Type*} {G : CountableSkeleton W} {A : Set W}
    (Q : (G.componentSkeleton A).ProperLaw) (R : W) : Measure (G.Production R) :=
  if h : R ∈ A then Q.productionMeasure ⟨R, h⟩ else Measure.dirac (Classical.arbitrary _)

/-- The extended row measure of a proper law is a probability measure at every rule. -/
instance isProbabilityMeasure_extendedRowMeasure {W : Type*} {G : CountableSkeleton W}
    {A : Set W} (Q : (G.componentSkeleton A).ProperLaw) (R : W) :
    IsProbabilityMeasure (extendedRowMeasure Q R) := by
  unfold extendedRowMeasure
  split <;> infer_instance

theorem extendedRowMeasure_val {W : Type*} {G : CountableSkeleton W} {A : Set W}
    (Q : (G.componentSkeleton A).ProperLaw) :
    (fun R : A => extendedRowMeasure Q R.1) = Q.productionMeasure := by
  funext R
  rw [extendedRowMeasure, dif_pos R.2]

/-- Almost surely a production drawn from a proper law has positive probability. -/
theorem ae_rows_ne_zero_productionMeasure {W : Type*} {G : CountableSkeleton W}
    (Q : G.ProperLaw) (R : W) : ∀ᵐ p ∂Q.productionMeasure R, Q.rows R p ≠ 0 := by
  rw [ae_iff, ProperLaw.productionMeasure, PMF.toMeasure_apply_eq_zero_iff _
    MeasurableSet.of_discrete, Set.disjoint_left]
  intro p hp hp0
  exact hp (not_not.1 hp0)

/-- The tree law of a proper law on the sub-skeleton of `A`, read over every rule, is the tree law
of its extended rows, when the process never leaves `A`. -/
theorem map_extendTree_treeLaw_extended {W : Type*} [Countable W] {G : CountableSkeleton W}
    {A : Set W} (Q : (G.componentSkeleton A).ProperLaw)
    (hA : ∀ R : A, ∀ p, Q.rows R p ≠ 0 → ∀ S, G.mult R.1 p S ≠ 0 → S ∈ A) (R : A) :
    (Q.treeLaw R).map (extendTree A) = treeLaw G.mult (extendedRowMeasure Q) R.1 := by
  have h := MarkedGaltonWatson.map_extendTree_treeLaw (c := G.mult) A
    (μ := extendedRowMeasure Q) measurableChildren_mult (fun R => by
      rw [show extendedRowMeasure Q R.1 = Q.productionMeasure R from
        congrFun (extendedRowMeasure_val Q) R]
      filter_upwards [ae_rows_ne_zero_productionMeasure Q R] with p hp
      exact hA R p hp) R
  rw [← h, extendedRowMeasure_val Q]
  rfl

/-- **From a pair of the outlet part the outcome law's tree is the chain's tree conditioned on
its outlet**: for a pair `(v, x)` with `ot(v, x) > 0`, the tree law of the outcome law from it and
the tree law of `RecursiveMarkovChain.outletConditionedLaw` from it, both read over the pairs, are
equal. -/
theorem map_extendTree_treeLaw_outcomeLaw (R : {R | 0 < 𝔠.outcomeTotal R}) :
    (𝔠.outcomeLaw.treeLaw ⟨R.1, ((outcomeTotal_pos_iff R.1).1 R.2).2⟩).map
        (extendTree (P := 𝔠.outcomeSkeleton.Production) {R | 0 < 𝔠.outcomeProb R}) =
      (𝔠.outletConditionedLaw.treeLaw R).map
        (extendTree (P := 𝔠.outcomeSkeleton.Production) {R | 0 < 𝔠.outcomeTotal R}) := by
  -- the outcome law never leaves the pairs with `ot > 0`
  have h₁ : ∀ R : {R | 0 < 𝔠.outcomeProb R}, ∀ p, 𝔠.outcomeLaw.rows R p ≠ 0 →
      ∀ S, 𝔠.outcomeSkeleton.mult R.1 p S ≠ 0 → S ∈ {R | 0 < 𝔠.outcomeProb R} :=
    fun _ _ hp _ hS => outcomeProb_pos_of_outcomeLaw_rows_ne_zero hp hS
  -- the conditioned law never leaves the outlet part with `ot > 0`
  have h₂ : ∀ R : {R | 0 < 𝔠.outcomeTotal R}, ∀ p, 𝔠.outletConditionedLaw.rows R p ≠ 0 →
      ∀ S, 𝔠.outcomeSkeleton.mult R.1 p S ≠ 0 → S ∈ {R | 0 < 𝔠.outcomeTotal R} := by
    intro R p hp S hS
    by_contra h0
    exact hp (tableConditionedLawOn_rows_eq_zero (G := 𝔠.outcomeSkeleton) (ω := 𝔠.outcomeTable)
      (generatingMap_extinctionVector _) _ R p hS (nonpos_iff_eq_zero.1 (not_lt.1 h0)))
  rw [map_extendTree_treeLaw_extended _ h₁, map_extendTree_treeLaw_extended _ h₂]
  -- both are the process on all pairs; from the outlet part they read the same rows
  have hW : ∀ R : {R | 0 < 𝔠.outcomeTotal R}, 0 < 𝔠.outcomeProb R.1 :=
    fun R => ((outcomeTotal_pos_iff R.1).1 R.2).2
  have h₁' : ∀ R : {R | 0 < 𝔠.outcomeTotal R}, ∀ᵐ p ∂extendedRowMeasure 𝔠.outcomeLaw R.1,
      ∀ S, 𝔠.outcomeSkeleton.mult R.1 p S ≠ 0 → S ∈ {R | 0 < 𝔠.outcomeTotal R} := by
    intro R
    rw [extendedRowMeasure, dif_pos (show R.1 ∈ {R | 0 < 𝔠.outcomeProb R} from hW R)]
    filter_upwards [ae_rows_ne_zero_productionMeasure 𝔠.outcomeLaw ⟨R.1, hW R⟩] with p hp S hS
    refine (outcomeTotal_pos_iff S).2
      ⟨snd_ne_none_of_mult_ne_zero ?_ p hS, h₁ ⟨R.1, hW R⟩ p hp S hS⟩
    exact ((outcomeTotal_pos_iff R.1).1 R.2).1
  have h₂' : ∀ R : {R | 0 < 𝔠.outcomeTotal R}, ∀ᵐ p ∂extendedRowMeasure 𝔠.outletConditionedLaw R.1,
      ∀ S, 𝔠.outcomeSkeleton.mult R.1 p S ≠ 0 → S ∈ {R | 0 < 𝔠.outcomeTotal R} := by
    intro R
    rw [extendedRowMeasure, dif_pos R.2]
    filter_upwards [ae_rows_ne_zero_productionMeasure 𝔠.outletConditionedLaw R] with p hp
    exact h₂ R p hp
  have e₁ := MarkedGaltonWatson.map_extendTree_treeLaw (c := 𝔠.outcomeSkeleton.mult)
    {R | 0 < 𝔠.outcomeTotal R} (μ := extendedRowMeasure 𝔠.outcomeLaw) measurableChildren_mult
    h₁' R
  have e₂ := MarkedGaltonWatson.map_extendTree_treeLaw (c := 𝔠.outcomeSkeleton.mult)
    {R | 0 < 𝔠.outcomeTotal R} (μ := extendedRowMeasure 𝔠.outletConditionedLaw)
    measurableChildren_mult h₂' R
  rw [← e₁, ← e₂]
  congr 3
  funext S
  rw [extendedRowMeasure, dif_pos (show S.1 ∈ {R | 0 < 𝔠.outcomeProb R} from hW S),
    extendedRowMeasure, dif_pos S.2,
    ProperLaw.productionMeasure, ProperLaw.productionMeasure]
  congr 1
  ext p
  exact outcomeLaw_rows_eq_outletConditionedLaw ⟨S.1, hW S⟩ ((outcomeTotal_pos_iff S.1).1 S.2).1 p

open Classical in
/-- **The returned calls of the no-return line.** Given the productions applied along the line,
the subtrees at the returned calls are independent (the probability that the productions along
the line are `ps` and the returned calls lie in given events is the probability of the
productions times the product of the probabilities of the events); every returned call at a
production of positive probability holds a pair `(v, x)` of the outlet part with `ot(v, x) > 0`;
and its tree, read over the pairs, has the law of the chain conditioned on its outlet from that
pair. -/
theorem returnedCalls (ps : List (Σ T : {R | 0 < 𝔠.outcomeProb R},
      𝔠.outcomeSkeleton.Production T.1)) (R : {R | 0 < 𝔠.outcomeProb R})
    (B : ℕ → {R | 0 < 𝔠.outcomeProb R} × ℕ → Set (MarkedGaltonWatson.Sample
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).Production))
    (hB : ∀ k s, MeasurableSet (B k s)) :
    𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps B) =
        𝔠.outcomeLaw.productionArrayLaw (𝔠.noReturnLineCylinder R ps fun _ _ => Set.univ) *
          𝔠.offLineProd B ps ∧
    ∀ T : {R | 0 < 𝔠.outcomeProb R}, T.1.1.2 = none → ∀ p, 𝔠.outcomeLaw.rows T p ≠ 0 →
      ∀ s ∈ 𝔠.offLineRefs T p, ∃ h : 0 < 𝔠.outcomeTotal s.1.1,
        (𝔠.outcomeLaw.treeLaw s.1).map
            (extendTree (P := 𝔠.outcomeSkeleton.Production) {R | 0 < 𝔠.outcomeProb R}) =
          (𝔠.outletConditionedLaw.treeLaw ⟨s.1.1, h⟩).map
            (extendTree (P := 𝔠.outcomeSkeleton.Production) {R | 0 < 𝔠.outcomeTotal R}) := by
  refine ⟨productionArrayLaw_noReturnLineCylinder ps R B hB, fun T hT p hp s hs => ?_⟩
  have h : 0 < 𝔠.outcomeTotal s.1.1 :=
    (outcomeTotal_pos_iff s.1.1).2 ⟨offLineRefs_snd_ne_none hT hp hs, s.1.2⟩
  exact ⟨h, map_extendTree_treeLaw_outcomeLaw ⟨s.1.1, h⟩⟩

end RecursiveMarkovChain

end PricedGrammars
