/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.TreeTransform
public import PricedGrammars.Countable.RecursiveMarkovChainNoReturn
import PricedGrammars.Countable.RecursiveMarkovChainReturnedCalls
import PricedGrammars.Countable.RecursiveMarkovChainVertexLaw

/-!
# Recursive Markov chains: at most two references per production, the conditioned rows at one
outlet, the returned calls

Three facts on a recursive Markov chain with countably many vertices, each stated as one theorem.
Every production of the vertex skeleton has at most two references. With at most one outlet in every
routine, the chain conditioned on its outlet has, at a pair `(v, x)` with positive tree total, the
rows of the vertex law conditioned by its finishing probabilities `q` at `v`, read along the
identification of the pair `(v, x)` with the vertex `v` (a production of the pair with the
production of the vertex that has the same target). And a returned call of a production of positive
probability at a no-return pair sits at a pair of the outlet part with positive tree total, where
its tree has the law of the chain conditioned on its outlet.

## Main results

* `RecursiveMarkovChain.vertexSkeleton_refsBoundedBy_two` — every production of the vertex skeleton
  has at most two references (every chain, any number of outlets).
* `RecursiveMarkovChain.outletConditionedLaw_rows_eq_vertexLaw` — under at most one outlet per
  routine, a row of the chain conditioned on its outlet at a pair `(v, x)` of positive tree total
  is the row of the vertex law conditioned by `q` at `v`, at the production with the same target.
* `RecursiveMarkovChain.returnedCall_treeLaw` — at a production of positive probability of a
  no-return pair, every returned call is at a pair of positive tree total and its tree, read over
  all pairs, has the law of the chain conditioned on its outlet from that pair.

## Modeling decisions

* The productions of the two skeletons are named by their targets: `some v′` at an ordinary vertex
  of the outcome skeleton, `v′` at an ordinary vertex of the vertex skeleton. The identification
  is the hypothesis that the two names agree at an ordinary vertex; at an outlet or a call vertex
  no hypothesis is needed (each side has one production of positive weight at a pair of positive
  tree total, and the identity holds for every pair of productions there).
* The conditioned rows of the vertex law are `CountableSkeleton.fixedPointDualRows` at the
  finishing probabilities, `Q(p|v)·Π_w q(w)^{c_p(w)}/q(v)`.

## Scope

* The identification of the conditioned rows assumes at most one outlet in every routine; with
  several outlets the vertex skeleton is not the chain's encoding.
* The returned-call statement is the tree-law half of `RecursiveMarkovChain.returnedCalls`; the
  independence of the returned calls given the line is that theorem's other conjunct.

## Tags

recursive Markov chain, vertex skeleton, outcome skeleton, conditioned law, returned call
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory
open scoped MarkedGaltonWatson

namespace PricedGrammars

open scoped CountableSkeleton.ProductionSpace

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} [Countable V]

/-- **Every production of the vertex skeleton has at most two references**: `⟨v′⟩` at an ordinary
vertex, no references at an outlet, `⟨il(c)⟩⟨rv(c, x)⟩` or `⟨il(c)⟩` at a call vertex. -/
theorem vertexSkeleton_refsBoundedBy_two (𝔠 : RecursiveMarkovChain V Rt) :
    𝔠.vertexSkeleton.RefsBoundedBy 2 := by
  classical
  intro v p
  unfold CountableSkeleton.refCount
  rcases hk : 𝔠.kind v
  · rw [vertexSkeleton_mult_outlet hk]; simp
  · rw [vertexSkeleton_mult_ordinary hk]; simp
  · rw [vertexSkeleton_mult_call hk, map_add, Finsupp.degree_single]
    unfold callReturnMult
    split_ifs <;> simp

variable {𝔠 : RecursiveMarkovChain V Rt}

/-- At most one outlet per routine, the finishing probability `q(w)` of the vertex law is the tree
total at `(w, y)` for an outlet `y` of the routine of `w`. -/
theorem extinctionVector_vertexLaw_eq_outcomeTotal (h1 : 𝔠.AtMostOneOutlet) {w y : V}
    (hy : y ∈ 𝔠.outlets (𝔠.routine w)) :
    𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w = 𝔠.outcomeTotal (𝔠.pair w (some y)) := by
  rw [extinctionVector_vertexLaw_eq_outcomeProb h1 hy, outcomeProb_pair_some hy]

/-- **The chain conditioned on its outlet is the vertex law's conditioned law** under at most one
outlet in every routine: at a pair `(v, x)` with positive tree total, the conditioned row of a
production equals the row of the vertex law conditioned by its finishing probabilities `q` at `v`,
at the production with the same target (matched by `hp` at an ordinary vertex). -/
theorem outletConditionedLaw_rows_eq_vertexLaw (h1 : 𝔠.AtMostOneOutlet)
    (R : {R | 0 < 𝔠.outcomeTotal R}) (p : 𝔠.outcomeSkeleton.Production R.1)
    (p' : 𝔠.vertexSkeleton.Production R.1.1.1)
    (hp : 𝔠.kind R.1.1.1 = .ordinary → p.1 = some p'.1) :
    𝔠.outletConditionedLaw.rows R p = 𝔠.vertexSkeleton.fixedPointDualRows 𝔠.vertexLaw.rows
      (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows) R.1.1.1 p' := by
  classical
  obtain ⟨⟨⟨v, o⟩, hvo⟩, hR⟩ := R
  obtain ⟨hne, -⟩ := (outcomeTotal_pos_iff _).1 hR
  obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hne
  have hx : x ∈ 𝔠.outlets (𝔠.routine v) := hvo
  have hpair : 𝔠.pair v (some x) = ⟨(v, some x), hvo⟩ := pair_of_isOutcome hvo
  have hqv : 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v =
      𝔠.outcomeTotal ⟨(v, some x), hvo⟩ := by
    rw [extinctionVector_vertexLaw_eq_outcomeTotal h1 hx, hpair]
  have hq : ∀ w, 𝔠.routine w = 𝔠.routine v →
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w =
        𝔠.outcomeTotal (𝔠.pair w (some x)) := fun w hw =>
    extinctionVector_vertexLaw_eq_outcomeTotal h1 (by rw [hw]; exact hx)
  rw [outletConditionedLaw_rows, fixedPointDualRows_apply, fixedPointDualRows_apply]
  dsimp only at hp ⊢
  rw [hqv]
  rcases hk : 𝔠.kind v
  · -- an outlet
    obtain ⟨-, hb, ht⟩ := outcomeTable_outlet (R := ⟨(v, some x), hvo⟩) hk p
    have hxv : x = v := h1 _ hx ⟨hk, rfl⟩
    subst hxv
    rw [hb, ht, vertexLaw_rows_of_not_ordinary (by rw [hk]; decide),
      vertexSkeleton_mult_outlet hk]
    simp
  · -- an ordinary vertex
    obtain ⟨w, hpw, hw0, ht, hb⟩ := outcomeTable_ordinary (R := ⟨(v, some x), hvo⟩) hk p
    have hww : w = p'.1 := Option.some_injective _ (hpw.symm.trans (hp hk))
    subst hww
    rw [ht, hb, vertexLaw_rows_ordinary hk, vertexSkeleton_mult_ordinary hk,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      hq _ (𝔠.transition_routine v hk _ hw0)]
  · -- a call vertex
    cases hp1 : p.1 with
    | none =>
      rcases outcomeTable_call_none (R := ⟨(v, some x), hvo⟩) hk p hp1 with h | h
      · exact absurd h.1 (Option.some_ne_none x)
      · exact absurd (outcomeTotal_call_of_empty hk h.2.1 h.1) hR.ne'
    | some x' =>
      obtain ⟨hx', ht, hb⟩ := outcomeTable_call_some (R := ⟨(v, some x), hvo⟩) hk p hp1
      rw [ht, hb, vertexLaw_rows_of_not_ordinary (by rw [hk]; decide),
        vertexSkeleton_mult_call hk, callReturnMult_eq_of_mem h1 hx']
      have hpow : ∀ (f : 𝔠.OutcomePair → ℝ≥0∞) (a b : 𝔠.OutcomePair),
          (Finsupp.single a 1 + Finsupp.single b 1).prod (fun S k => f S ^ k) = f a * f b :=
        fun f a b => by
          rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
            Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one,
            pow_one]
      have hpow' : ∀ (f : V → ℝ≥0∞) (a b : V),
          (Finsupp.single a 1 + Finsupp.single b 1).prod (fun S k => f S ^ k) = f a * f b :=
        fun f a b => by
          rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
            Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one,
            pow_one]
      rw [hpow, hpow', extinctionVector_vertexLaw_eq_outcomeTotal h1 hx',
        hq _ (routine_returnVertex hk hx')]

/-- **A returned call is a tree of the chain conditioned on its outlet**: at a production of
positive probability of a no-return pair, a returned call sits at a pair of positive tree total,
and its tree, read over all pairs, has the law of the chain conditioned on its outlet from that
pair. -/
theorem returnedCall_treeLaw (T : {R | 0 < 𝔠.outcomeProb R}) (hT : T.1.1.2 = none)
    (p : 𝔠.outcomeSkeleton.Production T.1) (hp : 𝔠.outcomeLaw.rows T p ≠ 0)
    (s : {R | 0 < 𝔠.outcomeProb R} × ℕ) (hs : s ∈ 𝔠.offLineRefs T p) :
    ∃ h : 0 < 𝔠.outcomeTotal s.1.1,
      (𝔠.outcomeLaw.treeLaw s.1).map
          (MarkedGaltonWatson.extendTree (P := 𝔠.outcomeSkeleton.Production)
            {R | 0 < 𝔠.outcomeProb R}) =
        (𝔠.outletConditionedLaw.treeLaw ⟨s.1.1, h⟩).map
          (MarkedGaltonWatson.extendTree (P := 𝔠.outcomeSkeleton.Production)
            {R | 0 < 𝔠.outcomeTotal R}) := by
  have h : 0 < 𝔠.outcomeTotal s.1.1 :=
    (outcomeTotal_pos_iff s.1.1).2 ⟨offLineRefs_snd_ne_none hT hp hs, s.1.2⟩
  exact ⟨h, map_extendTree_treeLaw_outcomeLaw ⟨s.1.1, h⟩⟩

end RecursiveMarkovChain

end PricedGrammars
