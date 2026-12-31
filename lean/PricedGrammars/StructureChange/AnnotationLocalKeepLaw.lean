/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeShares
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.CoarseningPricing
import PricedGrammars.StructureChange.KeepLawAgreement
import PricedGrammars.StructureChange.ReplicatingDerivationCount
import PricedGrammars.StructureChange.ReplicatingPricing
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# Keep and law of an annotation agree below single-valued rules

Annotate a grammar `G` by finite nonempty value sets `Φ`: the annotated skeleton
`ReplicatingDuplication.replicateGraph G Φ` has a copy `⟨R, j⟩` of every rule for every value
`j : Φ R`, and every production of `R` is replicated once for every assignment of values to its
child occurrences. Below a rule `R` all of whose reachable rules (itself included) carry a single
value, nothing is replicated: the copy `⟨R, j⟩` sees exactly what `R` sees in `G`, the same rules,
productions, multiplicities and surcharges. This file builds that agreement and reads off its
consequence for the two share vectors the annotation offers along the erasing arrow
`ReplicatingAnnotation.eraseCoarsening`: charged on each skeleton by a cost family satisfying the
contract, the keep vector (the refined shares, `GrammarCoarsening.Coarsening.tiedShareLift`) and the
law vector (the chart's read-off of the spread rows) agree at every production of every such copy.

## Main definitions

* `ReplicatingAnnotation.agreementOfSingleValued` — the agreement of `G` below a rule reaching only
  single-valued rules with the annotated skeleton below a copy of that rule.

## Main results

* `ReplicatingAnnotation.shareRules_keep_eq_law_of_singleValued_reach` — under a family satisfying
  the contract, at an admissible `G` and old shares a share vector, on a productive
  annotated skeleton, KEEP and LAW of the annotation agree at every production of every copy
  `⟨R, j⟩` whose rule reaches (reflexively) no rule with more than one value.

## Modeling decisions

* The agreement is assembled from proved parts: the agreement of `G` with its preconditioning at
  the rule, followed by the embedding of the rules it reaches into the annotated alphabet, each at
  its only value (`Skeleton.ReachAgreement.ofEmbedding`); a production `p` goes to the
  replica of `p` carrying the only value tuple.
* Single-valuedness is read through the value-set sizes: a rule `A` is altered when
  `1 < Fintype.card (Φ A)`; reachability is the reflexive closure of the reference relation.
* Productivity of the annotated skeleton is a hypothesis, as for a duplication;
  positivity of the family's charge on it follows from the family's locality and skeleton tickets.
* Pricing coordinates: both vectors are share vectors of the annotated skeleton; the spread rows
  only name the law of which the law vector is the chart's read-off.

## Scope

* Only copies of rules reaching nothing but single-valued rules are covered; nothing is claimed here
  at a rule with more than one value, or at a rule that reaches one.
* The charges are a family's on each skeleton; the data-charge case (the pullback along the erasing
  arrow, where the two vectors agree everywhere) is
  `Skeleton.annotation_shareRules_keep_eq_law`.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ReplicatingAnnotation

open Skeleton GrammarCoarsening ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A rule reaching only single-valued rules agrees with each of its copies**: when every rule
reachable from `R` (reflexively) has at most one value, `G` below `R` agrees with the annotated
skeleton below the copy of `R` at its value: the rules reachable from `R` map one-to-one onto the
copies reachable from it, each production onto its only replica, with the same multiplicities and
surcharges. -/
noncomputable def agreementOfSingleValued (G : Skeleton V) (Φ : V → Type)
    [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (R : V)
    (hsing : ∀ S : V, G.Reach R S → ∀ a b : Φ S, a = b) :
    G.ReachAgreement (replicateGraph G Φ) R ⟨R, Classical.arbitrary (Φ R)⟩ :=
  have hval : ∀ (u : {S : V // S ∈ G.reachSet R}) (p : G.Production u.1)
      (x : Σ S : V, Fin (G.mult u.1 p S)) (a b : Φ x.1), a = b := fun u p x =>
    hsing x.1 (G.reach_of_reach_of_mult_ne_zero (G.mem_reachSet.1 u.2) p
      (Nat.pos_iff_ne_zero.1 (Fin.pos x.2)))
  (G.preconditionAgreement R (G.reachStart R)).trans
    (ReachAgreement.ofEmbedding (G := G.precondition R) (G' := replicateGraph G Φ)
      (fun u => ⟨u.1, Classical.arbitrary (Φ u.1)⟩)
      (fun u =>
        { toFun := fun p => ⟨p, fun _ => Classical.arbitrary _⟩
          invFun := fun e => e.1
          left_inv := fun _ => rfl
          right_inv := fun e => Sigma.ext rfl
            (heq_of_eq (funext fun x => hval u e.1 x _ _)) })
      (fun u v h => Subtype.ext (congrArg Sigma.fst h))
      (fun u p v => by
        change (Finset.univ.filter fun i : Fin (G.mult u.1 p v.1) =>
          Classical.arbitrary (Φ v.1) = Classical.arbitrary (Φ v.1)).card = G.mult u.1 p v.1
        simp)
      (fun u p T h => by
        have hm : G.mult u.1 p T.1 ≠ 0 := fun h0 =>
          h (Nat.eq_zero_of_le_zero
            (h0 ▸ ReplicatingDerivationCount.replicateGraph_mult_le G Φ _ _ T))
        have hT := G.reach_of_reach_of_mult_ne_zero (G.mem_reachSet.1 u.2) p hm
        exact ⟨⟨T.1, G.mem_reachSet.2 hT⟩,
          Sigma.ext rfl (heq_of_eq (hsing T.1 hT _ _))⟩)
      (fun _ _ => rfl) (G.reachStart R))

/-- **KEEP and LAW of an annotation agree below single-valued rules.** Charged by a family
satisfying the contract on `G` and on the annotated skeleton (read productive), at
an admissible `G` and old shares a share vector, the keep vector (the refined shares) and the law
vector (the chart's read-off of the spread old pricing) of the erasing arrow agree at every
production of every copy `⟨R, j⟩` whose rule reaches no rule with more than one value. -/
theorem shareRules_keep_eq_law_of_singleValued_reach (G : Skeleton V) (s : V)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) (m : G.ProdFun)
    (hm : G.IsShareVector m) (Φ : V → Type) [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
    [∀ R, Nonempty (Φ R)]
    (hp' : (replicateGraph G Φ).Productive) :
    ∃ k l : (replicateGraph G Φ).ProdFun,
      ((eraseCoarsening G Φ).shareRules ((𝓕.family _).charge (replicateGraph G Φ))
          ((𝓕.family V).charge G) m).keep = some k ∧
      ((eraseCoarsening G Φ).shareRules ((𝓕.family _).charge (replicateGraph G Φ))
          ((𝓕.family V).charge G) m).law = some l ∧
      ∀ (R : V) (j : Φ R),
        (∀ A : V, 1 < Fintype.card (Φ A) → ¬ Relation.ReflTransGen (Condensation.Refs G) R A) →
        ∀ e : (replicateGraph G Φ).Production ⟨R, j⟩, k ⟨R, j⟩ e = l ⟨R, j⟩ e := by
  set c := eraseCoarsening G Φ
  refine ⟨c.tiedShareLift m, _, c.shareRules_keep _ _ _, c.shareRules_law _ _ _,
    fun R j hR e => ?_⟩
  have hsing : ∀ S : V, G.Reach R S → ∀ a b : Φ S, a = b := fun S hS =>
    Fintype.card_le_one_iff.1 (not_lt.1 fun h => hR S h (Skeleton.reach_iff_reflTransGen_refs.1 hS))
  have hprod : ∀ S : V, G.Reach R S → ∀ p : G.Production S,
      ∏ T : V, Fintype.card (Φ T) ^ G.mult S p T = 1 := fun S hS p =>
    Finset.prod_eq_one fun T _ => by
      by_cases h0 : G.mult S p T = 0
      · rw [h0, pow_zero]
      · rw [le_antisymm (Fintype.card_le_one_iff.2
          (hsing T (G.reach_of_reach_of_mult_ne_zero hS p h0))) Fintype.card_pos, one_pow]
  have hfib : ∀ x : Σ S : V, Φ S, G.Reach R x.1 → ∀ q : (replicateGraph G Φ).Production x,
      Nat.card {q' // c.emap x q' = c.emap x q} = 1 := fun x hx q =>
    (card_productionFiber G Φ x.2 q.1).trans (hprod x.1 hx q.1)
  have hn : ∀ x : Σ S : V, Φ S, G.Reach R x.1 → (replicateGraph G Φ).n x = G.n x.1 :=
    fun x hx => (replicateGraph_n G Φ x.1 x.2).trans
      ((Finset.sum_congr rfl fun p _ => hprod x.1 hx p).trans (by simp [Skeleton.n]))
  have hk : ∀ x : Σ S : V, Φ S, G.Reach R x.1 → ∀ q : (replicateGraph G Φ).Production x,
      c.tiedShareLift m x q = m x.1 q.1 := fun x hx q => by
    have hn0 : (G.n x.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero x.1)
    rw [c.tiedShareLift_apply, hfib x hx q, hn x hx]
    change m x.1 q.1 * (G.n x.1 : ℝ) / ((G.n x.1 : ℝ) * ((1 : ℕ) : ℝ)) = m x.1 q.1
    rw [Nat.cast_one, mul_one, mul_div_assoc, div_self hn0, mul_one]
  have hQ : ∀ x : Σ S : V, Φ S, G.Reach R x.1 → ∀ q : (replicateGraph G Φ).Production x,
      c.spreadRows (G.chart ((𝓕.family V).charge G) m) x q =
        G.chart ((𝓕.family V).charge G) m x.1 q.1 := fun x hx q => by
    rw [c.spreadRows_apply, hfib x hx q, Nat.cast_one, div_one]
    rfl
  obtain rfl : j = Classical.arbitrary (Φ R) := hsing R CountFlow.UsedReaches.refl _ _
  have hpos := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp'
  have hks : (replicateGraph G Φ).IsShareVector (c.tiedShareLift m) :=
    c.isShareVector_tiedShareLift (ReplicatingPricing.eraseCoarsening_emap_surjective G Φ) hm
  refine ((agreementOfSingleValued G Φ R hsing).lawShares_eq_of_agree hp' hpos hks
    (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_) (fun S hS p => ?_)
    (fun S hS p => ?_) _ CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hadm.productive hp'
      (agreementOfSingleValued G Φ R hsing) hS p
  · exact hk _ hS _
  · exact hQ _ hS _

end ReplicatingAnnotation

end PricedGrammars
