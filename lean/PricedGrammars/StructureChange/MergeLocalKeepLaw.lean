/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Charge.PreconditionAdmissible
public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.StructureChange.KeepLawAgreement -- shake: keep (name)
public import PricedGrammars.StructureChange.UnionComposeAdmissibility
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.ChargedSplit
import PricedGrammars.StructureChange.StructureChangeAdmissibility

/-!
# Keep and law of a bisimulation merge agree at a rule reaching only classes of one member

Merge the rules of a grammar `G` into classes, every production of every rule kept one-to-one (a
bisimulation merge `μ : Merge G s H`). A rule `B` of the merged grammar `H` all of whose reachable
rules (itself included) are classes with a single member sees, below itself, exactly what its unique
member sees in `G`: the same rules, productions and multiplicities, and, when the merge keeps every
production's surcharge, the same surcharges. This module first computes the rule fiber of a
singleton block for an arbitrary coarsening, then builds that agreement and reads off its
consequence for the two share vectors a merge offers: charged on each skeleton by a cost family
satisfying the contract, at an admissible `G`, a productive `H` and old shares whose pricing is
consistent along the merge, the keep vector and the law vector agree at every production of every
such rule.

## Main definitions

* `Merge.mergeAgreementOfSingleton` — the agreement, below a rule of `H` reaching only
  single-member classes, between that rule and its unique member in `G`.

## Main results

The rule fiber of a singleton block:

* `MergeLocalKeepLaw.ruleFiber_eq_singleton` — for every coarsening `c`, if the fine rules mapping
  to `T` are exactly `R`, then `Coarsening.ruleFiber c T = {R}`.

Keep and law away from the fused classes (bisimulation merge; surcharges kept; for the share vectors
also a cost family satisfying the contract, an admissible `G`, a productive `H` and an old share
vector whose pricing is consistent along the merge):

* `Merge.mergeAgreementOfSingleton` — a rule whose image reaches only single-member classes
  agrees, below it, with its image.
* `Merge.shareRules_keep_eq_law_of_singleton_reach` — KEEP and LAW of the merge agree at
  every rule of `H` reaching only single-member classes.

## Modeling decisions

* The rule-fiber statement is for an arbitrary coarsening with the named fiber condition rather
  than for a named merge: a singleton rule fiber is what "outside the merged block" supplies.
* The agreement is assembled from existing parts: the agreement of `G` with its preconditioning at
  the member rule, followed by the embedding of the rules it reaches into `H` by the rule map
  (`ReachAgreement.ofEmbedding`), with the production bijections of the bisimulation.
* The surcharge clause is a hypothesis: the merge object relabels productions but does not by
  itself carry surcharges along.
* Positivity of the family's charge on the whole merged skeleton is not assumed: it follows from
  the family's locality and skeleton tickets on any productive skeleton.

## Scope

* Only rules of `H` reaching (reflexively) nothing but single-member classes are covered; nothing is
  stated here at a fused class or above it.
* For a general coarsening only the rule fiber is computed: nothing here pushes a law forward
  along a coarsening, compares count tables or rows of a fine and a coarse law, or treats a block
  with several members.

## Tags

merge, coarsening, rule fiber, singleton block, bisimulation, keep vector, law vector
-/

@[expose] public section
section SingletonRuleFiber

open scoped BigOperators

namespace PricedGrammars

namespace MergeLocalKeepLaw

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ResidualLedger PricedGrammars.GrammarCoarsening

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-! ### A singleton block -/

variable {s' : V'} (c : Coarsening G' G) (τ' : Finset (G'.Derivation s'))
  (ν' : G'.Derivation s' → ℝ)

/-- The rule fiber of a singleton block: when `R` is the only fine rule a coarsening sends to the
coarse rule `T`, the rule fiber over `T` is `{R}`. -/
theorem ruleFiber_eq_singleton {T : V} {R : V'}
    (hfib : ∀ S' : V', c.vmap S' = T ↔ S' = R) : Coarsening.ruleFiber c T = {R} := by
  classical
  ext S'
  rw [Coarsening.mem_ruleFiber, Finset.mem_singleton]
  exact hfib S'

end MergeLocalKeepLaw

end PricedGrammars

end SingletonRuleFiber

section SingletonReachKeepLaw

namespace PricedGrammars

namespace Merge

open Skeleton GrammarCoarsening

variable {V W : Type} [Fintype V] [Fintype W] {G : Skeleton V} {s : V}
  {H : Skeleton W}

variable [DecidableEq V] [DecidableEq W]

/-- **A rule reaching only single-member classes agrees with its image**: along a bisimulation
merge that keeps every production's surcharge, when every rule the image of `R` reaches in `H`
(reflexively) has a single member, `G` below `R` agrees with `H` below the image of `R`: the rules
reachable from `R` map one-to-one onto those reachable from its image, with the same productions,
multiplicities and surcharges. -/
noncomputable def mergeAgreementOfSingleton (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p) (R : V)
    (hB : ∀ C : W, Relation.ReflTransGen (Condensation.Refs H) (μ.vmap R) C →
      ∀ R₁ R₂ : V, μ.vmap R₁ = C → μ.vmap R₂ = C → R₁ = R₂) :
    G.ReachAgreement H R (μ.vmap R) :=
  have hsing : ∀ u : {S : V // S ∈ G.reachSet R}, ∀ R₁ : V, μ.vmap R₁ = μ.vmap u.1 → R₁ = u.1 :=
    fun u R₁ h => hB _ (μ.reflTransGen_refs_vmap_of_reach (G.mem_reachSet.1 u.2)) R₁ u.1 h rfl
  (G.preconditionAgreement R (G.reachStart R)).trans
    (ReachAgreement.ofEmbedding (G := G.precondition R) (G' := H) (fun u => μ.vmap u.1)
      (fun u => Equiv.ofBijective (μ.emap u.1) (hbis u.1))
      (fun u v h => Subtype.ext (hsing v u.1 h))
      (fun u p v => by
        change H.mult (μ.vmap u.1) (μ.emap u.1 p) (μ.vmap v.1) = G.mult u.1 p v.1
        rw [Condensation.mult_eq_sum_fiber G H μ.toCoarsening u.1 p (μ.vmap v.1),
          MergeLocalKeepLaw.ruleFiber_eq_singleton μ.toCoarsening
            (fun S' => ⟨fun h => hsing v S' h, fun h => h ▸ rfl⟩),
          Finset.sum_singleton])
      (fun u p T h => by
        obtain ⟨S', rfl, hS'⟩ := μ.toCoarsening.exists_mult_ne_zero_of_mult_ne_zero p h
        exact ⟨⟨S', G.mem_reachSet.2 (G.reach_of_reach_of_mult_ne_zero
          (G.mem_reachSet.1 u.2) p hS')⟩, rfl⟩)
      (fun u p => hcost u.1 p) (G.reachStart R))

/-- **KEEP and LAW of a bisimulation merge agree away from the fused classes.** Charged by a family
satisfying the contract on an admissible `G` and on the merged skeleton `H`, assumed productive, at
old shares a share vector and an old pricing consistent along the merge, along a bisimulation merge
keeping every production's surcharge, the keep vector and the law vector agree at every production
of every rule of `H` all of whose reachable rules have a single member. -/
theorem shareRules_keep_eq_law_of_singleton_reach (G : Skeleton V) (s : V)
    (𝓕 : UniformCostFamily.{0}) (hc : 𝓕.SatisfiesContract)
    (hadm : G.IsAdmissibleGrammar s ((𝓕.family V).charge G)) (m : G.ProdFun)
    (hm : G.IsShareVector m) (H : Skeleton W) (μ : Merge G s H)
    (hbis : μ.IsBisimulation)
    (hcons : μ.ChargeConsistent (G.chart ((𝓕.family V).charge G) m))
    (hcost : ∀ (R : V) (p : G.Production R), H.cost (μ.vmap R) (μ.emap R p) = G.cost R p)
    (hp' : H.Productive) :
    ∃ k l : H.ProdFun,
      (μ.shareRules ((𝓕.family W).charge H) ((𝓕.family V).charge G) m).keep = some k ∧
      (μ.shareRules ((𝓕.family W).charge H) ((𝓕.family V).charge G) m).law = some l ∧
      ∀ B : W,
        (∀ C : W, Relation.ReflTransGen (Condensation.Refs H) B C →
          ∀ R₁ R₂ : V, μ.vmap R₁ = C → μ.vmap R₂ = C → R₁ = R₂) →
        ∀ e : H.Production B, k B e = l B e := by
  classical
  refine ⟨μ.keepShares m, _, μ.shareRules_keep _ _ _, by rw [μ.shareRules_law, if_pos hcons],
    fun B hB e => ?_⟩
  obtain ⟨R, rfl⟩ := μ.vmap_surjective B
  have hpos := hc.isLocal.isPositiveCharge_of_hasSkeletonTickets hc.ticket hp'
  have hsing : ∀ S : V, G.Reach R S → ∀ R₁ : V, μ.vmap R₁ = μ.vmap S → R₁ = S :=
    fun S hS R₁ h => hB _ (μ.reflTransGen_refs_vmap_of_reach hS) R₁ S h rfl
  refine ((μ.mergeAgreementOfSingleton hbis hcost R hB).lawShares_eq_of_agree hp' hpos
    (μ.isShareVector_keepShares hm.1) (γ := (𝓕.family V).charge G) (m := m) (fun S hS p => ?_)
    (fun S hS p => ?_) (fun S hS p => ?_) _ CountFlow.UsedReaches.refl e).symm
  · exact hc.isLocal.charge_eq_of_reach hadm.productive hp'
      (μ.mergeAgreementOfSingleton hbis hcost R hB) hS p
  · exact μ.keepShares_apply_of_singleton hbis hm (hsing S hS) p
  · exact μ.descendCharge_apply hcons S p

end Merge

end PricedGrammars

end SingletonReachKeepLaw
