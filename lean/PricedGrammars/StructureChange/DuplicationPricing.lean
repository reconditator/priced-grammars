/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# The pricing of a duplicated grammar

Duplicate a rule `A` (not the start) of a grammar `G` into a finite nonempty set `F` of copies,
with any copy-aware assignment of the occurrences of `A` to copies. Forgetting the copies is a
coarsening whose production maps are identities. Along it the pricing of `G` is carried
exactly: at the pulled-back charge and the refined shares (every copy takes `A`'s shares), the
matched values of any fixed point of `G` are a fixed point of the duplicated grammar,
every copy reads the value of the fixed point at `A`, every other rule keeps its own, every
production keeps its production charge and its pricing output. A copy that no production references
is not reachable from the start. At equal shares the refined shares are equal shares.

## Main results

* `Skeleton.not_mem_reachSet_of_unreferenced` — a rule other than the start that no
  production references is not in the reach of the start (any grammar).
* `Skeleton.duplicate_pricing_carried` — the carried pricing of a duplication, bundled.

## Modeling decisions

* **Pricing coordinates only.** The carried data is the charge (pulled back along the
  forgetting arrow), the shares (the refined shares, `GrammarCoarsening.Coarsening.tiedShareLift`)
  and a fixed point read at the images (the matched values,
  `GrammarCoarsening.Coarsening.tiedState`); the pricing output of the duplicated grammar
  is its own output at these data and is shown to equal the original's.
* **Every fixed point.** The carrying holds for every fixed point of `G` at every charge and
  every share vector; no admissibility is assumed because none is needed.

## Scope

The results are the general transport of `CoarseningPricing` specialised to the forgetting
arrow of a duplication; uniqueness of the fixed point of the duplicated grammar is not claimed
here.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

section Unreferenced

variable {V : Type*} [Fintype V]

/-- **An unreferenced rule is pruned**: a rule other than the start that no production of the
grammar references lies outside the reach of the start. -/
theorem not_mem_reachSet_of_unreferenced (G : Skeleton V) {s R : V} (hne : R ≠ s)
    (h : ∀ (T : V) (q : G.Production T), G.mult T q R = 0) : R ∉ G.reachSet s := by
  rw [mem_reachSet, reach_iff_eq_or_reach]
  rintro (heq | hreach)
  · exact hne heq
  · obtain ⟨T, _, ⟨q, hq⟩⟩ := Relation.TransGen.tail'_iff.mp hreach
    exact hq (h T q)

end Unreferenced

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The pricing of a duplication is carried.** Along the forgetting arrow of the duplication
of `A ≠ s` into the copies `F`: for every charge `γ`, share vector `m` and fixed point `Γ` of
`G`, the matched values are a fixed point of the duplicated grammar at the pulled charge
and the refined shares; each copy reads `Γ A` and every other rule its own value; every production
keeps its production charge and its pricing output. A rule other than the start that no
production references is pruned, and the refined shares of the equal shares are the equal shares. -/
theorem duplicate_pricing_carried (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    (∀ (γ m : G.ProdFun) (Γ : V → ℝ), G.IsNonnegFixedPoint γ m Γ →
      (G.duplicate A F featOut featSelf).IsNonnegFixedPoint
          ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
          ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
          ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ) ∧
        (∀ j : F,
            (G.duplicationMerge A F featOut featSelf hs).tiedState Γ (Sum.inr j) = Γ A) ∧
        (∀ R : {v : V // v ≠ A},
          (G.duplicationMerge A F featOut featSelf hs).tiedState Γ (Sum.inl R) = Γ R.1) ∧
        (∀ R' p', (G.duplicate A F featOut featSelf).prodChargeFun
            ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
            ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ) R' p' =
          G.prodChargeFun γ Γ (forgetCopies A F R') p') ∧
        ∀ R' p', (G.duplicate A F featOut featSelf).pricingOutput
            ((G.duplicationMerge A F featOut featSelf hs).pullProdFun γ)
            ((G.duplicationMerge A F featOut featSelf hs).tiedShareLift m)
            ((G.duplicationMerge A F featOut featSelf hs).tiedState Γ) R' p' =
          G.pricingOutput γ m Γ (forgetCopies A F R') p') ∧
    (∀ R', R' ≠ dupStart A F hs →
      (∀ T' q, (G.duplicate A F featOut featSelf).mult T' q R' = 0) →
        R' ∉ (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs)) ∧
    (G.duplicationMerge A F featOut featSelf hs).tiedShareLift G.equalShares =
      (G.duplicate A F featOut featSelf).equalShares := by
  have hbij := duplicationMerge_isBisimulation G A F featOut featSelf hs
  set μ := G.duplicationMerge A F featOut featSelf hs
  have hsurj : ∀ R', Function.Surjective (μ.emap R') := fun R' => (hbij R').2
  exact ⟨fun γ m Γ hΓ => ⟨μ.isNonnegFixedPoint_tiedState hsurj hΓ, fun j => rfl,
    fun R => rfl, fun R' p' => μ.prodChargeFun_tiedState γ Γ R' p',
    fun R' p' => μ.pricingOutput_tiedState_of_injective (fun R' =>
        (hbij R').1) γ m Γ R' p'⟩,
    fun R' hne h => not_mem_reachSet_of_unreferenced _ hne h,
    μ.tiedShareLift_equalShares hbij⟩

end Skeleton

end PricedGrammars
