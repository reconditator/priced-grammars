/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.DepthLimitWitness
public import PricedGrammars.StructureChange.LiftBaseLawWitness
import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses

/-!
# The derivations of the one-rule cyclic grammar `s → a | ⟨s⟩`

The one-rule grammar `s → a | ⟨s⟩` (`DepthLimitWitness.graph`; the same skeleton, written out field
for field, is `BlockLift.stayWitness` and `RigidSelfLoopWitness.skeleton`) has exactly one
derivation of each positive height: `⟨s⟩ⁿ a`, written `BlockLift.chainDeriv n`, has height `n + 1`.
So it has exactly `K` derivations of height at most `K`. The grammar is admissible from its one rule
at every positive charge.

These counts are read by the depth-limit witness `DepthLimitWitness.exact_depth_limit_two` in
`ExactDepthLimit` and by `DiversityGrowWitness`.

## Main results

* `DepthLimitWitness.height_eq_iff` — the derivation of height `n + 1` is `⟨s⟩ⁿ a` and no other.
* `DepthLimitWitness.natCard_height_le` — exactly `K` derivations have height at most `K`, for
  every `K`.
* `DepthLimitWitness.graph_isAdmissibleGrammar` — the witness is admissible from its rule at every
  positive charge.

## Modeling decisions

* **One skeleton, three names.** `DepthLimitWitness.graph`, `BlockLift.stayWitness` and
  `RigidSelfLoopWitness.skeleton` have the same fields, so a fact stated on one applies to the
  others by unfolding; the enumeration `BlockLift.chainDeriv` and its bijectivity are read on the
  witness this way, and its productivity is `RigidSelfLoopWitness.skeleton_productive`. The height
  of `⟨s⟩ⁿ a` is `BlockLift.height_chainDeriv` (in `LiftBaseLawWitness`), and the witness is
  preconditioned at its rule by `DepthLimitWitness.graph_isPreconditioned`.
* **The pricing.** The probabilities are the pricing output `chart` at the unit charge and equal
  shares, whose values on the two productions are `DepthLimitWitness.chart_false` and
  `DepthLimitWitness.chart_true` (both in `DepthLimitWitness`).

## Scope

Facts about one witness grammar. No probability of a derivation or of a set of derivations is
stated here (the production probabilities at the unit charge and equal shares are
`DepthLimitWitness.chart_false` and `DepthLimitWitness.chart_true`); the admissibility statement
holds at every positive charge.

## Tags

witness, cyclic component, derivation, height, enumeration
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open Skeleton DerivationLaw

namespace DepthLimitWitness

/-- **The witness is an admissible grammar at every positive charge**, from its one rule. -/
theorem graph_isAdmissibleGrammar {γ : graph.ProdFun} (hγ : graph.IsPositiveCharge γ) :
    graph.IsAdmissibleGrammar () γ :=
  ⟨graph_isPreconditioned, RigidSelfLoopWitness.skeleton_productive,
    hγ.isActiveCharge ()⟩

/-- **The derivation of each height is unique**: a derivation of the witness has height `n + 1`
exactly when it is `⟨s⟩ⁿ a`. -/
theorem height_eq_iff (τ : graph.Derivation ()) (n : ℕ) :
    height τ = n + 1 ↔ τ = (BlockLift.chainDeriv n : graph.Derivation ()) := by
  obtain ⟨k, rfl⟩ := BlockLift.exists_chainDeriv_eq (R := ()) τ
  have hk : @height Unit _ graph () (BlockLift.chainDeriv k) = k + 1 :=
    BlockLift.height_chainDeriv k
  rw [hk]
  exact ⟨fun h => by rw [show k = n by omega], fun h => by
    rw [BlockLift.chainDeriv_injective h]⟩

/-- The derivations `⟨s⟩⁰ a, …, ⟨s⟩^(K-1) a` are exactly the derivations of the witness of height at
most `K`. -/
theorem bijective_chainDeriv_height_le (K : ℕ) :
    Function.Bijective (fun i : Fin K => (⟨BlockLift.chainDeriv i, by
      rw [show @height Unit _ graph () (BlockLift.chainDeriv i) = i + 1 from
        BlockLift.height_chainDeriv i]; omega⟩ : {τ : graph.Derivation () // height τ ≤ K})) := by
  have hc : ∀ k, @height Unit _ graph () (BlockLift.chainDeriv k) = k + 1 :=
    BlockLift.height_chainDeriv
  refine ⟨fun i j h => Fin.ext (BlockLift.chainDeriv_injective
    (congrArg Subtype.val h :)), fun ⟨τ, hτ⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := BlockLift.exists_chainDeriv_eq (R := ()) τ
  rw [hc] at hτ
  exact ⟨⟨k, by omega⟩, rfl⟩

/-- **The witness has exactly `K` derivations of height at most `K`.** -/
theorem natCard_height_le (K : ℕ) :
    Nat.card {τ : graph.Derivation () // height τ ≤ K} = K := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_chainDeriv_height_le K)),
    Nat.card_eq_fintype_card, Fintype.card_fin]

end DepthLimitWitness

end PricedGrammars
