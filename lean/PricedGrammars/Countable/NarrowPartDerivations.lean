/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LivePartDerivations
public import PricedGrammars.Countable.NarrowPart

/-!
# Derivations of the narrowed live part of a weight table

The narrowed live part of a weight table `ω` on a countable skeleton, from a start of nonzero tree
total, is the live part of the productive table, so its derivations embed into those of the
skeleton by the live-part embedding, and weighted sums over them are the weighted sums of `ω` over
every derivation of the skeleton.

## Main results

* `CountableSkeleton.tsum_narrowEmbed` — for every function `f` of the derivations of the skeleton
  from a kept rule, the sum over the narrowed part of the narrowed table's weight times `f` of the
  embedded derivation is the sum over the skeleton of `ω`'s weight times `f`; any table, from a
  start of nonzero tree total.
* `CountableSkeleton.tsum_derivMass_narrowLaw` — where the start's tree total is nonzero and
  finite, the derivation masses of the named law on the narrowed part sum to one at every kept
  rule.

## Modeling decisions

* The embedding is the live-part embedding `CountableSkeleton.liveEmbed` at the productive table;
  the productive table has the derivation masses of `ω`
  (`CountableSkeleton.derivMass_productiveTable`), so the sums read `ω` itself.
* Sums are in `[0, ∞]`; no finiteness is assumed in `CountableSkeleton.tsum_narrowEmbed`.

## Scope

* The named law's sum to one is stated where the start's tree total is finite; a start of infinite
  tree total is not treated here.
* Expected charges and size laws on the narrowed part are not stated here.

## Tags

live part, narrowed part, derivation, embedding, tree total, named law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Weighted sums over the narrowed part are weighted sums of the table over the skeleton**: for
every function `f` of the derivations of `G` from a kept rule `R`, the sum over the derivations of
the narrowed part of the narrowed table's weight times `f` of the embedded derivation is
`Σ_τ ω(τ)·f(τ)`. -/
theorem tsum_narrowEmbed (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (R : {R // IsKept ω s R}) (f : G.Derivation R.1 → ℝ≥0∞) :
    ∑' τ' : (narrowPart G ω s hs).Derivation R,
        (narrowPart G ω s hs).derivMass (narrowTable G ω s hs) τ' *
          f (liveEmbed (G.productiveTable ω) s
            (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ') =
      ∑' τ : G.Derivation R.1, G.derivMass ω τ * f τ :=
  (tsum_liveEmbed (ω := G.productiveTable ω) (s := s)
    (h0 := extinctionVector_ne_zero_of_isLive_productiveTable hs) R f).trans
    (tsum_congr fun τ => by rw [derivMass_productiveTable])

/-- **The named law on the narrowed part is a probability law on derivations** at every kept
rule, where the start's tree total is nonzero and finite: its derivation masses sum to one. -/
theorem tsum_derivMass_narrowLaw (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (hs' : G.extinctionVector ω s ≠ ⊤)
    (R : {R // IsKept ω s R}) :
    ∑' τ : (narrowPart G ω s hs).Derivation R,
      (narrowPart G ω s hs).derivMass (narrowLaw G ω s hs hs').rows τ = 1 := by
  rw [tsum_derivMass]
  exact congrFun (door_narrowLaw ω s hs hs').2.2.2.1 R

end CountableSkeleton

end PricedGrammars
