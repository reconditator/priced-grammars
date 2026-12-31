/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.NarrowPart

/-!
# What the objects of a countable skeleton are, read off their formulas

Short facts that the formulas of the basic objects give at once: the charge condition on a
preconditioned skeleton, the read-off at an infinite share scale, and the live rules that the
narrowed live part keeps.

## Main results

* `CountableSkeleton.IsPreconditioned.isActiveCharge_iff` — positive on the active productions is
  positive everywhere.
* `CountableSkeleton.discountedExpectedCharge_top`, `CountableSkeleton.shareScaleReadOff_top` —
  both are zero at the share scale `∞`.
* `CountableSkeleton.isKept_iff_isLive` — where every live rule has nonzero tree total, the kept
  rules are the live rules and the productive table keeps every production of nonzero weight there.

## Modeling decisions

* Division and inversion are those of `[0, ∞]`: `1/0 = ∞`, `1/∞ = 0`.
* The weights, shares and row functions take any values in `[0, ∞]` unless a hypothesis restricts
  them.

## Scope

* The live rules and the kept rules are compared as sets of rules with their productions; no
  isomorphism of the two skeletons is formed.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **On a preconditioned skeleton** a charge positive on the active productions is positive. -/
theorem IsPreconditioned.isActiveCharge_iff {s : V} (hs : G.IsPreconditioned s)
    {γ : ∀ R, G.Production R → ℝ≥0} : G.IsActiveCharge s γ ↔ G.IsPositiveCharge γ :=
  ⟨fun h R => h R (hs R), fun h R _ => h R⟩

/-- **At the share scale `∞` the discounted expected charge is zero.** -/
theorem discountedExpectedCharge_top (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) : G.discountedExpectedCharge γ Q ⊤ = 0 := by
  refine le_antisymm (NonnegKernel.potential_le_of_le _ ?_) bot_le
  simp

/-- **At the share scale `∞` the read-off is zero** at every production. -/
theorem shareScaleReadOff_top (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V)
    (p : G.Production R) : G.shareScaleReadOff γ ⊤ Q R p = 0 := by
  rw [shareScaleReadOff, ENNReal.div_top]

/-- **Where every live rule has nonzero tree total, nothing is narrowed**: the kept rules are the
live rules, and at a live rule the productive table is nonzero exactly where the table is. -/
theorem isKept_iff_isLive {ω : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0) :
    (∀ R, IsKept ω s R ↔ G.IsLive ω s R) ∧
      ∀ R, G.IsLive ω s R → ∀ p, G.productiveTable ω R p ≠ 0 ↔ ω R p ≠ 0 :=
  ⟨fun R => ⟨IsKept.isLive, ((h0_iff ω s).mp h0).2 R⟩, fun R hR p =>
    ⟨fun h => ((productiveTable_ne_zero_iff ω R p).mp h).1, fun h =>
      (productiveTable_ne_zero_iff ω R p).mpr ⟨h, fun T hT => h0 T (hR.of_mult h hT)⟩⟩⟩

end CountableSkeleton

end PricedGrammars
