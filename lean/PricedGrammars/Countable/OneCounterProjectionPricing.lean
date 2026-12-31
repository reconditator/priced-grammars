/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern

/-!
# The one-rule projection of a one-counter pattern: its charge and its profile

The one-rule projection `OneCounterPattern.oneRuleProjection` of a one-counter pattern has one rule
per index, whose productions are the interior productions at that index, every reference read at
its index with the level forgotten. At a share-homogeneous interior profile and a homogeneous
charge the projection is read at the same interior profile and charge: its charge and its shares
at index `φ` are those of the interior productions at any interior level, here read at the lowest
interior level `n_∂` (`OneCounterPattern.interiorRow`).

## Main definitions

* `OneCounterPattern.oneRuleProjectionCharge` — the projection's charge, the interior row of `γ`.
* `OneCounterPattern.oneRuleProjectionShares` — the projection's shares, the interior row of `sp`.

## Main results

* `OneCounterPattern.isShareProfile_oneRuleProjectionShares` — the projected shares are a share
  profile where the pattern's shares are one.
* `OneCounterPattern.isPositiveCharge_oneRuleProjectionCharge` — the projected charge is positive
  where the pattern's charge is.

## Modeling decisions

* The rows are read at level `n_∂`, so the definitions need no homogeneity; under
  `OneCounterPattern.IsShareHomogeneous γ sp` they are the rows at every interior level.

## Scope

Only the two definitions and these two facts; no pricing of the projection (solved charge, priced
law) is related to the pattern's here.

## Tags

one-counter pattern, one-rule projection, charge, share profile
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

variable {Φ : Type*} (O : OneCounterPattern Φ)

/-- **The charge of the one-rule projection**: at index `φ`, the charge of the interior
productions read at the lowest interior level. -/
def oneRuleProjectionCharge (γ : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0) :
    ∀ φ, O.oneRuleProjection.Production φ → ℝ≥0 :=
  O.interiorRow γ

/-- **The shares of the one-rule projection**: at index `φ`, the shares of the interior
productions read at the lowest interior level. -/
def oneRuleProjectionShares (sp : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞) :
    ∀ φ, O.oneRuleProjection.Production φ → ℝ≥0∞ :=
  O.interiorRow sp

/-- **The projected shares are a share profile** where the pattern's shares are one. -/
theorem isShareProfile_oneRuleProjectionShares
    {sp : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0∞}
    (hsp : (CountableSkeleton.oneCounter O).IsShareProfile sp) :
    O.oneRuleProjection.IsShareProfile (O.oneRuleProjectionShares sp) := by
  refine ⟨fun φ p => hsp.1 _ _, fun φ => ?_⟩
  rw [CountableSkeleton.shareScale, ← hsp.2 (O.nBd, φ), CountableSkeleton.shareScale,
    ← (O.interiorEquiv le_rfl φ).tsum_eq]
  rfl

/-- **The projected charge is positive** where the pattern's charge is. -/
theorem isPositiveCharge_oneRuleProjectionCharge
    {γ : ∀ R, (CountableSkeleton.oneCounter O).Production R → ℝ≥0}
    (hγ : (CountableSkeleton.oneCounter O).IsPositiveCharge γ) :
    O.oneRuleProjection.IsPositiveCharge (O.oneRuleProjectionCharge γ) :=
  fun _ _ => hγ _ _

end OneCounterPattern

end PricedGrammars
