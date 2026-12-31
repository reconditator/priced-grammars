/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.WallLimitSet

/-!
# The dial limit at a rule

For a charge `γ`, a law `Q` on a countable skeleton and a rule `R`, the dial limit set `wls(R)` is
the set of the cluster points of the read-off at share scale `𝔰` at `R` as `𝔰` falls to the global
rate `ρ_glob(R)`. A vector `L` on `out(R)` is the *dial limit at `R`* when `wls(R) = {L}`, and
the law has a dial limit at `R` when `wls(R)` is one point. This module names the two predicates
and reads them: at a finite global rate the dial limit at `R` is the limit of the read-off, and
at an infinite global rate there is none.

## Main definitions

* `PricedGrammars.CountableSkeleton.IsDialLimitAt` — `wls(R) = {L}`.
* `PricedGrammars.CountableSkeleton.HasDialLimitAt` — `wls(R)` is one point.

## Main results

* `PricedGrammars.CountableSkeleton.isDialLimitAt_iff` — the predicate is `wls(R) = {L}`, by
  `Iff.rfl`.
* `PricedGrammars.CountableSkeleton.isDialLimitAt_iff_tendsto` — at a finite `ρ_glob(R)`, `L` is
  the dial limit at `R` iff the read-off at `R` converges to `L` as `𝔰 ↓ ρ_glob(R)`, production by
  production.
* `PricedGrammars.CountableSkeleton.not_hasDialLimitAt_of_globalRate_eq_top` — at
  `ρ_glob(R) = ∞` there is no dial limit at `R`.

## Modeling decisions

* Vectors on `out(R)` take values in `[0, ∞]` and are read in the product topology, as in
  `dialLimitSet`; the dial limit is a point of that space, not necessarily a row of shares.

## Scope

* Nothing here says when a dial limit exists at `R` at a finite global rate; that is a property
  of the law and the rule.

## Tags

countable skeleton, wall, dial limit, read-off at a share scale, limit set
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The dial limit at a rule**: `L` is the dial limit at `R` when the dial limit set at `R` is
the one point `L`, `wls(R) = {L}`. -/
def IsDialLimitAt (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V)
    (L : G.Production R → ℝ≥0∞) : Prop :=
  G.dialLimitSet γ Q R = {L}

/-- **A law has a dial limit at a rule** when the dial limit set at `R` is one point. -/
def HasDialLimitAt (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V) : Prop :=
  ∃ L, G.IsDialLimitAt γ Q R L

variable {G}

/-- **The dial limit at `R` is the one point of the dial limit set**: `L` is the dial limit at `R`,
for a law at a charge, exactly when the dial limit set `wls(R)` is `{L}`. -/
theorem isDialLimitAt_iff (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V)
    (L : G.Production R → ℝ≥0∞) :
    G.IsDialLimitAt γ Q R L ↔ G.dialLimitSet γ Q R = {L} := Iff.rfl

/-- **At a finite global rate the dial limit is the limit of the read-off**: `L` is the dial
limit at `R` iff the read-off at share scale `𝔰` at `R` converges to `L` as `𝔰 ↓ ρ_glob(R)`. -/
theorem isDialLimitAt_iff_tendsto (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw} {R : V}
    (h : G.globalRate Q.rows R ≠ ⊤) (L : G.Production R → ℝ≥0∞) :
    G.IsDialLimitAt γ Q R L ↔
      Tendsto (fun s => G.shareScaleReadOff γ s Q R) (𝓝[>] G.globalRate Q.rows R) (𝓝 L) :=
  (tendsto_shareScaleReadOff_iff_dialLimitSet_eq_singleton γ h L).symm

/-- **No dial limit at an infinite global rate**: at `ρ_glob(R) = ∞` the dial limit set at `R` is
empty, so it is not one point. -/
theorem not_hasDialLimitAt_of_globalRate_eq_top (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : G.ProperLaw} {R : V} (h : G.globalRate Q.rows R = ⊤) : ¬G.HasDialLimitAt γ Q R := by
  rintro ⟨L, hL⟩
  have hL' : G.dialLimitSet γ Q R = {L} := hL
  rw [dialLimitSet_eq_empty_of_globalRate_eq_top γ h] at hL'
  exact Set.empty_ne_singleton L hL'

end CountableSkeleton

end PricedGrammars
