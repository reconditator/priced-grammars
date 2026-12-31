/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.Basic
import Mathlib.Tactic.Bound

/-!
# The share floor of a shrink toward the equal-share point

In share coordinates an unnormalised share family `m` on the productions prices a grammar through
the operator at shares `Skeleton.PhiAtShares`. Shrinking a nonnegative reference vector `m_ref`
toward the equal-share point, `(1 − λ)·m_ref + λ·1`, floors every share at `λ` when `λ ≤ 1`. A share
floor `λ > 0` is the input of a uniform margin for the spectral radius of the priced mean matrix;
this file records the floor.

## Main results

* `ShareShrinkFloor.le_shareShrink` — the mixed share family `(1 − λ)·m_ref + λ·1` is at
  least `λ` when `m_ref ≥ 0` and `λ ≤ 1`.

## Modeling decisions

* **Share coordinates.** A grammar is a `Skeleton`; the shares are a real vector on
  its productions. The shrink is a mix of shares toward the equal-share point, not of
  probability rows.

## Scope

`le_shareShrink` records only the floor `λ` of the shrunk share family; nothing else about
that vector is claimed. No spectral-radius bound, fixed-point bound or margin is stated in this
module.

## Tags

share slice, share floor, margin
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareShrinkFloor

open PricedGrammars PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (m : ∀ R, G.Production R → ℝ)

variable {G m}

/-! ### The shrink toward the equal-share centre floors the shares -/

/-- For `m^ref ≥ 0` and `λ ≤ 1`, the shares `m′ = (1 − λ)·m^ref + λ·𝟙` have `m′_p ≥ λ` at every
production. -/
theorem le_shareShrink {mref : ∀ R, G.Production R → ℝ} (href : ∀ R p, 0 ≤ mref R p)
    {lam : ℝ} (hlam1 : lam ≤ 1) (R : V) (p : G.Production R) :
    lam ≤ (1 - lam) * mref R p + lam * 1 := by
  have : 0 ≤ (1 - lam) * mref R p := mul_nonneg (by linarith) (href R p)
  linarith

end ShareShrinkFloor

end PricedGrammars
