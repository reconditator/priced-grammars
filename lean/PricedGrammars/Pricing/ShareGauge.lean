/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.ShareSoftmax

/-!
# The moment map and the gauge of share logits

Share logits `η` (one real number per production) give the shares
`σ(η)_p = n_R·e^{η_p}/Σ_{q∈R} e^{η_q}` through `Skeleton.softmaxShare`. This file names the
moment map `η ↦ Γ̄_{γ,σ(η)}` (the from-zero solve at the softmax shares, at a fixed
charge `γ`) and the gauge: per-rule constant shifts of the logits, which the shares, and hence the
moment map, do not see, and the gauge-fixed directions, whose entries sum to zero at every rule.

## Main definitions

* `Skeleton.momentMap` — `η ↦ Γ̄(η) := Γ̄_{γ,σ(η)}` (`Skeleton.chargedLfp` at
  the softmax shares).
* `Skeleton.gaugeShift`, `Skeleton.IsGaugeShift` — the per-rule shift of logits by a
  constant, and gauge-related logits.
* `Skeleton.IsGaugeFixed` — directions whose entries sum to zero at every rule.

## Main results

* `Skeleton.softmaxShare_gaugeShift`, `Skeleton.momentMap_gaugeShift` — the shares
  and the moment map do not see the gauge (one rewrite of `Skeleton.softmaxShare_gauge`).
* `Skeleton.IsGaugeFixed.add`, `Skeleton.IsGaugeFixed.sub` — gauge-fixed vectors are
  closed under sum and difference.

## Modeling decisions

* **Pricing coordinates.** The moment map reads a logit vector through `Skeleton.softmaxShare`
  and returns the from-zero solve through `Skeleton.chargedLfp`; no probability
  row is an argument or a result. The charge `γ` is a separate production function, never the
  skeleton's `cost` field, and is general. The moment map inherits the junk value of
  `Skeleton.chargedLfp`.
* **Coordinates.** Logits and directions live in `G.ProdFun`; a gauge shift adds `c(R)` to every
  production of `R`, and a gauge-fixed direction is orthogonal, in the flat dot product, to every
  such shift.

## Scope

Objects, definitional lemmas and the gauge invariance and closure statements listed above, at
every charge, every logit vector and on every skeleton. Nothing here proves that the moment map
is differentiable, injective modulo the gauge, or anything about its range. The tuning objects
built on the moment map are in `PricedGrammars.Estimation.ShareTuning`.

## Tags

share logits, softmax, moment map, gauge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The moment map** at a charge `γ`: the from-zero solve `Γ̄(η) := Γ̄_{γ,σ(η)}` at the
softmax shares of the logits `η`. It inherits the junk value of `chargedLfp`. -/
noncomputable def momentMap (γ η : G.ProdFun) : V → ℝ :=
  G.chargedLfp γ (G.softmaxShare η)

/-- Unfolding the moment map. -/
lemma momentMap_eq (γ η : G.ProdFun) :
    G.momentMap γ η = G.chargedLfp γ (G.softmaxShare η) := rfl

/-- **The gauge shift** of logits `η` by a per-rule constant `c`: `η_p + c(R)` for `p ∈ R`. -/
def gaugeShift (η : G.ProdFun) (c : V → ℝ) : G.ProdFun :=
  fun R p => η R p + c R

/-- **Gauge-related logits**: `η'` is a per-rule shift of `η`. -/
def IsGaugeShift (η η' : G.ProdFun) : Prop :=
  ∃ c : V → ℝ, η' = G.gaugeShift η c

/-- **A gauge-fixed direction**: its entries sum to zero at every rule (orthogonal, in the flat
dot product, to every per-rule shift). -/
def IsGaugeFixed (Δ : G.ProdFun) : Prop :=
  ∀ R, ∑ p : G.Production R, Δ R p = 0

/-- The shares do not see the gauge (`softmaxShare_gauge`). -/
lemma softmaxShare_gaugeShift (η : G.ProdFun) (c : V → ℝ) :
    G.softmaxShare (G.gaugeShift η c) = G.softmaxShare η :=
  G.softmaxShare_gauge η c

/-- The moment map does not see the gauge. -/
lemma momentMap_gaugeShift (γ η : G.ProdFun) (c : V → ℝ) :
    G.momentMap γ (G.gaugeShift η c) = G.momentMap γ η := by
  rw [momentMap, softmaxShare_gaugeShift, momentMap]

end

/-- The sum of two gauge-fixed vectors is gauge-fixed. -/
theorem IsGaugeFixed.add {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
    {a b : H.ProdFun} (ha : H.IsGaugeFixed a) (hb : H.IsGaugeFixed b) : H.IsGaugeFixed (a + b) :=
    fun R => by
  simp only [Pi.add_apply, Finset.sum_add_distrib, ha R, hb R, add_zero]

/-- The difference of two gauge-fixed vectors is gauge-fixed. -/
theorem IsGaugeFixed.sub {V : Type*} [Fintype V] {H : PricedGrammars.Skeleton V}
    {a b : H.ProdFun} (ha : H.IsGaugeFixed a) (hb : H.IsGaugeFixed b) : H.IsGaugeFixed (a - b) :=
    fun R => by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, ha R, hb R, sub_zero]

end Skeleton

end PricedGrammars
