/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.SkeletonRuleIso

/-!
# The narrowed live part is the live part where every live rule can finish

On a countable skeleton `H` with a weight table `w` and a start `r`, the narrowed live part
(`CountableSkeleton.narrowPart`) keeps the rules reached through productions of positive weight
whose every child can finish, each with those productions; the live part
(`CountableSkeleton.livePart`) keeps the rules reached through productions of positive weight, each
with its productions of positive weight, and is a skeleton under the hypothesis `h0` that every
live rule has nonzero tree total. Under `h0` the two are the same skeleton: no live rule is a rule
from which no derivation finishes, so nothing is dropped. This module gives the isomorphism, with
the start going to the start, and the correspondence of the tables and of the named laws along it.

## Main definitions

* `CountableSkeleton.narrowPartIsoLivePart` — under `h0`, the isomorphism of skeletons from the
  narrowed live part onto the live part: every rule to itself, every production to itself.

## Main results

* `CountableSkeleton.isKept_iff_isLive_of_h0` — under `h0`, the kept rules are the live rules.
* `CountableSkeleton.productiveTable_ne_zero_iff_of_h0` — under `h0`, at a live rule a production
  is nonzero in the productive table exactly when it has positive weight.
* `CountableSkeleton.narrowPartIsoLivePart_ruleEquiv`,
  `CountableSkeleton.narrowPartIsoLivePart_productionEquiv` — the isomorphism sends every rule and
  every production to itself.
* `CountableSkeleton.narrowPartIsoLivePart_liveStart` — the start goes to the start.
* `CountableSkeleton.liveTable_narrowPartIsoLivePart` — the table on the live part, read along the
  isomorphism, is the table on the narrowed part.
* `CountableSkeleton.liveLaw_rows_narrowPartIsoLivePart` — where in addition every live rule has
  finite tree total, the named law on the live part, read along the isomorphism, is the named law
  on the narrowed part.

## Modeling decisions

* `h0` is the live part's own formation hypothesis (`CountableSkeleton.livePart`); by
  `CountableSkeleton.h0_iff` it says that the start's tree total is nonzero and that every live
  rule is kept. The narrowed part is formed at the start's tree total `h0 r _`.
* The isomorphism is `CountableSkeleton.SkeletonRuleIso`; both parts are subtypes of the rules and
  productions of `H`, and the isomorphism is the identity on the underlying rules and productions.
* The draw law on the rooted labelled copy is the narrowed draw law
  (`CountableSkeleton.LabeledCopy.drawLawN`, module `PricedGrammars.Countable.NarrowDrawLaw`); it
  is not restated along the isomorphism here.

## Scope

Only the case `h0` is treated: without it the live part is not formed, and the narrowed part is the
object. Transport of the predicates of the labelled-copy door (productivity, preconditioning,
finishing, exact profiles and the chart's inverse) along the isomorphism is not treated here.

## Tags

narrowed live part, live part, kept rules, isomorphism of skeletons, named law
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {W : Type*} {H : CountableSkeleton W} {w : ∀ R, H.Production R → ℝ≥0∞} {r : W}

/-- Where every live rule has nonzero tree total, the kept rules are the live rules. -/
theorem isKept_iff_isLive_of_h0 (h0 : ∀ R, H.IsLive w r R → H.extinctionVector w R ≠ 0)
    (R : W) : IsKept w r R ↔ H.IsLive w r R :=
  ⟨IsKept.isLive, ((h0_iff w r).1 h0).2 R⟩

/-- Where every live rule has nonzero tree total, a production at a live rule is nonzero in the
productive table exactly when it has positive weight. -/
theorem productiveTable_ne_zero_iff_of_h0
    (h0 : ∀ R, H.IsLive w r R → H.extinctionVector w R ≠ 0) {R : W} (hR : H.IsLive w r R)
    (p : H.Production R) : H.productiveTable w R p ≠ 0 ↔ w R p ≠ 0 := by
  rw [productiveTable_ne_zero_iff]
  exact ⟨And.left, fun hp => ⟨hp, fun T hT => h0 T (hR.of_mult hp hT)⟩⟩

variable (H w r) in
/-- **The narrowed live part is the live part where every live rule can finish**: the isomorphism
of skeletons from the narrowed live part of `w` from `r` onto the live part, sending every rule
and every production to itself. -/
def narrowPartIsoLivePart (h0 : ∀ R, H.IsLive w r R → H.extinctionVector w R ≠ 0) :
    SkeletonRuleIso (narrowPart H w r (h0 r (isLive_self w r))) (H.livePart w r h0) :=
  SkeletonRuleIso.ofMultEq (Equiv.subtypeEquivRight (isKept_iff_isLive_of_h0 h0))
    (fun x => Equiv.subtypeEquivRight
      (productiveTable_ne_zero_iff_of_h0 h0 (IsKept.isLive x.2)))
    fun _ _ _ => rfl

variable (h0 : ∀ R, H.IsLive w r R → H.extinctionVector w R ≠ 0)

/-- The isomorphism sends every kept rule to itself. -/
theorem narrowPartIsoLivePart_ruleEquiv (R : {R // IsKept w r R}) :
    ((narrowPartIsoLivePart H w r h0).ruleEquiv R).1 = R.1 :=
  rfl

/-- The isomorphism of the narrowed live part onto the live part sends every kept production to
itself. Here every live rule has nonzero tree total. -/
theorem narrowPartIsoLivePart_productionEquiv (R : {R // IsKept w r R})
    (p : (narrowPart H w r (h0 r (isLive_self w r))).Production R) :
    ((narrowPartIsoLivePart H w r h0).productionEquiv R p).1 = p.1 :=
  rfl

/-- **The start goes to the start** under the isomorphism of the narrowed live part onto the live
part. Here every live rule has nonzero tree total. -/
theorem narrowPartIsoLivePart_liveStart :
    (narrowPartIsoLivePart H w r h0).ruleEquiv (H.liveStart (H.productiveTable w) r) =
      H.liveStart w r :=
  rfl

/-- **The tables correspond**: the weight table read on the live part, at the image of a production
of the narrowed part, is the weight table read on the narrowed part there. Here every live rule has
nonzero tree total. -/
theorem liveTable_narrowPartIsoLivePart (R : {R // IsKept w r R})
    (p : (narrowPart H w r (h0 r (isLive_self w r))).Production R) :
    H.liveTable w r h0 ((narrowPartIsoLivePart H w r h0).ruleEquiv R)
        ((narrowPartIsoLivePart H w r h0).productionEquiv R p) =
      narrowTable H w r (h0 r (isLive_self w r)) R p :=
  (narrowTable_apply w r _ R p).symm

/-- **The named laws correspond**: where every live rule has nonzero and finite tree total, the
named law on the live part, at the image of a production of the narrowed part, is the named law on
the narrowed part there. -/
theorem liveLaw_rows_narrowPartIsoLivePart
    (htop : ∀ R, H.IsLive w r R → H.extinctionVector w R ≠ ⊤) (R : {R // IsKept w r R})
    (p : (narrowPart H w r (h0 r (isLive_self w r))).Production R) :
    (H.liveLaw w r h0 htop).rows ((narrowPartIsoLivePart H w r h0).ruleEquiv R)
        ((narrowPartIsoLivePart H w r h0).productionEquiv R p) =
      (narrowLaw H w r (h0 r (isLive_self w r)) (htop r (isLive_self w r))).rows R p :=
  (liveLaw_rows_apply w r h0 htop _ _).trans (narrowLaw_rows_apply w r _ _ R p).symm

end CountableSkeleton

end PricedGrammars

end
