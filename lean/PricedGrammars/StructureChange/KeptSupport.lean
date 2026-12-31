/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ClosedShareProductiveSupport
public import PricedGrammars.StructureChange.KeptPresentation

/-!
# The support grammar's productive part as the productive support

The productive support of a production function is the restriction along its support
(`Skeleton.productiveSupport`). Where the support keeps a production at every rule, the masked
support grammar is formed too, and its productive part at a rule is, start to start, the productive
support.

## Main results

* `Skeleton.productiveSupportIso` — the productive part of the support grammar is the productive
  support, start to start.

## Modeling decisions

* The isomorphism comes from `maskPresentation`: a masked skeleton presents its mask.
* The masked support grammar is formed only at a support that is a kept set (`hA`); the productive
  support itself needs no such hypothesis.

## Scope

This module states the isomorphism; it restates no property of either grammar through it. The
synchronised grammar at a start copy is itself the restriction along its kept family
(`Skeleton.Synchronizer.atStart`), with no isomorphism to state.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-- **The productive part of the support grammar is the productive support**, start to start: for
a production function whose support keeps a production at every rule (`hA`),
the support grammar restricted to its productive part at a rule `R` that derives there is
isomorphic to the restriction along the support of `m` at `R` (`productiveSupport`). -/
noncomputable def productiveSupportIso {V : Type*} [Fintype V] (G : Skeleton V) (m : G.ProdFun)
    (hA : G.IsKeptSet (G.supportMask m)) (R : V)
    (hR : (G.maskSub (G.supportOf m hA)).IsProductive R) :
    SkeletonIso ((G.maskSub (G.supportOf m hA)).restrictToProductive R hR)
      (G.productiveSupport m R ((G.maskPresentation _).isProductive_iff.1 hR))
      ((G.maskSub (G.supportOf m hA)).restrictStart R hR)
      (G.productiveSupportStart m R ((G.maskPresentation _).isProductive_iff.1 hR)) :=
  (G.maskPresentation (G.supportOf m hA)).restrictIso R hR

end Skeleton

end PricedGrammars
