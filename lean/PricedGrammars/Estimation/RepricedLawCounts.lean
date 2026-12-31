/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEM
import PricedGrammars.Estimation.CountConditionsPeelFace
import PricedGrammars.Estimation.ShareEMRounds

/-!
# The uses of the law at the count-system shares of an anchored flow

At an admissible grammar `G` with start `s` and charge `γ`, on either arm (the full skeleton or its
cut skeleton), the law at a closed share vector `m` is the share law `Skeleton.shareLaw` at
`(γ, m)`, by unfolding (`Skeleton.arm_repricedMeasure_eq_shareLaw`). This file reads off the
expected uses of the law at the count-system shares of an anchored flow: they are the flow itself.

## Main results

* `Skeleton.expectedCountsUnder_arm_repricedMeasure_countSystemShares` — at an admissible
  grammar, on either arm, for base shares `m⁰` a share vector and a count vector `N` that conserves
  flow with root mass `𝟙_s` and is anchored, the expected uses of the law at the count-system
  shares of `N` are `N`.

## Modeling decisions

* **Laws as pricing outputs.** The law at `m` is `Skeleton.repricedMeasure` (or
  `Skeleton.cutRepricedMeasure` on the cut arm), the derivation measure of the re-priced output
  of `m`'s support mask; the share law is the derivation measure of the drawn rows. Nothing is
  formed but shares; the laws are measured.
* **Arms.** Statements on the arm flag read the library's `bif` form of the two laws.
* **Expected uses** are `Skeleton.expectedCountsUnder`, the expected production counts, in `ℝ`.

## Scope

The result needs an admissible grammar, root mass `𝟙_s` (one derivation from the start) and an
anchored flow, a count vector whose count system is solvable; the base shares `m⁰` enter only off
the rules the flow visits.

## Tags

closed share vector, gated, re-priced law, share law, expected uses, count system
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- **The law at the count-system shares of an anchored flow reproduces the flow**, on either arm,
at an admissible grammar with start `s` and charge `γ`: for base shares `m0` a share vector and a
count vector `N` conserving flow with root mass `𝟙_s` and anchored there, the expected uses of the
law at `(G.cutIf cut).countSystemShares γ m0 N` are `N`. -/
theorem expectedCountsUnder_arm_repricedMeasure_countSystemShares
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    {N : G.ProdFun} (hN : G.ConservesFlow N (Pi.single s 1))
    (hNa : G.IsAnchored N (Pi.single s 1)) :
    G.expectedCountsUnder (bif cut then
        G.cutRepricedMeasure γ ((G.cutIf cut).countSystemShares γ m0 N) s else
        G.repricedMeasure γ ((G.cutIf cut).countSystemShares γ m0 N) s) = N := by
  exact (congrArg G.expectedCountsUnder (G.arm_repricedMeasure_eq_shareLaw cut γ _ s)).trans
    (expectedCountsUnder_shareLaw_countSystemShares hadm cut hm0 hN hNa)

end Skeleton

end PricedGrammars
