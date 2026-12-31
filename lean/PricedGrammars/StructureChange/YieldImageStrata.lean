/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.LawStrata
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.Census.CensusPressure

/-!
# Size strata of a derivation law and size-keeping maps

The derivations from `s` carry a size, their node count `DerivationLaw.nodeCount`; an image of
them (a relabelling, a forgetting of labels) may carry a size of its own. This module reads the
law-level size strata and pressure of `ProbabilityTheory.Occupancy` at a derivation law, where they
are the stratum sums and the pressure of the rows, and names the maps out of the derivations that
keep the size.

## Main definitions

* `Skeleton.IsSizeKeeping` — a map `φ` from the derivations from `s` to a sized set with
  `size (φ τ) = |τ|` for every derivation `τ`.

## Main results

* `Skeleton.lawStrataSum_derivationMeasure` — at proper subcritical rows `Q`, the size stratum of
  the derivation measure from `s` under the node count is `Skeleton.strataSum` of `Q`.
* `Skeleton.lawPressure_derivationMeasure` — at proper subcritical rows `Q`, the pressure of the
  derivation measure from `s` under the node count is `Skeleton.pressure` of `Q`.

## Modeling decisions

* The law is `Skeleton.derivationMeasure Q hQ s`; its point masses are the derivation probabilities
  when the rows are subcritical (`RootConditioning.derivationMeasure_singleton`), which is why both
  bridges ask subcriticality.
* The size of a derivation is its number of production applications, `DerivationLaw.nodeCount`,
  the size of the shipped strata; the size of an image is any `size : Y → ℕ` the caller supplies,
  and `IsSizeKeeping` ties the two.

## Scope

Only the predicate and the two identifications are here. No comparison between the pressure of an
image law and the pressure of the derivation law is proved, at any order and for any map.

## Tags

strata, pressure, size-keeping map, forgetting, derivation law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A size-keeping map** out of the derivations from `s`: every derivation `τ` is sent to an
image whose size is the node count of `τ`. -/
def IsSizeKeeping {s : V} {Y : Type*} (φ : G.Derivation s → Y) (size : Y → ℕ) : Prop :=
  ∀ τ, size (φ τ) = DerivationLaw.nodeCount τ

variable [DecidableEq V]

/-- **The size strata of a derivation law are the stratum sums of its rows**: at proper
subcritical rows `Q`, the stratum at size `n` and order `β` of the derivation measure from `s`,
sized by the node count, is `S_n(β)` of `Q`. -/
theorem lawStrataSum_derivationMeasure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (n : ℕ) (β : ℝ) :
    ProbabilityTheory.Occupancy.lawStrataSum (G.derivationMeasure Q hQ s)
      DerivationLaw.nodeCount n β = G.strataSum Q s n β := by
  simp only [ProbabilityTheory.Occupancy.lawStrataSum, strataSum_eq,
    RootConditioning.derivationMeasure_singleton G hQ hsub]

/-- **The pressure of a derivation law is the pressure of its rows**: at proper subcritical rows
`Q`, the pressure at order `β` of the derivation measure from `s`, sized by the node count, is
`𝒫(β)` of `Q`. -/
theorem lawPressure_derivationMeasure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) (β : ℝ) :
    ProbabilityTheory.Occupancy.lawPressure (G.derivationMeasure Q hQ s)
      DerivationLaw.nodeCount β = G.pressure Q s β := by
  simp only [ProbabilityTheory.Occupancy.lawPressure, pressure_eq,
    lawStrataSum_derivationMeasure hQ hsub]

end Skeleton

end PricedGrammars
