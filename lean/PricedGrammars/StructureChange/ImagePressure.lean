/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.Pricing.ComponentPassSolve
public import PricedGrammars.StructureChange.YieldImageStrata
import PricedGrammars.Classical.Probability.LawStrataMap

/-!
# The pressure of an image of the derivations under a size-keeping map

Drawing derivations from `s` at drawn rows `Q` and reading each draw through a map `φ` that keeps
the size (the image of a derivation has the derivation's node count as its size) gives an image law
on a sized set. Its size strata are the derivation strata merged along the fibres of `φ`, each fibre
lying inside one size, so its pressure is at most the pressure of the rows at every order in
`(0, 1]`, and at order `0` when `φ` is onto; at every order `β ≥ 1` it is at least the pressure of
the rows.

## Main results

* `Skeleton.lawPressure_map_le_pressure` — for proper drawn rows `Q` of a grammar, a size-keeping
  `φ` and an order `β ∈ [0, 1]` with `β > 0` or `φ` onto, the image pressure is at most
  `Skeleton.pressure` of `Q` at `β`.
* `Skeleton.pressure_le_lawPressure_map` — under the same standing hypotheses, at every order
  `β ≥ 1` the image pressure is at least `Skeleton.pressure` of `Q` at `β`.

## Modeling decisions

* The law is `Skeleton.derivationMeasure Q hQp s` at drawn rows `Q`
  (`Skeleton.IsDrawnRows`), which are subcritical
  (`Skeleton.isSubcriticalLaw_of_isDrawnRows`).
* The image pressure is `ProbabilityTheory.Occupancy.lawPressure` of the image law under the
  caller's size on `Y`, and the derivation pressure is `Skeleton.pressure`, identified with the
  law-level pressure under the node count by `Skeleton.lawPressure_derivationMeasure`.
* "Size-keeping" is `Skeleton.IsSizeKeeping`; the target `Y` carries measurable points only and
  need not be countable.

## Scope

* At order `0` the image strata count every image of size `n`, massless ones included
  (`0^0 = 1`), so the upper bound at order `0` is proved only for `φ` onto `Y`.
* Orders `β < 0` are not treated, and no condition for equality is given.
* The comparisons are for size-keeping maps only; nothing is said about the strata of a map that
  changes the size, such as the yield.

## Tags

pressure, strata, image law, size-keeping map, derivation law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The image pressure of a size-keeping map is at most the derivation pressure at every order in
`[0, 1]`**: at proper drawn rows `Q` of a grammar, the image pressure `𝒫^φ` and the derivation
pressure `𝒫` satisfy `𝒫^φ(β) ≤ 𝒫(β)` for `0 ≤ β ≤ 1`, when `β > 0` or the map `φ` is onto. -/
theorem lawPressure_map_le_pressure (G : Skeleton V) (Q : G.ProdFun)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y)
    (size : Y → ℕ) (hφ : IsSizeKeeping φ size) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ : 0 < β ∨ Function.Surjective φ) :
    ProbabilityTheory.Occupancy.lawPressure ((G.derivationMeasure Q hQp s).map φ) size β ≤
      G.pressure Q s β := by
  rw [← lawPressure_derivationMeasure hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s β]
  exact ProbabilityTheory.Occupancy.lawPressure_map_le _ hφ hβ0 hβ1 hβ

/-- **The image pressure of a size-keeping map is at least the derivation pressure at every order at
least one**: at proper drawn rows `Q` of a grammar, the image pressure `𝒫^φ` under the map `φ` and
the derivation pressure `𝒫` satisfy `𝒫(β) ≤ 𝒫^φ(β)` for `β ≥ 1`. -/
theorem pressure_le_lawPressure_map (G : Skeleton V) (Q : G.ProdFun)
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (φ : G.Derivation s → Y)
    (size : Y → ℕ) (hφ : IsSizeKeeping φ size) {β : ℝ} (hβ : 1 ≤ β) :
    G.pressure Q s β ≤
      ProbabilityTheory.Occupancy.lawPressure ((G.derivationMeasure Q hQp s).map φ) size β := by
  rw [← lawPressure_derivationMeasure hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) s β]
  exact ProbabilityTheory.Occupancy.lawPressure_le_map _ hφ hβ

end Skeleton

end PricedGrammars
