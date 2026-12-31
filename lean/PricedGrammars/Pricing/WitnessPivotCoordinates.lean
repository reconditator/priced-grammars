/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PivotCoordinates

/-!
# Witness-pivot coordinates

On a productive skeleton every rule has a chosen *witness production* `p^wit_R`, all of whose
references have strictly smaller productive depth (`Skeleton.witnessProduction`). Taking it as the
*pivot* of its rule, a share vector, a row assignment and a vector of expected uses are written by
their entries at the other productions:

* a share vector `m` by the ratios `m_p / n_R`;
* rows `Q` by the entries `Q(p|R)`;
* expected uses `t` by the entries `t(p)`.

A rule with a single production contributes no coordinate (its production is the pivot). The pivot
entry of a share vector is `n_R·(1 − Σ_{others} m_q/n_R)` and the pivot entry of a row is
`1 − Σ_{others} Q(q|R)`. In these coordinates the three maps of the pricing — the chart (shares to
rows), the expected uses of rows from a start `s`, and their composite (shares to expected uses) —
are maps from one coordinate space to itself, and their Jacobian determinants are defined.

Every object here is the object of `PricedGrammars.Pricing.PivotCoordinates` at the choice of pivots
`Skeleton.witnessPivotChoice`; this file gives those instances their names.

## Main definitions

* `Skeleton.IsWitnessPivot`, `Skeleton.WitnessCoordIdx` — the witness production of its rule as
  pivot, and the index type of the coordinates (the productions that are not pivots).
* `Skeleton.witnessCoords` — the coordinates of rows or of expected uses: the entries at the
  non-pivot productions.
* `Skeleton.witnessShareCoords` — the coordinates of shares: the ratios `m_p / n_R` at the
  non-pivot productions.
* `Skeleton.witnessCoordShares`, `Skeleton.witnessCoordRows` — the shares and the rows of
  coordinates (the pivot entries restored).
* `Skeleton.witnessChartMap`, `Skeleton.witnessUsesMap`, `Skeleton.witnessSharesUsesMap` — the
  chart, the expected uses and their composite, read in witness-pivot coordinates.
* `Skeleton.witnessChartJacDet`, `Skeleton.witnessUsesJacDet`,
  `Skeleton.witnessSharesUsesJacDet` — their Jacobian determinants.

## Main results

* `Skeleton.isWitnessPivot_iff` — a production is the pivot exactly when it is the witness
  production of its rule.
* `Skeleton.pivotChartJacDet_witnessPivotChoice`, `Skeleton.pivotUsesJacDet_witnessPivotChoice`,
  `Skeleton.pivotSharesUsesJacDet_witnessPivotChoice` — the Jacobian determinants of the general
  family at the witness choice are the witness-pivot ones, by definition.

## Modeling decisions

* **One family.** Each name is an abbreviation of the general object at
  `Skeleton.witnessPivotChoice hG`, so every statement proved at an arbitrary choice of pivots (the
  round trips between points and coordinates among them) applies to it as it stands.
* **The pivot is the witness production.** The choice is the one fixed once by
  `Skeleton.witnessProduction`, so the coordinates depend on it and on nothing else.
* **Share coordinates are ratios.** The share coordinate at `p` is `m_p / n_R`, the share divided
  by the production count of its rule; the row and expected-use coordinates are the entries
  themselves.
* **The three maps and the determinants** carry the junk values of the general family: `0` where
  the Neumann series of the visitation does not sum or where the map is not differentiable, and the
  chart's junk values off share vectors.
* **Relation to the other pivot.** `Skeleton.CoordIdx` and `Skeleton.chartCoordJacobian`
  (in `PricedGrammars.Pricing.ChartCoordinates`) use another pivot (`Skeleton.IsPivot`, an
  arbitrary production chosen by `Classical.choice`) and the shares themselves as coordinates;
  the objects of this file are independent of those.

## Scope

Names only: the instances of the general family at one choice of pivots. That the three maps are
differentiable, that flow conservation returns the pivot entries of an expected-uses vector from the
others, and every formula for the Jacobian determinants are not proved here.

## Tags

witness production, pivot, local coordinates, share simplex, Jacobian determinant
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V) (hG : G.Productive)

/-! ### The pivot and the coordinate index -/

/-- A production `p` of `R` is **the witness pivot** of its rule when it is the witness production
`p^wit_R` fixed by `Skeleton.witnessProduction`. -/
abbrev IsWitnessPivot {R : V} (p : G.Production R) : Prop :=
  G.IsPivotOf (G.witnessPivotChoice hG) p

/-- A production is the witness pivot exactly when it is the witness production of its rule. Here
`G` is productive. -/
lemma isWitnessPivot_iff {R : V} (p : G.Production R) :
    G.IsWitnessPivot hG p ↔ p = G.witnessProduction hG R := Iff.rfl

/-- **The index type of the witness-pivot coordinates**: the productions `⟨R, p⟩` that are not
the witness pivot of their rule. -/
abbrev WitnessCoordIdx : Type _ := G.PivotCoordIdx (G.witnessPivotChoice hG)

/-! ### The coordinate maps -/

/-- **The witness-pivot coordinates of rows or of expected uses** `f`: the entries of `f` at the
productions that are not pivots. -/
noncomputable abbrev witnessCoords (f : G.ProdFun) : G.WitnessCoordIdx hG → ℝ :=
  G.pivotCoords (G.witnessPivotChoice hG) f

/-- **The witness-pivot coordinates of shares** `m`: the ratios `m_p / n_R` at the productions
that are not pivots. -/
noncomputable abbrev witnessShareCoords (m : G.ProdFun) : G.WitnessCoordIdx hG → ℝ :=
  G.pivotShareCoords (G.witnessPivotChoice hG) m

/-- **The shares of witness-pivot coordinates** `ϑ`: `n_R·ϑ_p` off the pivot, and
`n_R·(1 − Σ_{q not the pivot} ϑ_q)` at the pivot of `R`. -/
noncomputable abbrev witnessCoordShares (ϑ : G.WitnessCoordIdx hG → ℝ) : G.ProdFun :=
  G.pivotCoordShares (G.witnessPivotChoice hG) ϑ

/-- **The rows of witness-pivot coordinates** `ϑ`: `ϑ_p` off the pivot, and
`1 − Σ_{q not the pivot} ϑ_q` at the pivot of `R`. -/
noncomputable abbrev witnessCoordRows (ϑ : G.WitnessCoordIdx hG → ℝ) : G.ProdFun :=
  G.pivotCoordRows (G.witnessPivotChoice hG) ϑ

/-! ### The three maps and their Jacobian determinants -/

/-- **The chart in witness-pivot coordinates** at a charge `γ`: coordinates of shares to
coordinates of the pricing output `Skeleton.chart γ m` at the shares of the coordinates. -/
noncomputable abbrev witnessChartMap (γ : G.ProdFun) :
    (G.WitnessCoordIdx hG → ℝ) → (G.WitnessCoordIdx hG → ℝ) :=
  G.pivotChartMap (G.witnessPivotChoice hG) γ

/-- **The Jacobian determinant of the chart** `det Dχ_γ` at shares `m`, in witness-pivot
coordinates. JUNK VALUE: `0` where the map is not differentiable. -/
noncomputable abbrev witnessChartJacDet (γ m : G.ProdFun) : ℝ :=
  G.pivotChartJacDet (G.witnessPivotChoice hG) γ m

/-- At the witness choice, the Jacobian determinant of the chart is the witness-pivot one. Here `G`
is productive. -/
lemma pivotChartJacDet_witnessPivotChoice (γ m : G.ProdFun) :
    G.pivotChartJacDet (G.witnessPivotChoice hG) γ m = G.witnessChartJacDet hG γ m := rfl

variable [DecidableEq V]

/-- **The expected uses in witness-pivot coordinates** from a start `s`: coordinates of rows `Q`
to coordinates of the expected uses `t^Q_s(p) = Gr_Q(s, R)·Q(p|R)` (`Gr_Q(s, ·)` the tree-law
visitation `Skeleton.treeLawVisitation`) at the rows of the coordinates. -/
noncomputable abbrev witnessUsesMap (s : V) :
    (G.WitnessCoordIdx hG → ℝ) → (G.WitnessCoordIdx hG → ℝ) :=
  G.pivotUsesMap (G.witnessPivotChoice hG) s

/-- **Shares to expected uses in witness-pivot coordinates** at a charge `γ` and a start `s`:
coordinates of shares to coordinates of the expected uses from `s` of the pricing output at the
shares of the coordinates. -/
noncomputable abbrev witnessSharesUsesMap (γ : G.ProdFun) (s : V) :
    (G.WitnessCoordIdx hG → ℝ) → (G.WitnessCoordIdx hG → ℝ) :=
  G.pivotSharesUsesMap (G.witnessPivotChoice hG) γ s

/-- **The Jacobian determinant of the expected uses** `det Dt` at rows `Q` from a start `s`, in
witness-pivot coordinates. JUNK VALUE: `0` where the map is not differentiable. -/
noncomputable abbrev witnessUsesJacDet (s : V) (Q : G.ProdFun) : ℝ :=
  G.pivotUsesJacDet (G.witnessPivotChoice hG) s Q

/-- **The Jacobian determinant of shares to expected uses** `det D(t ∘ χ_γ)` at shares `m` from a
start `s`, in witness-pivot coordinates. JUNK VALUE: `0` where the map is not differentiable. -/
noncomputable abbrev witnessSharesUsesJacDet (γ : G.ProdFun) (s : V) (m : G.ProdFun) : ℝ :=
  G.pivotSharesUsesJacDet (G.witnessPivotChoice hG) γ s m

/-- At the witness choice, the Jacobian determinant of the expected uses is the witness-pivot one.
Here `G` is productive. -/
lemma pivotUsesJacDet_witnessPivotChoice (s : V) (Q : G.ProdFun) :
    G.pivotUsesJacDet (G.witnessPivotChoice hG) s Q = G.witnessUsesJacDet hG s Q := rfl

/-- At the witness choice, the Jacobian determinant of shares to expected uses is the witness-pivot
one. Here `G` is productive. -/
lemma pivotSharesUsesJacDet_witnessPivotChoice (γ : G.ProdFun) (s : V) (m : G.ProdFun) :
    G.pivotSharesUsesJacDet (G.witnessPivotChoice hG) γ s m =
      G.witnessSharesUsesJacDet hG γ s m := rfl

end Skeleton

end PricedGrammars
