/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Pricing.PricingOutput

/-!
# Local share coordinates and the drawn rows at a charge and shares

Shares are the parameters of a grammar: the rows a derivation is drawn from are the pricing output
at the shares and at the from-zero solve of the shares. This file names the local coordinates of a
share vector, the drawn rows at a charge and shares on the full or the cut skeleton, their mean
tree-law visitation, and the differential of the drawn rows in the local coordinates, at a general
charge and general shares.

* **Local coordinates.** At every rule one production is designated (by choice), the *pivot*.
  The coordinates `ϑ ∈ ℝ^d`, `d = Σ_R (n_R − 1)`, of a share vector are its values at the other
  productions; the pivot share is recovered as `n_R` minus the others.
* **Drawn rows.** At a charge `γ` and shares `m`, on the full skeleton or on the cut skeleton, the
  drawn rows are the pricing output `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))` at the from-zero
  solves `Γ̄`, read on the productions of the skeleton.

## Main definitions

* `Skeleton.IsPivot`, `Skeleton.CoordIdx` — the designated production of a rule and
  the index type of the local coordinates, with classical `Fintype` and `DecidableEq` instances.
* `Skeleton.simplexCoords`, `Skeleton.coordShares` — the coordinates of shares and
  the shares of coordinates.
* `Skeleton.drawnChart`, `Skeleton.drawnTreeLawVisitation` — the drawn rows at `(γ, m)` and
  their mean visitation.
* `Skeleton.chartCoordJacobian` — the differential of the drawn rows in local coordinates.

## Main results

Only definitional lemmas: the two branches of the shares of coordinates
(`Skeleton.coordShares_of_isPivot`, `Skeleton.coordShares_of_not_isPivot`), the
unfolding of the drawn rows, of their tree-law visitation and of the differential, and the
full-skeleton reading of the drawn rows (`Skeleton.drawnChart_false`).

## Modeling decisions

* **The pivot is chosen, stated.** `IsPivot p` holds when `p` is `Classical.choice` of the
  nonemptiness of the productions of its rule.
  The local coordinates are indexed by the non-pivot productions. `Skeleton.CoordIdx` carries
  classical `Fintype` and `DecidableEq` instances, so matrices on it have inverses and coordinate
  directions.
* **The coordinates are a global affine chart.** `coordShares ϑ` puts `ϑ` at the non-pivot
  productions and `n_R − Σ_{non-pivot} ϑ` at the pivot, so every coordinate vector gives values
  summing to `n_R` at every rule. No coordinate vector is excluded by the definitions.
* **Both arms by one flag.** `cut : Bool` selects the priced skeleton through
  `Skeleton.cutIf` (the cut skeleton at `true`, `G` itself at `false`); the
  productions, and hence the production functions, are those of `G`. The charge `γ` is a separate
  production function; the cost field is never read. At `cut = false` the drawn rows are the chart
  `Skeleton.chart` at `γ, m` definitionally.
* **Everything is read from the pricing output and the from-zero solve.** The tree-law visitation is
  the Neumann solve of the mean matrix of the drawn rows on `G` (every reference of `G` counted,
  those leaving a component included on the cut arm). JUNK VALUES: the drawn rows
  inherit those of `Skeleton.chart`; the tree-law visitation is `0` at coordinates whose series is
  not summable.
* **Derivatives.** The chart differential is Mathlib `fderiv` applied to a coordinate direction.
  JUNK VALUE: `0` where the map is not differentiable.

## Scope

Objects and definitional lemmas only. Nothing here proves that the coordinates are a chart of the
open share simplex, that the drawn rows are a proper subcritical law, or that they are
differentiable in the coordinates. The likelihood, the score and the Fisher information read in
these coordinates are in `PricedGrammars.Estimation.ShareScore`.

## Tags

local coordinates, share simplex, drawn rows, chart differential
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Local coordinates -/

/-- A production `p` of `R` is **the pivot** of `R` when it is the production designated by
`Classical.choice` from the nonemptiness of the productions of `R`. -/
def IsPivot {R : V} (p : G.Production R) : Prop :=
  p = Classical.choice (inferInstance : Nonempty (G.Production R))

/-- **The index type of the local coordinates**: the productions `⟨R, p⟩` that are not the pivot
of their rule. -/
def CoordIdx : Type _ := {a : Σ R : V, G.Production R // ¬ G.IsPivot a.2}

open Classical in
/-- The local coordinates are finitely many (classical decidability of the pivot). -/
noncomputable instance : Fintype G.CoordIdx :=
  inferInstanceAs (Fintype {a : Σ R : V, G.Production R // ¬ G.IsPivot a.2})

/-- Equality of local coordinates is decided classically. -/
noncomputable instance : DecidableEq G.CoordIdx := Classical.decEq _

/-- **The local coordinates** `ϑ(m)` of shares `m`: the values of `m` at the non-pivot
productions. -/
def simplexCoords (m : G.ProdFun) : G.CoordIdx → ℝ := fun a => m a.1.1 a.1.2

open Classical in
/-- **The shares of local coordinates** `ϑ`: `ϑ` at a non-pivot production, and
`n_R − Σ_{q non-pivot} ϑ(q)` at the pivot of `R`. -/
noncomputable def coordShares (ϑ : G.CoordIdx → ℝ) : G.ProdFun :=
  fun R p =>
    if h : G.IsPivot p then
      (G.n R : ℝ) - ∑ q : {q : G.Production R // ¬ G.IsPivot q}, ϑ ⟨⟨R, q.1⟩, q.2⟩
    else ϑ ⟨⟨R, p⟩, h⟩

open Classical in
/-- At the pivot, the shares of coordinates are `n_R` minus the other coordinates. -/
lemma coordShares_of_isPivot (ϑ : G.CoordIdx → ℝ) {R : V} {p : G.Production R} (h : G.IsPivot p) :
    G.coordShares ϑ R p =
      (G.n R : ℝ) - ∑ q : {q : G.Production R // ¬ G.IsPivot q}, ϑ ⟨⟨R, q.1⟩, q.2⟩ :=
  dif_pos h

/-- Off the pivot, the shares of coordinates are the coordinate. -/
lemma coordShares_of_not_isPivot (ϑ : G.CoordIdx → ℝ) {R : V} {p : G.Production R}
    (h : ¬ G.IsPivot p) : G.coordShares ϑ R p = ϑ ⟨⟨R, p⟩, h⟩ :=
  dif_neg h

/-! ### Drawn rows at a charge and shares -/

variable [DecidableEq V]

/-- **The drawn rows** at a charge `γ` and shares `m`: the chart (pricing output at the from-zero
solves) of the priced skeleton — the cut skeleton when `cut` holds, `G` otherwise — read
on the productions of `G`. It inherits the junk values of `chart`. -/
noncomputable def drawnChart (cut : Bool) (γ m : G.ProdFun) : G.ProdFun :=
  (G.cutIf cut).chart γ m

/-- Unfolding the drawn rows. -/
lemma drawnChart_eq (cut : Bool) (γ m : G.ProdFun) :
    G.drawnChart cut γ m = (G.cutIf cut).chart γ m := rfl

/-- On the full skeleton the drawn rows are the chart of `G`. -/
@[simp]
lemma drawnChart_false (γ m : G.ProdFun) : G.drawnChart false γ m = G.chart γ m := rfl

/-- **The tree-law visitation of the drawn rows** `Gr_M(s, ·) = Σ_k (Mᵀ)^k·𝟙_s`, with `M` the mean
matrix on `G` of the drawn rows (every reference of `G` counted). JUNK VALUE: `0` at coordinates
whose series is not summable. -/
noncomputable def drawnTreeLawVisitation (cut : Bool) (γ m : G.ProdFun) (s : V) : V → ℝ :=
  (G.meanMatrix (G.drawnChart cut γ m))ᵀ.neumannSolve (Pi.single s 1)

/-- Unfolding the tree-law visitation of the drawn rows. -/
lemma drawnTreeLawVisitation_eq (cut : Bool) (γ m : G.ProdFun) (s : V) :
    G.drawnTreeLawVisitation cut γ m s =
      (G.meanMatrix (G.drawnChart cut γ m))ᵀ.neumannSolve (Pi.single s 1) := rfl

/-- **The chart differential in local coordinates** `Dχ`: entry `(a, b)` is the derivative at
`ϑ(m)` of the drawn row entry at `a` of the shares of the coordinates, along the coordinate
direction of `b`. JUNK VALUE: the zero matrix where that map is not differentiable. -/
noncomputable def chartCoordJacobian (cut : Bool) (γ m : G.ProdFun) :
    Matrix (Σ R : V, G.Production R) G.CoordIdx ℝ :=
  Matrix.of fun a b =>
    fderiv ℝ (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m)
      (Pi.single b 1) a.1 a.2

/-- The entries of the chart differential in local coordinates. -/
lemma chartCoordJacobian_apply (cut : Bool) (γ m : G.ProdFun) (a : Σ R : V, G.Production R)
    (b : G.CoordIdx) :
    G.chartCoordJacobian cut γ m a b =
      fderiv ℝ (fun ϑ => G.drawnChart cut γ (G.coordShares ϑ)) (G.simplexCoords m)
        (Pi.single b 1) a.1 a.2 := rfl

end Skeleton

end PricedGrammars
