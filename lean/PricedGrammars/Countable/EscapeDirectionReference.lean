/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinKernel
public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.EscapeDirections

/-!
# The point mass at a reference rule is a Martin reference

Let `s` be a rule from which the mean matrix reaches every rule (`Gr(s, R) ≠ 0` for every `R`).
The point mass `Pi.single s 1` at `s` is a Martin reference of the mean matrix exactly when the
tree-law visitation of `s` is nonzero and finite at every rule
(`NonnegKernel.isMartinReference_single_iff`). The tree-law visitation is finite for a proper law of
finite expected charge at a charge positive on every production
(`CountableSkeleton.treeLawVisitation_ne_top`), and for the pricing output at a solved charge of a
closed share profile (`CountableSkeleton.IsSolvedCharge.treeLawVisitation_ne_top`); so in both cases
reach from `s` makes the point mass at `s` a Martin reference.

## Main results

* `CountableSkeleton.isMartinReference_single_meanMatrix_of_treeLawVisitation_ne_top` — any row
  function, a rule `s` with tree-law visitation nonzero and finite at every rule: `Pi.single s 1` is
  a Martin reference of the mean matrix.
* `CountableSkeleton.isMartinReference_single_meanMatrix` — positive charge, a proper law of
  finite expected charge, reach from `s`: the same.
* `CountableSkeleton.IsSolvedCharge.isMartinReference_single_meanMatrix` — positive charge, a
  solved charge of a closed share profile, reach from `s` for the mean matrix of the pricing
  output: the same for that kernel.

## Modeling decisions

* Reach from `s` is stated as `Gr(s, R) ≠ 0` for every rule `R`, as in
  `CountableSkeleton.harmonicCone_martinRepresentation`; at an irreducible mean matrix it holds
  from every rule.

## Scope

* A law of infinite expected charge is treated only through the row form, which asks the tree-law
  visitation of `s` to be finite.

## Tags

countable skeleton, mean matrix, Martin reference, tree-law visitation, expected charge, solved
charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- **The point mass at a rule is a Martin reference, row form**: for any row function `Q`, if the
tree-law visitation of the mean matrix from `s` is nonzero and finite at every rule, the point mass
at `s` is a Martin reference of the mean matrix. -/
theorem isMartinReference_single_meanMatrix_of_treeLawVisitation_ne_top [DecidableEq V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s : V} (hs : ∀ R, (G.meanMatrix Q).green s R ≠ 0)
    (ht : ∀ R, (G.meanMatrix Q).green s R ≠ ⊤) :
    NonnegKernel.IsMartinReference (G.meanMatrix Q) (Pi.single s 1) :=
  (NonnegKernel.isMartinReference_single_iff _ s).2 fun R => ⟨hs R, ht R⟩

/-- **The point mass at a reference rule is a Martin reference**: at a charge positive on every
production, for a proper law of finite expected charge whose mean matrix reaches every rule from
`s`, the point mass at `s` is a Martin reference of the mean matrix. -/
theorem isMartinReference_single_meanMatrix [DecidableEq V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : G.HasFiniteExpectedCharge γ Q.rows) {s : V}
    (hs : ∀ R, (G.meanMatrix Q.rows).green s R ≠ 0) :
    NonnegKernel.IsMartinReference (G.meanMatrix Q.rows) (Pi.single s 1) :=
  isMartinReference_single_meanMatrix_of_treeLawVisitation_ne_top hs (treeLawVisitation_ne_top hγ hQ
      s)

/-- **The point mass at a reference rule is a Martin reference of the pricing output**: at a
charge positive on every production and a solved charge `x` of a closed share profile, if the
mean matrix of the pricing output reaches every rule from `s`, the point mass at `s` is a Martin
reference of that mean matrix. -/
theorem IsSolvedCharge.isMartinReference_single_meanMatrix [DecidableEq V]
    {sp : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile sp) (hx : G.IsSolvedCharge γ sp x) {s : V}
    (hs : ∀ R, (G.meanMatrix (G.pricingOutput γ sp x)).green s R ≠ 0) :
    NonnegKernel.IsMartinReference (G.meanMatrix (G.pricingOutput γ sp x)) (Pi.single s 1) :=
  isMartinReference_single_meanMatrix_of_treeLawVisitation_ne_top hs (hx.treeLawVisitation_ne_top hγ
      hm s)

end CountableSkeleton

end PricedGrammars
