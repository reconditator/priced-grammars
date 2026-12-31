/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The one visitation against the other visitation objects of the library

`LawVisitation.visits Q s R` is the expected number of `R`-nodes in a derivation from `s` under
proper rows `Q`, read at its true value in `[0, ∞]`. Several other declarations name the
expected visits, each with its own carrier and its own junk convention. This file identifies the
one visitation with several of them, under exactly the hypothesis each identification needs.

## Main results

At proper rows only (no subcriticality):
* `LawVisitation.visits_eq_expVisits_lawOf` — the visits are `ExpectedCounts.expVisits` at the
  weight of the offspring law `ResidualLedger.lawOf G Q`.

Under spectral radius below one (`G.IsSubcriticalLaw Q`) at proper rows:
* `LawVisitation.toReal_visits_eq_expectedVisits` — the real part is `G.expectedVisits`.
* `LawVisitation.visits_ne_top_and_toReal_eq_expectedVisits` — **the subcritical reading**: the
  visitation is finite and is `G.expectedVisits`.
* `LawVisitation.toReal_visits_eq_treeLawVisitation` — the real part is `G.treeLawVisitation Q s`,
  the Neumann solve of the transposed mean matrix.
* `LawVisitation.visits_ne_top_and_toReal_eq_priced_expectedVisits` — at a priced grammar `P`
  whose output has spectral radius below one: the visitation of `P.output` is finite and is
  `P.expectedVisits`.
* `LawVisitation.toReal_visits_eq_drawnTreeLawVisitation` — at proper drawn rows `drawnChart cut γ
  m` of spectral radius below one, the real part is `G.drawnTreeLawVisitation cut γ m s`.

## Modeling decisions

* **The one visitation is the reference.** Every statement reads another object as a function
  of `LawVisitation.visits`; none of the objects is changed.
* **Junk values decide the hypotheses.** `expVisits` and the one visitation are `[0, ∞]`-valued
  sums over the same derivations, so they agree at proper rows with no further hypothesis.
  `expectedVisits` integrates against the derivation measure, which is the zero measure off
  subcriticality, and `treeLawVisitation` and `drawnTreeLawVisitation` are Neumann solves with junk
  `0` off summability; those identifications assume spectral radius below one, which is where the
  junk conventions are inactive.
* **Rows are given.** The rows are any proper row assignment (a pricing output, the drawn rows
  of a cut pricing, an external law); nothing here builds or changes a row.

## Scope

* The identifications with `expectedVisits`, `treeLawVisitation` and `drawnTreeLawVisitation` assume
  spectral radius below one. At a critical law these objects read their junk `0` while the
  visitation may be `⊤`; no statement is made there.
* No identification is stated here with the expected uses or with the pricing-coordinate mean
  tree-law visitation `Skeleton.meanTreeLawVisitation`. The real visit vector
  `CriticalVisits.visits G Q s R` is by its definition the real part of `ExpectedCounts.expVisits`
  at the weight of `ResidualLedger.lawOf G Q`, so at proper rows it is
  `(LawVisitation.visits Q s R).toReal` through `LawVisitation.visits_eq_expVisits_lawOf` (no
  theorem states this composite), and under spectral radius below one it is `G.expectedVisits`
  (`DivergenceRigidity.visits_eq_expectedVisits`).
* The solver visitation `Skeleton.solverVisitation` (an adjoint of the solver Jacobian,
  not a law visitation) and empirical visit counts are not treated.

## Tags

visitation, expected visits, Neumann series
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open MeasureTheory

namespace PricedGrammars

namespace LawVisitation

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The expected counts of a weight on derivations -/

/-- At proper rows the visitation is `ExpectedCounts.expVisits` at the weight of the offspring
law `ResidualLedger.lawOf G Q`. -/
theorem visits_eq_expVisits_lawOf {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s R : V) :
    visits Q s R
      = ExpectedCounts.expVisits G
          (fun w : G.Derivation s => derivMass (ResidualLedger.lawOf G Q) w) R := by
  rw [visits_eq_tsum_weight hQ, SizeMoment.rowsLaw_eq_lawOf Q hQ]
  rfl

/-! ### The subcritical reading -/

/-- Under a mean matrix of spectral radius below one the real part of the visitation is the expected
visits `G.expectedVisits`. Here `Q` is proper. -/
theorem toReal_visits_eq_expectedVisits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    (visits Q s R).toReal = G.expectedVisits Q hQ s R := by
  rw [visits_eq_lintegral hQ hsub]
  rfl

/-- **The subcritical reading.** Under a mean matrix of spectral radius below one the visitation is
finite and its value is the expected visits `G.expectedVisits`. Here `Q` is proper. -/
theorem visits_ne_top_and_toReal_eq_expectedVisits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    visits Q s R ≠ ⊤ ∧ (visits Q s R).toReal = G.expectedVisits Q hQ s R :=
  ⟨visits_ne_top hQ hsub s R, toReal_visits_eq_expectedVisits hQ hsub s R⟩

/-- Under a mean matrix of spectral radius below one the real part of the visitation is the Neumann
solve `G.treeLawVisitation Q s` of the transposed mean matrix. Here `Q` is proper. -/
theorem toReal_visits_eq_treeLawVisitation {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    (visits Q s R).toReal = G.treeLawVisitation Q s R := by
  rw [G.treeLawVisitation_eq_expectedVisits hQ hsub, toReal_visits_eq_expectedVisits hQ hsub]

/-! ### Priced grammars -/

/-- **The subcritical reading at a priced grammar.** If the output of `P` has spectral radius
below one, the visitation of the output is finite and is `P.expectedVisits`. -/
theorem visits_ne_top_and_toReal_eq_priced_expectedVisits (P : G.PricedGrammar)
    (hsub : G.IsSubcriticalLaw P.output) (s R : V) :
    visits P.output s R ≠ ⊤ ∧ (visits P.output s R).toReal = P.expectedVisits s R :=
  visits_ne_top_and_toReal_eq_expectedVisits P.output_isProperLaw hsub s R

/-! ### The cut law of a cut pricing -/

/-- At proper drawn rows `drawnChart cut γ m` of spectral radius below one, the real part of the
visitation is the tree-law visitation of the drawn rows `G.drawnTreeLawVisitation cut γ m s`. -/
theorem toReal_visits_eq_drawnTreeLawVisitation (cut : Bool) (γ m : G.ProdFun)
    (hQ : G.IsProperLaw (G.drawnChart cut γ m)) (hsub : G.IsSubcriticalLaw (G.drawnChart cut γ m))
    (s R : V) :
    (visits (G.drawnChart cut γ m) s R).toReal = G.drawnTreeLawVisitation cut γ m s R := by
  rw [G.drawnTreeLawVisitation_eq, ← G.treeLawVisitation_eq]
  exact toReal_visits_eq_treeLawVisitation hQ hsub s R

end LawVisitation

end PricedGrammars
