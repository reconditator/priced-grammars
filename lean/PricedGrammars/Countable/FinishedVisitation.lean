/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation

/-!
# The visitation and the expected uses on finished derivations

For rows `Q` on a countable skeleton (the rows of a law among them) and a start `s`, the
*visitation* `v^Q_s(R) = Σ_τ Q(τ)·N_R(τ)` and the *expected uses* `t^Q_s(p) = Σ_τ Q(τ)·N_p(τ)` are
sums over the finished derivations `τ` from `s` of their mass times the number of nodes labelled
`R`, and the number of nodes applying `p`. This module names the two sums and compares them with
the tree-law visitation `Gr_Q(s, R)` and the tree-law expected uses `Gr_Q(s, R)·Q(p|R)`: they are
equal where the law finishes from `s`, and at most these at every law.

## Main definitions

* `PricedGrammars.CountableSkeleton.finishedVisitation` — `v^Q_s`.
* `PricedGrammars.CountableSkeleton.finishedExpectedUses` — `t^Q_s`.

## Main results

* `PricedGrammars.CountableSkeleton.finishedVisitation_eq_treeLawVisitation`,
  `PricedGrammars.CountableSkeleton.finishedExpectedUses_eq_treeLawExpectedUses` — at a law that
  finishes from `s` (`q(s) = 1`), `v^Q_s = Gr_Q(s, ·)` and `t^Q_s(p) = Gr_Q(s, R)·Q(p|R)`.
* `PricedGrammars.CountableSkeleton.finishedVisitation_le_treeLawVisitation`,
  `PricedGrammars.CountableSkeleton.finishedExpectedUses_le_treeLawExpectedUses` — at every law,
  finishing or not, `v^Q_s ≤ Gr_Q(s, ·)` and `t^Q_s(p) ≤ Gr_Q(s, R)·Q(p|R)`.

## Modeling decisions

* The two sums are defined for any row function with values in `[0, ∞]`, as `derivMass` is; the
  comparisons are stated for the rows of a proper law.
* Node counts are `Derivation.visitCount` and `Derivation.useCount`, the indicator instances of
  the statistic sum; the sums are read in `[0, ∞]` and may be `∞`.
* `finishedVisitation_apply` and `finishedExpectedUses_apply` unfold the names to the inline
  sums, by `rfl`.

## Scope

* The equalities need `q(s) = 1`; without it only the upper bounds are stated, and the value of the
  finished sums at a law that does not finish from `s` is not given here.
* Nothing here concerns the tree law's own readings (`Visitation`), which hold at every proper law
  under countably many rules.

## Tags

visitation, expected uses, finished derivations, tree-law visitation, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The visitation** `v^Q_s(R) = Σ_τ Q(τ)·N_R(τ)` of rows `Q` from a start `s`: the sum over the
finished derivations `τ` from `s` of their mass times their number of nodes labelled `R`. -/
def finishedVisitation (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, G.derivMass Q τ * τ.visitCount R

/-- **The expected uses** `t^Q_s(p) = Σ_τ Q(τ)·N_p(τ)` of a production `p` of `R` from a start `s`:
the sum over the finished derivations `τ` from `s` of their mass times their number of nodes
applying `p`. -/
def finishedExpectedUses (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) (R : V) (p : G.Production R) :
    ℝ≥0∞ :=
  ∑' τ : G.Derivation s, G.derivMass Q τ * τ.useCount p

variable {G}

theorem finishedVisitation_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s R : V) :
    G.finishedVisitation Q s R = ∑' τ : G.Derivation s, G.derivMass Q τ * τ.visitCount R := rfl

theorem finishedExpectedUses_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (s R : V)
    (p : G.Production R) :
    G.finishedExpectedUses Q s R p = ∑' τ : G.Derivation s, G.derivMass Q τ * τ.useCount p := rfl

/-- **The visitation is the tree-law visitation where the law finishes**: `q(s) = 1` gives
`v^Q_s(R) = Gr_Q(s, R)` at every rule. -/
theorem finishedVisitation_eq_treeLawVisitation (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    G.finishedVisitation Q.rows s = G.treeLawVisitation Q.rows s :=
  funext (tsum_derivMass_mul_visitCount_eq Q hs)

/-- **The expected uses are the tree-law expected uses where the law finishes**: `q(s) = 1` gives
`t^Q_s(p) = Gr_Q(s, R)·Q(p|R)` at every production. -/
theorem finishedExpectedUses_eq_treeLawExpectedUses (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    G.finishedExpectedUses Q.rows s = G.treeLawExpectedUses Q.rows s :=
  funext fun _ => funext (tsum_derivMass_mul_useCount_eq Q hs)

/-- **The visitation is at most the tree-law visitation**, at every law: `v^Q_s(R) ≤ Gr_Q(s, R)`. -/
theorem finishedVisitation_le_treeLawVisitation (Q : G.ProperLaw) (s : V) :
    G.finishedVisitation Q.rows s ≤ G.treeLawVisitation Q.rows s := by
  classical
  intro R
  refine (tsum_derivMass_mul_statisticSum_le Q (fun T _ => if T = R then 1 else 0) s).trans ?_
  exact (tsum_treeLawVisitation_mul_tsum_rows_mul_ite Q s R).le

/-- **The expected uses are at most the tree-law expected uses**, at every law:
`t^Q_s(p) ≤ Gr_Q(s, R)·Q(p|R)`. -/
theorem finishedExpectedUses_le_treeLawExpectedUses (Q : G.ProperLaw) (s : V) {R : V}
    (p : G.Production R) :
    G.finishedExpectedUses Q.rows s R p ≤ G.treeLawExpectedUses Q.rows s R p := by
  classical
  refine (tsum_derivMass_mul_statisticSum_le Q
    (fun T q => if (⟨T, q⟩ : Σ T, G.Production T) = ⟨R, p⟩ then 1 else 0) s).trans ?_
  exact (tsum_treeLawVisitation_mul_tsum_rows_mul_ite_sigma Q.rows s p).le

end CountableSkeleton

end PricedGrammars
