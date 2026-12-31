/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.ProductionAverages
public import PricedGrammars.Skeleton.Basic

/-!
# The normalized law of a positive production function

A positive function `t` on the productions of each rule names a law by normalizing each row:
`P_t(p|R) = t(p)/Σ_q t(q)`. This module defines that law and proves the elementary facts about it:
its averages are `t`-weighted means, and on a rule it is a probability row. Such a law is a
comparison object (for instance, a mean shape `f` evaluated at the production charges through the
productions gives one), not the pricing output of a charge and a share vector.

## Main definitions

* `rowNormalizedLaw` — the law `P_t(p|R) = t(p)/Σ_q t(q)` of a production function `t`.

## Main results

* `pricedAvg_rowNormalizedLaw` — the average of `g` under `P_t` is the `t`-weighted mean of `g`.
* `sum_positiveRow_pos` — a positive production function has positive total mass at a rule.
* `rowNormalizedLaw_nonneg`, `rowNormalizedLaw_normalized` — for a positive production function the
  law is nonnegative, and sums to one at a rule.

## Modeling decisions

* `rowNormalizedLaw` is computed directly by normalizing a positive function of the production; it
  is not the pricing output of a charge and a share vector, and nothing here installs it.
* With real division, a row of total mass `0` gives the junk value `0`.

## Scope

* Only the normalized law and its elementary facts are stated. No mean-shape operator, fixed
  point, coherence, equal-share characterization, covariance identity or Lehmer-mean formula is
  defined or proved here.

## Tags

skeleton, normalized law, mean shape, harmonic mean
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Averages under an arbitrary positive production function -/

section TiltLaw

/-- The **normalized law** of an unnormalized positive production function `t`:
`P_t(p|R) = t(p)/Σ_q t(q)`. JUNK VALUE: `0` where the total `Σ_q t(q)` is `0`. -/
noncomputable def rowNormalizedLaw (t : ∀ R, G.Production R → ℝ) : ∀ R, G.Production R → ℝ :=
  fun R p => t R p / ∑ q : G.Production R, t R q

variable (t : ∀ R, G.Production R → ℝ) (R : V)

/-- The average of `g` under the normalized law of `t` is the `t`-weighted mean
of `g`. -/
lemma pricedAvg_rowNormalizedLaw (g : G.Production R → ℝ) :
    G.pricedAvg (G.rowNormalizedLaw t) R g
      = (∑ p : G.Production R, t R p * g p) / ∑ p : G.Production R, t R p := by
  rw [pricedAvg, Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => by rw [rowNormalizedLaw]; ring

/-- A positive production function has positive total mass at a rule. -/
lemma sum_positiveRow_pos (ht : ∀ p : G.Production R, 0 < t R p) :
    0 < ∑ p : G.Production R, t R p := by
  have : Nonempty (G.Production R) := G.nonempty _
  exact Finset.sum_pos (fun p _ => ht p) Finset.univ_nonempty

/-- The normalized law of a positive production function is nonnegative. -/
lemma rowNormalizedLaw_nonneg (ht : ∀ p : G.Production R, 0 < t R p) (p : G.Production R) :
    0 ≤ G.rowNormalizedLaw t R p := by
  exact div_nonneg (ht p).le (G.sum_positiveRow_pos t R ht).le

/-- The normalized law of a positive production function sums to one at a rule. -/
lemma rowNormalizedLaw_normalized (ht : ∀ p : G.Production R, 0 < t R p) :
    ∑ p : G.Production R, G.rowNormalizedLaw t R p = 1 := by
  have hZ := G.sum_positiveRow_pos t R ht
  have hsplit : ∑ p : G.Production R, G.rowNormalizedLaw t R p
      = (∑ p : G.Production R, t R p) / ∑ p : G.Production R, t R p :=
    (Finset.sum_div _ _ _).symm
  rw [hsplit, div_self hZ.ne']

end TiltLaw

end Skeleton

end PricedGrammars
