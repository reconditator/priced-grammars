/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Countable.BracketTestUniqueness
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ConductanceSeriesDivergence
import PricedGrammars.Countable.GreatestFixedPoint

/-!
# On a computable presentation the rule floor and the bracket test make the solved charge computable

On a productive countable skeleton, at unnormalised shares under the positive rule floor, the
least and the greatest fixed points of the charged operator are both solved charges. The bracket
test — `Φ^k(∞)(R) ≤ c·Φ^k(0)(R)` outside a finite set of rules, for some `k` and some finite `c` —
leaves at most one solved charge, so the two fixed points agree. On a computable presentation the
iterates from `0` then approach the solved charge from below and the iterates from `∞` from
above, and the solved charge is computable.

## Main results

* `PricedGrammars.CountableSkeleton.gfp_eq_chargedLfp_of_eventually_iterate_top_le_mul` — on a
  productive skeleton, at unnormalised shares, under the positive rule floor and the bracket, the
  greatest fixed point is the least.
* `ComputablePresentation.isComputable_chargedLfp_of_eventually_iterate_top_le_mul` — on a
  computable presentation with computable charge and share rows, every skeleton productive, at
  unnormalised shares, under the positive rule floor, the bracket holding in every skeleton (with
  its own `k` and `c`): the solved charge is computable, uniformly in the parameter and the rule.
  No charge floor and no share-scale bound is asked.

## Modeling decisions

* The bracket is the hypothesis of
  `PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_eventually_iterate_top_le_mul`, read
  along the cofinite filter of rules; in the family form the number of iterations `k` and the
  constant `c` may depend on the parameter, and no machine is asked to find them.
* The positive charge that the bracket test asks follows from the positive rule floor at
  unnormalised shares
  (`CountableSkeleton.IsUnnormalizedShares.isPositiveCharge_of_hasPositiveRuleFloor`).
* The hypotheses besides the bracket are those of
  `ComputablePresentation.isComputable_chargedLfp_of_conductanceSeries_eq_top`,
  the same statement under a divergent conductance series.

## Scope

* Productive skeletons only: the least fixed point is asked to be a solved charge through
  `PricedGrammars.CountableSkeleton.isSolvedCharge_chargedLfp`. Without productivity the
  agreement of the fixed points is not stated here.
* Rules with infinitely many productions are outside a computable presentation and are not
  treated here.
* The bracket and the divergent conductance series are separate tests; neither is derived here
  from the other.

## Tags

solved charge, bracket, greatest fixed point, computable presentation, computable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Under the bracket the greatest fixed point is the least**: on a productive skeleton, at
unnormalised shares under the positive rule floor, if `Φ^k(∞)(R) ≤ c·Φ^k(0)(R)` outside a finite
set of rules for some `k` and some finite `c`, the two fixed points of the charged operator agree;
both are solved charges, and the bracket leaves at most one. -/
theorem gfp_eq_chargedLfp_of_eventually_iterate_top_le_mul (hP : G.Productive)
    (hm : G.IsUnnormalizedShares m) (hRF : G.HasPositiveRuleFloor γ m) {k : ℕ} {c : ℝ≥0∞}
    (hc : c ≠ ⊤)
    (h : ∀ᶠ R in cofinite, (⇑(G.chargedPhiAtShares γ m))^[k] ⊤ R ≤
      c * (⇑(G.chargedPhiAtShares γ m))^[k] 0 R) :
    OrderHom.gfp (G.chargedPhiAtShares γ m) = G.chargedLfp γ m :=
  (isSolvedCharge_gfp hP hm hRF).eq_of_eventually_iterate_top_le_mul
    (IsUnnormalizedShares.isPositiveCharge_of_hasPositiveRuleFloor hm hRF) hm
    (isSolvedCharge_chargedLfp hP hm hRF) hc h

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **Computable under the bracket test.** On a computable presentation with computable charge
and share rows, every skeleton productive, at unnormalised shares under the positive rule floor:
if in every skeleton `Φ^k(∞)(R) ≤ c·Φ^k(0)(R)` outside a finite set of rules for some `k` and some
finite `c`, the solved charge is computable, uniformly in the parameter and the rule. -/
theorem isComputable_chargedLfp_of_eventually_iterate_top_le_mul (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hmc : P.IsComputableRow m)
    (hP : ∀ a, (G a).Productive) (hm : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a))
    (h : ∀ a, ∃ k : ℕ, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ᶠ R in cofinite, (⇑((G a).chargedPhiAtShares (γ a) (m a)))^[k] ⊤ R ≤
        c * (⇑((G a).chargedPhiAtShares (γ a) (m a)))^[k] 0 R) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 :=
  P.isComputable_chargedLfp_of_gfp_eq hγ hmc hRF fun a ↦ by
    obtain ⟨k, c, hc, hb⟩ := h a
    exact gfp_eq_chargedLfp_of_eventually_iterate_top_le_mul (hP a) (hm a) (hRF a) hc hb

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
