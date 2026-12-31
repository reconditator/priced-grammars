/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteGrammarCodeShareScale

/-!
# One code for a finite grammar at its listed and its scaled shares

A countable skeleton with finitely many rules and finitely many productions at every rule, at a
charge and shares of positive rational values, embeds in the skeleton of ONE code under which the
charge is the code's, the shares are its listed shares and, where the shares have share scale at
most one at every rule, also its scaled shares.

## Main results

* `CountableSkeleton.FiniteGrammarCode.exists_ruleEmbedding_listedShares_and_shares` — one code
  `c` and one embedding `e` carry the charge to `charge c`, the shares to `listedShares c`, and,
  under `∀ R, G.shareScale m R ≤ 1`, the shares to `shares c`.

## Modeling decisions

* A code is `CountableSkeleton.FiniteGrammarCode`, an embedding
  `CountableSkeleton.RuleEmbedding`; "positive rational value" is `∃ q : ℚ, 0 < q ∧ …`.
* The code is the one given by
  `CountableSkeleton.FiniteGrammarCode.exists_ruleEmbedding_listedShares`; at an image rule its
  listed shares sum to the share scale of the given shares there, so at share scale at most one
  they are its scaled shares (`CountableSkeleton.FiniteGrammarCode.listedShares_eq_shares`).

## Scope

* The scaled shares are identified with the given ones only under share scale at most one at
  every rule; above it nothing about the scaled shares is stated here.

## Tags

finite grammar, code, embedding, listed shares, share scale
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteGrammarCode

/-- **One code carries the charge, the listed shares and, at share scale at most one, the scaled
shares.** Every countable skeleton on finitely many rules, with finitely many productions at every
rule, at a positive rational charge and positive rational shares, embeds in the skeleton of a code
whose charge and listed shares are the given ones at corresponding productions and whose scaled
shares are the given shares wherever the shares have share scale at most one at every rule. -/
theorem exists_ruleEmbedding_listedShares_and_shares {V : Type*} (G : CountableSkeleton V)
    [Finite V] [∀ R, Finite (G.Production R)] (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (hγ : ∀ R p, ∃ q : ℚ, 0 < q ∧ (γ R p : ℝ) = q)
    (hm : ∀ R p, ∃ q : ℚ, 0 < q ∧ m R p = ENNReal.ofReal q) :
    ∃ (c : FiniteGrammarCode) (e : G.RuleEmbedding (skeleton c)),
      (∀ R p, charge c (e.ruleEmb R) (e.productionEquiv R p) = γ R p) ∧
      (∀ R p, listedShares c (e.ruleEmb R) (e.productionEquiv R p) = m R p) ∧
      ((∀ R, G.shareScale m R ≤ 1) →
        ∀ R p, shares c (e.ruleEmb R) (e.productionEquiv R p) = m R p) := by
  obtain ⟨c, e, hc, hl⟩ := exists_ruleEmbedding_listedShares G γ m hγ hm
  refine ⟨c, e, hc, hl, fun hms R p ↦ ?_⟩
  have hsum : ((rows c (e.ruleEmb R)).map shareNumerator).sum ≤ 1 := by
    rw [← shareScale_listedShares, shareScale_apply,
      ← (e.productionEquiv R).tsum_eq]
    calc ∑' p, listedShares c (e.ruleEmb R) (e.productionEquiv R p) = ∑' p, m R p :=
          tsum_congr fun p ↦ hl R p
      _ ≤ 1 := hms R
  rw [← listedShares_eq_shares hsum]
  exact hl R p

end FiniteGrammarCode

end CountableSkeleton

end PricedGrammars
