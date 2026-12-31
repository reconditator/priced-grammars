/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Computable pricing read at one grammar and one rule

On a computable presentation, at a charge and shares that are computable rows, the least fixed point
of the charged operator is approached from below by its iterates from zero and the greatest from
above by its iterates from infinity. Read at ONE grammar of the family and ONE rule, this needs the
positive rule floor at that grammar only, and it gives: where the greatest and the least fixed point
agree at the rule, the value there is a computable point of `[0, ∞]`. Its contrapositive is a test
for uniqueness: on a productive grammar at unnormalised shares, a solved charge whose value at one
rule is not computable is not the only solved charge, and another one differs from it at that very
rule.

## Main results

* `ComputablePresentation.isLowerSemicomputable_chargedLfp_apply`: under the positive rule floor
  at the grammar `G a`, the value of its least fixed point at a rule `R` is lower semicomputable.
* `ComputablePresentation.isUpperSemicomputable_gfp_apply`: the value of the greatest fixed point
  of `G a` at `R` is upper semicomputable; no floor is assumed.
* `ComputablePresentation.isComputable_chargedLfp_apply_of_gfp_eq`: under the positive rule floor
  at `G a`, where the greatest and the least fixed point agree at `R`, the value is computable.
* `ComputablePresentation.exists_isSolvedCharge_ne_of_not_isComputable`: on a productive
  grammar `G a` of the family, at unnormalised shares, under the positive rule floor at `G a`, a
  solved charge whose value at `R` is not computable is not the only one: another solved charge
  takes a different value at `R`.
* `ComputablePresentation.not_existsUnique_isSolvedCharge_of_not_isComputable`: the same as
  "the solved charge is not unique".

## Modeling decisions

* A single point `v` of `[0, ∞]` is computable (lower, upper semicomputable) when the one-point
  family `fun _ : Unit ↦ v` is `ENNReal.IsComputable` (`IsLowerSemicomputable`,
  `IsUpperSemicomputable`); this is the reading of "a computable real" used across the library's
  witnesses, with `∞` admitted as a value.
* The presentation, the charge and the shares are those of
  `ComputablePresentation.isComputable_chargedLfp_of_gfp_eq`; the hypotheses on the grammar are
  read at the one parameter `a` only, where that theorem assumes the floor at every parameter
  and the agreement of the fixed points at every parameter and every rule. Its conclusion at
  `(a, R)` is the special case of `isComputable_chargedLfp_apply_of_gfp_eq`.
* The second solved charge is the least fixed point when the given solved charge differs from it
  at `R`, and the greatest fixed point otherwise.

## Scope

* The uniqueness test assumes a productive grammar and unnormalised shares besides the positive
  rule floor: they make the greatest fixed point a solved charge
  (`CountableSkeleton.isSolvedCharge_gfp`). Whether the conclusion holds under the floor alone is
  not settled here.
* The test is one-sided: nothing is stated here about uniqueness where it does not apply.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **The least fixed point at one grammar and one rule is lower semicomputable**, at a charge and
shares that are computable rows of a computable presentation, under the positive rule floor at that
grammar alone: its iterates from zero are computable fractions. -/
theorem isLowerSemicomputable_chargedLfp_apply (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) (R : V) :
    ENNReal.IsLowerSemicomputable fun _ : Unit ↦ (G a).chargedLfp (γ a) (m a) R := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_iterate_zero hγ hm
  refine ⟨fun _ n ↦ c a (n, R),
    hc.comp (Computable.const a) (Computable.snd.pair (Computable.const R)), fun _ ↦ ?_⟩
  rw [chargedLfp_eq_iSup_iterate hRF, iSup_apply]
  exact iSup_congr fun n ↦ (hval a n R).symm

/-- **The greatest fixed point at one grammar and one rule is upper semicomputable**, at a charge
and shares that are computable rows of a computable presentation. -/
theorem isUpperSemicomputable_gfp_apply (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (R : V) :
    ENNReal.IsUpperSemicomputable fun _ : Unit ↦
      OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) R := by
  have h := (P.isUpperSemicomputable_gfp hγ hm).comp
    (f := fun _ : Unit ↦ (a, R)) (Computable.const (a, R))
  exact h

/-- **Where the greatest fixed point is the least at one rule, the value there is computable**, at a
charge and shares that are computable rows of a computable presentation, under the positive rule
floor at that grammar alone. -/
theorem isComputable_chargedLfp_apply_of_gfp_eq (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) (R : V)
    (h : OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) R = (G a).chargedLfp (γ a) (m a) R) :
    ENNReal.IsComputable fun _ : Unit ↦ (G a).chargedLfp (γ a) (m a) R :=
  ⟨P.isLowerSemicomputable_chargedLfp_apply hγ hm a hRF R,
    h ▸ P.isUpperSemicomputable_gfp_apply hγ hm a R⟩

/-- **A solved charge that is not computable at one rule is not the only one**: on a productive
grammar of a computable presentation, at a charge and unnormalised shares that are computable
rows, under the positive rule floor, if a solved charge takes at the rule `R` a value that is not
a computable point of `[0, ∞]`, then another solved charge takes a different value at `R`. By the
least and the greatest fixed point, which agree at `R` only at a computable value. -/
theorem exists_isSolvedCharge_ne_of_not_isComputable (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hG : (G a).Productive) (hm' : (G a).IsUnnormalizedShares (m a))
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R := by
  by_cases hl : (G a).chargedLfp (γ a) (m a) R = x R
  · refine ⟨_, isSolvedCharge_gfp hG hm' hRF, fun hg ↦ hR ?_⟩
    rw [← hl] at hR ⊢
    exact P.isComputable_chargedLfp_apply_of_gfp_eq hγ hm a hRF R (hg.trans hl.symm)
  · exact ⟨_, isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hx, hl⟩

/-- **A solved charge that is not computable at one rule makes the solved charge not unique**, on a
productive grammar of a computable presentation, at a charge and unnormalised shares that are
computable rows, under the positive rule floor. -/
theorem not_existsUnique_isSolvedCharge_of_not_isComputable (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hG : (G a).Productive) (hm' : (G a).IsUnnormalizedShares (m a))
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ¬ ∃! y, (G a).IsSolvedCharge (γ a) (m a) y := by
  obtain ⟨y, hy, hyx⟩ := P.exists_isSolvedCharge_ne_of_not_isComputable hγ hm a hG hm' hRF hx R hR
  exact fun ⟨z, _, hz⟩ ↦ hyx (congrFun ((hz y hy).trans (hz x hx).symm) R)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
