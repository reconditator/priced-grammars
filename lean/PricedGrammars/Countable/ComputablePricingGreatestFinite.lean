/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Countable.RuleTruncation
import PricedGrammars.Countable.RuleTruncationCertificates

/-!
# A solved charge not computable at a rule, where the greatest fixed point is finite

On a computable presentation, at a charge and shares that are computable rows, read at one grammar
`G a` of the family under the positive rule floor there: a solved charge whose value at a rule is
not a computable point of `[0, ∞]` is not the only solved charge as soon as the greatest fixed
point of the charged operator is finite at every rule. No productive grammar and no positivity or
finiteness of the shares is asked. Read the other way: if a solved charge is the only one and its
value at a rule is not computable, the greatest fixed point is infinite at some rule.

## Main results

* `ComputablePresentation.exists_isSolvedCharge_ne_of_not_isComputable_of_gfp_ne_top`: under the
  positive rule floor at `G a` and the greatest fixed point of `G a` finite at every rule, a
  solved charge whose value at `R` is not computable has a second solved charge that differs from
  it at `R`.
* `ComputablePresentation.exists_gfp_eq_top_of_existsUnique_of_not_isComputable`: under the
  positive rule floor at `G a`, if the solved charge is unique and its value at `R` is not
  computable, the greatest fixed point of `G a` is infinite at some rule.

## Modeling decisions

* The presentation, the charge, the shares and the reading of "a computable point" are those of
  `ComputablePresentation.exists_isSolvedCharge_ne_of_not_isComputable`; that theorem's
  hypotheses "productive" and "unnormalised shares" are used there only to make the greatest
  fixed point a solved charge, and they make it finite at every rule
  (`CountableSkeleton.isSolvedCharge_gfp`), so it is the case of the first result here.
* Under the positive rule floor, a solved charge makes the least fixed point one
  (`CountableSkeleton.isSolvedCharge_chargedLfp_of_isSolvedCharge`); the greatest fixed point lies
  above every solved charge and is a solved charge exactly when it is finite at every rule.
* The first result is the case, at the indexing of the rules by their encoding, of
  `ComputablePresentation.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top`
  (module `PricedGrammars.Countable.RuleTruncationCertificates`): the limit of the rule
  truncations lies below the greatest fixed point
  (`CountableSkeleton.iInf_lfp_layerPhiAtShares_top_le_gfp`), so it is finite wherever the
  greatest fixed point is.

## Scope

* Under the positive rule floor alone the conclusion is not settled: the greatest fixed point may be
  infinite at some rule while a solved charge exists (one rule with one loop at share scale `2`,
  `CountableSkeleton.FixedPointUniquenessWitness.loop_shareScale_needed`). No witness with a unique
  solved charge whose value at a rule is not computable is given here.
* The test is one-sided: uniqueness is not concluded from computable values of a solved charge.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **A solved charge not computable at a rule is not the only one, when the greatest fixed point is
finite**: at a charge and shares that are computable rows of a computable presentation, under the
positive rule floor at the grammar `G a` and the greatest fixed point of `G a` finite at every rule,
a solved charge whose value at `R` is not computable has a second solved charge differing from it at
`R`. -/
theorem exists_isSolvedCharge_ne_of_not_isComputable_of_gfp_ne_top
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a))
    (hgfp : ∀ S, OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) S ≠ ⊤)
    {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R :=
  P.exists_isSolvedCharge_ne_of_iInf_lfp_layerPhiAtShares_top_ne_top hγ hm a hRF
    (e := Encodable.encode)
    (fun N ↦ ((Set.finite_le_nat N).preimage Encodable.encode_injective.injOn).subset
      fun _ h ↦ h)
    (fun S ↦ ne_top_of_le_ne_top (hgfp S)
      (iInf_lfp_layerPhiAtShares_top_le_gfp (γ a) (m a) Encodable.encode S))
    hx R hR

/-- **A unique solved charge not computable at a rule forces an infinite greatest fixed point**: at
a charge and shares that are computable rows of a computable presentation, under the positive rule
floor at `G a`, if the solved charge of `G a` is unique and its value at `R` is not computable, the
greatest fixed point of `G a` is infinite at some rule. -/
theorem exists_gfp_eq_top_of_existsUnique_of_not_isComputable (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R)
    (hu : ∃! y, (G a).IsSolvedCharge (γ a) (m a) y) :
    ∃ S, OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) S = ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyR⟩ :=
    P.exists_isSolvedCharge_ne_of_not_isComputable_of_gfp_ne_top hγ hm a hRF h hx R hR
  exact hyR (congrFun (hu.unique hy hx) R)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
