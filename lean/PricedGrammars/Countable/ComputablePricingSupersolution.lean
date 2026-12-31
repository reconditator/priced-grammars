/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.ComputablePricingAtOneRule
import PricedGrammars.Countable.SolvedChargeUniqueness
import PricedGrammars.Countable.TruncationBrackets

/-!
# A solved charge not computable at a rule, under the rule floor and a computable supersolution

On a computable presentation, at a charge and shares that are computable rows, read at one grammar
`G a` of the family under the positive rule floor there. The iterates of the charged operator
from a supersolution named by computable fraction codes decrease to a fixed point, and the
infimum of the iterates from any vector so named is upper semicomputable at every rule. Where the
limit from the supersolution is finite at every rule it is a solved charge, and then a solved
charge whose value at a rule is not computable is not the only solved charge.
The supersolution may be infinite at some rules (infinity everywhere gives the greatest fixed
point); a supersolution finite at every rule always qualifies.

Read the other way: a solved charge that is the only one and whose value at a rule is not
computable admits no supersolution named by computable fraction codes and finite at every rule,
and from every supersolution named by computable fraction codes the iterates stay infinite at
some rule in the limit.

## Main results

* `ComputablePresentation.isUpperSemicomputable_iInf_iterate_apply`: the limit of the iterates
  from a vector named by computable fraction codes is upper semicomputable at every rule; no floor
  and no inequality on the vector are assumed.
* `ComputablePresentation.exists_isSolvedCharge_ne_of_isSupersolution`: under the positive rule
  floor at `G a`, given a supersolution named by computable fraction codes whose
  iterates have a limit finite at every rule, a solved charge whose value at `R` is not computable
  has a second solved charge that differs from it at `R`.
* `ComputablePresentation.exists_isSolvedCharge_ne_of_isSupersolution_of_ne_top`: the same for
  a supersolution named by computable fraction codes and finite at every rule.
* `ComputablePresentation.exists_iInf_iterate_eq_top_of_existsUnique_of_not_isComputable`: under
  the positive rule floor at `G a`, if the solved charge is unique and its value at `R` is not
  computable, the limit of the iterates from every supersolution named by computable fraction
  codes is infinite at some rule.
* `ComputablePresentation.exists_eq_top_of_isSupersolution_of_existsUnique_of_not_isComputable`:
  under the same hypotheses, every supersolution named by computable fraction codes is infinite
  at some rule.

## Modeling decisions

* The presentation, the charge, the shares and the reading of "a computable point" are those of
  `ComputablePresentation.exists_isSolvedCharge_ne_of_not_isComputable_of_gfp_ne_top`. A vector
  is named by computable fraction codes when it is `ENNReal.ofFracCode ∘ c` for a computable
  `c : V → FracCode`; a fraction code names a nonnegative rational or `∞`, so a vector equal to
  `∞` outside a finite set and rational on it is one, and so is the constant `∞`.
* A supersolution is `CountableSkeleton.IsSupersolution`: `Φ_m(z) ≤ z`. The iterates from it
  decrease and their limit is a fixed point lying above the least fixed point
  (`CountableSkeleton.chargedPhiAtShares_iInf_iterate_of_isSupersolution`,
  `CountableSkeleton.chargedLfp_le_iterate_of_isSupersolution`).
* The supersolution is read at the one grammar `G a`; its codes do not depend on the parameter.
* The second solved charge is the least fixed point or the limit of the iterates from the
  supersolution: they agree at `R` only at a computable value.

## Scope

* The supersolution is a hypothesis. Whether a unique solved charge always admits one named by
  computable fraction codes whose iterates stay finite in the limit is not settled here, and with
  it the conclusion under the positive rule floor alone is not settled. No witness with a unique
  solved charge whose value at a rule is not computable is given here.
* The test is one-sided: nothing is stated here about the uniqueness of a solved charge with
  computable values.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-- **The infimum of the iterates from a computable vector is upper semicomputable**: at one grammar
`G a` and one rule `R`, at a charge and shares that are computable rows of a computable
presentation, from a vector named by computable fraction codes, the infimum of the iterates of the
charged operator at `R` is upper semicomputable. -/
theorem isUpperSemicomputable_iInf_iterate_apply (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    {z : V → ℝ≥0∞} {cz : V → FracCode} (hcz : Computable cz)
    (hz : ∀ S, z S = ENNReal.ofFracCode (cz S)) (R : V) :
    ENNReal.IsUpperSemicomputable fun _ : Unit ↦
      (⨅ n, ((G a).chargedPhiAtShares (γ a) (m a))^[n] z) R := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_iterate hγ hm (x₀ := fun _ ↦ z)
    (c₀ := fun _ ↦ cz) (hcz.comp Computable.snd).to₂ fun _ S ↦ hz S
  refine ⟨fun _ n ↦ c a (n, R),
    hc.comp (Computable.const a) (Computable.snd.pair (Computable.const R)), fun _ ↦ ?_⟩
  rw [iInf_apply]
  exact iInf_congr fun n ↦ (hval a n R).symm

/-- **A solved charge not computable at a rule is not the only one, given a computable supersolution
with a finite limit**: at a charge and shares that are computable rows of a computable presentation,
under the positive rule floor at `G a`, if the iterates of the charged operator from a supersolution
named by computable fraction codes have a limit finite at every rule, a solved charge whose value at
`R` is not computable has a second solved charge differing from it at `R`. -/
theorem exists_isSolvedCharge_ne_of_isSupersolution
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a))
    {z : V → ℝ≥0∞} {cz : V → FracCode} (hcz : Computable cz)
    (hz : ∀ S, z S = ENNReal.ofFracCode (cz S)) (hsup : (G a).IsSupersolution (γ a) (m a) z)
    (hfin : ∀ S, (⨅ n, ((G a).chargedPhiAtShares (γ a) (m a))^[n] z) S ≠ ⊤)
    {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R := by
  have hlfp := isSolvedCharge_chargedLfp_of_isSolvedCharge hRF hx
  have hle : (G a).chargedLfp (γ a) (m a) ≤
      ⨅ n, ((G a).chargedPhiAtShares (γ a) (m a))^[n] z :=
    le_iInf (chargedLfp_le_iterate_of_isSupersolution hsup)
  have hlim : (G a).IsSolvedCharge (γ a) (m a)
      (⨅ n, ((G a).chargedPhiAtShares (γ a) (m a))^[n] z) :=
    ⟨fun S ↦ (hlfp.pos S).trans_le (hle S), hfin,
      chargedPhiAtShares_iInf_iterate_of_isSupersolution hsup⟩
  by_contra hne
  push Not at hne
  have hl := hne _ hlfp
  have hg := hne _ hlim
  refine hR ⟨hl ▸ P.isLowerSemicomputable_chargedLfp_apply hγ hm a hRF R, ?_⟩
  rw [← hg]
  exact P.isUpperSemicomputable_iInf_iterate_apply hγ hm a hcz hz R

/-- **A solved charge not computable at a rule is not the only one, given a computable finite
supersolution**: at a charge and shares that are computable rows of a computable presentation, under
the positive rule floor at `G a`, if a supersolution named by computable fraction codes is finite at
every rule, a solved charge whose value at `R` is not computable has a second solved charge
differing from it at `R`. -/
theorem exists_isSolvedCharge_ne_of_isSupersolution_of_ne_top
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a))
    {z : V → ℝ≥0∞} {cz : V → FracCode} (hcz : Computable cz)
    (hz : ∀ S, z S = ENNReal.ofFracCode (cz S)) (hsup : (G a).IsSupersolution (γ a) (m a) z)
    (hzfin : ∀ S, z S ≠ ⊤) {x : V → ℝ≥0∞} (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R) :
    ∃ y, (G a).IsSolvedCharge (γ a) (m a) y ∧ y R ≠ x R :=
  P.exists_isSolvedCharge_ne_of_isSupersolution hγ hm a hRF hcz hz hsup
    (fun S ↦ ne_top_of_le_ne_top (hzfin S)
      (by rw [iInf_apply]; exact iInf_le (fun n ↦ _) 0)) hx R hR

/-- **A unique solved charge not computable at a rule leaves every computable supersolution's limit
infinite somewhere**: at a charge and shares that are computable rows of a computable presentation,
under the positive rule floor at `G a`, if the solved charge of `G a` is unique and its value at `R`
is not computable, the limit of the iterates from any supersolution named by computable fraction
codes is infinite at some rule. -/
theorem exists_iInf_iterate_eq_top_of_existsUnique_of_not_isComputable
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R)
    (hu : ∃! y, (G a).IsSolvedCharge (γ a) (m a) y)
    {z : V → ℝ≥0∞} {cz : V → FracCode} (hcz : Computable cz)
    (hz : ∀ S, z S = ENNReal.ofFracCode (cz S)) (hsup : (G a).IsSupersolution (γ a) (m a) z) :
    ∃ S, (⨅ n, ((G a).chargedPhiAtShares (γ a) (m a))^[n] z) S = ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyR⟩ := P.exists_isSolvedCharge_ne_of_isSupersolution
    hγ hm a hRF hcz hz hsup h hx R hR
  exact hyR (congrFun (hu.unique hy hx) R)

/-- **A unique solved charge not computable at a rule has no computable finite supersolution**: at a
charge and shares that are computable rows of a computable presentation, under the positive rule
floor at `G a`, if the solved charge of `G a` is unique and its value at `R` is not computable,
every supersolution named by computable fraction codes is infinite at some rule. -/
theorem exists_eq_top_of_isSupersolution_of_existsUnique_of_not_isComputable
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) (a : α)
    (hRF : (G a).HasPositiveRuleFloor (γ a) (m a)) {x : V → ℝ≥0∞}
    (hx : (G a).IsSolvedCharge (γ a) (m a) x) (R : V)
    (hR : ¬ ENNReal.IsComputable fun _ : Unit ↦ x R)
    (hu : ∃! y, (G a).IsSolvedCharge (γ a) (m a) y)
    {z : V → ℝ≥0∞} {cz : V → FracCode} (hcz : Computable cz)
    (hz : ∀ S, z S = ENNReal.ofFracCode (cz S)) (hsup : (G a).IsSupersolution (γ a) (m a) z) :
    ∃ S, z S = ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hyR⟩ :=
    P.exists_isSolvedCharge_ne_of_isSupersolution_of_ne_top
      hγ hm a hRF hcz hz hsup h hx R hR
  exact hyR (congrFun (hu.unique hy hx) R)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
