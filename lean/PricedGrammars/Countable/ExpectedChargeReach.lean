/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.LawFamily
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.InliningResolventReach

/-!
# Finite expected charge and exactness, read at a rule that reaches every rule

At a strictly positive law an infinite expected charge passes up along the references: a rule that
refers to a rule of infinite expected charge has infinite expected charge. So where one rule, the
start, reaches every rule, "the expected charge is finite at every rule" is the one condition that
it is finite at the start. At a share profile the harmonic part of a solved charge passes the other
way: where it is zero at a rule it is zero at every rule reached from there, so exactness at every
rule is the one condition that the harmonic part is zero at the start.

## Main results

* `CountableSkeleton.expectedCharge_eq_top_of_refs` — an infinite expected charge passes up along a
  reference.
* `CountableSkeleton.hasFiniteExpectedCharge_iff_of_reach`,
  `CountableSkeleton.hasFiniteExpectedSize_iff_of_reach` — where the start reaches every rule,
  finite at every rule is finite at the start.
* `CountableSkeleton.isExactProfile_iff_of_reach` — on a productive skeleton under the positive rule
  floor, where the start reaches every rule, a share profile is exact exactly when its harmonic part
  at the start is zero.

## Modeling decisions

* **The law is strictly positive.** A reference that the law never uses passes nothing up.
* The start is any rule from which every rule is reached; no start rule is part of a skeleton.

## Scope

* Nothing is said where no rule reaches every rule: there the conditions at every rule are
  countably many separate ones.

## Tags

countable skeleton, expected charge, expected size, harmonic part, reachability
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **An infinite expected charge passes up along the references**, at a strictly positive law. -/
theorem expectedCharge_eq_top_of_refs (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {R S : V} (h : G.Refs R S) (hS : G.expectedCharge γ Q.rows S = ⊤) :
    G.expectedCharge γ Q.rows R = ⊤ := by
  have h1 : G.expectedCharge γ Q.rows R = G.chargePerNode γ Q.rows R +
      (G.meanMatrix Q.rows • G.expectedCharge γ Q.rows) R :=
    congrFun (NonnegKernel.potential_eq _ _) R
  rw [h1]
  refine ENNReal.add_eq_top.2 (Or.inr (top_unique ?_))
  rw [NonnegKernel.smul_apply]
  refine le_trans ?_ (ENNReal.le_tsum S)
  rw [hS, ENNReal.mul_top ((meanMatrix_ne_zero_iff_refs hQ R S).2 h)]

/-- **Finite expected charge at every rule is finite expected charge at the start**, where the start
reaches every rule and the law is strictly positive. -/
theorem hasFiniteExpectedCharge_iff_of_reach (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {S : V} (hS : ∀ R, G.Reach S R) :
    G.HasFiniteExpectedCharge γ Q.rows ↔ G.expectedCharge γ Q.rows S ≠ ⊤ := by
  refine ⟨fun h ↦ h S, fun h R hR ↦ h ?_⟩
  have hSR := hS R
  clear h hS
  induction hSR using Relation.ReflTransGen.head_induction_on with
  | refl => exact hR
  | head h1 _ ih => exact expectedCharge_eq_top_of_refs γ hQ h1 ih

/-- **Finite expected size at every rule is finite expected size at the start**, where the start
reaches every rule and the law is strictly positive. -/
theorem hasFiniteExpectedSize_iff_of_reach {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {S : V}
    (hS : ∀ R, G.Reach S R) : G.HasFiniteExpectedSize Q.rows ↔ G.expectedSize Q.rows S ≠ ⊤ := by
  have h := hasFiniteExpectedCharge_iff_of_reach G.unitCharge hQ hS
  simp only [HasFiniteExpectedCharge, expectedCharge_unitCharge] at h
  exact h

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- **Exactness is one condition at the start**, where the start reaches every rule: on a productive
skeleton under the positive rule floor, a share profile is exact iff the harmonic part at its least
fixed point is zero at the start. -/
theorem isExactProfile_iff_of_reach (hG : G.Productive) (hm : G.IsShareProfile m)
    (hf : G.HasPositiveRuleFloor γ m) {S : V} (hS : ∀ R, G.Reach S R) :
    G.IsExactProfile γ m ↔ G.harmonicPart γ m (G.chargedLfp γ m) S = 0 :=
  ⟨fun h ↦ congrFun h S, fun h ↦ funext fun R ↦ harmonicPart_eq_zero_of_reach_of_eq_zero hm
    (isSolvedCharge_chargedLfp hG hm.isUnnormalizedShares hf) h (hS R)⟩

end CountableSkeleton

end PricedGrammars
