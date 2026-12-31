/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.Derivations

/-!
# The rule that only doubles: the charge-tilted reading needs a rule that can finish

The one-rule skeleton `S → ⟨S⟩⟨S⟩` with no other production, at its only law (the doubling
production with probability one). The skeleton is not productive: no derivation from `S` is finite.
So the charge transform `L_x(S) = 𝔼[x^Γ; the derivation is finite]` is `0` at every `x` and every
charge, the finishing probability `q(S)` is `0`, and the charge-tilted rows
`Q(p|S) x^{γ(p)} Π L_x^{c_p} / L_x(S)` and the conditioned rows `Q(p|S) Π q^{c_p} / q(S)` are
`0/0 = 0`: their row sums are `0`, so neither is a law. The positivity of the charge transform, the
charge tilt as a law, and the conditioned law all fail here, where no rule can finish.

## Main definitions

* `CountableSkeleton.DoublingOnlyWitness.doublingOnly` — the skeleton, one rule, one production.
* `CountableSkeleton.DoublingOnlyWitness.doublingLaw` — its only law.

## Main results

* `CountableSkeleton.DoublingOnlyWitness.not_productive` — the skeleton is not productive;
  `CountableSkeleton.DoublingOnlyWitness.isEmpty_derivation` — it has no derivation.
* `CountableSkeleton.DoublingOnlyWitness.chargeTransform_eq_zero` — `L_x = 0` at every charge and
  every `x`, for every row function.
* `CountableSkeleton.DoublingOnlyWitness.extinctionVector_eq_zero` — `q = 0`.
* `CountableSkeleton.DoublingOnlyWitness.tsum_chargeTiltRows_eq_zero`,
  `CountableSkeleton.DoublingOnlyWitness.tsum_extinctionDualRows_eq_zero` — the charge-tilted
  rows and the conditioned rows sum to zero: neither is a law.

## Modeling decisions

* The production type is `Unit`; the law is `PMF.pure ()`.
* "Not a law" is read as a row sum different from one.

## Scope

* A witness: one non-productive skeleton. It is not an admissible grammar; it shows which
  readings use a rule that can finish.

## Tags

witness, countable skeleton, productive, charge tilt, conditioned law, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoublingOnlyWitness

/-- **The rule that only doubles**: one rule `S`, one production `S → ⟨S⟩⟨S⟩`. -/
abbrev doublingOnly : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := Finsupp.single () 2

/-- **The only law** on the doubling skeleton: the doubling production with probability one. -/
def doublingLaw : doublingOnly.ProperLaw where
  productionLaw _ := PMF.pure ()

theorem doublingLaw_rows (R : Unit) (p : Unit) : doublingLaw.rows R p = 1 := by
  simp [doublingLaw, ProperLaw.rows]

/-- **The skeleton `S → ⟨S⟩⟨S⟩` is not productive**: every production references `S`. -/
theorem not_isProductive (R : Unit) : ¬ doublingOnly.IsProductive R := by
  intro h
  induction h with
  | step p _ ih => exact ih () (by simp)

/-- **The skeleton `S → ⟨S⟩⟨S⟩` is not productive.** -/
theorem not_productive : ¬ doublingOnly.Productive := fun h => not_isProductive () (h ())

/-- **There is no derivation**: no derivation from `S` in `S → ⟨S⟩⟨S⟩` is finite. -/
theorem isEmpty_derivation (R : Unit) : IsEmpty (doublingOnly.Derivation R) :=
  ⟨fun τ => not_isProductive R (isProductive_of_derivation _ τ)⟩

/-- **The charge transform is zero**: `L_x(S) = 0` for every row function, charge and `x` on
`S → ⟨S⟩⟨S⟩`. -/
theorem chargeTransform_eq_zero (γ : ∀ R, doublingOnly.Production R → ℝ≥0)
    (Q : ∀ R, doublingOnly.Production R → ℝ≥0∞) (x : ℝ≥0∞) (R : Unit) :
    doublingOnly.chargeTransform γ Q x R = 0 := by
  have := isEmpty_derivation R
  simp [chargeTransform]

/-- **The finishing probability is zero** on `S → ⟨S⟩⟨S⟩` at its only law. -/
theorem extinctionVector_eq_zero : doublingOnly.extinctionVector doublingLaw.rows = 0 :=
  le_antisymm (extinctionVector_le_of_generatingMap_le fun R => by
    rw [generatingMap_apply, tsum_fintype]
    simp) bot_le

/-- **The charge-tilted rows sum to zero**: at every charge and every `x` they are not a law. Here
the grammar is `S → ⟨S⟩⟨S⟩` at its only law. -/
theorem tsum_chargeTiltRows_eq_zero (γ : ∀ R, doublingOnly.Production R → ℝ≥0) (x : ℝ≥0∞)
    (R : Unit) : ∑' p, doublingOnly.chargeTiltRows γ doublingLaw.rows x R p = 0 := by
  simp [chargeTiltRows, chargeTransform_eq_zero]

/-- **The conditioned rows sum to zero**: they are not a law. Here the grammar is `S → ⟨S⟩⟨S⟩` at
its only law. -/
theorem tsum_extinctionDualRows_eq_zero (R : Unit) :
    ∑' p, doublingOnly.extinctionDualRows doublingLaw.rows R p = 0 := by
  simp [extinctionDualRows, extinctionVector_eq_zero]

end DoublingOnlyWitness

end CountableSkeleton

end PricedGrammars

end
