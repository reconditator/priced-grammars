/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.OpenBlockZeroOne

/-!
# Strong and non-strong local survival at one mean matrix and one charge per node

The core rule `C → ⟨C⟩⟨C⟩ | ⟨C⟩⟨R_1⟩ | c` with the climb
`R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨C⟩⟨C⟩ | ⟨C⟩ | a`, under the two laws of
`PricedGrammars.Witness.CountableTwoFatesCoreClimbWitness` (`finishingRowLaw`, `survivingRowLaw`):
one mean matrix and one charge per node at every rule-constant charge, both in cell 7, the first
without an open block at `{C}`, the second with one. Read through the open-block bit
(`CountableSkeleton.isCell7s_iff_not_hasOpenBlock`), the first law is in cell 7s and the second in
cell 7n: strong local survival is not a function of the mean matrix and the charge per node.

## Main results

* `CountableSkeleton.TwoFatesCoreClimbWitness.productive_coreClimb` — every rule has a terminal
  production, so the skeleton is productive.
* `CountableSkeleton.TwoFatesCoreClimbWitness.isCell7s_finishingRowLaw`,
  `CountableSkeleton.TwoFatesCoreClimbWitness.isCell7n_survivingRowLaw` — the first law is in
  cell 7s, the second in cell 7n.
* `CountableSkeleton.TwoFatesCoreClimbWitness.oneMeanMatrix_oneChargePerNode_isCell7s_isCell7n` —
  one mean matrix, one charge per node at every rule-constant charge, cell 7s and cell 7n.

## Modeling decisions

* The cells are those of `PricedGrammars.Countable.LawClasses`; the charge per node is
  `CountableSkeleton.chargePerNode` at a rule-constant charge.

## Scope

A witness at two laws on one skeleton. Numerical values (finishing probabilities, the mass of the
open block) are not proved here.

## Tags

witness, countable skeleton, strong local survival, open block, cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoFatesCoreClimbWitness

/-- Every rule of the core climb has a terminal production: the skeleton is productive. -/
theorem productive_coreClimb : coreClimb.Productive := by
  intro R
  by_contra h
  match R, h with
  | 0, h =>
    obtain ⟨S, hS, -⟩ := exists_not_isProductive_of_not_isProductive h (2 : Fin 3)
    exact hS (by simp)
  | k + 1, h =>
    obtain ⟨S, hS, -⟩ := exists_not_isProductive_of_not_isProductive h (4 : Fin 5)
    exact hS (by simp)

/-- **The first law is in cell 7s** on the core climb. -/
theorem isCell7s_finishingRowLaw : coreClimb.IsCell7s finishingRowLaw.rows :=
  (isCell7s_iff_not_hasOpenBlock isIrreducible_meanMatrix
    (fun R => oneMeanMatrix_oneChargePerNode_openBlock.1.extinctionVector_pos (productive_coreClimb
        R))
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩ (isCell7 _ rfl)).2
    not_hasOpenBlock_finishingRowLaw

/-- **The second law is in cell 7n** on the core climb. -/
theorem isCell7n_survivingRowLaw : coreClimb.IsCell7n survivingRowLaw.rows :=
  (isCell7n_iff_hasOpenBlock (meanMatrix_survivingRowLaw_eq ▸ isIrreducible_meanMatrix)
    (fun R => oneMeanMatrix_oneChargePerNode_openBlock.2.1.extinctionVector_pos
        (productive_coreClimb R))
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩
    (isCell7 _ meanMatrix_survivingRowLaw_eq)).2 hasOpenBlock_survivingRowLaw

/-- **Strong local survival is not read by the mean matrix and the charge per node**: the two laws
share the mean matrix and the charge per node at every rule-constant charge; the first is in cell
7s, the second in cell 7n. Here the grammar is the core climb, the first law is `finishingRowLaw`
and the second is `survivingRowLaw`. -/
theorem oneMeanMatrix_oneChargePerNode_isCell7s_isCell7n :
    coreClimb.meanMatrix finishingRowLaw.rows = coreClimb.meanMatrix survivingRowLaw.rows ∧
      (∀ γ : ∀ R, coreClimb.Production R → ℝ≥0,
        (∀ R (p q : coreClimb.Production R), γ R p = γ R q) →
          coreClimb.chargePerNode γ finishingRowLaw.rows =
            coreClimb.chargePerNode γ survivingRowLaw.rows) ∧
      coreClimb.IsCell7s finishingRowLaw.rows ∧ coreClimb.IsCell7n survivingRowLaw.rows :=
  ⟨meanMatrix_survivingRowLaw_eq.symm, fun _ hγ => chargePerNode_finishingRowLaw_eq hγ,
    isCell7s_finishingRowLaw, isCell7n_survivingRowLaw⟩

end TwoFatesCoreClimbWitness

end CountableSkeleton

end PricedGrammars
