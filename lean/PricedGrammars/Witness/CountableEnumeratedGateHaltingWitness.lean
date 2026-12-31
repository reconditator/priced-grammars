/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.Reduce
public import PricedGrammars.Countable.EnumeratedOfComputablePresentation
public import PricedGrammars.Witness.CountableUniquenessHaltingWitness
import PricedGrammars.Countable.EnumeratedProductivity
import PricedGrammars.Witness.CountableCodeChainHaltingReductionWitness

/-!
# Witness: on enumerated presentations, the gate and uniqueness are as hard as on computable ones

A computable presentation is an enumerated presentation with finite enumerations
(`CountableSkeleton.ComputablePresentation.toEnumeratedPresentation`), with the same productions
and the same computable rows. So the two halting families of the computable column are families
with an enumerated presentation, and their negative statements hold on the enumerated column.

* The code chains (`CountableSkeleton.HaltingChainWitness.codeChain`): productivity of one rule
  is recursively enumerable on every enumerated presentation
  (`CountableSkeleton.EnumeratedPresentation.rePred_isProductive`), and on the code chains it is
  not decidable, and every recursively enumerable predicate reduces to it by a computable map: it
  is as hard as the halting problem.
* The uniqueness chain charges on the pass/stop chain at equal shares `(1/2, 1/2)`
  (`CountableSkeleton.UniquenessHaltingWitness.uniquenessChainCharge`): the skeleton is productive,
  the charge is positive, its row and the shares are computable rows of an enumerated presentation,
  the shares are a share profile; no charge floor is assumed (where the pass production is charged
  `4^{-k}` from some rule on, the charges tend to zero). "The solved charge is unique" is not
  recursively enumerable, and neither is its negation.

## Main results

All in the witness namespace `PricedGrammars.CountableSkeleton.EnumeratedHaltingWitness`.

* `enumerated_codeChain_gate_halting` — the code chains have an enumerated presentation; the
  gate at one rule is recursively enumerable uniformly in the code and the rule, not decidable at
  any rule, and every recursively enumerable predicate many-one reduces to it.
* `enumerated_uniquenessChainCharge_existsUnique_not_rePred` — on one family over `Bool × Code`
  with an enumerated presentation and computable rows, uniqueness of the solved charge is neither
  recursively enumerable nor co-recursively enumerable.

## Modeling decisions

* The enumerated presentations are those of the computable presentations of the two families,
  through `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation`; their computable
  rows carry over by
  `CountableSkeleton.ComputablePresentation.IsComputableRow.toEnumeratedPresentation`.
* Productivity, decidability and uniqueness are properties of the skeletons, the charges and the
  shares; the presentation fixes which rows count as computable and gives the recursively
  enumerable side of the gate.

## Scope

* Under a charge floor and share scale at most one the solved charge is unique on every skeleton
  (`CountableSkeleton.eq_chargedLfp_of_hasChargeFloor`), whatever the presentation; the theorem of
  the second witness assumes no charge floor.
* Both families have finitely many productions at every rule; no witness here needs a rule with
  infinitely many productions.

## Tags

witness, enumerated presentation, productive rule, halting problem, uniqueness, solved charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedHaltingWitness

open HaltingChainWitness (codeChain)


open EqualShareChainWitness (halfShares)

open ComputablePresentationWitness (codeChainComputablePresentation passStopComputablePresentation)

open UniquenessHaltingWitness (uniquenessChainCharge)

/-- **On an enumerated presentation the gate at one rule is as hard as the halting problem**: the
code chains have an enumerated presentation; the pairs of a code and a productive rule are
recursively enumerable; at no rule is productivity decidable in the code; and every recursively
enumerable predicate many-one reduces to productivity at any rule. -/
theorem enumerated_codeChain_gate_halting (n : ℕ) :
    Nonempty (EnumeratedPresentation fun c : Code ↦ codeChain c n) ∧
      REPred (fun q : Code × ℕ ↦ (codeChain q.1 n).IsProductive q.2) ∧
      ∀ k, ¬ ComputablePred (fun c ↦ (codeChain c n).IsProductive k) ∧
        ∀ {β : Type} [Primcodable β] {p : β → Prop}, REPred p →
          p ≤₀ fun c ↦ (codeChain c n).IsProductive k :=
  ⟨⟨(codeChainComputablePresentation n).toEnumeratedPresentation⟩,
    (codeChainComputablePresentation n).toEnumeratedPresentation.rePred_isProductive,
    fun k ↦ ⟨(HaltingChainWitness.codeChain_gate_undecidable n k).1,
      fun hp ↦ ComputablePresentationWitness.manyOneReducible_isProductive_codeChain hp n k⟩⟩

/-- **On an enumerated presentation uniqueness of the solved charge is neither semi-decidable nor
co-semi-decidable**: on the pass/stop chain at equal shares, with the uniqueness chain charges, a
productive skeleton, computable rows of an enumerated presentation, a share profile and a positive
charge, neither "the solved charge is unique" nor its negation is recursively enumerable. -/
theorem enumerated_uniquenessChainCharge_existsUnique_not_rePred (n : ℕ) :
    passStop.Productive ∧
      (passStopComputablePresentation (Bool × Code)).toEnumeratedPresentation.IsComputableRow
        (fun x k p ↦ (uniquenessChainCharge n x k p : ℝ≥0∞)) ∧
      (passStopComputablePresentation (Bool × Code)).toEnumeratedPresentation.IsComputableRow
        (fun _ ↦ halfShares) ∧
      passStop.IsShareProfile halfShares ∧
      (∀ x, passStop.IsPositiveCharge (uniquenessChainCharge n x)) ∧
      ¬ REPred (fun x ↦ ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n x) halfShares y) ∧
      ¬ REPred
        (fun x ↦ ¬ ∃! y, passStop.IsSolvedCharge (uniquenessChainCharge n x) halfShares y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    UniquenessHaltingWitness.uniquenessChainCharge_existsUnique_not_rePred n
  exact ⟨h1, h2.toEnumeratedPresentation, h3.toEnumeratedPresentation, h4, h5, h6, h7⟩

end EnumeratedHaltingWitness

end CountableSkeleton

end PricedGrammars
