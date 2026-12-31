/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteGrammarCodes
import PricedGrammars.Classical.Computability.LocalRecursion

/-!
# On a coded finite grammar, "every rule is productive" is decidable

A code (`CountableSkeleton.FiniteGrammarCode`) names a skeleton on `ℕ` whose rules past the
code's list each have one production with no references, so they are productive. The skeleton is
productive exactly when the finitely many listed rules are, and since productivity of one rule is
decidable uniformly in the code and the rule, so is productivity of the whole skeleton.

## Main results

* `CountableSkeleton.FiniteGrammarCode.isProductive_of_length_le` — a rule past the code's list
  is productive.
* `CountableSkeleton.FiniteGrammarCode.productive_iff` — the skeleton of a code is productive
  exactly when every rule below the code's length is.
* `CountableSkeleton.FiniteGrammarCode.computablePred_productive` — the codes whose skeleton is
  productive form a computable predicate.

## Modeling decisions

* The finite grammar is the skeleton on `ℕ` a code names, as in
  `PricedGrammars.Countable.FiniteGrammarCodes`; its listed rules are `0, …, n − 1` for a code of
  length `n`, and the rules past them are terminal by construction, so "every rule is productive"
  on the skeleton is the same question as on the listed rules.

## Scope

* Finite grammars given by codes only; on a computable presentation of infinitely many rules the
  question quantifies over every rule and is not treated here.

## Tags

finite grammar, code, productive skeleton, decidable, computable predicate
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

namespace FiniteGrammarCode

/-- A rule past the code's list has one production with no references, so it is productive. -/
theorem isProductive_of_length_le {c : FiniteGrammarCode} {R : ℕ} (h : c.length ≤ R) :
    (skeleton c).IsProductive R :=
  .step ⟨0, length_rows_pos c R⟩ fun S hS ↦ absurd (by
    simp [skeleton, rows_of_length_le h, terminalEntry]) hS

/-- **The skeleton of a code is productive exactly when its listed rules are**: every rule below
the code's length is productive. -/
theorem productive_iff (c : FiniteGrammarCode) :
    (skeleton c).Productive ↔ ∀ R < c.length, (skeleton c).IsProductive R :=
  ⟨fun h R _ ↦ h R, fun h R ↦
    if hR : R < c.length then h R hR else isProductive_of_length_le (not_lt.1 hR)⟩

/-- **"Every rule is productive" is decidable on finite grammars, uniformly in the code**: the
codes whose skeleton is productive form a computable predicate. -/
theorem computablePred_productive :
    ComputablePred fun c : FiniteGrammarCode ↦ (skeleton c).Productive := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 computablePred_isProductive
  refine ComputablePred.computable_iff.2 ⟨fun c ↦ (List.range c.length).all fun R ↦ f (c, R),
    Computable.list_all (Primrec.list_range.to_comp.comp Computable.list_length)
      (hf.comp (Computable.fst.pair Computable.snd)).to₂, ?_⟩
  funext c
  rw [eq_iff_iff, productive_iff, List.all_eq_true]
  simp only [List.mem_range]
  exact forall₂_congr fun R _ ↦ by rw [← congrFun hfeq (c, R)]

end FiniteGrammarCode

end CountableSkeleton

end PricedGrammars
