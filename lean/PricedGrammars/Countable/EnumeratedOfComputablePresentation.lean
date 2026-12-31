/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation

/-!
# A computable presentation is an enumerated presentation with finite enumerations

A computable presentation lists, for every rule, the reference lists of its productions; an
enumerated presentation names, for every rule and every `k`, the reference list of the `k`-th
production or `none`. Reading the `k`-th entry of the computable presentation's list turns the
first into the second: the enumeration names a list exactly below the length of the rule's list,
so every rule has finitely many enumerated productions and a machine knows how many. The
productions, their references and their positions are the same, so a computable row of the
computable presentation is a computable row of the enumerated one, with the same codes: a
statement about enumerated presentations whose data are computable rows applies to a computable
presentation through this construction, and a witness on a computable presentation is read on an
enumerated one.

## Main definitions

* `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation` — the enumerated
  presentation of a computable presentation.

## Main results

* `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation_enum` — the enumeration
  reads the `k`-th entry of the rule's list.
* `CountableSkeleton.ComputablePresentation.isSome_toEnumeratedPresentation_enum_iff` — it names
  a list exactly below the length of the rule's list: the enumerations are finite, with a
  computable bound.
* `CountableSkeleton.ComputablePresentation.toEnumeratedPresentation_prodEquiv` — a production
  has the same position in both presentations.
* `CountableSkeleton.ComputablePresentation.IsComputableRow.toEnumeratedPresentation` — a
  computable row of the computable presentation is a computable row of the enumerated one.

## Modeling decisions

* The productions of a rule are the positions of its list in the computable presentation and the
  numbers at which the enumeration names a list in the enumerated one; the equivalence between
  the two is the identity on numbers, so the codes of a row carry over unchanged.

## Scope

Only the direction from a computable presentation to an enumerated one is built. An enumerated
presentation whose enumerations are finite with a computable bound is not turned back into a
computable presentation here.

## Tags

countable skeleton, computable presentation, enumerated presentation, computable row
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

/-- **The enumerated presentation of a computable presentation**: the `k`-th production of a rule
has the `k`-th reference list of the rule's list, and there is none past the end of the list. -/
def toEnumeratedPresentation (P : ComputablePresentation G) : EnumeratedPresentation G where
  enum a q := (P.refLists a q.1)[q.2]?
  computable_enum := Primrec.list_getElem?.to_comp.comp
    (P.computable_rows.comp Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
  prodEquiv a R := (P.prodEquiv a R).trans
    { toFun := fun i ↦ ⟨i, by simp⟩
      invFun := fun k ↦ ⟨k, by simpa using k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  mult_eq a R p := by
    rw [P.mult_eq]
    simp

/-- The enumeration reads the `k`-th entry of the rule's list. -/
theorem toEnumeratedPresentation_enum (P : ComputablePresentation G) (a : α) (R : V) (k : ℕ) :
    P.toEnumeratedPresentation.enum a (R, k) = (P.refLists a R)[k]? :=
  rfl

/-- **The enumerations are finite**: the enumeration names a list exactly below the length of the
rule's list, which is computable in the parameter and the rule. -/
theorem isSome_toEnumeratedPresentation_enum_iff (P : ComputablePresentation G) (a : α) (R : V)
    (k : ℕ) :
    (P.toEnumeratedPresentation.enum a (R, k)).isSome ↔ k < (P.refLists a R).length := by
  simp [toEnumeratedPresentation_enum]

/-- A production has the same position in the computable and in the enumerated presentation. -/
theorem toEnumeratedPresentation_prodEquiv (P : ComputablePresentation G) (a : α) (R : V)
    (p : (G a).Production R) :
    ((P.toEnumeratedPresentation.prodEquiv a R p : ℕ)) = P.prodEquiv a R p :=
  rfl

/-- **A computable row is a computable row of the enumerated presentation**, with the same
codes. -/
theorem IsComputableRow.toEnumeratedPresentation {P : ComputablePresentation G}
    {f : ∀ a R, (G a).Production R → ℝ≥0∞} (hf : P.IsComputableRow f) :
    P.toEnumeratedPresentation.IsComputableRow f := by
  obtain ⟨c, hc, h⟩ := hf
  exact ⟨c, hc, h⟩

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
