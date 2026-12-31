/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.LocalRecursion -- shake: keep (name)
public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.ComputablePresentation

/-!
# The computable presentation of a family of chain grammars

A chain grammar has the rules `R_0, R_1, …`, and every production of `R_n` references `R_{n+1}`
only, some number of times. A family of chain grammars over a coded parameter whose productions
at each rule are numbered by the positions below a computable length, with a computable number
of references at each position, has a computable presentation: the references at a position list
`R_{n+1}` that many times.

## Main definitions

* `CountableSkeleton.chainComputablePresentation` — the computable presentation of a family of
  chains `fun a ↦ CountableSkeleton.chain (Pr a) (k a)`, from a length `len a n` and reference
  counts `refs a (n, i)` computable jointly in the parameter and their argument, equivalences
  `e a n` of the productions of `R_n` with the positions below `len a n`, and the equations
  `k a n p = refs a (n, e a n p)`.

## Main results

* `CountableSkeleton.chainComputablePresentation_prodEquiv`: the position of a production in the
  presentation is the position `e a n p` it was given.

## Modeling decisions

* **A family.** As for every computable presentation, the object is a family over a coded
  parameter, and the length and the numbers of references are computable jointly with it; one chain
  is the family over `Unit`.
* **The numbering is data.** The equivalences `e a n` are given, not chosen here, and nothing is
  asked of them beyond the equations that tie the numbers of references to the positions; the
  number of references `refs a (n, i)` is read at the positions of productions only.
* **References as lists.** The references of a production of `R_n` with `j` references is the list
  of `j` copies of `n + 1`; a terminal production has the empty list.

## Scope

* Chains only: every reference of a production of `R_n` is to `R_{n+1}`. Chains with a terminal
  leaf beside every level are not presented here.
* Finitely many productions at every rule, as for every presented family.
* The computability of the length and of the numbers of references are hypotheses; no charge, shares
  or law's rows are presented here.

## Tags

countable skeleton, chain grammar, computable presentation
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

section Chain

variable {α : Type*} [Primcodable α] {Pr : α → ℕ → Type*} [∀ a n, Countable (Pr a n)]
  [∀ a n, Nonempty (Pr a n)] {k : ∀ a n, Pr a n → ℕ} {len : α → ℕ → ℕ} {refs : α → ℕ × ℕ → ℕ}

/-- **The computable presentation of a family of chains**: when the productions of `R_n` in the
chain of parameter `a` are numbered by the positions below a length computable in `(a, n)`, and
the number of references of the production at position `i` is computable in `(a, n, i)`, the
family has the computable presentation whose references at position `i` of `R_n` list `R_{n+1}` that
many times. -/
def chainComputablePresentation (hlen : Computable₂ len) (hrefs : Computable₂ refs)
    (e : ∀ a n, Pr a n ≃ Fin (len a n)) (hk : ∀ a n p, k a n p = refs a (n, e a n p)) :
    ComputablePresentation fun a ↦ chain (Pr a) (k a) where
  refLists a n := (List.range (len a n)).map fun i ↦ List.replicate (refs a (n, i)) (n + 1)
  computable_rows :=
    Computable.list_map (Primrec.list_range.to_comp.comp hlen)
      (Computable.list_replicate
        (hrefs.comp (Computable.fst.comp Computable.fst)
          ((Computable.snd.comp Computable.fst).pair Computable.snd))
        (Computable.succ.comp (Computable.snd.comp Computable.fst))).to₂
  prodEquiv a n := (e a n).trans (finCongr (by simp))
  mult_eq a n p := by
    change Finsupp.single (n + 1) (k a n p) = _
    simp [hk, List.sum_replicate]

/-- The position of a production `p` of `R_n` in the computable presentation of a family of chains
is the position `e a n p` that the given numbering `e` assigns it. -/
theorem chainComputablePresentation_prodEquiv (hlen : Computable₂ len) (hrefs : Computable₂ refs)
    (e : ∀ a n, Pr a n ≃ Fin (len a n)) (hk : ∀ a n p, k a n p = refs a (n, e a n p)) (a : α)
    (n : ℕ) (p : Pr a n) :
    ((chainComputablePresentation hlen hrefs e hk).prodEquiv a n p : ℕ) = e a n p :=
  rfl

end Chain

end CountableSkeleton

end PricedGrammars
