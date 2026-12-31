/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.OneCounterNondegenerateProductive

/-!
# One-counter laws below local rate one at a nondegenerate interior

At a strictly positive law-homogeneous one-counter law with one rule per level, an irreducible mean
matrix, a nondegenerate interior (some interior production with a number of references other than
one) and local rate below one, the law finishes iff the least interior mean `mp_min` is at most
one, with no productivity hypothesis.

## Main results

* `OneCounterPattern.isFinishing_iff_interiorMeanMin_le_one_of_nondegenerate` — strictly positive,
  law-homogeneous, irreducible, nondegenerate interior, `ρ_loc < 1` at a rule `o`: the law
  finishes iff `mp_min ≤ 1`.

## Modeling decisions

* No productivity hypothesis is needed: the criterion `ρ_glob = max(ρ_loc, mp_min) ≤ 1` at a
  nondegenerate interior holds on every one-counter skeleton with one rule per level, at a strictly
  positive law-homogeneous law with an irreducible mean matrix
  (`OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior`), and below
  local rate one it reads `mp_min ≤ 1`.

## Scope

* One rule per level, a strictly positive law and an irreducible mean matrix, as for
  `OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior`.
* A degenerate interior is not covered.

## Tags

one-counter pattern, finishing, nondegenerate interior, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern Unit} {Q : (oneCounter O).ProperLaw}

/-- **Below local rate one at a nondegenerate interior, finishing is `mp_min ≤ 1`**, with no
productivity hypothesis: at one rule per level, at a strictly positive law-homogeneous law with an
irreducible mean matrix, a nondegenerate interior and `ρ_loc(o) < 1`, the law finishes iff
`mp_min ≤ 1`. -/
theorem isFinishing_iff_interiorMeanMin_le_one_of_nondegenerate (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (hnd : ¬ O.IsDegenerateInterior) {o : ℕ × Unit}
    (hloc : (oneCounter O).localRate Q.rows o < 1) :
    (oneCounter O).IsFinishing Q.rows ↔ O.interiorMeanMin Q.rows () ≤ 1 := by
  obtain ⟨h1, h2⟩ :=
    isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior hpos hQ hirr hnd o
  rw [h1, h2, max_le_iff, ENNReal.ofReal_le_one]
  exact and_iff_right hloc.le

end OneCounterPattern

end PricedGrammars

end
