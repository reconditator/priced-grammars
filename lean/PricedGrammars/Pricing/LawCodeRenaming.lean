/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SubcriticalLawDecidable

/-!
# One law code reproduces a rational law up to renaming, and reads its safety

Every finite skeleton with a law of nonnegative rational entries has ONE law code (`LawCode`)
together with a renaming of the rules and, rule by rule, of the productions, that carries every
multiplicity and every entry of the law onto those of the code, reindexes the mean matrix along
the renaming, and whose law is proper, strictly positive, subcritical exactly when the given law
is.

## Main results

* `LawCode.exists_lawCode_and_iff` — for `G` finite with `[DecidableEq V]`, and `Q` nonnegative
  with rational values, there are `c : LawCode`, the proof `h : c.NoEmptyRow` that no row of the
  code is empty, `e : V ≃ Fin c.length` and production bijections `ι` with the same references,
  the same law, the mean matrix reindexed by `e`, and the three equivalences for proper,
  strictly positive and subcritical.

## Modeling decisions

* Rational values are `∃ q : ℚ, (q : ℝ) = Q R p`, as in `LawCode.exists_lawCode`. The code and
  the renaming are those of `LawCode.exists_lawCode`; the mean matrix and the three equivalences
  are read on that same code.
* The code's skeleton `skeleton c h` is formed from the proof `h : c.NoEmptyRow`, returned with the
  code.

## Scope

* Only laws with nonnegative rational entries on a finite skeleton without a rule lacking
  productions are treated in this module.
-/

@[expose] public section

namespace PricedGrammars

namespace LawCode

/-- **One code reproduces the law and reads its safety.** For a law of nonnegative rational
entries on a finite skeleton there is one law code, no row of
it empty, with a bijection of the rules and, rule by
rule, of the productions, that carries every multiplicity and every entry of the law onto the
code's, reindexes the mean matrix, and whose law is proper, strictly positive, subcritical
exactly when the given law is. -/
theorem exists_lawCode_and_iff {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (Q : G.ProdFun) (hQ : ∀ R p, 0 ≤ Q R p)
    (hrat : ∀ R p, ∃ q : ℚ, (q : ℝ) = Q R p) :
    ∃ c : LawCode, ∃ h : NoEmptyRow c, ∃ e : V ≃ Fin c.length,
      ∃ ι : ∀ R, G.Production R ≃ (skeleton c h).Production (e R),
        (∀ R p S, (skeleton c h).mult (e R) (ι R p) (e S) = G.mult R p S) ∧
        (∀ R p, law c h (e R) (ι R p) = Q R p) ∧
        (skeleton c h).meanMatrix (law c h) = (G.meanMatrix Q).reindex e e ∧
        ((skeleton c h).IsProperLaw (law c h) ↔ G.IsProperLaw Q) ∧
        ((skeleton c h).IsPositiveLaw (law c h) ↔ G.IsPositiveLaw Q) ∧
        ((skeleton c h).IsSubcriticalLaw (law c h) ↔ G.IsSubcriticalLaw Q) := by
  obtain ⟨c, h, e, ι, hmult, hlaw⟩ := exists_lawCode G Q hQ hrat
  exact ⟨c, h, e, ι, hmult, hlaw,
    Skeleton.meanMatrix_eq_reindex_of_equiv e ι hmult Q (law c h) hlaw,
    Skeleton.isProperLaw_iff_of_equiv e ι Q (law c h) hlaw,
    Skeleton.isPositiveLaw_iff_of_equiv e ι Q (law c h) hlaw,
    Skeleton.isSubcriticalLaw_iff_of_equiv e ι hmult Q (law c h) hlaw⟩

end LawCode

end PricedGrammars
