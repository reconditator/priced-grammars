/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.ClassDStructure
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.Finishing

/-!
# Survival somewhere forces a Perron radius above one (bounded Perron vector, finishing floor)

Let a proper law on countably many rules have a bounded Perron vector `v` of its mean matrix at
`ρ_pf` and a finishing floor. At `ρ_pf < 1` the expected size is at most
`v(R)/((1 − ρ_pf)·inf v) < ∞` (`CountableSkeleton.expectedSize_le_of_boundedPerronVector`), so the
law finishes from every rule; at `ρ_pf = 1` it finishes by
`CountableSkeleton.isFinishing_of_radius_eq_one`. Hence `q(R) < 1` at one rule forces `ρ_pf > 1`,
with no hypothesis on the second moment of the number of references.

## Main results

* `CountableSkeleton.one_lt_radius_of_extinctionVector_lt_one` — bounded Perron vector, finishing
  floor, `q(R) < 1` at some `R`: `ρ_pf > 1`.

## Modeling decisions

* `ρ_pf` is `NonnegKernel.BoundedPerronVector.radius`; the finishing floor is
  `CountableSkeleton.HasFinishingFloor`.

## Scope

* Only the "if" direction is stated; the converse needs boundedly many references per production or
  a bounded second moment (`CountableSkeleton.one_lt_radius_iff_extinctionVector_lt_one`).

## Tags

countable skeleton, class T, bounded Perron vector, finishing floor, survival
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Survival at one rule forces `ρ_pf > 1`.** For a proper law on countably many rules with a
bounded Perron vector `P` and a finishing floor, `q(R) < 1` at some rule gives `1 < P.radius`. -/
theorem one_lt_radius_of_extinctionVector_lt_one [Countable V] (Q : G.ProperLaw)
    (P : (G.meanMatrix Q.rows).BoundedPerronVector) (hT3 : G.HasFinishingFloor Q.rows) {R : V}
    (h : G.extinctionVector Q.rows R < 1) : 1 < P.radius := by
  by_contra hle
  rw [not_lt] at hle
  rcases hle.lt_or_eq with hlt | heq
  · have hfin : G.expectedSize Q.rows R ≠ ⊤ := ne_top_of_le_ne_top
      (ENNReal.div_ne_top (P.vec_ne_top R) (mul_ne_zero (tsub_pos_of_lt hlt).ne'
        P.iInf_vec_ne_zero)) (expectedSize_le_of_boundedPerronVector P R)
    rw [extinctionVector_eq_one_of_expectedSize_ne_top Q hfin] at h
    exact lt_irrefl _ h
  · rw [congrFun (isFinishing_of_radius_eq_one Q P hT3 heq) R] at h
    exact lt_irrefl _ h

end CountableSkeleton

end PricedGrammars
