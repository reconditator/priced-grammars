/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Countable.ClassTTrichotomy
import PricedGrammars.Countable.EveryRuleCanFinish

/-!
# A finishing floor makes the skeleton productive

A finishing floor (a height `n` and `c > 0` with `Q_R(height ≤ n) ≥ c` at every rule) bounds the
finishing probability below by `c` at every rule, so every rule can finish and the skeleton is
productive. Class D carries a finishing floor, so a law of class D lives on a productive skeleton,
the hypothesis of `CountableSkeleton.IsClassD.isCell_iff_radius`.

## Main results

* `CountableSkeleton.HasFinishingFloor.productive` — a row function with a finishing floor lives
  on a productive skeleton.
* `CountableSkeleton.IsClassD.productive` — so does a row function of class D.

## Modeling decisions

* The finishing floor and class D are `CountableSkeleton.HasFinishingFloor` and
  `CountableSkeleton.IsClassD` on any row function; productivity is
  `CountableSkeleton.Productive`, a property of the skeleton alone.

## Scope

* Only productivity is derived; nothing is said about the cells here.

## Tags

countable skeleton, finishing floor, productive, class D
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A finishing floor makes the skeleton productive**: every rule then finishes with probability
at least the floor, so every rule has a finite derivation. -/
theorem HasFinishingFloor.productive {Q : ∀ R, G.Production R → ENNReal}
    (h : G.HasFinishingFloor Q) : G.Productive := by
  obtain ⟨c, hc, hle⟩ := h.exists_le_extinctionVector
  exact productive_of_forall_extinctionVector_ne_zero fun R => (hc.trans_le (hle R)).ne'

/-- **Class D makes the skeleton productive** (through its finishing floor). -/
theorem IsClassD.productive {Q : ∀ R, G.Production R → ENNReal} (h : G.IsClassD Q) :
    G.Productive :=
  h.2.2.2.1.productive

end CountableSkeleton

end PricedGrammars
