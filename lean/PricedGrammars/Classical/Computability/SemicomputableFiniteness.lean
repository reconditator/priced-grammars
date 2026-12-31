/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
import Mathlib.Data.ENNReal.Inv
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Where an upper semicomputable family is finite

An upper semicomputable family of points of `[0, ∞]` is the infimum of a computable double
family of fraction codes; it is finite at an index exactly when one of its codes there names a
finite point, which a machine finds by search. So the indices where the family is finite form a
recursively enumerable set.

## Main results

* `ENNReal.IsUpperSemicomputable.rePred_ne_top`: for an upper semicomputable family `x`, the
  predicate `fun i ↦ x i ≠ ⊤` is recursively enumerable.

## Modeling decisions

* "Upper semicomputable" is `ENNReal.IsUpperSemicomputable`: index by index the infimum of a
  computable double family of fraction codes, the code `none` naming `∞` and every other code a
  finite point.

## Scope

* One direction of finiteness only; nothing about the predicate `x i = ⊤` itself, or about
  `x i ≠ ⊤` for a lower semicomputable family, is stated here.
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- **The finite values of an upper semicomputable family form a recursively enumerable set**:
the family is finite at an index exactly when one of its approximating fraction codes there names
a finite point. -/
theorem IsUpperSemicomputable.rePred_ne_top {ι : Type*} [Primcodable ι] {x : ι → ℝ≥0∞}
    (hx : IsUpperSemicomputable x) : REPred fun i ↦ x i ≠ ⊤ := by
  obtain ⟨c, hc, hcx⟩ := hx
  refine rePred_iff_exists_computable₂.2 ⟨fun i n ↦ (c i n).isSome,
    (Primrec.option_isSome.to_comp.comp hc).to₂, fun i ↦ ?_⟩
  rw [hcx i, Ne, iInf_eq_top, not_forall]
  refine exists_congr fun n ↦ ?_
  rcases h : c i n with _ | ⟨a, b⟩
  · simp [h]
  · simp [h, ENNReal.div_eq_top]

end ENNReal
