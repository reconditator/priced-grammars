/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable

/-!
# Constant families at a fraction code are computable

A constant family of points of `[0, ∞]` over a coded index type is computable, uniformly in the
index, when its value is named by a fraction code; in particular the constant family `∞` is.

## Main results

* `ENNReal.isComputable_const_ofFracCode`: for a fraction code `q` and any coded index type, the
  constant family `ofFracCode q` is `ENNReal.IsComputable`.
* `ENNReal.isComputable_top`: the constant family `∞` over any coded index type is
  `ENNReal.IsComputable`.

## Modeling decisions

* Both statements are `ENNReal.isComputable_ofFracCode` at a constant family of codes, stated so
  that each is one name; `∞` is the point named by the code `none`.

## Scope

* Constants named by fraction codes only: the nonnegative rationals and `∞`. Nothing is stated
  about a constant family whose value has no code.

## Tags

computable real, fraction code, constant family
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

variable {ι : Type*} [Primcodable ι]

/-- **A constant family named by a fraction code is computable**, uniformly in the index. -/
theorem isComputable_const_ofFracCode (q : FracCode) :
    IsComputable fun _ : ι ↦ ofFracCode q :=
  isComputable_ofFracCode (Computable.const q)

/-- **The constant family `∞` is computable**, uniformly in the index. -/
theorem isComputable_top : IsComputable fun _ : ι ↦ (⊤ : ℝ≥0∞) :=
  isComputable_const_ofFracCode Option.none

end ENNReal
