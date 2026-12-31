/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv

/-!
# A quotient of numerals read in `[0, ∞]`

The real quotient `a / b` of two numerals at least two, read in `[0, ∞]` through
`ENNReal.ofReal`, is the quotient `a / b` of the same numerals in `[0, ∞]`; for instance
`ENNReal.ofReal (3 / 2) = 3 / 2`.

## Main results

* `ENNReal.ofReal_ofNat_div_ofNat` — `ENNReal.ofReal (a / b) = a / b` for numerals `a, b ≥ 2`.

## Modeling decisions

* The numerals are `OfNat` literals at least two, the form in which `3 / 2` and `3 / 4` are
  written; the numerals `0` and `1` have their own literals and are not covered.

## Scope

Only this identity.

## Tags

extended nonnegative reals, numeral, quotient
-/

@[expose] public section

namespace ENNReal

/-- **A quotient of numerals at least two keeps its value in `[0, ∞]`**: `ofReal (a / b) = a / b`.
-/
theorem ofReal_ofNat_div_ofNat (a b : ℕ) [a.AtLeastTwo] [b.AtLeastTwo] :
    ENNReal.ofReal ((OfNat.ofNat a : ℝ) / OfNat.ofNat b) =
      (OfNat.ofNat a : ℝ≥0∞) / OfNat.ofNat b := by
  rw [ENNReal.ofReal_div_of_pos Nat.ofNat_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

end ENNReal
