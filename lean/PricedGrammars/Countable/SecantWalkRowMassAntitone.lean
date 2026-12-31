/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SecantWalk

/-!
# The row mass of the secant walk of two solved charges, as a function of the number of steps

On a countable skeleton at a positive charge, for two solved charges `x` and `x'`, the mass
`∑' S, (K^n)(R, S)` of the `n`-th power of the secant walk's kernel `K` from a rule `R` is a
decreasing function of `n`: the walk can only lose mass to stopping.

## Main results

- `CountableSkeleton.antitone_tsum_secantWalkKernel_pow`: at a positive charge, for solved charges
  `x`, `x'` and every rule `R`, `n ↦ ∑' S, (K^n)(R, S)` is antitone.

## Modeling decisions

- The kernel is `secantWalkKernel γ m x x'`, the secant map of the pair conjugated by `x'`; its
  `n`-th power has mass `(M^n x')(R) / x'(R)` from `R` (`tsum_secantWalkKernel_pow`), and `x'` is
  excessive for the secant map (`isExcessive_secantMap`), so the powers applied to `x'` decrease.
- No hypothesis is put on the shares beyond what the two solved charges carry.

## Scope

- Only the monotonicity is proved here; the limit of the row mass is not treated here.

## Tags

secant walk, excessive vector, row mass, countable skeleton
-/

@[expose] public section

open scoped ENNReal NNReal NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The secant walk's row mass decreases with the number of steps**: at a positive charge, for
solved charges `x` and `x'`, the mass of the `n`-th power of the secant walk's kernel from `R` is
antitone in `n`. -/
theorem antitone_tsum_secantWalkKernel_pow (hγ : G.IsPositiveCharge γ) {x x' : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m x') (R : V) :
    Antitone fun n : ℕ => ∑' S : V, (G.secantWalkKernel γ m x x' ^ n) R S :=
  fun a b hab =>
    (tsum_secantWalkKernel_pow x (fun S => (hx'.pos S).ne') hx'.ne_top b R).trans_le
      ((ENNReal.div_le_div_right ((isExcessive_secantMap hγ hx hx').antitone_pow_smul hab R)
        _).trans_eq
        (tsum_secantWalkKernel_pow x (fun S => (hx'.pos S).ne') hx'.ne_top a R).symm)

end CountableSkeleton

end PricedGrammars
