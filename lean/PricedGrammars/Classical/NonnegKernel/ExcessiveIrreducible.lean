/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.Riesz
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# An excessive function of an irreducible kernel vanishing at one index vanishes everywhere

For a nonnegative kernel `K` on an arbitrary type `ι`, an excessive function `h` (`K • h ≤ h`)
dominates every image `K ^ n • h`, so `h i ≥ (K ^ n) i j · h j`. When `K` is irreducible every
`j` is reached from `i` by some power with a nonzero entry, so a zero of `h` at one index is a
zero everywhere. This is the minimum principle for nonnegative superharmonic functions of an
irreducible kernel.

## Main results

* `NonnegKernel.IsIrreducible.eq_zero_of_isExcessive` — `K` irreducible, `h` excessive, `h i = 0`
  at one index: `h = 0`; no finiteness or countability hypothesis.

## Modeling decisions

* Values in `[0, ∞]` (`NonnegKernel`): `h` may take the value `∞` off the zero; the argument
  needs no summability.

## Scope

* Only the vanishing is proved; nothing is said about the ratio of two excessive functions.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 5.

## Tags

nonnegative kernel, irreducible, excessive function, minimum principle
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **Minimum principle**: an excessive function of an irreducible kernel that vanishes at one
index vanishes everywhere. -/
theorem IsIrreducible.eq_zero_of_isExcessive {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {h : ι → ℝ≥0∞} (hh : K.IsExcessive h) {i : ι} (hi : h i = 0) : h = 0 := by
  funext j
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero i j
  have hle : (K ^ a • h) i ≤ h i := hh.antitone_pow_smul (Nat.zero_le a) i |>.trans_eq (by simp)
  rw [hi, nonpos_iff_eq_zero, smul_apply, ENNReal.tsum_eq_zero] at hle
  rcases mul_eq_zero.mp (hle j) with h0 | h0
  · exact absurd h0 ha
  · exact h0

end NonnegKernel
