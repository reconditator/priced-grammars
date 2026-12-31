/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel

/-!
# The first-return mass as a least fixed point

For a nonnegative kernel `K` on an arbitrary type and a state `o`, the first-return mass
`f_o = Σ_n f_o^{(n)}` (the first-return series at one: the mass of the paths of length at least
one from `o` back to `o` that avoid `o` in between) is the value at `o` of the least fixed point of
the affine map `y ↦ K(·, o) + K_{o̸} • y`, where `K_{o̸}` is `K` with every step into `o` deleted
(the taboo kernel). It also has the Schur-complement form
`f_o = K(o, o) + Σ_{T, U ≠ o} K(o, T) · G_{o̸}(T, U) · K(U, o)`, with `G_{o̸}` the Green kernel of
`K` restricted to the states other than `o`.

## Main results

* `NonnegKernel.evalENNReal_firstReturnSeries_one_eq_lfp` — `f_o` is the value at `o` of
  `OrderHom.lfp (affineOrderHom (taboo K {o}) (fun i => K i o))`; any kernel, any state.
* `NonnegKernel.evalENNReal_firstReturnSeries_one_eq_add_tsum` — the Schur-complement form of
  `f_o`; any kernel, any state.

## Modeling decisions

* Values in `[0, ∞]`; no summability, finiteness or countability hypothesis. The first-return mass
  is `PowerSeries.evalENNReal (firstReturnSeries K o) 1`, as in
  `NonnegKernel.firstEntranceKernel_singleton_apply_self`.
* The fixed-point form is read through Mathlib's `OrderHom.lfp` on `ι → [0, ∞]`, so Park's
  induction principle (`OrderHom.lfp_le`, or `NonnegKernel.potential_le_of_le`) bounds `f_o` from
  above by any supersolution, and the iterates from `0`
  (`NonnegKernel.potential_eq_iSup_iterate`) bound it from below.

## Scope

* Only the value of the least fixed point at `o` is identified (with the first-return mass); its
  values at the other states are not described here.
* No criterion for finiteness of `f_o` and no comparison with one is given here.

## References

W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 2 and ch. 6.

## Tags

nonnegative kernel, first return, taboo kernel, least fixed point, Schur complement

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The first-return mass is a least fixed point**: at every state `o`, the first-return series
at one is the value at `o` of the least fixed point of `y ↦ K(·, o) + K_{o̸} • y`, with `K_{o̸}` the
taboo kernel of `{o}`. -/
theorem evalENNReal_firstReturnSeries_one_eq_lfp (K : NonnegKernel ι) (o : ι) :
    PowerSeries.evalENNReal (firstReturnSeries K o) 1 =
      OrderHom.lfp (affineOrderHom (taboo K {o}) fun i => K i o) o := by
  rw [lfp_affineOrderHom, ← firstEntranceKernel_singleton_apply_self, firstEntranceKernel,
    restrict_apply, green_mul_apply_eq_potential]

/-- **The Schur-complement form of the first-return mass**: at every state `o`,
`f_o = K(o, o) + Σ_{T, U ≠ o} K(o, T) · G_{o̸}(T, U) · K(U, o)`, with `G_{o̸}` the Green kernel of
the restriction of `K` to the states other than `o`. -/
theorem evalENNReal_firstReturnSeries_one_eq_add_tsum (K : NonnegKernel ι) (o : ι) :
    PowerSeries.evalENNReal (firstReturnSeries K o) 1 = K o o +
      ∑' T : ↥({o}ᶜ : Set ι), ∑' U : ↥({o}ᶜ : Set ι),
        K o T * green (K.restrict {o}ᶜ) T U * K U o := by
  rw [← firstEntranceKernel_singleton_apply_self, firstEntranceKernel_eq_add_tsum]

end NonnegKernel
