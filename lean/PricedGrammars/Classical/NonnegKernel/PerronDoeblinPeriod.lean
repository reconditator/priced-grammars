/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Period
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Transpose
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.PerronDoeblinErgodic

/-!
# A bounded Perron vector under a Doeblin condition: aperiodicity

For a nonnegative kernel `K` with a bounded Perron vector at `ρ < ∞` and a Doeblin condition
`(Dn)`, the return masses of `K` and of Kesten's kernel at an index where the normalised left
eigenvector `u` is positive are positive at every large length, so both kernels are aperiodic
there; on an irreducible `K` they are aperiodic at every index. One `n` in `(Dn)` leaves no room
for cyclic classes.

## Main results

* `NonnegKernel.BoundedPerronVector.isAperiodicAt`,
  `NonnegKernel.BoundedPerronVector.isAperiodicAt_kestenKernel` — aperiodicity of `K` and of
  Kesten's kernel at an index `o` with `u o ≠ 0`; needs `ρ < ∞` and `(Dn)`.
* `NonnegKernel.BoundedPerronVector.isAperiodicAt_of_isIrreducible`,
  `NonnegKernel.BoundedPerronVector.isAperiodicAt_kestenKernel_of_isIrreducible` — at every index
  of an irreducible `K`; needs `ρ < ∞` and `(Dn)`.

## Modeling decisions

* Aperiodicity is `NonnegKernel.IsAperiodicAt`: `1` is the only natural number dividing every
  return length. It is obtained from two consecutive return lengths.

## Scope

Only aperiodicity is stated; the period of an index outside the support of `u` on a reducible
kernel is not discussed.

## Tags

aperiodicity, Doeblin condition, Kesten's kernel, Perron vector
-/

@[expose] public section

noncomputable section

open Filter

open scoped ENNReal

namespace NonnegKernel

/-- Return masses that are eventually nonzero make the index aperiodic. -/
theorem isAperiodicAt_of_eventually_ne_zero {ι : Type*} {K : NonnegKernel ι} {o : ι}
    (h : ∀ᶠ m in atTop, (K ^ m) o o ≠ 0) : K.IsAperiodicAt o := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine isAperiodicAt_of_coprime (hM (M + 1) (by omega)) (hM (M + 2) (by omega)) ?_
  simpa [add_assoc] using Nat.coprime_self_add_right.2 (Nat.coprime_one_right (M + 1))

namespace BoundedPerronVector

variable {ι : Type*} {K : NonnegKernel ι} (P : K.BoundedPerronVector) {n : ℕ} {c : ℝ≥0∞}
  {𝔡 : PMF ι}

/-- **Aperiodicity of `K`** at an index where a normalised left eigenvector is positive, for a
kernel `K` with a bounded Perron vector of value `ρ`, under the Doeblin condition `(Dn)` and `ρ <
∞`. -/
theorem isAperiodicAt (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡) {u : ι → ℝ≥0∞}
    (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1) {o : ι}
    (ho : u o ≠ 0) : K.IsAperiodicAt o :=
  isAperiodicAt_of_eventually_ne_zero (P.eventually_pow_apply_self_ne_zero hρ hD hu hu1 ho)

/-- **Aperiodicity of Kesten's kernel** at an index where a normalised left eigenvector is positive,
for a kernel with a bounded Perron vector `v` of value `ρ`, under the Doeblin condition `(Dn)` and
`ρ < ∞`. -/
theorem isAperiodicAt_kestenKernel (hρ : P.radius ≠ ⊤) (hD : K.IsDoeblin n c 𝔡)
    {u : ι → ℝ≥0∞} (hu : transpose K • u = P.radius • u) (hu1 : ∑' i, u i * P.vec i = 1)
    {o : ι} (ho : u o ≠ 0) : (kestenKernel K P.radius P.vec).IsAperiodicAt o := by
  refine isAperiodicAt_of_eventually_ne_zero ?_
  filter_upwards [P.eventually_le_pow_kestenKernel_apply_self hρ hD hu hu1 ho] with m hm
  refine ne_of_gt (lt_of_lt_of_le ?_ hm)
  exact ENNReal.div_pos (mul_ne_zero ho (P.vec_pos o).ne') ENNReal.ofNat_ne_top

/-- **Aperiodicity of `K` at every index** of an irreducible kernel with a bounded Perron vector of
value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem isAperiodicAt_of_isIrreducible (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤)
    (hD : K.IsDoeblin n c 𝔡) (o : ι) : K.IsAperiodicAt o := by
  obtain ⟨u, hu, hu1, -, -⟩ := P.exists_transpose_smul_eq hρ hD
  exact P.isAperiodicAt hρ hD hu hu1 (P.ne_zero_of_isIrreducible hK hρ hD hu hu1 o)

/-- **Aperiodicity of Kesten's kernel at every index** of an irreducible kernel with a bounded
Perron vector `v` of value `ρ`, under the Doeblin condition `(Dn)` and `ρ < ∞`. -/
theorem isAperiodicAt_kestenKernel_of_isIrreducible (hK : K.IsIrreducible) (hρ : P.radius ≠ ⊤)
    (hD : K.IsDoeblin n c 𝔡) (o : ι) : (kestenKernel K P.radius P.vec).IsAperiodicAt o := by
  obtain ⟨u, hu, hu1, -, -⟩ := P.exists_transpose_smul_eq hρ hD
  exact P.isAperiodicAt_kestenKernel hρ hD hu hu1 (P.ne_zero_of_isIrreducible hK hρ hD hu hu1 o)

end BoundedPerronVector

end NonnegKernel

end
