/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.TabooSeries

/-!
# The first-entrance kernel on a set of states

For a nonnegative kernel `K` on an arbitrary type `ι` and a set `H` of states, the
*first-entrance kernel* on `H` sends `i ∈ H` to `j ∈ H` with the mass of the paths of `K` from `i`
to `j` of length at least one whose interior avoids `H`:
`K^H(i, j) = Σ_n (taboo K H ^ n * K)(i, j)`. It is the kernel of the chain watched only on `H`
(the induced or trace kernel), written in Schur-complement form as
`K_{HH} + K_{H,Hᶜ} (Σ_n K_{Hᶜ}^n) K_{Hᶜ,H}`.

## Main definitions

* `NonnegKernel.firstEntranceKernel` — `(green (taboo K H) * K)` restricted to `H`.

## Main results

* `NonnegKernel.firstEntranceKernel_apply` — the entries as the series over the path length of
  `taboo K H ^ n * K`; no hypothesis.
* `NonnegKernel.green_mul_apply_eq_potential` — `(green K * L)(i, j)` is the potential under `K`
  of the column `L(·, j)`; no hypothesis.
* `NonnegKernel.taboo_pow_apply_of_mem`, `NonnegKernel.taboo_pow_apply_eq_restrict_pow` — from a
  state off `H`, the powers of the taboo kernel never enter `H`, and between states off `H` they
  are the powers of the restriction to `Hᶜ`; no hypothesis.
* `NonnegKernel.firstEntranceKernel_eq_add_tsum` — the Schur-complement form, with the Green
  kernel of the restriction of `K` to `Hᶜ`; no hypothesis.
* `NonnegKernel.firstEntranceKernel_singleton_apply_self` — at a single state `o` the entry is the
  first-return series `F_oo` evaluated at one; no hypothesis.

## Modeling decisions

* **Values in `[0, ∞]`.** Entries, rows and the Green kernel may be `∞`; every identity holds in
  `[0, ∞]` with no summability hypothesis.
* **On the full index, then restricted.** The paths are counted with `taboo K H` on `ι` (so that
  it composes with `K`) and the result is restricted to `H` (`NonnegKernel.restrict`).

## Scope

No finiteness of `H` or of the entries is assumed or claimed, and nothing is said about the
spectral radius or the powers of the first-entrance kernel, nor about its relation to the Green
kernel of `K` on `H`.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 5–6;
K. L. Chung, *Markov Chains with Stationary Transition Probabilities*, 2nd ed., Springer 1967,
§I.9.

## Tags

nonnegative kernel, first entrance, induced kernel, trace, Schur complement, taboo kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- The **first-entrance kernel** of `K` on a set `H`: from `i ∈ H` to `j ∈ H`, the mass of the
paths of `K` of length at least one from `i` to `j` whose interior avoids `H`. -/
def firstEntranceKernel (K : NonnegKernel ι) (H : Set ι) : NonnegKernel H :=
  (green (taboo K H) * K).restrict H

/-- **The Green kernel times a kernel, column by column**: `(green K * L)(i, j)` is the potential
under `K` of the column `L(·, j)`. -/
theorem green_mul_apply_eq_potential (K L : NonnegKernel ι) (i j : ι) :
    (green K * L) i j = potential K (fun k => L k j) i := by
  rw [mul_apply, potential_apply]
  simp_rw [green_apply, ← ENNReal.tsum_mul_right, smul_apply]
  exact ENNReal.tsum_comm

/-- **The first-entrance kernel as a series over the path length.** -/
theorem firstEntranceKernel_apply (K : NonnegKernel ι) (H : Set ι) (i j : H) :
    K.firstEntranceKernel H i j = ∑' n, (taboo K H ^ n * K) i j := by
  rw [firstEntranceKernel, restrict_apply, green_mul_apply_eq_potential, potential_apply]
  rfl

/-- **From a state off `H` the taboo kernel never enters `H`**: `(taboo K H ^ n)(i, k) = 0` for
`i ∉ H` and `k ∈ H`. -/
theorem taboo_pow_apply_of_mem (K : NonnegKernel ι) {H : Set ι} {i k : ι} (hi : i ∉ H)
    (hk : k ∈ H) (n : ℕ) : (taboo K H ^ n) i k = 0 := by
  cases n with
  | zero => exact one_apply_of_ne fun h => hi (h ▸ hk)
  | succ n =>
    rw [pow_succ, mul_apply]
    exact ENNReal.tsum_eq_zero.mpr fun j => by rw [taboo_apply_of_mem K hk, mul_zero]

/-- **Between states off `H`, the powers of the taboo kernel are the powers of the restriction**
of `K` to `Hᶜ`. -/
theorem taboo_pow_apply_eq_restrict_pow (K : NonnegKernel ι) (H : Set ι) (n : ℕ)
    (i k : ↥Hᶜ) : (taboo K H ^ n) i k = (K.restrict Hᶜ ^ n) i k := by
  induction n generalizing k with
  | zero =>
    classical
    rw [pow_zero, pow_zero, one_apply, one_apply]
    simp only [Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply, ← tsum_subtype_eq_of_support_subset
      (s := Hᶜ) (f := fun j => (taboo K H ^ n) i j * taboo K H j k)]
    · refine tsum_congr fun j => ?_
      rw [ih j, taboo_apply_of_notMem K k.2, restrict_apply]
    · intro j hj hjH
      exact hj (by beta_reduce; rw [taboo_pow_apply_of_mem K i.2 hjH, zero_mul])

/-- From a state off `H`, the Green kernel of the taboo kernel never enters `H`. -/
theorem green_taboo_apply_of_mem (K : NonnegKernel ι) {H : Set ι} {i k : ι} (hi : i ∉ H)
    (hk : k ∈ H) : green (taboo K H) i k = 0 := by
  rw [green_apply]
  exact ENNReal.tsum_eq_zero.mpr fun n => taboo_pow_apply_of_mem K hi hk n

/-- Between states off `H`, the Green kernel of the taboo kernel is the Green kernel of the
restriction of `K` to `Hᶜ`. -/
theorem green_taboo_apply_eq_green_restrict (K : NonnegKernel ι) (H : Set ι) (i k : ↥Hᶜ) :
    green (taboo K H) i k = green (K.restrict Hᶜ) i k := by
  simp only [green_apply, taboo_pow_apply_eq_restrict_pow]

/-- **The Schur-complement form of the first-entrance kernel**:
`K^H(i, j) = K(i, j) + Σ_{T, U ∉ H} K(i, T) · G_{Hᶜ}(T, U) · K(U, j)`, with `G_{Hᶜ}` the Green
kernel of the restriction of `K` to `Hᶜ`. -/
theorem firstEntranceKernel_eq_add_tsum (K : NonnegKernel ι) (H : Set ι) (i j : H) :
    K.firstEntranceKernel H i j = K i j +
      ∑' T : ↥Hᶜ, ∑' U : ↥Hᶜ, K i T * green (K.restrict Hᶜ) T U * K U j := by
  rw [firstEntranceKernel, restrict_apply, green_eq_one_add_mul_green, add_mul, one_mul,
    mul_assoc, add_apply, mul_apply]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := Hᶜ)]
  · refine tsum_congr fun T => ?_
    rw [taboo_apply_of_notMem K T.2, mul_apply, ← ENNReal.tsum_mul_left,
      ← tsum_subtype_eq_of_support_subset (s := Hᶜ)]
    · refine tsum_congr fun U => ?_
      rw [green_taboo_apply_eq_green_restrict, mul_assoc]
    · intro U hU hUH
      exact hU (by
        beta_reduce
        rw [green_taboo_apply_of_mem K T.2 hUH, zero_mul, mul_zero])
  · intro T hT hTH
    exact hT (by beta_reduce; rw [taboo_apply_of_mem K hTH, zero_mul])

/-- **At one state, the first-entrance kernel is the first-return series at one**: the mass of
the paths from `o` back to `o` avoiding `o` in between. -/
theorem firstEntranceKernel_singleton_apply_self (K : NonnegKernel ι) (o : ι) :
    K.firstEntranceKernel {o} ⟨o, Set.mem_singleton o⟩ ⟨o, Set.mem_singleton o⟩ =
      PowerSeries.evalENNReal (firstReturnSeries K o) 1 := by
  rw [firstEntranceKernel_apply, PowerSeries.evalENNReal_apply]
  simp only [one_pow, mul_one]
  rw [tsum_eq_zero_add' (f := fun n => PowerSeries.coeff n (firstReturnSeries K o))
    ENNReal.summable]
  simp [firstReturnSeries, firstPassageSeries, PowerSeries.coeff_succ_X_mul]

end NonnegKernel

end
