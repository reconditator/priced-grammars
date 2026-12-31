/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Irreducible
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# Aperiodicity at a state of a nonnegative kernel

A nonnegative kernel `K` on a type `ι` returns to a state `o` in `n` steps when `(K ^ n) o o ≠ 0`.
The state is aperiodic when no integer other than `1` divides every return length. On an
irreducible kernel aperiodicity is a property of the kernel: it holds at one state iff at every
state.

## Main definitions

* `NonnegKernel.IsAperiodicAt K o` — every `d : ℕ` dividing all return lengths at `o` is `1`.

## Main results

* `NonnegKernel.isAperiodicAt_of_apply_self_ne_zero` — a loop at `o` makes `o` aperiodic.
* `NonnegKernel.isAperiodicAt_of_coprime` — two coprime return lengths make `o` aperiodic.
* `NonnegKernel.IsAperiodicAt.exists_pow_apply_self_ne_zero` — an aperiodic state has a return
  of positive length.
* `NonnegKernel.IsIrreducible.isAperiodicAt` — on an irreducible kernel, aperiodicity at one state
  gives aperiodicity at every state.

## Modeling decisions

* Aperiodicity is stated through divisors rather than through a greatest common divisor of an
  infinite set: "the gcd of the return lengths is `1`" says exactly that `1` is the only common
  divisor. The length `0` (with `(K ^ 0) o o = 1`) is a return length; every `d` divides it, so it
  changes nothing.
* A state with no return of positive length is not aperiodic (`0` then divides every return
  length).

## Scope

* No period is defined as a number, and no cyclic classes are built.
* The link to `Matrix.IsPrimitive` at finitely many states is not proved here.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 1 and 6.

## Tags

nonnegative kernel, period, aperiodic, irreducible, return lengths
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- A state `o` is **aperiodic** for `K` when `1` is the only natural number dividing every return
length `n` (every `n` with `(K ^ n) o o ≠ 0`): the greatest common divisor of the return lengths
is `1`. -/
def IsAperiodicAt (K : NonnegKernel ι) (o : ι) : Prop :=
  ∀ d : ℕ, (∀ n, (K ^ n) o o ≠ 0 → d ∣ n) → d = 1

/-- Two coprime return lengths make the state aperiodic. -/
theorem isAperiodicAt_of_coprime {K : NonnegKernel ι} {o : ι} {m n : ℕ}
    (hm : (K ^ m) o o ≠ 0) (hn : (K ^ n) o o ≠ 0) (hmn : Nat.Coprime m n) :
    K.IsAperiodicAt o := fun _ hd =>
  Nat.eq_one_of_dvd_coprimes hmn (hd m hm) (hd n hn)

/-- A loop at `o` makes `o` aperiodic. -/
theorem isAperiodicAt_of_apply_self_ne_zero {K : NonnegKernel ι} {o : ι} (h : K o o ≠ 0) :
    K.IsAperiodicAt o := fun d hd =>
  Nat.dvd_one.1 (hd 1 (by rwa [pow_one]))

/-- An aperiodic state has a return of positive length. -/
theorem IsAperiodicAt.exists_pow_apply_self_ne_zero {K : NonnegKernel ι} {o : ι}
    (h : K.IsAperiodicAt o) : ∃ n, n ≠ 0 ∧ (K ^ n) o o ≠ 0 := by
  by_contra hne
  push Not at hne
  refine zero_ne_one (h 0 fun n hn => ?_)
  rcases eq_or_ne n 0 with rfl | h0
  · exact dvd_rfl
  · exact absurd (hne n h0) hn

theorem pow_add_apply_self_ne_zero {K : NonnegKernel ι} {i j : ι} {a b n : ℕ}
    (ha : (K ^ a) i j ≠ 0) (hb : (K ^ b) j i ≠ 0) (hn : (K ^ n) j j ≠ 0) :
    (K ^ (n + (a + b))) i i ≠ 0 := by
  have h := pow_apply_mul_le_pow_add_apply K a b n i j
  exact ne_bot_of_le_ne_bot (mul_ne_zero (mul_ne_zero ha hb) hn) h

/-- **Aperiodicity is a class property**: on an irreducible kernel, aperiodicity at one state gives
aperiodicity at every state. -/
theorem IsIrreducible.isAperiodicAt {K : NonnegKernel ι} (hK : K.IsIrreducible) {o : ι}
    (ho : K.IsAperiodicAt o) (j : ι) : K.IsAperiodicAt j := by
  intro d hd
  obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero j o
  obtain ⟨b, hb⟩ := hK.exists_pow_apply_ne_zero o j
  have h0 : (K ^ 0) o o ≠ 0 := by simp [one_apply_self]
  have hab : d ∣ a + b := by
    simpa using hd _ (pow_add_apply_self_ne_zero ha hb h0)
  refine ho d fun n hn => ?_
  have h := hd _ (pow_add_apply_self_ne_zero ha hb hn)
  exact (Nat.dvd_add_right hab).1 (by rwa [add_comm] at h)

end NonnegKernel
