/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.Frobenius
import PricedGrammars.Classical.NonnegMatrix.FrobeniusGeneral


/-!
# The effective primitivity exponent from a bounded gcd-one certificate

`PricedGrammars.Classical.NonnegMatrix.Frobenius` gives an explicit exponent when
aperiodicity is witnessed by a *coprime pair* of closed walks. With the general effective bound of
`PricedGrammars.Classical.NonnegMatrix.FrobeniusGeneral` the pair can be replaced by any
finite nonempty set of positive closed-walk lengths at one coordinate whose gcd is one: an
irreducible matrix carrying such a set has an explicit positivity exponent.

## Main results

* `Matrix.pow_apply_pos_of_returnSet_gcd` — **the effective exponent**: an
  irreducible matrix on a nonempty index type, carrying closed walks at `i₀` of lengths forming
  a finite nonempty set `s` of positive integers with `s.gcd id = 1` and every element at most
  `N`, has `A^m` entrywise positive at every `m ≥ (min s − 1)·N + 2·(card n − 1)`.
* `Matrix.isPrimitive_of_returnSet_gcd` — the corresponding primitivity
  certificate, under the same hypotheses.
* `Matrix.pow_apply_pos_of_coprime_returns_min_max` — the two-element case: closed walks at
  `i₀` of coprime lengths `p, q > 1` give positivity at every
  `m ≥ (min p q − 1)·max p q + 2·(card n − 1)`.

## Modeling decisions

* The certificate is data supplied by the caller: the set `s`, its bound `N`, and the
  positivity `0 < (A ^ k) i₀ i₀` for each `k ∈ s`. A closed walk of size `k` at `i₀` is that
  positivity.
* The gcd of the set is `Finset.gcd` with `id`, and `min s` is `s.min' hne`.
* The exponent is a natural-number threshold; every larger exponent is covered.

## Scope

* The certificate is a hypothesis: this module does not produce one from primitivity. A
  certificate built from the matrix itself, and the resulting exponent of order `3 · (card n)²`,
  are in `PricedGrammars.Classical.NonnegMatrix.WielandtExponent`; Wielandt's sharp
  exponent `(card n − 1)² + 1` is in `PricedGrammars.Classical.NonnegMatrix.WielandtSharp`.
* The two-element threshold `(min p q − 1)·max p q + 2·(card n − 1)` is below the Frobenius
  module's `p·q + 2·(card n − 1)` (elementary arithmetic, not a theorem of this file).
* The exponents are upper bounds on the threshold, not claimed sharp.

## References

A. Brauer, *On a problem of partitions*, Amer. J. Math. **64** (1942), 299–312.

## Tags

primitive matrix, effective bound, Wielandt exponent

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The effective exponent from a bounded gcd-one certificate.** Here `A` is irreducible, `s` is a
nonempty set of positive return times at the index `i₀` with greatest common divisor one, none above
`N`, and `m` is at least `(min s − 1)·N + 2(n − 1)`, where `n` is the number of indices. -/
theorem pow_apply_pos_of_returnSet_gcd [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {s : Finset ℕ} {N : ℕ} (hne : s.Nonempty)
    (hkpos : ∀ k ∈ s, 0 < k) (hgcd : s.gcd id = 1) (hN : ∀ k ∈ s, k ≤ N)
    (hret : ∀ k ∈ s, 0 < (A ^ k) i₀ i₀) {m : ℕ}
    (hm : (s.min' hne - 1) * N + 2 * (Fintype.card n - 1) ≤ m) (i j : n) :
    0 < (A ^ m) i j := by
  refine pow_apply_pos_of_diag_spread hirr (i₀ := i₀) (B := (s.min' hne - 1) * N)
    (fun t ht => ?_) hm i j
  have hmem : t ∈ AddSubmonoid.closure (↑s : Set ℕ) :=
    Nat.mem_closure_of_gcd_eq_one hne hkpos hgcd hN ht
  have hsub : (↑s : Set ℕ) ⊆ returnSet A i₀ := by
    intro k hk
    exact mem_returnSet.mpr (hret k (by exact_mod_cast hk))
  have hclos : t ∈ AddSubmonoid.closure (returnSet A i₀) :=
    AddSubmonoid.closure_mono hsub hmem
  exact mem_returnSet.mp (mem_returnSet_of_mem_closure hirr.nonneg hclos)

/-- **Primitivity, certified by a bounded gcd-one set of closed walks.** Here `A` is irreducible and
the closed walks all start at one index `i₀` and have positive lengths. -/
theorem isPrimitive_of_returnSet_gcd [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {s : Finset ℕ} {N : ℕ} (hne : s.Nonempty)
    (hkpos : ∀ k ∈ s, 0 < k) (hgcd : s.gcd id = 1) (hN : ∀ k ∈ s, k ≤ N)
    (hret : ∀ k ∈ s, 0 < (A ^ k) i₀ i₀) : Matrix.IsPrimitive A := by
  classical
  obtain ⟨k₀, hk₀⟩ := hne
  have hNpos : 0 < N := lt_of_lt_of_le (hkpos k₀ hk₀) (hN k₀ hk₀)
  refine ⟨hirr.nonneg, (s.min' ⟨k₀, hk₀⟩ - 1) * N + 2 * (Fintype.card n - 1) + 1,
    by omega, fun i j => ?_⟩
  exact pow_apply_pos_of_returnSet_gcd hirr ⟨k₀, hk₀⟩ hkpos hgcd hN hret (by omega) i j

/-- The coprime-pair bound of `PricedGrammars.Classical.NonnegMatrix.Frobenius`, recovered from the
general one. The exponent here is `(min (p,q) − 1)·max (p,q) + 2·(card n − 1)`; the threshold `p·q +
2·(card n − 1)` of the Frobenius module is larger, since `(min (p,q) − 1)·max (p,q) < p·q`. Here `A`
is irreducible and `p` and `q` are lengths, both greater than one, of closed walks at one index
`i₀`. -/
theorem pow_apply_pos_of_coprime_returns_min_max [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {p q : ℕ} (hcop : Nat.Coprime p q)
    (hp : 1 < p) (hq : 1 < q) (hpw : 0 < (A ^ p) i₀ i₀)
    (hqw : 0 < (A ^ q) i₀ i₀) {m : ℕ}
    (hm : (min p q - 1) * max p q + 2 * (Fintype.card n - 1) ≤ m) (i j : n) :
    0 < (A ^ m) i j := by
  classical
  have hne : ({p, q} : Finset ℕ).Nonempty := ⟨p, by simp⟩
  have hmin : ({p, q} : Finset ℕ).min' hne = min p q := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun y hy => ?_)
    · rcases le_total p q with hle | hle
      · rw [min_eq_left hle]; exact Finset.min'_le _ p (by simp)
      · rw [min_eq_right hle]; exact Finset.min'_le _ q (by simp)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_left _ _
      · rw [Finset.mem_singleton] at hy; exact hy ▸ min_le_right _ _
  refine pow_apply_pos_of_returnSet_gcd hirr (i₀ := i₀) (s := {p, q}) (N := max p q) hne
    (fun k hk => ?_) ?_ (fun k hk => ?_) (fun k hk => ?_) ?_ i j
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · omega
    · rw [Finset.mem_singleton] at hk; omega
  · rw [Finset.gcd_insert, Finset.gcd_singleton]
    simpa [_root_.gcd_eq_nat_gcd] using hcop
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact le_max_left _ _
    · rw [Finset.mem_singleton] at hk; exact hk ▸ le_max_right _ _
  · rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hpw
    · rw [Finset.mem_singleton] at hk; exact hk ▸ hqw
  · rwa [hmin]

end Matrix
