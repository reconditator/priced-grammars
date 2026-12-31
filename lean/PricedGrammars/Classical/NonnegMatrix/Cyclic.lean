/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import PricedGrammars.Classical.NonnegMatrix.Wielandt

/-!
# The cyclic structure of an irreducible nonnegative matrix

An irreducible matrix need not be primitive: the swap matrix `!![0,1;1,0]` is
irreducible and its powers alternate (`Matrix.isIrreducible_swap_and_neg_one_mem_spectrum`). The
obstruction is measured by a single
number, the **period** `h` — the greatest common divisor of the sizes of the
closed walks through a coordinate — and this file develops it.

## Main definitions

* `Matrix.IsPeriod A i d` — `d` is the period of `A` at `i`: it divides the
  length of every closed walk at `i`, and every common divisor of those lengths
  divides it. Stated as a predicate with a proved existence-and-uniqueness
  theorem rather than as a construction, so that no choice or `sSup`
  bookkeeping enters the statements.
* `Matrix.IsCyclicClassMap A i₀ d c` — `c : n → ZMod d` assigns to each
  coordinate the residue class of the length of any walk reaching it from `i₀`.

## Main results

* `Matrix.exists_isPeriod`, `Matrix.IsPeriod.unique` — the period exists and is
  unique at every coordinate of an irreducible matrix.
* `Matrix.IsPeriod.eq_of_isIrreducible` — **the period does not depend on the
  coordinate**: it is an invariant of the matrix.
* `Matrix.IsPeriod.eq_one_of_isPrimitive` — a primitive matrix has period `1`,
  and `Matrix.subsingleton_cyclicClass_of_isPeriod_one` says the partition it
  induces is then the trivial one. With `Matrix.isPrimitive_iff_isPeriod_one`, an irreducible
  matrix has a single cyclic class exactly when it is primitive (for period `h > 1`,
  `Matrix.cyclicClass_nonempty` gives `h` nonempty classes).
* `Matrix.exists_isCyclicClassMap` — the classes exist: every walk from `i₀` to
  a fixed `j` has the same length mod `h`.
* `Matrix.IsCyclicClassMap.apply_pos` — **`A` shifts the class by one**:
  an edge out of class `r` lands in class `r + 1`.
* `Matrix.IsCyclicClassMap.pow_apply_pos` — a walk of size `m` shifts the
  class by `m`.
* `Matrix.IsCyclicClassMap.pow_apply_eq_zero_of_ne` — **`A^h` is block diagonal**
  for the cyclic partition: it has no entry between distinct classes. The same
  holds for every power of `A^h`.
* `Matrix.IsCyclicClassMap.surjective`, `Matrix.cyclicClass_nonempty` — every residue mod `h`
  is a class, so there are exactly `h` nonempty classes.
* `Matrix.IsCyclicClassMap.exists_pow_pow_apply_pos_of_le` — **the diagonal blocks of `A^h` are
  primitive**, entrywise: past one exponent every power of `A^h` is positive between any two
  coordinates of the same class.
* `Matrix.isPrimitive_iff_isPeriod_one` — on a nonempty index type, an irreducible matrix is
  primitive iff its period is `1` (the exponent obtained is not effective).
* `Matrix.exists_period_and_classes` — the period and the classes, packaged.

The results on existence, shifting, block-diagonality and nonemptiness of the classes assume
`Matrix.IsIrreducible A` (which includes nonnegativity); the set-level facts
(`Matrix.mem_cyclicClass`, `Matrix.cyclicClass_disjoint`, `Matrix.IsCyclicClassMap.base`,
`Matrix.subsingleton_cyclicClass_of_isPeriod_one`) need no hypothesis on `A`.

## Modeling decisions

* The period is a predicate `Matrix.IsPeriod A i d` with proved existence and uniqueness rather
  than a constructed number, so that no choice or `sSup` enters the statements. A "closed walk of
  length `k` at `i`" means `0 < (A ^ k) i i`; the empty walk (`k = 0`) counts.
* The classes are given by a map `c : n → ZMod d` relative to a base coordinate `i₀`, and
  `Matrix.cyclicClass c r` is the finset of coordinates with `c j = r`; class `0` contains `i₀`.
  A different base shifts the labels.
* Block-diagonality and primitivity of the blocks are stated entrywise, without reindexing `A`
  into an explicit block matrix.

## Scope

* The peripheral spectrum (the eigenvalues of modulus `ρ(A)`) is not treated in this module; it
  is in `PricedGrammars.Classical.NonnegMatrix.Peripheral` and
  `PricedGrammars.Classical.NonnegMatrix.PeripheralSimple`.
* The equivalence "primitive iff period one" gives no bound on the primitivity exponent: the
  exponent comes from an existence statement about submonoids of `ℕ`.
* Results are for irreducible matrices; the period of a reducible matrix is not studied, and
  `Matrix.IsPeriod` itself makes no claim of existence outside the irreducible case.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912). E. Seneta, *Non-negative Matrices and Markov
Chains*, 2nd ed., Springer (1981), §1.3 and §1.4.

## Tags

irreducible matrix, period, cyclic classes, imprimitive matrix, Frobenius

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Concatenating walks -/

/-- Walks concatenate: a walk of size `a` from `i` to `j` followed by one of
length `b` from `j` to `l` is a walk of size `a + b` from `i` to `l`.
Nonnegativity is what stops the intermediate sum cancelling. -/
theorem pow_add_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ} {i j l : n}
    (h1 : 0 < (A ^ a) i j) (h2 : 0 < (A ^ b) j l) : 0 < (A ^ (a + b)) i l := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos'
    (fun c _ => mul_nonneg (Matrix.pow_apply_nonneg hA a i c)
      (Matrix.pow_apply_nonneg hA b c l))
    ⟨j, Finset.mem_univ j, mul_pos h1 h2⟩

/-! ## The period -/

/-- `IsPeriod A i d`: `d` is **the period of `A` at `i`** — the greatest common divisor of the sizes
of the closed walks at `i`, the `k` with `0 < (A ^ k) i i`. The `greatest` field is what makes it a
gcd rather than merely a common divisor. -/
structure IsPeriod (A : Matrix n n ℝ) (i : n) (d : ℕ) : Prop where
  /-- The period is positive. -/
  pos : 0 < d
  /-- The period divides the length of every closed walk at `i`. -/
  dvd_of_apply_pos : ∀ k, 0 < (A ^ k) i i → d ∣ k
  /-- Every common divisor of those lengths divides the period. -/
  greatest : ∀ e, 0 < e → (∀ k, 0 < (A ^ k) i i → e ∣ k) → e ∣ d

/-- **The period is unique.** Two periods at the same coordinate divide each
other, so they are equal. -/
theorem IsPeriod.unique {A : Matrix n n ℝ} {i : n} {d e : ℕ}
    (hd : IsPeriod A i d) (he : IsPeriod A i e) : d = e :=
  Nat.dvd_antisymm (he.greatest d hd.pos hd.dvd_of_apply_pos)
    (hd.greatest e he.pos he.dvd_of_apply_pos)

/-- **The period exists.** Every coordinate of an irreducible matrix lies on a
closed walk, so the common divisors of the closed-walk lengths form a nonempty
set bounded by any one of those lengths; its greatest element is the period, and
it is a gcd because the least common multiple of two common divisors is again
one. -/
theorem exists_isPeriod {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) (i : n) :
    ∃ d, IsPeriod A i d := by
  classical
  obtain ⟨m, hm0, hm⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i i
  set P : ℕ → Prop := fun e => 0 < e ∧ ∀ k, 0 < (A ^ k) i i → e ∣ k with hPdef
  have hP1 : P 1 := ⟨one_pos, fun k _ => one_dvd k⟩
  have hbound : ∀ e, P e → e ≤ m := fun e he => Nat.le_of_dvd hm0 (he.2 m hm)
  have hdP : P (Nat.findGreatest P m) :=
    Nat.findGreatest_spec (Nat.one_le_iff_ne_zero.mpr hm0.ne') hP1
  refine ⟨Nat.findGreatest P m, hdP.1, hdP.2, fun e he hek => ?_⟩
  have hlcmP : P (Nat.lcm e (Nat.findGreatest P m)) :=
    ⟨Nat.lcm_pos he hdP.1, fun k hk => Nat.lcm_dvd (hek k hk) (hdP.2 k hk)⟩
  have hle : Nat.lcm e (Nat.findGreatest P m) ≤ Nat.findGreatest P m :=
    Nat.le_findGreatest (hbound _ hlcmP) hlcmP
  have hge : Nat.findGreatest P m ≤ Nat.lcm e (Nat.findGreatest P m) :=
    Nat.le_of_dvd hlcmP.1 (Nat.dvd_lcm_right _ _)
  have heq : Nat.lcm e (Nat.findGreatest P m) = Nat.findGreatest P m := le_antisymm hle hge
  exact heq ▸ Nat.dvd_lcm_left e (Nat.findGreatest P m)

/-- **The period is an invariant of the matrix, not of the coordinate.** Running a walk `i → j`, a
closed walk at `j`, and a walk `j → i` produces a closed walk at `i`, so the period at `i` divides
every closed-walk length at `j`; hence it divides the period at `j`, and symmetrically. Here `A` is
irreducible. -/
theorem IsPeriod.eq_of_isIrreducible {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i j : n} {d e : ℕ} (hi : IsPeriod A i d) (hj : IsPeriod A j e) : d = e := by
  have hA := hirr.nonneg
  have key : ∀ (x y : n) (p q : ℕ), IsPeriod A x p → IsPeriod A y q → p ∣ q := by
    intro x y p q hp hq
    obtain ⟨a, -, ha⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr x y
    obtain ⟨b, -, hb⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr y x
    have hab : p ∣ a + b := hp.dvd_of_apply_pos _ (pow_add_apply_pos hA ha hb)
    refine hq.greatest p hp.pos fun k hk => ?_
    have h1 : 0 < (A ^ (a + (k + b))) x x :=
      pow_add_apply_pos hA ha (pow_add_apply_pos hA hk hb)
    have h2 : p ∣ (a + b) + k := by
      have hrw : a + (k + b) = (a + b) + k := by omega
      exact hrw ▸ hp.dvd_of_apply_pos _ h1
    exact (Nat.dvd_add_right hab).mp h2
  exact Nat.dvd_antisymm (key i j d e hi hj) (key j i e d hj hi)

/-- **A primitive matrix has period one.** Beyond the primitivity threshold
every size is a closed-walk length, so two consecutive integers are, and the
period divides their difference. -/
theorem IsPeriod.eq_one_of_isPrimitive {A : Matrix n n ℝ} (hprim : Matrix.IsPrimitive A)
    {i : n} {d : ℕ} (hd : IsPeriod A i d) : d = 1 := by
  obtain ⟨k, -, hall⟩ := hprim.exists_pow_pos_of_le
  have h1 : d ∣ k := hd.dvd_of_apply_pos k (hall k le_rfl i i)
  have h2 : d ∣ k + 1 := hd.dvd_of_apply_pos (k + 1) (hall (k + 1) (by omega) i i)
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

/-! ## The cyclic classes -/

/-- `IsCyclicClassMap A i₀ d c`: the map `c` sends each coordinate to the residue mod `d` of the
length of any walk that reaches it from `i₀`. Such a map exists when `A` is irreducible and `d` is
the period (`Matrix.exists_isCyclicClassMap`); it also exists for any divisor of the period (e.g.
`d = 1`), so the predicate alone does not determine `d`. -/
def IsCyclicClassMap (A : Matrix n n ℝ) (i₀ : n) (d : ℕ) (c : n → ZMod d) : Prop :=
  ∀ (j : n) (k : ℕ), 0 < (A ^ k) i₀ j → ((k : ℕ) : ZMod d) = c j

/-- **The cyclic classes are well defined.** Any two walks from `i₀` to the same coordinate have
lengths congruent mod the period: append a return walk to `i₀` to both and compare the two closed
walks. Here `A` is irreducible. -/
theorem exists_isCyclicClassMap {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {d : ℕ} (hd : IsPeriod A i₀ d) :
    ∃ c : n → ZMod d, IsCyclicClassMap A i₀ d c := by
  classical
  have hA := hirr.nonneg
  have hwit : ∀ j : n, ∃ a : ℕ, 0 < (A ^ a) i₀ j := by
    intro j
    obtain ⟨a, -, ha⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i₀ j
    exact ⟨a, ha⟩
  choose a ha using hwit
  refine ⟨fun j => ((a j : ℕ) : ZMod d), fun j k hk => ?_⟩
  obtain ⟨b, -, hb⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr j i₀
  have h1 : d ∣ (a j + b) := hd.dvd_of_apply_pos _ (pow_add_apply_pos hA (ha j) hb)
  have h2 : d ∣ (k + b) := hd.dvd_of_apply_pos _ (pow_add_apply_pos hA hk hb)
  have e1 : ((a j : ℕ) : ZMod d) + ((b : ℕ) : ZMod d) = 0 := by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have e2 : ((k : ℕ) : ZMod d) + ((b : ℕ) : ZMod d) = 0 := by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h2
  linear_combination e2 - e1

/-- The base coordinate of a cyclic class map sits in class `0`. -/
theorem IsCyclicClassMap.base {A : Matrix n n ℝ} {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) : c i₀ = 0 := by
  have h := hc i₀ 0 (by rw [pow_zero, Matrix.one_apply, if_pos rfl]; exact one_pos)
  simpa using h.symm

/-- **A walk of size `m` shifts the class by `m`.** Here `A` is irreducible and `c` is a cyclic
class map for `A` from the base point `i₀`. -/
theorem IsCyclicClassMap.pow_apply_pos {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {d : ℕ} {c : n → ZMod d} (hc : IsCyclicClassMap A i₀ d c)
    {j j' : n} {m : ℕ} (h : 0 < (A ^ m) j j') : c j' = c j + (m : ZMod d) := by
  have hA := hirr.nonneg
  obtain ⟨a, -, ha⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i₀ j
  have hj : ((a : ℕ) : ZMod d) = c j := hc j a ha
  have hj' : ((a + m : ℕ) : ZMod d) = c j' := hc j' (a + m) (pow_add_apply_pos hA ha h)
  rw [Nat.cast_add, hj] at hj'
  exact hj'.symm

/-- **`A` shifts the class by one**: every edge out of class `r` lands in class `r + 1`. Here `A` is
irreducible and `c` is a cyclic class map for `A` from the base point `i₀`. -/
theorem IsCyclicClassMap.apply_pos {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {d : ℕ} {c : n → ZMod d} (hc : IsCyclicClassMap A i₀ d c)
    {j j' : n} (h : 0 < A j j') : c j' = c j + 1 := by
  have h1 : 0 < (A ^ 1) j j' := by rwa [pow_one]
  simpa using hc.pow_apply_pos hirr h1

/-- **Off-class entries of `A` vanish.** Here `A` is irreducible and `c` is a cyclic class map for
`A` from the base point `i₀`. -/
theorem IsCyclicClassMap.apply_eq_zero_of_ne {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {j j' : n} (hne : c j' ≠ c j + 1) : A j j' = 0 := by
  by_contra hcon
  exact hne (hc.apply_pos hirr (lt_of_le_of_ne (hirr.nonneg j j') (Ne.symm hcon)))

/-- **A walk whose length is divisible by the period stays inside its class.** Here `A` is
irreducible. -/
theorem IsCyclicClassMap.eq_of_pow_apply_pos_of_dvd {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {j j' : n} {m : ℕ} (hdvd : d ∣ m)
    (h : 0 < (A ^ m) j j') : c j' = c j := by
  have hm : ((m : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [hc.pow_apply_pos hirr h, hm, add_zero]

/-- **`A^h`, with `h` the period, is block diagonal for the cyclic partition**, and so is every
power of it: an entry joining two distinct classes vanishes whenever the exponent is a multiple of
the period. Here `A` is irreducible. -/
theorem IsCyclicClassMap.pow_apply_eq_zero_of_ne {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {j j' : n} {m : ℕ} (hdvd : d ∣ m)
    (hne : c j ≠ c j') : (A ^ m) j j' = 0 := by
  by_contra hcon
  have hpos : 0 < (A ^ m) j j' :=
    lt_of_le_of_ne (Matrix.pow_apply_nonneg hirr.nonneg m j j') (Ne.symm hcon)
  exact hne (hc.eq_of_pow_apply_pos_of_dvd hirr hdvd hpos).symm

/-! ## The classes as sets, and the degenerate case -/

open scoped Classical in
/-- The `r`-th **cyclic class**: the coordinates `j` with `c j = r`. When `c` is a cyclic class map
from `i₀` (`Matrix.IsCyclicClassMap`), every walk from `i₀` to such a `j` has length `≡ r` mod `d`.
-/
noncomputable def cyclicClass {d : ℕ} (c : n → ZMod d) (r : ZMod d) : Finset n :=
  Finset.univ.filter fun j => c j = r

omit [DecidableEq n] in
/-- Membership in a cyclic class is the value of the class map. -/
theorem mem_cyclicClass {d : ℕ} {c : n → ZMod d} {r : ZMod d} {j : n} :
    j ∈ cyclicClass c r ↔ c j = r := by
  classical
  simp [cyclicClass]

omit [DecidableEq n] in
/-- The cyclic classes are pairwise disjoint. -/
theorem cyclicClass_disjoint {d : ℕ} {c : n → ZMod d} {r s : ZMod d} (h : r ≠ s) :
    Disjoint (cyclicClass c r) (cyclicClass c s) := by
  classical
  refine Finset.disjoint_left.mpr fun j hj hj' => ?_
  rw [mem_cyclicClass] at hj hj'
  exact h (hj ▸ hj')

/-- **`A` maps the `r`-th class into the `(r+1)`-st.** Here `A` is irreducible and `c` is a cyclic
class map for `A` from the base point `i₀`. -/
theorem IsCyclicClassMap.mem_cyclicClass_succ {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {r : ZMod d} {j j' : n}
    (hj : j ∈ cyclicClass c r) (h : 0 < A j j') : j' ∈ cyclicClass c (r + 1) := by
  rw [mem_cyclicClass] at hj ⊢
  rw [hc.apply_pos hirr h, hj]

/-- **`A^m` preserves each class.** Here `A` is irreducible, `c` is a cyclic class map for `A` from
`i₀` with classes modulo `d`, and the walk length `m` is a multiple of `d`. -/
theorem IsCyclicClassMap.mem_cyclicClass_of_dvd {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {r : ZMod d} {j j' : n} {m : ℕ} (hdvd : d ∣ m)
    (hj : j ∈ cyclicClass c r) (h : 0 < (A ^ m) j j') : j' ∈ cyclicClass c r := by
  rw [mem_cyclicClass] at hj ⊢
  rw [hc.eq_of_pow_apply_pos_of_dvd hirr hdvd h, hj]

omit [Fintype n] [DecidableEq n] in
/-- **The partition is trivial when the period is one.** `ZMod 1` is a subsingleton, so every map to
it is constant: all coordinates lie in the single class `0` and the cyclic theory says nothing. (For
an irreducible matrix of period `h > 1` the partition has `h` nonempty classes:
`Matrix.cyclicClass_nonempty`.) -/
theorem subsingleton_cyclicClass_of_isPeriod_one (c : n → ZMod 1) (j j' : n) : c j = c j' :=
  Subsingleton.elim _ _

omit [DecidableEq n] in
/-- At period one the single class is everything. A primitive matrix has period one
(`Matrix.IsPeriod.eq_one_of_isPrimitive`). -/
theorem cyclicClass_eq_univ_of_isPeriod_one (c : n → ZMod 1) (r : ZMod 1) :
    cyclicClass c r = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun j => ?_
  rw [mem_cyclicClass]
  exact Subsingleton.elim _ _

/-! ## There are exactly `h` classes -/

/-- **A walk can be cut anywhere.** A walk of size `m` from `i` to `j` passes, at time `t`, through
some coordinate reachable from `i` in `t` steps and reaching `j` in `m − t`. Here `A` is entrywise
nonnegative. -/
theorem exists_mid_of_pow_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {m t : ℕ} (ht : t ≤ m) {i j : n} (h : 0 < (A ^ m) i j) :
    ∃ v, 0 < (A ^ t) i v ∧ 0 < (A ^ (m - t)) v j := by
  have hm : t + (m - t) = m := by omega
  have hsplit : (A ^ m) i j = ∑ v, (A ^ t) i v * (A ^ (m - t)) v j := by
    rw [← Matrix.mul_apply, ← pow_add, hm]
  rw [hsplit] at h
  obtain ⟨v, -, hv⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun v _ =>
      mul_nonneg (Matrix.pow_apply_nonneg hA t i v)
        (Matrix.pow_apply_nonneg hA (m - t) v j)).mp h
  refine ⟨v, ?_, ?_⟩
  · rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA t i v) with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hv; exact absurd hv (lt_irrefl 0)
  · rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA (m - t) v j) with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hv; exact absurd hv (lt_irrefl 0)

/-- **Every residue class is occupied.** Walking around a closed walk at `i₀` visits, at time `t`, a
coordinate of class `t`; a closed walk has length a positive multiple of the period, so every
residue occurs. Hence the cyclic partition has exactly as many nonempty parts as the period. Here
`A` is irreducible. -/
protected theorem IsCyclicClassMap.surjective {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {d : ℕ} {c : n → ZMod d} (hd : IsPeriod A i₀ d)
    (hc : IsCyclicClassMap A i₀ d c) : Function.Surjective c := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  intro r
  obtain ⟨m, hm0, hm⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i₀ i₀
  have hdm : d ∣ m := hd.dvd_of_apply_pos m hm
  have hdle : d ≤ m := Nat.le_of_dvd hm0 hdm
  have hrlt : r.val < d := ZMod.val_lt r
  obtain ⟨v, hv, -⟩ := exists_mid_of_pow_apply_pos hirr.nonneg (t := r.val)
    (by omega) hm
  refine ⟨v, ?_⟩
  have := hc v r.val hv
  rw [← this, ZMod.natCast_zmod_val]

/-- Every cyclic class is nonempty. Here `A` is irreducible, `d` is its period at `i₀` and `c` is a
cyclic class map for `A` from `i₀`. -/
theorem cyclicClass_nonempty {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    {i₀ : n} {d : ℕ} {c : n → ZMod d} (hd : IsPeriod A i₀ d)
    (hc : IsCyclicClassMap A i₀ d c) (r : ZMod d) : (cyclicClass c r).Nonempty := by
  obtain ⟨j, hj⟩ := hc.surjective hirr hd r
  exact ⟨j, mem_cyclicClass.mpr hj⟩

/-! ## The diagonal blocks of `A ^ h` -/

/-- **Each class is strongly connected under `A^h`.** Any walk between two coordinates of the same
class has length divisible by `h`, so it *is* a walk of `A^h`. The diagonal blocks of `A^h` are
therefore irreducible. Here `A` is irreducible and the classes are those of a cyclic class map into
`ZMod h`. -/
theorem IsCyclicClassMap.exists_pow_pow_apply_pos {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hc : IsCyclicClassMap A i₀ d c) {j j' : n}
    (hcls : c j = c j') : ∃ k, 0 < k ∧ 0 < ((A ^ d) ^ k) j j' := by
  obtain ⟨m, hm0, hm⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr j j'
  have hshift : c j' = c j + (m : ZMod d) := hc.pow_apply_pos hirr hm
  have hzero : ((m : ℕ) : ZMod d) = 0 := by
    rw [hcls] at hshift
    linear_combination -hshift
  have hdm : d ∣ m := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  obtain ⟨k, rfl⟩ := hdm
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm0
    · exact hk
  refine ⟨k, hk0, ?_⟩
  rw [← pow_mul]
  exact hm

/-- **The diagonal blocks of `A^h` are aperiodic**: where `h` is the period of `A` at a coordinate,
the period of `A^h` there is `1`. Together with `Matrix.IsCyclicClassMap.exists_pow_pow_apply_pos`
this says, for irreducible `A`, that each block is irreducible with period one; primitivity of the
blocks is `Matrix.IsCyclicClassMap.exists_pow_pow_apply_pos_of_le`. -/
theorem IsPeriod.pow_period_eq_one {A : Matrix n n ℝ} {j : n} {d : ℕ}
    (hj : IsPeriod A j d) : IsPeriod (A ^ d) j 1 := by
  refine ⟨one_pos, fun k _ => one_dvd k, fun e he hek => ?_⟩
  have hcommon : ∀ m, 0 < (A ^ m) j j → d * e ∣ m := by
    intro m hm
    obtain ⟨k, rfl⟩ := hj.dvd_of_apply_pos m hm
    have hk : 0 < ((A ^ d) ^ k) j j := by rwa [← pow_mul]
    exact Nat.mul_dvd_mul_left d (hek k hk)
  have hdvd : d * e ∣ d := hj.greatest (d * e) (Nat.mul_pos hj.pos he) hcommon
  have hle : d * e ≤ d := Nat.le_of_dvd hj.pos hdvd
  have hd1 : d * e ≤ d * 1 := by omega
  have he1 : e ≤ 1 := Nat.le_of_mul_le_mul_left hd1 hj.pos
  exact Nat.dvd_one.mpr (by omega)

/-- **The period, packaged.** For an irreducible matrix the period is a
well-defined invariant and it organises the coordinates into `h` nonempty classes that `A`
shifts cyclically and every power `A^m` with `h ∣ m` preserves. That it is `1` exactly on the
primitive matrices is `Matrix.isPrimitive_iff_isPeriod_one`. -/
theorem exists_period_and_classes {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A)
    (i₀ : n) :
    ∃ (d : ℕ) (c : n → ZMod d), 0 < d ∧ IsPeriod A i₀ d ∧ IsCyclicClassMap A i₀ d c ∧
      Function.Surjective c ∧
      (∀ j j', 0 < A j j' → c j' = c j + 1) ∧
      (∀ j j' (m : ℕ), d ∣ m → c j ≠ c j' → (A ^ m) j j' = 0) := by
  obtain ⟨d, hd⟩ := exists_isPeriod hirr i₀
  obtain ⟨c, hc⟩ := exists_isCyclicClassMap hirr hd
  exact ⟨d, c, hd.pos, hd, hc, hc.surjective hirr hd,
    fun j j' h => hc.apply_pos hirr h,
    fun j j' m hdvd hne => hc.pow_apply_eq_zero_of_ne hirr hdvd hne⟩

/-- **The period is transpose-invariant**: reversing every edge of the digraph
reverses its closed walks but not their lengths. -/
protected theorem IsPeriod.transpose {A : Matrix n n ℝ} {i : n} {d : ℕ} (hd : IsPeriod A i d) :
    IsPeriod Aᵀ i d := by
  have hentry : ∀ k : ℕ, (Aᵀ ^ k) i i = (A ^ k) i i := by
    intro k
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  refine ⟨hd.pos, fun k hk => hd.dvd_of_apply_pos k (by rwa [hentry] at hk),
    fun e he hek => hd.greatest e he fun k hk => hek k (by rwa [hentry])⟩

/-- **Primitivity implies irreducibility with period one.** The converse, on a nonempty index
type, is `Matrix.isPrimitive_of_isPeriod_one`. -/
theorem IsPrimitive.isIrreducible_and_isPeriod_one {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) (i : n) :
    Matrix.IsIrreducible A ∧ IsPeriod A i 1 := by
  refine ⟨hprim.isIrreducible, ?_⟩
  obtain ⟨d, hd⟩ := exists_isPeriod hprim.isIrreducible i
  exact (hd.eq_one_of_isPrimitive hprim) ▸ hd

/-! ## Aperiodicity implies primitivity

The one genuinely numerical input is mathlib's
`Nat.exists_mem_closure_of_ge`: an additive submonoid of `ℕ` contains every
sufficiently large multiple of its gcd. The set of closed-walk lengths at a
coordinate *is* such a submonoid — it contains `0` and is closed under
concatenation — so period one makes every large length a closed-walk length. -/

/-- The set of closed-walk lengths at `i`. It contains `0` and, when `A` is entrywise nonnegative,
is closed under addition (`Matrix.add_mem_returnSet`), so it is then an additive submonoid of `ℕ`.
The period, where there is one, is its gcd. -/
def returnSet (A : Matrix n n ℝ) (i : n) : Set ℕ := {k | 0 < (A ^ k) i i}

/-- Membership in the return set is positivity of that diagonal entry. -/
theorem mem_returnSet {A : Matrix n n ℝ} {i : n} {k : ℕ} :
    k ∈ returnSet A i ↔ 0 < (A ^ k) i i := Iff.rfl

/-- The empty walk is a return, so `0` always belongs to the return set. -/
theorem zero_mem_returnSet (A : Matrix n n ℝ) (i : n) : 0 ∈ returnSet A i := by
  rw [mem_returnSet, pow_zero, Matrix.one_apply, if_pos rfl]
  exact one_pos

/-- Return lengths add: concatenating two closed walks at `i` gives a third. Here `A` is entrywise
nonnegative. -/
theorem add_mem_returnSet {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i : n} {a b : ℕ}
    (ha : a ∈ returnSet A i) (hb : b ∈ returnSet A i) : a + b ∈ returnSet A i :=
  pow_add_apply_pos hA ha hb

/-- Membership in the additive closure of the closed-walk lengths is membership in the closed-walk
lengths: the set is already a submonoid. Here `A` is entrywise nonnegative. -/
theorem mem_returnSet_of_mem_closure {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i : n}
    {m : ℕ} (h : m ∈ AddSubmonoid.closure (returnSet A i)) : m ∈ returnSet A i := by
  refine AddSubmonoid.closure_induction (fun x hx => hx) (zero_mem_returnSet A i)
    (fun x y _ _ hx hy => add_mem_returnSet hA hx hy) h

/-- At period one the gcd of the closed-walk lengths is one. -/
theorem setGcd_returnSet_eq_one {A : Matrix n n ℝ} {i : n} (h1 : IsPeriod A i 1) :
    Nat.setGcd (returnSet A i) = 1 := by
  have hne : Nat.setGcd (returnSet A i) ≠ 0 := by
    intro h0
    have hsub : returnSet A i ⊆ {0} := Nat.setGcd_eq_zero_iff.mp h0
    have h2 : (2 : ℕ) ∣ 1 :=
      h1.greatest 2 (by norm_num) fun k hk => by
        have hk0 : k = 0 := hsub (mem_returnSet.mpr hk)
        simp [hk0]
    norm_num at h2
  exact Nat.dvd_one.mp
    (h1.greatest _ (Nat.pos_of_ne_zero hne) fun k hk =>
      Nat.setGcd_dvd_of_mem (mem_returnSet.mpr hk))

/-- **Period one makes every large length a closed-walk length.** Here `A` is entrywise nonnegative.
-/
theorem exists_pow_apply_pos_diag_of_isPeriod_one {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {i : n} (h1 : IsPeriod A i 1) :
    ∃ N, ∀ m, N ≤ m → 0 < (A ^ m) i i := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (returnSet A i)
  refine ⟨N, fun m hm => ?_⟩
  refine mem_returnSet_of_mem_closure hA (hN m hm ?_)
  rw [setGcd_returnSet_eq_one h1]
  exact one_dvd m

/-- **Aperiodicity implies primitivity.** An irreducible matrix of period one is
primitive: closed walks of every large length exist at each coordinate, and the
diameter bound of `PricedGrammars.Classical.NonnegMatrix.Wielandt` attaches a short walk to
any target.

Together with `Matrix.IsPeriod.eq_one_of_isPrimitive` this is the classical
characterization of primitivity among irreducible matrices. The exponent
produced is *not* effective — it is inherited from
`Nat.exists_mem_closure_of_ge`, which is an existence statement — so this does
not give Wielandt's bound. -/
theorem isPrimitive_of_isPeriod_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} (h1 : IsPeriod A i₀ 1) :
    Matrix.IsPrimitive A := by
  classical
  have hA := hirr.nonneg
  -- period one at every coordinate
  have hper : ∀ i : n, IsPeriod A i 1 := by
    intro i
    obtain ⟨e, he⟩ := exists_isPeriod hirr i
    have hei : e = 1 := he.eq_of_isIrreducible hirr h1
    exact hei ▸ he
  have hstep : ∀ i : n, ∃ N, ∀ m, N ≤ m → 0 < (A ^ m) i i :=
    fun i => exists_pow_apply_pos_diag_of_isPeriod_one hA (hper i)
  choose N hN using hstep
  set K : ℕ := (Finset.univ.sup N) + (Fintype.card n - 1) + 1 with hK
  refine ⟨hA, K, by omega, fun i j => ?_⟩
  obtain ⟨a, ha, hapos⟩ := Matrix.exists_pow_apply_pos_le_card_sub_one hirr i j
  have hNi : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  have hsplit : (K - a) + a = K := by omega
  have hdiag : 0 < (A ^ (K - a)) i i := hN i (K - a) (by omega)
  exact hsplit ▸ pow_add_apply_pos hA hdiag hapos

/-- **The characterization of primitivity.** Here `A` is irreducible. -/
theorem isPrimitive_iff_isPeriod_one [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i₀ : n) :
    Matrix.IsPrimitive A ↔ IsPeriod A i₀ 1 :=
  ⟨fun hprim => (hprim.isIrreducible_and_isPeriod_one i₀).2,
    fun h1 => isPrimitive_of_isPeriod_one hirr h1⟩

/-! ## The diagonal blocks of `A ^ h` are primitive -/

/-- **The diagonal blocks of `A^h` are primitive**, stated entrywise as this
library states block-diagonality: past one exponent, every power of `A^h` is
strictly positive between any two coordinates of the same class.

With `Matrix.IsCyclicClassMap.pow_apply_eq_zero_of_ne` — which kills every entry *between* classes —
this is the Frobenius block decomposition of an irreducible matrix, minus only the reindexing that
would write it as a block matrix. Here `A` is irreducible, `h` is its period and the classes are
those of a cyclic class map. -/
theorem IsCyclicClassMap.exists_pow_pow_apply_pos_of_le {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {d : ℕ} {c : n → ZMod d}
    (hd : IsPeriod A i₀ d) (hc : IsCyclicClassMap A i₀ d c) :
    ∃ K, ∀ m, K ≤ m → ∀ j j', c j = c j' → 0 < ((A ^ d) ^ m) j j' := by
  classical
  have hA := hirr.nonneg
  have hAd : ∀ x y : n, 0 ≤ (A ^ d) x y := Matrix.pow_apply_nonneg hA d
  -- the period of `A ^ d` is one at every coordinate
  have hper : ∀ j : n, IsPeriod (A ^ d) j 1 := by
    intro j
    obtain ⟨e, he⟩ := exists_isPeriod hirr j
    have : e = d := he.eq_of_isIrreducible hirr hd
    exact this ▸ he.pow_period_eq_one
  have hstep : ∀ j : n, ∃ N, ∀ m, N ≤ m → 0 < (((A ^ d)) ^ m) j j :=
    fun j => exists_pow_apply_pos_diag_of_isPeriod_one hAd (hper j)
  choose N hN using hstep
  -- a connecting exponent for each same-class pair
  have hconn : ∀ p : n × n, ∃ k, c p.1 = c p.2 → 0 < k ∧ 0 < ((A ^ d) ^ k) p.1 p.2 := by
    intro p
    by_cases h : c p.1 = c p.2
    · obtain ⟨k, hk0, hk⟩ := hc.exists_pow_pow_apply_pos hirr h
      exact ⟨k, fun _ => ⟨hk0, hk⟩⟩
    · exact ⟨0, fun hh => absurd hh h⟩
  choose k hk using hconn
  refine ⟨(Finset.univ.sup N) + (Finset.univ.sup k), fun m hm j j' hcls => ?_⟩
  obtain ⟨hk0, hkpos⟩ := hk (j, j') hcls
  have hNj : N j ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ j)
  have hkle : k (j, j') ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ (j, j'))
  have hsplit : (m - k (j, j')) + k (j, j') = m := by omega
  have hdiag : 0 < ((A ^ d) ^ (m - k (j, j'))) j j := hN j _ (by omega)
  exact hsplit ▸ pow_add_apply_pos hAd hdiag hkpos

end Matrix
