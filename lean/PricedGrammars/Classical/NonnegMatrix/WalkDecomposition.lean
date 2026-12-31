/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
import PricedGrammars.Classical.NonnegMatrix.Wielandt


/-!
# Walks, the pigeonhole, and a bounded certificate for the period

`PricedGrammars.Classical.NonnegMatrix.Cyclic` defines the period of an irreducible matrix
as the gcd of **all** closed-walk lengths at a coordinate, an infinite set. This file shows that
for an irreducible matrix on a nonempty finite index type the period is already determined by the
closed walks of length at most `3 · card n`.

## Main definitions

* `Matrix.boundedReturns A i₀ B` — the closed-walk lengths at `i₀` that are
  positive and at most `B`.

## Main results

* `Matrix.exists_walk`, `Matrix.pow_apply_pos_of_walk` — for a nonnegative matrix, a positive
  entry of `A^k` is a walk of size `k` along positive entries, and conversely every sub-walk
  gives a positive power entry.
* `Matrix.exists_cycle_split` — **the pigeonhole**: for a nonnegative matrix and
  `k > card n`, a positive entry of `A^k` yields a closed walk of size `ℓ ≤ card n` at some
  coordinate and a positive entry of `A^(k − ℓ)` between the same endpoints.
* `Matrix.isPeriod_gcd_boundedReturns` — **the bounded certificate**: for `Matrix.IsIrreducible A`
  on a nonempty index type, the gcd of the closed walks of length at most `3 · card n` at `i₀`
  is the period.
* `Matrix.IsPeriod.gcd_boundedReturns` — hence it equals `h` for any `h` with
  `Matrix.IsPeriod A i₀ h`.

## Modeling decisions

* A walk of size `k` is a function `w : ℕ → n` with `w 0 = i`, `w k = j` and
  `0 < A (w t) (w (t + 1))` for `t < k`; values beyond `k` are unconstrained.
* A closed walk of size `k` at `i₀` is `0 < (A ^ k) i₀ i₀`; the bounded return set keeps only
  positive lengths at most `B`, so it is a `Finset ℕ` and its gcd is `Finset.gcd` with `id`.
* The period is the predicate `Matrix.IsPeriod` of
  `PricedGrammars.Classical.NonnegMatrix.Cyclic`, and the certificate is stated as that
  predicate holding of the computed gcd.

## Scope

* The constant `3` is what the transport argument gives; it is not claimed sharp. Sharpness of
  the pigeonhole's `ℓ ≤ card n` is not proved: the example in the file only checks that the
  `3`-cycle has `(A ^ 2) i i = 0` on three coordinates.
* The certificate is stated for irreducible matrices only.
* No algorithm or complexity statement is made; the result is a bound on which lengths suffice.

## Implementation notes

A positive entry of `A^k` is unfolded into a walk (`Matrix.exists_walk`). If `k > card n` the
first `card n + 1` vertices cannot be distinct, which yields a cycle of length at most `card n`
to excise (`Matrix.exists_cycle_split`). The cycle is transported to the base coordinate by a
path out (`≤ card n − 1`) and a path back (`≤ card n − 1`), so the gcd of the bounded return set
divides its length, and strong induction on `k` concludes. Mathlib's
`Matrix.pow_apply_pos_iff_nonempty_path` gives a `Quiver.Path` instead; building the vertex
sequence directly from the powers gives indexed access to the vertices, which the pigeonhole
needs.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950).
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981),
§1.1.

## Tags

nonnegative matrix, walk, cycle, pigeonhole, period

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Walks -/

/-- **A positive power entry is a walk.** Here `A` is entrywise nonnegative. -/
theorem exists_walk {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ (k : ℕ) (i j : n), 0 < (A ^ k) i j →
      ∃ w : ℕ → n, w 0 = i ∧ w k = j ∧ ∀ t, t < k → 0 < A (w t) (w (t + 1)) := by
  intro k
  induction k with
  | zero =>
      intro i j h
      rw [pow_zero, Matrix.one_apply] at h
      by_cases hij : i = j
      · exact ⟨fun _ => i, rfl, hij, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      · rw [if_neg hij] at h
        exact absurd h (lt_irrefl 0)
  | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ :=
        (Finset.sum_pos_iff_of_nonneg fun l _ =>
          mul_nonneg (Matrix.pow_apply_nonneg hA k i l) (hA l j)).mp h
      have h1 : 0 < (A ^ k) i l := by
        rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hA k i l) with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hl; exact absurd hl (lt_irrefl 0)
      have h2 : 0 < A l j := by
        rcases lt_or_eq_of_le (hA l j) with h' | h'
        · exact h'
        · rw [← h', mul_zero] at hl; exact absurd hl (lt_irrefl 0)
      obtain ⟨w, hw0, hwk, hstep⟩ := ih i l h1
      refine ⟨fun t => if t ≤ k then w t else j, ?_, ?_, ?_⟩
      · change (if 0 ≤ k then w 0 else j) = i
        rw [if_pos (Nat.zero_le k), hw0]
      · change (if k + 1 ≤ k then w (k + 1) else j) = j
        rw [if_neg (by omega)]
      · intro t ht
        change 0 < A (if t ≤ k then w t else j) (if t + 1 ≤ k then w (t + 1) else j)
        by_cases htk : t < k
        · rw [if_pos (by omega : t ≤ k), if_pos (by omega : t + 1 ≤ k)]
          exact hstep t htk
        · have hteq : t = k := by omega
          rw [if_pos (by omega : t ≤ k), if_neg (by omega : ¬ (t + 1 ≤ k)), hteq, hwk]
          exact h2

/-- **A walk gives back positive power entries**, for every sub-walk. Here `A` is entrywise
nonnegative. -/
theorem pow_apply_pos_of_walk {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {w : ℕ → n}
    {k : ℕ} (hw : ∀ t, t < k → 0 < A (w t) (w (t + 1))) :
    ∀ (d a : ℕ), a + d ≤ k → 0 < (A ^ d) (w a) (w (a + d)) := by
  intro d
  induction d with
  | zero =>
      intro a _
      rw [Nat.add_zero, pow_zero, Matrix.one_apply, if_pos rfl]
      exact one_pos
  | succ d ih =>
      intro a ha
      have hstep : 0 < A (w (a + d)) (w (a + d + 1)) := hw (a + d) (by omega)
      have hprev : 0 < (A ^ d) (w a) (w (a + d)) := ih a (by omega)
      have hone : 0 < (A ^ 1) (w (a + d)) (w (a + d + 1)) := by rwa [pow_one]
      have := pow_add_apply_pos hA hprev hone
      rw [show a + (d + 1) = a + d + 1 from by omega]
      simpa using this

/-! ## The pigeonhole -/

/-- **Excising a short cycle.** A walk longer than `card n` repeats a vertex within its first
`card n + 1` steps, so it contains a cycle of length at most `card n` which can be cut out, leaving
a walk of size `k − ℓ` between the same endpoints. Here `A` is entrywise nonnegative. -/
theorem exists_cycle_split {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : Fintype.card n < k) {i j : n} (h : 0 < (A ^ k) i j) :
    ∃ (v : n) (ℓ : ℕ), 0 < ℓ ∧ ℓ ≤ Fintype.card n ∧ 0 < (A ^ ℓ) v v ∧
      0 < (A ^ (k - ℓ)) i j := by
  classical
  obtain ⟨w, hw0, hwk, hstep⟩ := exists_walk hA k i j h
  have hcard : Fintype.card n < Fintype.card (Fin (Fintype.card n + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨x, y, hxy, hval⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card n + 1) => w t.val) hcard
  -- order the two indices
  obtain ⟨a, b, hab, hwab⟩ : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card n ∧ w a = w b := by
    rcases lt_or_gt_of_ne (fun hh => hxy (Fin.ext hh) : x.val ≠ y.val) with hlt | hlt
    · exact ⟨x.val, y.val, hlt, by omega, hval⟩
    · exact ⟨y.val, x.val, hlt, by omega, hval.symm⟩
  obtain ⟨hble, hweq⟩ := hwab
  refine ⟨w a, b - a, by omega, by omega, ?_, ?_⟩
  · have := pow_apply_pos_of_walk hA hstep (b - a) a (by omega)
    rw [show a + (b - a) = b from by omega] at this
    rwa [← hweq] at this
  · have h1 : 0 < (A ^ a) (w 0) (w (0 + a)) := pow_apply_pos_of_walk hA hstep a 0 (by omega)
    have h2 : 0 < (A ^ (k - b)) (w b) (w (b + (k - b))) :=
      pow_apply_pos_of_walk hA hstep (k - b) b (by omega)
    rw [Nat.zero_add] at h1
    rw [show b + (k - b) = k from by omega] at h2
    rw [hw0] at h1
    rw [hwk] at h2
    rw [← hweq] at h2
    have := pow_add_apply_pos hA h1 h2
    rwa [show a + (k - b) = k - (b - a) from by omega] at this

/-- An illustration for the bound `l ≤ card n` in `Matrix.exists_cycle_split`: the
bare `3`-cycle has no closed walk of size `2` at any coordinate. -/
example (i : Fin 3) : ((!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2) i i = 0 := by
  fin_cases i <;>
    · rw [pow_two, Matrix.mul_apply]
      norm_num [Fin.sum_univ_succ]

/-! ## The bounded return set -/

open scoped Classical in
/-- The closed-walk lengths at `i₀` that are positive and at most `B`. -/
noncomputable def boundedReturns (A : Matrix n n ℝ) (i₀ : n) (B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter fun k => 0 < k ∧ 0 < (A ^ k) i₀ i₀

/-- Membership in the bounded return set: a closed walk at `i₀` of positive length
at most `B`. -/
theorem mem_boundedReturns {A : Matrix n n ℝ} {i₀ : n} {B k : ℕ} :
    k ∈ boundedReturns A i₀ B ↔ k ≤ B ∧ 0 < k ∧ 0 < (A ^ k) i₀ i₀ := by
  classical
  simp [boundedReturns]

/-- **The bounded certificate.** The gcd of the closed walks at `i₀` of length at most `3 · card n`
*is* the period: the infinite return set contributes nothing beyond that range. The route is
excision of short cycles (`Matrix.exists_cycle_split`). Here `A` is irreducible. -/
theorem isPeriod_gcd_boundedReturns [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (i₀ : n) :
    IsPeriod A i₀ ((boundedReturns A i₀ (3 * Fintype.card n)).gcd id) := by
  classical
  have hA := hirr.nonneg
  set B := 3 * Fintype.card n with hB
  set S := boundedReturns A i₀ B with hS
  set d := S.gcd id with hd
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  -- the girth witness makes `S` nonempty
  obtain ⟨k₀, hk₀0, hk₀n, hk₀⟩ := exists_pow_apply_pos_diag_le_card hirr i₀
  have hk₀S : k₀ ∈ S := mem_boundedReturns.mpr ⟨by omega, hk₀0, hk₀⟩
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      have := Finset.gcd_eq_zero_iff.mp h0 k₀ hk₀S
      simp only [id] at this
      omega
    · exact h0
  -- membership gives divisibility
  have hmemdvd : ∀ k, k ≤ B → 0 < k → 0 < (A ^ k) i₀ i₀ → d ∣ k := by
    intro k hkB hk0 hk
    have := Finset.gcd_dvd (f := id) (mem_boundedReturns.mpr ⟨hkB, hk0, hk⟩)
    simpa using this
  -- a cycle anywhere is divisible, by transporting it to `i₀`
  have hcycle : ∀ (v : n) (l : ℕ), 0 < l → l ≤ Fintype.card n → 0 < (A ^ l) v v → d ∣ l := by
    intro v l hl0 hln hlv
    obtain ⟨p, hp, hppos⟩ := exists_pow_apply_pos_le_card_sub_one hirr i₀ v
    obtain ⟨q, hq, hqpos⟩ := exists_pow_apply_pos_le_card_sub_one hirr v i₀
    by_cases hpq : 0 < p + q
    · have h1 : 0 < (A ^ (p + q)) i₀ i₀ := pow_add_apply_pos hA hppos hqpos
      have h2 : 0 < (A ^ (p + l + q)) i₀ i₀ := by
        have := pow_add_apply_pos hA (pow_add_apply_pos hA hppos hlv) hqpos
        rwa [show p + l + q = p + l + q from rfl] at this
      have d1 : d ∣ p + q := hmemdvd _ (by omega) hpq h1
      have d2 : d ∣ p + l + q := hmemdvd _ (by omega) (by omega) h2
      have : d ∣ (p + l + q) - (p + q) := Nat.dvd_sub d2 d1
      rwa [show p + l + q - (p + q) = l from by omega] at this
    · have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      rw [hp0, pow_zero, Matrix.one_apply] at hppos
      by_cases hiv : i₀ = v
      · subst hiv
        exact hmemdvd l (by omega) hl0 hlv
      · rw [if_neg hiv] at hppos
        exact absurd hppos (lt_irrefl 0)
  -- strong induction on the length of a closed walk
  have key : ∀ k, 0 < (A ^ k) i₀ i₀ → d ∣ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact dvd_zero d
        rcases Nat.lt_or_ge B k with hgt | hle
        swap
        · exact hmemdvd k hle hk0 hk
        · obtain ⟨v, l, hl0, hln, hlv, hrest⟩ :=
            exists_cycle_split hA (by omega : Fintype.card n < k) hk
          have hdl : d ∣ l := hcycle v l hl0 hln hlv
          have hdk : d ∣ k - l := ih (k - l) (by omega) hrest
          have : d ∣ (k - l) + l := Nat.dvd_add hdk hdl
          rwa [show k - l + l = k from by omega] at this
  refine ⟨hdpos, key, fun e he hek => ?_⟩
  refine Finset.dvd_gcd fun b hb => ?_
  simp only [id]
  exact hek b (mem_boundedReturns.mp hb).2.2

/-- **The bounded return set has the period as its gcd.** Here `A` is irreducible. -/
theorem IsPeriod.gcd_boundedReturns [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i₀ : n} {h : ℕ} (hper : IsPeriod A i₀ h) :
    (boundedReturns A i₀ (3 * Fintype.card n)).gcd id = h :=
  IsPeriod.unique (isPeriod_gcd_boundedReturns hirr i₀) hper

end Matrix
