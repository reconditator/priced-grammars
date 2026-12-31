/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition
import PricedGrammars.Classical.NonnegMatrix.Wielandt

/-!
# Wielandt's exponent

`PricedGrammars.Classical.NonnegMatrix.WielandtExponent` proves that a primitive matrix is
entrywise positive at every exponent `≥ (card n − 1) · (3 · card n + 2)`. This file proves, for a
primitive matrix on a nonempty index type, the bound

  `A^((card n − 1)² + 1) > 0`,

which is Wielandt's theorem, and a girth-refined form of it. The exponent is classically sharp;
its sharpness is not a theorem of this file.

## Main definitions

* `Matrix.girth` — the length of the shortest closed walk of the digraph (`0` when there is
  none).

## Main results

* `Matrix.girth_spec`, `Matrix.girth_le_card` — for an irreducible matrix the girth is positive,
  attained, and at most `card n`.
* `Matrix.girth_lt_card` — for a primitive matrix on `card n ≥ 2` coordinates the girth is at most
  `card n − 1`.
* `Matrix.exists_pow_apply_pos_mem` — the reach-the-set bound: in an irreducible matrix every
  coordinate reaches a nonempty set `S` in at most `card n − card S` steps.
* `Matrix.pow_card_sub_one_pos_of_diag_pos_row` — an irreducible matrix with a positive diagonal
  entry at `i` has row `i` of `A^(card n − 1)` positive.
* `Matrix.IsPrimitive.pow` — every positive power of a primitive matrix is primitive.
* `Matrix.pow_apply_pos_of_girth` — the girth-refined exponent: a primitive matrix on
  `card n ≥ 2` coordinates is entrywise positive at every `m ≥ card n + girth A · (card n − 2)`.
* `Matrix.pow_wielandt_pos`, `Matrix.pow_wielandt_pos_of_le` — **Wielandt's exponent** for a
  primitive matrix on a nonempty index type, and every larger exponent.
* `Matrix.isPrimitive_iff_pow_wielandt_pos` — for a nonnegative matrix on a nonempty index type,
  primitivity is positivity of `A^((card n − 1)² + 1)`.

## Modeling decisions

* The girth is `sInf` of the positive lengths `ℓ` with `0 < (A ^ ℓ) v v` for some `v`; the junk
  value `0` occurs only when there is no closed walk, which irreducibility excludes.
* The shortest cycle is kept as a periodic map `ℕ → n` (`Matrix.exists_girth_walk`) rather than as
  a `Finset`, so that a walk can follow it for any number of steps.
* Walks and positivity are entrywise statements about powers, as in
  `PricedGrammars.Classical.NonnegMatrix.WalkDecomposition`.

## Scope

* Sharpness of `(card n − 1)² + 1` is not proved: no matrix attaining it and no extremal family
  is formalised.
* The girth-refined exponent is stated for `card n ≥ 2`; the case `card n = 1` is covered by
  `Matrix.pow_wielandt_pos`, `Matrix.pow_wielandt_pos_of_le` and
  `Matrix.isPrimitive_iff_pow_wielandt_pos`, which carry no `card n ≥ 2` hypothesis.
* The results concern primitive matrices (the girth facts, irreducible ones); imprimitive
  irreducible matrices have no positive power and are not treated. That `Matrix.girth_lt_card`
  fails without primitivity is illustrated by the `3`-cycle example, which checks only that it
  has no closed walk of size `1` or `2`; its irreducibility is not proved there.

## Implementation notes

Write `N = card n` and `s = girth A`. If `s = N` every closed-walk length at a girth coordinate is a
multiple of `N` (`Matrix.card_dvd_of_pow_diag_pos_of_girth_eq`), so the period is `N` and, for
`N ≥ 2`, a primitive matrix has `s ≤ N − 1`. From any `i`, the girth cycle is reached in at most
`N − s` steps; a walk that then follows the cycle sits on one of its coordinates at every later
time, and from there `A^s`, which is primitive, reaches every `j` in `s·(N − 1)` steps by the
row-local diagonal bound. The threshold `N + s(N − 2)` never exceeds `(N − 1)² + 1` since
`s ≤ N − 1`.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648.

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981,
Theorem 2.9.

R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, §8.5.

## Tags

primitive matrix, Wielandt exponent, girth, digraph

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The girth -/

/-- The **girth** of a matrix: the length of the shortest closed walk in its
digraph, that is the least `ℓ > 0` for which some coordinate satisfies
`0 < (A^ℓ) v v`. It is `0` when there is no closed walk at all, a case the
irreducible hypotheses below exclude. -/
noncomputable def girth (A : Matrix n n ℝ) : ℕ :=
  sInf {ℓ : ℕ | 0 < ℓ ∧ ∃ v : n, 0 < (A ^ ℓ) v v}

/-- The girth of an irreducible matrix is attained: it is positive and some
coordinate lies on a closed walk of that length. -/
theorem girth_spec [Nonempty n] {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) :
    0 < girth A ∧ ∃ v : n, 0 < (A ^ girth A) v v := by
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨k, hk0, -, hk⟩ := exists_pow_apply_pos_diag_le_card hirr i
  have hne : {ℓ : ℕ | 0 < ℓ ∧ ∃ v : n, 0 < (A ^ ℓ) v v}.Nonempty := ⟨k, hk0, i, hk⟩
  exact Nat.sInf_mem hne

/-- Every closed walk of positive length is at least as long as the girth. -/
theorem girth_le_of_pow_diag_pos {A : Matrix n n ℝ} {ℓ : ℕ} (h0 : 0 < ℓ) (v : n)
    (hpos : 0 < (A ^ ℓ) v v) : girth A ≤ ℓ :=
  Nat.sInf_le (show ℓ ∈ {ℓ : ℕ | 0 < ℓ ∧ ∃ v : n, 0 < (A ^ ℓ) v v} from ⟨h0, v, hpos⟩)

/-- The girth of an irreducible matrix is at most `card n`: this is the girth
bound `Matrix.exists_pow_apply_pos_diag_le_card`. -/
theorem girth_le_card [Nonempty n] {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) :
    girth A ≤ Fintype.card n := by
  obtain ⟨i⟩ := ‹Nonempty n›
  obtain ⟨k, hk0, hkn, hk⟩ := exists_pow_apply_pos_diag_le_card hirr i
  exact le_trans (girth_le_of_pow_diag_pos hk0 i hk) hkn

/-- **A digraph of girth `card n` is a single cycle.** Stated in the entrywise
language: if no closed walk is shorter than `card n`, then every closed-walk
length at a girth coordinate is a multiple of `card n`.

The proof needs no structure theory: `Matrix.exists_cycle_split` peels a closed walk of length at
most `card n` off any longer one, and the girth hypothesis forces the piece peeled off to have
length exactly `card n`. Here `A` is irreducible. -/
theorem card_dvd_of_pow_diag_pos_of_girth_eq {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (hg : girth A = Fintype.card n) {v : n} :
    ∀ k, 0 < (A ^ k) v v → Fintype.card n ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact dvd_zero _
    rcases Nat.lt_or_ge (Fintype.card n) k with hlt | hle
    · obtain ⟨v', ℓ, hℓ0, hℓN, hℓpos, hrest⟩ := exists_cycle_split hirr.nonneg hlt hk
      have hmin : girth A ≤ ℓ := girth_le_of_pow_diag_pos hℓ0 v' hℓpos
      have hℓeq : ℓ = Fintype.card n := by omega
      have hd := ih (k - Fintype.card n) (by omega) (hℓeq ▸ hrest)
      have hk' : k = (k - Fintype.card n) + Fintype.card n := by omega
      rw [hk']
      exact Nat.dvd_add hd dvd_rfl
    · have hmin : girth A ≤ k := girth_le_of_pow_diag_pos hk0 v hk
      have : k = Fintype.card n := by omega
      exact this ▸ dvd_rfl

/-- **The girth of a primitive matrix is at most `card n − 1`** on `card n ≥ 2` coordinates. A
digraph whose shortest cycle is Hamiltonian is a single cycle, hence of period `card n`, and a
primitive matrix has period `1`. -/
theorem girth_lt_card [Nonempty n] {A : Matrix n n ℝ} (hprim : Matrix.IsPrimitive A)
    (hcard : 2 ≤ Fintype.card n) : girth A < Fintype.card n := by
  have hirr := hprim.isIrreducible
  rcases lt_or_eq_of_le (girth_le_card hirr) with h | hg
  · exact h
  · exfalso
    obtain ⟨hg0, v, hv⟩ := girth_spec hirr
    rw [hg] at hv
    have hper : IsPeriod A v (Fintype.card n) :=
      { pos := by omega
        dvd_of_apply_pos := card_dvd_of_pow_diag_pos_of_girth_eq hirr hg
        greatest := fun e _ he => he _ hv }
    have := IsPeriod.eq_one_of_isPrimitive hprim hper
    omega

/-- An illustration for `Matrix.girth_lt_card`: the bare `3`-cycle has no closed
walk of size `1` or `2`. (That it is irreducible and not primitive is classical
but not proved here.) -/
example (l : ℕ) (h0 : 0 < l) (h3 : l < 3) (v : Fin 3) :
    ((!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ l) v v = 0 := by
  interval_cases l
  · rw [pow_one]
    fin_cases v <;> norm_num [Matrix.cons_val_two, Matrix.tail_cons]
  · fin_cases v <;>
      · rw [pow_two, Matrix.mul_apply]
        norm_num [Fin.sum_univ_succ]

/-! ## The girth cycle -/

/-- **The girth cycle, as a periodic walk.** A shortest closed walk of an
irreducible matrix, extended periodically to all of `ℕ`: every arc is positive,
the walk repeats with period `girth A`, and its first `girth A` coordinates are
distinct — a repetition would cut out a shorter closed walk.

Keeping the walk as a map `ℕ → n` rather than as a `Finset` of coordinates is
what lets the main proof *slide along* the cycle for an arbitrary number of
steps. -/
theorem exists_girth_walk [Nonempty n] {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) :
    ∃ w : ℕ → n, (∀ t, w (t + girth A) = w t) ∧ (∀ t, 0 < A (w t) (w (t + 1))) ∧
      (∀ p q, p < girth A → q < girth A → w p = w q → p = q) := by
  obtain ⟨hg0, v, hv⟩ := girth_spec hirr
  set g := girth A with hgdef
  obtain ⟨w0, hw00, hw0g, hw0arc⟩ := exists_walk hirr.nonneg g v v hv
  have hstep : ∀ t : ℕ, (t + 1) % g = (t % g + 1) % g := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t g]
    rw [Nat.add_assoc, Nat.mul_add_mod]
  have key : ∀ a b : ℕ, a < b → b < g → w0 a = w0 b → False := by
    intro a b hab hbg heq
    have hpos := pow_apply_pos_of_walk hirr.nonneg hw0arc (b - a) a (by omega)
    rw [show a + (b - a) = b from by omega, ← heq] at hpos
    have := girth_le_of_pow_diag_pos (by omega : 0 < b - a) _ hpos
    omega
  refine ⟨fun t => w0 (t % g), fun t => ?_, fun t => ?_, fun p q hp hq h => ?_⟩
  · change w0 ((t + g) % g) = w0 (t % g)
    rw [Nat.add_mod_right]
  · change 0 < A (w0 (t % g)) (w0 ((t + 1) % g))
    have hmod : t % g < g := Nat.mod_lt _ hg0
    rcases Nat.lt_or_ge (t % g + 1) g with hlt | hge
    · rw [hstep, Nat.mod_eq_of_lt hlt]
      exact hw0arc _ (by omega)
    · have hEq : t % g + 1 = g := by omega
      have hzero : w0 0 = w0 (t % g + 1) := by rw [hEq, hw0g, hw00]
      rw [hstep, hEq, Nat.mod_self, hzero]
      exact hw0arc _ (by omega)
  · have h' : w0 p = w0 q := by
      simpa [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using h
    rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · exact absurd (key p q hlt (by omega) h') (fun x => x)
    · exact heq
    · exact absurd (key q p hgt (by omega) h'.symm) (fun x => x)

/-! ## Reaching a set of coordinates -/

/-- **The reach-the-set bound.** In the digraph of an irreducible matrix any
coordinate reaches a nonempty set `S` of coordinates by a walk of length at most
`card n − card S`.

This sharpens the diameter bound `Matrix.exists_pow_apply_pos_le_card_sub_one`,
which is the case `card S = 1`, and it is the step that brings the bound down
to Wielandt's constant: a shortest walk into `S` meets `S` only at its endpoint and
repeats no coordinate, so it has at most `card n − card S` arcs. -/
theorem exists_pow_apply_pos_mem [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {S : Finset n} (hS : S.Nonempty) (i : n) :
    ∃ c ∈ S, ∃ a ≤ Fintype.card n - S.card, 0 < (A ^ a) i c := by
  classical
  obtain ⟨c₀, hc₀⟩ := hS
  have hex : ∃ m, ∃ c ∈ S, 0 < (A ^ m) i c := by
    obtain ⟨k, -, hk⟩ := exists_pow_apply_pos_le_card_sub_one hirr i c₀
    exact ⟨k, c₀, hc₀, hk⟩
  obtain ⟨a, hspec, hmin⟩ :
      ∃ a, (∃ c ∈ S, 0 < (A ^ a) i c) ∧ ∀ b, b < a → ¬ ∃ c ∈ S, 0 < (A ^ b) i c :=
    ⟨Nat.find hex, Nat.find_spec hex,
      fun b hb hcon => absurd (Nat.find_le (h := hex) hcon) (by omega)⟩
  obtain ⟨c, hcS, hc⟩ := hspec
  refine ⟨c, hcS, a, ?_, hc⟩
  obtain ⟨w, hw0, hwa, hwarc⟩ := exists_walk hirr.nonneg a i c hc
  have hreach : ∀ p, p ≤ a → 0 < (A ^ p) i (w p) := by
    intro p hp
    have := pow_apply_pos_of_walk hirr.nonneg hwarc p 0 (by omega)
    rwa [Nat.zero_add, hw0] at this
  have hnot : ∀ p, p < a → w p ∉ S := fun p hp hmem =>
    hmin p hp ⟨w p, hmem, hreach p (by omega)⟩
  have hinj : ∀ p q, p < a → q < a → w p = w q → p = q := by
    intro p q hp hq hpq
    have key : ∀ x y : ℕ, x < y → y ≤ a → w x = w y → False := by
      intro x y hxy hya heq
      have h1 := hreach x (by omega)
      have h2 := pow_apply_pos_of_walk hirr.nonneg hwarc (a - y) y (by omega)
      rw [show y + (a - y) = a from by omega, hwa, ← heq] at h2
      have h3 : 0 < (A ^ (x + (a - y))) i c := pow_add_apply_pos hirr.nonneg h1 h2
      exact hmin (x + (a - y)) (by omega) ⟨c, hcS, h3⟩
    rcases Nat.lt_trichotomy p q with hlt | heq | hgt
    · exact absurd (key p q hlt (by omega) hpq) (fun x => x)
    · exact heq
    · exact absurd (key q p hgt (by omega) hpq.symm) (fun x => x)
  have hcard : ((Finset.range a).image w).card = a := by
    rw [Finset.card_image_of_injOn (fun p hp q hq hh => hinj p q (Finset.mem_range.mp hp)
      (Finset.mem_range.mp hq) hh), Finset.card_range]
  have hsub : (Finset.range a).image w ⊆ Sᶜ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_compl.mpr (hnot p (Finset.mem_range.mp hp))
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_compl] at hle
  exact hle

/-! ## The row-local positive-diagonal bound -/

/-- **The row-local positive-diagonal bound.** An irreducible matrix with a
positive diagonal entry at `i` has the whole `i`-th row of `A^(card n − 1)`
positive.

`Matrix.pow_card_sub_one_pos_of_diag_pos` asks for a positive diagonal at every
coordinate and concludes entrywise positivity; only the loop at `i` is used to
pad the walks out of `i`, and that is all this statement assumes. -/
theorem pow_card_sub_one_pos_of_diag_pos_row [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {i : n} (hii : 0 < A i i) (j : n) :
    0 < (A ^ (Fintype.card n - 1)) i j := by
  classical
  have hA := hirr.nonneg
  have hcard : 1 ≤ Fintype.card n := Fintype.card_pos
  have hsucc : ∀ k, rowSupp A k i ⊆ rowSupp A (k + 1) i := by
    intro k x hx
    rw [mem_rowSupp] at hx ⊢
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hA i l) (Matrix.pow_apply_nonneg hA k l x))
      ⟨i, Finset.mem_univ i, mul_pos hii hx⟩
  have hmono : ∀ p d, rowSupp A p i ⊆ rowSupp A (p + d) i := by
    intro p d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [show p + (d + 1) = (p + d) + 1 from by omega]
        exact subset_trans ih (hsucc _)
  have hmono' : ∀ p q, p ≤ q → rowSupp A p i ⊆ rowSupp A q i := by
    intro p q h
    obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
    exact hmono p d
  have hcardge : ∀ N : ℕ, (∀ k, k < N → rowSupp A (k + 1) i ≠ rowSupp A k i) →
      ∀ k, k ≤ N → k + 1 ≤ (rowSupp A k i).card := by
    intro N hne k
    induction k with
    | zero => intro _; simp [rowSupp_zero]
    | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hlt : (rowSupp A k i).card < (rowSupp A (k + 1) i).card :=
          Finset.card_lt_card (lt_of_le_of_ne (hsucc k) fun hh => hne k (by omega) hh.symm)
        omega
  have hstop : ∃ k, k < Fintype.card n ∧ rowSupp A (k + 1) i = rowSupp A k i := by
    by_contra hcon
    have hne : ∀ k, k < Fintype.card n → rowSupp A (k + 1) i ≠ rowSupp A k i := by
      intro k hk hh
      exact hcon ⟨k, hk, hh⟩
    have hbig := hcardge (Fintype.card n) hne (Fintype.card n) le_rfl
    have hle : (rowSupp A (Fintype.card n) i).card ≤ Fintype.card n := Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hstab⟩ := hstop
  have hconst : ∀ m, k ≤ m → rowSupp A m i = rowSupp A k i := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    exact rowSupp_eq_of_eq hA hstab d
  have hfull : rowSupp A k i = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun j' => ?_
    obtain ⟨m, -, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i j'
    rcases Nat.lt_or_ge k m with hmk | hmk
    · rw [← hconst m (by omega)]
      exact mem_rowSupp.mpr hm
    · exact hmono' m k hmk (mem_rowSupp.mpr hm)
  have hfinal : rowSupp A (Fintype.card n - 1) i = Finset.univ := by
    rw [hconst (Fintype.card n - 1) (by omega), hfull]
  exact mem_rowSupp.mp (hfinal ▸ Finset.mem_univ j)

/-! ## Powers of a primitive matrix -/

/-- **Every positive power of a primitive matrix is primitive**, hence
irreducible. -/
protected theorem IsPrimitive.pow {A : Matrix n n ℝ} (hprim : Matrix.IsPrimitive A) {s : ℕ}
    (hs : 0 < s) : Matrix.IsPrimitive (A ^ s) := by
  obtain ⟨k, hk0, hk⟩ := hprim.exists_pos_pow
  have hle : k ≤ s * k := by
    have := Nat.mul_le_mul_right k hs
    simpa using this
  refine ⟨fun i j => Matrix.pow_apply_nonneg hprim.nonneg s i j, k, hk0, fun i j => ?_⟩
  rw [← pow_mul]
  exact pow_apply_pos_of_le hprim.nonneg
    (exists_apply_pos_of_pow_pos hprim.nonneg hk0 hk) hk hle i j

/-- **The back leg of Wielandt's walk.** For a primitive matrix, a coordinate lying on a closed
walk of length `s > 0` reaches every coordinate in exactly `s · (card n − 1)` steps. -/
theorem pow_mul_card_sub_one_pos_of_diag [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) {s : ℕ} (hs : 0 < s) {c : n}
    (hc : 0 < (A ^ s) c c) (j : n) :
    0 < (A ^ (s * (Fintype.card n - 1))) c j := by
  rw [pow_mul]
  exact pow_card_sub_one_pos_of_diag_pos_row (hprim.pow hs).isIrreducible hc j

/-! ## Wielandt's exponent -/

/-- **The girth-refined exponent.** A primitive matrix on `2 ≤ card n`
coordinates is entrywise positive at every exponent

  `m ≥ card n + s · (card n − 2)`,   `s = girth A`,

which is Wielandt's bound refined by the girth: it equals `(card n − 1)² + 1`
when `girth A = card n − 1` and is at most that otherwise.

The walk realising the exponent is: `a ≤ card n − s` steps from `i` onto the
girth cycle (`Matrix.exists_pow_apply_pos_mem`, whose bound is what brings the
exponent down to Wielandt's); then a *slide along the cycle* for `m − s(card n − 1) − a`
further steps, which is possible for every `m` past the threshold and leaves the
walk on a cycle coordinate; then `s · (card n − 1)` steps to `j`
(`Matrix.pow_mul_card_sub_one_pos_of_diag`).

The slide is the step a transported cycle cannot supply: a cycle carried to a
fixed base coordinate is a closed walk of one length, so padding with it moves
the exponent by multiples of that length, whereas a walk that *follows* the
cycle sits on the cycle's vertex set at every later time and so meets any
exponent at all. -/
theorem pow_apply_pos_of_girth [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) (hcard : 2 ≤ Fintype.card n) {m : ℕ}
    (hm : Fintype.card n + girth A * (Fintype.card n - 2) ≤ m) (i j : n) :
    0 < (A ^ m) i j := by
  classical
  have hirr := hprim.isIrreducible
  have hA := hprim.nonneg
  obtain ⟨e, hNe⟩ : ∃ e, Fintype.card n = e + 2 := ⟨Fintype.card n - 2, by omega⟩
  have hN1 : Fintype.card n - 1 = e + 1 := by omega
  have hN2 : Fintype.card n - 2 = e := by omega
  have hg0 : 0 < girth A := (girth_spec hirr).1
  have hglt : girth A < Fintype.card n := girth_lt_card hprim hcard
  rw [hN2] at hm
  have hprod : girth A * (e + 1) = girth A * e + girth A := by ring
  obtain ⟨w, hwper, hwarc, hwinj⟩ := exists_girth_walk hirr
  have hScard : ((Finset.range (girth A)).image w).card = girth A := by
    rw [Finset.card_image_of_injOn (fun p hp q hq hh => hwinj p q (Finset.mem_range.mp hp)
      (Finset.mem_range.mp hq) hh), Finset.card_range]
  have hSne : ((Finset.range (girth A)).image w).Nonempty :=
    ⟨w 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hg0, rfl⟩⟩
  obtain ⟨c, hcS, a, ha, hac⟩ := exists_pow_apply_pos_mem hirr hSne i
  rw [hScard] at ha
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hcS
  have hR : girth A * (e + 1) ≤ m := by omega
  have hPa : a ≤ m - girth A * (e + 1) := by omega
  have hslide := pow_apply_pos_of_walk hA (w := w)
    (k := t + (m - girth A * (e + 1) - a)) (fun u _ => hwarc u)
    (m - girth A * (e + 1) - a) t (le_refl _)
  have hfront : 0 < (A ^ (m - girth A * (e + 1))) i
      (w (t + (m - girth A * (e + 1) - a))) := by
    have hcomp := pow_add_apply_pos hA hac hslide
    rwa [show a + (m - girth A * (e + 1) - a) = m - girth A * (e + 1) from by omega] at hcomp
  have hdiagc : 0 < (A ^ girth A) (w (t + (m - girth A * (e + 1) - a)))
      (w (t + (m - girth A * (e + 1) - a))) := by
    have hloop := pow_apply_pos_of_walk hA (w := w)
      (k := t + (m - girth A * (e + 1) - a) + girth A) (fun u _ => hwarc u) (girth A)
      (t + (m - girth A * (e + 1) - a)) (le_refl _)
    rwa [hwper] at hloop
  have hback := pow_mul_card_sub_one_pos_of_diag hprim hg0 hdiagc j
  have hsum : m - girth A * (e + 1) + girth A * (Fintype.card n - 1) = m := by
    rw [hN1]; omega
  have hfin := pow_add_apply_pos hA hfront hback
  rwa [hsum] at hfin

/-- **Wielandt's theorem.** A primitive matrix has every entry of
`A^((card n − 1)² + 1)` strictly positive.

It is `Matrix.pow_apply_pos_of_girth` at the worst possible girth: since the
girth of a primitive matrix is at most `card n − 1`
(`Matrix.girth_lt_card`), the girth-refined exponent
`card n + s·(card n − 2)` never exceeds `(card n − 1)² + 1`. -/
theorem pow_wielandt_pos [Nonempty n] {A : Matrix n n ℝ} (hprim : Matrix.IsPrimitive A)
    (i j : n) : 0 < (A ^ ((Fintype.card n - 1) ^ 2 + 1)) i j := by
  have hA := hprim.nonneg
  rcases Nat.lt_or_ge (Fintype.card n) 2 with hsmall | hcard
  · have hcard1 : Fintype.card n = 1 := by
      have := Fintype.card_pos (α := n)
      omega
    have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨k, hk0, hk⟩ := hprim.exists_pos_pow
    obtain ⟨l, hl⟩ := exists_apply_pos_of_pow_apply_pos hA hk0 (hk i j)
    have hexp : (Fintype.card n - 1) ^ 2 + 1 = 1 := by simp [hcard1]
    rw [hexp, pow_one, Subsingleton.elim j l]
    exact hl
  · obtain ⟨e, hNe⟩ : ∃ e, Fintype.card n = e + 2 := ⟨Fintype.card n - 2, by omega⟩
    have hN1 : Fintype.card n - 1 = e + 1 := by omega
    have hN2 : Fintype.card n - 2 = e := by omega
    have hs : girth A ≤ e + 1 := by
      have := girth_lt_card hprim hcard
      omega
    have h1 : girth A * e ≤ (e + 1) * e := Nat.mul_le_mul_right e hs
    refine pow_apply_pos_of_girth hprim hcard ?_ i j
    rw [hN1, hN2, hNe]
    calc e + 2 + girth A * e ≤ e + 2 + (e + 1) * e := Nat.add_le_add_left h1 _
      _ = (e + 1) ^ 2 + 1 := by ring

/-- **Wielandt's exponent is a threshold.** Here `A` is primitive and `m` is at least `(n − 1)² +
1`, where `n` is the number of indices. -/
theorem pow_wielandt_pos_of_le [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) {m : ℕ} (hm : (Fintype.card n - 1) ^ 2 + 1 ≤ m)
    (i j : n) : 0 < (A ^ m) i j :=
  pow_apply_pos_of_le hprim.nonneg
    (exists_apply_pos_of_pow_pos hprim.nonneg (by omega) fun i j => pow_wielandt_pos hprim i j)
    (fun i j => pow_wielandt_pos hprim i j) hm i j

/-- **Primitivity is positivity of `A^((card n − 1)² + 1)`**, for an entrywise nonnegative `A`.
Wielandt's form of `Matrix.isPrimitive_iff_pow_apply_pos_effective` (the exponent is classically
sharp; sharpness is not proved here). -/
theorem isPrimitive_iff_pow_wielandt_pos [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    Matrix.IsPrimitive A ↔ ∀ i j, 0 < (A ^ ((Fintype.card n - 1) ^ 2 + 1)) i j :=
  ⟨fun hprim => pow_wielandt_pos hprim, fun h => ⟨hA, _, by omega, h⟩⟩

end Matrix
