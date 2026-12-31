/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The zero pattern of a mean matrix reads off the live productions

The amplified set `𝒜 = C ∪ desc(C)` and the divergent set `D = C ∪ anc(C)` of `Reachability` are
built from the digraph of one nonnegative matrix, the positive entries. This file records which
entries of a grammar's mean matrix under a nonnegative assignment to its productions are positive:
`M[R,S]` is positive exactly when some production of `R` has a positive assignment value and names
`S` among its references. So the digraph of the mean matrix depends on the assignment only through
which productions it makes positive.

## Main results

* `meanMatrix_pos_iff`: for a nonnegative assignment `P`,
  `0 < G.meanMatrix P R S ↔ ∃ p, 0 < P R p ∧ G.mult R p S ≠ 0`.
* `Skeleton.refs_of_meanMatrix_ne_zero`, `Skeleton.meanMatrix_pos_of_pos_of_mult_ne_zero`,
  `Skeleton.meanMatrix_pos_of_refs_of_forall_pos`,
  `Skeleton.meanMatrix_apply_nonneg_of_forall_nonneg` — the entries of the mean matrix at one row:
  a nonzero entry is a reference, a reference by a production of positive value in a nonnegative
  row is a positive entry, and a nonnegative row has nonnegative entries.

## Modeling decisions

* An assignment `P : ∀ R, G.Production R → ℝ` is a function on the productions, arbitrary but for
  the nonnegativity that the positivity statements ask; those statements use only which values are
  positive. The harmonic assignment `Skeleton.P` at a state is one instance.
* The entry `M[R,S] = Σ_p P(R,p)·mult(R,p,S)` sums over several productions, so changing an
  assignment is not an entrywise rescaling of the mean matrix; the statement is about the
  zero pattern only.

## Scope

* Only the positive pattern of one mean matrix is characterised. The invariance of `𝒜`, `D`
  and the other reachability objects along a family of matrices sharing a zero pattern is not
  stated here.
* Spectral radii, Perron vectors and the strict-dominance property move with the entries; none
  of them is claimed to depend only on the pattern.
* Nonnegativity of the assignment is required for the positivity statements: with negative values
  the sum can cancel. `Skeleton.refs_of_meanMatrix_ne_zero` holds for any assignment.

## Tags

digraph, zero pattern, mean matrix, assignment
-/

@[expose] public section

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The zero pattern of the mean matrix -/

section Grammar

open PricedGrammars PricedGrammars.Skeleton

variable (G : Skeleton V)

omit [DecidableEq V] in
/-- **The mean matrix's digraph reads off the live productions.** The entry `M[R,S]` is positive
exactly when some production of `R` has a positive assignment value *and* names `S` among its
references. Here `P` is a nonnegative assignment to the productions and `M` its mean matrix. -/
theorem meanMatrix_pos_iff {P : ∀ R, G.Production R → ℝ} (hP : ∀ R p, 0 ≤ P R p)
    (R S : V) :
    0 < G.meanMatrix P R S ↔ ∃ p : G.Production R, 0 < P R p ∧ G.mult R p S ≠ 0 := by
  rw [meanMatrix_apply, Finset.sum_pos_iff_of_nonneg
    (fun p _ => mul_nonneg (hP R p) (Nat.cast_nonneg _))]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun p => ?_
  rw [Real.mul_pos_iff_of_nonneg (hP R p)]
  exact and_congr_right fun _ => by rw [Nat.cast_pos, Nat.pos_iff_ne_zero]

end Grammar

/-! ### The entries of the mean matrix at one row -/

section Row

variable {G : Skeleton V}

omit [DecidableEq V] in
/-- A nonzero entry `M_Q(T, S)` of the mean matrix is a reference from `T` to `S`. -/
theorem refs_of_meanMatrix_ne_zero {Q : ∀ R, G.Production R → ℝ} {T S : V}
    (h : G.meanMatrix Q T S ≠ 0) :
    Condensation.Refs G T S := by
  rw [meanMatrix_apply] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, fun h0 => hp (by rw [h0, Nat.cast_zero, mul_zero])⟩

omit [DecidableEq V] in
/-- At a rule `T` whose row is nonnegative, `M_Q(T, S)` is positive when a production `p` of `T`
with `Q(p|T)` positive references `S`. -/
theorem meanMatrix_pos_of_pos_of_mult_ne_zero {Q : ∀ R, G.Production R → ℝ} {T S : V}
    (hQ : ∀ p : G.Production T, 0 ≤ Q T p) {p : G.Production T} (hp : 0 < Q T p)
    (hS : G.mult T p S ≠ 0) : 0 < G.meanMatrix Q T S := by
  rw [meanMatrix_apply]
  exact Finset.sum_pos' (fun q _ => mul_nonneg (hQ q) (Nat.cast_nonneg _))
    ⟨p, Finset.mem_univ p, mul_pos hp (Nat.cast_pos.2 (Nat.pos_of_ne_zero hS))⟩

omit [DecidableEq V] in
/-- At a rule `T` whose row is strictly positive, `M_Q(T, S)` is positive for every rule `S` that
`T` references. -/
theorem meanMatrix_pos_of_refs_of_forall_pos {Q : ∀ R, G.Production R → ℝ} {T S : V}
    (hQ : ∀ p : G.Production T, 0 < Q T p) (h : Condensation.Refs G T S) :
    0 < G.meanMatrix Q T S :=
  h.elim fun p hp => meanMatrix_pos_of_pos_of_mult_ne_zero (fun q => (hQ q).le) (hQ p) hp

omit [DecidableEq V] in
/-- At a rule `T` whose row is nonnegative, every entry `M_Q(T, S)` is nonnegative. -/
theorem meanMatrix_apply_nonneg_of_forall_nonneg {Q : ∀ R, G.Production R → ℝ} {T : V}
    (hQ : ∀ p : G.Production T, 0 ≤ Q T p) (S : V) : 0 ≤ G.meanMatrix Q T S := by
  rw [meanMatrix_apply]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ p) (Nat.cast_nonneg _)

end Row

end Skeleton

end PricedGrammars
