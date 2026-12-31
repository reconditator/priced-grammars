/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Anchored subinvariance: a *single-source* excessive vector certifies `ρ(M) < 1`

A left/excessive-vector certificate reads the flow identity `v = e + v·M` and concludes
`ρ(M) < 1`; its familiar form asks for a **dominating** source (`e i = 0 ∨ 1 ≤ e i`, with the
columns of `M` vanishing off `e`'s support). The expected visit counts of a multitype
branching process started from one individual of type `s` satisfy the flow identity with the
bare start indicator `e = 1[· = s]` as source, which is *not* dominating.

This file proves the single-source form **elementarily** — with no eigenvector, no
irreducibility, and no Perron–Frobenius input of any kind — as a corollary of the chained
subinvariance criterion `Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach` applied to `Mᵀ`
with the vector equal to `x` on `C` and `1` off `C`: the balance makes that vector subinvariant,
strict at the source `s` and off `C`, and anchoring makes every index of `C` reach `s` along
strictly positive entries of `Mᵀ`. The transpose is transported back by
`Matrix.spectralRadius_transpose`. The strict `K`-step Collatz–Wielandt bound and the
diagonal-rescaling lemmas behind that criterion are `Matrix.spectralRadius_lt_one_of_pow_mulVec_lt`
and `Matrix.diagConj_pow`.

## Main definitions

* `ReachesPos` — reachability through strictly positive matrix entries.

## Main results

* `exists_pow_pos_of_reachesPos` — the power reading of `ReachesPos`.
* `pow_apply_eq_zero_of_support` — a matrix supported on `C × C` has all its
  positive powers supported on `C × C`.
* `pos_transpose_pow_mulVec_of_pow_pos` — the anchoring step: a positive source
  coordinate propagated along a positive power.
* `spectralRadius_lt_one_of_anchored_balance` — **the certificate**: for
  entrywise-nonnegative `M` supported on `C × C`, a vector `x` strictly
  positive on `C`, a nonnegative source `a` with `0 < a s`, the balance
  `x = a + Mᵀ·x`, and anchoring (every `i ∈ C` reachable from `s` through
  strictly positive entries of `M`), one has `ρ(M) < 1`.

## Modeling decisions

* **Matrices over a finite index type.** `M` is a real matrix over a finite nonempty `V`,
  entrywise nonnegative; subcriticality is `spectralRadius ℂ (M.map Complex.ofReal) < 1`. In a
  multitype branching process `M` is the mean offspring matrix.
* **The observed set `C` is a hypothesis.** `M` must vanish off `C × C`, the vector must be
  strictly positive on `C`, and every member of `C` must be reached from the single source
  coordinate `s` through strictly positive entries (`ReachesPos`).
* **One positive source coordinate suffices.** The source `a` (or `e`) is nonnegative with
  `0 < a s`; no dominating source is required.

## Scope

The certificate speaks only about the block of `M` on `C`, and it needs that block to be all of
`M`: a matrix with a positive entry outside `C × C` is not covered, and nothing here produces
one that vanishes off `C × C`. The balance identity, the support condition and the anchoring are
all assumed, not derived. No bound on `ρ(M)` other than `< 1` is given.

## Implementation notes

* The support hypothesis `hsupp` is what confines the argument to `C`: with `x` positive only
  on `C`, the balance carries no information about the block of `M` on the complement, and no
  statement here concerns a matrix with an entry off `C × C`. `C` is the observed subgraph,
  and the certificate is a statement about it.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6 (M-matrices).
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.

## Tags

spectral radius, subinvariance, Collatz–Wielandt, excessive vector,
reachability, nonnegative matrix
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Reachability through strictly positive entries -/

/-- **Positive reachability**: `j` is reached from `s` by a chain, possibly empty, of strictly
positive entries of `M`. This is the matrix-level form of the anchoring condition. -/
inductive ReachesPos (M : Matrix V V ℝ) (s : V) : V → Prop
  | refl : ReachesPos M s s
  | step {i j : V} (h : ReachesPos M s i) (hij : 0 < M i j) : ReachesPos M s j

/-- **Positive reachability makes some power positive**: for `M ≥ 0`, if `i` is reached from `s`,
then `(M^k) s i > 0` for some `k`. -/
theorem exists_pow_pos_of_reachesPos {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {s i : V} (h : ReachesPos M s i) : ∃ k, 0 < (M ^ k) s i := by
  induction h with
  | refl => exact ⟨0, by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos⟩
  | step _ hij ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos'
        (fun l _ => mul_nonneg (Matrix.pow_apply_nonneg hM k _ l) (hM l _)) ?_
      exact ⟨_, Finset.mem_univ _, mul_pos hk hij⟩

/-! ### Support of the powers -/

/-- A matrix supported on `C × C` has all its **positive** powers supported on
`C × C`. (The zeroth power is the identity, which is not.) -/
theorem pow_apply_eq_zero_of_support {A : Matrix V V ℝ} {C : Finset V}
    (hA : ∀ i j, i ∉ C ∨ j ∉ C → A i j = 0) (K : ℕ) (i j : V)
    (h : i ∉ C ∨ j ∉ C) : (A ^ (K + 1)) i j = 0 := by
  induction K generalizing i j with
  | zero => rw [pow_one]; exact hA i j h
  | succ K ih =>
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases h with hi | hj
      · rw [ih i l (Or.inl hi), zero_mul]
      · rw [hA l j (Or.inr hj), mul_zero]

/-! ### The anchoring step -/

/-- **Anchoring, one coordinate.** A strictly positive source coordinate at `s` propagates to a
strictly positive value of `(Mᵀ)^k·a` wherever the `k`-th power of `M` is positive from `s`. Here
`M ≥ 0` and `a ≥ 0`. -/
theorem pos_transpose_pow_mulVec_of_pow_pos {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) {s i : V} {k : ℕ}
    (has : 0 < a s) (hk : 0 < (M ^ k) s i) : 0 < ((Mᵀ ^ k) *ᵥ a) i := by
  have hT : (Mᵀ : Matrix V V ℝ) ^ k = (M ^ k)ᵀ := (Matrix.transpose_pow M k).symm
  rw [hT, Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_pos' (fun l _ => mul_nonneg ?_ (ha l))
    ⟨s, Finset.mem_univ s, ?_⟩
  · rw [Matrix.transpose_apply]
    exact Matrix.pow_apply_nonneg hM k l i
  · rw [Matrix.transpose_apply]
    exact mul_pos hk has

/-! ### The certificate -/

/-- **Anchored subinvariance ⟹ subcriticality.** Let `M` be entrywise
nonnegative and supported on `C × C`; let `x` be strictly positive on `C`, `a`
nonnegative with `0 < a s`, and suppose the balance `x = a + Mᵀ·x` together
with *anchoring*: every `i ∈ C` is reachable from `s` through strictly positive
entries of `M`. Then `ρ(M) < 1`.

This is the single-source form the visit counts of a branching process started at `s`
satisfy — `a` is the start indicator, `x` the visit counts — and it needs no
Perron–Frobenius input. It is the chained subinvariance criterion
`Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach` read at `Mᵀ`. -/
theorem spectralRadius_lt_one_of_anchored_balance [Nonempty V] {M : Matrix V V ℝ}
    {x a : V → ℝ} {C : Finset V} {s : V} (hM : ∀ i j, 0 ≤ M i j)
    (hsupp : ∀ i j, i ∉ C ∨ j ∉ C → M i j = 0) (hx : ∀ i ∈ C, 0 < x i)
    (ha : ∀ i, 0 ≤ a i) (has : 0 < a s) (hbal : x = a + Mᵀ *ᵥ x)
    (hanchor : ∀ i ∈ C, ReachesPos M s i) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  classical
  -- the rescaling vector: `x` on `C`, `1` off `C`
  set d : V → ℝ := fun i => if i ∈ C then x i else 1 with hddef
  have hd : ∀ i, 0 < d i := fun i => by
    by_cases hi : i ∈ C
    · simpa [hddef, hi] using hx i hi
    · simp [hddef, hi]
  have hN : ∀ i j, 0 ≤ (Mᵀ : Matrix V V ℝ) i j := fun i j => hM j i
  -- on `C` the transpose acts on `d` as on `x`; off `C` it vanishes
  have hNd : ∀ i, (Mᵀ *ᵥ d) i = if i ∈ C then (Mᵀ *ᵥ x) i else 0 := by
    intro i
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
    by_cases hi : i ∈ C
    · rw [if_pos hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ C
      · simp [hddef, hj]
      · rw [hsupp j i (Or.inl hj), zero_mul, zero_mul]
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun j _ => by rw [hsupp j i (Or.inr hi), zero_mul]
  have hstrict : ∀ i, i ∉ C ∨ 0 < a i → (Mᵀ *ᵥ d) i < d i := by
    intro i hi
    rw [hNd]
    by_cases hiC : i ∈ C
    · have hai : 0 < a i := hi.resolve_left (not_not.mpr hiC)
      have := congrFun hbal i
      simp only [Pi.add_apply] at this
      simp only [hddef, hiC, if_true]
      linarith
    · simp [hddef, hiC]
  have hsub : ∀ i, (Mᵀ *ᵥ d) i ≤ d i := by
    intro i
    by_cases hiC : i ∈ C
    · have := congrFun hbal i
      simp only [Pi.add_apply] at this
      rw [hNd]
      simp only [hddef, hiC, if_true]
      linarith [ha i]
    · exact (hstrict i (Or.inl hiC)).le
  have hs : (Mᵀ *ᵥ d) s < d s := by
    by_cases hsC : s ∈ C
    · exact hstrict s (Or.inr has)
    · exact hstrict s (Or.inl hsC)
  -- every index reaches `s` (on `C`, by anchoring) or is itself strict (off `C`)
  have hreach : ∀ i, ∃ j k, 0 < ((Mᵀ) ^ k) i j ∧ (Mᵀ *ᵥ d) j < d j := by
    intro i
    by_cases hiC : i ∈ C
    · obtain ⟨k, hk⟩ := exists_pow_pos_of_reachesPos hM (hanchor i hiC)
      exact ⟨s, k, by rwa [← Matrix.transpose_pow, Matrix.transpose_apply], hs⟩
    · exact ⟨i, 0, by simp, hstrict i (Or.inl hiC)⟩
  have hT := Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach hN hd hsub hreach
  rwa [Matrix.transpose_map, Matrix.spectralRadius_transpose] at hT

end Matrix
