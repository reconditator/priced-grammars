/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.SubharmonicVanishing

/-!
# The left Perron vector of a class block of a reducible matrix

For a **class** `C` of an entrywise nonnegative matrix `M` — a nonempty, strongly connected,
maximal set of coordinates — the `C`-block of `M` has a left eigenvector that is zero off `C`
and strictly positive on `C`, at some root `ρ > 0`. When the class carries a positive left vector
fixed by its block and every block off `C` has spectral radius below one, a nonnegative `p ≤ M p`
is fixed on the rows of `C`, and is zero as soon as it vanishes at one coordinate of `C`.

## Main definitions

* `IsClass` — a nonempty, strongly connected, maximal set of coordinates.

## Main results

The first two results take `M` entrywise nonnegative and `C` a class (`IsClass M C`).

* `exists_class_left_eigenvector` — the `C`-block has a left eigenvector, zero off `C` and
  strictly positive on `C`, at some root `ρ > 0`.
* `IsClass.pow_pos_submatrix` — a positive entry of `M ^ k` between two states of `C` is
  positive in the `k`-th power of the block read on the subtype `C`.
* `sum_eq_sum_subtype` — a sum over `V` of a function supported in `C` is a sum over `C`.
* `eq_mulVec_of_le_mulVec_of_isClass` — a nonnegative `p ≤ M p` satisfies `p = M p` on the rows of
  a class with a positive left vector, every block off the class of radius below one.
* `eq_zero_of_le_mulVec_of_isClass` — a nonnegative `p ≤ M p` vanishing at one coordinate of a class
  with a positive left vector, every block off the class of radius below one, is zero.

## Modeling decisions

* `IsClass` records the three properties of a class the argument uses: nonemptiness,
  strong connectivity (`StronglyConnectedOn`, so every state of `C` lies on a cycle)
  and maximality for mutual reachability. It is the usual class of the matrix, stated in
  the reachability language of `Reachability`.
* Vectors on the class are zero-padded to the full index type, and blocks are
  `Matrix.blockOn` (padded with zeros), so every eigenvector equation lives on `V`.
* The root `ρ` in the existence theorem is existentially quantified together with the
  eigenvector; that it equals the spectral radius of the block is `ClassBlockRoot`.

## Scope

* The eigenvector is one of the `C`-block only: no left eigenvector of the full matrix `M`
  is constructed here, and no uniqueness statement is made.
* `exists_class_left_eigenvector` gives *some* positive root of the block; that it is the
  block's spectral radius is proved in `ClassBlockRoot`, not here.

## Implementation notes

Read on the subtype `C` the block is irreducible (`IsClass.pow_pos_submatrix`), so the
Perron existence theorem applies there; zero-padding carries the vector back to `V`.

## References

* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 2.

## Tags

Perron vector, reducible matrix, class, spectral radius, Neumann series
-/

@[expose] public section

open scoped BigOperators Topology ENNReal

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Classes of the digraph -/

/-- `C` is a **class** of the digraph of `M`: nonempty, strongly connected, and
maximal — anything that both reaches `C` and is reached from `C` already lies in
`C`. This is the usual "class of the matrix", stated in the reachability
language of `Reachability` and nothing more. -/
structure IsClass (M : Matrix V V ℝ) (C : Set V) : Prop where
  /-- A class is nonempty. -/
  nonempty : C.Nonempty
  /-- Every ordered pair of the class is joined by a nonempty path. -/
  connected : StronglyConnectedOn M C
  /-- The class is maximal for mutual reachability. -/
  maximal : ∀ v : V, (∃ c ∈ C, Matrix.Reachable M v c) → (∃ c ∈ C, Matrix.Reachable M c v) → v ∈ C

/-! ### The Perron vector of the class block -/

omit [DecidableEq V] in
/-- A sum over `V` of a function supported in `C` is a sum over `C`. -/
theorem sum_eq_sum_subtype {C : Set V} [Fintype ↥C] (f : V → ℝ)
    (hf : ∀ v, v ∉ C → f v = 0) : ∑ v : V, f v = ∑ c : ↥C, f (c : V) := by
  classical
  have h1 : ∑ v : V, f v = ∑ v ∈ Finset.univ.filter (· ∈ C), f v :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv =>
      hf v (by simpa using hv)).symm
  rw [h1]
  exact Finset.sum_subtype _ (fun x => by simp) f

namespace IsClass

/-- **In-class paths, read on the subtype.** For `M` entrywise nonnegative and `C` a
class, a positive entry of `M ^ k` between two states of `C` is positive in the `k`-th
power of the `C`-block indexed by `C` itself. -/
theorem pow_pos_submatrix {M : Matrix V V ℝ} {C : Set V} [Fintype ↥C]
    (hM : ∀ i j, 0 ≤ M i j) (hcl : IsClass M C) :
    ∀ (k : ℕ) (a b : ↥C), 0 < (M ^ k) (a : V) (b : V) →
      0 < ((M.submatrix (fun x : ↥C => (x : V)) fun x : ↥C => (x : V)) ^ k) a b := by
  intro k
  have hsub : ∀ (m : ℕ) (a b : ↥C),
      0 ≤ ((M.submatrix (fun x : ↥C => (x : V)) fun x : ↥C => (x : V)) ^ m) a b :=
    fun m a b => Matrix.pow_apply_nonneg
      (A := M.submatrix (fun x : ↥C => (x : V)) fun x : ↥C => (x : V))
      (fun p q => hM (p : V) (q : V)) m a b
  induction k with
  | zero =>
      intro a b hab
      rw [pow_zero, Matrix.one_apply] at hab ⊢
      by_cases h : a = b
      · rw [if_pos h]; exact one_pos
      · rw [if_neg fun hh => h (Subtype.ext hh)] at hab
        exact absurd hab (lt_irrefl 0)
  | succ k ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply] at hab
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab.ne'
      have hprod : 0 < (M ^ k) (a : V) x * M x (b : V) :=
        lt_of_le_of_ne (mul_nonneg (Matrix.pow_apply_nonneg hM k (a : V) x)
          (hM x (b : V))) (Ne.symm hx)
      have h1 : 0 < (M ^ k) (a : V) x := by
        rcases lt_or_eq_of_le (Matrix.pow_apply_nonneg hM k (a : V) x) with h | h
        · exact h
        · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
      have h2 : 0 < M x (b : V) := by
        rcases lt_or_eq_of_le (hM x (b : V)) with h | h
        · exact h
        · rw [← h, mul_zero] at hprod; exact absurd hprod (lt_irrefl 0)
      have hxC : x ∈ C := by
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          rw [pow_zero, Matrix.one_apply] at h1
          by_cases h : (a : V) = x
          · exact h ▸ a.2
          · rw [if_neg h] at h1; exact absurd h1 (lt_irrefl 0)
        · exact hcl.maximal x ⟨(b : V), b.2, ⟨1, one_pos, by rwa [pow_one]⟩⟩
            ⟨(a : V), a.2, ⟨k, hk, h1⟩⟩
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos' (fun c _ => mul_nonneg (hsub k a c) (hM (c : V) (b : V)))
        ⟨⟨x, hxC⟩, Finset.mem_univ _, ?_⟩
      exact mul_pos (ih a ⟨x, hxC⟩ h1) h2

end IsClass

/-- **The class block carries a strictly positive left Perron vector.** Read on
the subtype `C` the block is irreducible — that is the in-class path lemma — so
the Perron existence theorem `Matrix.exists_perron_pair` applies, and zero-padding
carries the vector back to `V`. Nothing is assumed here beyond `M` being entrywise
nonnegative and `C` being a class. -/
theorem exists_class_left_eigenvector {M : Matrix V V ℝ} {C : Set V}
    (hM : ∀ i j, 0 ≤ M i j) (hcl : IsClass M C) :
    ∃ (u : V → ℝ) (rho : ℝ), 0 < rho ∧ (∀ i ∈ C, 0 < u i) ∧ (∀ i, i ∉ C → u i = 0) ∧
      u ᵥ* blockOn M C = rho • u := by
  classical
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty ↥C := ⟨⟨c₀, hc₀⟩⟩
  have hAnn : ∀ a b : ↥C,
      0 ≤ (M.submatrix (fun x : ↥C => (x : V)) fun x : ↥C => (x : V)) a b :=
    fun a b => hM (a : V) (b : V)
  have hAirr : Matrix.IsIrreducible
      (M.submatrix (fun x : ↥C => (x : V)) fun x : ↥C => (x : V)) := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hAnn]
    intro a b
    obtain ⟨k, hk, hkp⟩ := hcl.connected (a : V) a.2 (b : V) b.2
    exact ⟨k, hk, IsClass.pow_pos_submatrix hM hcl k a b hkp⟩
  obtain ⟨lC, -, r, hlC, -, hr, hleig, -, -, -⟩ :=
    Matrix.exists_perron_pair hAirr
  refine ⟨fun i => if h : i ∈ C then lC ⟨i, h⟩ else 0, r, hr, fun i hi => ?_,
    fun i hi => ?_, ?_⟩
  · simpa only [dif_pos hi] using hlC ⟨i, hi⟩
  · simp only [dif_neg hi]
  · funext j
    by_cases hj : j ∈ C
    · have hsupp : ∀ v : V, v ∉ C →
          (if h : v ∈ C then lC ⟨v, h⟩ else 0) * blockOn M C v j = 0 := fun v hv => by
        rw [dif_neg hv, zero_mul]
      have hstep := hleig ⟨j, hj⟩
      rw [Matrix.vecMul, dotProduct] at hstep
      rw [Matrix.vecMul, dotProduct, sum_eq_sum_subtype _ hsupp, Pi.smul_apply,
        dif_pos hj, smul_eq_mul, ← hstep]
      exact Finset.sum_congr rfl fun c _ => by
        rw [dif_pos c.2, blockOn_of_mem c.2 hj, Subtype.coe_eta]
        rfl
    · have hzero : ∀ v : V, (if h : v ∈ C then lC ⟨v, h⟩ else 0) * blockOn M C v j = 0 :=
        fun v => by rw [blockOn_of_notMem_right hj, mul_zero]
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_zero fun v _ => hzero v, Pi.smul_apply,
        dif_neg hj, smul_zero]

/-! ### Subinvariant vectors of a matrix with a class -/

/-- Let `C` be a class of a nonnegative matrix `M` with a positive left vector `u` fixed by the
class block, every block of `M` off `C` of spectral radius below one. A nonnegative `p ≤ M p`
satisfies `p = M p` on the rows of `C`. -/
theorem eq_mulVec_of_le_mulVec_of_isClass {M : Matrix V V ℝ}
    (hMnn : ∀ i j, 0 ≤ M i j) {C : Set V} (hcl : Matrix.IsClass M C) {u : V → ℝ}
    (hu : ∀ i ∈ C, 0 < u i) (huM : u ᵥ* Matrix.blockOn M C = u)
    (hD : ∀ D : Set V, (∀ R ∈ D, R ∉ C) →
      spectralRadius ℂ ((Matrix.blockOn M D).map Complex.ofReal) < 1)
    {p : V → ℝ} (hp0 : ∀ S, 0 ≤ p S) (hpM : ∀ R, p R ≤ (M *ᵥ p) R) :
    ∀ R ∈ C, p R = (M *ᵥ p) R := by
  classical
  have hu0 : ∀ i, i ∉ C → u i = 0 := fun i hi => by
    rw [← huM]
    exact Finset.sum_eq_zero fun R _ => by
      beta_reduce
      rw [Matrix.blockOn_of_notMem_right hi, mul_zero]
  -- the coordinates that do not reach `C`
  set N : Set V := {R | ∀ c ∈ C, ¬ Matrix.Reachable M R c} with hN
  have hNC : ∀ R ∈ N, R ∉ C := fun R hR hRC => hR R hRC (hcl.connected R hRC R hRC)
  have hNcl : ∀ R ∈ N, ∀ S, 0 < M R S → S ∈ N := fun R hR S hRS c hc hSc =>
    hR c hc ((Matrix.reachable_of_apply_pos hRS).trans hMnn hSc)
  set dN : V → ℝ := fun S => if S ∈ N then p S else 0 with hdN
  have hdN0 := Matrix.eq_zero_of_le_mulVec_blockOn hMnn (hD N hNC) (d := dN)
    (fun S => by simp only [hdN]; split_ifs; exacts [hp0 S, le_rfl])
    (fun S hS => by simp only [hdN, if_neg hS])
    (fun R hR => by
      rw [show dN R = p R from if_pos hR]
      refine (hpM R).trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
      beta_reduce
      by_cases hS : S ∈ N
      · rw [show dN S = p S from if_pos hS]
      · have : M R S = 0 := le_antisymm (not_lt.1 fun h => hS (hNcl R hR S h)) (hMnn R S)
        rw [this, zero_mul, zero_mul])
  have hpN : ∀ S ∈ N, p S = 0 := fun S hS => by
    have := congrFun hdN0 S
    simpa only [hdN, if_pos hS, Pi.zero_apply] using this
  -- the class rows are equalities, by the left vector `u`
  have hCrow : ∀ R ∈ C, ∀ S, S ∉ C → M R S * p S = 0 := fun R hR S hS => by
    rcases (hMnn R S).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · have hSN : S ∈ N := fun c hc hSc => hS (hcl.maximal S ⟨c, hc, hSc⟩
        ⟨R, hR, Matrix.reachable_of_apply_pos h⟩)
      rw [hpN S hSN, mul_zero]
  have hB : ∀ R ∈ C, (Matrix.blockOn M C *ᵥ p) R = (M *ᵥ p) R := fun R hR => by
    refine Finset.sum_congr rfl fun S _ => ?_
    beta_reduce
    by_cases hS : S ∈ C
    · rw [Matrix.blockOn_of_mem hR hS]
    · rw [Matrix.blockOn_of_notMem_right hS, zero_mul, hCrow R hR S hS]
  have hmem : ∀ R, 0 < u R → R ∈ C := fun R h => by_contra fun hR => h.ne' (hu0 R hR)
  have hu0' : ∀ R, 0 ≤ u R := fun R => by
    by_cases hR : R ∈ C
    · exact (hu R hR).le
    · rw [hu0 R hR]
  intro R hR
  rw [← hB R hR]
  exact (Matrix.mulVec_eq_of_vecMul_eq_smul_of_le (ρ := 1) hu0' (by rw [huM, one_smul])
    (by rw [sub_self, zero_mul]) (fun S hS => (hpM S).trans_eq (hB S (hmem S hS)).symm) R
    (hu R hR)).symm

/-- **A subharmonic vector vanishing at one coordinate of a class is zero.** Let `C` be a class of a
nonnegative matrix `M` with a positive left vector `u` fixed by the class block, every block of `M`
off `C` of spectral radius below one. A nonnegative `p ≤ M p` vanishing at one coordinate of `C` is
zero: first on the coordinates that do not reach `C`, then on `C` (summing against `u` turns the
rows of `C` into equalities, and the zero spreads through the class), then everywhere. -/
theorem eq_zero_of_le_mulVec_of_isClass {M : Matrix V V ℝ}
    (hMnn : ∀ i j, 0 ≤ M i j) {C : Set V} (hcl : Matrix.IsClass M C) {u : V → ℝ}
    (hu : ∀ i ∈ C, 0 < u i) (huM : u ᵥ* Matrix.blockOn M C = u)
    (hD : ∀ D : Set V, (∀ R ∈ D, R ∉ C) →
      spectralRadius ℂ ((Matrix.blockOn M D).map Complex.ofReal) < 1)
    {p : V → ℝ} (hp0 : ∀ S, 0 ≤ p S) (hpM : ∀ R, p R ≤ ∑ S, M R S * p S)
    {c : V} (hc : c ∈ C) (hpc : p c = 0) : p = 0 := by
  classical
  have hpeq : ∀ R ∈ C, p R = ∑ S, M R S * p S :=
    Matrix.eq_mulVec_of_le_mulVec_of_isClass hMnn hcl hu huM hD hp0 hpM
  -- the zero spreads through the class
  have hprop : ∀ k X, X ∈ C → p X = 0 → ∀ T ∈ C, 0 < (M ^ k) X T → p T = 0 := by
    intro k
    induction k with
    | zero =>
      intro X _ hX T _ h
      rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h with hXT
      · rwa [← hXT]
      · exact absurd h (lt_irrefl 0)
    | succ k ih =>
      intro X hXC hX T hT h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨Y, -, hY⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (g := fun Y => M X Y * (M ^ k) Y T) (by simpa using h)
      have hXY : 0 < M X Y := lt_of_le_of_ne (hMnn X Y) fun h0 => by
        rw [← h0, zero_mul] at hY; exact lt_irrefl _ hY
      have hYT : 0 < (M ^ k) Y T := pos_of_mul_pos_right hY (hMnn X Y)
      have hYC : Y ∈ C := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          rw [pow_zero, Matrix.one_apply] at hYT
          split_ifs at hYT with hYT'
          · exact hYT' ▸ hT
          · exact absurd hYT (lt_irrefl 0)
        · exact hcl.maximal Y ⟨T, hT, ⟨k, hk0, hYT⟩⟩ ⟨X, hXC, Matrix.reachable_of_apply_pos hXY⟩
      have hpY : p Y = 0 := by
        have hs := hpeq X hXC
        rw [hX] at hs
        have := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => mul_nonneg (hMnn X S) (hp0 S)).1
          hs.symm Y (Finset.mem_univ Y)
        exact (mul_eq_zero.1 this).resolve_left hXY.ne'
      exact ih Y hYC hpY T hT hYT
  have hpC : ∀ T ∈ C, p T = 0 := fun T hT => by
    obtain ⟨k, -, hk⟩ := hcl.connected c hc T hT
    exact hprop k c hc hpc T hT hk
  -- off the class
  exact Matrix.eq_zero_of_le_mulVec_blockOn hMnn (hD Cᶜ fun R hR => hR) hp0
    (fun S hS => hpC S (not_not.1 hS)) (fun R _ => hpM R)

end Matrix
