/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# Subinvariant vectors and `ρ(A) < 1`: the chained (weakly chained) criterion

Let `A` be a square real matrix with nonnegative entries and `v` a strictly positive vector with
`A v ≤ v` coordinatewise. Call an index *strict* when `(A v) i < v i`. The spectral radius of `A`
is below one exactly when every index reaches a strict index along strictly positive entries of
`A`. Read at `v = 1` this is the classical criterion for a substochastic matrix, the spectral
form of the weakly chained diagonal dominance of `I − A`: every row reaches a row of sum below
one.

The sufficiency is elementary — the differences `v − A^K v = Σ_{k<K} A^k (v − A v)` become strictly
positive once `K` exceeds every reaching time, and a strict `K`-step Collatz–Wielandt bound
closes. The necessity uses that the indices reached from a non-chained index form a closed class
on which `v` is invariant, so the powers of `A` do not tend to zero.

## Main results

* `Matrix.spectrum_transpose`, `Matrix.spectralRadius_transpose` — the spectrum (over a
  commutative ring) and the spectral radius (over a normed field) of a square matrix are
  invariant under transposition.
* `Matrix.diagConj_pow` — diagonal rescaling by a strictly positive vector commutes with powers.
* `Matrix.spectralRadius_lt_one_of_pow_mulVec_lt` — strict `K`-step Collatz–Wielandt: for
  `A ≥ 0`, a strictly positive `d` with `A^K d < d` coordinatewise for some `K > 0` gives
  `ρ(A) < 1`.
* `Matrix.spectralRadius_lt_one_of_mulVec_le_of_reach` — weighted chained subinvariance:
  `A ≥ 0`, `v > 0`, `A v ≤ v`, and every index reaches a strict index give `ρ(A) < 1`.
* `Matrix.spectralRadius_lt_one_iff_reach_of_mulVec_le` — under `A ≥ 0`, `v > 0`, `A v ≤ v`,
  the reaching condition is also necessary.
* `Matrix.spectralRadius_lt_one_of_rowSum_le_of_reach`,
  `Matrix.spectralRadius_lt_one_iff_reach_of_rowSum_le` — the substochastic form (`v = 1`).

## Modeling decisions

* Nonnegativity, positivity and subinvariance are pointwise hypotheses
  (`∀ i j, 0 ≤ A i j`, `∀ i, 0 < v i`, `∀ i, (A *ᵥ v) i ≤ v i`); the order on `Matrix` is not
  used.
* The spectral radius of a real matrix is that of its complexification,
  `spectralRadius ℂ (A.map Complex.ofReal)`, a value in `ℝ≥0∞`; the index type is finite and
  nonempty.
* "Index `i` reaches index `j` along strictly positive entries" is written through the powers:
  `0 < (A ^ k) i j` for some `k`, where `k = 0` (the index itself) is allowed. For a nonnegative
  matrix this is the reflexive-transitive closure of the digraph of positive entries.

## Scope

* Only the strict bound `ρ(A) < 1` is characterised; no quantitative bound on `ρ(A)` is given
  here.
* The criterion is relative to the given subinvariant vector `v`: with another subinvariant vector
  the set of strict indices may change, and the theorem is applied to each separately.

## References

* J. G. Kemeny, J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, ch. III.
* P. N. Shivakumar, K. H. Chew, *A sufficient condition for nonvanishing of determinants*,
  Proc. Amer. Math. Soc. 43 (1974), 63–66.
* P. Azimzadeh, P. A. Forsyth, *Weakly chained matrices, policy iteration, and impulse control*,
  SIAM J. Numer. Anal. 54 (2016), 1341–1364.
* A. Berman, R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 2nd ed., 1981, ch. 1–2.

## Tags

nonnegative matrix, spectral radius, subinvariant vector, substochastic matrix, weakly chained
diagonally dominant, Collatz–Wielandt
-/

@[expose] public section

open scoped Matrix.Norms.Operator ENNReal NNReal

namespace Matrix

/-! ### Transpose invariance -/

section Transpose

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectrum of a square matrix over a commutative ring is invariant under transposition. -/
theorem spectrum_transpose {R : Type*} [CommRing R] (A : Matrix n n R) :
    spectrum R Aᵀ = spectrum R A := by
  ext r
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det]
  rw [show algebraMap R (Matrix n n R) r - Aᵀ = (algebraMap R (Matrix n n R) r - A)ᵀ by
    rw [transpose_sub, algebraMap_eq_diagonal, diagonal_transpose], det_transpose]

/-- The spectral radius of a square matrix over a normed field is invariant under
transposition. -/
theorem spectralRadius_transpose {𝕜 : Type*} [NormedField 𝕜] (A : Matrix n n 𝕜) :
    spectralRadius 𝕜 Aᵀ = spectralRadius 𝕜 A := by
  simp only [spectralRadius, spectrum_transpose]

end Transpose

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Diagonal similarity and powers -/

/-- Diagonal rescaling by a strictly positive vector commutes with powers:
`(D⁻¹AD)^k = D⁻¹A^kD`. -/
theorem diagConj_pow (A : Matrix n n ℝ) {d : n → ℝ} (hd : ∀ i, 0 < d i) (k : ℕ) :
    diagConj A d ^ k = diagConj (A ^ k) d := by
  induction k with
  | zero =>
      ext i j
      rw [pow_zero, pow_zero, diagConj_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, one_mul, div_self (hd i).ne']
      · rw [if_neg h, zero_mul, zero_div]
  | succ k ih =>
      ext i j
      rw [pow_succ, pow_succ, ih]
      simp only [Matrix.mul_apply, diagConj_apply]
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hi : d i ≠ 0 := (hd i).ne'
      have hl : d l ≠ 0 := (hd l).ne'
      field_simp

/-! ### The strict `K`-step Collatz–Wielandt bound -/

/-- **Strict `K`-step Collatz–Wielandt bound.** For an entrywise nonnegative matrix `A`, a
strictly positive vector `d` with `A^K d < d` coordinatewise for some `K > 0` certifies
`ρ(A) < 1`. -/
theorem spectralRadius_lt_one_of_pow_mulVec_lt [Nonempty n] {A : Matrix n n ℝ}
    {d : n → ℝ} {K : ℕ} (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 0 < d i) (hK : 0 < K)
    (h : ∀ i, ((A ^ K) *ᵥ d) i < d i) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [← spectralRadius_diagConj A hd]
  have hBnn : ∀ i j, 0 ≤ diagConj A d i j := diagConj_nonneg hA hd
  have hrow : ∀ i, ∑ j, ((diagConj A d) ^ (m + 1)) i j < 1 := by
    intro i
    rw [diagConj_pow A hd (m + 1), diagConj_rowSum, div_lt_one (hd i)]
    exact h i
  have hmap : ((diagConj A d).map Complex.ofReal) ^ (m + 1)
      = (((diagConj A d) ^ (m + 1)).map Complex.ofReal) :=
    ((diagConj A d).map_pow Complex.ofRealHom (m + 1)).symm
  have hnorm : ‖((diagConj A d).map Complex.ofReal) ^ (m + 1)‖₊ < 1 := by
    rw [hmap, linfty_opNNNorm_map_ofReal]
    exact linfty_opNNNorm_lt_one_of_rowSum_lt_one (pow_apply_nonneg hBnn (m + 1)) hrow
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ
    ((diagConj A d).map Complex.ofReal) m
  have h1 : (‖(1 : Matrix n n ℂ)‖₊ : ℝ≥0∞) = 1 := by rw [nnnorm_one, ENNReal.coe_one]
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  refine lt_of_le_of_lt hle ?_
  refine ENNReal.rpow_lt_one ?_ (by positivity)
  exact_mod_cast hnorm

/-! ### Chained subinvariance -/

/-- **Weighted chained subinvariance.** Let `A` be entrywise nonnegative and `v` strictly positive
with `A v ≤ v`. If from every index some index `j` with strict inequality `(A v) j < v j` is
reached along strictly positive entries (`0 < (A^k) i j` for some `k`, `k = 0` allowed), then
`ρ(A) < 1`. -/
theorem spectralRadius_lt_one_of_mulVec_le_of_reach [Nonempty n] {A : Matrix n n ℝ}
    {v : n → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hsub : ∀ i, (A *ᵥ v) i ≤ v i)
    (hreach : ∀ i, ∃ j k, 0 < (A ^ k) i j ∧ (A *ᵥ v) j < v j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  classical
  set s : n → ℝ := v - A *ᵥ v with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => by simp only [hs, Pi.sub_apply]; linarith [hsub i]
  have hbal : v = s + A *ᵥ v := by rw [hs, sub_add_cancel]
  have hpos : ∀ i, ∃ k, 0 < ((A ^ k) *ᵥ s) i := by
    intro i
    obtain ⟨j, k, hk, hj⟩ := hreach i
    refine ⟨k, ?_⟩
    rw [mulVec_apply_eq_sum]
    refine Finset.sum_pos' (fun l _ => mul_nonneg (pow_apply_nonneg hA k i l) (hs0 l))
      ⟨j, Finset.mem_univ j, mul_pos hk ?_⟩
    simp only [hs, Pi.sub_apply]
    linarith
  choose κ hκ using hpos
  set K : ℕ := Finset.univ.sup κ + 1 with hK
  have hcontr : ∀ i, ((A ^ K) *ᵥ v) i < v i := by
    intro i
    have h := eq_sum_range_add_pow_mulVec hbal K i
    have hsum : 0 < ∑ k ∈ Finset.range K, ((A ^ k) *ᵥ s) i :=
      Finset.sum_pos' (fun k _ => mulVec_nonneg (pow_apply_nonneg hA k) hs0 i)
        ⟨κ i, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))),
          hκ i⟩
    linarith
  exact spectralRadius_lt_one_of_pow_mulVec_lt hA hv (Nat.succ_pos _) hcontr

/-- **Chained subinvariance is exact.** For an entrywise nonnegative `A` and a strictly positive
subinvariant vector `v` (`A v ≤ v`), `ρ(A) < 1` if and only if every index reaches, along strictly
positive entries, an index at which the subinvariance is strict. -/
theorem spectralRadius_lt_one_iff_reach_of_mulVec_le [Nonempty n] {A : Matrix n n ℝ}
    {v : n → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i) (hsub : ∀ i, (A *ᵥ v) i ≤ v i) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
      ∀ i, ∃ j k, 0 < (A ^ k) i j ∧ (A *ᵥ v) j < v j := by
  classical
  refine ⟨fun hρ => ?_, spectralRadius_lt_one_of_mulVec_le_of_reach hA hv hsub⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  -- the indices reached from `i₀` all carry equality, and no positive entry leaves them
  set C : Set n := {j | ∃ k, 0 < (A ^ k) i₀ j} with hC
  have hCeq : ∀ j ∈ C, (A *ᵥ v) j = v j := by
    rintro j ⟨k, hk⟩
    exact le_antisymm (hsub j) (hi₀ j k hk)
  have hCclosed : ∀ j ∈ C, ∀ l, 0 < A j l → l ∈ C := by
    rintro j ⟨k, hk⟩ l hl
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, mul_apply]
    exact Finset.sum_pos' (fun m _ => mul_nonneg (pow_apply_nonneg hA k i₀ m) (hA m l))
      ⟨j, Finset.mem_univ j, mul_pos hk hl⟩
  have hi₀C : i₀ ∈ C := ⟨0, by simp⟩
  -- the restriction of `v` to `C` is a nonzero vector with `w ≤ A w`
  set w : n → ℝ := fun j => if j ∈ C then v j else 0 with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    simp only [hw]; split_ifs
    · exact (hv j).le
    · exact le_rfl
  have hle : ∀ j, w j ≤ (A *ᵥ w) j := by
    intro j
    by_cases hj : j ∈ C
    · have : (A *ᵥ w) j = (A *ᵥ v) j := by
        simp only [mulVec_apply_eq_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ C
        · simp [hw, hl]
        · have hAl : A j l = 0 :=
            le_antisymm (not_lt.mp fun h => hl (hCclosed j hj l h)) (hA j l)
          simp [hAl]
      rw [this, hCeq j hj]
      simp [hw, hj]
    · simp only [hw, hj, if_false]
      exact mulVec_nonneg hA hw0 j
  -- powers keep `w ≤ A^k w`, so the spectral radius is at least one
  have hpow : ∀ k j, w j ≤ ((A ^ k) *ᵥ w) j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
        intro j
        rw [pow_succ, ← mulVec_mulVec]
        exact (ih j).trans (mulVec_mono (pow_apply_nonneg hA k) hle j)
  have hlim : Filter.Tendsto (fun k => ((A ^ k) *ᵥ w) i₀) Filter.atTop (nhds 0) := by
    simp only [mulVec_apply_eq_sum]
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_pow_apply_of_spectralRadius_lt_one hρ i₀ j).mul_const (w j)
  have hwi : 0 < w i₀ := by simp only [hw, hi₀C, if_true]; exact hv i₀
  exact absurd (ge_of_tendsto hlim (Filter.Eventually.of_forall fun k => hpow k i₀))
    (not_le.mpr hwi)

/-- **Substochastic chained form.** An entrywise nonnegative matrix whose row sums are at most
one, and in which every index reaches, along strictly positive entries, a row of sum strictly
below one, has `ρ(A) < 1`. -/
theorem spectralRadius_lt_one_of_rowSum_le_of_reach [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1)
    (hreach : ∀ i, ∃ j k, 0 < (A ^ k) i j ∧ ∑ l, A j l < 1) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 :=
  spectralRadius_lt_one_of_mulVec_le_of_reach hA (fun _ => one_pos)
    (fun i => by simpa [mulVec_apply_eq_sum] using hrow i)
    (fun i => by simpa [mulVec_apply_eq_sum] using hreach i)

/-- **Substochastic chained form is exact.** For an entrywise nonnegative matrix with row sums at
most one, `ρ(A) < 1` if and only if every index reaches, along strictly positive entries, a row of
sum strictly below one. -/
theorem spectralRadius_lt_one_iff_reach_of_rowSum_le [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
      ∀ i, ∃ j k, 0 < (A ^ k) i j ∧ ∑ l, A j l < 1 := by
  simpa [mulVec_apply_eq_sum] using
    spectralRadius_lt_one_iff_reach_of_mulVec_le hA (fun _ => one_pos)
      (fun i => by simpa [mulVec_apply_eq_sum] using hrow i)

end Matrix
