/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SupersolutionDefect
import PricedGrammars.Classical.Order.TsumMax

/-!
# Affine certificates for a nonnegative matrix

An affine system `z = d + M·z` with `M` nonnegative and subcritical has the Neumann solution
`(1 − M)⁻¹·d`. This file is the certificate calculus of such a system, stated entirely for real
matrices on a finite index type. Four directions are proved. Reading
the solution from an arbitrary state exhibits the shortfall as the Neumann solve of that state's
own defect. A state that passes the one-line check `d + M·z ≤ z` is an upper bound of the
solution, and dually a state with `z ≤ d + M·z` is a lower bound. Conversely, the mere existence
of a nonnegative state passing the check, with a source bounded below by a positive constant,
forces subcriticality: the state is then a strict Collatz–Wielandt witness with the explicit
margin `c / max_R z(R)`.

## Main results

* `Matrix.le_inv_one_sub_mulVec_of_le_add_mulVec` — for `M ≥ 0` with `ρ(M) < 1`, `z ≤ d + M·z` gives
  `z ≤ (1 − M)⁻¹·d`.
* `Matrix.inv_one_sub_mulVec_eq_sub_inv_one_sub_mulVec_defect` — the solution read from an arbitrary
  state: `(1 − M)⁻¹·d = z − (1 − M)⁻¹·(z − d − M·z)`, at `ρ(M) < 1`.
* `Matrix.inv_one_sub_mulVec_le_of_affine_le` — for `M ≥ 0` with `ρ(M) < 1`, `d + M·z ≤ z` gives
  `(1 − M)⁻¹·d ≤ z`.
* `Matrix.realRadius_lt_one_of_affine_le` and `Matrix.realRadius_lt_one_of_exists_affine_le` — a
  nonnegative state passing the check, for `M ≥ 0` at a source bounded below by `c > 0`, forces
  `ρ(M) < 1`.
* `Matrix.realRadius_lt_of_add_mulVec_le` — for `M ≥ 0`, `s > 0`, `d > 0` and `z ≥ 0` with
  `d + M z ≤ s·z`, `ρ(M) < s`.
* `Matrix.eq_ofReal_inv_one_sub_mulVec` — a finite solution in `[0, ∞]` of `e = b + M·e`, with
  `M, b ≥ 0` and `ρ(M) < 1`, is the vector `(1 − M)⁻¹·b`.

## Modeling decisions

* **The hypothesis is the real spectral radius** `realRadius M < 1`, converted to entrywise
  summability of the powers and to invertibility of `1 − M` through the bridges; the
  inverse is Mathlib's `Matrix.inv`, and every statement using it supplies the invertibility that
  keeps its junk value from firing.
* **Nonnegativity, positivity and the inequalities are entrywise and unbundled**, `∀ i j, 0 ≤ M i j`
  and `∀ i, u i ≤ v i`, matching the nonnegative-matrix engines.
* **The empty index is carried, not excluded.** There the complexified matrix lives in a trivial
  ring, its spectrum is empty and the radius is `0`; the converse direction therefore holds
  vacuously and is proved by a case split rather than by a nonemptiness hypothesis.
* **The margin is named through `Real.vectorMax`**, the largest entry of the witness, giving the
  Collatz–Wielandt ratio `1 − c / max_R z(R)`; it appears inside the proof, not in an exported
  statement.

## Scope

Only the directions above are proved, and the identification of a finite solution in `[0, ∞]`.
There is no claim that the certificate bound is attained, no rate for the Neumann partial sums, no
statement at a singular `1 − M`, no irreducibility or Perron eigenvector, and the converse gives
subcriticality with a margin only through the proof — the exported statement is the strict
inequality `ρ(M) < 1`.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6 (M-matrices).
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, 1981, ch. 1.

## Tags

Neumann series, resolvent, affine certificate, Collatz–Wielandt, spectral radius
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A linear subsolution is below the Neumann solution**: at a nonnegative subcritical `M`,
`z ≤ d + M·z` entrywise gives `z ≤ (1 − M)⁻¹·d`. -/
theorem le_inv_one_sub_mulVec_of_le_add_mulVec {M : Matrix V V ℝ} {d z : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : realRadius M < 1) (h : ∀ i, z i ≤ d i + (M *ᵥ z) i) (i : V) :
    z i ≤ ((1 - M)⁻¹ *ᵥ d) i := by
  have hsum : ∀ i j, Summable fun k => (M ^ k) i j := fun i j =>
    summable_pow_apply_of_realRadius_lt_one hρ i j
  have hdet : IsUnit (1 - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_realRadius_lt_one hρ)
  have hinv : ∀ i j, 0 ≤ (1 - M)⁻¹ i j := Matrix.inv_one_sub_nonneg hM hsum
  have hstep : ∀ j, ((1 - M) *ᵥ z) j ≤ d j := by
    intro j
    have hj : ((1 - M) *ᵥ z) j = z j - (M *ᵥ z) j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hj]
    linarith [h j]
  have hmono := Matrix.mulVec_mono hinv hstep i
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmono

/-- **The Neumann solution read from an arbitrary state**: at a subcritical `M` the solution of
`z = d + M·z` is any state minus the Neumann solve of that state's own defect. -/
theorem inv_one_sub_mulVec_eq_sub_inv_one_sub_mulVec_defect {M : Matrix V V ℝ}
    (hρ : realRadius M < 1) (d z : V → ℝ) :
    (1 - M)⁻¹ *ᵥ d = z - (1 - M)⁻¹ *ᵥ (z - d - M *ᵥ z) := by
  have hsum : ∀ i j, Summable fun k => (M ^ k) i j := fun i j =>
    summable_pow_apply_of_realRadius_lt_one hρ i j
  have hrw : z - d - M *ᵥ z = z - (d + M *ᵥ z) := sub_sub z d (M *ᵥ z)
  rw [hrw, Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum d,
    Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum (z - (d + M *ᵥ z))]
  exact Matrix.neumannSolve_eq_sub_defect hsum d z

/-- **A linear supersolution is above the Neumann solution**: at a nonnegative subcritical `M`,
`d + M·z ≤ z` entrywise gives `(1 − M)⁻¹·d ≤ z`. -/
theorem inv_one_sub_mulVec_le_of_affine_le {M : Matrix V V ℝ} {d z : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hρ : realRadius M < 1) (h : ∀ i, d i + (M *ᵥ z) i ≤ z i) (i : V) :
    ((1 - M)⁻¹ *ᵥ d) i ≤ z i := by
  have hsum : ∀ i j, Summable fun k => (M ^ k) i j := fun i j =>
    summable_pow_apply_of_realRadius_lt_one hρ i j
  rw [Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum d]
  exact Matrix.neumannSolve_le_of_residual_nonneg hsum hM (fun j => h j) i

/-- **Subcriticality from a linear supersolution**: for a nonnegative matrix `M`, a nonnegative
state passing the check `d + M·z ≤ z`, at a source bounded below by a positive constant, forces
`ρ(M) < 1`. -/
theorem realRadius_lt_one_of_affine_le {M : Matrix V V ℝ} {d z : V → ℝ} {c : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hc : 0 < c) (hcd : ∀ i, c ≤ d i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, d i + (M *ᵥ z) i ≤ z i) : realRadius M < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty]
    norm_num
  · have hMz : ∀ i, 0 ≤ (M *ᵥ z) i := fun i => Matrix.mulVec_nonneg hM hz i
    have hcz : ∀ i, c ≤ z i := fun i => le_trans (hcd i) (by linarith [h i, hMz i])
    have hzpos : ∀ i, 0 < z i := fun i => lt_of_lt_of_le hc (hcz i)
    have hzmax : ∀ i, z i ≤ Real.vectorMax z := fun i => le_ciSup (Finite.bddAbove_range z)
        i
    have hcmax : c ≤ Real.vectorMax z := le_trans (hcz (Classical.arbitrary V)) (hzmax _)
    have hmaxpos : 0 < Real.vectorMax z := lt_of_lt_of_le hc hcmax
    have hratio : 0 < c / Real.vectorMax z := div_pos hc hmaxpos
    have hratio1 : c / Real.vectorMax z ≤ 1 := (div_le_one hmaxpos).2 hcmax
    have hkey : ∀ i, (M *ᵥ z) i ≤ (1 - c / Real.vectorMax z) * z i := by
      intro i
      have h1 : c / Real.vectorMax z * z i ≤ c := by
        calc c / Real.vectorMax z * z i ≤ c / Real.vectorMax z
            * Real.vectorMax z :=
              mul_le_mul_of_nonneg_left (hzmax i) hratio.le
          _ = c := by field_simp
      have hexp : (1 - c / Real.vectorMax z) * z i = z i - c / Real.vectorMax z * z
          i := by
          ring
      rw [hexp]
      linarith [h i, hcd i]
    have hbound := realRadius_le_of_mulVec_le hM hzpos (by
        linarith : (0 : ℝ) ≤ 1 - c / Real.vectorMax z)
      hkey
    linarith

/-- **Subcriticality from the existence of a linear supersolution**, the form in which the
certificate is usually offered: for `M ≥ 0`, a source `d` bounded below by a positive constant and
some `z ≥ 0` with `d + M·z ≤ z`, `ρ(M) < 1`. -/
theorem realRadius_lt_one_of_exists_affine_le {M : Matrix V V ℝ} {d : V → ℝ} {c : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hc : 0 < c) (hcd : ∀ i, c ≤ d i)
    (hex : ∃ z : V → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, d i + (M *ᵥ z) i ≤ z i) : realRadius M < 1 := by
  obtain ⟨z, hz, h⟩ := hex
  exact realRadius_lt_one_of_affine_le hM hc hcd hz h

/-- **A strict affine supersolution bounds the radius strictly**: for an entrywise nonnegative
matrix `M`, a scale `s > 0`, a strictly positive `d` and a nonnegative `z` with
`d + M z ≤ s·z` coordinatewise, the real spectral radius of `M` is below `s`. -/
theorem realRadius_lt_of_add_mulVec_le {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {d z : V → ℝ} {s : ℝ} (hs : 0 < s) (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ i, d i + M.mulVec z i ≤ s * z i) : M.realRadius < s := by
  obtain ⟨c, hc, hcd⟩ := Finite.exists_pos_le_of_forall_pos (f := fun i => s⁻¹ * d i)
    fun i => mul_pos (inv_pos.2 hs) (hd i)
  have hN : ∀ i j, 0 ≤ (s⁻¹ • M) i j := fun i j => mul_nonneg (inv_nonneg.2 hs.le) (hM i j)
  have h1 := realRadius_lt_one_of_affine_le (d := fun i => s⁻¹ * d i) hN hc hcd hz fun i => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_add]
    calc s⁻¹ * (d i + M.mulVec z i) ≤ s⁻¹ * (s * z i) :=
          mul_le_mul_of_nonneg_left (h i) (inv_nonneg.2 hs.le)
      _ = z i := by field_simp
  rwa [realRadius_smul_of_nonneg hM (inv_pos.2 hs), inv_mul_lt_one₀ hs] at h1

/-- A finite solution in `[0, ∞]` of a nonnegative affine system `e = b + M·e` with `ρ(M) < 1` is
the vector `(1 − M)⁻¹·b`. -/
theorem eq_ofReal_inv_one_sub_mulVec {M : Matrix V V ℝ} {b : V → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hb : ∀ i, 0 ≤ b i)
    (hρ : M.realRadius < 1) {e : V → ℝ≥0∞} (hfin : ∀ i, e i ≠ ⊤)
    (he : ∀ i, e i = ENNReal.ofReal (b i) + ∑ j, ENNReal.ofReal (M i j) * e j) (i : V) :
    e i = ENNReal.ofReal (((1 - M)⁻¹ *ᵥ b) i) := by
  set r : V → ℝ := fun j => (e j).toReal with hr
  have hr0 : ∀ j, 0 ≤ r j := fun j => ENNReal.toReal_nonneg
  have her : ∀ j, e j = ENNReal.ofReal (r j) := fun j => (ENNReal.ofReal_toReal (hfin j)).symm
  have hsys : ∀ k, r k = b k + (M *ᵥ r) k := by
    intro k
    have h := he k
    have h2 : ENNReal.ofReal (b k) + ∑ j, ENNReal.ofReal (M k j) * e j =
        ENNReal.ofReal (b k + (M *ᵥ r) k) := by
      rw [ENNReal.ofReal_add (hb k) (Matrix.mulVec_nonneg hM hr0 k)]
      congr 1
      rw [Matrix.mulVec, dotProduct, ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (hM k j) (hr0 j)]
      exact Finset.sum_congr rfl fun j _ => by rw [her j, ENNReal.ofReal_mul (hM k j)]
    rw [h2, her k] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hr0 k)
      (add_nonneg (hb k) (Matrix.mulVec_nonneg hM hr0 k))).1 h
  have hdet := Matrix.isUnit_det_one_sub_of_realRadius_lt_one hρ
  have hb' : (1 - M) *ᵥ r = b := by
    funext k
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hsys k]
    ring
  rw [← hb', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, her i]

end Matrix
