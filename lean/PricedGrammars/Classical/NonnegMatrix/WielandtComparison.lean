/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Peripheral
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Primitive
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Wielandt's comparison theorem

A complex square matrix `B` whose entries are dominated in modulus by a nonnegative real matrix
`A`, `‖B i j‖ ≤ A i j`, has spectral radius at most that of `A`. When `A` is irreducible the
equality case is rigid: a point `μ` of the spectrum of `B` of modulus `ρ(A)` forces
`B = (μ / ‖μ‖) · D A D⁻¹` for a diagonal `D` with entries of modulus one, and conversely every
such `B` has spectral radius `ρ(A)`. In particular an entry dominated strictly makes the
inequality strict, and `1 − B` is invertible when `ρ(A) ≤ 1` and `B` is not of the form
`D A D⁻¹`.

## Main results

* `Matrix.norm_pow_apply_le_of_norm_le` — the domination passes to the powers:
  `‖(B ^ k) i j‖ ≤ (A ^ k) i j`.
* `Matrix.spectralRadius_le_of_norm_le` — **the comparison** `ρ(B) ≤ ρ(A)` for
  `‖B i j‖ ≤ A i j`, with no irreducibility and no nonempty index type assumed.
* `Matrix.exists_apply_eq_mul_conj_of_mem_spectrum` — **the equality case**: for irreducible `A`,
  `‖B i j‖ ≤ A i j` and `μ` in the spectrum of `B` with `ρ(A) ≤ ‖μ‖`, there are `d i` of modulus
  one with `B i j = μ / ‖μ‖ · d i · A i j · conj (d j)` for all `i, j`.
* `Matrix.spectralRadius_eq_of_apply_eq_mul_conj` — the converse: for irreducible `A`, `‖c‖ = 1`
  and `‖d i‖ = 1`, the matrix `c · d i · A i j · conj (d j)` has spectral radius `ρ(A)`.
* `Matrix.spectralRadius_lt_of_norm_lt` — strict comparison: for irreducible `A`,
  `‖B i j‖ ≤ A i j` everywhere and `<` at one entry give `ρ(B) < ρ(A)`.
* `Matrix.det_one_sub_ne_zero_of_norm_le` — for irreducible `A` with `ρ(A) ≤ 1` and
  `‖B i j‖ ≤ A i j`, `det (1 − B) ≠ 0` unless `B i j = d i · A i j · conj (d j)` for some `d`
  of modulus one.

## Modeling decisions

* `A` is a real matrix `Matrix n n ℝ` and `B` a complex one, over a finite index type; the
  domination `‖B i j‖ ≤ A i j` is entrywise, and it carries `A ≥ 0`. The spectral radius of `A`
  is that of its complexification `A.map Complex.ofReal`, valued in `ℝ≥0∞`, as throughout
  `PricedGrammars/Classical/NonnegMatrix/`; the spectrum of `B` is that of the complex algebra
  `Matrix n n ℂ`, whose norm (needed for the spectral radius to be attained) is the scoped
  `L∞` operator norm.
* The diagonal similarity `D A D⁻¹` with `‖D i i‖ = 1` is written entrywise,
  `d i · A i j · conj (d j)`, since `conj (d j) = (d j)⁻¹` for a unit-modulus `d j`; the phase
  `e^{iφ}` is `μ / ‖μ‖`.
* The equality case takes `ρ(A) ≤ ‖μ‖` rather than `=`: the reverse inequality is the comparison
  itself.

## Scope

* The equality case and the strict comparison assume `A` irreducible; the reducible case is not
  covered.
* The comparison is for a single pair `A`, `B`; no statement is made about the eigenvectors of
  `B` beyond what the proof uses, nor about points of the spectrum of modulus `< ρ(A)`.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950), 642–648.
E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (1981), Thm. 1.5;
R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, Thm. 8.4.5.

## Tags

Wielandt, spectral radius, nonnegative matrix, irreducible matrix, Perron–Frobenius
-/

@[expose] public section

open scoped Matrix.Norms.Operator ENNReal NNReal ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Domination passes to the powers.** If `‖B i j‖ ≤ A i j` entrywise, then
`‖(B ^ k) i j‖ ≤ (A ^ k) i j` for every `k`. -/
theorem norm_pow_apply_le_of_norm_le {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hAB : ∀ i j, ‖B i j‖ ≤ A i j) (k : ℕ) (i j : n) : ‖(B ^ k) i j‖ ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [Matrix.one_apply_ne hij]
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (ih i l) (hAB l j) (norm_nonneg _) ((norm_nonneg _).trans (ih i l))

/-- **Wielandt's comparison.** A complex matrix whose entries are dominated in modulus by a
real matrix `A` has spectral radius at most `ρ(A)`; by Gelfand's formula on the dominated
powers. -/
theorem spectralRadius_le_of_norm_le {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hAB : ∀ i j, ‖B i j‖ ≤ A i j) :
    spectralRadius ℂ B ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have : spectrum ℂ B = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      exact h (isUnit_of_subsingleton _)
    simp [spectralRadius]
  · have h := spectralRadius_le_of_pow_nnnorm_le_mul (c := 1) (a := B)
      (b := A.map Complex.ofReal) fun k => ?_
    · simpa using h
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_le_coe, map_ofReal_pow,
      Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
    refine Finset.sup_mono_fun fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h1 := norm_pow_apply_le_of_norm_le hAB k i j
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Matrix.map_apply, Complex.norm_real,
      Real.norm_of_nonneg ((norm_nonneg _).trans h1)]
    exact h1

/-- **The equality case of Wielandt's comparison.** For irreducible `A` and `‖B i j‖ ≤ A i j`,
a point `μ` of the spectrum of `B` with `ρ(A) ≤ ‖μ‖` forces `B = (μ / ‖μ‖) · D A D⁻¹` for a
diagonal `D` of unit-modulus entries `d i`: `B i j = μ / ‖μ‖ · d i · A i j · conj (d j)`.
The modulus of an eigenvector at `μ` is a Perron vector of `A`, and the phases of the
eigenvector give `d`. -/
theorem exists_apply_eq_mul_conj_of_mem_spectrum {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hA : A.IsIrreducible) (hAB : ∀ i j, ‖B i j‖ ≤ A i j) {μ : ℂ} (hμ : μ ∈ spectrum ℂ B)
    (hμA : spectralRadius ℂ (A.map Complex.ofReal) ≤ ‖μ‖₊) :
    ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧
      ∀ i j, B i j = μ / ‖μ‖ * d i * A i j * conj (d j) := by
  obtain ⟨v, hv, hev⟩ := exists_eigenvector_of_mem_spectrum hμ
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (Subsingleton.elim _ _)
  obtain ⟨l, z, r, hl, hz, hr, hlA, hAz, -, hspec⟩ := exists_perron_pair hA
  have hμr : ‖μ‖ = r := by
    have hle : (‖μ‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r :=
      (spectrum.nnnorm_le_spectralRadius hμ).trans
        ((spectralRadius_le_of_norm_le hAB).trans hspec.le)
    have hge : ENNReal.ofReal r ≤ ‖μ‖₊ := hspec ▸ hμA
    have h := le_antisymm hle hge
    rw [← enorm_eq_nnnorm, ← ofReal_norm,
      ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hr.le] at h
    exact h
  set w : n → ℝ := fun j => ‖v j‖ with hw
  have hrow : ∀ i, ∑ j, B i j * v j = μ * v i := by
    intro i
    have h := congrFun hev i
    rwa [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h
  have hsub : ∀ i, r * w i ≤ ∑ j, ‖B i j‖ * w j := by
    intro i
    rw [← hμr, hw, ← norm_mul, ← hrow i]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hBA : ∀ i, ∑ j, ‖B i j‖ * w j ≤ (A *ᵥ w) i := by
    intro i
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (norm_nonneg _)
  have hfix : ∀ i, (A *ᵥ w) i = r * w i := by
    have hlv : ∀ j, (l ᵥ* (r⁻¹ • A)) j = l j := by
      intro j
      rw [Matrix.vecMul_smul, Pi.smul_apply, hlA j, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hr.ne', one_mul]
    have hd : ∀ i, w i ≤ ((r⁻¹ • A) *ᵥ w) i := by
      intro i
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      calc w i = r⁻¹ * (r * w i) := by field_simp
        _ ≤ r⁻¹ * (A *ᵥ w) i :=
          mul_le_mul_of_nonneg_left ((hsub i).trans (hBA i)) (inv_pos.mpr hr).le
    intro i
    have h := mulVec_eq_of_le_mulVec hl hlv hd i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    field_simp
  have hwpos : ∀ i, 0 < w i := by
    have hwne : ∃ j, 0 < w j := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact hv (funext fun i => norm_eq_zero.mp (le_antisymm (hcon i) (norm_nonneg _)))
    exact pos_of_mulVec_eq_of_isIrreducible hA hr (fun _ => norm_nonneg _) hwne hfix
  have hrowEq : ∀ i, ∑ j, ‖B i j‖ * w j = r * w i := fun i =>
    le_antisymm ((hBA i).trans (hfix i).le) (hsub i)
  have hentry : ∀ i j, ‖B i j‖ = A i j := by
    intro i j
    have hzero : ∑ k, (A i k - ‖B i k‖) * w k = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [hrowEq i, ← hfix i, Matrix.mulVec_apply_eq_sum, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (sub_nonneg.mpr (hAB i k)) (hwpos k).le).mp hzero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with h | h
    · linarith
    · exact absurd h (hwpos j).ne'
  have hnormSq : ∀ x : ℂ, x * conj x = ((‖x‖ : ℝ) : ℂ) ^ 2 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  refine ⟨fun i => v i / (w i : ℂ), fun i => ?_, fun i j => ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hwpos i).le]
    exact div_self (hwpos i).ne'
  have hc : ∀ k, B i k * v k * conj (μ * v i) = ((‖B i k * v k * conj (μ * v i)‖ : ℝ) : ℂ) := by
    apply eq_ofReal_norm_of_sum_eq
    rw [← Finset.sum_mul, hrow i, hnormSq]
    have h : ∑ k, ‖B i k * v k * conj (μ * v i)‖ = (∑ k, ‖B i k‖ * w k) * ‖μ * v i‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
    rw [h, hrowEq i, norm_mul, hμr]
    push_cast
    ring
  have hcj := hc j
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, hentry, hμr] at hcj
  have hK : ((r * w i * w j : ℝ) : ℂ) ≠ 0 := by
    have := mul_pos (mul_pos hr (hwpos i)) (hwpos j)
    exact_mod_cast this.ne'
  have hμc := hnormSq μ
  have hvi := hnormSq (v i)
  have hvj := hnormSq (v j)
  rw [hμr] at hμc
  have key : B i j * ((r * w i * w j : ℝ) : ℂ) = μ * v i * A i j * conj (v j) := by
    refine mul_right_cancel₀ hK ?_
    simp only [hw]
    push_cast at hcj ⊢
    rw [map_mul] at hcj
    linear_combination (μ * v i * conj (v j)) * hcj - B i j * (w i : ℂ) ^ 2 * (w j : ℂ) ^ 2 * hμc
      - B i j * (μ * conj μ) * (w j : ℂ) ^ 2 * hvi
      - B i j * (μ * conj μ) * (v i * conj (v i)) * hvj
  rw [hμr, map_div₀, Complex.conj_ofReal]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hwi : (w i : ℂ) ≠ 0 := by exact_mod_cast (hwpos i).ne'
  have hwj : (w j : ℂ) ≠ 0 := by exact_mod_cast (hwpos j).ne'
  push_cast at key
  field_simp
  linear_combination key

/-- **Strict comparison.** For irreducible `A`, `‖B i j‖ ≤ A i j` everywhere with strict
inequality at one entry gives `ρ(B) < ρ(A)`. -/
theorem spectralRadius_lt_of_norm_lt {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hA : A.IsIrreducible) (hAB : ∀ i j, ‖B i j‖ ≤ A i j) {i₀ j₀ : n}
    (hlt : ‖B i₀ j₀‖ < A i₀ j₀) :
    spectralRadius ℂ B < spectralRadius ℂ (A.map Complex.ofReal) := by
  refine lt_of_le_of_ne (spectralRadius_le_of_norm_le hAB) fun heq => ?_
  have hne : Nonempty n := ⟨i₀⟩
  obtain ⟨-, r, -, hr, -, hspec⟩ := exists_perron hA
  obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  obtain ⟨d, hd, hB⟩ := exists_apply_eq_mul_conj_of_mem_spectrum hA hAB hμ (heq ▸ hnorm.ge)
  have hμ0 : ‖μ‖ ≠ 0 := by
    intro h0
    have h1 : (‖μ‖₊ : ℝ≥0∞) = 0 := by
      rw [ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, coe_nnnorm, h0]
    rw [h1, heq, hspec, eq_comm, ENNReal.ofReal_eq_zero] at hnorm
    exact absurd hnorm (not_le.mpr hr)
  have h := congrArg norm (hB i₀ j₀)
  rw [norm_mul, norm_mul, norm_mul, norm_div, Complex.norm_real, norm_norm, Complex.norm_conj,
    hd, hd, div_self hμ0, Complex.norm_real, Real.norm_of_nonneg (hA.nonneg i₀ j₀)] at h
  rw [h] at hlt
  linarith

/-- **The converse of the equality case.** For irreducible `A`, a phase `‖c‖ = 1` and
unit-modulus `d i`, the matrix `B i j = c · d i · A i j · conj (d j)` has spectral radius
`ρ(A)`: `c · ρ(A)` is an eigenvalue of `B`, at the Perron vector of `A` twisted by `d`. -/
theorem spectralRadius_eq_of_apply_eq_mul_conj {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hA : A.IsIrreducible) {c : ℂ} (hc : ‖c‖ = 1) {d : n → ℂ} (hd : ∀ i, ‖d i‖ = 1)
    (hB : ∀ i j, B i j = c * d i * A i j * conj (d j)) :
    spectralRadius ℂ B = spectralRadius ℂ (A.map Complex.ofReal) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [spectralRadius]
  have hAB : ∀ i j, ‖B i j‖ ≤ A i j := fun i j => by
    rw [hB, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hc, hd, hd, Complex.norm_real,
      Real.norm_of_nonneg (hA.nonneg i j)]
    simp
  refine le_antisymm (spectralRadius_le_of_norm_le hAB) ?_
  obtain ⟨z, r, hz, hr, hAz, hspec⟩ := exists_perron hA
  have hdd : ∀ j, conj (d j) * d j = 1 := fun j => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
    simp
  have hev : B *ᵥ (fun i => d i * z i) = (c * r) • fun i => d i * z i := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
    have h := hAz i
    rw [Matrix.mulVec_apply_eq_sum] at h
    calc ∑ j, B i j * (d j * z j)
        = c * d i * ∑ j, ((A i j * z j : ℝ) : ℂ) * (conj (d j) * d j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hB]
          push_cast
          ring
      _ = c * r * (d i * z i) := by
          simp_rw [hdd, mul_one]
          rw [← Complex.ofReal_sum, h]
          push_cast
          ring
  have hx : (fun i => d i * z i) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := hn
    have h1 := congrFun h0 i
    simp only [Pi.zero_apply, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := hd i
      rw [h1, norm_zero] at this
      exact zero_ne_one this
    · exact (hz i).ne' (by exact_mod_cast h1)
  have hmem := mem_spectrum_of_eigenvector hx hev
  have hle := spectrum.nnnorm_le_spectralRadius hmem
  rw [hspec]
  refine le_trans (le_of_eq ?_) hle
  rw [← enorm_eq_nnnorm, ← ofReal_norm, norm_mul, hc, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le]

/-- **Invertibility of `1 − B`.** For irreducible `A` with `ρ(A) ≤ 1` and `‖B i j‖ ≤ A i j`,
`1 − B` is invertible unless `B i j = d i · A i j · conj (d j)` for unit-modulus `d i`. -/
theorem det_one_sub_ne_zero_of_norm_le {A : Matrix n n ℝ} {B : Matrix n n ℂ}
    (hA : A.IsIrreducible) (hAB : ∀ i j, ‖B i j‖ ≤ A i j)
    (hρ : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1)
    (hB : ¬ ∃ d : n → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∀ i j, B i j = d i * A i j * conj (d j)) :
    (1 - B).det ≠ 0 := by
  intro hdet
  have hmem : (1 : ℂ) ∈ spectrum ℂ B := by
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    exact hdet
  obtain ⟨d, hd, hBd⟩ := exists_apply_eq_mul_conj_of_mem_spectrum hA hAB hmem (by simpa using hρ)
  exact hB ⟨d, hd, fun i j => by simpa using hBd i j⟩

end Matrix
