/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronSimplicity

/-!
# Primitive matrices: peripheral dominance and the power limit

For a **primitive** nonnegative matrix — mathlib's `Matrix.IsPrimitive`, i.e.
nonnegative with some entrywise-positive power — on a nonempty finite index type,
the Perron root `ρ(A)` is the only point of the spectrum on the circle of radius
`ρ(A)`, and consequently the normalised powers `A^k / ρ^k` converge to the
rank-one Perron projection, geometrically in norm.

Irreducibility alone does not give this: the permutation matrix `!![0,1;1,0]`
is irreducible, has `ρ = 1`, `−1` is also in its spectrum, and its square is `1`,
so its powers alternate (`Matrix.isIrreducible_swap_and_neg_one_mem_spectrum`).

## Main definitions

* `Matrix.offPerron A z l` — the off-Perron part `A·(1 − z ℓᵀ)`.

## Main results

* `Matrix.norm_lt_of_mem_spectrum_of_ne` — **strict peripheral dominance**: for a nonnegative
  matrix with an entrywise-positive power and strictly positive left and right eigenvectors at
  a root `ρ > 0`, every point of the spectrum other than `ρ` has modulus `< ρ`.
  `Matrix.IsPrimitive.norm_lt_of_mem_spectrum_of_ne` is the same from `Matrix.IsPrimitive`.
* `Matrix.eq_of_norm_eq_of_pow_pos` — under the same hypotheses, every complex eigenvalue of
  modulus `ρ` is `ρ` (Wielandt's phase argument).
* `Matrix.spectralRadius_offPerron_lt` — the same hypotheses with the pair normalised
  (`l ⬝ᵥ z = 1`) give a spectral gap: `ρ(offPerron A z l) < ρ`.
* `Matrix.isIrreducible_swap_and_neg_one_mem_spectrum` — `!![0,1;1,0]` is irreducible of spectral
  radius `1`, has `−1` in its spectrum and squares to `1`.
* `Matrix.pow_eq_smul_vecMulVec_add` — the exact split `M^k = ρ^k·z ℓᵀ + N^k` for `k ≥ 1`,
  for any real matrix with a normalised right/left eigenpair at `ρ` (no positivity needed).
* `Matrix.exists_geometric_of_spectralRadius_lt` — Gelfand, quantitative: `ρ(B) < ρ` gives
  `‖B^k‖ ≤ C·r^k` with `r < ρ` at every `k`.
* `Matrix.exists_geometric_pow_sub_vecMulVec`, `Matrix.tendsto_pow_apply_div_pow` — geometric
  convergence in norm, and entrywise convergence, of `A^k/ρ^k` to `z ℓᵀ`, assuming the
  normalised eigenpair and the spectral gap of the off-Perron part as hypotheses.
* `Matrix.exists_geometric_pow_limit` — everything at once, from `Matrix.IsPrimitive` alone.
* `Matrix.exists_spectralProj_tendsto_pow` — for a primitive matrix the entrywise limit of
  `A^k/ρ^k` is an idempotent of rank one commuting with `A` whose range is the maximal
  generalized eigenspace at `ρ`.
* `Matrix.eventually_pow_apply_pos` — for a primitive matrix every entry of `A^k` is eventually
  strictly positive (no effective bound).
* `Matrix.IsPrimitive.tendsto_pow_mulVec` — for a primitive real matrix with a normalised positive
  eigenpair `l ᵥ* A = ρ • l`, `A *ᵥ z = ρ • z`, `l ⬝ᵥ z = 1` at `ρ > 0`: `ρ^{-k} A^k w → ⟨l, w⟩ z`
  for every vector `w`.
* `Matrix.IsPrimitive.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le` — under the same
  hypotheses, every entry of `(ρ ^ k)⁻¹ • A ^ k - vecMulVec z l` is at most `C θ ^ k` in absolute
  value, for some `C ≥ 0` and `0 ≤ θ < 1`, at every `k` including `k = 0`.
* `Matrix.mulVec_eq_of_vecMul_eq_smul_of_le`, `Matrix.mulVec_eq_of_vecMul_eq_of_mulVec_le`,
  `Matrix.eq_one_and_mulVec_eq_of_vecMul_eq_smul_of_le` — the equality cases of a subinvariant
  or superinvariant vector against a nonnegative left eigenvector, on its support.

## Modeling decisions

* Matrices are real; the spectrum and the spectral radius are those of the complexified matrix
  `A.map Complex.ofReal`, the radius valued in `ℝ≥0∞` and compared with a real `ρ` through
  `ENNReal.ofReal ρ`. Complex eigenvectors are of `A.map Complex.ofReal`.
* The Perron data enter as hypotheses in the general statements (`l ᵥ* A = ρ • l` and
  `A *ᵥ z = ρ • z`, with `l`, `z` strictly positive and `ρ > 0` in those that need it), and are
  produced from `Matrix.IsPrimitive` only in the packaged statements; positivity of a power is the
  explicit hypothesis `∀ i j, 0 < (A ^ k) i j`.
* The projection is the outer product `Matrix.vecMulVec z l` with normalisation `l ⬝ᵥ z = 1`;
  the off-Perron part is `A * (1 - vecMulVec z l)`.
* Matrix norms are the `L∞` operator (largest row sum) norms, from the scoped Matrix.Norms.Operator
  instances.
* Convergence is stated along `atTop` for `k : ℕ`; the norm bounds on `A^k/ρ^k − z ℓᵀ` are for
  `k ≥ 1`, the entrywise bound
  `Matrix.IsPrimitive.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le` for every `k`.

## Scope

* The statements on the peripheral spectrum assume an entrywise-positive power. Imprimitive
  irreducible matrices are not treated in this module.
* `Matrix.exists_geometric_pow_sub_vecMulVec` and `Matrix.tendsto_pow_apply_div_pow` assume the
  spectral gap; it is proved only under the positive-power hypotheses.
* The constants `C`, `θ` (and `r`) are existential: no explicit rate in terms of the second
  eigenvalue modulus is given, and the eventual-positivity threshold is not effective.
* The statements on the peripheral spectrum, and the packaged statements from `Matrix.IsPrimitive`,
  do not cover reducible matrices.

## Implementation notes

Peripheral dominance: the entrywise modulus of a peripheral eigenvector is subinvariant
(`Matrix.le_mulVec_norm`), becomes a Perron vector when tested against the left Perron vector
(`Matrix.mulVec_norm_eq`), is strictly positive (`Matrix.norm_pos_of_pow_pos`), and equality
in the triangle inequality along a positive power aligns the phases
(`Matrix.apply_eq_of_pos`), giving `μ^k = ρ^k` and `μ^{k+1} = ρ^{k+1}`, hence `μ = ρ`.
The power limit then follows from the exact split and the quantitative Gelfand bound.
`Matrix.exists_perron_spectralProj` identifies `z ℓᵀ` with the spectral projection.

## References

H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. **52** (1950),
642–648 — the phase argument. E. Seneta, *Non-negative Matrices and Markov
Chains*, 2nd ed., Springer (1981), §1.1–1.2 and Theorem 1.2.

## Tags

Perron-Frobenius, primitive matrix, power limit, spectral projection

-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator NNReal ENNReal

open Matrix Filter

/-! ## A point of the spectrum is bounded by the spectral radius -/

namespace spectrum

/-- Every point of the spectrum is bounded in norm by the spectral radius, which is
defined as a supremum over the spectrum. -/
theorem nnnorm_le_spectralRadius {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {a : A} {μ : ℂ} (h : μ ∈ spectrum ℂ a) : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
  unfold spectralRadius
  exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ a) => (‖k‖₊ : ℝ≥0∞)) μ h

end spectrum

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Eigenvectors and the spectrum of a matrix over `ℂ` -/

/-- Points of the spectrum of a complex matrix are eigenvalues. -/
theorem exists_eigenvector_of_mem_spectrum {M : Matrix n n ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ M) : ∃ v : n → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have hE : Module.End.HasEigenvalue (Matrix.toLin' M) μ :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr (by rwa [Matrix.spectrum_toLin'])
  obtain ⟨x, hx⟩ := hE.exists_hasEigenvector
  refine ⟨x, hx.2, ?_⟩
  have := Module.End.mem_eigenspace_iff.mp hx.1
  simpa [Matrix.toLin'_apply] using this

/-- Eigenvalues of a complex matrix lie in its spectrum. -/
theorem mem_spectrum_of_eigenvector {M : Matrix n n ℂ} {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (hev : M *ᵥ v = μ • v) : μ ∈ spectrum ℂ M := by
  have hE : Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
    exact Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.toLin'_apply] using hev)
  rwa [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at hE

/-- An eigenvector of a complex matrix is an eigenvector of each of its powers. -/
theorem pow_mulVec_eq_smul {M : Matrix n n ℂ} {v : n → ℂ} {μ : ℂ}
    (h : M *ᵥ v = μ • v) (m : ℕ) : (M ^ m) *ᵥ v = μ ^ m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, pow_succ', Matrix.mulVec_smul, h]
      ext i
      simp [mul_comm, mul_assoc, mul_left_comm]

/-! ## Equality in the triangle inequality -/

/-- A finite family of complex numbers whose sum equals the sum of their moduli
consists of nonnegative reals. -/
theorem eq_ofReal_norm_of_sum_eq {ι : Type*} [Fintype ι] {c : ι → ℂ}
    (h : ∑ j, c j = ((∑ j, ‖c j‖ : ℝ) : ℂ)) (j : ι) : c j = ((‖c j‖ : ℝ) : ℂ) := by
  have hre : ∑ i, (c i).re = ∑ i, ‖c i‖ := by
    have h' := congrArg Complex.re h
    simpa using h'
  have hle : ∀ i ∈ (Finset.univ : Finset ι), (c i).re ≤ ‖c i‖ :=
    fun i _ => Complex.re_le_norm _
  have hj := (Finset.sum_eq_sum_iff_of_le hle).mp hre j (Finset.mem_univ j)
  exact RCLike.norm_le_re_iff_eq_norm.mp (le_of_eq hj.symm)

/-! ## A positive left fixed vector rigidifies subinvariance -/

omit [DecidableEq n] in
/-- **The equality case against a nonnegative left eigenvector**: if `u ≥ 0`, `uB = ρ u`,
`(ρ - 1) ⟨u, d⟩ ≤ 0` and `dᵢ ≤ (Bd)ᵢ` at every `i` with `uᵢ > 0`, then `(Bd)ᵢ = dᵢ` at every
such `i`. -/
theorem mulVec_eq_of_vecMul_eq_smul_of_le {B : Matrix n n ℝ} {u d : n → ℝ} {ρ : ℝ}
    (hu : ∀ i, 0 ≤ u i) (huB : u ᵥ* B = ρ • u) (hρ : (ρ - 1) * (u ⬝ᵥ d) ≤ 0)
    (hle : ∀ i, 0 < u i → d i ≤ (B *ᵥ d) i) : ∀ i, 0 < u i → (B *ᵥ d) i = d i := by
  intro i hi
  have hgap : ∀ j, 0 ≤ u j * ((B *ᵥ d) j - d j) := fun j => by
    rcases (hu j).lt_or_eq with h | h
    · exact mul_nonneg h.le (sub_nonneg.2 (hle j h))
    · rw [← h, zero_mul]
  have hsum : ∑ j, u j * ((B *ᵥ d) j - d j) = 0 := by
    refine le_antisymm (le_of_eq_of_le ?_ hρ) (Finset.sum_nonneg fun j _ => hgap j)
    change u ⬝ᵥ (B *ᵥ d - d) = (ρ - 1) * (u ⬝ᵥ d)
    rw [dotProduct_sub, dotProduct_mulVec, huB, smul_dotProduct, smul_eq_mul, sub_one_mul]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hgap j).1 hsum i (Finset.mem_univ i)
  have h' := (mul_eq_zero.1 h).resolve_left hi.ne'
  linarith

omit [DecidableEq n] in
/-- **A subinvariant vector is invariant where the left fixed vector is positive**: if `u ≥ 0`,
`uB = u` and `(Be)ᵢ ≤ eᵢ` at every `i` with `uᵢ > 0`, then `(Be)ᵢ = eᵢ` at every such `i`. -/
theorem mulVec_eq_of_vecMul_eq_of_mulVec_le {B : Matrix n n ℝ} {u e : n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (huB : u ᵥ* B = u) (hle : ∀ i, 0 < u i → (B *ᵥ e) i ≤ e i) :
    ∀ i, 0 < u i → (B *ᵥ e) i = e i := by
  intro i hi
  have h := mulVec_eq_of_vecMul_eq_smul_of_le (d := -e) (ρ := 1) hu (by rw [huB, one_smul])
    (by rw [sub_self, zero_mul]) (fun j hj => by rw [mulVec_neg]; exact neg_le_neg (hle j hj)) i hi
  rw [mulVec_neg] at h
  exact neg_inj.1 h

omit [DecidableEq n] in
/-- **The equality case at a left eigenvalue at most one**: if `u ≥ 0`, `uB = ρ u` with `ρ ≤ 1`,
`⟨u, d⟩ > 0` and `dᵢ ≤ (Bd)ᵢ` at every `i` with `uᵢ > 0`, then `ρ = 1` and `(Bd)ᵢ = dᵢ` at
every such `i`. -/
theorem eq_one_and_mulVec_eq_of_vecMul_eq_smul_of_le {B : Matrix n n ℝ} {u d : n → ℝ} {ρ : ℝ}
    (hu : ∀ i, 0 ≤ u i) (huB : u ᵥ* B = ρ • u) (hρ : ρ ≤ 1) (hud : 0 < u ⬝ᵥ d)
    (hle : ∀ i, 0 < u i → d i ≤ (B *ᵥ d) i) :
    ρ = 1 ∧ ∀ i, 0 < u i → (B *ᵥ d) i = d i := by
  have hρ1 : ρ = 1 := by
    have h : 0 ≤ u ⬝ᵥ (B *ᵥ d - d) := Finset.sum_nonneg fun j _ => by
      rcases (hu j).lt_or_eq with h | h
      · exact mul_nonneg h.le (sub_nonneg.2 (hle j h))
      · rw [← h, zero_mul]
    rw [dotProduct_sub, dotProduct_mulVec, huB, smul_dotProduct, smul_eq_mul, ← sub_one_mul] at h
    have : 0 ≤ ρ - 1 := nonneg_of_mul_nonneg_left h hud
    linarith
  exact ⟨hρ1, mulVec_eq_of_vecMul_eq_smul_of_le hu huB (by rw [hρ1, sub_self, zero_mul]) hle⟩

omit [DecidableEq n] in
/-- **A pointwise inequality tested against a positive left fixed vector is an
equality.** If `ℓ` is strictly positive with `ℓᵀM = ℓ` and `d ≤ M·d` pointwise,
then `M·d = d`. The `ℓ`-weighted sums of the two sides agree, so a pointwise
`≥` summing to an equality is an equality. -/
theorem mulVec_eq_of_le_mulVec {M : Matrix n n ℝ} {d l : n → ℝ}
    (hl : ∀ i, 0 < l i) (hlM : ∀ j, (l ᵥ* M) j = l j)
    (hd : ∀ i, d i ≤ (M *ᵥ d) i) (i : n) : (M *ᵥ d) i = d i :=
  mulVec_eq_of_vecMul_eq_smul_of_le (ρ := 1) (fun j => (hl j).le)
    ((funext hlM).trans (one_smul ℝ l).symm) (by rw [sub_self, zero_mul]) (fun j _ => hd j) i (hl i)

/-! ## The modulus of a peripheral eigenvector -/

section Peripheral

variable {A : Matrix n n ℝ} {μ : ℂ} {v : n → ℂ}

omit [DecidableEq n] in
/-- **Entrywise-absolute subinvariance.** The entrywise modulus of a complex eigenvector of a
nonnegative matrix is subinvariant at the modulus of its eigenvalue. -/
theorem le_mulVec_norm (hA : ∀ i j, 0 ≤ A i j)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (i : n) :
    ‖μ‖ * ‖v i‖ ≤ (A *ᵥ fun j => ‖v j‖) i := by
  have hrowsum : ∑ j, (A i j : ℂ) * v j = μ * v i := by
    have h := congrFun hev i
    rw [Matrix.mulVec_apply_eq_sum] at h
    simpa [Matrix.map_apply] using h
  rw [show ‖μ‖ * ‖v i‖ = ‖μ * v i‖ from (norm_mul _ _).symm, ← hrowsum,
    Matrix.mulVec_apply_eq_sum]
  refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA i j)]

omit [DecidableEq n] in
/-- **Collatz–Wielandt equality.** Subinvariance at the Perron root, tested against a strictly
positive left Perron vector, is an equality: the modulus of a peripheral eigenvector is itself a
Perron vector. Here `A` has nonnegative entries and `ρ > 0`. -/
theorem mulVec_norm_eq (hA : ∀ i j, 0 ≤ A i j) {l : n → ℝ} (hl : ∀ i, 0 < l i)
    {ρ : ℝ} (hρ : 0 < ρ) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = ρ) (i : n) :
    (A *ᵥ fun j => ‖v j‖) i = ρ * ‖v i‖ := by
  have hsub : ∀ i, ρ * ‖v i‖ ≤ (A *ᵥ fun j => ‖v j‖) i := by
    intro i; rw [← hμ]; exact le_mulVec_norm hA hev i
  have hlv : ∀ j, (l ᵥ* (ρ⁻¹ • A)) j = l j := by
    intro j
    rw [Matrix.vecMul_smul, Pi.smul_apply, hlA j, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hρ.ne', one_mul]
  have hd : ∀ i, ‖v i‖ ≤ ((ρ⁻¹ • A) *ᵥ fun j => ‖v j‖) i := by
    intro i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    calc ‖v i‖ = ρ⁻¹ * (ρ * ‖v i‖) := by field_simp
      _ ≤ ρ⁻¹ * (A *ᵥ fun j => ‖v j‖) i :=
          mul_le_mul_of_nonneg_left (hsub i) (inv_pos.mpr hρ).le
  have hfix := mulVec_eq_of_le_mulVec hl hlv hd i
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hfix
  rw [← hfix]
  field_simp

/-- **The modulus of a peripheral eigenvector is strictly positive** — the positive power spreads
the mass of a nonzero modulus over every coordinate. Here `A` is nonnegative with an
entrywise-positive power, `ρ > 0` has a strictly positive left eigenvector, and the eigenvector is
nonzero with eigenvalue of modulus `ρ`. -/
theorem norm_pos_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : ∀ i j, 0 < (A ^ k) i j) {l : n → ℝ} (hl : ∀ i, 0 < l i) {ρ : ℝ} (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hv : v ≠ 0)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = ρ) (i : n) : 0 < ‖v i‖ := by
  have hw0 : ∀ i, (0 : ℝ) ≤ ‖v i‖ := fun i => norm_nonneg _
  have hwne : ∃ j, (0 : ℝ) < ‖v j‖ := by
    by_contra hcon
    exact hv (funext fun i =>
      norm_eq_zero.mp (le_antisymm (not_lt.mp fun h => hcon ⟨i, h⟩) (hw0 i)))
  have heq := mulVec_norm_eq hA hl hρ hlA hev hμ
  have hpos := mulVec_pos hk hw0 hwne i
  rw [pow_mulVec_eq_of_mulVec_eq heq k i] at hpos
  by_contra hcon
  rw [le_antisymm (not_lt.mp hcon) (hw0 i), mul_zero] at hpos
  exact lt_irrefl 0 hpos

end Peripheral

/-! ## The phase argument -/

omit [DecidableEq n] in
/-- **The row identity forced by equality in the triangle inequality.** If every entry of `B` is
positive, `w` is an eigenvector of `B` at `σ`, and `v` is a complex eigenvector at `ν`, with
`‖ν‖ = σ`, whose entrywise modulus is exactly `w`, then every term of every row is aligned with the
row's sum. -/
theorem apply_eq_of_pos {B : Matrix n n ℝ} {w : n → ℝ} {v : n → ℂ} {σ : ℝ} {ν : ℂ}
    (hB : ∀ i j, 0 < B i j) (hwv : ∀ i, w i = ‖v i‖)
    (hBw : ∀ i, (B *ᵥ w) i = σ * w i)
    (hBv : ∀ i, ((B.map Complex.ofReal) *ᵥ v) i = ν * v i)
    (hν : ‖ν‖ = σ) (i j : n) :
    (B i j : ℂ) * v j * (starRingEnd ℂ) (ν * v i)
      = ((B i j * w j * (σ * w i) : ℝ) : ℂ) := by
  classical
  set c : n → ℂ := fun j => (B i j : ℂ) * v j * (starRingEnd ℂ) (ν * v i) with hc
  have h3 : ‖ν * v i‖ = σ * w i := by rw [norm_mul, hν, ← hwv i]
  have hsum : ∑ j, c j = ((σ * w i : ℝ) : ℂ) * ((σ * w i : ℝ) : ℂ) := by
    have h1 : ∑ j, c j = (∑ j, (B i j : ℂ) * v j) * (starRingEnd ℂ) (ν * v i) := by
      rw [Finset.sum_mul]
    have h2 : ∑ j, (B i j : ℂ) * v j = ν * v i := by
      rw [← hBv i, Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.map_apply]
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, h3]
    push_cast
    ring
  have hnormc : ∀ j, ‖c j‖ = B i j * w j * (σ * w i) := by
    intro j
    simp only [hc, norm_mul, RCLike.norm_conj, h3, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hB i j), ← hwv j]
  have hsumnorm : (∑ j, ‖c j‖) = (σ * w i) * (σ * w i) := by
    have hrw : (∑ j, ‖c j‖) = (∑ j, B i j * w j) * (σ * w i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => hnormc j
    rw [hrw]
    congr 1
    rw [← hBw i, Matrix.mulVec_apply_eq_sum]
  have hkey := eq_ofReal_norm_of_sum_eq (c := c) (by rw [hsum, hsumnorm]; push_cast; ring) j
  rw [hnormc j] at hkey
  exact hkey

omit [DecidableEq n] in
/-- **The Wielandt phase step.** A peripheral eigenvalue of an entrywise-positive
matrix whose eigenvector has a positive Perron modulus is the Perron root. -/
theorem eq_of_pos_of_norm_eq {B : Matrix n n ℝ} {w : n → ℝ} {v : n → ℂ} {σ : ℝ} {ν : ℂ}
    (hB : ∀ i j, 0 < B i j) (hw : ∀ i, 0 < w i) (hwv : ∀ i, w i = ‖v i‖)
    (hBw : ∀ i, (B *ᵥ w) i = σ * w i)
    (hBv : ∀ i, ((B.map Complex.ofReal) *ᵥ v) i = ν * v i)
    (hν : ‖ν‖ = σ) (i : n) : ν = σ := by
  have hkey := apply_eq_of_pos hB hwv hBw hBv hν i i
  have hvv : v i * (starRingEnd ℂ) (v i) = ((w i * w i : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hwv i]
    push_cast; ring
  have hexp : (B i i : ℂ) * v i * (starRingEnd ℂ) (ν * v i)
      = ((B i i : ℝ) : ℂ) * (starRingEnd ℂ) ν * (v i * (starRingEnd ℂ) (v i)) := by
    simp only [map_mul]; ring
  rw [hexp, hvv] at hkey
  have hdiag : ((B i i * w i * w i : ℝ) : ℂ) * (starRingEnd ℂ) ν
      = ((B i i * w i * w i : ℝ) : ℂ) * (σ : ℂ) := by
    push_cast at hkey ⊢
    linear_combination hkey
  have hpos : ((B i i * w i * w i : ℝ) : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < B i i * w i * w i := mul_pos (mul_pos (hB i i) (hw i)) (hw i)
    exact_mod_cast h.ne'
  have hconj : (starRingEnd ℂ) ν = (σ : ℂ) := mul_left_cancel₀ hpos hdiag
  have := congrArg (starRingEnd ℂ) hconj
  simpa using this

omit [DecidableEq n] in
/-- **One global phase.** For an entrywise-positive matrix `B` and a complex eigenvector `v` at `ν`
with `‖ν‖ = σ`, whose entrywise modulus `w` is strictly positive with `B w = σ w`, the eigenvector
is a complex multiple of its own modulus: all its entries are pairwise aligned. -/
theorem align_of_pos {B : Matrix n n ℝ} {w : n → ℝ} {v : n → ℂ} {σ : ℝ} {ν : ℂ}
    (hB : ∀ i j, 0 < B i j) (hw : ∀ i, 0 < w i) (hwv : ∀ i, w i = ‖v i‖)
    (hBw : ∀ i, (B *ᵥ w) i = σ * w i)
    (hBv : ∀ i, ((B.map Complex.ofReal) *ᵥ v) i = ν * v i)
    (hν : ‖ν‖ = σ) (i j : n) : (w i : ℂ) * v j = (w j : ℂ) * v i := by
  have hσ : 0 < σ := by
    have hrow : 0 < (B *ᵥ w) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_pos (fun t _ => mul_pos (hB i t) (hw t)) ⟨i, Finset.mem_univ i⟩
    rw [hBw i] at hrow
    by_contra hc
    nlinarith [hw i, not_lt.mp hc]
  have hν0 : (starRingEnd ℂ) (ν * v i) ≠ 0 := by
    simp only [ne_eq, map_eq_zero, mul_eq_zero, not_or]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hc, norm_zero] at hν; exact absurd hν.symm hσ.ne'
    · have h := hwv i
      rw [hc, norm_zero] at h
      exact absurd h (hw i).ne'
  have hij := apply_eq_of_pos hB hwv hBw hBv hν i j
  have hii := apply_eq_of_pos hB hwv hBw hBv hν i i
  have hmul : ((B i i * w i : ℝ) : ℂ) * ((B i j : ℂ) * v j * (starRingEnd ℂ) (ν * v i))
      = ((B i j * w j : ℝ) : ℂ) * ((B i i : ℂ) * v i * (starRingEnd ℂ) (ν * v i)) := by
    rw [hij, hii]
    push_cast
    ring
  have hcancel : ((B i i * B i j : ℝ) : ℂ) * (starRingEnd ℂ) (ν * v i)
      * ((w i : ℂ) * v j - (w j : ℂ) * v i) = 0 := by
    push_cast at hmul ⊢
    linear_combination hmul
  have hne : ((B i i * B i j : ℝ) : ℂ) * (starRingEnd ℂ) (ν * v i) ≠ 0 := by
    refine mul_ne_zero ?_ hν0
    have h : (0 : ℝ) < B i i * B i j := mul_pos (hB i i) (hB i j)
    exact_mod_cast h.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hne)

section PeripheralAlignment

variable {A : Matrix n n ℝ} {μ : ℂ} {v : n → ℂ}

/-- **The Wielandt phase argument.** Every eigenvalue of modulus `ρ` of a nonnegative matrix with an
entrywise-positive power is `ρ` itself. Here `ρ > 0` has a strictly positive left eigenvector. -/
theorem eq_of_norm_eq_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : ∀ i j, 0 < (A ^ k) i j) {l : n → ℝ} (hl : ∀ i, 0 < l i) {ρ : ℝ} (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hv : v ≠ 0)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = ρ) : μ = ρ := by
  have heq := mulVec_norm_eq hA hl hρ hlA hev hμ
  have hwpos := norm_pos_of_pow_pos hA hk hl hρ hlA hv hev hμ
  have hApow : ∀ (m : ℕ) (i : n), ((A ^ m) *ᵥ fun j => ‖v j‖) i = ρ ^ m * ‖v i‖ :=
    fun m => pow_mulVec_eq_of_mulVec_eq heq m
  have hrow : ∀ i, ∃ j, 0 < A i j := by
    intro i
    have hpos : 0 < (A *ᵥ fun j => ‖v j‖) i := by
      rw [heq i]; exact mul_pos hρ (hwpos i)
    rw [Matrix.mulVec_apply_eq_sum] at hpos
    obtain ⟨j, -, hj⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hA i j) (norm_nonneg _))).mp hpos
    refine ⟨j, ?_⟩
    by_contra hcon
    rw [le_antisymm (not_lt.mp hcon) (hA i j), zero_mul] at hj
    exact lt_irrefl _ hj
  have hk1 : ∀ i j, 0 < (A ^ (k + 1)) i j := by
    intro i j
    obtain ⟨m, hm⟩ := hrow i
    rw [show (A ^ (k + 1)) i j = ∑ t, A i t * (A ^ k) t j from by
      rw [pow_succ', Matrix.mul_apply]]
    exact (Finset.sum_pos_iff_of_nonneg
      (fun t _ => mul_nonneg (hA i t) (hk t j).le)).mpr
      ⟨m, Finset.mem_univ m, mul_pos hm (hk m j)⟩
  have hstep : ∀ m : ℕ, (∀ i j, 0 < (A ^ m) i j) → μ ^ m = (ρ : ℂ) ^ m := by
    intro m hm
    obtain ⟨i0⟩ : Nonempty n := by
      by_contra hcon
      exact hv (funext fun i => absurd (Nonempty.intro i) hcon)
    have hBv : ∀ i, (((A ^ m).map Complex.ofReal) *ᵥ v) i = μ ^ m * v i := by
      intro i
      rw [← map_ofReal_pow, pow_mulVec_eq_smul hev m, Pi.smul_apply, smul_eq_mul]
    have hres := eq_of_pos_of_norm_eq (B := A ^ m) (w := fun j => ‖v j‖) (v := v)
      (σ := ρ ^ m) (ν := μ ^ m) hm hwpos (fun i => rfl) (hApow m) hBv
      (by rw [norm_pow, hμ]) i0
    rw [hres]; push_cast; ring
  have h1 := hstep k hk
  have h2 := hstep (k + 1) hk1
  rw [pow_succ, pow_succ, h1] at h2
  exact mul_left_cancel₀ (pow_ne_zero k (by exact_mod_cast hρ.ne')) h2

/-- **One global phase, for a matrix with a positive power.** The entries of a nonzero eigenvector
are pairwise aligned. Here `A` is nonnegative with an entrywise-positive power, `ρ > 0` has a
strictly positive left eigenvector, and the eigenvalue has modulus `ρ`. -/
theorem align_of_pow_pos (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : ∀ i j, 0 < (A ^ k) i j) {l : n → ℝ} (hl : ∀ i, 0 < l i) {ρ : ℝ} (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hv : v ≠ 0)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = ρ) (i j : n) :
    ((‖v i‖ : ℝ) : ℂ) * v j = ((‖v j‖ : ℝ) : ℂ) * v i := by
  have heq := mulVec_norm_eq hA hl hρ hlA hev hμ
  have hwpos := norm_pos_of_pow_pos hA hk hl hρ hlA hv hev hμ
  have hApow : ∀ (m : ℕ) (i : n), ((A ^ m) *ᵥ fun j => ‖v j‖) i = ρ ^ m * ‖v i‖ :=
    fun m => pow_mulVec_eq_of_mulVec_eq heq m
  have hBv : ∀ i, (((A ^ k).map Complex.ofReal) *ᵥ v) i = μ ^ k * v i := by
    intro i
    rw [← map_ofReal_pow, pow_mulVec_eq_smul hev k, Pi.smul_apply, smul_eq_mul]
  exact align_of_pos (B := A ^ k) (w := fun j => ‖v j‖) (σ := ρ ^ k) (ν := μ ^ k)
    hk hwpos (fun i => rfl) (hApow k) hBv (by rw [norm_pow, hμ]) i j

/-- A strictly positive functional cannot annihilate a peripheral eigenvector: the eigenvector has
one phase, so the pairing is that phase times a positive mass. Here `A` is nonnegative with an
entrywise-positive power, `ρ > 0` has a strictly positive left eigenvector, and the eigenvector is
nonzero with eigenvalue of modulus `ρ`. -/
theorem sum_ne_zero_of_norm_eq (hA : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : ∀ i j, 0 < (A ^ k) i j) {l : n → ℝ} (hl : ∀ i, 0 < l i) {ρ : ℝ} (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hv : v ≠ 0)
    (hev : (A.map Complex.ofReal) *ᵥ v = μ • v) (hμ : ‖μ‖ = ρ)
    {p : n → ℝ} (hp : ∀ i, 0 < p i) : ∑ j, (p j : ℂ) * v j ≠ 0 := by
  have hwpos := norm_pos_of_pow_pos hA hk hl hρ hlA hv hev hμ
  obtain ⟨i0⟩ : Nonempty n := by
    by_contra hcon
    exact hv (funext fun i => absurd (Nonempty.intro i) hcon)
  intro hzero
  have halign := align_of_pow_pos hA hk hl hρ hlA hv hev hμ i0
  have hmass : (∑ j, (p j : ℂ) * v j) * ((‖v i0‖ : ℝ) : ℂ)
      = v i0 * ((∑ j, p j * ‖v j‖ : ℝ) : ℂ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (p j : ℂ) * halign j
  rw [hzero, zero_mul] at hmass
  have hmasspos : (0 : ℝ) < ∑ j, p j * ‖v j‖ :=
    Finset.sum_pos (fun j _ => mul_pos (hp j) (hwpos j)) ⟨i0, Finset.mem_univ i0⟩
  have hvi0 : v i0 ≠ 0 := norm_ne_zero_iff.mp (hwpos i0).ne'
  refine hvi0 ?_
  rcases mul_eq_zero.mp hmass.symm with h | h
  · exact h
  · exact absurd h (by exact_mod_cast hmasspos.ne')

end PeripheralAlignment

/-! ## Strict peripheral dominance -/

/-- **Strict peripheral dominance.** For a nonnegative matrix with an entrywise-positive power,
every point of the spectrum other than the Perron root has strictly smaller modulus: the Perron root
is the *only* point of the spectrum on the circle `|λ| = ρ(A)`. Here the Perron root `ρ > 0` comes
with strictly positive left and right eigenvectors.

This is the statement that separates primitivity from irreducibility. The
permutation matrix `!![0,1;1,0]` is irreducible with `ρ = 1` and has `−1` in its
spectrum (`Matrix.isIrreducible_swap_and_neg_one_mem_spectrum`). -/
theorem norm_lt_of_mem_spectrum_of_ne [Nonempty n] {A : Matrix n n ℝ} {l z : n → ℝ}
    {ρ : ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} (hk : ∀ i j, 0 < (A ^ k) i j)
    (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    {μ : ℂ} (hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (ρ : ℂ)) :
    ‖μ‖ < ρ := by
  have hle : ‖μ‖ ≤ ρ := by
    have h := spectrum.nnnorm_le_spectralRadius hmem
    rw [spectralRadius_eq_of_mulVec_eq hA hz hAz,
      ENNReal.ofReal_eq_coe_nnreal hρ.le] at h
    exact_mod_cast ENNReal.coe_le_coe.mp h
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · obtain ⟨v, hv, hev⟩ := exists_eigenvector_of_mem_spectrum hmem
    exact absurd (eq_of_norm_eq_of_pow_pos hA hk hl hρ hlA hv hev h) hne

/-- **Strict peripheral dominance, from `Matrix.IsPrimitive`.** At a primitive real matrix with
strictly positive left and right eigenvectors at one `ρ > 0`, every complex eigenvalue other than
`ρ` has modulus below `ρ`. -/
theorem IsPrimitive.norm_lt_of_mem_spectrum_of_ne [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) {l z : n → ℝ} {ρ : ℝ} (hl : ∀ i, 0 < l i)
    (hz : ∀ i, 0 < z i) (hρ : 0 < ρ) (hlA : ∀ j, (l ᵥ* A) j = ρ * l j)
    (hAz : ∀ i, (A *ᵥ z) i = ρ * z i) {μ : ℂ}
    (hmem : μ ∈ spectrum ℂ (A.map Complex.ofReal)) (hne : μ ≠ (ρ : ℂ)) : ‖μ‖ < ρ := by
  obtain ⟨k, -, hk⟩ := hprim.exists_pos_pow
  exact _root_.Matrix.norm_lt_of_mem_spectrum_of_ne hprim.nonneg hk hl hz hρ hlA hAz
    hmem hne

/-! ## The off-Perron part and the quantitative gap -/

/-- The **off-Perron part** `N = A·(1 − z ℓᵀ)` of `A` relative to a Perron pair. Together with the
rank-one projection `P = Matrix.vecMulVec z l` it splits the powers exactly: `A^k = ρ^k·P + N^k` for
`k ≥ 1`, when `A *ᵥ z = ρ • z`, `l ᵥ* A = ρ • l` and `l ⬝ᵥ z = 1`
(`Matrix.pow_eq_smul_vecMulVec_add`). -/
def offPerron (A : Matrix n n ℝ) (z l : n → ℝ) : Matrix n n ℝ :=
  A * (1 - Matrix.vecMulVec z l)

omit [DecidableEq n] in
/-- `M·P = ρ·P` for `P = Matrix.vecMulVec z l`, when `M *ᵥ z = ρ • z`. -/
theorem mul_vecMulVec_of_mulVec_eq {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hz : M *ᵥ z = ρ • z) : M * Matrix.vecMulVec z l = ρ • Matrix.vecMulVec z l := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have h : ∑ a, M i a * Matrix.vecMulVec z l a j = (M *ᵥ z) i * l j := by
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.vecMulVec_apply]; ring
  rw [h, hz, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq n] in
/-- `P·M = ρ·P` for `P = Matrix.vecMulVec z l`, when `l ᵥ* M = ρ • l`. -/
theorem vecMulVec_mul_of_vecMul_eq {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hl : l ᵥ* M = ρ • l) : Matrix.vecMulVec z l * M = ρ • Matrix.vecMulVec z l := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have h : ∑ a, Matrix.vecMulVec z l i a * M a j = z i * (l ᵥ* M) j := by
    rw [Matrix.vecMul_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.vecMulVec_apply]; ring
  rw [h, hl, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq n] in
/-- The rank-one projection is idempotent when the pair is normalised. -/
theorem vecMulVec_mul_self {z l : n → ℝ} (h : l ⬝ᵥ z = 1) :
    Matrix.vecMulVec z l * Matrix.vecMulVec z l = Matrix.vecMulVec z l := by
  ext i j
  have hsum : ∑ a, Matrix.vecMulVec z l i a * Matrix.vecMulVec z l a j
      = z i * (l ⬝ᵥ z) * l j := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]; ring
  rw [Matrix.mul_apply, hsum, h, mul_one, Matrix.vecMulVec_apply]

/-- The complementary projection `1 - Matrix.vecMulVec z l` is idempotent when `l ⬝ᵥ z = 1`. -/
theorem one_sub_vecMulVec_mul_self {z l : n → ℝ} (h : l ⬝ᵥ z = 1) :
    (1 - Matrix.vecMulVec z l) * (1 - Matrix.vecMulVec z l) = 1 - Matrix.vecMulVec z l := by
  have hP := vecMulVec_mul_self h
  simp only [sub_mul, mul_sub, mul_one, one_mul, hP]
  abel

/-- `M` commutes with the complementary projection: both sides are `M − ρ·P` for
`P = Matrix.vecMulVec z l`, when `M *ᵥ z = ρ • z` and `l ᵥ* M = ρ • l`. -/
theorem mul_one_sub_vecMulVec_comm {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hz : M *ᵥ z = ρ • z) (hl : l ᵥ* M = ρ • l) :
    M * (1 - Matrix.vecMulVec z l) = (1 - Matrix.vecMulVec z l) * M := by
  rw [mul_sub, sub_mul, mul_one, one_mul, mul_vecMulVec_of_mulVec_eq hz,
    vecMulVec_mul_of_vecMul_eq hl]

/-- `M^k·P = ρ^k·P` for `P = Matrix.vecMulVec z l`, when `M *ᵥ z = ρ • z`. -/
theorem pow_mul_vecMulVec {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hz : M *ᵥ z = ρ • z) (k : ℕ) :
    M ^ k * Matrix.vecMulVec z l = ρ ^ k • Matrix.vecMulVec z l := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, mul_assoc, mul_vecMulVec_of_mulVec_eq hz, Matrix.mul_smul, ih,
        smul_smul, pow_succ, mul_comm ρ (ρ ^ m)]

/-- `M^k·(1 − P) = N^k` for `k ≥ 1`, where `P = Matrix.vecMulVec z l` and
`N = Matrix.offPerron M z l`, when `M *ᵥ z = ρ • z`, `l ᵥ* M = ρ • l` and `l ⬝ᵥ z = 1`. -/
theorem pow_mul_one_sub_vecMulVec {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hz : M *ᵥ z = ρ • z) (hl : l ᵥ* M = ρ • l) (h : l ⬝ᵥ z = 1) {k : ℕ} (hk : 1 ≤ k) :
    M ^ k * (1 - Matrix.vecMulVec z l) = offPerron M z l ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero => rw [pow_one, pow_one, offPerron]
  | succ p ih =>
      rw [pow_succ (offPerron M z l), ← ih, offPerron, ← mul_assoc, mul_assoc (M ^ (p + 1)),
        ← mul_one_sub_vecMulVec_comm hz hl, ← mul_assoc, ← pow_succ, mul_assoc,
        one_sub_vecMulVec_mul_self h]

/-- **The powers split exactly.** `A^k = ρ^k·P + N^k` for `k ≥ 1`, with `P` the rank-one Perron
projection and `N` the off-Perron part. There is no remainder and no error term: this is an
identity. Here `P = Matrix.vecMulVec z l`, `A *ᵥ z = ρ • z`, `l ᵥ* A = ρ • l` and `l ⬝ᵥ z = 1`. -/
theorem pow_eq_smul_vecMulVec_add {M : Matrix n n ℝ} {z l : n → ℝ} {ρ : ℝ}
    (hz : M *ᵥ z = ρ • z) (hl : l ᵥ* M = ρ • l) (hnorm : l ⬝ᵥ z = 1) {k : ℕ} (hk : 1 ≤ k) :
    M ^ k = ρ ^ k • Matrix.vecMulVec z l + offPerron M z l ^ k := by
  have hPQ : M ^ k * Matrix.vecMulVec z l + M ^ k * (1 - Matrix.vecMulVec z l) = M ^ k := by
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [← pow_mul_vecMulVec hz k, ← pow_mul_one_sub_vecMulVec hz hl hnorm hk, hPQ]

/-- **The quantitative gap.** The off-Perron part of a nonnegative matrix with an entrywise-positive
power has spectral radius strictly below the Perron root. Here `ρ > 0` comes with strictly positive
left and right eigenvectors `l`, `z` with `l ⬝ᵥ z = 1`.

An eigenvector of `N` at a peripheral eigenvalue is annihilated by `P` — because
`P·N = 0` — while being an eigenvector of `A` at the same eigenvalue, hence has
one global phase and therefore a *nonzero* pairing against the strictly positive
`ℓ`, a contradiction. -/
theorem spectralRadius_offPerron_lt [Nonempty n] {A : Matrix n n ℝ} {l z : n → ℝ}
    {ρ : ℝ} (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} (hk : ∀ i j, 0 < (A ^ k) i j)
    (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ)
    (hlA : ∀ j, (l ᵥ* A) j = ρ * l j) (hAz : ∀ i, (A *ᵥ z) i = ρ * z i)
    (hnorm : l ⬝ᵥ z = 1) :
    spectralRadius ℂ ((offPerron A z l).map Complex.ofReal) < ENNReal.ofReal ρ := by
  classical
  set P : Matrix n n ℝ := Matrix.vecMulVec z l with hP
  set N : Matrix n n ℝ := offPerron A z l with hN
  have hAz' : A *ᵥ z = ρ • z := funext fun i => by rw [hAz i, Pi.smul_apply, smul_eq_mul]
  have hlA' : l ᵥ* A = ρ • l := funext fun j => by rw [hlA j, Pi.smul_apply, smul_eq_mul]
  have hPN : P * N = 0 := by
    rw [hP, hN, offPerron, ← mul_assoc, vecMulVec_mul_of_vecMul_eq hlA',
      smul_mul_assoc, mul_sub, mul_one, vecMulVec_mul_self hnorm, sub_self, smul_zero]
  have hsplit : A = N + ρ • P := by
    rw [hN, offPerron, mul_sub, mul_one, mul_vecMulVec_of_mulVec_eq hAz', hP]
    abel
  rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
  refine spectrum.spectralRadius_lt_of_forall_lt _ fun ν hν => ?_
  rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_mk]
  by_contra hcon
  have hcon' : ρ ≤ ‖ν‖ := not_lt.mp hcon
  obtain ⟨x, hx, hxev⟩ := exists_eigenvector_of_mem_spectrum hν
  have hν0 : ν ≠ 0 := fun h => by
    rw [h, norm_zero] at hcon'; exact absurd (lt_of_lt_of_le hρ hcon') (lt_irrefl _)
  have hPx : (P.map Complex.ofReal) *ᵥ x = 0 := by
    have h0 : ((P * N).map Complex.ofReal) *ᵥ x = 0 := by rw [hPN]; simp
    have hmm : (P * N).map Complex.ofReal
        = P.map Complex.ofReal * N.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [hmm, ← Matrix.mulVec_mulVec, hxev, Matrix.mulVec_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_left hν0
  have hAx : (A.map Complex.ofReal) *ᵥ x = ν • x := by
    have hmap : (A.map Complex.ofReal)
        = N.map Complex.ofReal + (ρ : ℂ) • P.map Complex.ofReal := by
      rw [hsplit]
      ext i j
      simp [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, hPx, hxev, smul_zero, add_zero]
  have hle : ‖ν‖ ≤ ρ := by
    have h := spectrum.nnnorm_le_spectralRadius (mem_spectrum_of_eigenvector hx hAx)
    rw [spectralRadius_eq_of_mulVec_eq hA hz hAz, ENNReal.ofReal_eq_coe_nnreal hρ.le] at h
    exact_mod_cast ENNReal.coe_le_coe.mp h
  have heqn : ‖ν‖ = ρ := le_antisymm hle hcon'
  refine sum_ne_zero_of_norm_eq hA hk hl hρ hlA hx hAx heqn (p := l) hl ?_
  obtain ⟨i0⟩ := ‹Nonempty n›
  have hPx0 := congrFun hPx i0
  rw [Matrix.mulVec_apply_eq_sum] at hPx0
  have hfac : ∑ j, (P.map Complex.ofReal) i0 j * x j
      = (z i0 : ℂ) * ∑ j, (l j : ℂ) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, hP, Matrix.vecMulVec_apply]
    push_cast
    ring
  rw [hfac] at hPx0
  have hz0 : (z i0 : ℂ) ≠ 0 := by exact_mod_cast (hz i0).ne'
  exact (mul_eq_zero.mp hPx0).resolve_left hz0

/-! ## Gelfand's formula as a geometric bound on the powers -/

/-- **Gelfand, quantitative form.** A matrix whose spectral radius is below `ρ`
has powers dominated by a geometric sequence of ratio strictly below `ρ`, at
*every* exponent. The `limsup` form of Gelfand's formula gives the bound for
large exponents; the finitely many small ones are absorbed by enlarging the
constant, here by the single sum `1 + Σ_{m<N} ‖B^m‖/r^m`. -/
theorem exists_geometric_of_spectralRadius_lt {B : Matrix n n ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (h : spectralRadius ℂ (B.map Complex.ofReal) < ENNReal.ofReal ρ) :
    ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < ρ ∧ ∀ k : ℕ, ‖B ^ k‖ ≤ C * r ^ k := by
  obtain ⟨s, hs1, hs2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hsρ : (s : ℝ) < ρ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hρ.le, ENNReal.coe_lt_coe] at hs2
    exact hs2
  have hlim := spectrum.limsup_pow_nnnorm_pow_one_div_le_spectralRadius
    (B.map Complex.ofReal)
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖(B.map Complex.ofReal) ^ k‖₊ : ℝ≥0∞) ^ (1 / k : ℝ) < (s : ℝ≥0∞) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim hs1)
  have hbound : ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ (s : ℝ) ^ k := by
    filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
    have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
    have hraise := ENNReal.rpow_lt_rpow hk hpos
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ne_of_gt hpos), ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hraise
    rw [map_ofReal_pow, linfty_opNNNorm_map_ofReal, ← ENNReal.coe_pow,
      ENNReal.coe_lt_coe] at hraise
    exact_mod_cast hraise.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hsum0 : (0 : ℝ) ≤ ∑ m ∈ Finset.range N, ‖B ^ m‖ / (s : ℝ) ^ m :=
    Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (pow_nonneg s.coe_nonneg m)
  refine ⟨1 + ∑ m ∈ Finset.range N, ‖B ^ m‖ / (s : ℝ) ^ m, (s : ℝ), by linarith,
    s.coe_nonneg, hsρ, fun k => ?_⟩
  rcases le_or_gt N k with hcase | hcase
  · exact le_trans (hN k hcase) (by nlinarith [pow_nonneg s.coe_nonneg k])
  · have hspos : (0 : ℝ) < (s : ℝ) := by
      rcases eq_or_lt_of_le s.coe_nonneg with hzero | hpos
      · exfalso
        have hs0 : s = 0 := by exact_mod_cast hzero.symm
        rw [hs0] at hs1
        simp at hs1
      · exact hpos
    have hterm : ‖B ^ k‖ / (s : ℝ) ^ k ≤ ∑ m ∈ Finset.range N, ‖B ^ m‖ / (s : ℝ) ^ m :=
      Finset.single_le_sum (f := fun m => ‖B ^ m‖ / (s : ℝ) ^ m)
        (fun m _ => div_nonneg (norm_nonneg _) (pow_nonneg s.coe_nonneg m))
        (Finset.mem_range.mpr hcase)
    rw [div_le_iff₀ (pow_pos hspos k)] at hterm
    nlinarith [pow_pos hspos k]

/-! ## Geometric convergence of the normalised powers -/

/-- **Geometric power convergence.** With the gap in Gelfand form, the powers normalised by `ρ^k`
converge to the rank-one Perron projection at a geometric rate: `‖A^k/ρ^k − z ℓᵀ‖ ≤ C·θ^k` with
`θ < 1`, for `k ≥ 1`. Here `ρ > 0`, `A *ᵥ z = ρ • z`, `ℓ ᵥ* A = ρ • ℓ`, `ℓ ⬝ᵥ z = 1`, and the
off-Perron part `Matrix.offPerron A z ℓ` has spectral radius below `ρ`. -/
theorem exists_geometric_pow_sub_vecMulVec {A : Matrix n n ℝ} {z l : n → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hz : A *ᵥ z = ρ • z) (hl : l ᵥ* A = ρ • l) (hnorm : l ⬝ᵥ z = 1)
    (hgap : spectralRadius ℂ ((offPerron A z l).map Complex.ofReal) < ENNReal.ofReal ρ) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ k : ℕ, 1 ≤ k → ‖(ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l‖ ≤ C * θ ^ k := by
  obtain ⟨C, r, hC, hr0, hrρ, hbd⟩ := exists_geometric_of_spectralRadius_lt hρ hgap
  refine ⟨C, r / ρ, hC, div_nonneg hr0 hρ.le, (div_lt_one hρ).mpr hrρ, fun k hk => ?_⟩
  have hrw : (ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l
      = (ρ ^ k)⁻¹ • offPerron A z l ^ k := by
    rw [pow_eq_smul_vecMulVec_add hz hl hnorm hk, smul_add, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero k hρ.ne'), one_smul]
    abel
  have hρk : (0 : ℝ) < ρ ^ k := pow_pos hρ k
  rw [hrw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρk)]
  refine (mul_le_mul_of_nonneg_left (hbd k) (inv_pos.mpr hρk).le).trans (le_of_eq ?_)
  rw [div_pow]
  field_simp

/-- **The power limit, entrywise.** Each entry of `A^k/ρ^k` converges to the corresponding entry
`z i · ℓ j` of the rank-one Perron projection. Here `ρ > 0`, `A *ᵥ z = ρ • z`, `ℓ ᵥ* A = ρ • ℓ`,
`ℓ ⬝ᵥ z = 1`, and the off-Perron part `Matrix.offPerron A z ℓ` has spectral radius below `ρ`. -/
theorem tendsto_pow_apply_div_pow {A : Matrix n n ℝ} {z l : n → ℝ}
    {ρ : ℝ} (hρ : 0 < ρ) (hz : A *ᵥ z = ρ • z) (hl : l ᵥ* A = ρ • l) (hnorm : l ⬝ᵥ z = 1)
    (hgap : spectralRadius ℂ ((offPerron A z l).map Complex.ofReal) < ENNReal.ofReal ρ)
    (i j : n) :
    Tendsto (fun k : ℕ => (A ^ k) i j / ρ ^ k) atTop (𝓝 (z i * l j)) := by
  obtain ⟨C, θ, hC, hθ0, hθ1, hbd⟩ :=
    exists_geometric_pow_sub_vecMulVec hρ hz hl hnorm hgap
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun k : ℕ => C * θ ^ k) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hentry : ‖((ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l) i j‖
        ≤ ‖(ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l‖ := by
      have h := nnnorm_apply_le_linfty_opNNNorm
        ((ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l) i j
      exact_mod_cast h
    have hcoord : ((ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l) i j
        = (A ^ k) i j / ρ ^ k - z i * l j := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
        div_eq_inv_mul]
    rw [hcoord] at hentry
    exact hentry.trans (hbd k hk)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul C

/-! ## The primitive case, packaged -/

/-- **The power limit for a primitive nonnegative matrix.** A primitive matrix
carries a normalised Perron pair `(ℓ, z)` at a positive root `ρ = ρ(A)`; every
other point of the spectrum lies strictly inside the disc of radius `ρ`; and the
normalised powers converge to the rank-one projection `z ℓᵀ`, geometrically in
norm and hence entrywise.

The projection is not an ad hoc object: `Matrix.exists_perron_spectralProj`
builds the spectral (Riesz) projection at the Perron root and identifies it with
this same `Matrix.vecMulVec z l`. -/
theorem exists_geometric_pow_limit [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) :
    ∃ (l z : n → ℝ) (ρ C θ : ℝ), (∀ i, 0 < l i) ∧ (∀ i, 0 < z i) ∧ 0 < ρ ∧
      (∀ j, (l ᵥ* A) j = ρ * l j) ∧ (∀ i, (A *ᵥ z) i = ρ * z i) ∧ l ⬝ᵥ z = 1 ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal ρ ∧
      (∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), μ ≠ (ρ : ℂ) → ‖μ‖ < ρ) ∧
      0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖(ρ ^ k)⁻¹ • A ^ k - Matrix.vecMulVec z l‖ ≤ C * θ ^ k) ∧
      (∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j / ρ ^ k) atTop (𝓝 (z i * l j))) := by
  obtain ⟨k, -, hk⟩ := hprim.exists_pos_pow
  obtain ⟨l, z, ρ, hl, hz, hρ, hlA, hAz, hnorm, hrad⟩ :=
    exists_perron_pair hprim.isIrreducible
  have hz' : A *ᵥ z = ρ • z := funext fun i => by rw [hAz i, Pi.smul_apply, smul_eq_mul]
  have hl' : l ᵥ* A = ρ • l := funext fun j => by rw [hlA j, Pi.smul_apply, smul_eq_mul]
  have hnorm' : l ⬝ᵥ z = 1 := by rw [dotProduct]; exact hnorm
  have hgap := spectralRadius_offPerron_lt hprim.nonneg hk hl hz hρ hlA hAz hnorm'
  obtain ⟨C, θ, hC, hθ0, hθ1, hbd⟩ :=
    exists_geometric_pow_sub_vecMulVec hρ hz' hl' hnorm' hgap
  refine ⟨l, z, ρ, C, θ, hl, hz, hρ, hlA, hAz, hnorm', hrad, ?_, hC, hθ0, hθ1, hbd,
    fun i j => tendsto_pow_apply_div_pow hρ hz' hl' hnorm' hgap i j⟩
  exact fun μ hμ hne =>
    norm_lt_of_mem_spectrum_of_ne hprim.nonneg hk hl hz hρ hlA hAz hμ hne

/-- **The limit matrix is the spectral projection.** For a primitive matrix the
entrywise limit of `A^k/ρ^k` is exactly the spectral (Riesz) projection `E` at
the Perron root — the idempotent commuting with `A` whose range is the maximal
generalized eigenspace there. -/
theorem exists_spectralProj_tendsto_pow [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) :
    ∃ (ρ : ℝ) (E : Matrix n n ℝ), 0 < ρ ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal ρ ∧
      E * E = E ∧ A * E = E * A ∧ E.rank = 1 ∧
      LinearMap.range (Matrix.toLin' E)
        = Module.End.maxGenEigenspace (Matrix.toLin' A) ρ ∧
      (∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j / ρ ^ k) atTop (𝓝 (E i j))) := by
  obtain ⟨k, -, hk⟩ := hprim.exists_pos_pow
  obtain ⟨l, z, ρ, hl, hz, hρ, hlA, hAz, hnorm, hrad⟩ :=
    exists_perron_pair hprim.isIrreducible
  obtain ⟨E, hEE, hAE, hrange, -, hrank, hEeq⟩ :=
    exists_perron_spectralProj hprim.isIrreducible hz hl hAz hlA hnorm
  have hz' : A *ᵥ z = ρ • z := funext fun i => by rw [hAz i, Pi.smul_apply, smul_eq_mul]
  have hl' : l ᵥ* A = ρ • l := funext fun j => by rw [hlA j, Pi.smul_apply, smul_eq_mul]
  have hnorm' : l ⬝ᵥ z = 1 := by rw [dotProduct]; exact hnorm
  have hgap := spectralRadius_offPerron_lt hprim.nonneg hk hl hz hρ hlA hAz hnorm'
  refine ⟨ρ, E, hρ, hrad, hEE, hAE, hrank, hrange, fun i j => ?_⟩
  rw [hEeq, Matrix.vecMulVec_apply]
  exact tendsto_pow_apply_div_pow hρ hz' hl' hnorm' hgap i j

/-- **Eventual entrywise positivity.** Every entry of `A^k` is strictly positive for all large `k`.
The bound is not effective — it is read off a limit — but the statement is what a caller usually
wants from primitivity. Here `A` is primitive. -/
theorem eventually_pow_apply_pos [Nonempty n] {A : Matrix n n ℝ}
    (hprim : Matrix.IsPrimitive A) (i j : n) : ∀ᶠ k : ℕ in atTop, 0 < (A ^ k) i j := by
  obtain ⟨l, z, ρ, -, -, hl, hz, hρ, -, -, -, -, -, -, -, -, -, htend⟩ :=
    exists_geometric_pow_limit hprim
  have hlimpos : 0 < z i * l j := mul_pos (hz i) (hl j)
  filter_upwards [(htend i j).eventually_const_lt hlimpos] with k hk
  have hρk : (0 : ℝ) < ρ ^ k := pow_pos hρ k
  have h2 := mul_pos hk hρk
  rwa [div_mul_cancel₀ _ hρk.ne'] at h2

/-- **Powers of a primitive matrix on a vector.** For a primitive real matrix `A` with a
normalised positive eigenpair `l ᵥ* A = ρ l`, `A *ᵥ z = ρ z`, `l ⬝ᵥ z = 1`, `ρ > 0`, the
normalised powers applied to any vector converge to its projection: `ρ^{-k} A^k w → ⟨l, w⟩ z`. -/
theorem IsPrimitive.tendsto_pow_mulVec {A : Matrix n n ℝ} (hA : A.IsPrimitive) {l z : n → ℝ}
    {ρ : ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i) (hρ : 0 < ρ) (hlA : l ᵥ* A = ρ • l)
    (hAz : A *ᵥ z = ρ • z) (hnorm : l ⬝ᵥ z = 1) (w : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (ρ ^ k)⁻¹ • (A ^ k *ᵥ w)) atTop (𝓝 ((l ⬝ᵥ w) • z)) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  obtain ⟨k, -, hk⟩ := hA.exists_pos_pow
  have hgap := spectralRadius_offPerron_lt hA.nonneg hk hl hz hρ
    (fun j ↦ by rw [hlA, Pi.smul_apply, smul_eq_mul])
    (fun i ↦ by rw [hAz, Pi.smul_apply, smul_eq_mul]) hnorm
  have hent := tendsto_pow_apply_div_pow hρ hAz hlA hnorm hgap
  refine tendsto_pi_nhds.2 fun i ↦ ?_
  have h := tendsto_finsetSum (Finset.univ : Finset n) fun j _ ↦ (hent i j).mul_const (w j)
  convert h using 1
  · funext m
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    exact congrArg 𝓝 (Finset.sum_congr rfl fun j _ ↦ by ring)


open scoped Matrix.Norms.Operator in
/-- **Geometric convergence of the normalised powers, entrywise and from `k = 0`.** For a
primitive real matrix `A` with a normalised positive eigenpair `l ᵥ* A = ρ • l`, `A *ᵥ z = ρ • z`,
`l ⬝ᵥ z = 1`, `ρ > 0`, every entry of `(ρ ^ k)⁻¹ • A ^ k - vecMulVec z l` is at most `C θ ^ k` in
absolute value, for some `C ≥ 0`, `0 ≤ θ < 1` and every `k`. -/
theorem IsPrimitive.exists_abs_inv_pow_smul_pow_sub_vecMulVec_apply_le {A : Matrix n n ℝ}
    (hA : A.IsPrimitive) {l z : n → ℝ} {ρ : ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 < z i)
    (hρ : 0 < ρ) (hlA : l ᵥ* A = ρ • l) (hAz : A *ᵥ z = ρ • z) (hnorm : l ⬝ᵥ z = 1) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ k i j, |((ρ ^ k)⁻¹ • A ^ k - vecMulVec z l) i j| ≤ C * θ ^ k := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨0, 0, le_rfl, le_rfl, one_pos, fun k i => isEmptyElim i⟩
  obtain ⟨k₀, -, hk₀⟩ := hA.exists_pos_pow
  have hgap := spectralRadius_offPerron_lt hA.nonneg hk₀ hl hz hρ
    (fun j ↦ by rw [hlA, Pi.smul_apply, smul_eq_mul])
    (fun i ↦ by rw [hAz, Pi.smul_apply, smul_eq_mul]) hnorm
  obtain ⟨C, θ, hC, hθ0, hθ1, hbd⟩ := exists_geometric_pow_sub_vecMulVec hρ hAz hlA hnorm hgap
  have hentry : ∀ (B : Matrix n n ℝ) i j, |B i j| ≤ ‖B‖ := fun B i j => by
    have h := nnnorm_apply_le_linfty_opNNNorm B i j
    rw [← Real.norm_eq_abs]
    exact_mod_cast h
  refine ⟨max C ‖(1 : Matrix n n ℝ) - vecMulVec z l‖, θ, le_max_of_le_left hC.le, hθ0, hθ1,
    fun k i j => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, inv_one, one_smul, mul_one]
    exact (hentry _ i j).trans (le_max_right _ _)
  · exact (hentry _ i j).trans ((hbd k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hθ0 k)))

/-- **An irreducible matrix need not be primitive.** The permutation matrix `!![0,1;1,0]` is
irreducible of spectral radius `1`, it has `−1` in its spectrum, and its square is `1`. -/
theorem isIrreducible_swap_and_neg_one_mem_spectrum :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsIrreducible ∧
      spectralRadius ℂ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) = 1 ∧
      (-1 : ℂ) ∈ spectrum ℂ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 := by
  have h0 : ∀ i j, 0 ≤ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨(isIrreducible_iff_exists_pow_pos h0).2 fun i j => ?_, ?_, ?_, h2⟩
  · by_cases h : i = j
    · exact ⟨2, two_pos, by rw [h2, h, one_apply_eq]; exact one_pos⟩
    · refine ⟨1, one_pos, ?_⟩
      rw [pow_one]
      fin_cases i <;> fin_cases j <;> simp at h ⊢
  · have h := spectralRadius_eq_of_mulVec_eq (v := fun _ => 1) (c := 1) h0 (fun _ => one_pos)
      fun i => by fin_cases i <;> simp [mulVec, dotProduct]
    rw [h, ENNReal.ofReal_one]
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [Matrix.algebraMap_eq_diagonal]

end Matrix
