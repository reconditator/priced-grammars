/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import PricedGrammars.Classical.NonnegKernel.Irreducible
public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Classical.NonnegKernel.Potential
public import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Finite nonnegative kernels: agreement with the Neumann solve

On a finite index type a real matrix `M` with nonnegative entries is read as the nonnegative kernel
`NonnegKernel.ofMatrix M` (entries through `ENNReal.ofReal`). Its powers are the powers of `M`, its
action on `ofReal ∘ d`, for `d ≥ 0`, is `ofReal ∘ M.mulVec d`, and, when the powers of `M` are
entrywise summable (in particular when the spectral radius of `M` is below one), its potential is
the Neumann solution `Matrix.neumannSolve M d` and its Green kernel is the resolvent `(1 - M)⁻¹`,
read through `ENNReal.ofReal`.

## Main definitions

* `NonnegKernel.ofMatrix M` — the kernel `fun i j => ENNReal.ofReal (M i j)` of a real matrix.

## Main results

* `NonnegKernel.ofMatrix_pow` — `ofMatrix M ^ k = ofMatrix (M ^ k)` for `M` entrywise
  nonnegative.
* `NonnegKernel.ofMatrix_smul` — `ofMatrix M • ofReal ∘ d = ofReal ∘ M.mulVec d` for `M` and `d`
  nonnegative.
* `NonnegKernel.potential_ofMatrix` — for `M`, `d` nonnegative and entrywise summable powers,
  the potential of `ofReal ∘ d` is `ofReal ∘ M.neumannSolve d`;
  `NonnegKernel.potential_ofMatrix_of_spectralRadius_lt_one` — the same under
  `spectralRadius ℂ (M.map Complex.ofReal) < 1`.
* `NonnegKernel.green_ofMatrix` — for `M` entrywise nonnegative with entrywise summable powers,
  the Green kernel of `ofMatrix M` is `ofMatrix (1 - M)⁻¹`.
* `Matrix.IsIrreducible.isIrreducible_ofMatrix`, `Matrix.IsPrimitive.exists_isDoeblin_ofMatrix`,
  `NonnegKernel.exists_boundedPerronVector_ofMatrix` — the kernel of an irreducible nonnegative
  matrix is irreducible; that of a primitive one satisfies a Doeblin condition at the point mass
  at any index; a positive eigenvector of a nonnegative matrix is a bounded Perron vector of its
  kernel with the eigenvalue read in `[0, ∞]`.

## Modeling decisions

* The finite real layer (`Matrix n n ℝ`, `Matrix.neumannSolve`) is compared with the kernel layer
  through `ENNReal.ofReal`, which is faithful on nonnegative reals; nonnegativity of `M` and `d`
  is a hypothesis wherever the comparison needs it.
* The hypothesis of the agreement is the one the real layer uses, entrywise summability of the
  powers; the spectral-radius form follows from
  `Matrix.summable_pow_apply_of_spectralRadius_lt_one`.

## Scope

* Only finite index types (`Fintype`) and real matrices with nonnegative entries are compared.
* Without summability of the powers the kernel potential may be `∞` while the real Neumann solve
  takes a junk value; no statement is made there.

## Tags

nonnegative matrix, Neumann series, potential, resolvent

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- The `[0, ∞]` reading of a finite sum of products of nonnegative reals. -/
theorem tsum_ofReal_mul_ofReal {n : Type*} [Fintype n] {a b : n → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) :
    ∑' j, ENNReal.ofReal (a j) * ENNReal.ofReal (b j) = ENNReal.ofReal (∑ j, a j * b j) := by
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (ha j) (hb j)]
  exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (ha j)).symm

end ENNReal

namespace NonnegKernel

variable {n : Type*}

/-- The nonnegative kernel of a real matrix: its entries read in `[0, ∞]` through
`ENNReal.ofReal` (negative entries are read as `0`). -/
def ofMatrix (M : Matrix n n ℝ) : NonnegKernel n := fun i j => ENNReal.ofReal (M i j)

theorem ofMatrix_apply (M : Matrix n n ℝ) (i j : n) :
    ofMatrix M i j = ENNReal.ofReal (M i j) := rfl

variable [Fintype n]

/-- The action of `ofMatrix M` on a nonnegative real vector, for `M` entrywise nonnegative, is the
real action, read in `[0, ∞]`. -/
theorem ofMatrix_smul {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {d : n → ℝ}
    (hd : ∀ j, 0 ≤ d j) :
    ofMatrix M • (fun j => ENNReal.ofReal (d j)) = fun i => ENNReal.ofReal (M.mulVec d i) := by
  funext i
  change _ = ENNReal.ofReal (∑ j, M i j * d j)
  rw [smul_apply]
  exact ENNReal.tsum_ofReal_mul_ofReal (hM i) hd

variable [DecidableEq n]

/-- The powers of `ofMatrix M` are the kernels of the powers of `M`, for `M` entrywise
nonnegative. -/
theorem ofMatrix_pow {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ofMatrix M ^ k = ofMatrix (M ^ k) := by
  induction k with
  | zero =>
    ext i j
    rw [pow_zero, pow_zero, ofMatrix_apply, one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    ext i l
    rw [pow_succ, ih, mul_apply, pow_succ, ofMatrix_apply, Matrix.mul_apply]
    exact ENNReal.tsum_ofReal_mul_ofReal (Matrix.pow_apply_nonneg hM k i) (fun j => hM j l)

/-- **Agreement with the Neumann solve.** For `M` and `d` nonnegative with entrywise summable
powers of `M`, the potential of `ofReal ∘ d` under `ofMatrix M` is `ofReal ∘ M.neumannSolve d`. -/
theorem potential_ofMatrix {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {d : n → ℝ}
    (hd : ∀ j, 0 ≤ d j) (hsum : ∀ i j, Summable fun k => (M ^ k) i j) :
    potential (ofMatrix M) (fun j => ENNReal.ofReal (d j)) =
      fun i => ENNReal.ofReal (M.neumannSolve d i) := by
  funext i
  rw [potential_apply, Matrix.neumannSolve,
    ENNReal.ofReal_tsum_of_nonneg (fun k => Matrix.mulVec_nonneg
      (Matrix.pow_apply_nonneg hM k) hd i)
      (Matrix.summable_pow_mulVec_of_summable_apply hsum d i)]
  refine tsum_congr fun k => ?_
  rw [ofMatrix_pow hM, ofMatrix_smul (Matrix.pow_apply_nonneg hM k) hd]

/-- **Agreement with the Neumann solve below spectral radius one.** For `M` and `d` nonnegative
with `spectralRadius ℂ (M.map Complex.ofReal) < 1`, the potential of `ofReal ∘ d` under
`ofMatrix M` is `ofReal ∘ M.neumannSolve d`. -/
theorem potential_ofMatrix_of_spectralRadius_lt_one {M : Matrix n n ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hρ : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    potential (ofMatrix M) (fun j => ENNReal.ofReal (d j)) =
      fun i => ENNReal.ofReal (M.neumannSolve d i) :=
  potential_ofMatrix hM hd (Matrix.summable_pow_apply_of_spectralRadius_lt_one hρ)

/-- **The Green kernel is the resolvent.** For `M` nonnegative with entrywise summable powers,
the Green kernel of `ofMatrix M` is the kernel of `(1 - M)⁻¹`. -/
theorem green_ofMatrix {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) : green (ofMatrix M) = ofMatrix (1 - M)⁻¹ := by
  ext i j
  rw [green_apply, ofMatrix_apply, Matrix.inv_one_sub_apply hsum,
    ENNReal.ofReal_tsum_of_nonneg (fun k => Matrix.pow_apply_nonneg hM k i j) (hsum i j)]
  exact tsum_congr fun k => by rw [ofMatrix_pow hM]; rfl

end NonnegKernel

namespace Matrix

variable {V : Type*} {M : Matrix V V ℝ}

/-- **An irreducible matrix gives an irreducible kernel**: the kernel `ofReal ∘ M` read from an
irreducible nonnegative matrix is irreducible. -/
theorem IsIrreducible.isIrreducible_ofMatrix [Finite V] (hM : M.IsIrreducible) :
    (NonnegKernel.ofMatrix M).IsIrreducible := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro i j
  obtain ⟨k, hk, hpos⟩ := (isIrreducible_iff_exists_pow_pos hM.nonneg).1 hM i j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have hne : (NonnegKernel.ofMatrix M ^ (0 + m + 1)) i j ≠ 0 := by
    rw [NonnegKernel.ofMatrix_pow hM.nonneg, NonnegKernel.ofMatrix_apply]
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  rw [zero_add, pow_succ, NonnegKernel.mul_apply] at hne
  obtain ⟨l, hl⟩ : ∃ l, (NonnegKernel.ofMatrix M ^ m) i l * NonnegKernel.ofMatrix M l j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ENNReal.tsum_eq_zero.2 h)
  rw [mul_ne_zero_iff] at hl
  exact Relation.TransGen.tail' ((NonnegKernel.exists_pow_apply_ne_zero_iff _ i l).1 ⟨m, hl.1⟩)
    hl.2

/-- **A primitive matrix gives a Doeblin kernel**: for a primitive nonnegative matrix and any
index `o`, the kernel `ofReal ∘ M` satisfies a Doeblin condition at the point mass at `o`
(`o` is a hub). -/
theorem IsPrimitive.exists_isDoeblin_ofMatrix [Fintype V] [DecidableEq V] (hM : M.IsPrimitive)
    (o : V) :
    ∃ (n : ℕ) (c : ℝ≥0∞), (NonnegKernel.ofMatrix M).IsDoeblin n c (PMF.pure o) := by
  obtain ⟨hnn, k, hk, hpos⟩ := hM
  have : Nonempty V := ⟨o⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (M ^ k) i o
  refine ⟨k, ENNReal.ofReal ((M ^ k) i₀ o), hk, ENNReal.ofReal_pos.2 (hpos i₀ o), fun i j => ?_⟩
  rw [NonnegKernel.ofMatrix_pow hnn, NonnegKernel.ofMatrix_apply, PMF.pure_apply]
  split_ifs with h
  · subst h
    rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (hi₀ i)
  · rw [mul_zero]
    exact zero_le

end Matrix

namespace NonnegKernel

variable {V : Type*} [Fintype V] {M : Matrix V V ℝ}

/-- **A positive eigenvector of a nonnegative matrix is a bounded Perron vector** of the kernel
`ofReal ∘ M`, with the same eigenvalue read in `[0, ∞]`. -/
theorem exists_boundedPerronVector_ofMatrix (hM : ∀ i j, 0 ≤ M i j) {z : V → ℝ} {r : ℝ}
    (hz : ∀ i, 0 < z i) (hr : 0 ≤ r) (hzr : ∀ i, M.mulVec z i = r * z i) :
    ∃ P : (ofMatrix M).BoundedPerronVector,
      P.radius = ENNReal.ofReal r ∧ P.vec = fun i => ENNReal.ofReal (z i) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨⟨ENNReal.ofReal r, fun i => ENNReal.ofReal (z i), funext fun i => isEmptyElim i,
      ⟨1, one_pos, fun i => isEmptyElim i⟩, ⟨1, fun i => isEmptyElim i⟩⟩, rfl, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min z
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max z
  have heq : ofMatrix M • (fun i => ENNReal.ofReal (z i)) =
      ENNReal.ofReal r • fun i => ENNReal.ofReal (z i) := by
    rw [ofMatrix_smul hM fun j => (hz j).le]
    funext i
    rw [hzr i, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hr]
  refine ⟨⟨ENNReal.ofReal r, fun i => ENNReal.ofReal (z i), heq,
    ⟨(z i₀).toNNReal, Real.toNNReal_pos.2 (hz i₀), fun i => ?_⟩, ⟨(z i₁).toNNReal, fun i => ?_⟩⟩,
    rfl, rfl⟩
  · exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (hi₀ i))
  · exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (hi₁ i))

end NonnegKernel
