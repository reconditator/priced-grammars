/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Irreducible
import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The Perron–Frobenius theorem for an irreducible nonnegative matrix

An irreducible matrix with nonnegative real entries, on a nonempty finite index type, has a
strictly positive right eigenvector and a strictly positive left eigenvector, both at the
eigenvalue `ρ(A)`; that eigenvalue is strictly positive; its real eigenspace is a line; and
raising any entry of the matrix strictly raises `ρ(A)`.

## Main definitions

* `Matrix.cwFeasible A P C` — the compact feasible set of the Collatz–Wielandt maximisation.

## Main results

* `Matrix.spectralRadius_eq_of_mulVec_eq` — for a matrix with nonnegative entries, a strictly
  positive eigenvector's eigenvalue **is** the spectral radius. No irreducibility.
* `Matrix.exists_pos_eigenvector` — **existence of a strictly positive eigenvector**, with a
  nonnegative eigenvalue, for a nonnegative matrix satisfying the combinatorial irreducibility
  datum (for every `i, j` some power of `A` has a positive `(i, j)` entry).
* `Matrix.exists_perron` — for `Matrix.IsIrreducible A`, the same with `0 < r` and
  `ρ(A) = ENNReal.ofReal r`.
* `Matrix.IsIrreducible.eq_smul` (and `Matrix.eq_smul_of_mulVec_eq`) — **geometric simplicity**, for
  an irreducible nonnegative matrix: every real eigenvector at the eigenvalue of a strictly positive
  eigenvector is a real multiple of it.
* `Matrix.exists_left_pos_eigenvector` — a strictly positive left eigenvector at the root of any
  strictly positive right eigenvector of an irreducible matrix.
* `Matrix.exists_perron_pair` — for an irreducible matrix, left and right strictly positive vectors
  at one common root, normalised so that their overlap is `1`.
* `Matrix.spectralRadius_lt_of_entrywise_lt`, `Matrix.spectralRadius_lt_of_ne` —
  **strict dominance**: for `A` irreducible and `A ≤ B` entrywise with one entry strictly
  larger (resp. `A ≠ B`), `ρ(A) < ρ(B)`.
* `Matrix.spectralRadius_eq_one_of_vecMul_eq` — for a nonnegative matrix with the combinatorial
  irreducibility datum, a strictly positive left *fixed* vector (`x ᵥ* A = x`) pins `ρ(A) = 1`.

## Modeling decisions

* Matrices are real, `Matrix n n ℝ` over a finite index type; nonnegativity is the entrywise
  hypothesis `∀ i j, 0 ≤ A i j`, or is carried by `Matrix.IsIrreducible A`, which includes it.
* Irreducibility enters in two forms: Mathlib's `Matrix.IsIrreducible`, and the bare datum
  `∀ i j, ∃ k, 0 < (A ^ k) i j` together with nonnegativity; the bare form is used where it is
  all the argument needs.
* The spectral radius is `spectralRadius ℂ (A.map Complex.ofReal)`, the spectral radius of the
  complexified matrix, valued in `ℝ≥0∞`; a real root `r ≥ 0` is compared to it through
  `ENNReal.ofReal r`.
* Eigenvectors are written coordinatewise, `∀ i, (A *ᵥ z) i = r * z i`, and left eigenvectors as
  `∀ j, (l ᵥ* A) j = r * l j`; "strictly positive" is `∀ i, 0 < z i`.
* The existence results take `[Nonempty n]`: on an empty index type there is no positive
  vector to produce.

## Scope

* Geometric simplicity is for real eigenvectors at the Perron root; algebraic simplicity and
  the spectral projection are not proved here (see
  `PricedGrammars.Classical.NonnegMatrix.PerronSimplicity`).
* Nothing here concerns the other eigenvalues of modulus `ρ(A)` (the peripheral spectrum) or
  the convergence of powers; irreducible need not mean primitive.
* Reducible matrices are not treated: every existence result assumes irreducibility (in one of
  its two forms), and strict dominance assumes it of the smaller matrix `A`.
* `Matrix.spectralRadius_eq_of_mulVec_eq` identifies `ρ(A)` only given a strictly positive
  eigenvector; it says nothing for a merely nonnegative one.

## Implementation notes

The route is Collatz–Wielandt, with no fixed-point theorem and no combinatorial path-length
bound.

1. **Positivity.** `Matrix.exists_neumannPrefix_pos` turns irreducibility into a single
   entrywise-positive matrix `P = Σ_{k<m} A^k` commuting with `A`.
2. **Attainment.** The Collatz–Wielandt *multiplier* is maximised over the compact set
   `Matrix.cwFeasible`, the pairs `(x, t)` with `x` in the standard simplex, `t ∈ [0, C]`, and
   `t·(P·x) ≤ A·(P·x)`; no quotient is formed. `C` is the total mass `Σ_{i,j} A i j`, an
   a-priori bound on any admissible multiplier.
3. **It is an eigenvector.** At the maximiser, `z = P·x₀` satisfies `A·z ≥ r·z`; a strict
   inequality anywhere would yield an admissible multiplier `r + ε`.
4. **The root is the spectral radius**, by `Matrix.spectralRadius_eq_of_mulVec_eq`, which uses
   two Collatz–Wielandt bounds and no irreducibility.
5. **The left vector** is the right vector of `Aᵀ`, and the two roots agree because the overlap
   `ℓ·z` is strictly positive.

## References

O. Perron, *Zur Theorie der Matrices*, Math. Ann. **64** (1907), 248–263;
G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912), 456–477. The Collatz–Wielandt route followed here
is that of E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed.,
Springer (1981), §1.3, with the classical `(I + A)^{card n − 1}` positivity
device replaced by a Neumann prefix.

## Tags

Perron-Frobenius, nonnegative matrix, irreducible matrix, spectral radius, eigenvector

-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## A positive eigenvector's eigenvalue is the spectral radius -/

omit [DecidableEq n] in
/-- **The eigenvalue of a strictly positive eigenvector of a nonnegative matrix is nonnegative.**
`A·v` has nonnegative entries and `v` has positive ones, so the ratio cannot be negative. This is
what lets the statement below carry no sign hypothesis. -/
theorem nonneg_of_mulVec_eq [Nonempty n] {A : Matrix n n ℝ} {v : n → ℝ} {c : ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i)
    (h : ∀ i, (A *ᵥ v) i = c * v i) : 0 ≤ c := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 : 0 ≤ (A *ᵥ v) i := mulVec_nonneg hA (fun j => (hv j).le) i
  rw [h i] at h1
  nlinarith [hv i]

/-- **A strictly positive eigenvector's eigenvalue is the spectral radius.** For
a matrix with nonnegative entries and a strictly positive `v` with `A·v = c·v`,
`ρ(A) = c`.

This is *not* a Perron–Frobenius statement and needs no irreducibility: the
hypothesis is simultaneously `A·v ≤ c·v` and `c·v ≤ A·v`, so the two
Collatz–Wielandt bounds close it by antisymmetry. What Perron–Frobenius supplies
is the *existence* of such a `v`. -/
theorem spectralRadius_eq_of_mulVec_eq [Nonempty n] {A : Matrix n n ℝ} {v : n → ℝ}
    {c : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 < v i)
    (h : ∀ i, (A *ᵥ v) i = c * v i) :
    spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal c :=
  le_antisymm
    (spectralRadius_le_of_mulVec_le hA hv (nonneg_of_mulVec_eq hA hv h) fun i => (h i).le)
    (le_spectralRadius_of_le_mulVec hA hv (nonneg_of_mulVec_eq hA hv h) fun i => (h i).ge)

/-! ## An a-priori bound on admissible multipliers -/

omit [DecidableEq n] in
/-- **Admissible Collatz–Wielandt multipliers are bounded by the total mass.** For a matrix `A` with
nonnegative entries: if `t·w ≤ A·w` for some strictly positive `w`, then `t ≤ Σ_{i,j} A i j`. This
is what makes the maximisation below run over a *compact* interval. -/
theorem le_sum_sum_of_le_mulVec [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : n → ℝ} (hw : ∀ i, 0 < w i) {t : ℝ}
    (h : ∀ i, t * w i ≤ (A *ᵥ w) i) : t ≤ ∑ i, ∑ j, A i j := by
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have h1 : t * ∑ i, w i ≤ ∑ i, (A *ᵥ w) i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h i
  have h2 : ∑ i, (A *ᵥ w) i = ∑ j, (∑ i, A i j) * w j := by
    simp only [Matrix.mulVec_apply_eq_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have h3 : ∑ j, (∑ i, A i j) * w j ≤ ∑ j, (∑ i, ∑ j, A i j) * w j := by
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hw j).le
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j' => A i j') (fun j' _ => hA i j') (Finset.mem_univ j)
  refine le_of_mul_le_mul_right ?_ hs
  calc t * ∑ i, w i ≤ ∑ i, (A *ᵥ w) i := h1
    _ = ∑ j, (∑ i, A i j) * w j := h2
    _ ≤ ∑ j, (∑ i, ∑ j, A i j) * w j := h3
    _ = (∑ i, ∑ j, A i j) * ∑ j, w j := (Finset.mul_sum _ _ _).symm
    _ = (∑ i, ∑ j, A i j) * ∑ i, w i := rfl

/-! ## The compact feasible set -/

/-- The **Collatz–Wielandt feasible set**: the pairs `(x, t)` with `x` in the
standard simplex, `t ∈ [0, C]`, and `t·(P·x) ≤ A·(P·x)` entrywise.

Testing the inequality on `P·x` rather than on `x` is what keeps the test vector strictly positive
when `P` is, so the constraint stays a finite conjunction of closed conditions and no ratio is ever
formed at a zero denominator. Maximising the *multiplier* over this set, rather than maximising the
ratio `min_i (A·x)_i / x_i` over the simplex, avoids any division: positivity of `P·x` is used only
to prove the set nonempty. -/
noncomputable def cwFeasible (A P : Matrix n n ℝ) (C : ℝ) : Set ((n → ℝ) × ℝ) :=
  (stdSimplex ℝ n ×ˢ Set.Icc (0 : ℝ) C) ∩
    {p | ∀ i, p.2 * (P *ᵥ p.1) i ≤ (A *ᵥ (P *ᵥ p.1)) i}

omit [DecidableEq n] in
/-- Membership in the Collatz–Wielandt feasible set, unfolded. -/
theorem mem_cwFeasible {A P : Matrix n n ℝ} {C : ℝ} {p : (n → ℝ) × ℝ} :
    p ∈ cwFeasible A P C ↔
      (p.1 ∈ stdSimplex ℝ n ∧ p.2 ∈ Set.Icc (0 : ℝ) C) ∧
        ∀ i, p.2 * (P *ᵥ p.1) i ≤ (A *ᵥ (P *ᵥ p.1)) i := Iff.rfl

omit [DecidableEq n] in
/-- **The feasible set is compact.** It is a closed condition cut out of the
product of the standard simplex with a bounded interval. -/
theorem cwFeasible_isCompact (A P : Matrix n n ℝ) (C : ℝ) :
    IsCompact (cwFeasible A P C) := by
  refine IsCompact.inter_right ((isCompact_stdSimplex ℝ n).prod isCompact_Icc) ?_
  have hset : {p : (n → ℝ) × ℝ | ∀ i, p.2 * (P *ᵥ p.1) i ≤ (A *ᵥ (P *ᵥ p.1)) i}
      = ⋂ i : n, {p : (n → ℝ) × ℝ | p.2 * (P *ᵥ p.1) i ≤ (A *ᵥ (P *ᵥ p.1)) i} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  refine isClosed_iInter fun i => isClosed_le ?_ ?_
  · exact continuous_snd.mul
      ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_fst))
  · exact (continuous_apply i).comp
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_fst))

omit [DecidableEq n] in
/-- **The feasible set is nonempty.** The multiplier `0` is feasible at any vertex of the simplex.
Here `A` and `P` have nonnegative entries and `0 ≤ C`. -/
theorem cwFeasible_nonempty [Nonempty n] {A P : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hP : ∀ i j, 0 ≤ P i j) {C : ℝ} (hC : 0 ≤ C) : (cwFeasible A P C).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hsingle : ∀ k, (0 : ℝ) ≤ (Pi.single i₀ (1 : ℝ) : n → ℝ) k := by
    intro k
    rw [Pi.single_apply]
    split
    · exact zero_le_one
    · exact le_rfl
  refine ⟨(Pi.single i₀ 1, 0), ⟨⟨single_mem_stdSimplex ℝ i₀, ⟨le_rfl, hC⟩⟩, fun i => ?_⟩⟩
  rw [zero_mul]
  exact mulVec_nonneg hA (fun j => mulVec_nonneg hP hsingle j) i

/-! ## Existence of a strictly positive eigenvector -/

/-- **Existence of a strictly positive eigenvector.** From the combinatorial
irreducibility datum alone — for every pair `i, j` some power of `A` carries `i`
to `j` — a matrix with nonnegative entries has a strictly positive eigenvector
with a nonnegative eigenvalue. No fixed-point theorem is used. -/
theorem exists_pos_eigenvector [Nonempty n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hirr : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    ∃ (z : n → ℝ) (r : ℝ), (∀ i, 0 < z i) ∧ 0 ≤ r ∧ ∀ i, (A *ᵥ z) i = r * z i := by
  classical
  obtain ⟨m, -, hPpos⟩ := exists_neumannPrefix_pos hA hirr
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix n n ℝ, P = neumannPrefix A m := ⟨_, rfl⟩
  have hP : ∀ i j, 0 < P i j := by rw [hPdef]; exact hPpos
  have hcomm : ∀ x : n → ℝ, A *ᵥ (P *ᵥ x) = P *ᵥ (A *ᵥ x) := by
    intro x
    rw [hPdef]
    exact mulVec_neumannPrefix_comm A m x
  have hC0 : 0 ≤ ∑ i, ∑ j, A i j :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hA _ _
  obtain ⟨p₀, hp₀, hmax⟩ :=
    (cwFeasible_isCompact A P (∑ i, ∑ j, A i j)).exists_isMaxOn
      (cwFeasible_nonempty hA (fun i j => (hP i j).le) hC0) continuous_snd.continuousOn
  obtain ⟨x₀, r⟩ := p₀
  rw [mem_cwFeasible] at hp₀
  obtain ⟨⟨hx₀, hr⟩, hfeas⟩ := hp₀
  simp only at hfeas
  have hx₀ne : ∃ j, 0 < x₀ j := by
    by_contra hcon
    have hzero : ∑ j, x₀ j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (not_lt.mp fun h => hcon ⟨j, h⟩) (hx₀.1 j)
    rw [hx₀.2] at hzero
    exact one_ne_zero hzero
  obtain ⟨z, hzdef⟩ : ∃ z : n → ℝ, z = P *ᵥ x₀ := ⟨_, rfl⟩
  have hz : ∀ i, 0 < z i := by
    rw [hzdef]; exact fun i => mulVec_pos hP hx₀.1 hx₀ne i
  have hge : ∀ i, r * z i ≤ (A *ᵥ z) i := by rw [hzdef]; exact hfeas
  refine ⟨z, r, hz, hr.1, ?_⟩
  by_contra hcon
  obtain ⟨i₁, hi₁⟩ : ∃ i, (A *ᵥ z) i ≠ r * z i := by
    by_contra hall
    exact hcon fun i => not_not.mp fun hne => hall ⟨i, hne⟩
  have hlt : r * z i₁ < (A *ᵥ z) i₁ := lt_of_le_of_ne (hge i₁) (Ne.symm hi₁)
  obtain ⟨u, hudef⟩ : ∃ u : n → ℝ, u = fun i => (A *ᵥ z) i - r * z i := ⟨_, rfl⟩
  have hu0 : ∀ i, 0 ≤ u i := by intro i; rw [hudef]; exact sub_nonneg.mpr (hge i)
  have hu1 : 0 < u i₁ := by rw [hudef]; exact sub_pos.mpr hlt
  obtain ⟨y, hydef⟩ : ∃ y : n → ℝ, y = P *ᵥ z := ⟨_, rfl⟩
  have hy : ∀ i, 0 < y i := by
    rw [hydef]; exact fun i => mulVec_pos hP (fun i => (hz i).le) ⟨i₁, hz i₁⟩ i
  have hPu : ∀ i, 0 < (P *ᵥ u) i := fun i => mulVec_pos hP hu0 ⟨i₁, hu1⟩ i
  have hkey : ∀ i, (A *ᵥ y) i = r * y i + (P *ᵥ u) i := by
    intro i
    have h1 : (A *ᵥ y) i = (P *ᵥ (A *ᵥ z)) i := by rw [hydef, hcomm z]
    have h2 : (P *ᵥ u) i = (P *ᵥ (A *ᵥ z)) i - r * (P *ᵥ z) i := by
      rw [hudef]
      exact mulVec_sub_const_mul P r (A *ᵥ z) z i
    rw [h1, h2, hydef]
    ring
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ,
      ε = Finset.univ.inf' Finset.univ_nonempty fun i : n => (P *ᵥ u) i / y i := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεdef, Finset.lt_inf'_iff]
    exact fun i _ => div_pos (hPu i) (hy i)
  have hεle : ∀ i, ε * y i ≤ (P *ᵥ u) i := by
    intro i
    rw [← le_div_iff₀ (hy i), hεdef]
    exact Finset.inf'_le (fun i : n => (P *ᵥ u) i / y i) (Finset.mem_univ i)
  have hfeasy : ∀ i, (r + ε) * y i ≤ (A *ᵥ y) i := by
    intro i
    have hexp : (r + ε) * y i = r * y i + ε * y i := by ring
    rw [hexp, hkey i]
    linarith [hεle i]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = ∑ i, z i := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]; exact Finset.sum_pos (fun i _ => hz i) Finset.univ_nonempty
  obtain ⟨x₁, hx₁def⟩ : ∃ x₁ : n → ℝ, x₁ = fun i => s⁻¹ * z i := ⟨_, rfl⟩
  have hsinv : 0 < s⁻¹ := inv_pos.mpr hs
  have hx₁mem : x₁ ∈ stdSimplex ℝ n := by
    constructor
    · intro i
      rw [hx₁def]
      exact mul_nonneg hsinv.le (hz i).le
    · rw [hx₁def, ← Finset.mul_sum, ← hsdef, inv_mul_cancel₀ hs.ne']
  have hPx₁ : ∀ i, (P *ᵥ x₁) i = s⁻¹ * y i := by
    intro i
    rw [hx₁def, hydef]
    exact mulVec_const_mul P s⁻¹ z i
  have hAPx₁ : ∀ i, (A *ᵥ (P *ᵥ x₁)) i = s⁻¹ * (A *ᵥ y) i := by
    intro i
    rw [show (P *ᵥ x₁) = fun j => s⁻¹ * y j from funext hPx₁]
    exact mulVec_const_mul A s⁻¹ y i
  have hscale : ∀ i, (r + ε) * (P *ᵥ x₁) i ≤ (A *ᵥ (P *ᵥ x₁)) i := by
    intro i
    rw [hPx₁, hAPx₁]
    calc (r + ε) * (s⁻¹ * y i) = s⁻¹ * ((r + ε) * y i) := by ring
      _ ≤ s⁻¹ * (A *ᵥ y) i := mul_le_mul_of_nonneg_left (hfeasy i) hsinv.le
  have hmem : (x₁, r + ε) ∈ cwFeasible A P (∑ i, ∑ j, A i j) := by
    rw [mem_cwFeasible]
    refine ⟨⟨hx₁mem, ⟨by linarith [hr.1], ?_⟩⟩, hscale⟩
    refine le_sum_sum_of_le_mulVec hA (w := P *ᵥ x₁) (fun i => ?_) hscale
    rw [hPx₁]
    exact mul_pos hsinv (hy i)
  have hle : r + ε ≤ r := isMaxOn_iff.mp hmax _ hmem
  linarith

/-- **The Perron eigenpair, right vector.** An irreducible matrix has a strictly positive right
eigenvector whose eigenvalue is strictly positive and is the spectral radius. -/
theorem exists_perron [Nonempty n] {A : Matrix n n ℝ} (hirr : Matrix.IsIrreducible A) :
    ∃ (z : n → ℝ) (r : ℝ), (∀ i, 0 < z i) ∧ 0 < r ∧ (∀ i, (A *ᵥ z) i = r * z i) ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  have hA : ∀ i j, 0 ≤ A i j := hirr.nonneg
  have hpow := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr
  obtain ⟨z, r, hz, hr0, heig⟩ := exists_pos_eigenvector hA hirr.exists_pow_pos
  have hpowz := pow_mulVec_eq_of_mulVec_eq heig
  have hrpos : 0 < r := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    obtain ⟨k, hk0, hk⟩ := hpow i₀ i₀
    have h1 : (A ^ k) i₀ i₀ * z i₀ ≤ ((A ^ k) *ᵥ z) i₀ := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.single_le_sum (f := fun j => (A ^ k) i₀ j * z j)
        (fun j _ => mul_nonneg (Matrix.pow_apply_nonneg hA k i₀ j) (hz j).le)
        (Finset.mem_univ i₀)
    rw [hpowz k i₀] at h1
    have h2 : 0 < r ^ k * z i₀ := lt_of_lt_of_le (mul_pos hk (hz i₀)) h1
    rcases hr0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_pow hk0.ne', zero_mul] at h2
      exact lt_irrefl 0 h2
  exact ⟨z, r, hz, hrpos, heig, spectralRadius_eq_of_mulVec_eq hA hz heig⟩

/-! ## Geometric simplicity -/

/-- **Geometric simplicity of the Perron root.** For an irreducible nonnegative
matrix, every real eigenvector belonging to the eigenvalue of a strictly
positive one is a scalar multiple of it: the eigenspace is a line.

The argument is again Collatz–Wielandt, with no fixed-point input — the maximal
ratio `t = max_i (w i / z i)` makes `t·z − w` a nonnegative eigenvector
vanishing at one coordinate, and an entrywise-positive Neumann prefix cannot
send a nonzero nonnegative vector to something that vanishes. -/
theorem eq_smul_of_mulVec_eq [Nonempty n] {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hirr : ∀ i j, ∃ k, 0 < (A ^ k) i j) {z w : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (hzeig : ∀ i, (A *ᵥ z) i = r * z i) (hweig : ∀ i, (A *ᵥ w) i = r * w i) :
    ∃ t : ℝ, ∀ i, w i = t * z i := by
  classical
  obtain ⟨t, htdef⟩ : ∃ t : ℝ,
      t = Finset.univ.sup' Finset.univ_nonempty fun i : n => w i / z i := ⟨_, rfl⟩
  obtain ⟨i₁, -, hi₁⟩ :=
    Finset.univ.exists_mem_eq_sup' (Finset.univ_nonempty (α := n)) fun i : n => w i / z i
  obtain ⟨d, hddef⟩ : ∃ d : n → ℝ, d = fun i => t * z i - w i := ⟨_, rfl⟩
  have hd0 : ∀ j, 0 ≤ d j := by
    intro j
    have hle : w j / z j ≤ t := by
      rw [htdef]
      exact Finset.le_sup' (fun i : n => w i / z i) (Finset.mem_univ j)
    rw [div_le_iff₀ (hz j)] at hle
    simp only [hddef]
    linarith
  have hzne : z i₁ ≠ 0 := (hz i₁).ne'
  have hd1 : d i₁ = 0 := by
    have ht : t * z i₁ = w i₁ := by
      rw [htdef, hi₁]
      field_simp
    simp only [hddef]
    rw [ht, sub_self]
  have hdeig : ∀ i, (A *ᵥ d) i = r * d i := by
    intro i
    simp only [hddef]
    rw [mulVec_const_mul_sub A t z w i, hzeig i, hweig i]
    ring
  have hpowd := pow_mulVec_eq_of_mulVec_eq hdeig
  obtain ⟨m, -, hPpos⟩ := exists_neumannPrefix_pos hA hirr
  have hPd : ∀ i, (neumannPrefix A m *ᵥ d) i = (∑ k ∈ Finset.range m, r ^ k) * d i := by
    intro i
    rw [neumannPrefix_mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hpowd k i
  have hall : ∀ j, d j = 0 := by
    by_contra hcon
    obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < d j := by
      by_contra h2
      exact hcon fun j => le_antisymm (not_lt.mp fun h => h2 ⟨j, h⟩) (hd0 j)
    have h1 : 0 < (neumannPrefix A m *ᵥ d) i₁ := mulVec_pos hPpos hd0 ⟨j₀, hj₀⟩ i₁
    rw [hPd i₁, hd1, mul_zero] at h1
    exact lt_irrefl 0 h1
  refine ⟨t, fun i => ?_⟩
  have hi := hall i
  simp only [hddef] at hi
  linarith

omit [DecidableEq n] in
/-- The `Matrix.IsIrreducible` reading of `Matrix.eq_smul_of_mulVec_eq`. -/
theorem IsIrreducible.eq_smul [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z w : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (hzeig : ∀ i, (A *ᵥ z) i = r * z i) (hweig : ∀ i, (A *ᵥ w) i = r * w i) :
    ∃ t : ℝ, ∀ i, w i = t * z i := by
  classical
  exact eq_smul_of_mulVec_eq hirr.nonneg hirr.exists_pow_pos hz hzeig hweig

/-! ## The left vector, and the normalised pair -/

omit [DecidableEq n] in
/-- **A strictly positive left eigenvector at the same root.** It is the right vector of `Aᵀ`, and
its root must agree with the given one because the overlap `ℓ·z` is strictly positive. Here `A` is
irreducible and `z` is a strictly positive right eigenvector of `A` at `r`. -/
theorem exists_left_pos_eigenvector [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) {z : n → ℝ} {r : ℝ} (hz : ∀ i, 0 < z i)
    (heig : ∀ i, (A *ᵥ z) i = r * z i) :
    ∃ l : n → ℝ, (∀ i, 0 < l i) ∧ ∀ j, (l ᵥ* A) j = r * l j := by
  classical
  obtain ⟨l', r', hl', -, heig', -⟩ := exists_perron hirr.transpose
  have heigl : ∀ j, (l' ᵥ* A) j = r' * l' j := by
    intro j
    rw [← Matrix.mulVec_transpose]
    exact heig' j
  have hS : 0 < ∑ i, l' i * z i :=
    Finset.sum_pos (fun i _ => mul_pos (hl' i) (hz i)) Finset.univ_nonempty
  have hroot : r' = r := by
    have hdot : l' ⬝ᵥ (A *ᵥ z) = l' ᵥ* A ⬝ᵥ z := Matrix.dotProduct_mulVec l' A z
    have hL : l' ⬝ᵥ (A *ᵥ z) = r * ∑ i, l' i * z i := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [heig i]; ring
    have hR : l' ᵥ* A ⬝ᵥ z = r' * ∑ i, l' i * z i := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [heigl i]; ring
    rw [hL, hR] at hdot
    exact mul_right_cancel₀ hS.ne' hdot.symm
  exact ⟨l', hl', fun j => by rw [heigl j, hroot]⟩

/-- **The full Perron pair.** Left and right strictly positive eigenvectors for one common root,
normalised so that their overlap is `1`, together with the identification of the root with the
spectral radius. Here `A` is irreducible. -/
theorem exists_perron_pair [Nonempty n] {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) :
    ∃ (l z : n → ℝ) (r : ℝ), (∀ i, 0 < l i) ∧ (∀ i, 0 < z i) ∧ 0 < r ∧
      (∀ j, (l ᵥ* A) j = r * l j) ∧ (∀ i, (A *ᵥ z) i = r * z i) ∧
      (∑ i, l i * z i) = 1 ∧
      spectralRadius ℂ (A.map Complex.ofReal) = ENNReal.ofReal r := by
  obtain ⟨z, r, hz, hr, heig, hspec⟩ := exists_perron hirr
  obtain ⟨l', hl', heigl⟩ := exists_left_pos_eigenvector hirr hz heig
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i, l' i * z i := ⟨_, rfl⟩
  have hS : 0 < S := by
    rw [hSdef]
    exact Finset.sum_pos (fun i _ => mul_pos (hl' i) (hz i)) Finset.univ_nonempty
  refine ⟨S⁻¹ • l', z, r, ?_, hz, hr, ?_, heig, ?_, hspec⟩
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hS) (hl' i)
  · intro j
    rw [Matrix.smul_vecMul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [heigl j]
    ring
  · have hpt : ∀ i, (S⁻¹ • l') i * z i = S⁻¹ * (l' i * z i) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Finset.mul_sum, ← hSdef,
      inv_mul_cancel₀ hS.ne']

/-! ## Strict dominance -/

/-- **Strict Perron dominance.** An irreducible nonnegative `A` dominated
entrywise by `B`, with at least one entry strictly increased, has strictly
smaller spectral radius.

`B` inherits irreducibility, so it has a strictly positive eigenvector `z` at
`ρ(B)`; then `A·z ≤ ρ(B)·z` with strict inequality in the row where `A` falls
short. `A`'s own entrywise-positive Neumann prefix spreads that one coordinate's
slack to all of them, producing a Collatz–Wielandt upper bound for `A` that is
uniformly below `ρ(B)`. -/
theorem spectralRadius_lt_of_entrywise_lt {A B : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (hAB : ∀ i j, A i j ≤ B i j)
    {i₀ j₀ : n} (hstrict : A i₀ j₀ < B i₀ j₀) :
    spectralRadius ℂ (A.map Complex.ofReal) < spectralRadius ℂ (B.map Complex.ofReal) := by
  classical
  have : Nonempty n := ⟨i₀⟩
  have hA : ∀ i j, 0 ≤ A i j := hirr.nonneg
  obtain ⟨z, ρB, hz, hρ, heig, hspec⟩ := exists_perron (isIrreducible_of_le hirr hAB)
  have hAz : ∀ i, (A *ᵥ z) i ≤ ρB * z i := by
    intro i
    rw [← heig i, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hz j).le
  have hAz₀ : (A *ᵥ z) i₀ < ρB * z i₀ := by
    rw [← heig i₀, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hAB i₀ j) (hz j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hstrict (hz j₀)⟩
  obtain ⟨w, hwdef⟩ : ∃ w : n → ℝ, w = fun i => ρB * z i - (A *ᵥ z) i := ⟨_, rfl⟩
  have hw0 : ∀ i, 0 ≤ w i := by intro i; rw [hwdef]; exact sub_nonneg.mpr (hAz i)
  have hw1 : 0 < w i₀ := by rw [hwdef]; exact sub_pos.mpr hAz₀
  obtain ⟨m, -, hPpos⟩ := exists_neumannPrefix_pos hA hirr.exists_pow_pos
  obtain ⟨P, hPdef⟩ : ∃ P : Matrix n n ℝ, P = neumannPrefix A m := ⟨_, rfl⟩
  have hP : ∀ i j, 0 < P i j := by rw [hPdef]; exact hPpos
  have hcomm : A *ᵥ (P *ᵥ z) = P *ᵥ (A *ᵥ z) := by
    rw [hPdef]; exact mulVec_neumannPrefix_comm A m z
  obtain ⟨v, hvdef⟩ : ∃ v : n → ℝ, v = P *ᵥ z := ⟨_, rfl⟩
  have hv : ∀ i, 0 < v i := by
    rw [hvdef]; exact fun i => mulVec_pos hP (fun k => (hz k).le) ⟨i₀, hz i₀⟩ i
  have hPw : ∀ i, 0 < (P *ᵥ w) i := fun i => mulVec_pos hP hw0 ⟨i₀, hw1⟩ i
  have hkey : ∀ i, (A *ᵥ v) i = ρB * v i - (P *ᵥ w) i := by
    intro i
    have h1 : (A *ᵥ v) i = (P *ᵥ (A *ᵥ z)) i := by rw [hvdef, hcomm]
    have h2 : (P *ᵥ w) i = ρB * (P *ᵥ z) i - (P *ᵥ (A *ᵥ z)) i := by
      rw [hwdef]
      exact mulVec_const_mul_sub P ρB z (A *ᵥ z) i
    rw [h1, h2, hvdef]
    ring
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = Finset.univ.sup' Finset.univ_nonempty fun i : n => (A *ᵥ v) i / v i := ⟨_, rfl⟩
  have hcle : ∀ i, (A *ᵥ v) i ≤ c * v i := by
    intro i
    rw [← div_le_iff₀ (hv i), hcdef]
    exact Finset.le_sup' (fun i : n => (A *ᵥ v) i / v i) (Finset.mem_univ i)
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ (A *ᵥ v) i₀ := mulVec_nonneg hA (fun k => (hv k).le) i₀
    nlinarith [hcle i₀, hv i₀]
  have hclt : c < ρB := by
    rw [hcdef, Finset.sup'_lt_iff]
    intro i _
    rw [div_lt_iff₀ (hv i), hkey i]
    linarith [hPw i]
  rw [hspec]
  exact lt_of_le_of_lt (spectralRadius_le_of_mulVec_le hA hv hc0 hcle)
    ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hclt)

/-- **Strict Perron dominance, the `A ≠ B` reading**: if `A ≠ B`, the spectral radius of `A` is
strictly below that of `B`. Here `A` is irreducible and `A ≤ B` entry by entry. -/
theorem spectralRadius_lt_of_ne {A B : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) :
    spectralRadius ℂ (A.map Complex.ofReal) < spectralRadius ℂ (B.map Complex.ofReal) := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hcon
    exact hne (by funext i j; exact not_not.mp fun h => hcon ⟨i, j, h⟩)
  exact spectralRadius_lt_of_entrywise_lt hirr hAB (lt_of_le_of_ne (hAB i₀ j₀) hij)

/-! ## A positive left fixed vector pins the root at one -/

/-- **A strictly positive left fixed vector forces `ρ(A) = 1` exactly.** Pair
the fixed vector `x` against the positive right eigenvector `z`: the scalar
`x ⬝ᵥ (A *ᵥ z)` is `r·(x ⬝ᵥ z)` read from the right and `x ⬝ᵥ z` read from the
left, and `x ⬝ᵥ z > 0`, so `r = 1`. -/
theorem spectralRadius_eq_one_of_vecMul_eq [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hirr : ∀ i j, ∃ k, 0 < (A ^ k) i j)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) (hflow : x ᵥ* A = x) :
    spectralRadius ℂ (A.map Complex.ofReal) = 1 := by
  obtain ⟨z, r, hz, -, heig⟩ := exists_pos_eigenvector hA hirr
  have hxz : 0 < x ⬝ᵥ z :=
    Finset.sum_pos (fun i _ => mul_pos (hx i) (hz i)) Finset.univ_nonempty
  have hright : x ⬝ᵥ (A *ᵥ z) = r * (x ⬝ᵥ z) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [heig i]; ring
  have hleft : x ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ z := by rw [Matrix.dotProduct_mulVec, hflow]
  have hr1 : r = 1 := by
    have h : r * (x ⬝ᵥ z) = 1 * (x ⬝ᵥ z) := by rw [← hright, hleft, one_mul]
    exact mul_right_cancel₀ (ne_of_gt hxz) h
  rw [spectralRadius_eq_of_mulVec_eq hA hz heig, hr1, ENNReal.ofReal_one]

end Matrix
