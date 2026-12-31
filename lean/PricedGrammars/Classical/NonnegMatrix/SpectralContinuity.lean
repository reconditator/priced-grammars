/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Continuity of the spectral radius on matrices, and principal submatrices

Continuity of the spectral radius on complex matrices, monotonicity of the spectral radius of a
nonnegative matrix under principal submatrices and under an exchange of dominating matrices, and
the continuity of the determinant and of the characteristic value (`continuous_det`,
`continuous_charValue`); with the polynomial and multiset facts they use.

## Main results

* `isOpen_setOf_spectralRadius_lt` — upper semicontinuity of the spectral radius,
  from Gelfand's formula.
* `pow_natDegree_le_norm_eval`, `isOpen_setOf_lt_spectralRadius` — the separation
  bound for a monic polynomial, and lower semicontinuity.
* `continuous_spectralRadius_matrix` — **`X ↦ ρ(X)` is continuous on `Matrix V V ℂ`**, with no
  nonnegativity, irreducibility or diagonalizability hypothesis. This and
  `isOpen_setOf_spectralRadius_lt` assume `[Nonempty V]`.
* `spectralRadius_submatrix_le` — a principal submatrix of an entrywise-nonnegative
  real matrix has no larger spectral radius.
* `Matrix.exists_spectralRadius_le_of_exchange` — if a nonnegative matrix is dominated at every
  strictly positive test vector `v` by some member of a finite family of nonnegative matrices
  (the member may depend on `v`), its spectral radius is at most that of some member.

## Modeling decisions

* **Matrices and polynomials only.** The results are matrix facts over finite index types, plus the
  monic polynomial and multiset facts they use.
* **Complex matrices, extended radii.** Continuity is stated on `Matrix V V ℂ` for the spectral
  radius in `ℝ≥0∞` (and for its real value, `continuous_toReal_spectralRadius`); real matrices
  enter through `A.map Complex.ofReal`.
* **Nonempty index types.** `[Nonempty V]` is assumed wherever the norm of the identity is used.

## Scope

Continuity comes with no modulus: no rate or Lipschitz bound on `X ↦ ρ(X)` is claimed. The
monotonicity results need entrywise nonnegativity (`spectralRadius_submatrix_le`,
`exists_spectralRadius_le_of_exchange`). The exchange result needs a finite family and domination at
every strictly positive test vector, and names no particular member. No determinant bound is stated
here.

## Implementation notes

### Continuity

The two halves of continuity are proved by different routes, and only one of them is analytic:

* **Upper semicontinuity** (`isOpen_setOf_spectralRadius_lt`) is Gelfand's
  formula and nothing else: `ρ(X) ≤ ‖X^k‖^{1/k}` for every `k`, so `ρ` is a
  pointwise infimum of continuous functions.
* **Lower semicontinuity** (`isOpen_setOf_lt_spectralRadius`) is elementary
  algebra: a monic polynomial all of whose roots are at distance at least `δ`
  from `z` has `‖p(z)‖ ≥ δ^{deg p}` (`pow_natDegree_le_norm_eval`). Applied to
  the characteristic polynomial, whose value at a fixed `z` is the continuous
  function `Y ↦ det(z·1 − Y)`, this says that a matrix near one with an
  eigenvalue at `z` has an eigenvalue near `z`. No argument principle, no
  Rouché, no continuity-of-roots theorem is used; the quantitative separation bound
  does the whole job, and it is where the finite dimension enters.

The combination is `continuous_spectralRadius_matrix`.

### Principal submatrices

`spectralRadius_submatrix_le` — for an entrywise-nonnegative real matrix and
an injection `ι` of index types, `ρ(A[ι,ι]) ≤ ρ(A)`. The powers of the
submatrix are dominated entrywise by the corresponding entries of the powers
of `A` (an injection embeds the intermediate sums), so the `L∞` operator norms
compare and Gelfand closes it. This is the zero-extension argument done
without extending anything.

### Conventions

* Levels are taken in `ℝ≥0` for the lower-semicontinuity statement (a level
  above which a spectral radius sits is finite by construction) and in
  `ℝ≥0∞` for the upper one; `continuous_spectralRadius_matrix` reconciles the
  two through `tendsto_order`.
* `[Nonempty V]` appears wherever `‖(1 : Matrix V V ℂ)‖₊ = 1` is used.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, ch. 5
  (Gelfand's formula) and ch. 8 (nonnegative matrices).

## Tags

spectral radius, continuity, Gelfand formula, principal submatrix, characteristic polynomial
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter Polynomial

namespace Matrix


/-! ### A separation bound for the value of a monic polynomial -/

/-- A multiset of reals bounded below entrywise by `δ ≥ 0` has product at
least `δ` to the number of its entries. -/
theorem pow_card_le_prod {s : Multiset ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ x ∈ s, δ ≤ x) : δ ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      have ha : δ ≤ a := h a (Multiset.mem_cons_self a s)
      have hs : ∀ x ∈ s, δ ≤ x := fun x hx => h x (Multiset.mem_cons_of_mem hx)
      have hprod : δ ^ Multiset.card s ≤ s.prod := ih hs
      have hnn : 0 ≤ s.prod := le_trans (pow_nonneg hδ _) hprod
      rw [Multiset.card_cons, Multiset.prod_cons, pow_succ]
      calc δ ^ Multiset.card s * δ ≤ s.prod * a := mul_le_mul hprod ha hδ hnn
        _ = a * s.prod := mul_comm _ _

/-- The norm of a product over a multiset of complex numbers is the product of
the norms. -/
theorem norm_multiset_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun x => ‖x‖).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

/-- **The separation bound.** If every root of a monic complex polynomial `p`
is at distance at least `δ ≥ 0` from `z`, then `‖p(z)‖ ≥ δ^{deg p}`.

This is the whole content of lower semicontinuity of the spectral radius: it
says a polynomial cannot be small at a point unless it has a root nearby, with
an explicit modulus. -/
theorem pow_natDegree_le_norm_eval {p : ℂ[X]} (hm : p.Monic) {z : ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ w ∈ p.roots, δ ≤ ‖z - w‖) :
    δ ^ p.natDegree ≤ ‖p.eval z‖ := by
  have hsp : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hsp
  rw [hsp.eval_eq_prod_roots_of_monic hm, norm_multiset_prod, Multiset.map_map]
  have hcard' : Multiset.card (p.roots.map fun w => ‖z - w‖) = p.natDegree := by
    rw [Multiset.card_map, hcard]
  have hmem : ∀ x ∈ p.roots.map fun w => ‖z - w‖, δ ≤ x := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hx
    exact h w hw
  have := pow_card_le_prod (s := p.roots.map fun w => ‖z - w‖) hδ hmem
  rw [hcard'] at this
  simpa [Function.comp_def] using this

section Matrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Continuity of the entries and of the determinant -/

omit [DecidableEq V] in
/-- Every entry of a complex matrix is dominated by its `L∞` operator norm. -/
theorem nnnorm_entry_le_linfty_of_map (A : Matrix V V ℂ) (i j : V) : ‖A i j‖₊ ≤ ‖A‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => by positivity)
    (Finset.mem_univ j)

/-- The determinant is continuous: it is a polynomial in the entries, and
reading off an entry is `1`-Lipschitz for the `L∞` operator norm. -/
theorem continuous_det : Continuous fun Y : Matrix V V ℂ => Y.det := by
  have hentry : ∀ i j : V, Continuous fun Y : Matrix V V ℂ => Y i j := by
    intro i j
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
    intro Y Y'
    have h : ‖(Y - Y') i j‖ ≤ ‖Y - Y'‖ := by
      have := nnnorm_entry_le_linfty_of_map (Y - Y') i j
      exact_mod_cast this
    rw [Matrix.sub_apply] at h
    simpa [dist_eq_norm] using h
  simp only [Matrix.det_apply']
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => hentry (σ i) i

/-- For a fixed `z`, the characteristic value `det(z·1 − Y)` is continuous
in `Y`. -/
theorem continuous_charValue (z : ℂ) :
    Continuous fun Y : Matrix V V ℂ => (Matrix.scalar V z - Y).det :=
  continuous_det.comp (continuous_const.sub continuous_id)

/-! ### Upper semicontinuity: Gelfand -/

/-- **Upper semicontinuity of the spectral radius.** `{X : ρ(X) < r}` is open.

Gelfand's formula makes `ρ` the pointwise limit — and, by the standard bound
`ρ(X) ≤ ‖X^k‖^{1/k}`, the pointwise infimum — of continuous functions. -/
theorem isOpen_setOf_spectralRadius_lt [Nonempty V] (r : ℝ≥0∞) :
    IsOpen {X : Matrix V V ℂ | spectralRadius ℂ X < r} := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hgel := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius X
  have hev : ∀ᶠ n : ℕ in atTop, (‖X ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ) < r :=
    (tendsto_order.1 hgel).2 r hX
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (‖X ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) < r := by
    obtain ⟨n, hn, hnpos⟩ := (hev.and (eventually_gt_atTop 0)).exists
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hnpos).symm⟩
    refine ⟨m, ?_⟩
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [← hcast]
    exact hn
  -- the map whose sublevel set is the neighbourhood
  set f : Matrix V V ℂ → ℝ≥0∞ :=
    fun Y => (‖Y ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / ((m : ℝ) + 1)) with hf
  have hfcont : Continuous f := by
    refine ENNReal.continuous_rpow_const.comp ?_
    exact ENNReal.continuous_coe.comp (continuous_nnnorm.comp (continuous_pow (m + 1)))
  have hopen : IsOpen (f ⁻¹' Set.Iio r) := hfcont.isOpen_preimage _ isOpen_Iio
  refine Filter.mem_of_superset (hopen.mem_nhds hm) fun Y hY => ?_
  have h1 : (‖(1 : Matrix V V ℂ)‖₊ : ℝ≥0∞) = 1 := by rw [nnnorm_one, ENNReal.coe_one]
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ Y m
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  exact lt_of_le_of_lt hle hY

/-! ### Lower semicontinuity: the separation bound -/

/-- **Lower semicontinuity of the spectral radius.** `{X : r < ρ(X)}` is open.

If `z` is a spectral point of `X` with `‖z‖ > r`, then `det(z·1 − X) = 0`; the
separation bound forces every `Y` at which that determinant is smaller than
`(‖z‖ − r)^{|V|}` to have a spectral point within `‖z‖ − r` of `z`, hence one
of norm above `r`. -/
theorem isOpen_setOf_lt_spectralRadius (r : ℝ≥0) :
    IsOpen {X : Matrix V V ℂ | (r : ℝ≥0∞) < spectralRadius ℂ X} := by
  rw [isOpen_iff_mem_nhds]
  intro X hX
  -- a spectral point of `X` of norm above `r`
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ spectrum ℂ X, (r : ℝ≥0∞) < (‖z‖₊ : ℝ≥0∞) := by
    simp only [spectralRadius, lt_iSup_iff] at hX
    obtain ⟨z, hz, hzr⟩ := hX
    exact ⟨z, hz, hzr⟩
  have hzr' : (r : ℝ) < ‖z‖ := by
    have := ENNReal.coe_lt_coe.mp hzr
    exact_mod_cast this
  set δ : ℝ := ‖z‖ - (r : ℝ) with hδdef
  have hδ : 0 < δ := by simp only [hδdef]; linarith
  set N : ℕ := Fintype.card V with hN
  have hδN : (0 : ℝ) < δ ^ N := pow_pos hδ N
  -- the neighbourhood
  have hopen : IsOpen {Y : Matrix V V ℂ | ‖(Matrix.scalar V z - Y).det‖ < δ ^ N} :=
    isOpen_lt (continuous_norm.comp (continuous_charValue z)) continuous_const
  have hmemX : X ∈ {Y : Matrix V V ℂ | ‖(Matrix.scalar V z - Y).det‖ < δ ^ N} := by
    have hroot : X.charpoly.IsRoot z := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    have hdet : (Matrix.scalar V z - X).det = 0 := by
      rw [← Matrix.eval_charpoly]; exact hroot
    change ‖(Matrix.scalar V z - X).det‖ < δ ^ N
    rw [hdet, norm_zero]
    exact hδN
  refine Filter.mem_of_superset (hopen.mem_nhds hmemX) fun Y hY => ?_
  -- some root of `Y`'s characteristic polynomial is within `δ` of `z`
  have hdeg : Y.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim Y
  have hval : ‖Y.charpoly.eval z‖ < δ ^ Y.charpoly.natDegree := by
    rw [hdeg, Matrix.eval_charpoly]; exact hY
  have hex : ∃ w ∈ Y.charpoly.roots, ‖z - w‖ < δ := by
    by_contra hcon
    have hcon' : ∀ w ∈ Y.charpoly.roots, δ ≤ ‖z - w‖ := fun w hw =>
      not_lt.mp fun hlt => hcon ⟨w, hw, hlt⟩
    exact absurd (pow_natDegree_le_norm_eval (Matrix.charpoly_monic Y) hδ.le hcon')
      (not_le.mpr hval)
  obtain ⟨w, hw, hwd⟩ := hex
  have hwspec : w ∈ spectrum ℂ Y :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hw)
  have hwnorm : (r : ℝ) < ‖w‖ := by
    have h1 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
    simp only [hδdef] at hwd
    linarith
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ Y) => (‖z‖₊ : ℝ≥0∞))
    w hwspec)
  exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hwnorm)

/-- **Continuity of the spectral radius.** `X ↦ ρ(X)` is
continuous on square complex matrices — at reducible matrices, at nonnegative
matrices, and everywhere else. Neither irreducibility nor nonnegativity is
used. -/
theorem continuous_spectralRadius_matrix [Nonempty V] :
    Continuous fun X : Matrix V V ℂ => spectralRadius ℂ X := by
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hane : a ≠ ⊤ := ha.ne_top
    have hcoe : a = ((a.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hane).symm
    rw [hcoe] at ha ⊢
    exact (isOpen_setOf_lt_spectralRadius a.toNNReal).mem_nhds ha
  · exact (isOpen_setOf_spectralRadius_lt a).mem_nhds ha

/-- The real-valued reading: a matrix's spectral radius is finite, so the
`toReal` transfer of `continuous_spectralRadius_matrix` is continuous too. -/
theorem continuous_toReal_spectralRadius [Nonempty V] :
    Continuous fun X : Matrix V V ℂ => (spectralRadius ℂ X).toReal := by
  rw [continuous_iff_continuousAt]
  intro X
  have hfin : spectralRadius ℂ X ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) X)
  exact (ENNReal.continuousAt_toReal hfin).comp
    (continuous_spectralRadius_matrix (V := V)).continuousAt

/-! ### Principal submatrices -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Gelfand comparison across index types.** If the `L∞` norms of the powers of `a` are dominated
by those of `b`, then `ρ(a) ≤ ρ(b)`. -/
theorem spectralRadius_le_of_pow_nnnorm_le [Nonempty W] {a : Matrix W W ℂ}
    {b : Matrix V V ℂ} (h : ∀ n : ℕ, (‖a ^ n‖₊ : ℝ≥0∞) ≤ ‖b ^ n‖₊) :
    spectralRadius ℂ a ≤ spectralRadius ℂ b := by
  refine ge_of_tendsto (spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius b) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have h1 : (‖(1 : Matrix W W ℂ)‖₊ : ℝ≥0∞) = 1 := by rw [nnnorm_one, ENNReal.coe_one]
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ a m
  rw [h1, ENNReal.one_rpow, mul_one] at hle
  refine hle.trans ?_
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact ENNReal.rpow_le_rpow (h (m + 1)) (by positivity)

/-- Powers of a principal submatrix are dominated entrywise by the corresponding entries of the
powers of the ambient matrix, when that matrix is nonnegative: the intermediate sums of the
submatrix run over an injective image inside the ambient index set, and every omitted term is
nonnegative. -/
theorem pow_submatrix_le {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ι : W → V} (hι : Function.Injective ι) (k : ℕ) (i j : W) :
    ((A.submatrix ι ι) ^ k) i j ≤ (A ^ k) (ι i) (ι j) := by
  induction k generalizing i j with
  | zero =>
      by_cases h : i = j
      · subst h; simp
      · have hne : ι i ≠ ι j := fun hc => h (hι hc)
        simp [h, hne]
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ l : W, ((A.submatrix ι ι) ^ k) i l * (A.submatrix ι ι) l j
          ≤ ∑ l : W, (A ^ k) (ι i) (ι l) * A (ι l) (ι j) := by
            refine Finset.sum_le_sum fun l _ => ?_
            simp only [Matrix.submatrix_apply]
            exact mul_le_mul_of_nonneg_right (ih i l) (hA (ι l) (ι j))
        _ = ∑ l ∈ Finset.univ.image ι, (A ^ k) (ι i) l * A l (ι j) := by
            rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
        _ ≤ ∑ l : V, (A ^ k) (ι i) l * A l (ι j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun l _ _ => mul_nonneg (Matrix.pow_apply_nonneg hA k _ _) (hA _ _)

/-- **The principal-submatrix bound.** For an entrywise-nonnegative real
matrix, every principal submatrix has spectral radius at most that of the
whole: `ρ(A[ι,ι]) ≤ ρ(A)`. The zero-extension argument, done without
extending anything. -/
theorem spectralRadius_submatrix_le [Nonempty W] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ι : W → V} (hι : Function.Injective ι) :
    spectralRadius ℂ ((A.submatrix ι ι).map Complex.ofReal)
      ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
  refine spectralRadius_le_of_pow_nnnorm_le fun n => ?_
  have hmapA : ((A.submatrix ι ι).map Complex.ofReal) ^ n
      = ((A.submatrix ι ι) ^ n).map Complex.ofReal :=
    ((A.submatrix ι ι).map_pow Complex.ofRealHom n).symm
  have hmapB : (A.map Complex.ofReal) ^ n = (A ^ n).map Complex.ofReal :=
    (A.map_pow Complex.ofRealHom n).symm
  rw [hmapA, hmapB, Matrix.linfty_opNNNorm_map_ofReal, Matrix.linfty_opNNNorm_map_ofReal]
  refine ENNReal.coe_le_coe.mpr ?_
  rw [Matrix.linfty_opNNNorm_def, Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖(A ^ n) i j‖₊)
    (Finset.mem_univ (ι i)))
  have hsubnn : ∀ j : W, 0 ≤ ((A.submatrix ι ι) ^ n) i j := fun j =>
    Matrix.pow_apply_nonneg (fun a b => hA (ι a) (ι b)) n i j
  have hAnn : ∀ (a b : V), 0 ≤ (A ^ n) a b := fun a b => Matrix.pow_apply_nonneg hA n a b
  rw [← NNReal.coe_le_coe]
  push_cast
  calc ∑ j : W, (‖((A.submatrix ι ι) ^ n) i j‖₊ : ℝ)
      = ∑ j : W, ((A.submatrix ι ι) ^ n) i j :=
        Finset.sum_congr rfl fun j _ => by
          rw [coe_nnnorm, Real.norm_of_nonneg (hsubnn j)]
    _ ≤ ∑ j : W, (A ^ n) (ι i) (ι j) :=
        Finset.sum_le_sum fun j _ => pow_submatrix_le hA hι n i j
    _ = ∑ j ∈ Finset.univ.image ι, (A ^ n) (ι i) j := by
        rw [Finset.sum_image (fun a _ b _ hab => hι hab)]
    _ ≤ ∑ j : V, (A ^ n) (ι i) j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ => hAnn _ _
    _ = ∑ j : V, (‖(A ^ n) (ι i) j‖₊ : ℝ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [coe_nnnorm, Real.norm_of_nonneg (hAnn _ _)]

end Matrices

end Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Freezing an exchange of dominating matrices -/

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Freezing an exchange.** Let `A` be a nonnegative matrix and `E` a finite family of
nonnegative matrices such that against every positive test vector `v` some member dominates `A`,
`A·v ≤ E_k·v`. Then `ρ(A) ≤ ρ(E_k)` for one member `k`. -/
theorem exists_spectralRadius_le_of_exchange [Nonempty V] {ι : Type*} [Finite ι]
    {A : Matrix V V ℝ} {E : ι → Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hE : ∀ k i j, 0 ≤ E k i j)
    (hex : ∀ v : V → ℝ, (∀ i, 0 < v i) → ∃ k, ∀ i, (A *ᵥ v) i ≤ (E k *ᵥ v) i) :
    ∃ k, spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ ((E k).map Complex.ofReal) := by
  classical
  let pert : Matrix V V ℝ → ℝ → Matrix V V ℝ := fun B ε => Matrix.of fun i j => B i j + ε
  have hpert : ∀ (B : Matrix V V ℝ) (ε : ℝ) (i j : V), pert B ε i j = B i j + ε :=
    fun _ _ _ _ => rfl
  have hsplit : ∀ (B : Matrix V V ℝ) (ε : ℝ) (z : V → ℝ) (i : V),
      (pert B ε *ᵥ z) i = (B *ᵥ z) i + ε * ∑ j, z j := by
    intro B ε z i
    simp only [Matrix.mulVec, dotProduct, hpert, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have hcont : ∀ k, Continuous fun ε : ℝ =>
      spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal) := by
    intro k
    refine (Matrix.continuous_spectralRadius_matrix
      (V := V)).comp ?_
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.map_apply, hpert]
    exact Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ k, spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal) := by
    intro ε hε
    have hpos : ∀ i j, 0 < pert A ε i j := fun i j => by
      rw [hpert]; linarith [hA i j]
    have hirr : (pert A ε).IsIrreducible := by
      rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j => (hpos i j).le]
      exact fun i j => ⟨1, one_pos, by simpa using hpos i j⟩
    obtain ⟨z, r, hzpos, hrpos, heig, hspec⟩ := Matrix.exists_perron hirr
    obtain ⟨k, hk⟩ := hex z hzpos
    refine ⟨k, ?_⟩
    have h1 : spectralRadius ℂ (A.map Complex.ofReal)
        ≤ spectralRadius ℂ ((pert A ε).map Complex.ofReal) :=
      Matrix.spectralRadius_le_of_entrywise_le hA fun i j => by rw [hpert]; linarith
    have h2 : ENNReal.ofReal r ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal) := by
      refine Matrix.le_spectralRadius_of_le_mulVec (fun i j => ?_) hzpos hrpos.le fun i => ?_
      · rw [hpert]; linarith [hE k i j]
      · rw [← heig i, hsplit A, hsplit (E k)]
        linarith [hk i]
    rw [hspec] at h1
    exact h1.trans h2
  have hclosed : ∀ k, IsClosed {ε : ℝ | spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal)} :=
    fun k => isClosed_Ici.preimage (hcont k)
  have hunion : IsClosed (⋃ k, {ε : ℝ | spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal)}) :=
    isClosed_iUnion_of_finite hclosed
  have hcover : Set.Ioi (0 : ℝ) ⊆ ⋃ k, {ε : ℝ | spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal)} := by
    intro ε hε
    obtain ⟨k, hk⟩ := hstep ε hε
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hzero : (0 : ℝ) ∈ ⋃ k, {ε : ℝ | spectralRadius ℂ (A.map Complex.ofReal)
      ≤ spectralRadius ℂ ((pert (E k) ε).map Complex.ofReal)} := by
    have hcl := hunion.closure_subset_iff.mpr hcover
    exact hcl (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzero
  refine ⟨k, ?_⟩
  have hE0 : pert (E k) 0 = E k := by
    ext i j
    rw [hpert, add_zero]
  simpa [hE0] using hk

end Exchange

end Matrix

namespace Matrix

/-- **The spectral radius of a `1×1` nonnegative matrix is its entry.** Both
Collatz–Wielandt directions of the Gelfand kernel, at the constant
test vector. -/
theorem spectralRadius_fin_one {A : Matrix (Fin (1 : ℕ)) (Fin (1 : ℕ)) ℝ}
    (hA : ∀ (i j : Fin (1 : ℕ)), (0 : ℝ) ≤ A i j) : spectralRadius ℂ (A.map Complex.ofReal) =
    ENNReal.ofReal (A (0 : Fin (1 : ℕ)) (0 : Fin (1 : ℕ))) := by
  refine le_antisymm ?_ ?_
  · refine spectralRadius_le_of_mulVec_le (v := fun _ => (1 : ℝ)) hA
      (fun _ => one_pos) (hA 0 0) fun i => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [Matrix.mulVec_apply_eq_sum]
  · refine le_spectralRadius_of_le_rowSum hA (hA 0 0) fun i => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp

end Matrix
