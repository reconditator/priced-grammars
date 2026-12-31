/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real


/-!
# Auxiliaries for the spectral theory of nonnegative matrices

Elementary facts about real matrices, their powers, their action on vectors and
their `L∞` operator norm, together with the Neumann solver for an affine system
`y = d + M·y`. No statement here concerns a *spectral* object; the spectral theory itself is in
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius` and the modules that import it.
Matrices are real and square over a finite index type; nonnegativity, summability of the powers
or vanishing of the powers is a hypothesis of the individual theorem that needs it. The one
exception on the entries is `Matrix.pow_succ_mulVec_apply_eq_sum`, which is over any semiring.

## Main definitions

* `Matrix.neumannSolve M d` — the coordinatewise sum `Σ_k (M^k·d)`, the
  canonical solution of the affine system `y = d + M·y`.

## Main results

* `Matrix.mulVec_nonneg`, `Matrix.mulVec_mono`, `Matrix.vecMul_nonneg` — the
  order behaviour of the matrix action, for a matrix with nonnegative entries.
* `Matrix.pow_apply_le_of_entrywise_le` — for `0 ≤ A ≤ B` entrywise, `A^k ≤ B^k` entrywise.
* `Matrix.nnnorm_apply_le_linfty_opNNNorm` — every entry of any real matrix is bounded in norm
  by its `L∞` operator norm.
* `Matrix.linfty_opNNNorm_le_of_rowSum_le`,
  `Matrix.le_linfty_opNNNorm_of_le_rowSum`,
  `Matrix.linfty_opNNNorm_lt_one_of_rowSum_lt_one` — the `L∞` operator norm of a
  nonnegative matrix is its largest row sum, as one-sided bounds (an upper bound from row sums
  at most `c`, a lower bound from one row sum at least `c`, and the strict bound below `1`).
* `Matrix.linfty_opNNNorm_map_ofReal`, `Matrix.map_ofReal_pow` — the entrywise
  complexification is an isometry for that norm and commutes with powers.
* `Matrix.summable_transpose_pow_entry` — entrywise summability of the powers
  passes to the transpose.
* `Matrix.neumannSolve_eq`, `Matrix.eq_neumannSolve` — the Neumann series solves
  the affine system, and is its only solution, under entrywise summability of
  the powers.
* `Matrix.affine_solution_unique` — uniqueness again, from the weaker hypothesis
  that the entries of the powers merely vanish.
* `Matrix.neumannSolve_transpose_single_apply`, `Matrix.neumannSolve_transpose_single_nonneg` — at a
  one-hot source the Neumann solve of the transpose at the index `R` is the series of the entries
  `(M^k) s R` of the matrix itself, `s` the index of the source, and is nonnegative when the matrix
  is.
* `ENNReal.rpow_pow_succ_inv` — `(x^(m+1))^(1/(m+1)) = x` in `ℝ≥0∞`.
* `Matrix.neumannSolve_pos_iff_exists_reflTransGen` — for a nonnegative matrix with summable
  powers and a nonnegative source, the Neumann sum is positive at `R` iff some index reachable
  from `R` along positive entries (in zero or more steps) carries a positive source.
* `Pi.single_one_eq_ite` — the one-hot vector `Pi.single s 1` is the indicator of `s`.
* `Matrix.mulVec_pow_add` — `(A^(m+n)·b) i = Σ_j (A^m) i j · (A^n·b) j`.
* `Matrix.summable_pow_of_le` — entrywise summability of the powers passes from `B` to any `A`
  with `0 ≤ A ≤ B` entrywise.
* `Matrix.exists_sum_pow_apply_le_of_mulVec_eq` — the row sums of the powers of a nonnegative
  matrix with a positive right eigenvector at `ρ` are at most a constant times `ρ ^ k`.
* `Matrix.pow_succ_mulVec_apply_eq_sum` — `(M^(k+1) d)_i = Σ_j M(i, j)·(M^k d)_j`.
* `Matrix.monotone_pow_mulVec_of_le` — for `A ≥ 0` and `v ≤ A v`, the vectors `A^n v` are
  monotone in `n`.

## Modeling decisions

* Matrices are `Matrix n n ℝ` over a `Fintype` index; the action on vectors is `*ᵥ` (rows act on
  columns), so `(M^k·d) i` sums `d` against row `i` of `M^k`.
  `Matrix.pow_succ_mulVec_apply_eq_sum` alone is over any semiring.
* Nonnegativity is stated in the pointwise form `∀ i j, 0 ≤ A i j` rather than through the order
  instance on `Matrix`: that is the form in which a matrix built from nonnegative data carries
  the fact, and the `Matrix` order instance is scoped.
* The operator norm is mathlib's scoped `L∞` operator norm
  (`open scoped Matrix.Norms.Operator`), the largest absolute row sum; bounds into `ℝ≥0∞` go
  through `ENNReal.ofReal`.
* `Matrix.neumannSolve M d` is defined for every `M` and `d` as a `tsum`; where the series does
  not converge the `tsum` takes mathlib's junk value `0`. The theorems that identify it as a
  solution assume entrywise summability of the powers.
* Positivity of the Neumann sum is read along the relation "`M a b > 0`", taken reflexively and
  transitively (`Relation.ReflTransGen`), so the index itself counts as reachable in zero steps.
* The one statement about vectors alone, `Pi.single_one_eq_ite`, sits in mathlib's `Pi`
  namespace; everything else is in `Matrix` (or `ENNReal`).

## Scope

* No spectral radius appears: the conditions used are entrywise summability of the powers
  (`neumannSolve_eq`, `eq_neumannSolve`) or entrywise vanishing of the powers
  (`affine_solution_unique`), not `ρ(M) < 1`; the link between them is not made here.
* `affine_solution_unique` gives uniqueness only, not existence; existence is given here only
  under summability of the powers (`neumannSolve_eq`).
* The norm results are one-sided bounds; the equality "operator norm = largest row sum" is not
  stated as one theorem.
* The positivity criterion `neumannSolve_pos_iff_exists_reflTransGen` assumes a nonnegative
  matrix, summable powers and a nonnegative source; no sign-indefinite version is given.

## References

R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, §5.6, §8.1.

## Tags

nonnegative matrix, matrix action, operator norm, Neumann series

-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace ENNReal

/-- Taking the `(m+1)`-st root undoes the `(m+1)`-st power in `ℝ≥0∞`. -/
theorem rpow_pow_succ_inv (x : ℝ≥0∞) (m : ℕ) :
    (x ^ (m + 1)) ^ (1 / ((m : ℝ) + 1)) = x := by
  have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [← ENNReal.rpow_natCast x (m + 1), ← ENNReal.rpow_mul]
  push_cast
  rw [mul_one_div, div_self hne, ENNReal.rpow_one]

end ENNReal

namespace Matrix

variable {n : Type*} [Fintype n]

/-! ## The matrix action on vectors -/

/-- A matrix with nonnegative entries maps the nonnegative cone into itself. -/
theorem mulVec_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : n → ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : n) : 0 ≤ (A *ᵥ x) i := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

/-- A matrix with nonnegative entries acts monotonically. -/
theorem mulVec_mono {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {x y : n → ℝ}
    (hxy : ∀ j, x j ≤ y j) (i : n) : (A *ᵥ x) i ≤ (A *ᵥ y) i := by
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)

/-- The left action of a matrix with nonnegative entries preserves the cone. -/
theorem vecMul_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (j : n) : 0 ≤ (x ᵥ* A) j := by
  rw [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hA i j)

/-- Scalar multiples pass through the matrix action, with the vector written pointwise. -/
theorem mulVec_const_mul (A : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) (i : n) :
    (A *ᵥ fun j => c * x j) i = c * (A *ᵥ x) i := by
  simp only [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Differences pass through the matrix action, with a scalar on the subtrahend. -/
theorem mulVec_sub_const_mul (A : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) (i : n) :
    (A *ᵥ fun j => x j - c * y j) i = (A *ᵥ x) i - c * (A *ᵥ y) i := by
  have h : (fun j => x j - c * y j) = x - c • y :=
    funext fun j => by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Differences pass through the matrix action, with a scalar on the minuend. -/
theorem mulVec_const_mul_sub (A : Matrix n n ℝ) (c : ℝ) (x y : n → ℝ) (i : n) :
    (A *ᵥ fun j => c * x j - y j) i = c * (A *ᵥ x) i - (A *ᵥ y) i := by
  have h : (fun j => c * x j - y j) = c • x - y :=
    funext fun j => by rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-! ## The `L∞` operator norm of a nonnegative matrix -/

/-- Every entry of a matrix is dominated by its `L∞` operator norm, the largest
absolute row sum. -/
theorem nnnorm_apply_le_linfty_opNNNorm (A : Matrix n n ℝ) (i j : n) : ‖A i j‖₊ ≤ ‖A‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => by positivity)
    (Finset.mem_univ j)

/-- Entrywise domination by a scalar multiple passes to the `L∞` operator norm, for matrices with
nonnegative entries and a scalar `c ≥ 0`. -/
theorem linfty_opNNNorm_le_of_entrywise_le {A B : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (hAB : ∀ i j, A i j ≤ c * B i j) : ‖A‖₊ ≤ c.toNNReal * ‖B‖₊ := by
  have hentry : ∀ i j, ‖A i j‖₊ ≤ c.toNNReal * ‖B i j‖₊ := by
    intro i j
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal c hc, coe_nnnorm,
      coe_nnnorm, Real.norm_of_nonneg (hA i j), Real.norm_of_nonneg (hB i j)]
    exact hAB i j
  rw [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  calc ∑ j, ‖A i j‖₊
      ≤ ∑ j, c.toNNReal * ‖B i j‖₊ := Finset.sum_le_sum fun j _ => hentry i j
    _ = c.toNNReal * ∑ j, ‖B i j‖₊ := (Finset.mul_sum _ _ _).symm
    _ ≤ c.toNNReal * ‖B‖₊ := by
        gcongr
        rw [Matrix.linfty_opNNNorm_def]
        exact Finset.le_sup (f := fun i => ∑ j, ‖B i j‖₊) (Finset.mem_univ i)

/-- A matrix with nonnegative entries all of whose row sums are at most `c` has
`L∞` operator norm at most `c`. -/
theorem linfty_opNNNorm_le_of_rowSum_le {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, 0 ≤ A i j) (h : ∀ i, ∑ j, A i j ≤ c) :
    (‖A‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  refine ENNReal.coe_le_coe.mpr ?_
  rw [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]
  push_cast
  calc ∑ j, (‖A i j‖₊ : ℝ) = ∑ j, A i j :=
        Finset.sum_congr rfl fun j _ => by
          rw [coe_nnnorm, Real.norm_of_nonneg (hA i j)]
    _ ≤ c := h i

/-- The `L∞` operator norm of a matrix with nonnegative entries is at least any
of its row sums. -/
theorem le_linfty_opNNNorm_of_le_rowSum {A : Matrix n n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, 0 ≤ A i j) (i : n) (h : c ≤ ∑ j, A i j) :
    ENNReal.ofReal c ≤ (‖A‖₊ : ℝ≥0∞) := by
  refine ENNReal.coe_le_coe.mpr ?_
  rw [Matrix.linfty_opNNNorm_def]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i))
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]
  push_cast
  calc c ≤ ∑ j, A i j := h
    _ = ∑ j, (‖A i j‖₊ : ℝ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [coe_nnnorm, Real.norm_of_nonneg (hA i j)]

/-- A matrix with nonnegative entries all of whose row sums are `< 1` has `L∞`
operator norm `< 1`. -/
theorem linfty_opNNNorm_lt_one_of_rowSum_lt_one {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h : ∀ i, ∑ j, A i j < 1) : ‖A‖₊ < 1 := by
  rw [Matrix.linfty_opNNNorm_def]
  refine Finset.sup_lt_iff (by norm_num) |>.mpr fun i _ => ?_
  rw [← NNReal.coe_lt_coe]
  push_cast
  calc ∑ j, ‖A i j‖
      = ∑ j, A i j :=
        Finset.sum_congr rfl fun j _ => Real.norm_of_nonneg (hA i j)
    _ < 1 := h i

/-! ## Complexification -/

/-- Entrywise complexification preserves the `L∞` operator norm. -/
theorem linfty_opNNNorm_map_ofReal (A : Matrix n n ℝ) :
    ‖A.map Complex.ofReal‖₊ = ‖A‖₊ := by
  simp only [Matrix.linfty_opNNNorm_def, Matrix.map_apply, Complex.nnnorm_real]

/-! ## Powers and complexification -/

variable [DecidableEq n]

/-- Entrywise complexification commutes with taking powers. -/
theorem map_ofReal_pow (A : Matrix n n ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal :=
  (A.map_pow Complex.ofRealHom k).symm

/-- **Entrywise domination passes to the matrix powers**, for a nonnegative
dominated matrix. -/
theorem pow_apply_le_of_entrywise_le {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) (i j : n) : (A ^ k) i j ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun l _ => ?_
      have h1 : (A ^ k) i l ≤ (B ^ k) i l := ih i l
      exact mul_le_mul h1 (hAB l j) (hA l j)
        ((Matrix.pow_apply_nonneg hA k i l).trans h1)

/-- An eigenvector of `A` is an eigenvector of every power of `A`, at the
eigenvalue raised to the same power. -/
theorem pow_mulVec_eq_of_mulVec_eq {A : Matrix n n ℝ} {v : n → ℝ} {r : ℝ}
    (h : ∀ i, (A *ᵥ v) i = r * v i) (k : ℕ) (i : n) :
    ((A ^ k) *ᵥ v) i = r ^ k * v i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
      have hstep : ((A ^ (k + 1)) *ᵥ v) i = ((A ^ k) *ᵥ (A *ᵥ v)) i := by
        rw [Matrix.mulVec_mulVec, ← pow_succ]
      have hAv : (A *ᵥ v) = fun j => r * v j := funext h
      rw [hstep, hAv, mulVec_const_mul, ih i]
      ring

/-- A nonnegative matrix with a strictly positive right eigenvector at `ρ` has
`Σ_S (M ^ k) R S ≤ C₀ ρ ^ k` with one constant `C₀` for all `k` and `R`. -/
theorem exists_sum_pow_apply_le_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {v : V → ℝ} {ρ : ℝ} (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ R, 0 < v R)
    (hvm : M *ᵥ v = ρ • v) : ∃ C₀, ∀ k R, ∑ S, (M ^ k) R S ≤ C₀ * ρ ^ k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun k R => isEmptyElim R⟩
  set m := Finset.univ.inf' Finset.univ_nonempty v
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun S _ => hv S
  refine ⟨(∑ T, v T) / m, fun k R => ?_⟩
  have hpv : (M ^ k *ᵥ v) R = ρ ^ k * v R :=
    Matrix.pow_mulVec_eq_of_mulVec_eq (fun i => by rw [hvm]; rfl) k R
  have hρk : 0 ≤ ρ ^ k := nonneg_of_mul_nonneg_left (hpv ▸ Finset.sum_nonneg fun S _ =>
    mul_nonneg (Matrix.pow_apply_nonneg hM k R S) (hv S).le) (hv R)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, Finset.sum_mul]
  calc ∑ S, (M ^ k) R S * m ≤ ∑ S, (M ^ k) R S * v S := Finset.sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ S))
          (Matrix.pow_apply_nonneg hM k R S)
    _ = ρ ^ k * v R := hpv
    _ ≤ (∑ T, v T) * ρ ^ k := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun T _ => (hv T).le)
          (Finset.mem_univ R)) hρk

/-- **One more power applied to a vector**: for a square matrix `M` and a vector `d`,
`(M^(k+1) d)_i = Σ_j M(i, j)·(M^k d)_j`. -/
theorem pow_succ_mulVec_apply_eq_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Semiring α]
    (M : Matrix n n α) (d : n → α) (k : ℕ) (i : n) :
    (M ^ (k + 1) *ᵥ d) i = ∑ j, M i j * (M ^ k *ᵥ d) j := by
  rw [pow_succ', ← mulVec_mulVec]; rfl

/-- **The powers on a supersolution increase.** For a matrix `A ≥ 0` and a vector `v ≤ A v`, the
vectors `A ^ n v` are monotone in `n`. -/
theorem monotone_pow_mulVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : V → ℝ} (hv : ∀ i, v i ≤ (A *ᵥ v) i) : Monotone fun n => A ^ n *ᵥ v :=
  monotone_nat_of_le_succ fun n i => by
    change (A ^ n *ᵥ v) i ≤ (A ^ (n + 1) *ᵥ v) i
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    exact Matrix.mulVec_mono (Matrix.pow_apply_nonneg hA n) hv i

/-- Entrywise summability of the powers passes to the transpose. -/
theorem summable_transpose_pow_entry {M : Matrix n n ℝ}
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (i j : n) :
    Summable fun k => ((Mᵀ) ^ k) i j :=
  (hsum j i).congr fun k => by rw [← Matrix.transpose_pow]; rfl

/-! ## The Neumann solver -/

/-- **The Neumann solve** of the affine system `y = d + M·y`: the coordinatewise
sum `Σ_k (M^k·d)`. Under entrywise summability of the
powers — it is the unique solution of the system (`Matrix.neumannSolve_eq`,
`Matrix.eq_neumannSolve`). Without summability the `tsum` may take the junk value `0`. -/
noncomputable def neumannSolve (M : Matrix n n ℝ) (d : n → ℝ) : n → ℝ :=
  fun i => ∑' k, ((M ^ k) *ᵥ d) i

/-- Entrywise summability of the powers gives summability of their action. -/
theorem summable_pow_mulVec_of_summable_apply {M : Matrix n n ℝ}
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (d : n → ℝ) (i : n) :
    Summable fun k => ((M ^ k) *ᵥ d) i := by
  have h : ∀ k, ((M ^ k) *ᵥ d) i = ∑ j, (M ^ k) i j * d j := fun k => by
    simp [Matrix.mulVec_apply_eq_sum]
  refine Summable.congr ?_ fun k => (h k).symm
  exact summable_sum fun j _ => (hsum i j).mul_right (d j)

/-- The Neumann solve of a nonnegative system is nonnegative. -/
theorem neumannSolve_nonneg {M : Matrix n n ℝ} {d : n → ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ j, 0 ≤ d j) (i : n) : 0 ≤ neumannSolve M d i :=
  tsum_nonneg fun k => mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hd i

/-- The Neumann solve of a transposed matrix at a one-hot source reads off, at the index `R`, the
series of the entries `(M^k) s R` of the matrix itself, `s` the index of the source. -/
theorem neumannSolve_transpose_single_apply (M : Matrix n n ℝ) (s R : n) :
    Matrix.neumannSolve Mᵀ (Pi.single s 1) R = ∑' k, (M ^ k) s R := by
  rw [Matrix.neumannSolve]
  refine tsum_congr fun k => ?_
  rw [← Matrix.transpose_pow]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- At a nonnegative matrix the Neumann solve of the transpose at a one-hot source is
nonnegative. -/
theorem neumannSolve_transpose_single_nonneg {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (s R : n) : 0 ≤ Matrix.neumannSolve Mᵀ (Pi.single s 1) R :=
  Matrix.neumannSolve_nonneg (fun i j => hM j i)
    (fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num) R

/-- **Solvability.** Under entrywise summability of the powers, the Neumann series solves the affine
system. -/
theorem neumannSolve_eq {M : Matrix n n ℝ} (hsum : ∀ i j, Summable fun k => (M ^ k) i j)
    (d : n → ℝ) : neumannSolve M d = d + M *ᵥ neumannSolve M d := by
  funext i
  have hsummable := summable_pow_mulVec_of_summable_apply hsum d i
  have h0 : neumannSolve M d i = ((M ^ 0) *ᵥ d) i + ∑' k, ((M ^ (k + 1)) *ᵥ d) i := by
    rw [neumannSolve]
    exact hsummable.tsum_eq_zero_add
  have hshift : ∀ k, ((M ^ (k + 1)) *ᵥ d) i = ∑ j, M i j * ((M ^ k) *ᵥ d) j := fun k =>
    Matrix.pow_succ_mulVec_apply_eq_sum M d k i
  have hswap : (∑' k, ((M ^ (k + 1)) *ᵥ d) i) = ∑ j, M i j * neumannSolve M d j := by
    rw [tsum_congr hshift, Summable.tsum_finsetSum
      (fun j _ => (summable_pow_mulVec_of_summable_apply hsum d j).mul_left (M i j))]
    exact Finset.sum_congr rfl fun j _ => by rw [tsum_mul_left]; rfl
  rw [h0, hswap, pow_zero, Matrix.one_mulVec]
  simp [Matrix.mulVec_apply_eq_sum]

/-- Unrolling the affine system `K` steps: `y = Σ_{k<K} M^k·d + M^K·y`. -/
theorem eq_sum_range_add_pow_mulVec {M : Matrix n n ℝ} {d y : n → ℝ}
    (hy : y = d + M *ᵥ y) (K : ℕ) (i : n) :
    y i = (∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i) + ((M ^ K) *ᵥ y) i := by
  induction K generalizing i with
  | zero => simp
  | succ K ih =>
      have hstep : ((M ^ K) *ᵥ y) i
          = ((M ^ K) *ᵥ d) i + ((M ^ (K + 1)) *ᵥ y) i := by
        conv_lhs => rw [hy]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ, Pi.add_apply]
      rw [Finset.sum_range_succ, ih i, hstep]
      ring

/-- Entrywise summability makes the powers act trivially in the limit. -/
theorem tendsto_pow_mulVec_zero_of_summable {M : Matrix n n ℝ}
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) (y : n → ℝ) (i : n) :
    Tendsto (fun K => ((M ^ K) *ᵥ y) i) atTop (𝓝 0) := by
  have h : ∀ K, ((M ^ K) *ᵥ y) i = ∑ j, (M ^ K) i j * y j := fun K => by
    simp [Matrix.mulVec_apply_eq_sum]
  have hlim : Tendsto (fun K => ∑ j, (M ^ K) i j * y j) atTop (𝓝 (∑ j, (0 : ℝ) * y j)) :=
    tendsto_finsetSum _ fun j _ => ((hsum i j).tendsto_atTop_zero).mul_const (y j)
  simpa [h] using hlim

/-- **Uniqueness.** Under entrywise summability of the powers every solution of
`y = d + M·y` is the Neumann series, so "the" solution is well defined and no
sign condition is needed to determine it. -/
theorem eq_neumannSolve {M : Matrix n n ℝ} {d : n → ℝ}
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) {y : n → ℝ}
    (hy : y = d + M *ᵥ y) : y = neumannSolve M d := by
  funext i
  have hpartial : Tendsto (fun K => ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i) atTop
      (𝓝 (neumannSolve M d i)) :=
    (summable_pow_mulVec_of_summable_apply hsum d i).hasSum.tendsto_sum_nat
  have hrem : ∀ K, ∑ k ∈ Finset.range K, ((M ^ k) *ᵥ d) i = y i - ((M ^ K) *ᵥ y) i := by
    intro K
    have h := eq_sum_range_add_pow_mulVec hy K i
    linarith
  have hlim : Tendsto (fun K => y i - ((M ^ K) *ᵥ y) i) atTop (𝓝 (y i)) := by
    have := (tendsto_const_nhds (x := y i) (f := atTop (α := ℕ))).sub
      (tendsto_pow_mulVec_zero_of_summable hsum y i)
    simpa using this
  exact (tendsto_nhds_unique (hpartial.congr fun K => hrem K) hlim).symm

/-- **Affine uniqueness from vanishing powers.** If every entry of `M ^ k`
tends to `0`, the affine system `v = c + M·v` has at most one solution. This is
the uniqueness statement that does not go through invertibility of `1 - M`, and
it is weaker in hypothesis than `Matrix.eq_neumannSolve`, which asks for
summability rather than only for vanishing. -/
theorem affine_solution_unique {M : Matrix n n ℝ}
    (hM : ∀ i j, Tendsto (fun k => (M ^ k) i j) atTop (𝓝 0))
    {c v₁ v₂ : n → ℝ} (h₁ : v₁ = c + M *ᵥ v₁) (h₂ : v₂ = c + M *ᵥ v₂) :
    v₁ = v₂ := by
  have hstep : v₁ - v₂ = M *ᵥ (v₁ - v₂) := by
    rw [Matrix.mulVec_sub]
    conv_lhs => rw [h₁, h₂]
    abel
  have hpow : ∀ k, v₁ - v₂ = (M ^ k) *ᵥ (v₁ - v₂) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc v₁ - v₂ = M *ᵥ (v₁ - v₂) := hstep
          _ = M *ᵥ ((M ^ k) *ᵥ (v₁ - v₂)) := by conv_lhs => rw [ih]
          _ = (M ^ (k + 1)) *ᵥ (v₁ - v₂) := by
              rw [Matrix.mulVec_mulVec, ← pow_succ']
  funext R
  have hzero : Tendsto (fun k => ((M ^ k) *ᵥ (v₁ - v₂)) R)
      atTop (𝓝 0) := by
    have hsum : ∀ k, ((M ^ k) *ᵥ (v₁ - v₂)) R
        = ∑ T, (M ^ k) R T * (v₁ - v₂) T := fun k => by
      rw [Matrix.mulVec_apply_eq_sum]
    simp only [hsum]
    have h := tendsto_finsetSum Finset.univ
      (fun T _ => (hM R T).mul_const ((v₁ - v₂) T))
    simpa using h
  have hconst : Tendsto (fun _ : ℕ => (v₁ - v₂) R)
      atTop (𝓝 ((v₁ - v₂) R)) := tendsto_const_nhds
  have heq : (fun _ : ℕ => (v₁ - v₂) R)
      = fun k => ((M ^ k) *ᵥ (v₁ - v₂)) R := by
    funext k
    exact congrFun (hpow k) R
  rw [heq] at hconst
  have := tendsto_nhds_unique hconst hzero
  have hsub : v₁ R - v₂ R = 0 := by simpa using this
  linarith

/-! ### Where a Neumann sum is positive -/

section Positivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Where a Neumann sum is positive.** For a nonnegative matrix `M` with summable powers and a
nonnegative source `d`, `Σ_k (M^k·d)(R) > 0` iff some index `S` reachable from `R` along positive
entries of `M` (in zero or more steps) has `d(S) > 0`. -/
theorem neumannSolve_pos_iff_exists_reflTransGen {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hsum : ∀ i j, Summable fun k => (M ^ k) i j) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) (R : V) :
    0 < M.neumannSolve d R ↔
      ∃ S, Relation.ReflTransGen (fun a b => 0 < M a b) R S ∧ 0 < d S := by
  have hN : ∀ i, 0 ≤ M.neumannSolve d i := Matrix.neumannSolve_nonneg hM hd
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : ∀ k a, Relation.ReflTransGen (fun a b => 0 < M a b) R a →
        ((M ^ k) *ᵥ d) a = 0 := by
      intro k
      induction k with
      | zero =>
        intro a ha
        rw [pow_zero, Matrix.one_mulVec]
        exact le_antisymm (hno a ha) (hd a)
      | succ k ih =>
        intro a ha
        rw [pow_succ_mulVec_apply_eq_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rcases (hM a b).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · rw [ih b (ha.tail h), mul_zero]
    have h0 : M.neumannSolve d R = 0 :=
      (tsum_congr fun k => hzero k R Relation.ReflTransGen.refl).trans tsum_zero
    exact (lt_irrefl (0 : ℝ)) (h0 ▸ hpos)
  · rintro ⟨S, hRS, hS⟩
    have hfix := Matrix.neumannSolve_eq hsum d
    have hMN : ∀ i, 0 ≤ (M *ᵥ M.neumannSolve d) i := fun i =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hN j)
    induction hRS using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [hfix, Pi.add_apply]
      exact add_pos_of_pos_of_nonneg hS (hMN S)
    | @head a b hab _ ih =>
      rw [hfix, Pi.add_apply]
      refine add_pos_of_nonneg_of_pos (hd a) ?_
      calc (0 : ℝ) < M a b * M.neumannSolve d b := mul_pos hab ih
        _ ≤ ∑ c, M a c * M.neumannSolve d c :=
          Finset.single_le_sum (f := fun c => M a c * M.neumannSolve d c)
            (fun c _ => mul_nonneg (hM a c) (hN c)) (Finset.mem_univ b)

end Positivity


/-- Splitting a power of the matrix against a vector. -/
lemma mulVec_pow_add {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (b : V → ℝ)
    (m n : ℕ) (i : V) :
    (A ^ (m + n) *ᵥ b) i = ∑ j, (A ^ m) i j * (A ^ n *ᵥ b) j := by
  rw [pow_add, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- **Summability passes down to a dominated nonnegative matrix**: if `0 ≤ A ≤ B` entrywise and
the powers of `B` are entrywise summable, so are the powers of `A`. -/
theorem summable_pow_of_le {V : Type*} [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) (hAB : ∀ (i j : V), A i j ≤ B i j)
    (hB : ∀ (i j : V), Summable fun k ↦ (B ^ k) i j) (i j : V) : Summable fun k ↦ (A ^ k) i j :=
  Summable.of_nonneg_of_le (fun k => Matrix.pow_apply_nonneg hA k i j)
    (fun k => Matrix.pow_apply_le_of_entrywise_le hA hAB k i j) (hB i j)

end Matrix

/-! ### The one-hot source of a Neumann solve -/

namespace Pi

/-- The one-hot vector `Pi.single s 1` is the indicator of the index `s`. -/
theorem single_one_eq_ite {V : Type*} [DecidableEq V] (s : V) :
    (Pi.single s 1 : V → ℝ) = fun T => if s = T then (1 : ℝ) else 0 := by
  funext T
  rw [Pi.single_apply]
  by_cases h : T = s
  · simp [h]
  · simp [h, Ne.symm h]

end Pi
