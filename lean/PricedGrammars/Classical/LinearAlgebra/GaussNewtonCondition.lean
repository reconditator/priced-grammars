/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm

/-!
# Gains, Rayleigh quotients of a Gram matrix, and the condition number of a `2×2`

The squared condition number `κ(J)²` of a real matrix `J` is read off its set of squared
gains `‖Jv‖²/‖v‖²`. The Rayleigh quotients of the Gram matrix `JᵀJ` are exactly those squared
gains, which is the linear-algebra core of reading the conditioning of a Gauss–Newton Hessian
`JᵀJ` off its Jacobian `J`. The file also gives closed forms for `2×2` condition numbers,
Frobenius-norm bounds for matrices with a left inverse, and a bound on the solution of a damped
normal equation.

## Main definitions

* `gainSet`, `rayleighSet` — the squared gains `‖Jv‖²/‖v‖²` of a matrix and the
  Rayleigh quotients `vᵀHv/vᵀv` of a square one, over nonzero `v`, as sets of
  reals.
* `condSq` — the squared condition number, `sSup / sInf` of the gain set.
* `lamMax`, `lamMin` — the two roots of `λ² − (P+S)λ + (PS − Q²)`.

## Main results

**The Rayleigh quotients of `JᵀJ` are the squared gains of `J`.**

    rayleighSet (JᵀJ) = gainSet J                       (`rayleighSet_gram`)

as sets of real numbers, with no hypothesis — `J` may be rectangular.

**`2×2` closed forms.** `TwoByTwo.isGreatest_rayleighSet` and
`TwoByTwo.isLeast_rayleighSet`: the extreme Rayleigh quotients of a symmetric
`2×2` `!![P, Q; Q, S]` are attained and equal

    λ± = ((P + S) ± √((P − S)² + 4Q²))/2;

`TwoByTwo.condSq_eq_lamMax_div_lamMin` reads off `condSq A` for an arbitrary
real `2×2` `A` through `AᵀA`; `TwoByTwo.condSq_symm` gives
`(u + v)²/(u − v)²` for `!![u, v; v, u]` with `u·v ≥ 0`, and
`TwoByTwo.condSq_symm_mul` its scale invariance (`b ≠ 0`).

**Bounds with a left inverse `Z·J = 1`.** `condSq_le_sumSq_mul_sumSq`
(`condSq J ≤ (Σ J²)(Σ Z²)`), `inv_sumSq_le_sInf_gainSet`, `div_le_condSq`,
`div_le_condSq_single` (a ratio of two squared gains, or of two squared column
lengths, is at most `condSq`), and `condSq_mul_diagonal_bounds` (for
`0 < c ≤ |d i| ≤ C`, a diagonal factor moves `condSq` by at most `(C/c)²`
either way).

**The size of a damped normal solve.** `Matrix.norm_normalSolve_le_of_coercive`: a solution of
`(JᵀJ + μ·1 + G) y = μ·x − Jᵀρ` with `μ ≥ 0`, coercivity `lam` and `‖Jy‖² ≤ L‖y‖²` has
`lam·‖y‖ ≤ μ·‖x‖ + √L·‖ρ‖`.

## Modeling decisions

* The condition number is defined from the gain set as
  `sSup / sInf`, not through eigenvalues or singular values; for a symmetric
  matrix the extremes of the Rayleigh set are classically its extreme
  eigenvalues, and those of the gain set the squared extreme singular values,
  but that identification is not proved or used here.
* Junk values: on an empty column type the gain set is empty and `condSq` is
  `0` (`condSq_eq_zero_of_isEmpty`); when the least gain is `0`, `condSq` is
  `x / 0 = 0` in Lean rather than `∞`. The left-inverse hypothesis is what
  keeps the least gain positive (`inv_sumSq_le_sInf_gainSet`).

## Scope

* No Hessian of a moment-matching objective is formed here: the passage from such a
  Hessian to the Gram matrix `JᵀJ` (at a fit point, where the moment residual vanishes)
  is not stated in this module.
* The file is linear algebra on real matrices, and the `2×2` statements apply to any matrix of the
  shape each names.
* `TwoByTwo.condSq_symm` needs `u·v ≥ 0`; at `u = v` its right side is the junk
  value of a division by zero.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, ch. 4
  (Rayleigh quotients).
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013.

## Tags

condition number, Gauss–Newton, Rayleigh quotient, Gram matrix, stiffness
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix.GaussNewton

/-! ### Gains and Rayleigh quotients -/

variable {ι p : Type*} [Fintype ι] [Fintype p]

/-- **The gain set of a (possibly rectangular) matrix** — the squared gains
`‖Jv‖²/‖v‖²` at nonzero `v`. Classically its supremum is `σ_max(J)²` and its
infimum `σ_min(J)²`; that identification is not proved here. -/
def gainSet (J : Matrix ι p ℝ) : Set ℝ :=
  {t | ∃ v : p → ℝ, v ≠ 0 ∧ t = ((J *ᵥ v) ⬝ᵥ (J *ᵥ v)) / (v ⬝ᵥ v)}

/-- **The Rayleigh set of a square matrix** — the quotients `vᵀHv/vᵀv` at
nonzero `v`. Classically, for a symmetric `H` its extremes are the extreme
eigenvalues; that identification is not proved here. -/
def rayleighSet (H : Matrix p p ℝ) : Set ℝ :=
  {t | ∃ v : p → ℝ, v ≠ 0 ∧ t = (v ⬝ᵥ (H *ᵥ v)) / (v ⬝ᵥ v)}

/-- A real vector's self dot product is nonnegative. -/
theorem dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Positivity of the squared length at a nonzero vector. -/
theorem dotProduct_self_pos {n : Type*} [Fintype n] {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rcases (dotProduct_self_nonneg v).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv

/-- **The Gram form**: `vᵀ(JᵀJ)v = ‖Jv‖²`. -/
theorem dotProduct_gram (J : Matrix ι p ℝ) (v : p → ℝ) :
    v ⬝ᵥ ((Jᵀ * J) *ᵥ v) = (J *ᵥ v) ⬝ᵥ (J *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Jᵀ (J *ᵥ v), Matrix.vecMul_transpose]

/-- **The Rayleigh quotients of the Gram matrix are the squared gains.** An
equality of sets, with no hypothesis: `J` may be rectangular. -/
theorem rayleighSet_gram (J : Matrix ι p ℝ) : rayleighSet (Jᵀ * J) = gainSet J := by
  ext t
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by rw [dotProduct_gram]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by rw [dotProduct_gram]⟩

/-- Squared gains are nonnegative. -/
theorem nonneg_of_mem_gainSet {J : Matrix ι p ℝ} {t : ℝ} (ht : t ∈ gainSet J) : 0 ≤ t := by
  obtain ⟨v, hv, rfl⟩ := ht
  exact div_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)

/-- The gain set is nonempty as soon as there is a nonzero direction. -/
theorem gainSet_nonempty [Nonempty p] (J : Matrix ι p ℝ) : (gainSet J).Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty p›
  refine ⟨_, Pi.single a (1 : ℝ), ?_, rfl⟩
  intro h
  have := congrFun h a
  simp at this

/-! ### The condition numbers -/

/-- `κ(J)²`, read off the gain set. JUNK VALUE: `0` when the least gain is `0` (some nonzero `v`
with `Jv = 0`, where the condition number is infinite), and on an empty column type. -/
noncomputable def condSq (J : Matrix ι p ℝ) : ℝ := sSup (gainSet J) / sInf (gainSet J)

variable {J : Matrix ι p ℝ} {rhoE : ι → ℝ} {d2W : ι → Matrix p p ℝ}

/-! ### The `2×2` spectral engine -/

section TwoByTwo

/-- The larger root of `λ² − (P+S)λ + (PS − Q²)`. -/
noncomputable def lamMax (P Q S : ℝ) : ℝ := ((P + S) + Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2)) / 2

/-- The smaller root of `λ² − (P+S)λ + (PS − Q²)`. -/
noncomputable def lamMin (P Q S : ℝ) : ℝ := ((P + S) - Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2)) / 2

/-- Squaring the discriminant's square root: it is nonnegative. -/
private theorem sqrt_disc_sq (P Q S : ℝ) :
    Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) ^ 2 = (P - S) ^ 2 + 4 * Q ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The discriminant's square root is nonnegative. -/
private theorem sqrt_disc_nonneg (P Q S : ℝ) : 0 ≤ Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) :=
  Real.sqrt_nonneg _

/-- The discriminant dominates the diagonal gap `|P − S|`. -/
private theorem abs_sub_le_sqrt_disc (P Q S : ℝ) :
    |P - S| ≤ Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Q])

/-- The Rayleigh quotient of a symmetric `2×2` at `v = (x, y)`, written out. -/
theorem TwoByTwo.rayleigh_apply (P Q S x y : ℝ) :
    (![x, y] ⬝ᵥ ((!![P, Q; Q, S] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![x, y]))
      = P * x ^ 2 + 2 * Q * (x * y) + S * y ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The self dot product of a plane vector is the sum of the squares. -/
theorem TwoByTwo.dotProduct_self_eq_add_sq (x y : ℝ) :
    (![x, y] : Fin 2 → ℝ) ⬝ᵥ ![x, y] = x ^ 2 + y ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- A plane vector with one nonzero coordinate is nonzero. -/
theorem TwoByTwo.vec_ne_zero {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : (![x, y] : Fin 2 → ℝ) ≠ 0 := by
  rcases h with h | h
  · intro hc; exact h (by simpa using congrFun hc 0)
  · intro hc; exact h (by simpa using congrFun hc 1)

/-- **The largest Rayleigh quotient of a symmetric `2×2`, attained.** -/
theorem TwoByTwo.isGreatest_rayleighSet (P Q S : ℝ) :
    IsGreatest (rayleighSet (!![P, Q; Q, S] : Matrix (Fin 2) (Fin 2) ℝ)) (lamMax P Q S) := by
  set L : ℝ := lamMax P Q S with hL
  set d : ℝ := Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) with hd
  have hd2 : d ^ 2 = (P - S) ^ 2 + 4 * Q ^ 2 := sqrt_disc_sq P Q S
  have hd0 : 0 ≤ d := sqrt_disc_nonneg P Q S
  have hLd : L = ((P + S) + d) / 2 := by rw [hL, lamMax, ← hd]
  have h1 : 0 ≤ L - P := by
    rw [hLd]; nlinarith [abs_sub_le_sqrt_disc P Q S, le_abs_self (P - S), neg_abs_le (P - S)]
  have h2 : 0 ≤ L - S := by
    rw [hLd]; nlinarith [abs_sub_le_sqrt_disc P Q S, le_abs_self (P - S), neg_abs_le (P - S)]
  have hprod : (L - P) * (L - S) = Q ^ 2 := by rw [hLd]; nlinarith [hd2]
  constructor
  · rcases eq_or_lt_of_le h1 with hcase | hcase
    · have hQ0 : Q = 0 := by nlinarith [hprod, sq_nonneg Q]
      refine ⟨![1, 0], TwoByTwo.vec_ne_zero (Or.inl one_ne_zero), ?_⟩
      rw [TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq, hQ0]
      norm_num
      linarith
    · refine ⟨![Q, L - P], TwoByTwo.vec_ne_zero (Or.inr (by intro h; nlinarith)), ?_⟩
      have hden : Q ^ 2 + (L - P) ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
      rw [TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq, eq_div_iff hden]
      linear_combination (L - P) * hprod
  · rintro t ⟨v, hv, rfl⟩
    have hvsq : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
    rw [div_le_iff₀ hvsq]
    have hx : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hx, TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq]
    set x := v 0
    set y := v 1
    rcases eq_or_lt_of_le h1 with hcase | hcase
    · have hQ0 : Q = 0 := by nlinarith [hprod, sq_nonneg Q]
      rw [hQ0]; nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg ((L - P) * x - Q * y), hcase, hprod]

/-- **The smallest Rayleigh quotient of a symmetric `2×2`, attained.** -/
theorem TwoByTwo.isLeast_rayleighSet (P Q S : ℝ) :
    IsLeast (rayleighSet (!![P, Q; Q, S] : Matrix (Fin 2) (Fin 2) ℝ)) (lamMin P Q S) := by
  set L : ℝ := lamMin P Q S with hL
  set d : ℝ := Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) with hd
  have hd2 : d ^ 2 = (P - S) ^ 2 + 4 * Q ^ 2 := sqrt_disc_sq P Q S
  have hd0 : 0 ≤ d := sqrt_disc_nonneg P Q S
  have hLd : L = ((P + S) - d) / 2 := by rw [hL, lamMin, ← hd]
  have h1 : 0 ≤ P - L := by
    rw [hLd]; nlinarith [abs_sub_le_sqrt_disc P Q S, le_abs_self (P - S), neg_abs_le (P - S)]
  have h2 : 0 ≤ S - L := by
    rw [hLd]; nlinarith [abs_sub_le_sqrt_disc P Q S, le_abs_self (P - S), neg_abs_le (P - S)]
  have hprod : (P - L) * (S - L) = Q ^ 2 := by rw [hLd]; nlinarith [hd2]
  constructor
  · rcases eq_or_lt_of_le h1 with hcase | hcase
    · have hQ0 : Q = 0 := by nlinarith [hprod, sq_nonneg Q]
      refine ⟨![1, 0], TwoByTwo.vec_ne_zero (Or.inl one_ne_zero), ?_⟩
      rw [TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq, hQ0]
      norm_num
      linarith
    · refine ⟨![Q, L - P], TwoByTwo.vec_ne_zero (Or.inr (by intro h; nlinarith)), ?_⟩
      have hden : Q ^ 2 + (L - P) ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
      rw [TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq, eq_div_iff hden]
      linear_combination (L - P) * hprod
  · rintro t ⟨v, hv, rfl⟩
    have hvsq : 0 < v ⬝ᵥ v := dotProduct_self_pos hv
    rw [le_div_iff₀ hvsq]
    have hx : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hx, TwoByTwo.rayleigh_apply, TwoByTwo.dotProduct_self_eq_add_sq]
    set x := v 0
    set y := v 1
    rcases eq_or_lt_of_le h1 with hcase | hcase
    · have hQ0 : Q = 0 := by nlinarith [hprod, sq_nonneg Q]
      rw [hQ0]; nlinarith [sq_nonneg x, sq_nonneg y]
    · nlinarith [sq_nonneg ((P - L) * x + Q * y), hcase, hprod]

/-- **The Gram matrix of a real `2×2`, entrywise.** -/
theorem TwoByTwo.transpose_mul_self (a b c e : ℝ) :
    ((!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![a, b; c, e])
      = !![a ^ 2 + c ^ 2, a * b + c * e; a * b + c * e, b ^ 2 + e ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **`κ(A)²` for an arbitrary real `2×2`**, in closed form: the ratio of the
two roots of the characteristic polynomial of `AᵀA`. -/
theorem TwoByTwo.condSq_eq_lamMax_div_lamMin (a b c e : ℝ) :
    condSq (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ)
      = lamMax (a ^ 2 + c ^ 2) (a * b + c * e) (b ^ 2 + e ^ 2)
        / lamMin (a ^ 2 + c ^ 2) (a * b + c * e) (b ^ 2 + e ^ 2) := by
  have hset := rayleighSet_gram (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ)
  rw [TwoByTwo.transpose_mul_self] at hset
  rw [condSq, ← hset,
    (TwoByTwo.isGreatest_rayleighSet _ _ _).csSup_eq, (TwoByTwo.isLeast_rayleighSet _ _ _).csInf_eq]

/-- **`κ(A)²` for a symmetric `2×2` of the shape `!![u, v; v, u]`**, with
`uv ≥ 0`: the ratio `(u + v)²/(u − v)²`. -/
theorem TwoByTwo.condSq_symm {u v : ℝ} (huv : 0 ≤ u * v) :
    condSq (!![u, v; v, u] : Matrix (Fin 2) (Fin 2) ℝ) = (u + v) ^ 2 / (u - v) ^ 2 := by
  have hQ : (0:ℝ) ≤ u * v + v * u := by linarith
  have hdisc : ((u ^ 2 + v ^ 2) - (v ^ 2 + u ^ 2)) ^ 2 + 4 * (u * v + v * u) ^ 2
      = (2 * (u * v + v * u)) ^ 2 := by ring
  have hsqrt : Real.sqrt (((u ^ 2 + v ^ 2) - (v ^ 2 + u ^ 2)) ^ 2 + 4 * (u * v + v * u) ^ 2)
      = 2 * (u * v + v * u) := by
    rw [hdisc, Real.sqrt_sq (by linarith)]
  rw [TwoByTwo.condSq_eq_lamMax_div_lamMin, lamMax, lamMin, hsqrt]
  have h1 : ((u ^ 2 + v ^ 2) + (v ^ 2 + u ^ 2) + 2 * (u * v + v * u)) / 2 = (u + v) ^ 2 := by
    ring
  have h2 : ((u ^ 2 + v ^ 2) + (v ^ 2 + u ^ 2) - 2 * (u * v + v * u)) / 2 = (u - v) ^ 2 := by
    ring
  rw [h1, h2]

/-- **Condition numbers are scale invariant**, in the symmetric `2×2` shape. Here the matrix is
`!![u, v; v, u]` with `u·v ≥ 0`, and the factor `b` is not zero. -/
theorem TwoByTwo.condSq_symm_mul {u v b : ℝ} (huv : 0 ≤ u * v) (hb : b ≠ 0) :
    condSq (!![u * b, v * b; v * b, u * b] : Matrix (Fin 2) (Fin 2) ℝ)
      = condSq (!![u, v; v, u] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hb2 : (0:ℝ) ≤ b ^ 2 := sq_nonneg b
  rw [TwoByTwo.condSq_symm (by nlinarith : (0:ℝ) ≤ (u * b) * (v * b)), TwoByTwo.condSq_symm huv]
  have h1 : u * b + v * b = (u + v) * b := by ring
  have h2 : u * b - v * b = (u - v) * b := by ring
  rw [h1, h2, mul_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 2 hb)]

/-- **The squared gain is at most the sum of the squared entries**:
`‖Jv‖² ≤ (Σ_{ij} J_{ij}²)·‖v‖²` (Cauchy–Schwarz row by row). -/
theorem mulVec_dotProduct_self_le_sumSq {ι : Type*} {p : Type*} [Fintype ι] [Fintype p]
    (J : Matrix ι p ℝ) (v : p → ℝ) :
    J.mulVec v ⬝ᵥ J.mulVec v ≤ (∑ i, ∑ j, J i j ^ (2 : ℕ)) * v ⬝ᵥ v :=
    by
  simp only [dotProduct, Matrix.mulVec]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (J i) v
  simpa [sq] using h

/-- Every squared gain is at most the sum of the squared entries. -/
theorem le_sumSq_of_mem_gainSet {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] {J : Matrix ι p ℝ}
    {t : ℝ} (ht : t ∈ Matrix.GaussNewton.gainSet J) : t ≤ ∑ i, ∑ j, J i j
    ^ (2 : ℕ) := by
  obtain ⟨v, hv, rfl⟩ := ht
  rw [div_le_iff₀ (dotProduct_self_pos hv)]
  exact mulVec_dotProduct_self_le_sumSq J v

/-- The gain set is bounded above. -/
theorem bddAbove_gainSet {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] (J : Matrix ι p ℝ) :
    BddAbove (Matrix.GaussNewton.gainSet J) :=
  ⟨_, fun _ ht => le_sumSq_of_mem_gainSet ht⟩

/-- The gain set is bounded below (by `0`). -/
theorem bddBelow_gainSet {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] (J : Matrix ι p ℝ) :
    BddBelow (Matrix.GaussNewton.gainSet J) :=
  ⟨0, fun _ ht => nonneg_of_mem_gainSet ht⟩

/-- **A left inverse bounds the gains from below**: if `Z·J = 1`, every squared gain `t` of `J`
satisfies `1 ≤ (Σ_{ij} Z_{ij}²)·t`. -/
theorem one_le_sumSq_mul_of_mem_gainSet {ι : Type*} {p : Type*} [Fintype ι] [Fintype p]
    [DecidableEq p] {J : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * J = (1 : Matrix p p ℝ)) {t : ℝ}
    (ht : t ∈ Matrix.GaussNewton.gainSet J) : (1 : ℝ) ≤ (∑ i, ∑ j, Z i j ^
    (2 : ℕ)) * t := by
  obtain ⟨v, hv, rfl⟩ := ht
  have hvv := dotProduct_self_pos hv
  have h := mulVec_dotProduct_self_le_sumSq Z (J *ᵥ v)
  rw [Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec] at h
  rw [mul_div_assoc', le_div_iff₀ hvv, one_mul]
  exact h

/-- The gain set of a matrix on an empty column type is empty. -/
theorem gainSet_eq_empty {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [IsEmpty p]
    (J : Matrix ι p ℝ) : Matrix.GaussNewton.gainSet J = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, hv, -⟩
  exact hv (Subsingleton.elim _ _)

/-- On an empty column type the squared condition number is `0` (junk value). -/
theorem condSq_eq_zero_of_isEmpty {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [IsEmpty p]
    (J : Matrix ι p ℝ) : Matrix.GaussNewton.condSq J = (0 : ℝ) := by
  rw [condSq, gainSet_eq_empty, Real.sSup_empty, zero_div]

/-- **A left inverse keeps the least gain away from zero**: with `Z·J = 1` on a nonempty column
type, `0 < (Σ Z²)⁻¹ ≤ inf gains`. -/
theorem inv_sumSq_le_sInf_gainSet {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    [Nonempty p] {J : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * J = (1 : Matrix p p ℝ)) : (0 : ℝ) <
    ∑ i, ∑ j, Z i j ^ (2 : ℕ) ∧ (∑ i, ∑ j, Z i j ^ (2 : ℕ))⁻¹ ≤ InfSet.sInf
    (Matrix.GaussNewton.gainSet J) := by
  obtain ⟨t, ht⟩ := gainSet_nonempty J
  have h1 := one_le_sumSq_mul_of_mem_gainSet hZ ht
  have hF : 0 < ∑ i, ∑ j, Z i j ^ 2 := by
    have ht0 := nonneg_of_mem_gainSet ht
    have hF0 : 0 ≤ ∑ i, ∑ j, Z i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    rcases hF0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h1; linarith
  refine ⟨hF, le_csInf (gainSet_nonempty J) fun s hs => ?_⟩
  rw [inv_le_iff_one_le_mul₀' hF]
  exact one_le_sumSq_mul_of_mem_gainSet hZ hs

/-- **The squared condition number is at most the product of the two squared Frobenius norms**:
`κ(J)² ≤ (Σ J²)·(Σ Z²)` whenever `Z·J = 1`. -/
theorem condSq_le_sumSq_mul_sumSq {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    {J : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * J = (1 : Matrix p p ℝ)) :
    Matrix.GaussNewton.condSq J ≤ (∑ i, ∑ j, J i j ^ (2 : ℕ)) * ∑ i, ∑ j,
    Z i j ^ (2 : ℕ) := by
  have hJ0 : 0 ≤ ∑ i, ∑ j, J i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hZ0 : 0 ≤ ∑ i, ∑ j, Z i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases isEmpty_or_nonempty p with hp | hp
  · rw [condSq_eq_zero_of_isEmpty]; positivity
  obtain ⟨hF, hI⟩ := inv_sumSq_le_sInf_gainSet hZ
  have hS : sSup (gainSet J) ≤ ∑ i, ∑ j, J i j ^ 2 :=
    csSup_le (gainSet_nonempty J) fun _ ht => le_sumSq_of_mem_gainSet ht
  rw [condSq, div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hF) hI)]
  calc sSup (gainSet J) ≤ ∑ i, ∑ j, J i j ^ 2 := hS
    _ = (∑ i, ∑ j, J i j ^ 2) * (∑ i, ∑ j, Z i j ^ 2) * (∑ i, ∑ j, Z i j ^ 2)⁻¹ := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hI (mul_nonneg hJ0 hZ0)

/-- **A ratio of two squared gains is at most the squared condition number**, for a matrix with a
left inverse. -/
theorem div_le_condSq {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    {J : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * J = (1 : Matrix p p ℝ)) {u w : p → ℝ}
    (hu : u ≠ (0 : p → ℝ)) (hw : w ≠ (0 : p → ℝ)) : J.mulVec u ⬝ᵥ J.mulVec u / u ⬝ᵥ u / (J.mulVec w
    ⬝ᵥ J.mulVec w / w ⬝ᵥ w) ≤ Matrix.GaussNewton.condSq J := by
  have hp : Nonempty p := ⟨Classical.choose (Function.ne_iff.mp hu)⟩
  have humem : ((J *ᵥ u) ⬝ᵥ (J *ᵥ u)) / (u ⬝ᵥ u) ∈ gainSet J := ⟨u, hu, rfl⟩
  have hwmem : ((J *ᵥ w) ⬝ᵥ (J *ᵥ w)) / (w ⬝ᵥ w) ∈ gainSet J := ⟨w, hw, rfl⟩
  obtain ⟨hF, hI⟩ := inv_sumSq_le_sInf_gainSet hZ
  have hIpos : 0 < sInf (gainSet J) := lt_of_lt_of_le (inv_pos.mpr hF) hI
  exact div_le_div₀ (Real.sSup_nonneg fun _ ht => nonneg_of_mem_gainSet ht)
    (le_csSup (bddAbove_gainSet J) humem) hIpos (csInf_le (bddBelow_gainSet J) hwmem)

/-- The squared gain of `X·diag(d)` at `u` is the squared gain of `X` at `d ⊙ u` times
`‖d ⊙ u‖²/‖u‖²`, where `d ⊙ u` is not zero. -/
theorem gain_mul_diagonal {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    (X : Matrix ι p ℝ) (d u : p → ℝ) (hw : ((fun i ↦ d i * u i) ⬝ᵥ fun i ↦ d i * u i) ≠ (0 : ℝ)) :
    (X * Matrix.diagonal d).mulVec u ⬝ᵥ (X * Matrix.diagonal d).mulVec u / u ⬝ᵥ u =
    (((X.mulVec fun i ↦ d i * u i) ⬝ᵥ X.mulVec fun i ↦ d i * u i) /
      (fun i ↦ d i * u i) ⬝ᵥ fun i ↦ d i * u i) *
    (((fun i ↦ d i * u i) ⬝ᵥ fun i ↦ d i * u i) / u ⬝ᵥ u) := by
  have hD : diagonal d *ᵥ u = fun i => d i * u i := funext (Matrix.mulVec_diagonal d u)
  rw [← Matrix.mulVec_mulVec, hD]
  field_simp

/-- The squared length of `d ⊙ u` lies between `c²‖u‖²` and `C²‖u‖²` when `0 ≤ c ≤ |d i| ≤ C`. -/
theorem dotProduct_mul_self_mem {p : Type*} [Fintype p] {d : p → ℝ} {c C : ℝ} (hc : (0 : ℝ) ≤ c)
    (hd : ∀ (i : p), c ≤ |d i| ∧ |d i| ≤ C) (u : p → ℝ) : (c ^ (2 : ℕ) * u ⬝ᵥ u ≤ (fun i ↦ d i * u
    i) ⬝ᵥ fun i ↦ d i * u i) ∧ ((fun i ↦ d i * u i) ⬝ᵥ fun i ↦ d i * u i) ≤ C ^ (2 : ℕ) * u ⬝ᵥ u :=
    by
  simp only [dotProduct, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h1 : c ^ 2 ≤ d i ^ 2 := by
      rw [← sq_abs (d i)]; exact pow_le_pow_left₀ hc (hd i).1 2
    nlinarith [mul_self_nonneg (u i)]
  · refine Finset.sum_le_sum fun i _ => ?_
    have h1 : d i ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs (d i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i).2 2
    nlinarith [mul_self_nonneg (u i)]

/-- **A diagonal factor moves the squared condition number by at most its squared spread**: if
`Z·X = 1` and `c ≤ |d i| ≤ C` with `c > 0`, then `κ(X)²·(c/C)² ≤ κ(X·diag d)² ≤ κ(X)²·(C/c)²`. -/
theorem condSq_mul_diagonal_bounds {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    {X : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * X = (1 : Matrix p p ℝ)) {d : p → ℝ} {c C : ℝ}
    (hc : (0 : ℝ) < c) (hd : ∀ (i : p), c ≤ |d i| ∧ |d i| ≤ C) :
    Matrix.GaussNewton.condSq (X * Matrix.diagonal d) ≤
    Matrix.GaussNewton.condSq X * (C / c) ^ (2 : ℕ) ∧
    Matrix.GaussNewton.condSq X * (c / C) ^ (2 : ℕ) ≤
    Matrix.GaussNewton.condSq (X * Matrix.diagonal d) := by
  rcases isEmpty_or_nonempty p with hp | hp
  · simp [condSq_eq_zero_of_isEmpty]
  have hd0 : ∀ i, d i ≠ 0 := fun i => abs_pos.mp (lt_of_lt_of_le hc (hd i).1)
  have hcC : c ≤ C := le_trans (hd (Classical.arbitrary p)).1 (hd (Classical.arbitrary p)).2
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  obtain ⟨hF, hI⟩ := inv_sumSq_le_sInf_gainSet hZ
  set S := sSup (gainSet X)
  set I := sInf (gainSet X)
  set S' := sSup (gainSet (X * diagonal d))
  set I' := sInf (gainSet (X * diagonal d))
  have hIpos : 0 < I := lt_of_lt_of_le (inv_pos.mpr hF) hI
  -- every gain of `X·diag d` is a gain of `X` times a factor in `[c², C²]`
  have key : ∀ u : p → ℝ, u ≠ 0 → ∃ s ∈ gainSet X,
      c ^ 2 * s ≤ ((X * diagonal d) *ᵥ u) ⬝ᵥ ((X * diagonal d) *ᵥ u) / (u ⬝ᵥ u) ∧
      ((X * diagonal d) *ᵥ u) ⬝ᵥ ((X * diagonal d) *ᵥ u) / (u ⬝ᵥ u) ≤ C ^ 2 * s := by
    intro u hu
    have hwne : (fun i => d i * u i) ≠ 0 := by
      intro h
      apply hu
      funext i
      have := congrFun h i
      simpa [hd0 i] using this
    have hwpos := dotProduct_self_pos hwne
    have hupos := dotProduct_self_pos hu
    obtain ⟨h1, h2⟩ := dotProduct_mul_self_mem hc.le hd u
    refine ⟨_, ⟨_, hwne, rfl⟩, ?_⟩
    rw [gain_mul_diagonal X d u hwpos.ne']
    have hs0 : 0 ≤ ((X *ᵥ fun i => d i * u i) ⬝ᵥ (X *ᵥ fun i => d i * u i)) /
        ((fun i => d i * u i) ⬝ᵥ (fun i => d i * u i)) :=
      div_nonneg (dotProduct_self_nonneg _) hwpos.le
    have hr1 : c ^ 2 ≤ ((fun i => d i * u i) ⬝ᵥ (fun i => d i * u i)) / (u ⬝ᵥ u) := by
      rw [le_div_iff₀ hupos]; exact h1
    have hr2 : ((fun i => d i * u i) ⬝ᵥ (fun i => d i * u i)) / (u ⬝ᵥ u) ≤ C ^ 2 := by
      rw [div_le_iff₀ hupos]; exact h2
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr1 hs0
    · rw [mul_comm (C ^ 2)]; exact mul_le_mul_of_nonneg_left hr2 hs0
  -- every gain of `X` arises this way
  have key' : ∀ s ∈ gainSet X, ∃ t ∈ gainSet (X * diagonal d), c ^ 2 * s ≤ t ∧ t ≤ C ^ 2 * s := by
    rintro s ⟨w, hw, rfl⟩
    set u : p → ℝ := fun i => w i / d i
    have hdu : (fun i => d i * u i) = w := funext fun i => by
      simp only [u]; field_simp [hd0 i]
    have hu : u ≠ 0 := by
      intro h; apply hw; rw [← hdu, h]; funext i; simp
    have hupos := dotProduct_self_pos hu
    obtain ⟨h1, h2⟩ := dotProduct_mul_self_mem hc.le hd u
    rw [hdu] at h1 h2
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    rw [gain_mul_diagonal X d u (by rw [hdu]; exact (dotProduct_self_pos hw).ne'), hdu]
    have hs0 : 0 ≤ ((X *ᵥ w) ⬝ᵥ (X *ᵥ w)) / (w ⬝ᵥ w) :=
      div_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)
    have hr1 : c ^ 2 ≤ (w ⬝ᵥ w) / (u ⬝ᵥ u) := by rw [le_div_iff₀ hupos]; exact h1
    have hr2 : (w ⬝ᵥ w) / (u ⬝ᵥ u) ≤ C ^ 2 := by rw [div_le_iff₀ hupos]; exact h2
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr1 hs0
    · rw [mul_comm (C ^ 2)]; exact mul_le_mul_of_nonneg_left hr2 hs0
  have hne' := gainSet_nonempty (X * diagonal d)
  have hne := gainSet_nonempty X
  -- the four comparisons of the extreme gains
  have hS'le : S' ≤ C ^ 2 * S := by
    refine csSup_le hne' fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨s, hs, -, h2⟩ := key u hu
    exact h2.trans (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_gainSet X) hs) (sq_nonneg C))
  have hI'ge : c ^ 2 * I ≤ I' := by
    refine le_csInf hne' fun t ht => ?_
    obtain ⟨u, hu, rfl⟩ := ht
    obtain ⟨s, hs, h1, -⟩ := key u hu
    exact (mul_le_mul_of_nonneg_left (csInf_le (bddBelow_gainSet X) hs) (sq_nonneg c)).trans h1
  have hS'ge : c ^ 2 * S ≤ S' := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    refine csSup_le hne fun s hs => ?_
    obtain ⟨t, ht, h1, -⟩ := key' s hs
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1.trans (le_csSup (bddAbove_gainSet _) ht)
  have hI'le : I' ≤ C ^ 2 * I := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    refine le_csInf hne fun s hs => ?_
    obtain ⟨t, ht, -, h2⟩ := key' s hs
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (csInf_le (bddBelow_gainSet _) ht).trans h2
  have hI'pos : 0 < I' := lt_of_lt_of_le (by positivity) hI'ge
  have hS0 : 0 ≤ S := Real.sSup_nonneg fun _ ht => nonneg_of_mem_gainSet ht
  constructor
  · change S' / I' ≤ S / I * (C / c) ^ 2
    rw [div_le_iff₀ hI'pos]
    calc S' ≤ C ^ 2 * S := hS'le
      _ = S / I * (C / c) ^ 2 * (c ^ 2 * I) := by field_simp
      _ ≤ S / I * (C / c) ^ 2 * I' := mul_le_mul_of_nonneg_left hI'ge (by positivity)
  · change S / I * (c / C) ^ 2 ≤ S' / I'
    rw [le_div_iff₀ hI'pos]
    calc S / I * (c / C) ^ 2 * I' ≤ S / I * (c / C) ^ 2 * (C ^ 2 * I) :=
          mul_le_mul_of_nonneg_left hI'le (by positivity)
      _ = c ^ 2 * S := by field_simp
      _ ≤ S' := hS'ge

/-- The squared gain of a matrix at a coordinate vector is the squared length of that column. -/
theorem gain_single {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    (Y : Matrix ι p ℝ) (j : p) : Y.mulVec (Pi.single j (1 : ℝ)) ⬝ᵥ Y.mulVec (Pi.single j (1 : ℝ)) /
    Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = ∑ i, Y i j ^ (2 : ℕ) := by
  rw [dotProduct_single, Pi.single_eq_same, mul_one, div_one, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_single_one, sq]
  rfl

/-- **A ratio of two squared column lengths is at most the squared condition number**, for a matrix
with a left inverse. -/
theorem div_le_condSq_single {ι : Type*} {p : Type*} [Fintype ι] [Fintype p] [DecidableEq p]
    {Y : Matrix ι p ℝ} {Z : Matrix p ι ℝ} (hZ : Z * Y = (1 : Matrix p p ℝ)) (j k : p) : (∑ i, Y i j
    ^ (2 : ℕ)) / ∑ i, Y i k ^ (2 : ℕ) ≤ Matrix.GaussNewton.condSq Y := by
  have h := div_le_condSq hZ (u := Pi.single j 1) (w := Pi.single k 1)
    (fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h j))
    (fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h k))
  rwa [gain_single, gain_single] at h

/-- A left inverse of `X·diag β` (all `β i ≠ 0`) from a left inverse `Z` of `X`. -/
theorem diagonal_inv_mul_mul_mul_diagonal {p : Type*} [Fintype p] [DecidableEq p]
    {X Z : Matrix p p ℝ} (hZ : Z * X = (1 : Matrix p p ℝ)) {β : p → ℝ}
    (hβ : ∀ (i : p), β i ≠ (0 : ℝ)) : Matrix.diagonal β⁻¹ * Z * (X * Matrix.diagonal β) = (1 :
    Matrix p p ℝ) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZ, Matrix.one_mul, diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [hβ i]
  · simp [h]

/-- **A matrix with a single nonzero column has squared condition number one**: on a subsingleton
column type every squared gain is the squared length of that column. -/
theorem condSq_eq_one_of_subsingleton {ι : Type*} {p : Type*} [Fintype ι] [Fintype p]
    [Subsingleton p] (M : Matrix ι p ℝ) (j : p) (hj : ∃ i, M i j ≠ (0 : ℝ)) :
    Matrix.GaussNewton.condSq M = (1 : ℝ) := by
  set c : ℝ := ∑ i, M i j ^ 2 with hc
  have hcpos : 0 < c := by
    obtain ⟨i, hi⟩ := hj
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (fun k _ => sq_nonneg (M k j)) (Finset.mem_univ i))
  have hset : gainSet M = {c} := by
    ext t
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvj : v j ≠ 0 := fun h => hv (funext fun k => by rw [Subsingleton.elim k j, h]; rfl)
      have hMv : M *ᵥ v = fun i => M i j * v j := funext fun i => by
        rw [mulVec, dotProduct, Fintype.sum_subsingleton _ j]
      have hvv : v ⬝ᵥ v = v j * v j := by rw [dotProduct, Fintype.sum_subsingleton _ j]
      rw [hMv, hvv, hc, dotProduct, div_eq_iff (mul_self_ne_zero.mpr hvj), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro rfl
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h j), ?_⟩
      have hMv : M *ᵥ (fun _ => (1 : ℝ)) = fun i => M i j := funext fun i => by
        rw [mulVec, dotProduct, Fintype.sum_subsingleton _ j, mul_one]
      rw [hMv, dotProduct, dotProduct, Fintype.sum_subsingleton (fun _ : p => (1 : ℝ) * 1) j,
        mul_one, div_one]
      exact Finset.sum_congr rfl fun i _ => sq _
  rw [condSq, hset, csSup_singleton, csInf_singleton, div_self hcpos.ne']

end TwoByTwo

end Matrix.GaussNewton

/-! ### The size of a damped normal solve -/

/-- **The size of a damped normal solve.** Let `(Jᵀ·J + μ·1 + G) y = μ·x − Jᵀ·ρ` with `μ ≥ 0`,
where `lam·(y·y) ≤ (J y)·(J y) + y·(G y)` and `(J y)·(J y) ≤ L·(y·y)`. Then
`lam·|y| ≤ μ·|x| + √L·|ρ|`, in Euclidean length. -/
theorem Matrix.norm_normalSolve_le_of_coercive {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (J : Matrix m n ℝ) (G : Matrix n n ℝ) {μ lam L : ℝ} (hμ : 0 ≤ μ)
    {x y : n → ℝ} {ρ : m → ℝ} (hMy : (Jᵀ * J + μ • 1 + G) *ᵥ y = μ • x - Jᵀ *ᵥ ρ)
    (hlow : lam * (y ⬝ᵥ y) ≤ (J *ᵥ y) ⬝ᵥ (J *ᵥ y) + y ⬝ᵥ (G *ᵥ y))
    (hup : (J *ᵥ y) ⬝ᵥ (J *ᵥ y) ≤ L * (y ⬝ᵥ y)) :
    lam * ‖WithLp.toLp 2 y‖ ≤ μ * ‖WithLp.toLp 2 x‖ + Real.sqrt L * ‖WithLp.toLp 2 ρ‖ := by
  set ny := ‖WithLp.toLp 2 y‖ with hny
  set nx := ‖WithLp.toLp 2 x‖ with hnx
  set nρ := ‖WithLp.toLp 2 ρ‖ with hnρ
  have hny0 : 0 ≤ ny := norm_nonneg _
  have hnx0 : 0 ≤ nx := norm_nonneg _
  have hnρ0 : 0 ≤ nρ := norm_nonneg _
  have hJy : ‖WithLp.toLp 2 (J *ᵥ y)‖ ≤ Real.sqrt L * ny := norm_toLp_le_of_dotProduct_le hup
  have hq : y ⬝ᵥ ((Jᵀ * J + μ • 1 + G) *ᵥ y) =
      (J *ᵥ y) ⬝ᵥ (J *ᵥ y) + μ * (y ⬝ᵥ y) + y ⬝ᵥ (G *ᵥ y) := by
    rw [add_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, smul_eq_mul]
  rw [hMy, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
    vecMul_transpose] at hq
  have hyy := EuclideanSpace.norm_toLp_sq y
  have hyx := EuclideanSpace.dotProduct_le_norm_toLp_mul y x
  have hJρ := EuclideanSpace.dotProduct_le_norm_toLp_mul (-(J *ᵥ y)) ρ
  rw [neg_dotProduct, WithLp.toLp_neg, norm_neg] at hJρ
  have hμyy := mul_nonneg hμ (Matrix.GaussNewton.dotProduct_self_nonneg y)
  have key : lam * ny * ny ≤ (μ * nx + Real.sqrt L * nρ) * ny := by
    have h3 : lam * (y ⬝ᵥ y) ≤ μ * (y ⬝ᵥ x) - (J *ᵥ y) ⬝ᵥ ρ := by linarith
    rw [← hyy] at h3
    have h4 : ‖WithLp.toLp 2 (J *ᵥ y)‖ * nρ ≤ Real.sqrt L * ny * nρ :=
      mul_le_mul_of_nonneg_right hJy hnρ0
    nlinarith [mul_le_mul_of_nonneg_left hyx hμ]
  rcases eq_or_lt_of_le hny0 with h0 | hpos
  · rw [← h0, mul_zero]
    exact add_nonneg (mul_nonneg hμ hnx0) (mul_nonneg (Real.sqrt_nonneg _) hnρ0)
  · exact le_of_mul_le_mul_right key hpos
