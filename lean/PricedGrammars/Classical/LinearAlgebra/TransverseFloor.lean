/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PricedGrammars.Classical.LinearAlgebra.GaussNewtonCondition
import Mathlib.Algebra.Order.Star.Real

/-!
# Transverse floors at two coordinates: the two-vector geometry and the `2×2` gain floor

A floor on a Jacobian's least gain along a *kernel direction* — an input direction whose Perron
overlap vanishes — is naturally stated **transverse to the Perron direction**,

    dist(J k, ℝ·z) ≥ c(1 − ρ)⁻¹‖k‖      for every zero-overlap direction `k`.

With two input coordinates the Gram matrix of the Jacobian is `2×2`, so
`σ_min²·σ_max² = det(JᵀJ)` (`lamMax_mul_lamMin`), and a lower bound on the determinant plus an
upper bound on `σ_max` is a lower bound on `σ_min` (`gain_floor_of_det`). The determinant is the
squared area spanned by the two columns. This file supplies the pieces of that argument: the
division-free two-vector geometry (the Gram determinant and the transverse component), the
extremes of the `2×2` gain set, the gain floor from the determinant, the algebraic skeleton of
the rank-one expansion with the leading term kept, the real arithmetic that separates the two
competing terms of the area estimate beyond an explicit threshold, and closed forms for the
condition number of a real `2×2` matrix.

## Main definitions

* `Matrix.GaussNewton.gram2`, `Matrix.GaussNewton.perpVec` — the Gram determinant of
  two vectors and the transverse component, both division-free.

## Main results

* `Matrix.GaussNewton.dotProduct_perpVec`, `dotProduct_perpVec_le`, `le_gram2_smul_add`,
  `gram2_comb` — the transverse component's length is the scaled Gram determinant, Bessel's
  inequality, the area lower bound for a vector that is `s·z` plus a perturbation, and the
  transformation of the area by the square of a change-of-basis determinant.
* `Matrix.GaussNewton.lamMax_mul_lamMin`, `gram_eq_two`, `isGreatest_gainSet_two`,
  `isLeast_gainSet_two` — at two columns the Gram matrix is the symmetric `2×2` of the columns'
  dot products, its extreme gains are attained, and their product is the determinant.
* `Matrix.GaussNewton.gain_floor_of_det` — at two coordinates, if `0 < d ≤ det(JᵀJ)` and `U`
  bounds the gain set from above, every gain is at least `d/U` (`σ_min² ≥ det/σ_max²`).
* `Matrix.GaussNewton.sandwich_expand_lead` — `(uP + R)·D·(uP + R)` expanded with the leading term
  `u²·P·D·P` retained.
* `Matrix.GaussNewton.TransverseChart.transverse_arith` — the area/determinant arithmetic over
  plain reals: beyond the threshold `2NKL/(c·t) ≤ u`, the two competing terms `Θ(u⁶)` and
  `Θ(u⁴)` separate and, after the change of basis by an overlap `0 < ov ≤ ob`, the Gram
  determinant is at least `c⁴t²/(2·ob²)·u⁶`; `arith_small`, `arith_big`, `arith_div`,
  `cmin_arith` are its steps.
* `Matrix.GaussNewton.condSq_add_inv_add_two` — for every invertible real `2×2` `A`,
  `κ(A)² ≥ 1` and `κ(A)² + κ(A)⁻² + 2 = ‖A‖_F⁴/det(A)²`; `condSq_inv_mul_diagonal` is its
  closed form for `Z⁻¹·diag(x, y)` with `Z = !![1 − p, −p; −q, 1]` (`det Z ≠ 0`, `x, y ≠ 0`);
  `le_and_ge_of_add_inv_add_two` turns `c + c⁻¹ + 2 = K` with `c ≥ 1` into `K − 3 ≤ c ≤ K − 2`.

## Modeling decisions

* **The gain set and its `2×2` Gram form.** `Matrix.GaussNewton.gainSet J` is the set of
  squared Euclidean gains `|Jv|²/|v|²`, so its extremes are `σ_max²` and `σ_min²`. At two columns
  `JᵀJ` is the symmetric `2×2` of the columns' dot products (`gram_eq_two`); its extremes are
  `Matrix.GaussNewton.lamMax` and `Matrix.GaussNewton.lamMin`, both attained, and their
  product is the determinant, which is `gram2` of the two columns.
* **Division-free geometry.** `gram2` and `perpVec` are scaled by `‖x‖²` so that no division
  appears; the area bound absorbs its cross term by the positivity of a square rather than by a
  square root.
* **The arithmetic is matrix-free.** `transverse_arith` and its steps are inequalities between
  real numbers standing for the uniform constants, the scale `u = (1 − ρ)⁻¹`, the overlap and the
  area; no matrix family appears in them.
* **The condition-number identities.** `Matrix.GaussNewton.condSq J` is
  `sSup (gainSet J) / sInf (gainSet J)`, that is `κ(J)²`. `condSq_add_inv_add_two` and
  `condSq_inv_mul_diagonal` are stand-alone `2×2` algebra in the Frobenius norm and the
  determinant.

## Scope

* **Two coordinates only.** The gain-set results are for matrices with columns indexed by
  `Fin 2`; nothing here treats three or more coordinates.
* **Pieces, not the assembled floor.** No matrix family or bundle of hypotheses on one is
  defined here, and no theorem states that a transverse floor along a kernel direction delivers a
  floor on the whole gain set of a family's Jacobian; the module proves the geometric, `2×2` and
  arithmetic ingredients only. A bare norm floor on the kernel direction is neither used nor
  refuted.
* **The condition-number identities** hold for invertible real `2×2` matrices;
  `condSq_inv_mul_diagonal` covers only `Z = !![1 − p, −p; −q, 1]` with `det Z ≠ 0` and
  `x, y ≠ 0`.
* **Linear algebra only.** The file makes no statement about where a Jacobian of the kind
  treated here comes from.

## Tags

stiffness, condition number, Gauss-Newton, transverse floor, Perron direction,
Gram determinant, singular value
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix.GaussNewton

open Matrix.GaussNewton

/-! ### Two-vector Euclidean geometry, through dot products -/

variable {V : Type*} [Fintype V]

/-- **The Gram determinant of two vectors** — the squared area of the
parallelogram they span. -/
def gram2 (x y : V → ℝ) : ℝ := (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2

/-- **The transverse component of `y` against `x`**, scaled by `‖x‖²` so that no
division appears: `perpVec x y = ‖x‖²y − ⟨x,y⟩x`. -/
def perpVec (x y : V → ℝ) : V → ℝ := (x ⬝ᵥ x) • y - (x ⬝ᵥ y) • x

/-- The transverse component is additive in its second argument. -/
theorem perpVec_add (x y w : V → ℝ) : perpVec x (y + w) = perpVec x y + perpVec x w := by
  funext i
  simp only [perpVec, dotProduct_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The transverse component is homogeneous in its second argument. -/
theorem perpVec_smul (x y : V → ℝ) (s : ℝ) : perpVec x (s • y) = s • perpVec x y := by
  funext i
  simp only [perpVec, dotProduct_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The transverse component's length is the Gram determinant**, scaled. -/
theorem dotProduct_perpVec (x y : V → ℝ) :
    perpVec x y ⬝ᵥ perpVec x y = (x ⬝ᵥ x) * gram2 x y := by
  simp only [perpVec, gram2, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm y x]
  ring

/-- Bessel's inequality, in the scaled form. -/
theorem dotProduct_perpVec_le (x y : V → ℝ) :
    perpVec x y ⬝ᵥ perpVec x y ≤ (x ⬝ᵥ x) ^ 2 * (y ⬝ᵥ y) := by
  rw [dotProduct_perpVec, gram2]
  nlinarith [dotProduct_self_nonneg x, sq_nonneg (x ⬝ᵥ y)]

/-- **The area lower bound.** If the second vector is `s·z` plus a perturbation, its area against
`x` is at least the area against `z`, scaled by `s²/2`, minus the perturbation's contribution. No
square roots: the cross term is absorbed by the positivity of a square. Here `x` is a nonzero
vector. -/
theorem le_gram2_smul_add {x : V → ℝ} (hx : 0 < x ⬝ᵥ x) (z w : V → ℝ) (s : ℝ) :
    1 / 2 * s ^ 2 * gram2 x z - (x ⬝ᵥ x) * (w ⬝ᵥ w) ≤ gram2 x (s • z + w) := by
  set X : V → ℝ := perpVec x z with hX
  set Y : V → ℝ := perpVec x w with hY
  have hsplit : perpVec x (s • z + w) = s • X + Y := by
    rw [perpVec_add, perpVec_smul]
  have hexp : perpVec x (s • z + w) ⬝ᵥ perpVec x (s • z + w)
      = s ^ 2 * (X ⬝ᵥ X) + 2 * s * (X ⬝ᵥ Y) + (Y ⬝ᵥ Y) := by
    rw [hsplit]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm Y X]
    ring
  have hcross : (0 : ℝ) ≤ ((s / 2) • X + Y) ⬝ᵥ ((s / 2) • X + Y) := dotProduct_self_nonneg _
  have hcross' : (0 : ℝ) ≤ s ^ 2 / 4 * (X ⬝ᵥ X) + s * (X ⬝ᵥ Y) + (Y ⬝ᵥ Y) := by
    refine le_trans hcross (le_of_eq ?_)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm Y X]
    ring
  have hXX : X ⬝ᵥ X = (x ⬝ᵥ x) * gram2 x z := dotProduct_perpVec x z
  have hYY : Y ⬝ᵥ Y ≤ (x ⬝ᵥ x) ^ 2 * (w ⬝ᵥ w) := dotProduct_perpVec_le x w
  have hmain : perpVec x (s • z + w) ⬝ᵥ perpVec x (s • z + w)
      = (x ⬝ᵥ x) * gram2 x (s • z + w) := dotProduct_perpVec _ _
  rw [hmain] at hexp
  have hkey : (x ⬝ᵥ x) * (1 / 2 * s ^ 2 * gram2 x z - (x ⬝ᵥ x) * (w ⬝ᵥ w))
      ≤ (x ⬝ᵥ x) * gram2 x (s • z + w) := by
    rw [hexp, hXX]
    nlinarith [hcross', hYY, hXX]
  exact le_of_mul_le_mul_left hkey hx

/-- **The area transforms by the square of the change-of-basis determinant.** -/
theorem gram2_comb (c₀ c₁ : V → ℝ) (k₀ k₁ e₀ e₁ : ℝ) :
    gram2 (k₀ • c₀ + k₁ • c₁) (e₀ • c₀ + e₁ • c₁)
      = (k₀ * e₁ - k₁ * e₀) ^ 2 * gram2 c₀ c₁ := by
  simp only [gram2, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm c₁ c₀]
  ring

/-! ### The `2×2` gain set: determinant, extremes, and the floor -/

/-- The product of the two roots is the determinant of the symmetric `2×2`. -/
theorem lamMax_mul_lamMin (P Q S : ℝ) : lamMax P Q S * lamMin P Q S = P * S - Q ^ 2 := by
  have hd : Real.sqrt ((P - S) ^ 2 + 4 * Q ^ 2) ^ 2 = (P - S) ^ 2 + 4 * Q ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [lamMax, lamMin]
  nlinarith [hd]

variable {J : Matrix V (Fin 2) ℝ}

/-- The Gram matrix of a two-column matrix, entrywise. -/
theorem gram_eq_two (J : Matrix V (Fin 2) ℝ) :
    Jᵀ * J = !![(fun i => J i 0) ⬝ᵥ (fun i => J i 0), (fun i => J i 0) ⬝ᵥ (fun i => J i 1);
      (fun i => J i 0) ⬝ᵥ (fun i => J i 1), (fun i => J i 1) ⬝ᵥ (fun i => J i 1)] := by
  have happly : ∀ a b : Fin 2, (Jᵀ * J) a b = (fun i => J i a) ⬝ᵥ (fun i => J i b) := by
    intro a b
    rw [Matrix.mul_apply]
    rfl
  ext a b
  rcases (by revert a; decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
    rcases (by revert b; decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl <;>
    rw [happly] <;> norm_num [dotProduct_comm]

/-- The greatest gain of a two-column matrix is attained, at the larger root of the Gram matrix's
characteristic polynomial. -/
theorem isGreatest_gainSet_two (J : Matrix V (Fin 2) ℝ) :
    IsGreatest (gainSet J) (lamMax ((fun i => J i 0) ⬝ᵥ (fun i => J i 0))
      ((fun i => J i 0) ⬝ᵥ (fun i => J i 1)) ((fun i => J i 1) ⬝ᵥ (fun i => J i 1))) := by
  have h := TwoByTwo.isGreatest_rayleighSet ((fun i => J i 0) ⬝ᵥ (fun i => J i 0))
    ((fun i => J i 0) ⬝ᵥ (fun i => J i 1)) ((fun i => J i 1) ⬝ᵥ (fun i => J i 1))
  rwa [← gram_eq_two J, rayleighSet_gram] at h

/-- The least gain of a two-column matrix is attained, at the smaller root of the
Gram matrix's characteristic polynomial. -/
theorem isLeast_gainSet_two (J : Matrix V (Fin 2) ℝ) :
    IsLeast (gainSet J) (lamMin ((fun i => J i 0) ⬝ᵥ (fun i => J i 0))
      ((fun i => J i 0) ⬝ᵥ (fun i => J i 1)) ((fun i => J i 1) ⬝ᵥ (fun i => J i 1))) := by
  have h := TwoByTwo.isLeast_rayleighSet ((fun i => J i 0) ⬝ᵥ (fun i => J i 0))
    ((fun i => J i 0) ⬝ᵥ (fun i => J i 1)) ((fun i => J i 1) ⬝ᵥ (fun i => J i 1))
  rwa [← gram_eq_two J, rayleighSet_gram] at h

/-- **`σ_min² ≥ det/σ_max²` at two coordinates.** A positive lower bound `d` on the columns' squared
area and an upper bound `U` on the gain set floor the whole gain set at `d/U`. -/
theorem gain_floor_of_det (J : Matrix V (Fin 2) ℝ) {d U : ℝ} (hd : 0 < d)
    (hdet : d ≤ gram2 (fun i => J i 0) (fun i => J i 1))
    (hU : ∀ s ∈ gainSet J, s ≤ U) : ∀ s ∈ gainSet J, d / U ≤ s := by
  set P : ℝ := (fun i => J i 0) ⬝ᵥ (fun i => J i 0) with hP
  set Q : ℝ := (fun i => J i 0) ⬝ᵥ (fun i => J i 1) with hQ
  set S : ℝ := (fun i => J i 1) ⬝ᵥ (fun i => J i 1) with hS
  have hgreat := isGreatest_gainSet_two J
  have hleast := isLeast_gainSet_two J
  have hprod : lamMax P Q S * lamMin P Q S = gram2 (fun i => J i 0) (fun i => J i 1) := by
    rw [lamMax_mul_lamMin, gram2]
  have hminnn : 0 ≤ lamMin P Q S := nonneg_of_mem_gainSet hleast.1
  have hmaxU : lamMax P Q S ≤ U := hU _ hgreat.1
  have hmaxpos : 0 < lamMax P Q S := by
    rcases lt_trichotomy 0 (lamMax P Q S) with hcon | hcon | hcon
    · exact hcon
    · exact absurd hprod (by nlinarith [hdet, hd, hminnn, hcon])
    · exact absurd hprod (by nlinarith [hdet, hd, hminnn, hcon])
  intro s hs
  refine le_trans ?_ (hleast.2 hs)
  rw [div_le_iff₀ (lt_of_lt_of_le hmaxpos hmaxU)]
  nlinarith [hprod, hdet, hminnn, hmaxU, hmaxpos]

/-! ### The condition number of a `2×2` through its Frobenius norm and determinant -/

/-- **`κ² + κ⁻² + 2 = ‖A‖_F⁴ / det(A)²`** for an invertible real `2×2`, together with
`κ(A)² ≥ 1`. -/
theorem condSq_add_inv_add_two (a b c e : ℝ) (h : a * e - b * c ≠ 0) :
    1 ≤ condSq (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      condSq (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ) +
          (condSq (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ + 2 =
        (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 / (a * e - b * c) ^ 2 := by
  rw [TwoByTwo.condSq_eq_lamMax_div_lamMin]
  set P := a ^ 2 + c ^ 2
  set Q := a * b + c * e
  set S := b ^ 2 + e ^ 2
  have hprod : lamMax P Q S * lamMin P Q S = (a * e - b * c) ^ 2 := by
    rw [lamMax_mul_lamMin]; ring
  have hsum : lamMax P Q S + lamMin P Q S = a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 := by
    simp only [lamMax, lamMin, P, S]; ring
  have hle : lamMin P Q S ≤ lamMax P Q S := by
    simp only [lamMax, lamMin]
    linarith [Real.sqrt_nonneg ((P - S) ^ 2 + 4 * Q ^ 2)]
  have hpos : 0 < lamMax P Q S * lamMin P Q S := by rw [hprod]; positivity
  have hnn : 0 ≤ lamMax P Q S + lamMin P Q S := by rw [hsum]; positivity
  have hl : 0 < lamMin P Q S := by
    by_contra hcon
    rw [not_lt] at hcon
    have hL : lamMax P Q S < 0 := by
      rcases hcon.lt_or_eq with h1 | h1
      · nlinarith
      · rw [h1, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
    linarith
  have hL : 0 < lamMax P Q S := lt_of_lt_of_le hl hle
  refine ⟨(one_le_div hl).mpr hle, ?_⟩
  rw [← hsum, ← hprod]
  field_simp
  ring

/-- **The condition number of `Z⁻¹·diag(x, y)`** for `Z = !![1 − p, −p; −q, 1]`: with
`δ = 1 − p − p·q`, `κ² + κ⁻² + 2 = ((x/y)(1 + q²) + (y/x)(p² + (1 − p)²))² / δ²`, and `κ² ≥ 1`. Here
`δ ≠ 0`, and `x` and `y` are nonzero. -/
theorem condSq_inv_mul_diagonal {p q x y : ℝ} (hdz : 1 - p - p * q ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    1 ≤ condSq ((!![1 - p, -p; -q, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * diagonal ![x, y]) ∧
      condSq ((!![1 - p, -p; -q, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * diagonal ![x, y]) +
          (condSq ((!![1 - p, -p; -q, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
            diagonal ![x, y]))⁻¹ + 2 =
        ((x / y) * (1 + q ^ 2) + (x / y)⁻¹ * (p ^ 2 + (1 - p) ^ 2)) ^ 2 /
          (1 - p - p * q) ^ 2 := by
  have hinv : (!![1 - p, -p; -q, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![1 / (1 - p - p * q), p / (1 - p - p * q); q / (1 - p - p * q),
        (1 - p) / (1 - p - p * q)] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    generalize hd : 1 - p - p * q = d at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.mk_zero, Fin.mk_one, Fin.isValue] <;> field_simp <;> subst hd <;> ring
  have hX : (!![1 - p, -p; -q, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * diagonal ![x, y] =
      !![x / (1 - p - p * q), p * y / (1 - p - p * q); q * x / (1 - p - p * q),
        (1 - p) * y / (1 - p - p * q)] := by
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hdet : x / (1 - p - p * q) * ((1 - p) * y / (1 - p - p * q)) -
      p * y / (1 - p - p * q) * (q * x / (1 - p - p * q)) = x * y / (1 - p - p * q) := by
    field_simp
  have hdet0 : x * y / (1 - p - p * q) ≠ 0 := div_ne_zero (mul_ne_zero hx hy) hdz
  obtain ⟨h1, h2⟩ := condSq_add_inv_add_two _ _ _ _ (hdet ▸ hdet0)
  rw [hX]
  refine ⟨h1, ?_⟩
  rw [h2, hdet]
  field_simp
  ring

/-- A condition number `c ≥ 1` with `c + c⁻¹ + 2 = K` is at most `K − 2` and at least `K − 3`. -/
theorem le_and_ge_of_add_inv_add_two {c K : ℝ} (h1 : 1 ≤ c) (h2 : c + c⁻¹ + 2 = K) :
    c ≤ K - 2 ∧ K - 3 ≤ c := by
  have hc : 0 < c := by linarith
  have hi0 : 0 < c⁻¹ := inv_pos.mpr hc
  have hi1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  constructor <;> linarith

/-! ### The uniform rank-one expansion, with the leading term kept -/

/-- **The sandwich `(u·P + R)·Dv·(u·P + R)` expanded**, with the term `u²·P·Dv·P` retained. -/
theorem sandwich_expand_lead (P R Dv : Matrix V V ℝ) (u : ℝ) :
    (u • P + R) * Dv * (u • P + R)
      = (u ^ 2) • (P * Dv * P) + (u • (P * Dv * R) + u • (R * Dv * P) + R * Dv * R) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  abel

/-! ### The arithmetic of the transverse area estimate -/

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace TransverseChart

variable {T : Type*}

/-- The small term of the area estimate, beyond the threshold. -/
theorem arith_small {N Kc Lc cv tv u kk cc ww : ℝ}
    (hu : 0 < u) (hkk : 0 < kk) (hN : 0 < N) (hK : 0 < Kc) (hL : 0 < Lc)
    (hcv : 0 < cv) (htv : 0 < tv)
    (hcc : cc ≤ N * (u * Kc) ^ 2 * kk) (hww : ww ≤ N * (u * Lc) ^ 2) (hww0 : 0 ≤ ww)
    (hthr : 2 * N * Kc * Lc / (cv * tv) ≤ u) :
    cc * ww ≤ 1 / 4 * (cv * tv) ^ 2 * u ^ 6 * kk := by
  have hcvtv : 0 < cv * tv := mul_pos hcv htv
  have hthr' : 2 * (N * Kc * Lc) ≤ (cv * tv) * u := by
    rw [div_le_iff₀ hcvtv] at hthr
    linarith
  have hprod : (N * Kc * Lc) ^ 2 ≤ 1 / 4 * ((cv * tv) * u) ^ 2 := by
    have hsq : (2 * (N * Kc * Lc)) ^ 2 ≤ ((cv * tv) * u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hthr' 2
    nlinarith [hsq]
  have h1 : cc * ww ≤ (N * (u * Kc) ^ 2 * kk) * (N * (u * Lc) ^ 2) :=
    mul_le_mul hcc hww hww0 (by positivity)
  calc cc * ww ≤ (N * (u * Kc) ^ 2 * kk) * (N * (u * Lc) ^ 2) := h1
    _ = (N * Kc * Lc) ^ 2 * (u ^ 4 * kk) := by ring
    _ ≤ (1 / 4 * ((cv * tv) * u) ^ 2) * (u ^ 4 * kk) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 1 / 4 * (cv * tv) ^ 2 * u ^ 6 * kk := by ring

/-- The big term of the area estimate. -/
theorem arith_big {cv tv u kk gz s1 : ℝ} (hu : 0 < u) (hkk : 0 < kk)
    (hcv : 0 < cv) (htv : 0 < tv)
    (hgz : (tv * u) ^ 2 * kk ≤ gz) (hs1 : cv * u ^ 2 ≤ s1) :
    1 / 2 * (cv * tv) ^ 2 * u ^ 6 * kk ≤ 1 / 2 * s1 ^ 2 * gz := by
  have h1 : (cv * u ^ 2) ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ (by positivity) hs1 2
  have h2 : (cv * u ^ 2) ^ 2 * ((tv * u) ^ 2 * kk) ≤ s1 ^ 2 * gz :=
    mul_le_mul h1 hgz (by positivity) (by positivity)
  calc 1 / 2 * (cv * tv) ^ 2 * u ^ 6 * kk
      = 1 / 2 * ((cv * u ^ 2) ^ 2 * ((tv * u) ^ 2 * kk)) := by ring
    _ ≤ 1 / 2 * (s1 ^ 2 * gz) := by linarith
    _ = 1 / 2 * s1 ^ 2 * gz := by ring

/-- The gain floor's constant, as a quotient. -/
theorem cmin_arith {dc sc u cm : ℝ} (hsc : 0 < sc) (hu : 0 < u) (hcm : cm ^ 2 = dc / sc) :
    (cm * u) ^ 2 = dc * u ^ 6 / (sc * u ^ 4) := by
  rw [mul_pow, hcm]
  field_simp

/-- The change of basis, dividing the area by the squared overlap. -/
theorem arith_div {cv tv u ov ob area g : ℝ} (hu : 0 < u) (hcv : 0 < cv) (htv : 0 < tv)
    (hov : 0 < ov) (hovle : ov ≤ ob) (hbasis : area = ov ^ 2 * g)
    (harea : 1 / 2 * cv ^ 4 * tv ^ 2 * u ^ 6 ≤ area) :
    cv ^ 4 * tv ^ 2 / (2 * ob ^ 2) * u ^ 6 ≤ g := by
  have hobpos : 0 < ob := lt_of_lt_of_le hov hovle
  have hbig : 0 < 1 / 2 * cv ^ 4 * tv ^ 2 * u ^ 6 := by positivity
  have hareapos : 0 < area := lt_of_lt_of_le hbig harea
  have hgpos : 0 < g := by
    rcases le_or_gt g 0 with hg | hg
    · exfalso
      have hle : area ≤ 0 := by
        rw [hbasis]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ov) hg
      linarith
    · exact hg
  have hob : ov ^ 2 ≤ ob ^ 2 := by nlinarith
  have hstep : area ≤ ob ^ 2 * g := by
    rw [hbasis]
    exact mul_le_mul_of_nonneg_right hob (le_of_lt hgpos)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [harea, hstep]

/-- **The area/determinant arithmetic of the transverse estimate**, over plain
reals. No matrix appears: the inequality is exactly the separation of the two
competing terms `Θ(u⁶)` and `Θ(u⁴)` beyond the threshold, followed by the change
of basis. -/
theorem transverse_arith {N Kc Lc cv tv ob u kk gz cc ww s1 area g ov : ℝ}
    (hN : 0 < N) (hK : 0 < Kc) (hL : 0 < Lc) (hcv : 0 < cv) (htv : 0 < tv)
    (hu : 0 < u) (hkk : 2 * cv ^ 2 ≤ kk)
    (hgz : (tv * u) ^ 2 * kk ≤ gz)
    (hcc : cc ≤ N * (u * Kc) ^ 2 * kk) (hww : ww ≤ N * (u * Lc) ^ 2)
    (hww0 : 0 ≤ ww)
    (hs1 : cv * u ^ 2 ≤ s1)
    (harea : 1 / 2 * s1 ^ 2 * gz - cc * ww ≤ area)
    (hthr : 2 * N * Kc * Lc / (cv * tv) ≤ u)
    (hov : 0 < ov) (hovle : ov ≤ ob) (hbasis : area = ov ^ 2 * g) :
    cv ^ 4 * tv ^ 2 / (2 * ob ^ 2) * u ^ 6 ≤ g := by
  have hkkpos : 0 < kk := by nlinarith [sq_nonneg cv, hcv]
  have hsmall := arith_small hu hkkpos hN hK hL hcv htv hcc hww hww0 hthr
  have hbig := arith_big hu hkkpos hcv htv hgz hs1
  have hquarter : 1 / 4 * (cv * tv) ^ 2 * u ^ 6 * kk ≤ area := by linarith
  have hfinal : 1 / 2 * cv ^ 4 * tv ^ 2 * u ^ 6 ≤ area := by
    refine le_trans ?_ hquarter
    have hpos : 0 < 1 / 4 * (cv * tv) ^ 2 * u ^ 6 := by positivity
    nlinarith [hkk, hpos]
  exact arith_div hu hcv htv hov hovle hbasis hfinal

end TransverseChart

end Matrix.GaussNewton
