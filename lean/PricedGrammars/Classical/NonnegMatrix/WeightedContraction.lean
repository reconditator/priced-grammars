/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# Weighted max-norm contraction of a nonnegative matrix

For an entrywise nonnegative square matrix `A` and a strictly positive weight `w`, the `w`-weighted
max norm is `‖y‖_w = max_i |y_i| / w_i` (classically, `A` has operator norm `max_i (A w)_i / w_i` in
it; that identity is not proved here). This file records the contraction facts in that norm, as
upper bounds: a bound `A w ≤ c w` contracts every power `A^k` by `c^k`, and, if `c ≤ 1`, contracts
by `c` any map that reads coordinate `i` of a power `A^{k i}` with `k i ≥ 1` (mixed powers). The
natural weight is the solution of `w = 1 + A w`, for which `A w ≤ c w` holds with
`c = max_i (1 − 1/w_i) < 1`; and `ρ(A) < 1` holds exactly when some strictly positive `w` has
`A w < w` coordinatewise.

## Main results

* `Matrix.one_le_of_eq_one_add_mulVec` — for `A ≥ 0`, a nonnegative solution of `w = 1 + A w` is
  `≥ 1`.
* `Matrix.mulVec_le_iSup_mul_of_eq_one_add_mulVec` — for that weight,
  `A w ≤ (max_i (1 − 1/w_i)) · w`.
* `Real.iSup_one_sub_one_div_lt_one`, `Real.iSup_one_sub_one_div_nonneg` — the factor is
  below one, and nonnegative when `w ≥ 1`.
* `Real.abs_le_iSup_abs_div_mul` — the weighted max norm bounds every coordinate.
* `Matrix.iSup_abs_pow_mulVec_div_le` — `‖A^k y‖_w ≤ c^k ‖y‖_w` under `A ≥ 0`, `w > 0`,
  `A w ≤ c w`, `c ≥ 0`.
* `Matrix.iSup_abs_pow_apply_mulVec_div_le` — the mixed-power form: with `0 ≤ c ≤ 1` and
  exponents `k i ≥ 1`, `max_i |(A^{k i} y)_i| / w_i ≤ c ‖y‖_w`.
* `Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt` — for `A ≥ 0` on a nonempty finite type,
  `ρ(A) < 1` if and only if `A w < w` coordinatewise for some `w > 0`.
* `Matrix.nonneg_of_mulVec_le` — for `A ≥ 0` with `ρ(A) < 1`, a vector `u` with `A u ≤ u` is
  nonnegative.
* `DepthTail.exists_contraction` — a nonnegative matrix of spectral radius below one has a
  positive vector `h` and `q < 1` with `D h ≤ q h`.
* `Matrix.abs_le_div_mul_of_supersolution` — the maximum-ratio bound: a strict positive
  supersolution bounds the solutions of a perturbed linear system.
* `Matrix.tendsto_zero_of_tendsto_sub_sum_mul` — vectors with vanishing residual in systems whose
  block matrices converge below spectral radius one tend to zero.

## Modeling decisions

* The weighted max norm is written out as a real supremum `⨆ i, |y i| / w i` over the finite
  index type rather than as a norm instance; on an empty index type every such supremum is `0`.
* Nonnegativity and positivity are pointwise hypotheses; the order on `Matrix` is not used.
* The spectral radius of a real matrix is that of its complexification,
  `spectralRadius ℂ (A.map Complex.ofReal)`.

## Scope

* The contraction statements are one-sided bounds in one weighted norm; no claim is made that
  `max_i (1 − 1/w_i)` equals the spectral radius or is optimal among weights.
* The mixed-power form needs `c ≤ 1`, since it bounds `c^{k i}` by `c`.

## References

* D. P. Bertsekas, J. N. Tsitsiklis, *Parallel and Distributed Computation: Numerical Methods*,
  Prentice Hall, 1989, §2.6.
* R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2nd ed., 2013,
  §5.6, §8.1.

## Tags

nonnegative matrix, weighted maximum norm, contraction, spectral radius
-/

@[expose] public section

/-! ### The factor `max_i (1 − 1/w_i)` -/

/-- The factor `max_i (1 − 1/w_i)` of a strictly positive vector on a finite type is below one
(it is `0` on an empty type). -/
theorem Real.iSup_one_sub_one_div_lt_one {ι : Type*} [Finite ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ⨆ i, (1 - 1 / w i) < 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Real.iSup_of_isEmpty]
    exact one_pos
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => 1 - 1 / w i)
    rw [← hi]
    linarith [one_div_pos.mpr (hw i)]

/-- The factor `max_i (1 − 1/w_i)` is nonnegative when every `w_i ≥ 1`. -/
theorem Real.iSup_one_sub_one_div_nonneg {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    0 ≤ ⨆ i, (1 - 1 / w i) :=
  Real.iSup_nonneg fun i => by
    have : 1 / w i ≤ 1 := by rw [div_le_one (by linarith [hw i])]; exact hw i
    linarith

/-- The `w`-weighted max norm `max_i |y_i| / w_i` bounds every coordinate:
`|y_j| ≤ (max_i |y_i| / w_i) · w_j`. -/
theorem Real.abs_le_iSup_abs_div_mul {ι : Type*} [Finite ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (y : ι → ℝ) (j : ι) : |y j| ≤ (⨆ i, |y i| / w i) * w j := by
  have := le_ciSup (f := fun i => |y i| / w i) (Set.finite_range _).bddAbove j
  rwa [div_le_iff₀ (hw j)] at this

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {w : n → ℝ}

/-! ### The weight `w = 1 + A w` -/

omit [DecidableEq n] in
/-- A nonnegative solution of `w = 1 + A w` with `A ≥ 0` is at least one in every coordinate. -/
theorem one_le_of_eq_one_add_mulVec (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i = 1 + (A *ᵥ w) i) (i : n) : 1 ≤ w i := by
  rw [h i]
  linarith [mulVec_nonneg hA hw i]

omit [DecidableEq n] in
/-- **The contraction factor of the weight `w = 1 + A w`.** If `w` is strictly positive and solves
`w = 1 + A w`, then `A w ≤ c w` coordinatewise with `c = max_i (1 − 1/w_i)`. -/
theorem mulVec_le_iSup_mul_of_eq_one_add_mulVec (hw : ∀ i, 0 < w i)
    (h : ∀ i, w i = 1 + (A *ᵥ w) i) (i : n) :
    (A *ᵥ w) i ≤ (⨆ j, (1 - 1 / w j)) * w i := by
  have hle : 1 - 1 / w i ≤ ⨆ j, (1 - 1 / w j) :=
    le_ciSup (f := fun j => 1 - 1 / w j) (Set.finite_range _).bddAbove i
  have heq : (A *ᵥ w) i = (1 - 1 / w i) * w i := by
    rw [sub_mul, one_div, inv_mul_cancel₀ (hw i).ne', one_mul]
    linarith [h i]
  rw [heq]
  exact mul_le_mul_of_nonneg_right hle (hw i).le

/-! ### Contraction in the weighted max norm -/

/-- **Contraction of the powers in the weighted max norm.** If `A ≥ 0`, `w > 0` and `A w ≤ c w`
with `c ≥ 0`, then `max_i |(A^k y)_i| / w_i ≤ c^k · max_i |y_i| / w_i` for every `y` and `k`. -/
theorem iSup_abs_pow_mulVec_div_le (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) {c : ℝ}
    (hc : 0 ≤ c) (hAw : ∀ i, (A *ᵥ w) i ≤ c * w i) (y : n → ℝ) (k : ℕ) :
    ⨆ i, |((A ^ k) *ᵥ y) i| / w i ≤ c ^ k * ⨆ i, |y i| / w i := by
  set L := ⨆ i, |y i| / w i
  have hL : 0 ≤ L := Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hw i).le
  have hAw' : ∀ i, (A *ᵥ (L • w)) i ≤ c * (L • w) i := fun i => by
    rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith [hAw i]
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (pow_nonneg hc k) hL)
  rw [div_le_iff₀ (hw i)]
  have h := abs_pow_mulVec_le_pow_mul hA hc hAw' (y := y)
    (fun j => by rw [Pi.smul_apply, smul_eq_mul]; exact Real.abs_le_iSup_abs_div_mul hw y j) k i
  rw [Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- **Mixed powers contract with the one-step factor.** If `A ≥ 0`, `w > 0` and `A w ≤ c w` with
`0 ≤ c ≤ 1`, then for every assignment of exponents `k i ≥ 1` the map reading coordinate `i` of
`A^{k i} y` satisfies `max_i |(A^{k i} y)_i| / w_i ≤ c · max_i |y_i| / w_i`. -/
theorem iSup_abs_pow_apply_mulVec_div_le (hA : ∀ i j, 0 ≤ A i j) (hw : ∀ i, 0 < w i) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hAw : ∀ i, (A *ᵥ w) i ≤ c * w i) (k : n → ℕ)
    (hk : ∀ i, 1 ≤ k i) (y : n → ℝ) :
    ⨆ i, |((A ^ k i) *ᵥ y) i| / w i ≤ c * ⨆ i, |y i| / w i := by
  set L := ⨆ i, |y i| / w i
  have hL : 0 ≤ L := Real.iSup_nonneg fun i => div_nonneg (abs_nonneg _) (hw i).le
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hc0 hL)
  have h1 : |((A ^ k i) *ᵥ y) i| ≤ (⨆ j, |((A ^ k i) *ᵥ y) j| / w j) * w i :=
    Real.abs_le_iSup_abs_div_mul hw _ i
  have h2 := iSup_abs_pow_mulVec_div_le hA hw hc0 hAw y (k i)
  have h3 : c ^ k i ≤ c := pow_le_of_le_one hc0 hc1 (by have := hk i; omega)
  rw [div_le_iff₀ (hw i)]
  have h4 : c ^ k i * L ≤ c * L := mul_le_mul_of_nonneg_right h3 hL
  nlinarith [(hw i).le]

/-! ### Subcriticality as a weighted max-norm contraction -/

/-- **`ρ(A) < 1` is a strict weighted contraction.** For an entrywise nonnegative `A` on a
nonempty finite type, `ρ(A) < 1` if and only if some strictly positive `w` has `A w < w`
coordinatewise. In the forward direction `w` is taken to be the solution of `w = 1 + A w`, which
`A` contracts by the factor `max_i (1 − 1/w_i)` (`Matrix.mulVec_le_iSup_mul_of_eq_one_add_mulVec`).
-/
theorem spectralRadius_lt_one_iff_exists_mulVec_lt [Nonempty n] (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
      ∃ w : n → ℝ, (∀ i, 0 < w i) ∧ ∀ i, (A *ᵥ w) i < w i := by
  refine ⟨fun h => ?_, fun ⟨w, hw, hlt⟩ =>
    spectralRadius_lt_one_of_pow_mulVec_lt hA hw one_pos (by simpa using hlt)⟩
  obtain ⟨w, hw0, hweq⟩ := (spectralRadius_lt_one_iff_exists_affine hA).1 h
  have hw1 := one_le_of_eq_one_add_mulVec hA hw0 hweq
  exact ⟨w, fun i => one_pos.trans_le (hw1 i), fun i => by linarith [hweq i]⟩

end Matrix

namespace Matrix

/-- A vector `u ≥ A u` is nonnegative when `A ≥ 0` has radius below one. -/
theorem nonneg_of_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : A.realRadius < 1) {u : V → ℝ} (hu : A *ᵥ u ≤ u) : 0 ≤ u := by
  have hmono : ∀ {x y : V → ℝ}, x ≤ y → A *ᵥ x ≤ A *ᵥ y := fun hxy i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)
  have hpow : ∀ n : ℕ, (A ^ n) *ᵥ u ≤ u := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mulVec]
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact (hmono ih).trans hu
  exact fun i => le_of_tendsto' (tendsto_pow_mulVec_zero_of_summable
    (summable_pow_apply_of_realRadius_lt_one hρ) u i) fun n => hpow n i

open Filter Topology

/-! ### Perturbed linear systems -/

/-- **A strict supersolution bounds the solutions of a perturbed system** (the maximum-ratio
argument). Let `A ≥ 0`, `w > 0` on a finite set `E` with `Σ_{j∈E} A i j·w j ≤ w i − δ` on `E`,
`δ > 0`. If `e i = Σ_{j∈E} A i j·e j + r i` on `E` and `|r| ≤ B` on `E`, then
`|e i| ≤ (B/δ)·w i` on `E`. -/
theorem abs_le_div_mul_of_supersolution {V : Type*} {E : Finset V} {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {w : V → ℝ} (hw : ∀ i ∈ E, 0 < w i) {δ : ℝ} (hδ : 0 < δ)
    (hsup : ∀ i ∈ E, ∑ j ∈ E, A i j * w j ≤ w i - δ) {e r : V → ℝ}
    (heq : ∀ i ∈ E, e i = ∑ j ∈ E, A i j * e j + r i) {B : ℝ} (hB : ∀ i ∈ E, |r i| ≤ B) :
    ∀ i ∈ E, |e i| ≤ B / δ * w i := by
  intro i hi
  obtain ⟨k, hk, hmax⟩ := E.exists_max_image (fun j => |e j| / w j) ⟨i, hi⟩
  set c := |e k| / w k with hc
  have hle : ∀ j ∈ E, |e j| ≤ c * w j := fun j hj => by
    have := hmax j hj
    rwa [div_le_iff₀ (hw j hj)] at this
  have hck : c * w k = |e k| := by rw [hc, div_mul_cancel₀ _ (hw k hk).ne']
  have h1 : |e k| ≤ c * (w k - δ) + B := by
    calc |e k| = |∑ j ∈ E, A k j * e j + r k| := by rw [← heq k hk]
      _ ≤ |∑ j ∈ E, A k j * e j| + |r k| := abs_add_le _ _
      _ ≤ ∑ j ∈ E, A k j * (c * w j) + B := by
          refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j hj => ?_)) (hB k hk)
          rw [abs_mul, abs_of_nonneg (hA k j)]
          exact mul_le_mul_of_nonneg_left (hle j hj) (hA k j)
      _ = c * ∑ j ∈ E, A k j * w j + B := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ c * (w k - δ) + B := by
          have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) (hw k hk).le
          exact add_le_add_left (mul_le_mul_of_nonneg_left (hsup k hk) hc0) _
  have hcδ : c ≤ B / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  exact (hle i hi).trans (mul_le_mul_of_nonneg_right hcδ (hw i hi).le)

/-- **A vanishing residual forces vanishing solutions below spectral radius one.** Let `E` be a set
of indices and `A_t` matrices, eventually nonnegative on `E × E`, converging there to `A'`, whose
block on `E` has spectral radius below one. If vectors `e_t` are such that
`e_t(i) − Σ_{j ∈ E} A_t(i, j)·e_t(j)` tends to zero at every `i ∈ E`, then `e_t(i)` tends to zero
at every `i ∈ E`. -/
theorem tendsto_zero_of_tendsto_sub_sum_mul {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset V} {ι : Type*} {l : Filter ι} {A : ι → Matrix V V ℝ} {A' : Matrix V V ℝ}
    (hA : ∀ᶠ t in l, ∀ i ∈ E, ∀ j ∈ E, 0 ≤ A t i j)
    (hlim : ∀ i ∈ E, ∀ j ∈ E, Tendsto (fun t => A t i j) l (𝓝 (A' i j)))
    (hρ : spectralRadius ℂ ((A'.blockOn (E : Set V)).map Complex.ofReal) < 1) {e : ι → V → ℝ}
    (he : ∀ i ∈ E, Tendsto (fun t => e t i - ∑ j ∈ E, A t i j * e t j) l (𝓝 0)) {i : V}
    (hi : i ∈ E) : Tendsto (fun t => e t i) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hBnn : ∀ i j, 0 ≤ A'.blockOn (E : Set V) i j :=
    Matrix.blockOn_nonneg_of_nonneg_on fun i hi j hj =>
      ge_of_tendsto (hlim i hi j hj) (hA.mono fun t ht => ht i hi j hj)
  -- a strict supersolution on `E`
  set w := (A'.blockOn (E : Set V)).neumannSolve (fun _ => 1) with hwdef
  have hwaff := Matrix.neumannSolve_affine hρ (fun _ => (1 : ℝ))
  have hw1 : ∀ i, 1 ≤ w i := fun i => by
    have h := congrFun hwaff i
    rw [Pi.add_apply] at h
    have h0 : 0 ≤ (A'.blockOn (E : Set V) *ᵥ w) i := Finset.sum_nonneg fun j _ =>
      mul_nonneg (hBnn i j) (Matrix.neumannSolve_nonneg hBnn (fun _ => zero_le_one) j)
    rw [← hwdef] at h
    linarith
  have hwE : ∀ i ∈ E, ∑ j ∈ E, A' i j * w j = w i - 1 := fun i hi => by
    have h := congrFun hwaff i
    rw [Pi.add_apply, ← hwdef, Matrix.blockOn_mulVec_apply_of_mem A' E w hi] at h
    linarith
  have hsupt : ∀ᶠ t in l, ∀ i ∈ E, ∑ j ∈ E, A t i j * w j ≤ w i - 1 / 2 := by
    refine (Filter.eventually_all_finset E).2 fun i hi => ?_
    have h : Tendsto (fun t => ∑ j ∈ E, A t i j * w j) l (𝓝 (∑ j ∈ E, A' i j * w j)) :=
      tendsto_finsetSum _ fun j hj => (hlim i hi j hj).mul_const _
    rw [hwE i hi] at h
    exact (h.eventually (eventually_lt_nhds (by linarith : w i - 1 < w i - 1 / 2))).mono
      fun _ h => h.le
  set r : ι → V → ℝ := fun t i => e t i - ∑ j ∈ E, A t i j * e t j with hrdef
  have hB : Tendsto (fun t => ∑ i ∈ E, |r t i|) l (𝓝 0) := by
    simpa using tendsto_finsetSum E fun i hi => (he i hi).abs
  have hbd : ∀ᶠ t in l, |e t i| ≤ (∑ j ∈ E, |r t j|) / (1 / 2) * w i := by
    filter_upwards [hA, hsupt] with t h1 h2
    have hsum : ∀ (x : V → ℝ), ∀ k ∈ E, ∑ j ∈ E, (A t).blockOn (E : Set V) k j * x j =
        ∑ j ∈ E, A t k j * x j := fun x k hk => Finset.sum_congr rfl fun j hj => by
      rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hj)]
    refine Matrix.abs_le_div_mul_of_supersolution (A := (A t).blockOn (E : Set V))
      (Matrix.blockOn_nonneg_of_nonneg_on h1) (fun k _ => lt_of_lt_of_le one_pos (hw1 k))
      (by norm_num) (fun k hk => by rw [hsum w k hk]; exact h2 k hk) (e := e t) (r := r t)
      (fun k hk => by rw [hsum (e t) k hk]; simp only [hrdef]; ring)
      (fun k hk => Finset.single_le_sum (f := fun j => |r t j|)
        (fun _ _ => abs_nonneg _) hk) i hi
  have hlim0 : Tendsto (fun t => (∑ j ∈ E, |r t j|) / (1 / 2) * w i) l (𝓝 0) := by
    simpa using (hB.div_const (1 / 2)).mul_const (w i)
  exact squeeze_zero_norm' (hbd.mono fun t h => by rwa [Real.norm_eq_abs]) hlim0

end Matrix

/-! ### A contraction from a spectral radius below one -/

namespace DepthTail

open scoped Matrix

/-- **A strict weighted contraction with a ratio.** A nonnegative matrix `D` of spectral radius
below one has a positive vector `h` and `q < 1` with `D h ≤ q h`. -/
theorem exists_contraction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Matrix V V ℝ} (hD : ∀ i j, 0 ≤ D i j)
    (hρ : spectralRadius ℂ (D.map Complex.ofReal) < 1) :
    ∃ (h : V → ℝ) (q : ℝ), (∀ i, 0 < h i) ∧ 0 ≤ q ∧ q < 1 ∧ ∀ i, (D *ᵥ h) i ≤ q * h i := by
  obtain ⟨h, hh, hlt⟩ := (Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt hD).1 hρ
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => (D *ᵥ h) i / h i)
    Finset.univ_nonempty
  refine ⟨h, (D *ᵥ h) i0 / h i0, hh, ?_, (div_lt_one (hh i0)).2 (hlt i0), fun i => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hD i0 j) (hh j).le) (hh i0).le
  · have := hi0 i (Finset.mem_univ i)
    rwa [div_le_iff₀ (hh i)] at this

end DepthTail
