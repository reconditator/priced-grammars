/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar Bregman divergences and their centroids

For a function `φ : ℝ → ℝ` with derivative `φ'`, the **Bregman divergence**
`D_φ(x, y) = φ(x) − φ(y) − φ'(y)·(x − y)` is the gap between `φ` and its tangent line at `y`,
evaluated at `x`. It is nonnegative when `φ` is convex and positive off the diagonal when `φ` is
strictly convex. For coefficients `m_i` of total mass `n` and points `y_i`, the two weighted
objectives have exact **offset identities** (Banerjee–Merugu–Dhillon–Ghosh):

* the *right centroid*: `Σ_i m_i·D(y_i, z) = Σ_i m_i·D(y_i, ȳ) + n·D(ȳ, z)`, where
  `n·ȳ = Σ_i m_i·y_i` is the weighted arithmetic mean, whatever `φ`;
* the *left centroid*: `Σ_i m_i·D(x, y_i) = Σ_i m_i·D(c, y_i) + n·D(x, c)`, where
  `n·φ'(c) = Σ_i m_i·φ'(y_i)`, i.e. `c` is the `φ'`-mean of the points.

So each centroid minimises its objective, uniquely when `φ` is strictly convex. The
**Itakura–Saito divergence** `IS(x, y) = x/y − log(x/y) − 1` is the Bregman divergence of
`−log` on the positive reals; its left centroid is the weighted **harmonic mean**
`c = n / Σ_i m_i/y_i`.

## Main definitions

* `InformationTheory.bregmanDiv φ φ' x y` — the Bregman divergence `φ x − φ y − φ' y·(x − y)`.
* `InformationTheory.itakuraSaitoFun t` — `t − log t − 1`, so that `IS(x, y)` is
  `itakuraSaitoFun (x / y)`.

## Main results

* `InformationTheory.bregmanDiv_nonneg`, `InformationTheory.bregmanDiv_pos` — nonnegativity for a
  convex `φ` and positivity off the diagonal for a strictly convex `φ`, on a convex set, with
  `φ'` a derivative at the base point.
* `InformationTheory.sum_mul_bregmanDiv_right_eq_add` — the right-centroid offset identity;
  `InformationTheory.sum_mul_bregmanDiv_right_le`, `InformationTheory.sum_mul_bregmanDiv_right_lt`
  — the weighted arithmetic mean minimises, uniquely under strict convexity.
* `InformationTheory.sum_mul_bregmanDiv_left_eq_add` — the left-centroid offset identity;
  `InformationTheory.sum_mul_bregmanDiv_left_le`, `InformationTheory.sum_mul_bregmanDiv_left_lt` —
  the `φ'`-mean minimises, uniquely under strict convexity.
* `InformationTheory.bregmanDiv_neg_log` — the Bregman divergence of `−log` is Itakura–Saito.
* `InformationTheory.itakuraSaitoFun_nonneg`, `InformationTheory.itakuraSaitoFun_pos`,
  `InformationTheory.itakuraSaitoFun_eq_zero_iff` — at a positive ratio `IS ≥ 0`, with equality only
  on the diagonal.
* `InformationTheory.sum_mul_itakuraSaitoFun_div_eq_add`,
  `InformationTheory.sum_mul_itakuraSaitoFun_div_le`,
  `InformationTheory.sum_mul_itakuraSaitoFun_div_lt` — at positive points, the Itakura–Saito left
  centroid is the weighted harmonic mean, the unique positive minimiser.

## Modeling decisions

* The derivative is passed as a separate function `φ'`. The offset identities are pure algebra
  and hold for any `φ'`; only the inequalities ask that `φ' y` be the derivative of `φ` at the
  base point `y` (`HasDerivAt φ (φ' y) y`) and that `φ` be convex on a convex set containing the
  points.
* Sums run over a `Finset`; the coefficients `m_i` are real, and only the inequalities ask the total
  mass `n` to be nonnegative (positive for the strict forms). The identities need no sign on the
  individual coefficients.
* The Itakura–Saito divergence is written through the one-variable function `itakuraSaitoFun`
  applied to the ratio `x / y`, as Mathlib writes the Kullback–Leibler divergence through
  `InformationTheory.klFun`.

## Scope

* Scalar divergences only: no vector-valued Bregman divergence, no gradient form.
* The centroid is characterised by its defining equation (`n·ȳ = Σ m_i y_i`,
  `n·φ'(c) = Σ m_i φ'(y_i)`); existence of a left centroid (invertibility of `φ'`) is not proved.
  For Itakura–Saito, at positive points `w_i`, the centroid `c⋆ > 0` is characterised by
  `c⋆·Σ m_i / w_i = n` (a weighted harmonic mean), taken as a hypothesis; no statement
  constructs it.

## References

* A. Banerjee, S. Merugu, I. S. Dhillon and J. Ghosh, *Clustering with Bregman divergences*,
  J. Mach. Learn. Res. 6 (2005), 1705–1749, Proposition 1.
* F. Nielsen and R. Nock, *Sided and symmetrized Bregman centroids*, IEEE Trans. Inform. Theory
  55 (2009), 2882–2904.
* F. Itakura and S. Saito, *Analysis synthesis telephony based on the maximum likelihood
  method*, Proc. 6th International Congress on Acoustics, Tokyo, 1968.

## Tags

Bregman divergence, centroid, Itakura–Saito divergence, harmonic mean
-/

@[expose] public section

open Finset

namespace InformationTheory

/-! ### The Bregman divergence -/

/-- **The Bregman divergence** of `φ` (with derivative `φ'`) at `x` with base point `y`:
`D_φ(x, y) = φ x − φ y − φ' y·(x − y)`, the gap at `x` between `φ` and its tangent line at `y`. -/
noncomputable def bregmanDiv (φ φ' : ℝ → ℝ) (x y : ℝ) : ℝ := φ x - φ y - φ' y * (x - y)

variable {φ φ' : ℝ → ℝ}

@[simp] theorem bregmanDiv_self (x : ℝ) : bregmanDiv φ φ' x x = 0 := by
  simp [bregmanDiv]

/-- **Nonnegativity.** For `φ` convex on a convex set `S` containing `x` and `y`, with `φ' y` the
derivative of `φ` at `y`, the Bregman divergence `D_φ(x, y)` is nonnegative. -/
theorem bregmanDiv_nonneg {S : Set ℝ} (hφ : ConvexOn ℝ S φ) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hd : HasDerivAt φ (φ' y) y) : 0 ≤ bregmanDiv φ φ' x y := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hφ.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at h
    simp only [bregmanDiv]
    nlinarith
  · simp
  · have h := hφ.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    simp only [bregmanDiv]
    nlinarith

/-- **Positivity off the diagonal.** For `φ` strictly convex on a convex set `S` containing `x`
and `y`, with `φ' y` the derivative of `φ` at `y`, `D_φ(x, y) > 0` whenever `x ≠ y`. -/
theorem bregmanDiv_pos {S : Set ℝ} (hφ : StrictConvexOn ℝ S φ) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (hd : HasDerivAt φ (φ' y) y) (hxy : x ≠ y) : 0 < bregmanDiv φ φ' x y := by
  rcases hxy.lt_or_gt with hxy | hxy
  · have h := hφ.slope_lt_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hxy)] at h
    simp only [bregmanDiv]
    nlinarith
  · have h := hφ.lt_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hxy)] at h
    simp only [bregmanDiv]
    nlinarith

/-! ### The right centroid: the weighted arithmetic mean -/

variable {ι : Type*} {s : Finset ι} {m y : ι → ℝ} {n : ℝ}

/-- **The right-centroid offset identity.** For coefficients `m` of total mass `n` and a point `ȳ`
with `n·ȳ = Σ_i m_i·y_i`, for every `z`:
`Σ_i m_i·D(y_i, z) = Σ_i m_i·D(y_i, ȳ) + n·D(ȳ, z)`. No hypothesis on `φ` is needed. -/
theorem sum_mul_bregmanDiv_right_eq_add {ybar : ℝ} (hmn : ∑ i ∈ s, m i = n)
    (hmean : n * ybar = ∑ i ∈ s, m i * y i) (z : ℝ) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) z
      = ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) ybar + n * bregmanDiv φ φ' ybar z := by
  have key : ∀ i ∈ s, m i * bregmanDiv φ φ' (y i) z
      = m i * bregmanDiv φ φ' (y i) ybar
        + (m i * (φ ybar - φ z + φ' z * z - φ' ybar * ybar)
          + (m i * y i) * (φ' ybar - φ' z)) := fun i _ => by
    simp only [bregmanDiv]; ring
  rw [sum_congr rfl key, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hmn, ← hmean]
  simp only [bregmanDiv]
  ring

/-- **The weighted arithmetic mean minimises the right objective.** For `φ` convex on a convex
set `S` containing `ȳ` and `z`, `φ' z` the derivative of `φ` at `z`, and nonnegative total
mass `n`. -/
theorem sum_mul_bregmanDiv_right_le {S : Set ℝ} (hφ : ConvexOn ℝ S φ) {ybar z : ℝ}
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 ≤ n) (hmean : n * ybar = ∑ i ∈ s, m i * y i)
    (hybar : ybar ∈ S) (hz : z ∈ S) (hd : HasDerivAt φ (φ' z) z) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) ybar ≤ ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) z := by
  rw [sum_mul_bregmanDiv_right_eq_add hmn hmean z]
  exact le_add_of_nonneg_right (mul_nonneg hn (bregmanDiv_nonneg hφ hybar hz hd))

/-- **Uniqueness of the right centroid.** Under strict convexity and positive total mass, every
`z ≠ ȳ` gives a strictly larger right objective. Here `ȳ` is the weighted arithmetic mean, the
strict convexity is on a convex set containing `ȳ` and `z`, and `φ' z` is the derivative of `φ` at
`z`. -/
theorem sum_mul_bregmanDiv_right_lt {S : Set ℝ} (hφ : StrictConvexOn ℝ S φ) {ybar z : ℝ}
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 < n) (hmean : n * ybar = ∑ i ∈ s, m i * y i)
    (hybar : ybar ∈ S) (hz : z ∈ S) (hd : HasDerivAt φ (φ' z) z) (hne : ybar ≠ z) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) ybar < ∑ i ∈ s, m i * bregmanDiv φ φ' (y i) z := by
  rw [sum_mul_bregmanDiv_right_eq_add hmn hmean z]
  exact lt_add_of_pos_right _ (mul_pos hn (bregmanDiv_pos hφ hybar hz hd hne))

/-! ### The left centroid: the `φ'`-mean -/

/-- **The left-centroid offset identity.** For coefficients `m` of total mass `n` and a point `c`
with `n·φ'(c) = Σ_i m_i·φ'(y_i)`, for every `x`:
`Σ_i m_i·D(x, y_i) = Σ_i m_i·D(c, y_i) + n·D(x, c)`. No hypothesis on `φ` is needed. -/
theorem sum_mul_bregmanDiv_left_eq_add {c : ℝ} (hmn : ∑ i ∈ s, m i = n)
    (hc : n * φ' c = ∑ i ∈ s, m i * φ' (y i)) (x : ℝ) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' x (y i)
      = ∑ i ∈ s, m i * bregmanDiv φ φ' c (y i) + n * bregmanDiv φ φ' x c := by
  have key : ∀ i ∈ s, m i * bregmanDiv φ φ' x (y i)
      = m i * bregmanDiv φ φ' c (y i)
        + (m i * (φ x - φ c) - (m i * φ' (y i)) * (x - c)) := fun i _ => by
    simp only [bregmanDiv]; ring
  rw [sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hmn, ← hc]
  simp only [bregmanDiv]
  ring

/-- **The `φ'`-mean minimises the left objective.** For `φ` convex on a convex set `S`
containing `x` and `c`, `φ' c` the derivative of `φ` at `c`, and nonnegative total mass `n`. -/
theorem sum_mul_bregmanDiv_left_le {S : Set ℝ} (hφ : ConvexOn ℝ S φ) {c x : ℝ}
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 ≤ n) (hc : n * φ' c = ∑ i ∈ s, m i * φ' (y i))
    (hcS : c ∈ S) (hx : x ∈ S) (hd : HasDerivAt φ (φ' c) c) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' c (y i) ≤ ∑ i ∈ s, m i * bregmanDiv φ φ' x (y i) := by
  rw [sum_mul_bregmanDiv_left_eq_add hmn hc x]
  exact le_add_of_nonneg_right (mul_nonneg hn (bregmanDiv_nonneg hφ hx hcS hd))

/-- **Uniqueness of the left centroid.** Under strict convexity and positive total mass, every
`x ≠ c` gives a strictly larger left objective. Here `c` is the `φ'`-mean of the points, the strict
convexity is on a convex set containing `c` and `x`, and `φ' c` is the derivative of `φ` at `c`. -/
theorem sum_mul_bregmanDiv_left_lt {S : Set ℝ} (hφ : StrictConvexOn ℝ S φ) {c x : ℝ}
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 < n) (hc : n * φ' c = ∑ i ∈ s, m i * φ' (y i))
    (hcS : c ∈ S) (hx : x ∈ S) (hd : HasDerivAt φ (φ' c) c) (hne : x ≠ c) :
    ∑ i ∈ s, m i * bregmanDiv φ φ' c (y i) < ∑ i ∈ s, m i * bregmanDiv φ φ' x (y i) := by
  rw [sum_mul_bregmanDiv_left_eq_add hmn hc x]
  exact lt_add_of_pos_right _ (mul_pos hn (bregmanDiv_pos hφ hx hcS hd hne))

/-! ### The Itakura–Saito divergence -/

/-- The generator of the **Itakura–Saito divergence**: `t − log t − 1`. The divergence of `x` from
`y` is `itakuraSaitoFun (x / y) = x/y − log(x/y) − 1`. JUNK VALUE: `-1` at `t = 0`, and
`t − log (−t) − 1` at `t < 0`. -/
noncomputable def itakuraSaitoFun (t : ℝ) : ℝ := t - Real.log t - 1

@[simp] theorem itakuraSaitoFun_one : itakuraSaitoFun 1 = 0 := by
  simp [itakuraSaitoFun]

/-- The Itakura–Saito divergence is nonnegative at a positive ratio. -/
theorem itakuraSaitoFun_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ itakuraSaitoFun t := by
  have := Real.log_le_sub_one_of_pos ht
  simp only [itakuraSaitoFun]
  linarith

/-- The Itakura–Saito divergence is positive at a positive ratio other than `1`. -/
theorem itakuraSaitoFun_pos {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : 0 < itakuraSaitoFun t := by
  have := Real.log_lt_sub_one_of_pos ht h1
  simp only [itakuraSaitoFun]
  linarith

/-- At a positive ratio the Itakura–Saito divergence vanishes exactly at `1`. -/
theorem itakuraSaitoFun_eq_zero_iff {t : ℝ} (ht : 0 < t) : itakuraSaitoFun t = 0 ↔ t = 1 :=
  ⟨fun h => by_contra fun h1 => (itakuraSaitoFun_pos ht h1).ne' h, fun h => h ▸ itakuraSaitoFun_one⟩

/-- **Itakura–Saito is the Bregman divergence of `−log`**: for `x, y > 0`,
`D_{−log}(x, y) = x/y − log(x/y) − 1`. -/
theorem bregmanDiv_neg_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bregmanDiv (fun t => -Real.log t) (fun t => -t⁻¹) x y = itakuraSaitoFun (x / y) := by
  simp only [bregmanDiv, itakuraSaitoFun, Real.log_div hx.ne' hy.ne']
  field_simp
  ring

/-- **The Itakura–Saito centroid identity.** For positive points `w_i`, coefficients `m` of total
mass `n`, and `c⋆ > 0` with `c⋆·Σ_i m_i/w_i = n` — the weighted harmonic mean
`c⋆ = n / Σ_i m_i/w_i` — every `c > 0` satisfies
`Σ_i m_i·IS(c, w_i) = Σ_i m_i·IS(c⋆, w_i) + n·IS(c, c⋆)`. It is the left-centroid identity of
`−log`. -/
theorem sum_mul_itakuraSaitoFun_div_eq_add {w : ι → ℝ} {c cs : ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hmn : ∑ i ∈ s, m i = n) (hc : 0 < c) (hcs : 0 < cs) (hcsD : cs * ∑ i ∈ s, m i / w i = n) :
    ∑ i ∈ s, m i * itakuraSaitoFun (c / w i)
      = ∑ i ∈ s, m i * itakuraSaitoFun (cs / w i) + n * itakuraSaitoFun (c / cs) := by
  have hφ' : n * (fun t : ℝ => -t⁻¹) cs = ∑ i ∈ s, m i * (fun t : ℝ => -t⁻¹) (w i) := by
    simp only [mul_neg, sum_neg_distrib, neg_inj, ← div_eq_mul_inv, ← hcsD]
    field_simp
  have h := sum_mul_bregmanDiv_left_eq_add (φ := fun t => -Real.log t)
    (φ' := fun t => -t⁻¹) (y := w) hmn hφ' c
  have e : ∀ x, 0 < x → ∑ i ∈ s, m i * bregmanDiv (fun t => -Real.log t) (fun t => -t⁻¹) x (w i)
      = ∑ i ∈ s, m i * itakuraSaitoFun (x / w i) := fun x hx =>
    sum_congr rfl fun i hi => by rw [bregmanDiv_neg_log hx (hw i hi)]
  rwa [e c hc, e cs hcs, bregmanDiv_neg_log hc hcs] at h

/-- **The weighted harmonic mean minimises the Itakura–Saito objective** over `c > 0` (positive
points, nonnegative total mass). -/
theorem sum_mul_itakuraSaitoFun_div_le {w : ι → ℝ} {c cs : ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 ≤ n) (hc : 0 < c) (hcs : 0 < cs)
    (hcsD : cs * ∑ i ∈ s, m i / w i = n) :
    ∑ i ∈ s, m i * itakuraSaitoFun (cs / w i) ≤ ∑ i ∈ s, m i * itakuraSaitoFun (c / w i) := by
  rw [sum_mul_itakuraSaitoFun_div_eq_add hw hmn hc hcs hcsD]
  exact le_add_of_nonneg_right (mul_nonneg hn (itakuraSaitoFun_nonneg (div_pos hc hcs)))

/-- **Uniqueness**: at positive points `w_i`, with positive total mass and a positive weighted
harmonic mean, every `c > 0` other than the weighted harmonic mean gives a strictly larger
Itakura–Saito objective. -/
theorem sum_mul_itakuraSaitoFun_div_lt {w : ι → ℝ} {c cs : ℝ} (hw : ∀ i ∈ s, 0 < w i)
    (hmn : ∑ i ∈ s, m i = n) (hn : 0 < n) (hc : 0 < c) (hcs : 0 < cs)
    (hcsD : cs * ∑ i ∈ s, m i / w i = n) (hne : c ≠ cs) :
    ∑ i ∈ s, m i * itakuraSaitoFun (cs / w i) < ∑ i ∈ s, m i * itakuraSaitoFun (c / w i) := by
  rw [sum_mul_itakuraSaitoFun_div_eq_add hw hmn hc hcs hcsD]
  refine lt_add_of_pos_right _ (mul_pos hn (itakuraSaitoFun_pos (div_pos hc hcs) ?_))
  rwa [ne_eq, div_eq_one_iff_eq hcs.ne']

end InformationTheory
