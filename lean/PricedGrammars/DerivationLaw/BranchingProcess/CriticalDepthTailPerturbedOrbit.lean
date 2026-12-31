/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The perturbed Kolmogorov orbit

The estimate of the depth tail of a critical class that is driven by inputs from below. A monotone
self-map `Ĝ` of the cube `[0,1]^ι` (the complement map of a probabilistic system), controlled from
above by a nonnegative matrix `A` with bounded powers, with a Kolmogorov estimate `N · Ĝ^N(𝟙) → κ`,
is perturbed: a sequence `y_n` in the cube satisfies `Ĝ(y_n) ≤ y_{n+1} ≤ Ĝ(y_n) + ε_n` with `ε_n`
geometrically small, and starts above `Ĝ^j(𝟙)` for some `j`. Then `n · y_n → κ` as well.

## Main results

* `DepthTail.ComplementLike` — the five properties of `Ĝ` and `A` the argument uses.
* `DepthTail.ComplementLike.iterate_le_and_le_add` — `Ĝ^k(y_m) ≤ y_{m+k}` and
  `y_{m+k} ≤ Ĝ^k(y_m) + accum A ε m k`; the accumulated term is at most `c K r^m/(1 − r)` when
  `0 ≤ ε_n ≤ K r^n` with `0 < r < 1`, `c` bounding the row sums of the powers of `A`
  (`ComplementLike.accum_le`).
* `DepthTail.ComplementLike.tendsto_mul_perturbed` — the perturbed Kolmogorov estimate:
  `n • y_n → κ`.

## Modeling decisions

* The map `Ĝ` and the matrix `A` are abstract: the properties used are monotonicity on the cube,
  `Ĝ(y + e) ≤ Ĝ(y) + A e` (the first-order bound of a convex system), and bounded row sums of the
  powers of `A`.
* The shift `m(n) = ⌈2 log n / log (1/r)⌉` is replaced by any shift sequence with
  `m(n)/n → 0` and `n r^{m(n)} → 0`, whose existence is proved.

## Scope

General mathematics on `ι → ℝ`; no grammar appears. No instance of `ComplementLike` from a
grammar or polynomial system is built here.

## Tags

Kolmogorov estimate, critical branching, perturbed orbit, depth tail
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.DepthTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The properties of a self-map `G` of the cube and a matrix `A` used by the perturbed estimate:
`G` preserves and is monotone on the cube, `G (y + e) ≤ G y + A e` for `e ≥ 0` with `y` and `y + e`
in the cube, `A ≥ 0`, and the row sums of the powers of `A` are bounded. -/
structure ComplementLike (G : (ι → ℝ) → ι → ℝ) (A : Matrix ι ι ℝ) : Prop where
  mapsTo : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, G y ∈ Set.Icc (0 : ι → ℝ) 1
  mono : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, ∀ y' ∈ Set.Icc (0 : ι → ℝ) 1, y ≤ y' → G y ≤ G y'
  lip : ∀ y ∈ Set.Icc (0 : ι → ℝ) 1, ∀ e : ι → ℝ, 0 ≤ e → y + e ∈ Set.Icc (0 : ι → ℝ) 1 →
    G (y + e) ≤ G y + A *ᵥ e
  nonneg : ∀ i j, 0 ≤ A i j
  bdd : ∃ c : ℝ, ∀ (k : ℕ) (i : ι), ∑ j, (A ^ k) i j ≤ c

namespace ComplementLike

variable {G : (ι → ℝ) → ι → ℝ} {A : Matrix ι ι ℝ}

theorem iterate_mem (h : ComplementLike G A) {y : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1)
    (k : ℕ) : G^[k] y ∈ Set.Icc (0 : ι → ℝ) 1 := by
  induction k with
  | zero => exact hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.mapsTo _ ih

theorem iterate_mono (h : ComplementLike G A) {y y' : ι → ℝ} (hy : y ∈ Set.Icc (0 : ι → ℝ) 1)
    (hy' : y' ∈ Set.Icc (0 : ι → ℝ) 1) (hle : y ≤ y') (k : ℕ) : G^[k] y ≤ G^[k] y' := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.mono _ (h.iterate_mem hy k) _ (h.iterate_mem hy' k) ih

theorem mulVec_mono (h : ComplementLike G A) (k : ℕ) {x x' : ι → ℝ} (hx : x ≤ x') :
    (A ^ k) *ᵥ x ≤ (A ^ k) *ᵥ x' := by
  have hA : ∀ i j, 0 ≤ (A ^ k) i j := by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (h.nonneg l j)
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hA i j)

/-- A power of `A` applied to a vector `x` with `0 ≤ x ≤ b` is bounded by `c · b`, where `c` bounds
the row sums of every power of `A`. Here `Ĝ` and `A` have the five properties of `ComplementLike`.
-/
theorem pow_mulVec_le (h : ComplementLike G A) {c : ℝ}
    (hc : ∀ (k : ℕ) (i : ι), ∑ j, (A ^ k) i j ≤ c) (k : ℕ) {x : ι → ℝ} {b : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ j, x j ≤ b) (i : ι) : ((A ^ k) *ᵥ x) i ≤ c * b := by
  have hA : ∀ i j, 0 ≤ (A ^ k) i j := by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (h.nonneg l j)
  have hb : 0 ≤ b := (hx0 i).trans (hx i)
  simp only [Matrix.mulVec, dotProduct]
  calc ∑ j, (A ^ k) i j * x j ≤ ∑ j, (A ^ k) i j * b :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j) (hA i j)
    _ = (∑ j, (A ^ k) i j) * b := by rw [Finset.sum_mul]
    _ ≤ c * b := mul_le_mul_of_nonneg_right (hc k i) hb

end ComplementLike

/-- The perturbation accumulated from time `m` over `k` steps: `Σ_{s<k} A^{k-1-s} ε_{m+s}`. -/
def accum (A : Matrix ι ι ℝ) (ε : ℕ → ι → ℝ) (m k : ℕ) : ι → ℝ :=
  ∑ s ∈ Finset.range k, (A ^ (k - 1 - s)) *ᵥ ε (m + s)

theorem accum_zero (A : Matrix ι ι ℝ) (ε : ℕ → ι → ℝ) (m : ℕ) : accum A ε m 0 = 0 := by
  simp [accum]

theorem accum_succ (A : Matrix ι ι ℝ) (ε : ℕ → ι → ℝ) (m k : ℕ) :
    accum A ε m (k + 1) = A *ᵥ accum A ε m k + ε (m + k) := by
  unfold accum
  rw [Finset.sum_range_succ, Matrix.mulVec_sum]
  have : ∀ s ∈ Finset.range k, (A ^ (k + 1 - 1 - s)) *ᵥ ε (m + s) =
      A *ᵥ ((A ^ (k - 1 - s)) *ᵥ ε (m + s)) := by
    intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    omega
  rw [Finset.sum_congr rfl this]
  simp

namespace ComplementLike

variable {G : (ι → ℝ) → ι → ℝ} {A : Matrix ι ι ℝ}

/-- The accumulated perturbation is bounded by `c K r^m / (1 − r)`. Here `Ĝ` and `A` have the five
properties of `ComplementLike`, `c` bounds the row sums of every power of `A`, `0 ≤ ε_n ≤ K r^n`,
`0 ≤ K` and `0 < r < 1`. -/
theorem accum_le (h : ComplementLike G A) {c : ℝ}
    (hc : ∀ (k : ℕ) (i : ι), ∑ j, (A ^ k) i j ≤ c) {ε : ℕ → ι → ℝ} {K r : ℝ}
    (hε0 : ∀ n, 0 ≤ ε n) (hK : 0 ≤ K) (hr0 : 0 < r) (hr1 : r < 1)
    (hεb : ∀ n j, ε n j ≤ K * r ^ n) (m k : ℕ) (i : ι) :
    accum A ε m k i ≤ c * K * r ^ m / (1 - r) := by
  have hc0 : 0 ≤ c := by
    have := hc 0 i
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    linarith
  have h1 : accum A ε m k i ≤ ∑ s ∈ Finset.range k, c * (K * r ^ (m + s)) := by
    unfold accum
    rw [Finset.sum_apply]
    exact Finset.sum_le_sum fun s _ => h.pow_mulVec_le hc _ (hε0 _) (hεb _) i
  have h2 : ∑ s ∈ Finset.range k, c * (K * r ^ (m + s)) =
      c * K * r ^ m * ∑ s ∈ Finset.range k, r ^ s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : ∑ s ∈ Finset.range k, r ^ s ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    linarith [pow_pos hr0 k]
  have h4 : 0 ≤ c * K * r ^ m := by positivity
  calc accum A ε m k i ≤ _ := h1
    _ = _ := h2
    _ ≤ c * K * r ^ m * (1 / (1 - r)) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

/-- One orbit step: from time `m`, `y_{m+k}` is between `Ĝ^k(y_m)` and `Ĝ^k(y_m)` plus the
accumulated perturbation. Here `Ĝ` and `A` have the five properties of `ComplementLike`, every `y_n`
lies in the cube and `Ĝ(y_n) ≤ y_{n+1} ≤ Ĝ(y_n) + ε_n`. -/
theorem iterate_le_and_le_add (h : ComplementLike G A) {y ε : ℕ → ι → ℝ}
    (hy : ∀ n, y n ∈ Set.Icc (0 : ι → ℝ) 1) (hlow : ∀ n, G (y n) ≤ y (n + 1))
    (hup : ∀ n, y (n + 1) ≤ G (y n) + ε n) (m k : ℕ) :
    G^[k] (y m) ≤ y (m + k) ∧ y (m + k) ≤ G^[k] (y m) + accum A ε m k := by
  induction k with
  | zero => simp [accum_zero]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set z := G^[k] (y m) with hz
    have hzm : z ∈ Set.Icc (0 : ι → ℝ) 1 := h.iterate_mem (hy m) k
    set e := y (m + k) - z with he
    have he0 : 0 ≤ e := sub_nonneg.2 ih1
    have hze : z + e = y (m + k) := by rw [he]; abel
    have hlip := h.lip z hzm e he0 (by rw [hze]; exact hy _)
    rw [hze] at hlip
    have heA : e ≤ accum A ε m k := by
      rw [he]; intro i; have := ih2 i; simp only [Pi.add_apply] at this
      simp only [Pi.sub_apply]; linarith
    have hAe : A *ᵥ e ≤ A *ᵥ accum A ε m k := by
      simpa using h.mulVec_mono 1 heA
    rw [show m + (k + 1) = (m + k) + 1 by ring, Function.iterate_succ_apply', accum_succ]
    constructor
    · exact (h.mono z hzm _ (hy _) ih1).trans (hlow _)
    · intro i
      have a1 := hup (m + k) i
      have a2 := hlip i
      have a3 := hAe i
      simp only [Pi.add_apply] at a1 a2 a3 ⊢
      linarith

end ComplementLike

theorem exists_shift {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ → ℕ, Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * r ^ m n) atTop (𝓝 0) := by
  have hL : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr1)
  set L := -Real.log r with hLdef
  refine ⟨fun n => ⌈2 * Real.log n / L⌉₊, ?_, ?_⟩
  · have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using this
      exact h'.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun n : ℕ => (2 / L) * (Real.log n / n) + 1 / n) atTop (𝓝 0) := by
      simpa using (hlog.const_mul (2 / L)).add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 ≤ Real.log n := Real.log_nonneg hn'
    have hc := (Nat.ceil_lt_add_one (a := 2 * Real.log n / L) (by positivity)).le
    rw [div_le_iff₀ (by linarith)]
    calc (⌈2 * Real.log n / L⌉₊ : ℝ) ≤ 2 * Real.log n / L + 1 := hc
      _ = (2 / L * (Real.log n / n) + 1 / n) * n := by field_simp
  · have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc := Nat.le_ceil (2 * Real.log n / L)
    have h1 : r ^ ⌈2 * Real.log n / L⌉₊ ≤ 1 / (n : ℝ) ^ 2 := by
      rw [← Real.exp_log hr0, ← Real.exp_nat_mul]
      have : (⌈2 * Real.log n / L⌉₊ : ℝ) * Real.log r ≤ -(2 * Real.log n) := by
        have h2 : 2 * Real.log n ≤ ⌈2 * Real.log n / L⌉₊ * L := by
          have := mul_le_mul_of_nonneg_right hc hL.le
          rwa [div_mul_cancel₀ _ hL.ne'] at this
        have h3 : (⌈2 * Real.log n / L⌉₊ : ℝ) * L =
            -((⌈2 * Real.log n / L⌉₊ : ℝ) * Real.log r) := by
          rw [hLdef]; ring
        linarith
      calc _ ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.2 this
        _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, show 2 * Real.log n = Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
          simp
    calc (n : ℝ) * r ^ ⌈2 * Real.log n / L⌉₊ ≤ n * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hn'.le
      _ = 1 / n := by field_simp


namespace ComplementLike

variable {G : (ι → ℝ) → ι → ℝ} {A : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem one_mem : (1 : ι → ℝ) ∈ Set.Icc (0 : ι → ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- **The perturbed Kolmogorov estimate** for a perturbed orbit. If `N • Ĝ^N(𝟙) → κ` and the orbit
`y_n` in the cube satisfies `Ĝ(y_n) ≤ y_{n+1} ≤ Ĝ(y_n) + ε_n` with `0 ≤ ε_n ≤ K r^n` coordinatewise
(`0 < r < 1`) and starts above `Ĝ^j(𝟙)`, then `n • y_n → κ`. Here `Ĝ` and `A` have the five
properties of `ComplementLike`. -/
theorem tendsto_mul_perturbed (h : ComplementLike G A) {κ : ι → ℝ}
    (hKol : Tendsto (fun N : ℕ => (N : ℝ) • G^[N] 1) atTop (𝓝 κ)) {y ε : ℕ → ι → ℝ} {K r : ℝ}
    {j : ℕ} (hy : ∀ n, y n ∈ Set.Icc (0 : ι → ℝ) 1) (hlow : ∀ n, G (y n) ≤ y (n + 1))
    (hup : ∀ n, y (n + 1) ≤ G (y n) + ε n) (hε0 : ∀ n, 0 ≤ ε n) (hK : 0 ≤ K) (hr0 : 0 < r)
    (hr1 : r < 1) (hεb : ∀ n i, ε n i ≤ K * r ^ n) (hj : G^[j] 1 ≤ y 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • y n) atTop (𝓝 κ) := by
  obtain ⟨c, hc⟩ := h.bdd
  obtain ⟨m, hm1, hm2⟩ := exists_shift hr0 hr1
  have hlowb : ∀ n, G^[n + j] 1 ≤ y n := by
    intro n
    induction n with
    | zero => simpa using hj
    | succ n ih =>
      rw [show n + 1 + j = (n + j) + 1 by ring, Function.iterate_succ_apply']
      exact (h.mono _ (h.iterate_mem one_mem _) _ (hy n) ih).trans (hlow n)
  have hupb : ∀ n, m n ≤ n → ∀ i, y n i ≤ G^[n - m n] 1 i + c * K * r ^ m n / (1 - r) := by
    intro n hn i
    have h1 := (h.iterate_le_and_le_add hy hlow hup (m n) (n - m n)).2 i
    rw [show m n + (n - m n) = n by omega] at h1
    have h2 : G^[n - m n] (y (m n)) i ≤ G^[n - m n] 1 i :=
      h.iterate_mono (hy _) one_mem (fun l => (hy (m n) |>.2) l) _ i
    have h3 := h.accum_le hc hε0 hK hr0 hr1 hεb (m n) (n - m n) i
    simp only [Pi.add_apply] at h1
    linarith
  rw [tendsto_pi_nhds]
  intro i
  have hKi : Tendsto (fun N : ℕ => (N : ℝ) * G^[N] 1 i) atTop (𝓝 (κ i)) := by
    have := (continuous_apply i).tendsto κ |>.comp hKol
    simpa [Function.comp_def] using this
  have hn0 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- lower side
  have hlowT : Tendsto (fun n : ℕ => (n : ℝ) / (n + j : ℕ) * ((n + j : ℕ) * G^[n + j] 1 i))
      atTop (𝓝 (κ i)) := by
    have hr : Tendsto (fun n : ℕ => (n : ℝ) / (n + j : ℕ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hn0
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).add h1
      have h3 := h2.inv₀ (by norm_num)
      have h3' : Tendsto (fun x : ℕ => (1 + (j : ℝ) / x)⁻¹) atTop (𝓝 1) := by simpa using h3
      refine h3'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have := hr.mul (hKi.comp (tendsto_add_atTop_nat j))
    simpa using this
  -- the shifted side
  have hmn : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0) := hm1
  have hNev : ∀ᶠ n : ℕ in atTop, m n ≤ n ∧ (n : ℝ) / 2 ≤ ((n - m n : ℕ) : ℝ) := by
    filter_upwards [hmn.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      eventually_gt_atTop 0] with n hn hn0'
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0'
    have : (m n : ℝ) ≤ n / 2 := by
      rw [div_lt_iff₀ hnr] at hn; linarith
    have hmle : m n ≤ n := by
      have : (m n : ℝ) ≤ n := by linarith
      exact_mod_cast this
    refine ⟨hmle, ?_⟩
    rw [Nat.cast_sub hmle]; linarith
  have hNtop : Tendsto (fun n : ℕ => n - m n) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' _ (hNev.mono fun n hn => hn.2) (hn0.atTop_div_const (by norm_num))
  have hupT : Tendsto (fun n : ℕ => (n : ℝ) / ((n - m n : ℕ) : ℝ) *
      (((n - m n : ℕ) : ℝ) * G^[n - m n] 1 i) + c * K / (1 - r) * ((n : ℝ) * r ^ m n))
      atTop (𝓝 (κ i)) := by
    have hr : Tendsto (fun n : ℕ => (n : ℝ) / ((n - m n : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => 1 - (m n : ℝ) / n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmn
      have h3 := h2.inv₀ (by norm_num)
      have h3' : Tendsto (fun x : ℕ => (1 - (m x : ℝ) / x)⁻¹) atTop (𝓝 1) := by simpa using h3
      refine h3'.congr' ?_
      filter_upwards [hNev, eventually_gt_atTop 0] with n hn hn0'
      have hnr : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hn.1]
      by_cases hz : (n : ℝ) - m n = 0
      · exfalso
        have := hn.2; rw [Nat.cast_sub hn.1] at this
        have hp : (0 : ℝ) < n := by positivity
        linarith
      · field_simp
    have h1 := hr.mul (hKi.comp hNtop)
    have h2 := (hm2.const_mul (c * K / (1 - r)))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hupT ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hnj : (0 : ℝ) < ((n + j : ℕ) : ℝ) := by positivity
    have : (n : ℝ) / (n + j : ℕ) * ((n + j : ℕ) * G^[n + j] 1 i) = n * G^[n + j] 1 i := by
      field_simp
    rw [this]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hlowb n i) hnr.le
  · filter_upwards [hNev, eventually_gt_atTop 0] with n hn hn0'
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0'
    have hNpos : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by
      have := hn.2; linarith
    have : (n : ℝ) / ((n - m n : ℕ) : ℝ) * (((n - m n : ℕ) : ℝ) * G^[n - m n] 1 i) =
        n * G^[n - m n] 1 i := by field_simp
    rw [this]
    simp only [Pi.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hupb n hn.1 i) hnr.le
    calc (n : ℝ) * y n i ≤ _ := this
      _ = _ := by ring

end ComplementLike

end PricedGrammars.DepthTail
