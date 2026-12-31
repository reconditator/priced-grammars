/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Linear recursions with a strict weighted contraction

For a nonnegative matrix `D` with a positive vector `h` and `q < 1` such that `D h ≤ q h` (a strict
weighted contraction, which exists exactly when `ρ(D) < 1`), a vector sequence with
`d_{n+1} = D d_n + ε_n` and `ε_n → 0` tends to zero, and a nonnegative sequence with
`z_{n+1} ≤ θ D z_n + c h` for `θ ≥ 0` with `θ q < 1` is bounded. These are the first two of the
three steps of the above-class recursion of the depth tail; the third assembles them.

## Main results

* `DepthTail.tendsto_zero_of_affine` — `d_{n+1} = D d_n + ε_n`, `ε_n → 0` give `d_n → 0`.
* `DepthTail.exists_bound_of_affine_le` — a nonnegative `z` with `z_{n+1} ≤ θ D z_n + c h` from some
  index on, `θ ≥ 0` and `θ q < 1`, is bounded by a multiple of `h`.
* `DepthTail.tendsto_smul_of_recursion` — `w_{n+1} = D w_n + b_n − e_n`, `n b_n → β`, `n e_n → 0`,
  `n w_n` bounded by a multiple of `h` and `L = D L + β` give `n w_n → L`.
* `DepthTail.exists_natCast_mul_le_of_contraction` — `w ≥ 0`, `w_{n+1} ≤ D w_n + b_n` and
  `n b_n` bounded above give `n w_n` bounded by a multiple of `h`.
* `DepthTail.tendsto_natCast_mul_zero_of_le_sq` — eventually `0 ≤ e_n ≤ c y_n²`, `0 ≤ y_n` and
  `n y_n ≤ S` give `n e_n → 0`.

## Modeling decisions

* The contraction is stated with a weight vector `h` and not with a norm, so that no operator norm
  is needed; the weighted supremum is tracked by a scalar `t` with `|d_n j| ≤ t h_j`.

## Scope

Real vectors on a finite index type, with the weighted contraction as a hypothesis; the
spectral-radius input is `Matrix.spectralRadius_lt_one_iff_exists_mulVec_lt`.

## Tags

linear recursion, weighted contraction, depth tail
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace DepthTail

variable {V : Type*} [Fintype V] {D : Matrix V V ℝ} {h : V → ℝ} {q : ℝ}

/-- A weighted bound passes through `D`: for `D ≥ 0` with `D h ≤ q h` and `t ≥ 0`, `|v| ≤ t h` gives
`|D v| ≤ q t h`. -/
theorem abs_mulVec_le (hD : ∀ i j, 0 ≤ D i j) (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) {t : ℝ}
    (ht : 0 ≤ t) {v : V → ℝ} (hv : ∀ j, |v j| ≤ t * h j) (i : V) :
    |(D *ᵥ v) i| ≤ q * t * h i := by
  have h1 : |(D *ᵥ v) i| ≤ ∑ j, D i j * |v j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hD i j)]
  have h2 : ∑ j, D i j * |v j| ≤ t * (D *ᵥ h) i := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hv j) (hD i j)
      linarith
  have h3 : t * (D *ᵥ h) i ≤ t * (q * h i) := mul_le_mul_of_nonneg_left (hDh i) ht
  calc |(D *ᵥ v) i| ≤ t * (q * h i) := h1.trans (h2.trans h3)
    _ = q * t * h i := by ring

/-- **A perturbed contraction recursion tends to zero**: for `D ≥ 0`, `h > 0` with `D h ≤ q h` and
`0 ≤ q < 1`, if `d_{n+1} = D d_n + ε_n` and `ε_n → 0`, then `d_n → 0`. -/
theorem tendsto_zero_of_affine (hD : ∀ i j, 0 ≤ D i j) (hh : ∀ i, 0 < h i)
    (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) (hq0 : 0 ≤ q) (hq1 : q < 1) {d ε : ℕ → V → ℝ}
    (hrec : ∀ n, d (n + 1) = D *ᵥ d n + ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ j, |d n j| ≤ η * h j := by
    intro η hη
    set δ0 : ℝ := (1 - q) * (η / 2) with hδ0
    have hδ0pos : 0 < δ0 := mul_pos (by linarith) (by linarith)
    have hev : ∀ᶠ n in atTop, ∀ j, |ε n j| ≤ δ0 * h j := by
      rw [Filter.eventually_all]
      intro j
      have hj : Tendsto (fun n => ε n j) atTop (𝓝 0) := (tendsto_pi_nhds.1 hε) j
      have := (Metric.tendsto_nhds.1 hj) (δ0 * h j) (mul_pos hδ0pos (hh j))
      filter_upwards [this] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact hn.le
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hev
    set t0 : ℝ := ∑ j, |d N1 j| / h j with ht0
    have ht00 : 0 ≤ t0 := Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hh j).le
    have hb0 : ∀ j, |d N1 j| ≤ t0 * h j := by
      intro j
      have : |d N1 j| / h j ≤ t0 :=
        Finset.single_le_sum (f := fun j => |d N1 j| / h j)
          (fun j _ => div_nonneg (abs_nonneg _) (hh j).le) (Finset.mem_univ j)
      rwa [div_le_iff₀ (hh j), ] at this
    have hind : ∀ m : ℕ, ∀ j, |d (N1 + m) j| ≤ (q ^ m * t0 + η / 2) * h j := by
      intro m
      induction m with
      | zero => intro j; simpa using (hb0 j).trans (by nlinarith [hh j])
      | succ m ih =>
        intro j
        rw [← add_assoc, hrec]
        have hpos : 0 ≤ q ^ m * t0 + η / 2 := by positivity
        have h1 := abs_mulVec_le hD hDh hpos ih j
        have h2 := hN1 (N1 + m) (Nat.le_add_right _ _) j
        calc |(D *ᵥ d (N1 + m) + ε (N1 + m)) j|
            ≤ |(D *ᵥ d (N1 + m)) j| + |ε (N1 + m) j| := abs_add_le _ _
          _ ≤ q * (q ^ m * t0 + η / 2) * h j + δ0 * h j := add_le_add h1 h2
          _ = (q ^ (m + 1) * t0 + η / 2) * h j := by rw [hδ0]; ring
    have hq : ∀ᶠ m : ℕ in atTop, q ^ m * t0 ≤ η / 2 := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const t0
      rw [zero_mul] at this
      exact (this.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2))).mono fun m hm => hm.le
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hq
    refine Filter.eventually_atTop.2 ⟨N1 + M, fun n hn j => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N1 M) hn)
    have hmM : M ≤ m := by omega
    have := hind m j
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (hh j).le)
    linarith [hM m hmM]
  rw [tendsto_pi_nhds]
  intro j
  rw [Metric.tendsto_nhds]
  intro e he
  have := key (e / (2 * h j)) (by have := hh j; positivity)
  filter_upwards [this] with n hn
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  have h1 := hn j
  have hj := hh j
  calc |d n j| ≤ e / (2 * h j) * h j := h1
    _ = e / 2 := by field_simp
    _ < e := by linarith

/-- **A recursion with a contracting inequality is bounded.** If a nonnegative sequence satisfies
`z_{n+1} ≤ θ D z_n + c h` from some index on, with `D ≥ 0`, `h > 0`, `D h ≤ q h`, `θ ≥ 0` and
`θ q < 1`, then for some `T`, `z_n ≤ T h` for all `n`. -/
theorem exists_bound_of_affine_le (hD : ∀ i j, 0 ≤ D i j) (hh : ∀ i, 0 < h i)
    (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) {θ c : ℝ} (hθ : 0 ≤ θ)
    (hθq : θ * q < 1) {z : ℕ → V → ℝ} (hz0 : ∀ n j, 0 ≤ z n j) (n0 : ℕ)
    (hrec : ∀ n, n0 ≤ n → ∀ i, z (n + 1) i ≤ θ * (D *ᵥ z n) i + c * h i) :
    ∃ T : ℝ, ∀ n j, z n j ≤ T * h j := by
  set T1 : ℝ := ∑ n ∈ Finset.range (n0 + 1), ∑ j, z n j / h j with hT1
  set T : ℝ := max T1 (c / (1 - θ * q)) with hT
  have hpos : 0 < 1 - θ * q := by linarith
  have hT1c : c ≤ (1 - θ * q) * T := by
    have : c / (1 - θ * q) ≤ T := le_max_right _ _
    rw [div_le_iff₀ hpos] at this
    linarith
  have hearly : ∀ n, n ≤ n0 → ∀ j, z n j ≤ T1 * h j := by
    intro n hn j
    have h1 : z n j / h j ≤ T1 := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun n => ∑ j, z n j / h j)
        (fun n _ => Finset.sum_nonneg fun j _ => div_nonneg (hz0 n j) (hh j).le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      exact Finset.single_le_sum (f := fun j => z n j / h j)
        (fun j _ => div_nonneg (hz0 n j) (hh j).le) (Finset.mem_univ j)
    rwa [div_le_iff₀ (hh j)] at h1
  have hT0 : 0 ≤ T := le_trans (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (hz0 n j) (hh j).le) (le_max_left _ _)
  have hlate : ∀ m : ℕ, ∀ j, z (n0 + m) j ≤ T * h j := by
    intro m
    induction m with
    | zero =>
      intro j
      exact (hearly n0 le_rfl j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh j).le)
    | succ m ih =>
      intro j
      rw [← add_assoc]
      have h1 := hrec (n0 + m) (Nat.le_add_right _ _) j
      have h2 : (D *ᵥ z (n0 + m)) j ≤ T * (q * h j) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hDh j) hT0)
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => by
          have := mul_le_mul_of_nonneg_left (ih k) (hD j k)
          linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hθ
      have h4 : c * h j ≤ (1 - θ * q) * T * h j := mul_le_mul_of_nonneg_right hT1c (hh j).le
      nlinarith
  refine ⟨T, fun n j => ?_⟩
  by_cases hn : n ≤ n0
  · exact (hearly n hn j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh j).le)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    exact hlate m j

omit [Fintype V] in
/-- If `n • u_n` converges then `u_n → 0`. -/
theorem tendsto_zero_of_tendsto_smul {u : ℕ → V → ℝ} {γ : V → ℝ}
    (hu : Tendsto (fun n : ℕ => (n : ℝ) • u n) atTop (𝓝 γ)) : Tendsto u atTop (𝓝 0) := by
  have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).smul hu
  rw [zero_smul] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  rw [smul_smul, one_div, inv_mul_cancel₀ this, one_smul]

/-- **The above-class recursion.** If `w_{n+1} = D w_n + b_n − e_n`, `n b_n → β`, `n e_n → 0`,
`n w_n` is bounded by a multiple of `h`, and `L = D L + β`, with `D ≥ 0`, `h > 0`, `D h ≤ q h` and
`0 ≤ q < 1`, then `n w_n → L`. -/
theorem tendsto_smul_of_recursion (hD : ∀ i j, 0 ≤ D i j) (hh : ∀ i, 0 < h i)
    (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) (hq0 : 0 ≤ q) (hq1 : q < 1) {w b e : ℕ → V → ℝ}
    {β L : V → ℝ} (hL : L = D *ᵥ L + β)
    (hrec : ∀ n, w (n + 1) = D *ᵥ w n + b n - e n)
    (hb : Tendsto (fun n : ℕ => (n : ℝ) • b n) atTop (𝓝 β))
    (he : Tendsto (fun n : ℕ => (n : ℝ) • e n) atTop (𝓝 0))
    (hbdd : ∃ Z : ℝ, ∀ (n : ℕ) j, |(n : ℝ) * w n j| ≤ Z * h j) :
    Tendsto (fun n : ℕ => (n : ℝ) • w n) atTop (𝓝 L) := by
  obtain ⟨Z, hZ⟩ := hbdd
  have hw0 : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    have hsq : Tendsto (fun n : ℕ => Z * h j * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Z * h j)
    have key : ∀ n : ℕ, 1 ≤ n → |w n j| ≤ Z * h j * (1 / (n : ℝ)) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have := hZ n j
      rw [abs_mul, abs_of_pos hn0] at this
      rw [mul_one_div, le_div_iff₀ hn0]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsq.neg) hsq ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have := (abs_le.1 (key n hn)).1
      simp only [one_div] at this ⊢
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (abs_le.1 (key n hn)).2
  have hb0 := tendsto_zero_of_tendsto_smul hb
  have he0 := tendsto_zero_of_tendsto_smul he
  set d : ℕ → V → ℝ := fun n => (n : ℝ) • w n - L with hd
  set ε : ℕ → V → ℝ := fun n => D *ᵥ w n + ((n : ℝ) • b n + b n) - ((n : ℝ) • e n + e n) - β
    with hε
  have hrecd : ∀ n, d (n + 1) = D *ᵥ d n + ε n := by
    intro n
    simp only [hd, hε]
    rw [hrec n, Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext j
    have hLj := congrFun hL j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_one] at hLj ⊢
    nlinarith [hLj]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have hc : Continuous fun v : V → ℝ => D *ᵥ v :=
      Continuous.matrix_mulVec continuous_const continuous_id
    have h1 := (hc.tendsto 0).comp hw0
    rw [Matrix.mulVec_zero] at h1
    have h2 := (h1.add (hb.add hb0)).sub (he.add he0) |>.sub_const β
    simpa using h2
  have hd0 := tendsto_zero_of_affine hD hh hDh hq0 hq1 hrecd hε0
  have := hd0.add_const L
  simpa [hd] using this

/-- **`n w_n` is bounded under a contraction.** Let `D ≥ 0` with `D h ≤ q h` for some `h > 0` and
`q < 1`, and let `w_n ≥ 0` satisfy `w_{n+1} ≤ D w_n + b_n` with `n b_n` bounded above. Then
`n w_n ≤ Z h` for some `Z`. -/
theorem exists_natCast_mul_le_of_contraction {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ}
    (hD : ∀ i j, 0 ≤ D i j) {h : ι → ℝ} (hh : ∀ i, 0 < h i) {q : ℝ}
    (hDh : ∀ i, (D *ᵥ h) i ≤ q * h i) (hq1 : q < 1) {w b : ℕ → ι → ℝ} (hw0 : ∀ n i, 0 ≤ w n i)
    (hrec : ∀ n i, w (n + 1) i ≤ (D *ᵥ w n) i + b n i) {B : ℝ}
    (hB : ∀ (n : ℕ) i, (n : ℝ) * b n i ≤ B) :
    ∃ Z : ℝ, ∀ (n : ℕ) i, (n : ℝ) * w n i ≤ Z * h i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun _ i => (hι.false i).elim⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  have hhm : ∀ i, h i0 ≤ h i := fun i => hi0 i (Finset.mem_univ i)
  have hh0 := hh i0
  obtain ⟨n1, hn1⟩ := exists_nat_gt (q / (1 - q))
  set n0 : ℕ := max n1 1 with hn0
  have hn0pos : (1 : ℝ) ≤ n0 := by exact_mod_cast le_max_right n1 1
  have hn0gt : q / (1 - q) < n0 := lt_of_lt_of_le hn1 (by exact_mod_cast le_max_left n1 1)
  set θ : ℝ := 1 + 1 / n0 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθq : θ * q < 1 := by
    have h1 : q < (1 - q) * n0 := by
      have := (div_lt_iff₀ (by linarith : 0 < 1 - q)).1 hn0gt
      linarith
    have h2 : q / n0 < 1 - q := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have : θ * q = q + q / n0 := by rw [hθ]; field_simp
    linarith
  set c1 : ℝ := 2 * max B 0 / h i0 with hc1
  have hc10 : 0 ≤ c1 := by positivity
  refine exists_bound_of_affine_le (D := D) (q := q) hD hh hDh hθ0 hθq (c := c1)
    (z := fun n j => (n : ℝ) * w n j) (fun n j => mul_nonneg (Nat.cast_nonneg n) (hw0 n j)) n0 ?_
  intro n hn i
  have hn1' : (1 : ℝ) ≤ n := le_trans hn0pos (by exact_mod_cast hn)
  have hn0n : (n0 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hDz : (D *ᵥ fun j => (n : ℝ) * w n j) i = n * (D *ᵥ w n) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hDw0 : 0 ≤ (D *ᵥ w n) i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hD i j) (hw0 n j)
  have hc : c1 * h i0 = 2 * max B 0 := by rw [hc1]; field_simp
  have hhi : c1 * h i0 ≤ c1 * h i := mul_le_mul_of_nonneg_left (hhm i) hc10
  have hth : (1 + 1 / (n : ℝ)) ≤ θ := by
    have : 1 / (n : ℝ) ≤ 1 / n0 := one_div_le_one_div_of_le (by linarith) hn0n
    rw [hθ]; linarith
  have hb1 : ((n : ℝ) + 1) * b n i ≤ 2 * max B 0 := by
    rcases le_total (b n i) 0 with hb | hb
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb).trans (by positivity)
    · calc ((n : ℝ) + 1) * b n i ≤ (2 * n) * b n i :=
            mul_le_mul_of_nonneg_right (by linarith) hb
        _ = 2 * (n * b n i) := by ring
        _ ≤ 2 * max B 0 := by
          have := (hB n i).trans (le_max_left B 0)
          linarith
  have hstep : ((n : ℝ) + 1) * (D *ᵥ w n) i ≤ θ * (n * (D *ᵥ w n) i) := by
    calc ((n : ℝ) + 1) * (D *ᵥ w n) i = (1 + 1 / n) * (n * (D *ᵥ w n) i) := by field_simp
      _ ≤ θ * (n * (D *ᵥ w n) i) := mul_le_mul_of_nonneg_right hth (mul_nonneg hpos.le hDw0)
  change (((n + 1 : ℕ) : ℝ)) * w (n + 1) i ≤ θ * (D *ᵥ fun j => (n : ℝ) * w n j) i + c1 * h i
  rw [hDz]
  push_cast
  calc ((n : ℝ) + 1) * w (n + 1) i ≤ ((n : ℝ) + 1) * ((D *ᵥ w n) i + b n i) :=
        mul_le_mul_of_nonneg_left (hrec n i) (by positivity)
    _ = ((n : ℝ) + 1) * (D *ᵥ w n) i + ((n : ℝ) + 1) * b n i := by ring
    _ ≤ θ * (n * (D *ᵥ w n) i) + c1 * h i := add_le_add hstep (hb1.trans (by linarith))

/-- **A term of square order vanishes at scale `n`.** If eventually `0 ≤ e_n ≤ c y_n²`, `0 ≤ y_n`
and `n y_n ≤ S`, then `n e_n → 0`. -/
theorem tendsto_natCast_mul_zero_of_le_sq {e y : ℕ → ℝ} {c S : ℝ} (he0 : ∀ᶠ n in atTop, 0 ≤ e n)
    (he : ∀ᶠ n in atTop, e n ≤ c * y n ^ 2) (hy0 : ∀ᶠ n in atTop, 0 ≤ y n)
    (hy : ∀ᶠ n : ℕ in atTop, (n : ℝ) * y n ≤ S) :
    Tendsto (fun n : ℕ => (n : ℝ) * e n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => |c| * S ^ 2 * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|c| * S ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [he0] with n hn using mul_nonneg (Nat.cast_nonneg n) hn
  · filter_upwards [he, hy0, hy, eventually_ge_atTop 1] with n he hy0 hy hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : ((n : ℝ) * y n) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (mul_nonneg hn'.le hy0) hy 2
    have h4 : e n ≤ |c| * y n ^ 2 :=
      he.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))
    calc (n : ℝ) * e n ≤ n * (|c| * y n ^ 2) := mul_le_mul_of_nonneg_left h4 hn'.le
      _ = |c| * (1 / n) * ((n : ℝ) * y n) ^ 2 := by field_simp
      _ ≤ |c| * (1 / n) * S ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = |c| * S ^ 2 * (1 / n) := by ring

end DepthTail
