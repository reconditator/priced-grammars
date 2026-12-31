/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A finitely supported subharmonic function for a critical walk with `1/n` corrections

A walk on the natural numbers steps from `n` to `n + j` with mean number of children `a_n(j)`, `j`
in a finite set of shifts, and `a_n(j) = α_j + d_j/n + o(1/n)`. Let `z > 0` be a critical point of
`x ↦ Σ_j α_j x^j`, that is `Σ_j j α_j z^j = 0`. If the value there is above one, or is one and
`Σ_j d_j z^j > 0`, then arbitrarily far out there is a function with finite support, positive on it,
that the mean step increases strictly at every point of its support. The window has width of order
`√n`, where the gain of order `1/n` outweighs the cost of leaving the window.

## Main definitions

* `Subharmonic.quartic` — the quartic of a given half-width.

## Main results

* `Subharmonic.exists_finset_lt_sum` — the function.
* `Subharmonic.eventually_zpow_moments` — the four moment sums of the tilted means along levels
  `n` with `n/N → 1`, for a tilt `t` that cancels the first-order part of the drift.

## Modeling decisions

* The function is `w^x (ℓ² − y²)(5ℓ² − y²)` with `y = x − N`, `|y| < ℓ`, `ℓ² = KN` and
  `w = z(1 + t/N)`: a quartic whose second derivative vanishes at the ends of the window, and a
  tilt `t` that cancels the corrections of the drift.
* The shifts are integers and the function is defined on the integers; its support lies at or above
  any prescribed level.

## Scope

* Nothing is said when the value at the critical point is one and `Σ_j d_j z^j ≤ 0`.
* The function is built where some shift other than zero has a positive limiting mean.

## Tags

branching random walk, subharmonic function, critical, first-order correction
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Subharmonic

/-- A property that holds eventually along every sequence in nonempty windows `W m` holds eventually
on the whole window. -/
theorem eventually_forall_of_forall_seq {W : ℕ → Set ℤ} {P : ℕ → ℤ → Prop}
    (hW : ∀ m, (W m).Nonempty)
    (h : ∀ y : ℕ → ℤ, (∀ m, y m ∈ W m) → ∀ᶠ m in atTop, P m (y m)) :
    ∀ᶠ m in atTop, ∀ y ∈ W m, P m y := by
  classical
  have h1 : ∀ m, ∃ y ∈ W m, P m y → ∀ y' ∈ W m, P m y' := fun m => by
    by_cases h : ∀ y' ∈ W m, P m y'
    · obtain ⟨y, hy⟩ := hW m
      exact ⟨y, hy, fun _ => h⟩
    · push Not at h
      obtain ⟨y, hy, hP⟩ := h
      exact ⟨y, hy, fun h' => absurd h' hP⟩
  choose y hy hP using h1
  exact (h y hy).mono hP

/-- `N((1 + t/N)^j − 1) → jt`, scaled by `z^j`, along any filter on which `N → ∞`. -/
private theorem tendsto_mul_zpow_sub_filter {ι : Type*} {f : Filter ι} {N : ι → ℝ}
    (hN : Tendsto N f atTop) {z : ℝ} (hz : 0 < z) (t : ℝ) (j : ℤ) :
    Tendsto (fun m => N m * ((z * (1 + t / N m)) ^ j - z ^ j)) f (𝓝 (j * t * z ^ j)) := by
  have h1 : HasDerivAt (fun s : ℝ => (z * (1 + t * s)) ^ j) (j * t * z ^ j) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => z * (1 + t * s)) (z * t) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul t).const_add 1).const_mul z
    have h3 := (hasDerivAt_zpow j (z * (1 + t * 0)) (Or.inl (by simpa using hz.ne'))).comp
      (0 : ℝ) h2
    refine h3.congr_deriv ?_
    simp only [mul_zero, add_zero, mul_one]
    rw [zpow_sub_one₀ hz.ne']
    field_simp
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h5 : Tendsto (fun m => (N m)⁻¹) f (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp hN,
      (hN.eventually_gt_atTop 0).mono fun m hm => (inv_pos.2 hm).ne'⟩
  refine (h4.comp h5).congr' ((hN.eventually_gt_atTop 0).mono fun m hm => ?_)
  simp [div_eq_mul_inv]

/-- `N ((z (1 + t/N))^j − z^j) → j t z^j` when `N → ∞` and `z > 0`. -/
theorem tendsto_mul_zpow_sub {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {z : ℝ} (hz : 0 < z)
    (t : ℝ) (j : ℤ) :
    Tendsto (fun m => N m * ((z * (1 + t / N m)) ^ j - z ^ j)) atTop (𝓝 (j * t * z ^ j)) :=
  tendsto_mul_zpow_sub_filter hN hz t j

/-- The quartic `(l² − x²)(5 l² − x²)` of half-width `l`, at the point `x`. -/
def quartic (l x : ℝ) : ℝ := (l ^ 2 - x ^ 2) * (5 * l ^ 2 - x ^ 2)

/-- The quartic is positive inside the window. -/
theorem quartic_pos {l x : ℝ} (h : |x| < l) : 0 < quartic l x := by
  have h2 : x ^ 2 < l ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
  exact mul_pos (by linarith) (by nlinarith [sq_nonneg x])

/-- The quartic is at most zero between the window and twice the window. -/
theorem quartic_nonpos {l x : ℝ} (hl : 0 ≤ l) (h : l ≤ |x|) (h' : |x| ≤ 2 * l) :
    quartic l x ≤ 0 := by
  have h5 : l ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; gcongr
  have h6 : x ^ 2 ≤ (2 * l) ^ 2 := by rw [← sq_abs x]; gcongr
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [sq_nonneg l])

/-- The mean of the quartic after steps `X`, by the moments of the steps. -/
theorem sum_mul_quartic_add {κ : Type*} (J : Finset κ) (b X : κ → ℝ) (l x : ℝ) :
    ∑ y ∈ J, b y * quartic l (x + X y) =
      (l ^ 2 - x ^ 2) * (5 * l ^ 2 - x ^ 2) * ∑ y ∈ J, b y +
        (4 * x ^ 3 - 12 * l ^ 2 * x) * ∑ y ∈ J, b y * X y -
        6 * (l ^ 2 - x ^ 2) * ∑ y ∈ J, b y * X y ^ 2 + 4 * x * ∑ y ∈ J, b y * X y ^ 3 +
        ∑ y ∈ J, b y * X y ^ 4 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [quartic]
  ring

/-- **The inequality of the quartic at one point of the window**: let `l² = K N` with `l, N > 0`,
`|y| ≤ l` and `l ≤ l² − y²`, and let numbers `S0, …, S4` and `B`, `c > 0` satisfy `c ≤ N (S0 − 1)`,
`|N S1| ≤ c / 6`, `S2 ≤ B`, `|S3| ≤ B`, `S4 ≥ 0` and `10 B < 2 c K`. Then `q = (l² − y²)(5 l² − y²)`
is less than `q S0 + (4 y³ − 12 l² y) S1 − 6 (l² − y²) S2 + 4 y S3 + S4`. -/
theorem quartic_lt {l y N K c B S0 S1 S2 S3 S4 : ℝ} (hN : 0 < N) (hK : l ^ 2 = K * N)
    (hl : 0 < l) (hu : l ≤ l ^ 2 - y ^ 2) (hy : |y| ≤ l) (hc : 0 < c) (h0 : c ≤ N * (S0 - 1))
    (h1 : |N * S1| ≤ c / 6) (h2 : S2 ≤ B) (h3 : |S3| ≤ B) (h4 : 0 ≤ S4)
    (hKc : 10 * B < 2 * c * K) :
    (l ^ 2 - y ^ 2) * (5 * l ^ 2 - y ^ 2) <
      (l ^ 2 - y ^ 2) * (5 * l ^ 2 - y ^ 2) * S0 + (4 * y ^ 3 - 12 * l ^ 2 * y) * S1 -
        6 * (l ^ 2 - y ^ 2) * S2 + 4 * y * S3 + S4 := by
  set u := l ^ 2 - y ^ 2 with hudef
  have hu0 : 0 < u := hl.trans_le hu
  have hB : 0 ≤ B := (abs_nonneg _).trans h3
  have e1 : 4 * l ^ 2 * u * c ≤ u * (5 * l ^ 2 - y ^ 2) * (N * (S0 - 1)) := by
    refine mul_le_mul ?_ h0 hc.le (mul_nonneg hu0.le ?_)
    · nlinarith
    · nlinarith [sq_nonneg l]
  have e2 : |4 * y ^ 3 - 12 * l ^ 2 * y| ≤ 12 * l ^ 2 * u := by
    have : 4 * y ^ 3 - 12 * l ^ 2 * y = -(4 * y * (3 * l ^ 2 - y ^ 2)) := by ring
    rw [this, abs_neg, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
      abs_of_nonneg (show 0 ≤ 3 * l ^ 2 - y ^ 2 by nlinarith [sq_nonneg l])]
    have h5 : |y| ≤ u := hy.trans hu
    calc 4 * |y| * (3 * l ^ 2 - y ^ 2) ≤ 4 * u * (3 * l ^ 2) := by
          refine mul_le_mul (by linarith) (by nlinarith [sq_nonneg y])
            (by nlinarith [sq_nonneg l]) (by linarith)
      _ = _ := by ring
  have e3 : -(2 * l ^ 2 * u * c) ≤ (4 * y ^ 3 - 12 * l ^ 2 * y) * (N * S1) := by
    have h5 := mul_le_mul e2 h1 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h5
    have := (abs_le.1 h5).1
    linarith
  have e4 : -(4 * B * u) ≤ 4 * y * S3 := by
    have h5 := mul_le_mul (hy.trans hu) h3 (abs_nonneg _) hu0.le
    rw [← abs_mul] at h5
    have := (abs_le.1 h5).1
    linarith
  have e5 : 6 * u * S2 ≤ 6 * u * B := by gcongr
  have e6 : 0 < u * N * (2 * c * K - 10 * B) :=
    mul_pos (mul_pos hu0 hN) (by linarith)
  have e7 : 0 < N * (u * (5 * l ^ 2 - y ^ 2) * S0 + (4 * y ^ 3 - 12 * l ^ 2 * y) * S1 -
      6 * u * S2 + 4 * y * S3 + S4 - u * (5 * l ^ 2 - y ^ 2)) := by
    have h8 : N * (6 * u * S2) ≤ N * (6 * u * B) := by gcongr
    have h9 : N * -(4 * B * u) ≤ N * (4 * y * S3) := by gcongr
    have h10 : 0 ≤ N * S4 := mul_nonneg hN.le h4
    have h11 : 2 * l ^ 2 * u * c = u * N * (2 * c * K) := by rw [hK]; ring
    nlinarith
  linarith [(mul_pos_iff_of_pos_left hN).1 e7]

/-- Let `N → ∞` and `N (f − α) → d` along a filter. Then `f → α` along it. -/
theorem tendsto_of_tendsto_mul_sub_of_atTop {ι : Type*} {l : Filter ι} {N f : ι → ℝ} {α d : ℝ}
    (hN : Tendsto N l atTop) (h : Tendsto (fun m => N m * (f m - α)) l (𝓝 d)) :
    Tendsto f l (𝓝 α) := by
  have h2 := (h.mul (tendsto_inv_atTop_zero.comp hN)).add_const α
  rw [mul_zero, zero_add] at h2
  refine h2.congr' ((hN.eventually_gt_atTop 0).mono fun m hm => ?_)
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Let `n (u_n − α) → d`, and let levels `n_m → ∞` satisfy `n_m/N_m → 1` along a filter. Then
`N_m (u_{n_m} − α) → d` along it. -/
theorem tendsto_mul_sub_comp_of_tendsto_div {ι : Type*} {f : Filter ι} {N : ι → ℝ} {n : ι → ℕ}
    (hn : Tendsto n f atTop) (hratio : Tendsto (fun m => (n m : ℝ) / N m) f (𝓝 1))
    {u : ℕ → ℝ} {α d : ℝ} (h : Tendsto (fun n : ℕ => (n : ℝ) * (u n - α)) atTop (𝓝 d)) :
    Tendsto (fun m => N m * (u (n m) - α)) f (𝓝 d) := by
  have h3 := (h.comp hn).mul (hratio.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h3
  refine h3.congr' (((hratio.eventually_const_lt one_pos).and (hn.eventually_gt_atTop 0)).mono
    fun m hm => ?_)
  have h4 : (n m : ℝ) ≠ 0 := by exact_mod_cast hm.2.ne'
  have h5 : N m ≠ 0 := fun h0 => by
    rw [h0, div_zero] at hm
    exact lt_irrefl _ hm.1
  simp only [Function.comp_apply]
  field_simp

/-- Let `N → ∞` and let integers `k` satisfy `k/N → 1`. Then the natural numbers `n = k.toNat`
satisfy `n/N → 1` and `n → ∞`. -/
theorem tendsto_toNat_div_and_atTop {ι : Type*} {f : Filter ι} {N : ι → ℝ} {k : ι → ℤ}
    (hN : Tendsto N f atTop) (h : Tendsto (fun m => (k m : ℝ) / N m) f (𝓝 1)) :
    Tendsto (fun m => ((k m).toNat : ℝ) / N m) f (𝓝 1) ∧
      Tendsto (fun m => (k m).toNat) f atTop := by
  have hratio : Tendsto (fun m => ((k m).toNat : ℝ) / N m) f (𝓝 1) := by
    refine h.congr' (((h.eventually_const_lt one_pos).and (hN.eventually_gt_atTop 0)).mono
      fun m hm => ?_)
    have h2 : (0 : ℝ) < k m := by
      have := mul_pos hm.1 hm.2
      rwa [div_mul_cancel₀ _ hm.2.ne'] at this
    have h3 : (((k m).toNat : ℕ) : ℤ) = k m := Int.toNat_of_nonneg (by exact_mod_cast h2.le)
    have h4 : (((k m).toNat : ℕ) : ℝ) = k m := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
    beta_reduce
    rw [h4]
  refine ⟨hratio, (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_⟩
  refine (hratio.pos_mul_atTop one_pos hN).congr'
    ((hN.eventually_gt_atTop 0).mono fun m hm => ?_)
  field_simp

/-- **The four moment sums of the tilted means.** Finitely many shifts `j`, means `a_n(j)` with
`n(a_n(j) − α_j) → d_j`, and `z > 0` with `Σ α_j z^j ≥ 1` and `Σ j α_j z^j = 0`. Let `t` satisfy
`Σ j d_j z^j + t Σ j² α_j z^j = 0`, and let `c < Σ d_j z^j` in case `Σ α_j z^j = 1`. Along levels
`n → ∞` with `n/N → 1`, and with `w = z(1 + t/N)`, eventually `c ≤ N(Σ a_n(j) w^j − 1)`,
`|N Σ j a_n(j) w^j| ≤ δ`, `Σ j² a_n(j) w^j ≤ B` and `|Σ j³ a_n(j) w^j| ≤ B`, for every `δ > 0`
and every `B` above `Σ j² α_j z^j` and `|Σ j³ α_j z^j|`. -/
theorem eventually_zpow_moments {ι : Type*} {f : Filter ι} {N : ι → ℝ} {n : ι → ℕ}
    (hn : Tendsto n f atTop) (hratio : Tendsto (fun m => (n m : ℝ) / N m) f (𝓝 1))
    {J : Finset ℤ} {a : ℕ → ℤ → ℝ} {α d : ℤ → ℝ}
    (hlim : ∀ j ∈ J, Tendsto (fun n : ℕ => (n : ℝ) * (a n j - α j)) atTop (𝓝 (d j)))
    {z : ℝ} (hz : 0 < z) (h0 : 1 ≤ ∑ j ∈ J, α j * z ^ j)
    (h1 : ∑ j ∈ J, (j : ℝ) * (α j * z ^ j) = 0) {t : ℝ}
    (ht : ∑ j ∈ J, (j : ℝ) * (d j * z ^ j) + t * ∑ j ∈ J, (j : ℝ) ^ 2 * (α j * z ^ j) = 0)
    {c B δ : ℝ} (hcD : ∑ j ∈ J, α j * z ^ j = 1 → c < ∑ j ∈ J, d j * z ^ j)
    (hB2 : ∑ j ∈ J, (j : ℝ) ^ 2 * (α j * z ^ j) < B)
    (hB3 : |∑ j ∈ J, (j : ℝ) ^ 3 * (α j * z ^ j)| < B) (hδ : 0 < δ) :
    ∀ᶠ m in f,
      c ≤ N m * (∑ j ∈ J, a (n m) j * (z * (1 + t / N m)) ^ j - 1) ∧
      |N m * ∑ j ∈ J, (j : ℝ) * (a (n m) j * (z * (1 + t / N m)) ^ j)| ≤ δ ∧
      ∑ j ∈ J, (j : ℝ) ^ 2 * (a (n m) j * (z * (1 + t / N m)) ^ j) ≤ B ∧
      |∑ j ∈ J, (j : ℝ) ^ 3 * (a (n m) j * (z * (1 + t / N m)) ^ j)| ≤ B := by
  set s2 := ∑ j ∈ J, (j : ℝ) ^ 2 * (α j * z ^ j) with hs2
  set s3 := ∑ j ∈ J, (j : ℝ) ^ 3 * (α j * z ^ j) with hs3
  set D0 := ∑ j ∈ J, d j * z ^ j with hD0
  set D1 := ∑ j ∈ J, (j : ℝ) * (d j * z ^ j) with hD1
  set A0 := ∑ j ∈ J, α j * z ^ j with hA0
  have hN : Tendsto N f atTop := by
    refine ((hratio.inv₀ one_ne_zero).pos_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.comp hn)).congr' ((hn.eventually_gt_atTop 0).mono fun m hm => ?_)
    have h2 : (n m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [Function.comp_apply]
    field_simp
  -- the tilted base
  set w : ι → ℝ := fun m => z * (1 + t / N m) with hwdef
  have hwz : ∀ j : ℤ, Tendsto (fun m => N m * (w m ^ j - z ^ j)) f (𝓝 (j * t * z ^ j)) :=
    tendsto_mul_zpow_sub_filter hN hz t
  have hw : Tendsto w f (𝓝 z) := by
    have : Tendsto (fun m => t / N m) f (𝓝 0) := hN.const_div_atTop t
    simpa [hwdef] using (this.const_add 1).const_mul z
  have hα : ∀ j ∈ J, Tendsto (fun n : ℕ => a n j) atTop (𝓝 (α j)) := fun j hj =>
    tendsto_of_tendsto_mul_sub_of_atTop tendsto_natCast_atTop_atTop (hlim j hj)
  -- one shift
  have hter : ∀ j ∈ J, Tendsto (fun m => N m * (a (n m) j * w m ^ j - α j * z ^ j)) f
      (𝓝 (d j * z ^ j + α j * (j * t * z ^ j))) := fun j hj => by
    have h2 : Tendsto (fun m => N m * (a (n m) j - α j)) f (𝓝 (d j)) :=
      tendsto_mul_sub_comp_of_tendsto_div hn hratio (hlim j hj)
    have h3 : Tendsto (fun m => w m ^ j) f (𝓝 (z ^ j)) :=
      (continuousAt_zpow₀ z j (Or.inl hz.ne')).tendsto.comp hw
    refine ((h2.mul h3).add ((hwz j).const_mul (α j))).congr fun m => ?_
    ring
  have hval : ∀ j ∈ J, Tendsto (fun m => a (n m) j * w m ^ j) f (𝓝 (α j * z ^ j)) :=
    fun j hj => ((hα j hj).comp hn).mul
      ((continuousAt_zpow₀ z j (Or.inl hz.ne')).tendsto.comp hw)
  have t0 : Tendsto (fun m => N m * (∑ j ∈ J, a (n m) j * w m ^ j - A0)) f (𝓝 D0) := by
    have h2 := tendsto_finsetSum J hter
    have h3 : ∑ j ∈ J, (d j * z ^ j + α j * (j * t * z ^ j)) = D0 := by
      rw [Finset.sum_add_distrib, hD0, add_eq_left, ← mul_zero t, ← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h3] at h2
    refine h2.congr fun m => ?_
    rw [hA0, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have t1 : Tendsto (fun m => N m * ∑ j ∈ J, (j : ℝ) * (a (n m) j * w m ^ j)) f (𝓝 0) := by
    have h2 := tendsto_finsetSum J fun j hj => (hter j hj).const_mul (j : ℝ)
    have h3 : ∑ j ∈ J, (j : ℝ) * (d j * z ^ j + α j * (j * t * z ^ j)) = 0 := by
      have h4 : ∑ j ∈ J, (j : ℝ) * (d j * z ^ j + α j * (j * t * z ^ j)) = D1 + t * s2 := by
        rw [hD1, hs2, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, ht]
    rw [h3] at h2
    refine h2.congr fun m => ?_
    have h5 : N m * ∑ j ∈ J, (j : ℝ) * (α j * z ^ j) = 0 := by rw [h1, mul_zero]
    rw [← sub_zero (N m * ∑ j ∈ J, (j : ℝ) * (a (n m) j * w m ^ j)), ← h5, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have t2 : Tendsto (fun m => ∑ j ∈ J, (j : ℝ) ^ 2 * (a (n m) j * w m ^ j)) f (𝓝 s2) :=
    tendsto_finsetSum J fun j hj => (hval j hj).const_mul _
  have t3 : Tendsto (fun m => ∑ j ∈ J, (j : ℝ) ^ 3 * (a (n m) j * w m ^ j)) f (𝓝 s3) :=
    tendsto_finsetSum J fun j hj => (hval j hj).const_mul _
  have e0 : ∀ᶠ m in f, c ≤ N m * (∑ j ∈ J, a (n m) j * w m ^ j - 1) := by
    by_cases h : A0 = 1
    · rw [h] at t0
      exact (t0.eventually_const_lt (hcD h)).mono fun _ => le_of_lt
    · have h2 : 0 < A0 - 1 := sub_pos.2 (lt_of_le_of_ne h0 (Ne.symm h))
      have h3 := t0.add_atTop (hN.atTop_mul_const h2)
      refine (h3.eventually_ge_atTop c).mono fun m hm => hm.trans (le_of_eq ?_)
      ring
  have e1 := t1.abs.eventually_lt_const (show |(0 : ℝ)| < δ by simpa using hδ)
  have e2 := t2.eventually_lt_const hB2
  have e3 := t3.abs.eventually_lt_const hB3
  filter_upwards [e0, e1, e2, e3] with m m0 m1 m2 m3
  exact ⟨m0, m1.le, m2.le, m3.le⟩

/-- **A finitely supported function that the mean step increases**: finitely many shifts `j`, means
`a_n(j) ≥ 0` with `n(a_n(j) − α_j) → d_j`, and `z > 0` with `Σ_j j α_j z^j = 0`, where `α_j ≠ 0` at
some shift `j ≠ 0`. If `Σ_j α_j z^j ≥ 1`, with `Σ_j d_j z^j > 0` in the case of equality, then at or
above every level there is a function `h ≥ 0`, positive exactly on a nonempty finite set of levels,
with `h(n) < Σ_j a_n(j) h(n + j)` at each level `n` of the set. -/
theorem exists_finset_lt_sum {J : Finset ℤ} {a : ℕ → ℤ → ℝ} {α d : ℤ → ℝ}
    (ha : ∀ n j, 0 ≤ a n j)
    (hlim : ∀ j ∈ J, Tendsto (fun n : ℕ => (n : ℝ) * (a n j - α j)) atTop (𝓝 (d j)))
    {z : ℝ} (hz : 0 < z) (h0 : 1 ≤ ∑ j ∈ J, α j * z ^ j)
    (h1 : ∑ j ∈ J, (j : ℝ) * (α j * z ^ j) = 0) (hne : ∃ j ∈ J, j ≠ 0 ∧ α j ≠ 0)
    (hd : ∑ j ∈ J, α j * z ^ j = 1 → 0 < ∑ j ∈ J, d j * z ^ j) (n₁ : ℕ) :
    ∃ (F : Finset ℕ) (h : ℤ → ℝ), F.Nonempty ∧ (∀ x, 0 ≤ h x) ∧
      (∀ n ∈ F, n₁ ≤ n ∧ 0 < h n) ∧ (∀ n : ℕ, n ∉ F → h n = 0) ∧
      ∀ n ∈ F, h n < ∑ j ∈ J, a n j * h (n + j) := by
  -- the limits of the means
  have hα : ∀ j ∈ J, Tendsto (fun n : ℕ => a n j) atTop (𝓝 (α j)) := fun j hj =>
    tendsto_of_tendsto_mul_sub_of_atTop tendsto_natCast_atTop_atTop (hlim j hj)
  have hα0 : ∀ j ∈ J, 0 ≤ α j := fun j hj => ge_of_tendsto' (hα j hj) fun n => ha n j
  set s2 := ∑ j ∈ J, (j : ℝ) ^ 2 * (α j * z ^ j) with hs2
  have hs2pos : 0 < s2 := by
    obtain ⟨j, hj, hj0, hαj⟩ := hne
    refine Finset.sum_pos' (fun i hi => mul_nonneg (sq_nonneg _)
      (mul_nonneg (hα0 i hi) (zpow_pos hz _).le)) ⟨j, hj, ?_⟩
    have : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
    exact mul_pos (by positivity) (mul_pos (lt_of_le_of_ne (hα0 j hj) (Ne.symm hαj))
      (zpow_pos hz _))
  set s3 := ∑ j ∈ J, (j : ℝ) ^ 3 * (α j * z ^ j) with hs3
  set D0 := ∑ j ∈ J, d j * z ^ j with hD0
  set D1 := ∑ j ∈ J, (j : ℝ) * (d j * z ^ j) with hD1
  set t := -D1 / s2 with ht
  set A0 := ∑ j ∈ J, α j * z ^ j with hA0
  obtain ⟨c, hc, hcD⟩ : ∃ c : ℝ, 0 < c ∧ (A0 = 1 → c < D0) := by
    by_cases h : A0 = 1
    · exact ⟨D0 / 2, half_pos (hd h), fun _ => half_lt_self (hd h)⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  set B := s2 + |s3| + 1 with hB
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (10 * B / (2 * c)))
  have hK1 : 1 < (K : ℝ) := (le_max_left _ _).trans_lt hK
  have hKc : 10 * B < 2 * c * K := by
    have := (le_max_right _ _).trans_lt hK
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  have hKn : 1 < K := by exact_mod_cast hK1
  let N : ℕ → ℕ := fun m => K * m ^ 2
  have hNt : Tendsto (fun m => (N m : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun m => ?_) tendsto_id)
    exact (Nat.le_self_pow two_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by omega))
  let w : ℕ → ℝ := fun m => z * (1 + t / N m)
  have hw : Tendsto w atTop (𝓝 z) := by
    have : Tendsto (fun m => t / (N m : ℝ)) atTop (𝓝 0) := hNt.const_div_atTop t
    simpa [w] using (this.const_add 1).const_mul z
  -- the four sums along a sequence of points of the windows
  have hseq : ∀ᶠ m : ℕ in atTop, ∀ y ∈ {y : ℤ | |y| < ((K * m : ℕ) : ℤ) ∨ y = 0},
      c ≤ N m * (∑ j ∈ J, a (N m + y).toNat j * w m ^ j - 1) ∧
      |N m * ∑ j ∈ J, (j : ℝ) * (a (N m + y).toNat j * w m ^ j)| ≤ c / 6 ∧
      ∑ j ∈ J, (j : ℝ) ^ 2 * (a (N m + y).toNat j * w m ^ j) ≤ B ∧
      |∑ j ∈ J, (j : ℝ) ^ 3 * (a (N m + y).toNat j * w m ^ j)| ≤ B := by
    refine eventually_forall_of_forall_seq (fun m => ⟨0, Or.inr rfl⟩) fun y hy => ?_
    have hyb : ∀ m : ℕ, 1 ≤ m → |(y m : ℝ)| ≤ K * m := fun m hm => by
      rcases hy m with h | h
      · exact_mod_cast h.le
      · rw [h]
        simp only [Int.cast_zero, abs_zero]
        positivity
    have hk : Tendsto (fun m => (((N m : ℤ) + y m : ℤ) : ℝ) / N m) atTop (𝓝 1) := by
      have h2 : Tendsto (fun m => (y m : ℝ) / N m) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun m hm => ?_)
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
        rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (by simp only [N]; positivity)]
        refine (hyb m hm).trans (le_of_eq ?_)
        simp only [N]
        push_cast
        field_simp
      have h3 := h2.const_add 1
      rw [add_zero] at h3
      refine h3.congr' ((eventually_ge_atTop 1).mono fun m hm => ?_)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hN0 : (N m : ℝ) ≠ 0 := by simp only [N]; positivity
      beta_reduce
      push_cast
      field_simp
    obtain ⟨hratio, hnt⟩ := tendsto_toNat_div_and_atTop hNt hk
    exact eventually_zpow_moments hnt hratio hlim hz h0 h1
      (show D1 + t * s2 = 0 by rw [ht, div_mul_cancel₀ _ hs2pos.ne', add_neg_cancel]) hcD
      (show s2 < B by rw [hB]; linarith [abs_nonneg s3]) (show |s3| < B by rw [hB]; linarith)
      (by positivity)
  -- a large window
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ j ∈ J, |j| ≤ b := by
    refine ⟨J.sup Int.natAbs, fun j hj => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := Int.natAbs) hj
  obtain ⟨m, hm, hwm, hmb⟩ := (hseq.and ((hw.eventually_const_lt hz).and
    (eventually_ge_atTop (b + n₁ + 2)))).exists
  set l := K * m with hl
  have hbl : b ≤ l := by rw [hl]; nlinarith
  have hl1 : 1 ≤ l := by rw [hl]; nlinarith
  have hlN : l + n₁ ≤ N m := by
    simp only [N, hl]
    have : m + n₁ ≤ m * (m - 1) + m := by
      have h3 : m ≤ m * (m - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h4 : m * (m - 1) + m = m ^ 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [h4] at this
    nlinarith
  have hNpos : (0 : ℝ) < N m := by
    have : 0 < N m := by omega
    exact_mod_cast this
  have hlN2 : (l : ℝ) ^ 2 = K * N m := by
    simp only [N, hl]
    push_cast
    ring
  let G : ℤ → ℝ := fun y => quartic l y
  have hGpos : ∀ y : ℤ, |y| < l → 0 < G y := fun y hy => quartic_pos (by exact_mod_cast hy)
  let h : ℤ → ℝ := fun x => if |x - N m| < l then w m ^ x * G (x - N m) else 0
  have hhG : ∀ x : ℤ, |x - N m| ≤ 2 * l → w m ^ x * G (x - N m) ≤ h x := fun x hx => by
    by_cases h2 : |x - N m| < l
    · simp only [h, if_pos h2, le_refl]
    · simp only [h, if_neg h2]
      refine mul_nonpos_of_nonneg_of_nonpos (zpow_pos hwm _).le ?_
      exact quartic_nonpos (Nat.cast_nonneg _) (by exact_mod_cast not_lt.1 h2)
        (by exact_mod_cast hx)
  have hmem : ∀ n : ℕ, n ∈ Finset.Ioo (N m - l) (N m + l) ↔ |(n : ℤ) - N m| < l := fun n => by
    rw [Finset.mem_Ioo, abs_lt]
    omega
  refine ⟨Finset.Ioo (N m - l) (N m + l), h, ⟨N m, by simp; omega⟩, fun x => ?_,
    fun n hn => ⟨?_, ?_⟩, fun n hn => if_neg fun h2 => hn ((hmem n).2 h2), fun n hn => ?_⟩
  · by_cases h2 : |x - N m| < l
    · simp only [h, if_pos h2]
      exact (mul_pos (zpow_pos hwm _) (hGpos _ h2)).le
    · simp only [h, if_neg h2, le_refl]
  · rw [Finset.mem_Ioo] at hn
    omega
  · have h2 := (hmem n).1 hn
    simp only [h, if_pos h2]
    exact mul_pos (zpow_pos hwm _) (hGpos _ h2)
  · have hy := (hmem n).1 hn
    set y : ℤ := (n : ℤ) - N m with hydef
    have hny : (N m + y).toNat = n := by omega
    obtain ⟨q0, q1, q2, q3⟩ := hm y (Or.inl hy)
    rw [hny] at q0 q1 q2 q3
    have hyl : |(y : ℝ)| ≤ l := by exact_mod_cast hy.le
    have hu : (l : ℝ) ≤ (l : ℝ) ^ 2 - (y : ℝ) ^ 2 := by
      have h2 : |(y : ℝ)| ≤ l - 1 := by
        have : |y| ≤ l - 1 := by omega
        exact_mod_cast this
      have h3 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
      rw [← sq_abs (y : ℝ)]
      nlinarith [abs_nonneg (y : ℝ)]
    have hq := quartic_lt hNpos hlN2 (by exact_mod_cast hl1) hu hyl hc q0 q1 q2 q3
      (S4 := ∑ j ∈ J, (j : ℝ) ^ 4 * (a n j * w m ^ j))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity)
        (mul_nonneg (ha n j) (zpow_pos hwm _).le)) hKc
    have hE : ∑ j ∈ J, a n j * w m ^ j * G (y + j) =
        ((l : ℝ) ^ 2 - (y : ℝ) ^ 2) * (5 * (l : ℝ) ^ 2 - (y : ℝ) ^ 2) * ∑ j ∈ J, a n j * w m ^ j +
        (4 * (y : ℝ) ^ 3 - 12 * (l : ℝ) ^ 2 * y) * ∑ j ∈ J, (j : ℝ) * (a n j * w m ^ j) -
        6 * ((l : ℝ) ^ 2 - (y : ℝ) ^ 2) * ∑ j ∈ J, (j : ℝ) ^ 2 * (a n j * w m ^ j) +
        4 * y * ∑ j ∈ J, (j : ℝ) ^ 3 * (a n j * w m ^ j) +
        ∑ j ∈ J, (j : ℝ) ^ 4 * (a n j * w m ^ j) := by
      simp only [G, Int.cast_add]
      rw [sum_mul_quartic_add J (fun j => a n j * w m ^ j) (fun j => (j : ℝ)) l y]
      simp only [mul_comm]
    rw [← hE] at hq
    have h2 : h n = w m ^ (n : ℤ) * G y := if_pos hy
    calc h n = w m ^ (n : ℤ) * G y := h2
      _ < w m ^ (n : ℤ) * ∑ j ∈ J, a n j * w m ^ j * G (y + j) := by
          exact mul_lt_mul_of_pos_left hq (zpow_pos hwm _)
      _ = ∑ j ∈ J, a n j * (w m ^ ((n : ℤ) + j) * G ((n : ℤ) + j - N m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zpow_add₀ hwm.ne', show (n : ℤ) + j - N m = y + j by omega]
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hhG _ ?_) (ha n j)
          have h3 := hb j hj
          rw [abs_lt] at hy
          rw [abs_le] at h3 ⊢
          omega

end Subharmonic

end
