/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Module.Cardinality
import PricedGrammars.Classical.Analysis.CriticalWindowSubharmonic

/-!
# Subharmonic functions on a window of a strip with critical rows

A strip has the points `(n, φ)`, `n` a level and `φ` one of finitely many indices. A mean step has
nonnegative weights `a_n(φ, (j, ψ))` for the points `(n + j, ψ)`, with limits `α` as `n → ∞` and
corrections `d/n`. Let the limits be stochastic over a set `C` of indices, and let real shifts
`s(φ)` make the mean of `j + s(ψ) − s(φ)` zero at each index of `C`. If a first-order term,
corrected by some function `w` of the index, is positive at each index of `C`, and a tilt and a
second shift remove the first-order part of the drift, then the mean step increases, strictly on its
support, some nonnegative function with finite support at high levels. The function is a quartic in
the shifted level on a window of width of the order of the square root of the level.

## Main definitions

* `Subharmonic.tiltedWeight` — the step weights of the tilted and corrected function.

## Main results

* `Subharmonic.quartic_lt_of_gap` — the inequality of the quartic at a point a fixed distance
  inside the window.
* `Subharmonic.tendsto_mul_tiltedWeight_sub` — the first-order term of the tilted weights.
* `Subharmonic.eventually_tiltedWeight_moments` — the four moment sums of the tilted weights along
  windows of width `o(N)` around a level `N`.
* `Subharmonic.exists_finset_lt_sum_strip` — the function.

## Modeling decisions

* The shifts are real, so that the shifted levels are not integers. The half-width of the window is
  chosen so that no shifted level comes near its ends.
* An exponential tilt `t` and a second shift `s'` of order one over the level remove the
  first-order part of the drift; both are hypotheses here.

## Scope

* No tilt or shift is constructed. Weights only; no probability is asked of them.

## Tags

subharmonic function, strip, critical, first-order correction, quartic
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Subharmonic

/-- **The inequality of the quartic at a point of the window** at which `l² − y² ≥ g l`,
`0 < g ≤ 1`: let `l² = K N` with `l, N > 0`, `|y| ≤ l`, and let numbers `S0, …, S4` and `B`, `c > 0`
satisfy `c ≤ N (S0 − 1)`, `|N S1| ≤ g c / 6`, `S2 ≤ B`, `|S3| ≤ B`, `S4 ≥ 0` and `10 B < 2 c K g`.
Then `q = (l² − y²)(5 l² − y²)` is less than
`q S0 + (4 y³ − 12 l² y) S1 − 6 (l² − y²) S2 + 4 y S3 + S4`. -/
theorem quartic_lt_of_gap {l y N K c B g S0 S1 S2 S3 S4 : ℝ} (hN : 0 < N) (hK : l ^ 2 = K * N)
    (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1) (hu : g * l ≤ l ^ 2 - y ^ 2) (hy : |y| ≤ l)
    (hc : 0 < c) (h0 : c ≤ N * (S0 - 1)) (h1 : |N * S1| ≤ g * c / 6) (h2 : S2 ≤ B)
    (h3 : |S3| ≤ B) (h4 : 0 ≤ S4) (hKc : 10 * B < 2 * c * K * g) :
    (l ^ 2 - y ^ 2) * (5 * l ^ 2 - y ^ 2) <
      (l ^ 2 - y ^ 2) * (5 * l ^ 2 - y ^ 2) * S0 + (4 * y ^ 3 - 12 * l ^ 2 * y) * S1 -
        6 * (l ^ 2 - y ^ 2) * S2 + 4 * y * S3 + S4 := by
  -- the case `g = 1` at `l / g`, `y / g` and `N / g²`
  have hg0 := hg.ne'
  have hB : 0 ≤ B := (abs_nonneg _).trans h3
  have hu' : l / g ≤ (l / g) ^ 2 - (y / g) ^ 2 := by
    rw [show (l / g) ^ 2 - (y / g) ^ 2 = (l ^ 2 - y ^ 2) / g ^ 2 by ring,
      show l / g = g * l / g ^ 2 by field_simp]
    gcongr
  have h1' : |N / g ^ 2 * (S1 / g)| ≤ c / g ^ 2 / 6 := by
    rw [show N / g ^ 2 * (S1 / g) = N * S1 / g ^ 3 by ring, abs_div,
      abs_of_pos (pow_pos hg 3), div_le_iff₀ (pow_pos hg 3)]
    exact h1.trans (le_of_eq (by field_simp))
  have h2' : S2 / g ^ 2 ≤ B / g ^ 3 :=
    (div_le_div_of_nonneg_right h2 (by positivity)).trans
      (div_le_div_of_nonneg_left hB (pow_pos hg 3) (pow_le_pow_of_le_one hg.le hg1 (by norm_num)))
  have h3' : |S3 / g ^ 3| ≤ B / g ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hg 3)]
    exact div_le_div_of_nonneg_right h3 (by positivity)
  have hKc' : 10 * (B / g ^ 3) < 2 * (c / g ^ 2) * K := by
    rw [show 2 * (c / g ^ 2) * K = 2 * c * K * g / g ^ 3 by field_simp, mul_div_assoc']
    exact div_lt_div_of_pos_right hKc (pow_pos hg 3)
  have hq := quartic_lt (l := l / g) (y := y / g) (N := N / g ^ 2) (K := K) (c := c / g ^ 2)
    (B := B / g ^ 3) (S0 := S0) (S1 := S1 / g) (S2 := S2 / g ^ 2) (S3 := S3 / g ^ 3)
    (S4 := S4 / g ^ 4) (div_pos hN (pow_pos hg 2)) (by rw [div_pow, hK]; ring) (div_pos hl hg) hu'
    (by rw [abs_div, abs_of_pos hg]; exact div_le_div_of_nonneg_right hy hg.le)
    (div_pos hc (pow_pos hg 2))
    ((div_le_div_of_nonneg_right h0 (by positivity)).trans (le_of_eq (by ring)))
    h1' h2' h3' (div_nonneg h4 (by positivity)) hKc'
  have h5 := mul_lt_mul_of_pos_left hq (pow_pos hg 4)
  refine lt_of_eq_of_lt ?_ (h5.trans_eq ?_) <;> field_simp

/-- Real shifts: some half-width offset `θ ∈ (0, 1)` and a distance `g > 0` keep `θ − s(φ)` and
`θ + s(φ)` away from the integers, one `g` for finitely many indices. -/
theorem exists_offset {Φ : Type*} [Finite Φ] (s : Φ → ℝ) :
    ∃ θ g : ℝ, 0 < θ ∧ 0 < g ∧ g ≤ 1 ∧ ∀ φ, ∀ k : ℤ, 2 * g ≤ |θ - s φ - k| ∧
      2 * g ≤ |θ + s φ - k| := by
  have hcount : (⋃ φ, (Set.range (fun k : ℤ => s φ + k) ∪
      Set.range fun k : ℤ => -s φ + k)).Countable :=
    Set.countable_iUnion fun φ => (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨θ, hθ, hθ'⟩ := (hcount.dense_compl ℝ).inter_open_nonempty (Set.Ioo 0 1) isOpen_Ioo
    ⟨1 / 2, by norm_num, by norm_num⟩
  have hdist : ∀ r : ℝ, (∀ k : ℤ, r ≠ k) → 0 < |r - round r| := fun r hr =>
    abs_pos.2 (sub_ne_zero.2 (hr _))
  have h1 : ∀ φ, 0 < |θ - s φ - round (θ - s φ)| := fun φ => hdist _ fun k hk => hθ'
    (Set.mem_iUnion.2 ⟨φ, Or.inl ⟨k, by simp only; linarith⟩⟩)
  have h2 : ∀ φ, 0 < |θ + s φ - round (θ + s φ)| := fun φ => hdist _ fun k hk => hθ'
    (Set.mem_iUnion.2 ⟨φ, Or.inr ⟨k, by simp only; linarith⟩⟩)
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ φ, 2 * g ≤ |θ - s φ - round (θ - s φ)| ∧
      2 * g ≤ |θ + s φ - round (θ + s φ)| := by
    refine eventually_all.2 fun φ => ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (h1 φ))),
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos (h2 φ)))] with g g1 g2
    rw [Set.mem_Iio] at g1 g2
    constructor <;> linarith
  obtain ⟨g, ⟨hg, hg1⟩, hg0⟩ := ((h3.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    self_mem_nhdsWithin).exists
  exact ⟨θ, g, hθ.1, hg0, hg1, fun φ k => ⟨(hg φ).1.trans (round_le _ _),
    (hg φ).2.trans (round_le _ _)⟩⟩

/-- `N(e^{t x_N/N} − 1) → t x` when `x_N → x` and `N → ∞`. -/
theorem tendsto_mul_exp_sub_one {ι : Type*} {f : Filter ι} {N x : ι → ℝ} (hN : Tendsto N f atTop)
    {x₀ : ℝ} (hx : Tendsto x f (𝓝 x₀)) (t : ℝ) :
    Tendsto (fun m => N m * (Real.exp (t / N m * x m) - 1)) f (𝓝 (t * x₀)) := by
  have h0 : Tendsto (fun m => t / N m * x m) f (𝓝 0) := by
    simpa using (hN.const_div_atTop t).mul hx
  have h1 : Tendsto (fun m => N m * (t / N m * x m)) f (𝓝 (t * x₀)) :=
    (hx.const_mul t).congr' ((hN.eventually_gt_atTop 0).mono fun m hm => by field_simp)
  have h2 : Tendsto (fun m => N m * (t / N m * x m) ^ 2) f (𝓝 0) := by
    have := h1.mul h0
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have h3 : Tendsto (fun m => N m * (Real.exp (t / N m * x m) - 1 - t / N m * x m)) f (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hN.eventually_gt_atTop 0,
      (h0.abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp))] with m hm hm1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hm1) hm.le
  have h4 := h3.add h1
  rw [zero_add] at h4
  exact h4.congr fun m => by ring

/-- **The four moment conditions along windows.** Let `N_m → ∞`, limits `α` with `Σ α = 1`,
`Σ α X = 0`, `Σ α X² < B` and `|Σ α X³| < B`, weights `b_m` with `N_m(b_m − α) → e` and `Σ e > c`,
steps `X_m = X + r/N_m` with `Σ (e X + α r) = 0`, and `δ > 0`. Then eventually along `m`:
`c ≤ N_m (Σ b_m − 1)`, `|N_m Σ b_m X_m| ≤ δ`, `Σ b_m X_m² ≤ B` and `|Σ b_m X_m³| ≤ B`. -/
theorem eventually_moments {ι : Type*} {f : Filter ι} {κ : Type*} {J : Finset κ} {N : ι → ℝ}
    (hN : Tendsto N f atTop) {b : ι → κ → ℝ} {α e X r : κ → ℝ}
    (hb : ∀ y ∈ J, Tendsto (fun m => N m * (b m y - α y)) f (𝓝 (e y)))
    (h1 : ∑ y ∈ J, α y = 1) (h2 : ∑ y ∈ J, α y * X y = 0) {c B δ : ℝ} (hc : c < ∑ y ∈ J, e y)
    (h3 : ∑ y ∈ J, (e y * X y + α y * r y) = 0) (hδ : 0 < δ)
    (hB2 : ∑ y ∈ J, α y * X y ^ 2 < B) (hB3 : |∑ y ∈ J, α y * X y ^ 3| < B) :
    ∀ᶠ m in f, c ≤ N m * (∑ y ∈ J, b m y - 1) ∧
      |N m * ∑ y ∈ J, b m y * (X y + r y / N m)| ≤ δ ∧
      ∑ y ∈ J, b m y * (X y + r y / N m) ^ 2 ≤ B ∧
      |∑ y ∈ J, b m y * (X y + r y / N m) ^ 3| ≤ B := by
  have hX : ∀ y, Tendsto (fun m => X y + r y / N m) f (𝓝 (X y)) := fun y => by
    simpa using (hN.const_div_atTop (r y)).const_add (X y)
  have hbα : ∀ y ∈ J, Tendsto (fun m => b m y) f (𝓝 (α y)) := fun y hy =>
    tendsto_of_tendsto_mul_sub_of_atTop hN (hb y hy)
  have t0 : Tendsto (fun m => N m * (∑ y ∈ J, b m y - 1)) f (𝓝 (∑ y ∈ J, e y)) := by
    refine (tendsto_finsetSum J hb).congr fun m => ?_
    rw [← h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have t1 : Tendsto (fun m => N m * ∑ y ∈ J, b m y * (X y + r y / N m)) f (𝓝 0) := by
    have h4 := (tendsto_finsetSum J fun y hy => ((hb y hy).mul (hX y)).add_const (α y * r y))
    rw [h3] at h4
    refine h4.congr' ((hN.eventually_gt_atTop 0).mono fun m hm => ?_)
    have h5 : N m * ∑ y ∈ J, b m y * (X y + r y / N m) =
        N m * ∑ y ∈ J, b m y * (X y + r y / N m) - N m * ∑ y ∈ J, α y * X y := by
      rw [h2, mul_zero, sub_zero]
    beta_reduce
    rw [h5, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    field_simp
    ring
  have t2 := tendsto_finsetSum J fun y hy => (hbα y hy).mul ((hX y).pow 2)
  have t3 := tendsto_finsetSum J fun y hy => (hbα y hy).mul ((hX y).pow 3)
  filter_upwards [t0.eventually_const_lt hc, t1.abs.eventually_lt_const (by simpa using hδ),
    t2.eventually_lt_const hB2, t3.abs.eventually_lt_const hB3] with m m0 m1 m2 m3
  exact ⟨m0.le, m1.le, m2.le, m3.le⟩

section Strip

variable {Φ : Type*} {J : Φ → Finset (ℤ × Φ)} {a : ℕ → Φ → ℤ × Φ → ℝ} {α d : Φ → ℤ × Φ → ℝ}
  {s s' w : Φ → ℝ} {t : ℝ}

/-- The step weight of the tilted and corrected function: at the reference `y = (j, ψ)` of the index
`φ` and the level `N`, the number `a` times `(1 + w(ψ)/N) (1 + w(φ)/N)⁻¹` times
`exp ((t/N)(j + s(ψ) − s(φ) + (s'(ψ) − s'(φ))/N))`. -/
def tiltedWeight (s s' w : Φ → ℝ) (t N : ℝ) (φ : Φ) (y : ℤ × Φ) (a : ℝ) : ℝ :=
  a * ((1 + w y.2 / N) * (1 + w φ / N)⁻¹ *
    Real.exp (t / N * (y.1 + s y.2 - s φ + (s' y.2 - s' φ) / N)))

/-- The tilted weights converge to the limits with a first-order term: if `N_m → ∞`, `n_m → ∞`,
`n_m/N_m → 1` and `n (a_n(φ, y) − α(φ, y)) → d(φ, y)`, then `N_m` times the difference of the tilted
weight of `a_{n_m}(φ, y)` and `α(φ, y)` tends to `d + α (w(ψ) − w(φ) + t (j + s(ψ) − s(φ)))` at the
reference `y = (j, ψ)`. -/
theorem tendsto_mul_tiltedWeight_sub {ι : Type*} {f : Filter ι} {N : ι → ℝ} {n : ι → ℕ}
    (hN : Tendsto N f atTop) (hn : Tendsto n f atTop)
    (hratio : Tendsto (fun m => (n m : ℝ) / N m) f (𝓝 1)) {φ : Φ} {y : ℤ × Φ}
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a n φ y - α φ y)) atTop (𝓝 (d φ y))) :
    Tendsto (fun m => N m * (tiltedWeight s s' w t (N m) φ y (a (n m) φ y) - α φ y)) f
      (𝓝 (d φ y + α φ y * (w y.2 - w φ + t * (y.1 + s y.2 - s φ)))) := by
  have hw : ∀ ψ, Tendsto (fun m => 1 + w ψ / N m) f (𝓝 1) := fun ψ => by
    simpa using (hN.const_div_atTop (w ψ)).const_add 1
  have hX : Tendsto (fun m => (y.1 + s y.2 - s φ + (s' y.2 - s' φ) / N m : ℝ)) f
      (𝓝 (y.1 + s y.2 - s φ)) := by
    simpa using (hN.const_div_atTop (s' y.2 - s' φ)).const_add (y.1 + s y.2 - s φ : ℝ)
  -- the exponential, the two factors and the weight
  have t1 := tendsto_mul_exp_sub_one hN hX t
  have h0 : Tendsto (fun m => (N m)⁻¹) f (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hexp : Tendsto (fun m => Real.exp (t / N m * (y.1 + s y.2 - s φ + (s' y.2 - s' φ) / N m)))
      f (𝓝 1) := by
    have h2 := (hN.const_div_atTop t).mul hX
    rw [zero_mul] at h2
    have h3 := (Real.continuous_exp.tendsto 0).comp h2
    rw [Real.exp_zero] at h3
    exact h3
  have t2 : Tendsto (fun m => N m * ((1 + w y.2 / N m) * (1 + w φ / N m)⁻¹ - 1)) f
      (𝓝 (w y.2 - w φ)) := by
    have h2 := ((hw φ).inv₀ one_ne_zero).const_mul (w y.2 - w φ)
    rw [inv_one, mul_one] at h2
    refine h2.congr' (((hN.eventually_gt_atTop 0).and
      ((hw φ).eventually_const_lt one_pos)).mono fun m hm => ?_)
    have h3 := hm.1.ne'
    have h4 : (1 + w φ / N m) * (1 + w φ / N m)⁻¹ = 1 := mul_inv_cancel₀ hm.2.ne'
    have h5 : w y.2 - w φ = N m * ((1 + w y.2 / N m) - (1 + w φ / N m)) := by
      field_simp
      ring
    calc _ = N m * ((1 + w y.2 / N m) - (1 + w φ / N m)) * (1 + w φ / N m)⁻¹ := by rw [← h5]
      _ = N m * ((1 + w y.2 / N m) * (1 + w φ / N m)⁻¹ -
            (1 + w φ / N m) * (1 + w φ / N m)⁻¹) := by ring
      _ = _ := by rw [h4]
  have t3 : Tendsto (fun m => N m * (a (n m) φ y - α φ y)) f (𝓝 (d φ y)) :=
    tendsto_mul_sub_comp_of_tendsto_div hn hratio hlim
  have h6 := (t3.mul ((((hw y.2).mul ((hw φ).inv₀ one_ne_zero))).mul hexp)).add
    (((t2.mul hexp).add t1).const_mul (α φ y))
  simp only [inv_one, mul_one] at h6
  refine h6.congr fun m => ?_
  rw [tiltedWeight]
  ring

/-- **The four moment sums of the tilted weights along windows.** Levels `N_m → ∞` and half-widths
`W_m` with `W_m/N_m → 0`. At each index `φ` of `C`, with `X = j + s(ψ) − s(φ)` at the reference
`(j, ψ)`: `n(a_n(φ, y) − α(φ, y)) → d(φ, y)`, `Σ α = 1`, `Σ α X = 0`,
`c < Σ (d + α (w(ψ) − w(φ)))` and
`Σ ((d + α (w(ψ) − w(φ) + t X)) X + α (s'(ψ) − s'(φ))) = 0`. Then, with `δ > 0` and with `B` above
`Σ α X²` and `|Σ α X³|`, eventually for every `φ` of `C` and every `|x| ≤ W_m`, at the level
`⌊N_m⌋ + x` the tilted weights `b` and the steps `X_m = X + (s'(ψ) − s'(φ))/N_m` satisfy
`c ≤ N_m(Σ b − 1)`, `|N_m Σ b X_m| ≤ δ`, `Σ b X_m² ≤ B` and `|Σ b X_m³| ≤ B`. -/
theorem eventually_tiltedWeight_moments {C : Finset Φ} {N W : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hW : Tendsto (fun m => W m / N m) atTop (𝓝 0))
    (hlim : ∀ φ ∈ C, ∀ y ∈ J φ, Tendsto (fun n : ℕ => (n : ℝ) * (a n φ y - α φ y)) atTop
      (𝓝 (d φ y)))
    (h1 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y = 1)
    (h2 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) = 0)
    (h4 : ∀ φ ∈ C, ∑ y ∈ J φ, ((d φ y + α φ y * (w y.2 - w φ + t * (y.1 + s y.2 - s φ))) *
      (y.1 + s y.2 - s φ) + α φ y * (s' y.2 - s' φ)) = 0)
    {c B δ : ℝ} (hcD : ∀ φ ∈ C, c < ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)))
    (hB : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 2 < B ∧
      |∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 3| < B) (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ φ ∈ C, ∀ x : ℤ, |(x : ℝ)| ≤ W m →
      c ≤ N m * (∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (⌊N m⌋₊ + x).toNat φ y) - 1) ∧
      |N m * ∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (⌊N m⌋₊ + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m)| ≤ δ ∧
      ∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (⌊N m⌋₊ + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m) ^ 2 ≤ B ∧
      |∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (⌊N m⌋₊ + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m) ^ 3| ≤ B := by
  set M : ℕ → ℕ := fun m => ⌊N m⌋₊ with hM
  have hwin : ∀ᶠ m in atTop, ∀ φ ∈ C, ∀ x ∈ {x : ℤ | |(x : ℝ)| ≤ W m ∨ x = 0},
      c ≤ N m * (∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (M m + x).toNat φ y) - 1) ∧
      |N m * ∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (M m + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m)| ≤ δ ∧
      ∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (M m + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m) ^ 2 ≤ B ∧
      |∑ y ∈ J φ, tiltedWeight s s' w t (N m) φ y (a (M m + x).toNat φ y) *
        ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N m) ^ 3| ≤ B := by
    refine (Filter.eventually_all_finset C).2 fun φ hφ =>
      eventually_forall_of_forall_seq (fun m => ⟨0, Or.inr rfl⟩) fun x hx => ?_
    have hk : Tendsto (fun m => (((M m : ℤ) + x m : ℤ) : ℝ) / N m) atTop (𝓝 1) := by
      have h5 : Tendsto (fun m => |W m / N m| + 1 / N m) atTop (𝓝 0) := by
        simpa using hW.abs.add (hN.const_div_atTop 1)
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' ((hN.eventually_gt_atTop 0).mono fun m m0 => ?_) h5
      have hxb : |(x m : ℝ)| ≤ |W m| := by
        rcases hx m with h | h
        · exact h.trans (le_abs_self _)
        · simp [h]
      have f1 := Nat.floor_le m0.le
      have f2 := Nat.lt_floor_add_one (N m)
      have hx1 := abs_le.1 hxb
      rw [Real.norm_eq_abs, div_sub_one m0.ne', abs_div, abs_div, abs_of_pos m0, ← add_div]
      refine div_le_div_of_nonneg_right (abs_le.2 ?_) m0.le
      push_cast
      simp only [hM]
      constructor <;> linarith
    obtain ⟨hratio, hnt⟩ := tendsto_toNat_div_and_atTop hN hk
    refine eventually_moments (e := fun y => d φ y + α φ y * (w y.2 - w φ +
      t * (y.1 + s y.2 - s φ))) (r := fun y => s' y.2 - s' φ) (X := fun y => y.1 + s y.2 - s φ)
      hN (fun y hy => tendsto_mul_tiltedWeight_sub hN hnt hratio (hlim φ hφ y hy)) (h1 φ hφ)
      (h2 φ hφ) ?_ (h4 φ hφ) hδ (hB φ hφ).1 (hB φ hφ).2
    have h5 : ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ + t * (y.1 + s y.2 - s φ))) =
        ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)) +
          t * ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h5, h2 φ hφ, mul_zero, add_zero]
    exact hcD φ hφ
  filter_upwards [hwin] with m hm φ hφ x hx
  exact hm φ hφ x (Or.inl hx)

/-- Let `x = k + σ + ρ` with `k` an integer and `|ρ| ≤ g`, let `l = m + θ` with `m` an integer, and
let `θ − σ` and `θ + σ` be at distance at least `2g` from every integer. If `|x| < l`, then
`g l ≤ l² − x²`. -/
private theorem mul_le_sq_sub_sq_of_offset {θ σ ρ x g l : ℝ} {k m : ℤ} (hl : l = m + θ)
    (hx : x = k + σ + ρ) (hρ : |ρ| ≤ g)
    (hgap : ∀ i : ℤ, 2 * g ≤ |θ - σ - i| ∧ 2 * g ≤ |θ + σ - i|) (h : |x| < l) :
    g * l ≤ l ^ 2 - x ^ 2 := by
  have h5 := abs_le.1 hρ
  have h6 := abs_lt.1 h
  have hg : 0 ≤ g := (abs_nonneg _).trans hρ
  have h7 : g ≤ l - x := by
    have h8 := (hgap (k - m)).1
    have h9 : l - x = (θ - σ - ((k - m : ℤ) : ℝ)) - ρ := by
      rw [hl, hx]
      push_cast
      ring
    rcases le_abs.1 h8 with h10 | h10 <;> linarith
  have h7' : g ≤ l + x := by
    have h8 := (hgap (-k - m)).2
    have h9 : l + x = (θ + σ - ((-k - m : ℤ) : ℝ)) + ρ := by
      rw [hl, hx]
      push_cast
      ring
    rcases le_abs.1 h8 with h10 | h10 <;> linarith
  rcases le_or_gt 0 x with h8 | h8 <;> nlinarith

/-- **A finitely supported function that the mean step of a critical strip increases.** Finitely
many indices, a nonempty set `C` of them, finitely many references `J(φ)`, `φ ∈ C`, all with index
in `C`; weights `a_n(φ, y) ≥ 0` with `n(a_n(φ, y) − α(φ, y)) → d(φ, y)`. With
`X = j + s(ψ) − s(φ)` at the reference `(j, ψ)`, let at each index `φ` of `C`: `Σ α = 1`,
`Σ α X = 0`, `Σ (d + α (w(ψ) − w(φ))) > 0`, and
`Σ ((d + α (w(ψ) − w(φ) + t X)) X + α (s'(ψ) − s'(φ))) = 0`. Then at or above every level there is a
function `h ≥ 0`, positive exactly on a nonempty finite set, with `h(n, φ) < Σ a_n(φ, y) h(n + y)`
at each point of the set. -/
theorem exists_finset_lt_sum_strip [Finite Φ] {C : Finset Φ} (hC : C.Nonempty)
    (hJ : ∀ φ ∈ C, ∀ y ∈ J φ, y.2 ∈ C) (ha : ∀ n φ y, 0 ≤ a n φ y)
    (hlim : ∀ φ ∈ C, ∀ y ∈ J φ, Tendsto (fun n : ℕ => (n : ℝ) * (a n φ y - α φ y)) atTop
      (𝓝 (d φ y)))
    (h1 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y = 1)
    (h2 : ∀ φ ∈ C, ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) = 0)
    (h3 : ∀ φ ∈ C, 0 < ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)))
    (h4 : ∀ φ ∈ C, ∑ y ∈ J φ, ((d φ y + α φ y * (w y.2 - w φ + t * (y.1 + s y.2 - s φ))) *
      (y.1 + s y.2 - s φ) + α φ y * (s' y.2 - s' φ)) = 0) (n₁ : ℕ) :
    ∃ (F : Finset (ℕ × Φ)) (h : ℤ × Φ → ℝ), F.Nonempty ∧ (∀ x, 0 ≤ h x) ∧
      (∀ R ∈ F, n₁ ≤ R.1 ∧ R.2 ∈ C ∧ 0 < h (R.1, R.2)) ∧
      (∀ R : ℕ × Φ, R ∉ F → h (R.1, R.2) = 0) ∧
      ∀ R ∈ F, h (R.1, R.2) < ∑ y ∈ J R.2, a R.1 R.2 y * h (R.1 + y.1, y.2) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  obtain ⟨θ, g, hθ, hg, hg1, hgap⟩ := exists_offset s
  -- one margin and one bound for all the indices
  obtain ⟨c, hc, hcD⟩ : ∃ c : ℝ, 0 < c ∧ ∀ φ ∈ C,
      c < ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)) := by
    have h5 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ φ ∈ C,
        c < ∑ y ∈ J φ, (d φ y + α φ y * (w y.2 - w φ)) :=
      (Filter.eventually_all_finset C).2 fun φ hφ =>
        nhdsWithin_le_nhds (Iio_mem_nhds (h3 φ hφ))
    obtain ⟨c, h6, h7⟩ := (h5.and self_mem_nhdsWithin).exists
    exact ⟨c, h7, h6⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ φ, ∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 2 < B ∧
      |∑ y ∈ J φ, α φ y * (y.1 + s y.2 - s φ) ^ 3| < B :=
    (eventually_all.2 fun φ => (eventually_gt_atTop _).and (eventually_gt_atTop _)).exists
      (f := atTop)
  obtain ⟨K, hK0, hKc⟩ : ∃ K : ℝ, 0 < K ∧ 10 * B < 2 * c * K * g := by
    refine ⟨max 1 (10 * B / (2 * c * g) + 1), lt_max_of_lt_left one_pos, ?_⟩
    have h5 : 10 * B / (2 * c * g) < max 1 (10 * B / (2 * c * g) + 1) :=
      lt_max_of_lt_right (lt_add_one _)
    rw [div_lt_iff₀ (by positivity)] at h5
    linarith
  -- the scales
  let l : ℕ → ℝ := fun m => m + θ
  let N : ℕ → ℝ := fun m => l m ^ 2 / K
  let M : ℕ → ℕ := fun m => ⌊N m⌋₊
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hN : Tendsto N atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hl).atTop_div_const hK0
  have hNl : Tendsto (fun m => N m / l m) atTop atTop := by
    refine (hl.atTop_div_const hK0).congr' ((hl.eventually_gt_atTop 0).mono fun m hm => ?_)
    simp only [N]
    field_simp
  -- a bound for the steps and the shifts
  obtain ⟨S, hS0, hSs, hSJ⟩ : ∃ S : ℝ, 0 ≤ S ∧ (∀ φ, |s φ| ≤ S ∧ |s' φ| ≤ S) ∧
      ∀ φ, ∀ y ∈ J φ, |(y.1 : ℝ)| ≤ S := by
    obtain ⟨S, h5, h6, h7⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((eventually_all.2 fun φ : Φ => (eventually_ge_atTop |s φ|).and
        (eventually_ge_atTop |s' φ|)).and (eventually_all.2 fun φ : Φ =>
          (Filter.eventually_all_finset (J φ)).2 fun y _ =>
            eventually_ge_atTop |(y.1 : ℝ)|))).exists
    exact ⟨S, h5, h6, h7⟩
  -- the moments on the windows
  let b : ℕ → ℕ → ∀ φ : Φ, ℤ × Φ → ℝ := fun m n φ y => tiltedWeight s s' w t (N m) φ y (a n φ y)
  have hW : Tendsto (fun m => (l m + 3 * S + 1) / N m) atTop (𝓝 0) := by
    have h6 := (hNl.inv_tendsto_atTop).add (hN.const_div_atTop (3 * S + 1))
    rw [add_zero] at h6
    refine h6.congr fun m => ?_
    simp only [Pi.inv_apply, inv_div]
    ring
  have hwin := eventually_tiltedWeight_moments (J := J) (t := t) hN hW hlim h1 h2 h4 hcD
    (fun φ _ => hB φ) (show 0 < g * c / 6 by positivity)
  -- one large window
  have hw1 : ∀ᶠ m in atTop, ∀ φ, 0 < 1 + w φ / N m := eventually_all.2 fun φ => by
    have h5 : Tendsto (fun m => 1 + w φ / N m) atTop (𝓝 1) := by
      simpa using (hN.const_div_atTop (w φ)).const_add 1
    exact h5.eventually_const_lt one_pos
  obtain ⟨m, hm, hwm, hNS, hlS, hNlm⟩ := (hwin.and (hw1.and
    ((hN.eventually_ge_atTop (S / g + S + 1)).and ((hl.eventually_ge_atTop (6 * S + 4)).and
      (hNl.eventually_ge_atTop (n₁ + 3)))))).exists
  set l₀ := l m with hl₀
  set N₀ := N m with hN₀
  have hl0 : 0 < l₀ := by linarith
  have hSg : 0 ≤ S / g := by positivity
  have hN0 : 0 < N₀ := by linarith
  have hK : l₀ ^ 2 = K * N₀ := by
    simp only [hN₀, N, ← hl₀]
    field_simp
  have hs'N : ∀ φ, |s' φ / N₀| ≤ min 1 g := fun φ => by
    rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have h5 := (hSs φ).2
    have h6 : S ≤ g * N₀ := by
      have : S / g ≤ N₀ := by linarith
      rwa [div_le_iff₀ hg, mul_comm] at this
    rcases min_choice 1 g with h7 | h7 <;> rw [h7] <;> linarith
  -- the shifted level and the function
  let ξ : ℤ × Φ → ℝ := fun p => ((p.1 - M m : ℤ) : ℝ) + s p.2 + s' p.2 / N₀
  let ω : ℤ × Φ → ℝ := fun p => (1 + w p.2 / N₀) * Real.exp (t / N₀ * ξ p)
  let h : ℤ × Φ → ℝ := fun p => if p.2 ∈ C ∧ |ξ p| < l₀ then ω p * quartic l₀ (ξ p) else 0
  have hω : ∀ p, 0 < ω p := fun p => mul_pos (hwm p.2) (Real.exp_pos _)
  have hξ : ∀ p : ℤ × Φ, |ξ p - ((p.1 - M m : ℤ) : ℝ)| ≤ S + 1 := fun p => by
    have h5 := abs_le.1 (hSs p.2).1
    have h6 := abs_le.1 ((hs'N p.2).trans (min_le_left _ _))
    rw [show ξ p - ((p.1 - M m : ℤ) : ℝ) = s p.2 + s' p.2 / N₀ by simp only [ξ]; ring, abs_le]
    constructor <;> linarith
  -- no shifted level comes near the ends of the window
  have hedge : ∀ p : ℤ × Φ, |ξ p| < l₀ → g * l₀ ≤ l₀ ^ 2 - ξ p ^ 2 := fun p hp =>
    mul_le_sq_sub_sq_of_offset (k := p.1 - M m) (m := (m : ℤ)) (σ := s p.2) (θ := θ)
      (show l₀ = ((m : ℤ) : ℝ) + θ by rw [hl₀, Int.cast_natCast]) rfl
      ((hs'N p.2).trans (min_le_right _ _)) (hgap p.2) hp
  have hhge : ∀ p : ℤ × Φ, p.2 ∈ C → |ξ p| ≤ 2 * l₀ → ω p * quartic l₀ (ξ p) ≤ h p :=
    fun p hp hle => by
      by_cases h5 : |ξ p| < l₀
      · exact (if_pos (show p.2 ∈ C ∧ |ξ p| < l₀ from ⟨hp, h5⟩)).ge
      · rw [show h p = 0 from if_neg fun h6 => h5 h6.2]
        exact mul_nonpos_of_nonneg_of_nonpos (hω p).le
          (quartic_nonpos hl0.le (not_lt.1 h5) hle)
  have hM1 : N₀ - 1 < M m := by
    have := Nat.lt_floor_add_one (N m)
    simp only [M, hN₀]
    linarith
  have hNl2 : (n₁ + 3) * l₀ ≤ N₀ := by rwa [le_div_iff₀ hl0] at hNlm
  -- the points of the window
  have hpt : ∀ (n : ℕ) (φ : Φ), |ξ (n, φ)| < l₀ → n₁ ≤ n ∧ n ≤ M m + ⌈2 * l₀⌉₊ ∧
      |(((n : ℤ) - M m : ℤ) : ℝ)| ≤ l₀ + 3 * S + 1 := fun n φ hn => by
    have h5 := abs_le.1 (hξ (n, φ))
    have h6 := abs_lt.1 hn
    have h7 : (((n : ℤ) - M m : ℤ) : ℝ) = (n : ℝ) - M m := by push_cast; ring
    simp only [h7] at h5 ⊢
    have h8 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · have : (n₁ : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    · have h9 := Nat.le_ceil (2 * l₀)
      have : (n : ℝ) ≤ M m + ⌈2 * l₀⌉₊ := by linarith
      exact_mod_cast this
    · rw [abs_le]
      constructor <;> linarith
  let F : Finset (ℕ × Φ) := ((Finset.range (M m + ⌈2 * l₀⌉₊ + 1)) ×ˢ C).filter
    fun R => |ξ (R.1, R.2)| < l₀
  have hF : ∀ R : ℕ × Φ, R ∈ F ↔ R.2 ∈ C ∧ |ξ (R.1, R.2)| < l₀ := fun R => by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h5 => ⟨h5.1.2, h5.2⟩, fun h5 => ⟨⟨?_, h5.1⟩, h5.2⟩⟩
    exact Nat.lt_succ_of_le (hpt R.1 R.2 h5.2).2.1
  refine ⟨F, h, ?_, fun p => ?_, fun R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  · obtain ⟨φ, hφ⟩ := hC
    refine ⟨(M m, φ), (hF _).2 ⟨hφ, ?_⟩⟩
    have h5 := hξ ((M m : ℕ), φ)
    simp only [sub_self, Int.cast_zero, sub_zero] at h5
    exact h5.trans_lt (by linarith)
  · simp only [h]
    split_ifs with h5
    · exact (mul_pos (hω p) (quartic_pos h5.2)).le
    · exact le_rfl
  · obtain ⟨h5, h6⟩ := (hF R).1 hR
    refine ⟨(hpt _ _ h6).1, h5, ?_⟩
    rw [show h (R.1, R.2) = _ from if_pos ⟨h5, h6⟩]
    exact mul_pos (hω _) (quartic_pos h6)
  · exact if_neg fun h5 => hR ((hF R).2 h5)
  · obtain ⟨n, φ⟩ := R
    obtain ⟨hφ, hx⟩ := (hF _).1 hR
    simp only at hφ hx ⊢
    set x := ξ (n, φ) with hxdef
    obtain ⟨q0, q1, q2, q3⟩ := hm φ hφ (n - M m) (hpt n φ hx).2.2
    rw [show ((M m : ℤ) + ((n : ℤ) - M m)).toNat = n by omega] at q0 q1 q2 q3
    have hb0 : ∀ y, 0 ≤ b m n φ y := fun y => mul_nonneg (ha _ _ _)
      (mul_nonneg (mul_nonneg (hwm _).le (inv_nonneg.2 (hwm _).le)) (Real.exp_pos _).le)
    have hq := quartic_lt_of_gap hN0 hK hl0 hg hg1 (hedge _ hx) hx.le hc q0 q1 q2 q3
      (S4 := ∑ y ∈ J φ, b m n φ y * ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N₀) ^ 4)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hb0 y) (by positivity)) hKc
    rw [← sum_mul_quartic_add] at hq
    have hstep : ∀ y : ℤ × Φ, ξ (n + y.1, y.2) =
        x + ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N₀) := fun y => by
      simp only [hxdef, ξ]
      push_cast
      ring
    calc h (n, φ) = ω (n, φ) * quartic l₀ x := if_pos ⟨hφ, hx⟩
      _ < ω (n, φ) * ∑ y ∈ J φ, b m n φ y *
          quartic l₀ (x + ((y.1 + s y.2 - s φ) + (s' y.2 - s' φ) / N₀)) :=
          mul_lt_mul_of_pos_left hq (hω _)
      _ = ∑ y ∈ J φ, a n φ y * (ω (n + y.1, y.2) * quartic l₀ (ξ (n + y.1, y.2))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have h5 : ω (n + y.1, y.2) = ω (n, φ) * ((1 + w y.2 / N₀) * (1 + w φ / N₀)⁻¹ *
              Real.exp (t / N₀ * (y.1 + s y.2 - s φ + (s' y.2 - s' φ) / N₀))) := by
            simp only [ω]
            rw [hstep y, mul_add, Real.exp_add]
            have h6 : (1 + w φ / N₀) * (1 + w φ / N₀)⁻¹ = 1 := mul_inv_cancel₀ (hwm φ).ne'
            linear_combination -((1 + w y.2 / N₀) * Real.exp (t / N₀ * x) *
              Real.exp (t / N₀ * (y.1 + s y.2 - s φ + (s' y.2 - s' φ) / N₀))) * h6
          rw [h5, hstep y]
          simp only [b, tiltedWeight]
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
            (hhge _ (hJ φ hφ y hy) ?_) (ha _ _ _)
          rw [hstep y]
          have e1 := abs_le.1 (hSJ φ y hy)
          have e2 := abs_le.1 (hSs y.2).1
          have e3 := abs_le.1 (hSs φ).1
          have e4 := abs_le.1 ((hs'N y.2).trans (min_le_left _ _))
          have e5 := abs_le.1 ((hs'N φ).trans (min_le_left _ _))
          have e6 := abs_lt.1 hx
          rw [sub_div, abs_le]
          constructor <;> linarith

end Strip

end Subharmonic

end
