/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric means of a superharmonic function on a strip

A kernel on `ℤ × Φ`, `Φ` finite, that is invariant under shifts of the first coordinate moves
`(n, φ)` to `(n + j_e, t_e)` with weight `a_e ≥ 0`, `e` running over a finite list attached to `φ`.
Let `h` be positive, nondecreasing in `n`, of bounded growth, and superharmonic at the large
levels: `Σ_e a_e h(n + j_e, t_e) ≤ h(n, φ)`. The geometric means of `h` over long windows of levels
converge along an ultrafilter, and by the convexity of the exponential their limit is again
superharmonic. The limit is an exponential in the level: `z^n v(φ)` with `z ≥ 1` and `v > 0`.

## Main results

* `Superharmonic.exists_exponential` — from such an `h`, numbers `z ≥ 1` and `v > 0` with
  `Σ_e a_e z^{j_e} v(t_e) ≤ v(φ)` at every `φ`.

## Modeling decisions

* Superharmonicity and the bounds are asked from some level on only, so that the statement applies
  to a kernel killed at low levels.
* Bounded growth is two inequalities with one constant: `h(n + 1, φ) ≤ B h(n, φ)` and
  `h(n, ψ) ≤ B h(n, φ)`.

## Scope

* Existence only: `z` is not computed, and it is not claimed to be unique.
* That `h` is nondecreasing serves `z ≥ 1` only.

## Tags

superharmonic function, geometric mean, Jensen inequality, strip, exponential
-/

@[expose] public section

open Filter Topology Finset

namespace Superharmonic

variable {Φ : Type*}

/-- **The mean increment over a window**: for `L` with `|L n φ − L m ψ| ≤ β(1 + |n − m|)` at all
levels `n, m ≥ D` and all indices `φ`, `ψ`, and for `D' ≥ D` and `c ≥ D`, the mean of
`L(c + k + i, ψ) - L(c + k, ψ)` over `k < N` is `i` times the mean slope of `L(·, φ₀)` from `D'`, up
to an error that vanishes as `N → ∞`. -/
theorem tendsto_mean_increment {L : ℤ → Φ → ℝ} {D D' : ℤ} {β : ℝ}
    (hL : ∀ n m, D ≤ n → D ≤ m → ∀ φ ψ, |L n φ - L m ψ| ≤ β * (1 + |(n : ℝ) - m|))
    (hD : D ≤ D') (φ₀ ψ : Φ) {c : ℤ} (hc : D ≤ c) (i : ℕ) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, (L (c + k + i) ψ - L (c + k) ψ)) / N -
      i * ((L (D' + N) φ₀ - L D' φ₀) / N)) atTop (𝓝 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : Tendsto (fun N : ℕ => ((L (c + N + i) ψ - L (D' + N) φ₀) -
        (L (c + i) ψ - L D' φ₀)) / N) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ =>
        (2 * (β * (1 + |(c : ℝ) + i - D'|))) / N) (fun N => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat _)
      rw [norm_div, Real.norm_natCast, Real.norm_eq_abs]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
      have e1 := hL (c + N + i) (D' + N) (by omega) (by omega) ψ φ₀
      have e2 := hL (c + i) D' (by omega) hD ψ φ₀
      push_cast at e1 e2
      have e3 : (c : ℝ) + N + i - (D' + N) = c + i - D' := by ring
      rw [e3] at e1
      linarith
    refine (ih.add h1).congr' ?_ |>.trans (by rw [add_zero])
    filter_upwards with N
    have h2 : ∑ k ∈ range N, (L (c + k + (i + 1 : ℕ)) ψ - L (c + k) ψ) =
        ∑ k ∈ range N, (L (c + k + i) ψ - L (c + k) ψ) + (L (c + N + i) ψ - L (c + i) ψ) := by
      have h3 := Finset.sum_range_sub (fun k : ℕ => L (c + k + i) ψ) N
      simp only [Nat.cast_zero, add_zero] at h3
      rw [← h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : c + (k : ℤ) + ((i + 1 : ℕ) : ℤ) = c + ((k + 1 : ℕ) : ℤ) + i := by push_cast; ring
      rw [this]; ring
    rw [h2]
    push_cast
    ring

/-- The mean increment of `tendsto_mean_increment` for an integer shift `i` with `c` and `c + i` at
levels at least `D`: the mean of `L(c + k + i, ψ) - L(c + k, ψ)` over `k < N` is `i` times the mean
slope of `L(·, φ₀)` from `D'`, up to an error that vanishes as `N → ∞`. -/
theorem tendsto_mean_increment_int {L : ℤ → Φ → ℝ} {D D' : ℤ} {β : ℝ}
    (hL : ∀ n m, D ≤ n → D ≤ m → ∀ φ ψ, |L n φ - L m ψ| ≤ β * (1 + |(n : ℝ) - m|))
    (hD : D ≤ D') (φ₀ ψ : Φ) {c i : ℤ} (hc : D ≤ c) (hci : D ≤ c + i) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, (L (c + k + i) ψ - L (c + k) ψ)) / N -
      i * ((L (D' + N) φ₀ - L D' φ₀) / N)) atTop (𝓝 0) := by
  rcases le_total 0 i with hle | hle
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hle
    exact_mod_cast tendsto_mean_increment hL hD φ₀ ψ hc n
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hle)
    have hi : i = -(n : ℤ) := by omega
    have h2 := (tendsto_mean_increment hL hD φ₀ ψ hci n).neg
    rw [neg_zero] at h2
    refine h2.congr fun N => ?_
    have h3 : ∀ k : ℕ, c + i + (k : ℤ) + n = c + k := fun k => by rw [hi]; ring
    have h4 : ∀ k : ℕ, c + i + (k : ℤ) = c + k + i := fun k => by ring
    simp only [h3]
    simp only [h4]
    have h5 : ∑ k ∈ range N, (L (c + k) ψ - L (c + k + i) ψ) =
        -∑ k ∈ range N, (L (c + k + i) ψ - L (c + k) ψ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h6 : (i : ℝ) = -(n : ℝ) := by rw [hi]; push_cast; ring
    rw [h5, h6]
    ring

/-- A real sequence with values in `[-β, β]` converges along an ultrafilter. -/
theorem exists_tendsto_of_abs_le (U : Ultrafilter ℕ) {f : ℕ → ℝ} {β : ℝ} (hf : ∀ n, |f n| ≤ β) :
    ∃ l, Tendsto f U (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -β) (b := β)).ultrafilter_le_nhds (U.map f)
    (le_principal_iff.2 (show f ⁻¹' _ ∈ (U : Filter ℕ) from
      Filter.mem_of_superset Filter.univ_mem fun n _ => abs_le.1 (hf n)))
  exact ⟨l, hl⟩

/-- Let `h > 0` be nondecreasing in the level with `h(n + 1, φ) ≤ B h(n, φ)` and
`h(n, ψ) ≤ B h(n, φ)` at levels `n ≥ D`, and let `n, m ≥ D`. Then
`0 ≤ log h(n + i, φ) − log h(n, φ) ≤ i log B` and
`|log h(n, φ) − log h(m, ψ)| ≤ log B · (1 + |n − m|)`. -/
private theorem abs_log_sub_log_le_of_step {h : ℤ → Φ → ℝ} {D : ℤ} {B : ℝ}
    (h0 : ∀ n, D ≤ n → ∀ φ, 0 < h n φ) (hmono : ∀ n, D ≤ n → ∀ φ, h n φ ≤ h (n + 1) φ)
    (hB : ∀ n, D ≤ n → ∀ φ, h (n + 1) φ ≤ B * h n φ)
    (hB' : ∀ n, D ≤ n → ∀ φ ψ, h n ψ ≤ B * h n φ) :
    (∀ n, D ≤ n → ∀ φ, ∀ i : ℕ,
      0 ≤ Real.log (h (n + i) φ) - Real.log (h n φ) ∧
        Real.log (h (n + i) φ) - Real.log (h n φ) ≤ Real.log B * i) ∧
    ∀ n m, D ≤ n → D ≤ m → ∀ φ ψ,
      |Real.log (h n φ) - Real.log (h m ψ)| ≤ Real.log B * (1 + |(n : ℝ) - m|) := by
  set L : ℤ → Φ → ℝ := fun n φ => Real.log (h n φ) with hLdef
  set β := Real.log B with hβ
  have hB0 : ∀ φ : Φ, 0 < B := fun φ =>
    pos_of_mul_pos_left ((h0 D le_rfl φ).trans_le (hB' D le_rfl φ φ)) (h0 D le_rfl φ).le
  have hstep : ∀ n, D ≤ n → ∀ φ, 0 ≤ L (n + 1) φ - L n φ ∧ L (n + 1) φ - L n φ ≤ β :=
    fun n hn φ => by
      have h1 := Real.log_le_log (h0 n hn φ) (hmono n hn φ)
      have h2 := Real.log_le_log (h0 (n + 1) (by omega) φ) (hB n hn φ)
      rw [Real.log_mul (hB0 φ).ne' (h0 n hn φ).ne'] at h2
      exact ⟨sub_nonneg.2 h1, by simp only [hLdef]; linarith⟩
  have hidx : ∀ n, D ≤ n → ∀ φ ψ, |L n φ - L n ψ| ≤ β := fun n hn φ ψ => by
    have h1 := Real.log_le_log (h0 n hn φ) (hB' n hn ψ φ)
    have h2 := Real.log_le_log (h0 n hn ψ) (hB' n hn φ ψ)
    rw [Real.log_mul (hB0 φ).ne' (h0 n hn _).ne'] at h1 h2
    exact abs_le.2 ⟨by simp only [hLdef]; linarith, by simp only [hLdef]; linarith⟩
  have hup : ∀ n, D ≤ n → ∀ φ, ∀ i : ℕ, 0 ≤ L (n + i) φ - L n φ ∧ L (n + i) φ - L n φ ≤ β * i :=
    fun n hn φ i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hstep (n + i) (by omega) φ
        rw [show n + (i : ℤ) + 1 = n + ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        push_cast at h1 ih ⊢
        exact ⟨by linarith, by linarith⟩
  refine ⟨hup, fun n m hn hm φ ψ => ?_⟩
  have key : |L n φ - L m φ| ≤ β * |(n : ℝ) - m| := by
    rcases le_total m n with hle | hle
    · obtain ⟨i, rfl⟩ := Int.le.dest hle
      have h1 := hup m hm φ i
      rw [abs_of_nonneg h1.1]
      push_cast
      rw [add_sub_cancel_left, Nat.abs_cast]
      exact h1.2
    · obtain ⟨i, rfl⟩ := Int.le.dest hle
      have h1 := hup n hn φ i
      rw [abs_sub_comm, abs_of_nonneg h1.1]
      push_cast
      rw [abs_sub_comm, add_sub_cancel_left, Nat.abs_cast]
      exact h1.2
  calc |L n φ - L m ψ| ≤ |L n φ - L m φ| + |L m φ - L m ψ| := abs_sub_le _ _ _
    _ ≤ β * |(n : ℝ) - m| + β := add_le_add key (hidx m hm φ ψ)
    _ = _ := by ring

/-- **Jensen over a window**: weights `a_e ≥ 0`, moves to `(n + j_e, t_e)` with `D ≤ D' + j_e`, and
`h > 0` at levels `n ≥ D` with `Σ_e a_e h(n + j_e, t_e) ≤ h(n, φ)` at levels `n ≥ D' ≥ D`. Then for
`N > 0` the sum of `a_e` times the exponential of the mean over `k < N` of
`log h(D' + k + j_e, t_e) − log h(D' + k, φ)` is at most one. -/
private theorem sum_mul_exp_mean_log_sub_le_one {E : Type*} [Fintype E] {a : E → ℝ}
    (ha : ∀ e, 0 ≤ a e) {j : E → ℤ} {t : E → Φ} {h : ℤ → Φ → ℝ} {D D' : ℤ} (hD : D ≤ D')
    (hj : ∀ e, D ≤ D' + j e) (h0 : ∀ n, D ≤ n → ∀ φ, 0 < h n φ) {φ : Φ}
    (hsup : ∀ n, D' ≤ n → ∑ e, a e * h (n + j e) (t e) ≤ h n φ) {N : ℕ} (hN : 0 < N) :
    ∑ e, a e * Real.exp ((∑ k ∈ range N,
      (Real.log (h (D' + k + j e) (t e)) - Real.log (h (D' + k) φ))) / N) ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ e, Real.exp ((∑ k ∈ range N,
      (Real.log (h (D' + k + j e) (t e)) - Real.log (h (D' + k) φ))) / N) ≤
      ∑ k ∈ range N, (N : ℝ)⁻¹ * (h (D' + k + j e) (t e) / h (D' + k) φ) := fun e => by
    have h2 := convexOn_exp.map_sum_le (t := range N) (w := fun _ => (N : ℝ)⁻¹)
      (p := fun k : ℕ => Real.log (h (D' + k + j e) (t e)) - Real.log (h (D' + k) φ))
      (fun _ _ => by positivity) (by simp [hN'.ne']) fun _ _ => Set.mem_univ _
    simp only [smul_eq_mul, ← Finset.mul_sum] at h2 ⊢
    rw [div_eq_inv_mul]
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hje := hj e
    rw [Real.exp_sub, Real.exp_log (h0 _ (by omega) _), Real.exp_log (h0 _ (by omega) _)]
  calc _ ≤ ∑ e, a e * ∑ k ∈ range N, (N : ℝ)⁻¹ *
        (h (D' + k + j e) (t e) / h (D' + k) φ) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) (ha e)
    _ = ∑ k ∈ range N, (N : ℝ)⁻¹ *
        ((∑ e, a e * h (D' + k + j e) (t e)) / h (D' + k) φ) := by
        simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ∑ k ∈ range N, (N : ℝ)⁻¹ * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          ((div_le_one (h0 _ (by omega) _)).2 (hsup _ (by omega))) (by positivity)
    _ = 1 := by simp [hN'.ne']

/-- **An exponential from a superharmonic function on a strip**: weights `a_e ≥ 0`, moves
`(n, φ) ↦ (n + j_e, t_e)`; `h > 0` nondecreasing in the level with `h(n + 1, φ) ≤ B h(n, φ)` and
`h(n, ψ) ≤ B h(n, φ)` at levels `n ≥ D`, and `Σ_e a_e h(n + j_e, t_e) ≤ h(n, φ)` at levels `n ≥ D'`,
`D' ≥ D`, from which one move stays at levels at least `D`. Then some `z ≥ 1` and `v > 0` have
`Σ_e a_e z^{j_e} v(t_e) ≤ v(φ)` at every index. -/
theorem exists_exponential {E : Φ → Type*} [∀ φ, Fintype (E φ)]
    {a : ∀ φ, E φ → ℝ} (ha : ∀ φ e, 0 ≤ a φ e) {j : ∀ φ, E φ → ℤ} {t : ∀ φ, E φ → Φ}
    {h : ℤ → Φ → ℝ} {D D' : ℤ} {B : ℝ} (hD : D ≤ D') (hj : ∀ φ e, D ≤ D' + j φ e)
    (h0 : ∀ n, D ≤ n → ∀ φ, 0 < h n φ) (hmono : ∀ n, D ≤ n → ∀ φ, h n φ ≤ h (n + 1) φ)
    (hB : ∀ n, D ≤ n → ∀ φ, h (n + 1) φ ≤ B * h n φ)
    (hB' : ∀ n, D ≤ n → ∀ φ ψ, h n ψ ≤ B * h n φ)
    (hsup : ∀ n, D' ≤ n → ∀ φ, ∑ e, a φ e * h (n + j φ e) (t φ e) ≤ h n φ) :
    ∃ z : ℝ, 1 ≤ z ∧ ∃ v : Φ → ℝ, (∀ φ, 0 < v φ) ∧
      ∀ φ, ∑ e, a φ e * (z ^ j φ e * v (t φ e)) ≤ v φ := by
  rcases isEmpty_or_nonempty Φ with hΦ | ⟨⟨φ₀⟩⟩
  · exact ⟨1, le_rfl, fun _ => 1, fun φ => hΦ.elim φ, fun φ => hΦ.elim φ⟩
  set L : ℤ → Φ → ℝ := fun n φ => Real.log (h n φ) with hLdef
  set β := Real.log B with hβ
  obtain ⟨hup, hL⟩ :
      (∀ n, D ≤ n → ∀ φ, ∀ i : ℕ, 0 ≤ L (n + i) φ - L n φ ∧ L (n + i) φ - L n φ ≤ β * i) ∧
      ∀ n m, D ≤ n → D ≤ m → ∀ φ ψ, |L n φ - L m ψ| ≤ β * (1 + |(n : ℝ) - m|) :=
    abs_log_sub_log_le_of_step h0 hmono hB hB'
  have hidx : ∀ n, D ≤ n → ∀ φ ψ, |L n φ - L n ψ| ≤ β := fun n hn φ ψ => by
    simpa using hL n n hn hn φ ψ
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hidx D le_rfl φ₀ φ₀)
  -- means over a window and their limits
  set U := hyperfilter ℕ with hU
  have hUtop : (U : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  set θ : ℕ → ℝ := fun N => (L (D' + N) φ₀ - L D' φ₀) / N with hθ
  set u : Φ → ℕ → ℝ := fun φ N => (∑ k ∈ range N, (L (D' + k) φ - L (D' + k) φ₀)) / N with hu
  have hθb : ∀ N, 0 ≤ θ N ∧ θ N ≤ β := fun N => by
    have h1 := hup D' hD φ₀ N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa [hθ] using hβ0
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      exact ⟨div_nonneg h1.1 hN'.le, (div_le_iff₀ hN').2 h1.2⟩
  have hub : ∀ φ N, |u φ N| ≤ β := fun φ N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simpa [hu] using hβ0
    · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      rw [hu, abs_div, Nat.abs_cast, div_le_iff₀ hN']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun (k : ℕ) _ =>
        hidx (D' + k) (by omega) φ φ₀).trans ?_)
      simp [mul_comm]
  obtain ⟨θl, hθl⟩ := exists_tendsto_of_abs_le U fun N =>
    abs_le.2 ⟨by linarith [(hθb N).1], (hθb N).2⟩
  choose ul hul using fun φ => exists_tendsto_of_abs_le U (hub φ)
  have hθl0 : 0 ≤ θl := ge_of_tendsto' hθl fun N => (hθb N).1
  -- the mean of one move
  have hmove : ∀ φ e, Tendsto (fun N : ℕ =>
      (∑ k ∈ range N, (L (D' + k + j φ e) (t φ e) - L (D' + k) φ)) / N) U
      (𝓝 (j φ e * θl + (ul (t φ e) - ul φ))) := by
    intro φ e
    set ψ := t φ e
    have h1 : Tendsto (fun N : ℕ => (∑ k ∈ range N,
        (L (D' + k + j φ e) ψ - L (D' + k) ψ)) / N - j φ e * θ N) U (𝓝 0) :=
      (tendsto_mean_increment_int hL hD φ₀ ψ hD (hj φ e)).mono_left hUtop
    have h2 := (h1.add (hθl.const_mul (j φ e : ℝ))).add ((hul ψ).sub (hul φ))
    rw [zero_add] at h2
    refine h2.congr fun N => ?_
    simp only [hu]
    rw [sub_add_cancel, ← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  -- superharmonicity of the means
  have hjen : ∀ φ, ∀ N : ℕ, 0 < N → ∑ e, a φ e * Real.exp
      ((∑ k ∈ range N, (L (D' + k + j φ e) (t φ e) - L (D' + k) φ)) / N) ≤ 1 := fun φ N hN =>
    sum_mul_exp_mean_log_sub_le_one (ha φ) hD (hj φ) h0 (fun n hn => hsup n hn φ) hN
  refine ⟨Real.exp θl, Real.one_le_exp hθl0, fun φ => Real.exp (ul φ), fun φ => Real.exp_pos _,
    fun φ => ?_⟩
  have h1 : Tendsto (fun N : ℕ => ∑ e, a φ e * Real.exp
      ((∑ k ∈ range N, (L (D' + k + j φ e) (t φ e) - L (D' + k) φ)) / N)) U
      (𝓝 (∑ e, a φ e * Real.exp (j φ e * θl + (ul (t φ e) - ul φ)))) :=
    tendsto_finsetSum _ fun e _ => ((Real.continuous_exp.tendsto _).comp (hmove φ e)).const_mul _
  have h2 := le_of_tendsto h1 (hUtop (Filter.eventually_atTop.2 ⟨1, fun N hN => hjen φ N hN⟩))
  calc ∑ e, a φ e * (Real.exp θl ^ j φ e * Real.exp (ul (t φ e))) =
      (∑ e, a φ e * Real.exp (j φ e * θl + (ul (t φ e) - ul φ))) * Real.exp (ul φ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ 1 * Real.exp (ul φ) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := one_mul _

end Superharmonic
