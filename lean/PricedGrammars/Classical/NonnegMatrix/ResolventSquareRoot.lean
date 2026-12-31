/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity.Finset -- shake: keep (tactic)

/-!
# Square-root and resolvent asymptotics at a simple eigenvalue one

Let `M` be a real square matrix with `ℓ M = ℓ`, `M v = v` and a bordered map
`w ↦ (w − M w, ℓ·w)` that is injective (the eigenvalue one is geometrically simple and `ℓ` does
not kill its eigenvector). This module proves two real-variable asymptotic statements along an
arbitrary filter, without power series.

## Main results

* `Matrix.exists_norm_le_bordered` — the bordered bound `‖w‖ ≤ K(‖w − M w‖ + |ℓ·w|)`.
* `Matrix.tendsto_smul_of_resolvent` — **the resolvent asymptotics**: if `(1 − A_x) E_x = b_x`
  with `b_x → b`, `s_x > 0` eventually, `s_x → 0` and `(M − A_x)/s_x → K` with `ℓ·K v ≠ 0`, then
  `s_x E_x → (ℓ·b / ℓ·K v) v`.
* `Matrix.tendsto_inv_smul_of_quadratic` — **the square-root law**: if `δ_x → 0`, `ℓ·δ_x > 0` and
  `δ_x − M δ_x = s_x² d_x − B(δ_x) + e_x` with `B` a quadratic form-valued map, `d_x → d`,
  `e_x = o(s_x² + ‖δ_x‖²)`, `ℓ·B(v) > 0` and `ℓ·v > 0`, then `δ_x / s_x → √(ℓ·d / ℓ·B(v)) v`.
* `Matrix.tendsto_of_mul_eq_sub` — the scalar step: `τκ = c − e` with `|e| ≤ ε₁ + ε₂|τ|`, `ε₂ ≥ 0`,
  `κ → κ₀ ≠ 0`, `c → c₀` and `ε₁, ε₂ → 0` gives `τ → c₀ / κ₀`.

## Modeling decisions

* Vectors are `ι → ℝ` with the sup norm; a matrix acts by `Matrix.mulVec`, and its size is
  measured by the sum of the absolute values of its entries (`Matrix.entryAbsSum`).
* The quadratic map is given by its coefficients: `quadForm H y i = Σ_j Σ_k H i j k y_j y_k`.
* The small parameter `s` is a function on the filter's index type, positive eventually and
  tending to zero; at a critical block of a branching system it is `√(1 − x)`.

## Scope

Only the leading term is proved; no error rate is quantified. Nothing here mentions a grammar.

## Tags

Perron vector, resolvent, square-root singularity, Lyapunov–Schmidt reduction
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- The sum of the absolute values of the entries of a matrix. -/
noncomputable def entryAbsSum (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |A i j|

/-- The quadratic map with coefficients `H`: `y ↦ (Σ_j Σ_k H i j k y_j y_k)_i`. -/
noncomputable def quadForm (H : ι → ι → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i => ∑ j, ∑ k, H i j k * y j * y k

theorem entryAbsSum_nonneg (A : Matrix ι ι ℝ) : 0 ≤ entryAbsSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_dotProduct_le (ℓ w : ι → ℝ) : |ℓ ⬝ᵥ w| ≤ (∑ i, |ℓ i|) * ‖w‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w i) (abs_nonneg _)

theorem norm_mulVec_le (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    ‖A *ᵥ w‖ ≤ entryAbsSum A * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entryAbsSum_nonneg A) (norm_nonneg w))).2
    fun i => ?_
  rw [Real.norm_eq_abs]
  refine (abs_dotProduct_le (fun j => A i j) w).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg w))
  exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
    (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem norm_quadForm_le (H : ι → ι → ι → ℝ) (y : ι → ℝ) :
    ‖quadForm H y‖ ≤ (∑ i, ∑ j, ∑ k, |H i j k|) * ‖y‖ ^ 2 := by
  have hy : ∀ j, |y j| ≤ ‖y‖ := fun j => by simpa using norm_le_pi_norm y j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, quadForm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, |H i j k|) (fun _ _ => by positivity) (Finset.mem_univ i))
    (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_mul, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hy j) (hy k) (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

theorem quadForm_add_sub (H : ι → ι → ι → ℝ) (y r : ι → ℝ) :
    quadForm H (y + r) - quadForm H y =
      fun i => ∑ j, ∑ k, H i j k * (y j * r k + r j * y k + r j * r k) := by
  funext i
  simp only [quadForm, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem norm_quadForm_add_sub_le (H : ι → ι → ι → ℝ) (y r : ι → ℝ) :
    ‖quadForm H (y + r) - quadForm H y‖ ≤
      (∑ i, ∑ j, ∑ k, |H i j k|) * (2 * ‖y‖ * ‖r‖ + ‖r‖ ^ 2) := by
  have hy : ∀ j, |y j| ≤ ‖y‖ := fun j => by simpa using norm_le_pi_norm y j
  have hr : ∀ j, |r j| ≤ ‖r‖ := fun j => by simpa using norm_le_pi_norm r j
  rw [quadForm_add_sub]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, |H i j k|) (fun _ _ => by positivity) (Finset.mem_univ i))
    (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have h1 := mul_le_mul (hy j) (hr k) (abs_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (hr j) (hy k) (abs_nonneg _) (norm_nonneg _)
  have h3 := mul_le_mul (hr j) (hr k) (abs_nonneg _) (norm_nonneg _)
  nlinarith

theorem quadForm_smul (H : ι → ι → ι → ℝ) (t : ℝ) (v : ι → ℝ) :
    quadForm H (t • v) = t ^ 2 • quadForm H v := by
  funext i
  simp only [quadForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The bordered bound.** If `w ↦ (w − M w, ℓ·w)` is injective, then
`‖w‖ ≤ K (‖w − M w‖ + |ℓ·w|)` for some `K > 0`. -/
theorem exists_norm_le_bordered (M : Matrix ι ι ℝ) (ℓ : ι → ℝ)
    (hinj : ∀ w : ι → ℝ, w - M *ᵥ w = 0 → ℓ ⬝ᵥ w = 0 → w = 0) :
    ∃ K > 0, ∀ w : ι → ℝ, ‖w‖ ≤ K * (‖w - M *ᵥ w‖ + |ℓ ⬝ᵥ w|) := by
  classical
  set f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) :=
    (LinearMap.id - Matrix.toLin' M).prod (Matrix.toLin' (Matrix.of fun _ j => ℓ j)) with hf
  have happ : ∀ w, f w = (w - M *ᵥ w, fun _ => ℓ ⬝ᵥ w) := fun w => by
    simp only [hf, LinearMap.prod_apply]
    rfl
  have hinj' : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [happ, Prod.mk_eq_zero] at hw
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      exact hinj w hw.1 (congrFun hw.2 i)
    · funext i; exact (hι ⟨i⟩).elim
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).1 hinj'
  refine ⟨K + 1, by positivity, fun w => ?_⟩
  have h := ZeroHomClass.bound_of_antilipschitz f hK w
  rw [happ, Prod.norm_def] at h
  have h2 : ‖(fun _ => ℓ ⬝ᵥ w : ι → ℝ)‖ ≤ |ℓ ⬝ᵥ w| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun _ => le_of_eq (Real.norm_eq_abs _)
  have h3 : max ‖w - M *ᵥ w‖ ‖(fun _ => ℓ ⬝ᵥ w : ι → ℝ)‖ ≤ ‖w - M *ᵥ w‖ + |ℓ ⬝ᵥ w| :=
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (h2.trans (le_add_of_nonneg_left
      (norm_nonneg _)))
  calc ‖w‖ ≤ K * _ := h
    _ ≤ (K + 1) * (‖w - M *ᵥ w‖ + |ℓ ⬝ᵥ w|) :=
      mul_le_mul (by simp) h3 (by positivity) (by positivity)

/-- **The scalar step.** If `τ κ = c − e` with `|e| ≤ ε₁ + ε₂ |τ|`, `κ → κ₀ ≠ 0`, `c → c₀` and
`ε₁, ε₂ → 0`, then `τ → c₀ / κ₀`. Here `ε₂ ≥ 0`. -/
theorem tendsto_of_mul_eq_sub {α : Type*} {l : Filter α} {τ κ c e ε₁ ε₂ : α → ℝ} {κ₀ c₀ : ℝ}
    (hκ : Tendsto κ l (𝓝 κ₀)) (hκ₀ : κ₀ ≠ 0) (hc : Tendsto c l (𝓝 c₀))
    (h₁ : Tendsto ε₁ l (𝓝 0)) (h₂ : Tendsto ε₂ l (𝓝 0))
    (heq : ∀ᶠ x in l, τ x * κ x = c x - e x ∧ |e x| ≤ ε₁ x + ε₂ x * |τ x| ∧ 0 ≤ ε₂ x) :
    Tendsto τ l (𝓝 (c₀ / κ₀)) := by
  have hk := abs_pos.2 hκ₀
  have hκa : ∀ᶠ x in l, |κ₀| / 2 < |κ x| :=
    hκ.abs.eventually (lt_mem_nhds (half_lt_self hk))
  have hε₂ : ∀ᶠ x in l, ε₂ x < |κ₀| / 4 := h₂.eventually (gt_mem_nhds (by positivity))
  have hε₁ : ∀ᶠ x in l, ε₁ x < 1 := h₁.eventually (gt_mem_nhds one_pos)
  have hca : ∀ᶠ x in l, |c x| < |c₀| + 1 :=
    hc.abs.eventually (gt_mem_nhds (lt_add_one _))
  set B := 4 * (|c₀| + 2) / |κ₀| with hB
  have hbd : ∀ᶠ x in l, |τ x| ≤ B := by
    filter_upwards [heq, hκa, hε₂, hε₁, hca] with x hx h1 h2 h3 h4
    have habs : |τ x| * |κ x| ≤ |c x| + (ε₁ x + ε₂ x * |τ x|) := by
      rw [← abs_mul, hx.1]
      linarith [abs_sub (c x) (e x), hx.2.1]
    have hτ0 := abs_nonneg (τ x)
    rw [hB, le_div_iff₀ hk]
    nlinarith
  have he : Tendsto e l (𝓝 0) := by
    have hlim : Tendsto (fun x => ε₁ x + ε₂ x * B) l (𝓝 0) := by
      simpa using h₁.add (h₂.mul_const B)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [heq, hbd] with x hx hb
    rw [Real.norm_eq_abs]
    refine hx.2.1.trans (add_le_add (le_refl _) ?_)
    exact mul_le_mul_of_nonneg_left hb hx.2.2
  have hlim := (hc.sub he).div hκ hκ₀
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [heq, hκa] with x hx h1
  have : κ x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h1; linarith [abs_nonneg κ₀]
  change (c x - e x) / κ x = τ x
  rw [← hx.1, mul_div_cancel_right₀ _ this]

theorem continuous_entryAbsSum : Continuous (entryAbsSum : Matrix ι ι ℝ → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).abs

/-- Subtracting a multiple of a fixed vector `v` of `M` from `w` does not change `w − M w`. -/
theorem sub_smul_sub_mulVec {M : Matrix ι ι ℝ} {v : ι → ℝ} (hMv : M *ᵥ v = v) (w : ι → ℝ)
    (a : ℝ) : w - a • v - M *ᵥ (w - a • v) = w - M *ᵥ w := by
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hMv]
  abel

/-- If `ℓ·v ≠ 0`, the difference `w − (ℓ·w / ℓ·v) v` is orthogonal to `ℓ`. -/
theorem dotProduct_sub_div_smul_eq_zero {ℓ v : ι → ℝ} (hℓv : ℓ ⬝ᵥ v ≠ 0) (w : ι → ℝ) :
    ℓ ⬝ᵥ (w - (ℓ ⬝ᵥ w / ℓ ⬝ᵥ v) • v) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hℓv, sub_self]

/-- **The resolvent asymptotics at a simple eigenvalue one.** Let `ℓ M = ℓ`, `M v = v`, the
bordered map of `(M, ℓ)` injective and `ℓ·v ≠ 0`. If `E_x − A_x E_x = b_x` with `b_x → b`, and
`s_x > 0`, `s_x → 0`, `(M − A_x)/s_x → K` with `ℓ·K v ≠ 0`, then
`s_x E_x → (ℓ·b / ℓ·K v) v`. -/
theorem tendsto_smul_of_resolvent {α : Type*} {l : Filter α} {M K : Matrix ι ι ℝ}
    {ℓ v b₀ : ι → ℝ} (hℓM : ℓ ᵥ* M = ℓ) (hMv : M *ᵥ v = v)
    (hinj : ∀ w : ι → ℝ, w - M *ᵥ w = 0 → ℓ ⬝ᵥ w = 0 → w = 0) (hℓv : ℓ ⬝ᵥ v ≠ 0)
    {A : α → Matrix ι ι ℝ} {E b : α → ι → ℝ} {s : α → ℝ}
    (hs : ∀ᶠ x in l, 0 < s x) (hs0 : Tendsto s l (𝓝 0))
    (hK : Tendsto (fun x => (s x)⁻¹ • (M - A x)) l (𝓝 K)) (hκ : ℓ ⬝ᵥ (K *ᵥ v) ≠ 0)
    (hE : ∀ᶠ x in l, E x - A x *ᵥ E x = b x) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => s x • E x) l (𝓝 ((ℓ ⬝ᵥ b₀ / ℓ ⬝ᵥ (K *ᵥ v)) • v)) := by
  obtain ⟨K₀, hK₀, hbd⟩ := exists_norm_le_bordered M ℓ hinj
  set Kx : α → Matrix ι ι ℝ := fun x => (s x)⁻¹ • (M - A x) with hKx
  set k : α → ℝ := fun x => entryAbsSum (Kx x) with hk
  set L : ℝ := ∑ i, |ℓ i| with hL
  set t : α → ℝ := fun x => ℓ ⬝ᵥ E x / ℓ ⬝ᵥ v with ht
  set τ : α → ℝ := fun x => s x * t x with hτ
  set r : α → ι → ℝ := fun x => E x - t x • v with hr
  have hklim : Tendsto k l (𝓝 (entryAbsSum K)) :=
    (continuous_entryAbsSum.tendsto K).comp hK
  have hsk : Tendsto (fun x => K₀ * (s x * k x)) l (𝓝 0) := by
    simpa using (hs0.mul hklim).const_mul K₀
  have hhalf : ∀ᶠ x in l, K₀ * (s x * k x) ≤ 1 / 2 :=
    hsk.eventually (eventually_le_nhds (by norm_num))
  -- the identities at a fixed parameter
  have hid : ∀ᶠ x in l, ℓ ⬝ᵥ r x = 0 ∧ r x - M *ᵥ r x = b x - s x • (Kx x *ᵥ E x) ∧
      τ x * ℓ ⬝ᵥ (Kx x *ᵥ v) = ℓ ⬝ᵥ b x - s x * ℓ ⬝ᵥ (Kx x *ᵥ r x) ∧
      s x • E x = τ x • v + s x • r x := by
    filter_upwards [hs, hE] with x hsx hEx
    have hA : A x = M - s x • Kx x := by
      simp only [hKx, smul_smul, mul_inv_cancel₀ hsx.ne', one_smul, sub_sub_cancel]
    have hEM : E x - M *ᵥ E x = b x - s x • (Kx x *ᵥ E x) := by
      rw [← hEx, hA, Matrix.sub_mulVec, Matrix.smul_mulVec]
      abel
    have hℓE : ℓ ⬝ᵥ (M *ᵥ E x) = ℓ ⬝ᵥ E x := by rw [Matrix.dotProduct_mulVec, hℓM]
    have hℓr : ℓ ⬝ᵥ r x = 0 := dotProduct_sub_div_smul_eq_zero hℓv _
    have hrM : r x - M *ᵥ r x = E x - M *ᵥ E x := sub_smul_sub_mulVec hMv _ _
    have hb0 : s x * ℓ ⬝ᵥ (Kx x *ᵥ E x) = ℓ ⬝ᵥ b x := by
      have h := congrArg (ℓ ⬝ᵥ ·) hEM
      simp only [dotProduct_sub, hℓE, sub_self, dotProduct_smul, smul_eq_mul] at h
      linarith
    have hEr : E x = t x • v + r x := by simp [hr]
    refine ⟨hℓr, hrM.trans hEM, ?_, ?_⟩
    · rw [← hb0, hEr, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hτ]
      ring
    · conv_lhs => rw [hEr]
      simp only [hτ, smul_add, smul_smul]
  -- the bound on the transverse part
  have hrb : ∀ᶠ x in l, ‖r x‖ ≤ 2 * K₀ * (‖b x‖ + k x * |τ x| * ‖v‖) := by
    filter_upwards [hs, hid, hhalf] with x hsx hix hh
    obtain ⟨hℓr, hrM, -, -⟩ := hix
    have h1 := hbd (r x)
    rw [hℓr, abs_zero, add_zero, hrM] at h1
    have h2 : ‖b x - s x • (Kx x *ᵥ E x)‖ ≤ ‖b x‖ + s x * (k x * (|t x| * ‖v‖ + ‖r x‖)) := by
      refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsx]
      refine mul_le_mul_of_nonneg_left ((norm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (entryAbsSum_nonneg _))) hsx.le
      have : E x = t x • v + r x := by simp [hr]
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_refl _))
      rw [norm_smul, Real.norm_eq_abs]
    have hτa : |τ x| = s x * |t x| := by rw [hτ, abs_mul, abs_of_pos hsx]
    have hk0 : 0 ≤ k x := entryAbsSum_nonneg _
    have hr0 := norm_nonneg (r x)
    have hv0 := norm_nonneg v
    have hta := abs_nonneg (t x)
    rw [hτa]
    nlinarith [mul_le_mul_of_nonneg_left h2 hK₀.le, mul_nonneg (mul_nonneg hsx.le hk0) hr0,
      mul_nonneg (mul_nonneg (mul_nonneg hsx.le hk0) hta) hv0]
  -- the scalar step
  have hκx : Tendsto (fun x => ℓ ⬝ᵥ (Kx x *ᵥ v)) l (𝓝 (ℓ ⬝ᵥ (K *ᵥ v))) := by
    have hc : Continuous fun N : Matrix ι ι ℝ => ℓ ⬝ᵥ (N *ᵥ v) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        (continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem i j).mul continuous_const)
    exact (hc.tendsto K).comp hK
  have hbl : Tendsto (fun x => ℓ ⬝ᵥ b x) l (𝓝 (ℓ ⬝ᵥ b₀)) :=
    ((continuous_const.dotProduct continuous_id).tendsto b₀).comp hb
  have hnb : Tendsto (fun x => ‖b x‖) l (𝓝 ‖b₀‖) := hb.norm
  have hτlim : Tendsto τ l (𝓝 (ℓ ⬝ᵥ b₀ / ℓ ⬝ᵥ (K *ᵥ v))) := by
    refine tendsto_of_mul_eq_sub (e := fun x => s x * ℓ ⬝ᵥ (Kx x *ᵥ r x))
      (ε₁ := fun x => s x * L * k x * (2 * K₀ * ‖b x‖))
      (ε₂ := fun x => s x * L * k x * (2 * K₀ * k x * ‖v‖)) hκx hκ hbl ?_ ?_ ?_
    · simpa using ((hs0.mul_const L).mul hklim).mul (hnb.const_mul (2 * K₀))
    · simpa using ((hs0.mul_const L).mul hklim).mul ((hklim.const_mul (2 * K₀)).mul_const ‖v‖)
    · filter_upwards [hs, hid, hrb] with x hsx hix hrx
      have hτeq := hix.2.2.1
      have hk0 : 0 ≤ k x := entryAbsSum_nonneg _
      have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨hτeq, ?_, by positivity⟩
      have h1 : |ℓ ⬝ᵥ (Kx x *ᵥ r x)| ≤ L * (k x * ‖r x‖) :=
        (abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mulVec_le _ _) hL0)
      rw [abs_mul, abs_of_pos hsx]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrx (mul_nonneg hL0 hk0))
        hsx.le
      calc s x * |ℓ ⬝ᵥ (Kx x *ᵥ r x)| ≤ s x * (L * (k x * ‖r x‖)) :=
            mul_le_mul_of_nonneg_left h1 hsx.le
        _ = s x * (L * k x * ‖r x‖) := by ring
        _ ≤ s x * (L * k x * (2 * K₀ * (‖b x‖ + k x * |τ x| * ‖v‖))) := h2
        _ = _ := by ring
  -- the transverse part vanishes after scaling
  have hsr : Tendsto (fun x => s x • r x) l (𝓝 0) := by
    have hlim : Tendsto (fun x => s x * (2 * K₀ * (‖b x‖ + k x * |τ x| * ‖v‖))) l (𝓝 0) := by
      simpa using hs0.mul ((hnb.add ((hklim.mul hτlim.abs).mul_const ‖v‖)).const_mul (2 * K₀))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hs, hrb] with x hsx hrx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsx]
    exact mul_le_mul_of_nonneg_left hrx hsx.le
  have hmain := (hτlim.smul_const v).add hsr
  rw [add_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [hid] with x hix
  exact hix.2.2.2.symm

/-- **The bounds of one step of the square-root law.** Let `ℓ M = ℓ`, `M v = v`, `ℓ·v > 0` and
`‖w‖ ≤ K₀ (‖w − M w‖ + |ℓ·w|)` for all `w`. Let `ℓ·δ > 0` and
`δ − M δ = s² d − B(δ) + e` with `B = quadForm H`, where `0 ≤ s ≤ 1`, `‖d‖ + 1 ≤ D`,
`‖e‖ ≤ s² + ‖δ‖²` and `K₀ (c_H + 1) ‖δ‖ ≤ 1/2`, `c_H` the sum of the `|H i j k|`. Then with
`t = ℓ·δ / ℓ·v` and `r = δ − t v`: `t > 0`, `ℓ·r = 0`,
`t² ℓ·B(v) − s² ℓ·d = ℓ·e − ℓ·(B(t v + r) − B(t v))`, `‖δ‖² ≤ C₁ (t² + s²)` and
`‖r‖ ≤ K₀ (D + (c_H + 1) C₁) (t² + s²)`, where `C₁ = 8 ‖v‖² + 8 K₀² D²`. -/
theorem bounds_of_sub_mulVec_eq_sub_quadForm {M : Matrix ι ι ℝ} {ℓ v δ d e r : ι → ℝ}
    {H : ι → ι → ι → ℝ} {K₀ D s t : ℝ} (hℓM : ℓ ᵥ* M = ℓ) (hMv : M *ᵥ v = v)
    (hℓv : 0 < ℓ ⬝ᵥ v) (hbd : ∀ w : ι → ℝ, ‖w‖ ≤ K₀ * (‖w - M *ᵥ w‖ + |ℓ ⬝ᵥ w|))
    (ht : t = ℓ ⬝ᵥ δ / ℓ ⬝ᵥ v) (hr : r = δ - t • v) (hδpos : 0 < ℓ ⬝ᵥ δ)
    (heq : δ - M *ᵥ δ = s ^ 2 • d - quadForm H δ + e) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hd : ‖d‖ + 1 ≤ D) (he : ‖e‖ ≤ s ^ 2 + ‖δ‖ ^ 2)
    (hsmall : K₀ * ((∑ i, ∑ j, ∑ k, |H i j k|) + 1) * ‖δ‖ ≤ 1 / 2) :
    0 < t ∧ ℓ ⬝ᵥ r = 0 ∧
      t ^ 2 * ℓ ⬝ᵥ quadForm H v - s ^ 2 * ℓ ⬝ᵥ d =
        ℓ ⬝ᵥ e - ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v)) ∧
      ‖δ‖ ^ 2 ≤ (8 * ‖v‖ ^ 2 + 8 * K₀ ^ 2 * D ^ 2) * (t ^ 2 + s ^ 2) ∧
      ‖r‖ ≤ K₀ * (D + ((∑ i, ∑ j, ∑ k, |H i j k|) + 1) *
        (8 * ‖v‖ ^ 2 + 8 * K₀ ^ 2 * D ^ 2)) * (t ^ 2 + s ^ 2) := by
  set cH : ℝ := ∑ i, ∑ j, ∑ k, |H i j k| with hcH
  set C₁ : ℝ := 8 * ‖v‖ ^ 2 + 8 * K₀ ^ 2 * D ^ 2 with hC₁
  have hK₀ : 0 ≤ K₀ := by
    have h := hbd v
    rw [hMv, sub_self, norm_zero, zero_add, abs_of_pos hℓv] at h
    exact nonneg_of_mul_nonneg_left ((norm_nonneg v).trans h) hℓv
  have hD0 : 0 ≤ D := (add_nonneg (norm_nonneg d) zero_le_one).trans hd
  have htx : 0 < t := ht ▸ div_pos hδpos hℓv
  have hℓr : ℓ ⬝ᵥ r = 0 := by
    rw [hr, ht]
    exact dotProduct_sub_div_smul_eq_zero hℓv.ne' δ
  have hrM : r - M *ᵥ r = δ - M *ᵥ δ := by
    rw [hr]
    exact sub_smul_sub_mulVec hMv _ _
  have hℓeq : ℓ ⬝ᵥ (δ - M *ᵥ δ) = 0 := by
    rw [dotProduct_sub, Matrix.dotProduct_mulVec, hℓM, sub_self]
  have hδr : δ = t • v + r := by simp [hr]
  have heqℓ : t ^ 2 * ℓ ⬝ᵥ quadForm H v - s ^ 2 * ℓ ⬝ᵥ d =
      ℓ ⬝ᵥ e - ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v)) := by
    rw [heq] at hℓeq
    rw [← hδr, quadForm_smul]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hℓeq ⊢
    linarith
  -- the transverse bound
  have hr1 : ‖r‖ ≤ K₀ * (s ^ 2 * D + (cH + 1) * ‖δ‖ ^ 2) := by
    have h1 := hbd r
    rw [hℓr, abs_zero, add_zero, hrM, heq] at h1
    have h2 : ‖s ^ 2 • d - quadForm H δ + e‖ ≤ s ^ 2 * D + (cH + 1) * ‖δ‖ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_sub_le _ _) he).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hq : ‖quadForm H δ‖ ≤ cH * ‖δ‖ ^ 2 := norm_quadForm_le H δ
      have : s ^ 2 * (‖d‖ + 1) ≤ s ^ 2 * D := mul_le_mul_of_nonneg_left hd (sq_nonneg _)
      nlinarith only [hq, this]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK₀)
  have hδ1 : ‖δ‖ ≤ t * ‖v‖ + ‖r‖ := by
    conv_lhs => rw [hδr]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htx]
  have hδn := norm_nonneg δ
  have hsq : s ^ 2 ≤ s := by nlinarith only [hs, hs1]
  have hr2 : ‖r‖ ≤ 2 * K₀ * s ^ 2 * D + t * ‖v‖ := by
    have : K₀ * (cH + 1) * ‖δ‖ ^ 2 ≤ 1 / 2 * ‖δ‖ := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hδn
    nlinarith only [hr1, this, hδ1]
  have hδ2 : ‖δ‖ ≤ 2 * (t * ‖v‖) + 2 * (K₀ * D * s) := by
    have : K₀ * s ^ 2 * D ≤ K₀ * D * s := by
      have hD : 0 ≤ K₀ * D := mul_nonneg hK₀ hD0
      nlinarith only [mul_le_mul_of_nonneg_left hsq hD]
    linarith
  have hδ3 : ‖δ‖ ^ 2 ≤ C₁ * (t ^ 2 + s ^ 2) := by
    have h0 : ‖δ‖ ^ 2 ≤ (2 * (t * ‖v‖) + 2 * (K₀ * D * s)) ^ 2 :=
      pow_le_pow_left₀ hδn hδ2 2
    have h1 : (2 * (t * ‖v‖) + 2 * (K₀ * D * s)) ^ 2 ≤
        8 * (t * ‖v‖) ^ 2 + 8 * (K₀ * D * s) ^ 2 := by
      nlinarith only [sq_nonneg (t * ‖v‖ - K₀ * D * s)]
    rw [hC₁]
    nlinarith only [h0, h1, sq_nonneg (‖v‖ * s), sq_nonneg (K₀ * D * t)]
  refine ⟨htx, hℓr, heqℓ, hδ3, hr1.trans ?_⟩
  have hsq' : s ^ 2 * D ≤ D * (t ^ 2 + s ^ 2) := by
    nlinarith only [mul_nonneg hD0 (sq_nonneg t)]
  have := mul_le_mul_of_nonneg_left hδ3 (show 0 ≤ cH + 1 by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hsq' this) hK₀]

/-- **The defect of the scalar identity is small.** Let `‖e‖ ≤ η (s² + ‖δ‖²)` with `η ≥ 0`,
`‖δ‖² ≤ C₁ (t² + s²)`, `‖r‖ ≤ C₂ (t² + s²)`, `t ≥ 0` and `t² + s² > 0`. With `L = Σ_i |ℓ i|`,
`c_H` the sum of the `|H i j k|` and `B = quadForm H`, if `L η (1 + C₁) ≤ ε/4` and
`L c_H C₂ (2 t ‖v‖ + ‖r‖) < ε/4`, then `|ℓ·e − ℓ·(B(t v + r) − B(t v))| < ε (s² + t²)`. -/
theorem abs_dotProduct_sub_quadForm_add_sub_lt {ℓ v δ e r : ι → ℝ} {H : ι → ι → ι → ℝ}
    {η ε s t C₁ C₂ : ℝ} (hη0 : 0 ≤ η) (hex : ‖e‖ ≤ η * (s ^ 2 + ‖δ‖ ^ 2))
    (hδ : ‖δ‖ ^ 2 ≤ C₁ * (t ^ 2 + s ^ 2)) (hr : ‖r‖ ≤ C₂ * (t ^ 2 + s ^ 2)) (ht : 0 ≤ t)
    (hpos : 0 < s ^ 2 + t ^ 2) (hη : (∑ i, |ℓ i|) * η * (1 + C₁) ≤ ε / 4)
    (hsm : (∑ i, |ℓ i|) * (∑ i, ∑ j, ∑ k, |H i j k|) * C₂ * (2 * (t * ‖v‖) + ‖r‖) < ε / 4) :
    |ℓ ⬝ᵥ e - ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v))| <
      ε * (s ^ 2 + t ^ 2) := by
  set L : ℝ := ∑ i, |ℓ i| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set cH : ℝ := ∑ i, ∑ j, ∑ k, |H i j k| with hcH
  have hpos' : 0 < t ^ 2 + s ^ 2 := by rwa [add_comm]
  have hC₂0 : 0 ≤ C₂ := nonneg_of_mul_nonneg_left ((norm_nonneg r).trans hr) hpos'
  have hε : 0 < ε := by
    have : 0 ≤ L * cH * C₂ * (2 * (t * ‖v‖) + ‖r‖) := by positivity
    linarith
  have h1 : |ℓ ⬝ᵥ e| ≤ ε / 4 * (s ^ 2 + t ^ 2) := by
    refine (abs_dotProduct_le _ _).trans ?_
    have h2 : ‖e‖ ≤ η * ((1 + C₁) * (s ^ 2 + t ^ 2)) :=
      hex.trans (mul_le_mul_of_nonneg_left (by nlinarith) hη0)
    calc L * ‖e‖ ≤ L * (η * ((1 + C₁) * (s ^ 2 + t ^ 2))) := mul_le_mul_of_nonneg_left h2 hL0
      _ = L * η * (1 + C₁) * (s ^ 2 + t ^ 2) := by ring
      _ ≤ ε / 4 * (s ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_right hη hpos.le
  have h3 : |ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v))| ≤ ε / 4 * (s ^ 2 + t ^ 2) := by
    refine (abs_dotProduct_le _ _).trans ?_
    have h4 := norm_quadForm_add_sub_le H (t • v) r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h4
    have h5 : L * (cH * (2 * (t * ‖v‖) * ‖r‖ + ‖r‖ ^ 2)) =
        L * cH * (2 * (t * ‖v‖) + ‖r‖) * ‖r‖ := by ring
    have h6 : L * cH * (2 * (t * ‖v‖) + ‖r‖) * ‖r‖ ≤
        L * cH * (2 * (t * ‖v‖) + ‖r‖) * (C₂ * (t ^ 2 + s ^ 2)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    calc L * ‖quadForm H (t • v + r) - quadForm H (t • v)‖
        ≤ L * (cH * (2 * (t * ‖v‖) * ‖r‖ + ‖r‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) hL0; ring
      _ ≤ L * cH * C₂ * (2 * (t * ‖v‖) + ‖r‖) * (s ^ 2 + t ^ 2) := by
          rw [h5]; nlinarith
      _ ≤ ε / 4 * (s ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_right hsm.le hpos.le
  calc |ℓ ⬝ᵥ e - ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v))|
      ≤ |ℓ ⬝ᵥ e| + |ℓ ⬝ᵥ (quadForm H (t • v + r) - quadForm H (t • v))| := abs_sub _ _
    _ ≤ ε / 4 * (s ^ 2 + t ^ 2) + ε / 4 * (s ^ 2 + t ^ 2) := add_le_add h1 h3
    _ < ε * (s ^ 2 + t ^ 2) := by nlinarith

/-- **The square-root law at a simple eigenvalue one.** Let `ℓ M = ℓ`, `M v = v`, the bordered map
of `(M, ℓ)` injective, `ℓ·v > 0` and `ℓ·B(v) > 0` for the quadratic map `B = quadForm H`. If
`δ_x → 0` with `ℓ·δ_x > 0` solves `δ_x − M δ_x = s_x² d_x − B(δ_x) + e_x`, where `s_x > 0`,
`s_x → 0`, `d_x → d` and `e_x = o(s_x² + ‖δ_x‖²)`, then `δ_x / s_x → √(ℓ·d / ℓ·B(v)) v`. -/
theorem tendsto_inv_smul_of_quadratic {α : Type*} {l : Filter α} {M : Matrix ι ι ℝ}
    {ℓ v d₀ : ι → ℝ} {H : ι → ι → ι → ℝ} (hℓM : ℓ ᵥ* M = ℓ) (hMv : M *ᵥ v = v)
    (hinj : ∀ w : ι → ℝ, w - M *ᵥ w = 0 → ℓ ⬝ᵥ w = 0 → w = 0) (hℓv : 0 < ℓ ⬝ᵥ v)
    (hHv : 0 < ℓ ⬝ᵥ quadForm H v) {δ d e : α → ι → ℝ} {s : α → ℝ}
    (hs : ∀ᶠ x in l, 0 < s x) (hs0 : Tendsto s l (𝓝 0)) (hδ0 : Tendsto δ l (𝓝 0))
    (hδpos : ∀ᶠ x in l, 0 < ℓ ⬝ᵥ δ x) (hd : Tendsto d l (𝓝 d₀))
    (he : ∀ ε > 0, ∀ᶠ x in l, ‖e x‖ ≤ ε * (s x ^ 2 + ‖δ x‖ ^ 2))
    (heq : ∀ᶠ x in l, δ x - M *ᵥ δ x = s x ^ 2 • d x - quadForm H (δ x) + e x) :
    Tendsto (fun x => (s x)⁻¹ • δ x) l
      (𝓝 (Real.sqrt (ℓ ⬝ᵥ d₀ / ℓ ⬝ᵥ quadForm H v) • v)) := by
  obtain ⟨K₀, hK₀, hbd⟩ := exists_norm_le_bordered M ℓ hinj
  set L : ℝ := ∑ i, |ℓ i| with hL
  set cH : ℝ := ∑ i, ∑ j, ∑ k, |H i j k| with hcH
  set D₁ : ℝ := ‖d₀‖ + 2 with hD₁
  set C₁ : ℝ := 8 * ‖v‖ ^ 2 + 8 * K₀ ^ 2 * D₁ ^ 2 with hC₁
  set C₂ : ℝ := K₀ * (D₁ + (cH + 1) * C₁) with hC₂
  set t : α → ℝ := fun x => ℓ ⬝ᵥ δ x / ℓ ⬝ᵥ v with ht
  set r : α → ι → ℝ := fun x => δ x - t x • v with hr
  have hδr : ∀ x, δ x = t x • v + r x := fun x => by simp [hr]
  have htlim : Tendsto t l (𝓝 0) := by
    simpa [ht] using (((continuous_const.dotProduct continuous_id).tendsto 0).comp hδ0).div_const
      (ℓ ⬝ᵥ v)
  have hrlim : Tendsto r l (𝓝 0) := by simpa [hr] using hδ0.sub (htlim.smul_const v)
  have hdb : ∀ᶠ x in l, ‖d x‖ ≤ ‖d₀‖ + 1 := hd.norm.eventually (eventually_le_nhds (lt_add_one _))
  have hs1 : ∀ᶠ x in l, s x ≤ 1 := hs0.eventually (eventually_le_nhds one_pos)
  have hδs : ∀ᶠ x in l, K₀ * (cH + 1) * ‖δ x‖ ≤ 1 / 2 := by
    have : Tendsto (fun x => K₀ * (cH + 1) * ‖δ x‖) l (𝓝 0) := by
      simpa using hδ0.norm.const_mul (K₀ * (cH + 1))
    exact this.eventually (eventually_le_nhds (by norm_num))
  -- the identities and the a-priori bounds at a fixed parameter
  have hmain : ∀ᶠ x in l, 0 < t x ∧ ℓ ⬝ᵥ r x = 0 ∧
      t x ^ 2 * ℓ ⬝ᵥ quadForm H v - s x ^ 2 * ℓ ⬝ᵥ d x =
        ℓ ⬝ᵥ e x - ℓ ⬝ᵥ (quadForm H (t x • v + r x) - quadForm H (t x • v)) ∧
      ‖δ x‖ ^ 2 ≤ C₁ * (t x ^ 2 + s x ^ 2) ∧ ‖r x‖ ≤ C₂ * (t x ^ 2 + s x ^ 2) := by
    filter_upwards [hs, hδpos, heq, he 1 one_pos, hdb, hs1, hδs] with x hsx hδx hx he1 hdx hsx1 hδx2
    exact bounds_of_sub_mulVec_eq_sub_quadForm hℓM hMv hℓv hbd rfl rfl hδx hx hsx.le hsx1
      (by linarith) (by simpa using he1) hδx2
  -- the relative size of the defect tends to zero
  set η : α → ℝ := fun x =>
    ℓ ⬝ᵥ e x - ℓ ⬝ᵥ (quadForm H (t x • v + r x) - quadForm H (t x • v)) with hη
  set φ : α → ℝ := fun x => |η x| / (s x ^ 2 + t x ^ 2) with hφ
  have hφ0 : Tendsto φ l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : Tendsto (fun x => L * cH * C₂ * (2 * (t x * ‖v‖) + ‖r x‖)) l (𝓝 0) := by
      simpa using ((htlim.mul_const ‖v‖).const_mul 2 |>.add hrlim.norm).const_mul (L * cH * C₂)
    set ε' : ℝ := ε / (4 * (L + 1) * (C₁ + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    filter_upwards [hs, hmain, he ε' hε'0, hsmall.eventually (eventually_lt_nhds
      (show (0 : ℝ) < ε / 4 by positivity))] with x hsx hx hex hsm
    obtain ⟨htx, -, -, hδ3, hr3⟩ := hx
    have hpos : 0 < s x ^ 2 + t x ^ 2 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hφ, div_lt_iff₀ hpos]
    have hC₁0 : 0 ≤ C₁ := by positivity
    refine abs_dotProduct_sub_quadForm_add_sub_lt hε'0.le hex (by simpa using hδ3) hr3 htx.le hpos
      ?_ hsm
    calc L * ε' * (1 + C₁) = ε / 4 * (L / (L + 1)) := by rw [hε']; field_simp; ring
      _ ≤ ε / 4 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε / 4 := mul_one _
  -- the square of the ratio, then the ratio
  set ρ : α → ℝ := fun x => t x / s x with hρ
  have hρsq : Tendsto (fun x => ρ x ^ 2) l (𝓝 (ℓ ⬝ᵥ d₀ / ℓ ⬝ᵥ quadForm H v)) := by
    refine tendsto_of_mul_eq_sub (κ := fun _ => ℓ ⬝ᵥ quadForm H v)
      (c := fun x => ℓ ⬝ᵥ d x) (e := fun x => ℓ ⬝ᵥ d x - ρ x ^ 2 * ℓ ⬝ᵥ quadForm H v)
      (ε₁ := φ) (ε₂ := φ) tendsto_const_nhds hHv.ne'
      (((continuous_const.dotProduct continuous_id).tendsto d₀).comp hd) hφ0 hφ0 ?_
    filter_upwards [hs, hmain] with x hsx hx
    obtain ⟨htx, -, hηx, -, -⟩ := hx
    refine ⟨by ring, ?_, by positivity⟩
    have hpos : 0 < s x ^ 2 + t x ^ 2 := by positivity
    have : ℓ ⬝ᵥ d x - ρ x ^ 2 * ℓ ⬝ᵥ quadForm H v = -(η x / s x ^ 2) := by
      simp only [hρ, hη, ← hηx]
      field_simp
      ring
    rw [this, abs_neg, abs_div, abs_of_pos (by positivity : 0 < s x ^ 2), abs_of_nonneg
      (sq_nonneg (ρ x)), hφ]
    refine le_of_eq ?_
    simp only [hρ]
    field_simp
  have hρlim : Tendsto ρ l (𝓝 (Real.sqrt (ℓ ⬝ᵥ d₀ / ℓ ⬝ᵥ quadForm H v))) := by
    refine ((Real.continuous_sqrt.tendsto _).comp hρsq).congr' ?_
    filter_upwards [hs, hmain] with x hsx hx
    exact Real.sqrt_sq (div_pos hx.1 hsx).le
  have hsr : Tendsto (fun x => (s x)⁻¹ • r x) l (𝓝 0) := by
    have hlim : Tendsto (fun x => C₂ * (ρ x * t x + s x)) l (𝓝 0) := by
      simpa using ((hρlim.mul htlim).add hs0).const_mul C₂
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hs, hmain] with x hsx hx
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsx, inv_mul_le_iff₀ hsx]
    refine hx.2.2.2.2.trans (le_of_eq ?_)
    simp only [hρ]
    field_simp
  have hfin := (hρlim.smul_const v).add hsr
  rw [add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [hs] with x hsx
  rw [hδr x, smul_add, smul_smul]
  simp only [hρ, div_eq_inv_mul]

end Matrix
