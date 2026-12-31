/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.PerronDirection

/-!
# A system of harmonic loops whose rests vanish

A finite system of harmonic means, each over loops and a rest. In the reciprocals `u` it reads

`u_R = Σ_e w_e · u_{t(e)}/(1 + h_e u_{t(e)}) + x_R`,

the sum over the loops `e` at `R`, each leading to one index `t(e)` with weight `w_e` and own cost
`h_e`, and `x_R` the contribution of the rest. The weights at `R` add to `1 − ρ_R`, and `ρ_R` is the
weight of the rest. When `u` is positive, the rests vanish, `ρ → 0`, each `x_R` is comparable with
`ρ_R`, the weights and the costs converge, the costs to positive limits, and the loops connect all
indices in the limit, the `u_R` tend to zero together and at one rate: with `π` the stationary law
of the limit weights,

`(Σ_R π_R x_R)/u_S² → Σ_R π_R Σ_e w_e h_e` at every index `S`.

The balance of the system against the stationary law gives the constant: to first order in `u` the
loops cancel, and what is left is the square of `u` times the mean cost of a loop against the
mean contribution of the rests.

## Main definitions

* `HarmonicLoop.stepMatrix` — the matrix of the weights from index to index.

## Main results

* `HarmonicLoop.sq_le_mul_sum_of_system` — `u_R² ≤ C·(1 + h₀)/h₀·Σ_S ρ_S` when `u` is positive, the
  loops cost at least `h₀ > 0`, `x_R ≤ C·ρ_R`, and the total weight of the rests is small against
  `h₀`.
* `HarmonicLoop.tendsto_sum_mul_div_sq` — the limit above.

## Modeling decisions

* The loops at an index `R` are a finite type `E R` with a target function; several loops may lead
  to the same index, and a weight may tend to zero.
* The contribution of a rest is compared with its weight: `c·ρ_R ≤ x_R ≤ C·ρ_R` with constants
  `c > 0` and `C ≥ 0`.
* The stationary law is a positive vector of total one with `π W = π` for the limit matrix `W`,
  which is irreducible.

## Scope

* No rate is given for the convergence.
* A loop that leads to several indices at once, or a rest whose contribution is not comparable to
  its weight, is not covered.

## Tags

harmonic mean, irreducible matrix, stationary law, asymptotics
-/

@[expose] public section

open Filter Topology Matrix

namespace HarmonicLoop

variable {n : Type*} [Fintype n] {E : n → Type*} [∀ R, Fintype (E R)]

open Classical in
/-- **The matrix of the weights**: the total weight of the loops from one index to another. -/
noncomputable def stepMatrix (tgt : ∀ R, E R → n) (w : ∀ R, E R → ℝ) : Matrix n n ℝ :=
  fun R S => ∑ e, if tgt R e = S then w R e else 0

/-- The matrix of the weights applied to a vector. -/
lemma stepMatrix_mulVec (tgt : ∀ R, E R → n) (w : ∀ R, E R → ℝ) (f : n → ℝ) (R : n) :
    (stepMatrix tgt w *ᵥ f) R = ∑ e, w R e * f (tgt R e) := by
  classical
  simp only [mulVec, dotProduct, stepMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (tgt R e)]
  · rw [if_pos rfl]
  · intro S _ hS
    rw [if_neg (Ne.symm hS), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype n] in
/-- The matrix of the weights depends continuously on the weights. -/
lemma tendsto_stepMatrix {ι : Type*} {l : Filter ι} (tgt : ∀ R, E R → n) {w : ι → ∀ R, E R → ℝ}
    {w₀ : ∀ R, E R → ℝ} (hw : ∀ R e, Tendsto (fun i => w i R e) l (𝓝 (w₀ R e))) :
    Tendsto (fun i => stepMatrix tgt (w i)) l (𝓝 (stepMatrix tgt w₀)) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun S => ?_
  refine tendsto_finsetSum _ fun e _ => ?_
  split_ifs
  · exact hw R e
  · exact tendsto_const_nhds

/-- **The greatest value alone bounds the system**: if the loops cost at least `h₀ > 0`, the rests
contribute at most `C` times their weight, and `C·(Σ ρ)·(1 + h₀) < h₀`, then every `u_R²` is at most
`C·(1 + h₀)/h₀` times the total weight of the rests. Here `u > 0` solves
`u_R = Σ_e w_e·u_{t(e)}/(1 + h_e u_{t(e)}) + x_R`, the weights `w_e ≥ 0` at `R` add to `1 − ρ_R`,
`ρ_R ≥ 0` and `C ≥ 0`. -/
lemma sq_le_mul_sum_of_system {tgt : ∀ R, E R → n} {w h : ∀ R, E R → ℝ} {u x ρ : n → ℝ}
    {h₀ C : ℝ} (hh₀ : 0 < h₀) (hC : 0 ≤ C) (hu : ∀ R, 0 < u R) (hw : ∀ R e, 0 ≤ w R e)
    (hh : ∀ R e, h₀ ≤ h R e) (hρ : ∀ R, 0 ≤ ρ R) (hsum : ∀ R, ∑ e, w R e = 1 - ρ R)
    (heq : ∀ R, u R = ∑ e, w R e * (u (tgt R e) / (1 + h R e * u (tgt R e))) + x R)
    (hx : ∀ R, x R ≤ C * ρ R) (hsmall : C * (∑ S, ρ S) * (1 + h₀) < h₀) (R : n) :
    u R ^ 2 ≤ C * (1 + h₀) / h₀ * ∑ S, ρ S := by
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image Finset.univ u ⟨R, Finset.mem_univ R⟩
  have hm := hu A
  set m := u A
  have hd : 0 < 1 + h₀ * m := by positivity
  have hterm : ∀ e : E A, w A e * (u (tgt A e) / (1 + h A e * u (tgt A e))) ≤
      w A e * (m / (1 + h₀ * m)) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (hw A e)
    have h1 := hu (tgt A e)
    have h2 : u (tgt A e) ≤ m := hA _ (Finset.mem_univ _)
    have h3 := mul_le_mul_of_nonneg_right (hh A e) h1.le
    have h4 : 0 < h₀ * u (tgt A e) := mul_pos hh₀ h1
    rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_le_mul_of_nonneg_right h3 hm.le]
  have h1 : m ≤ (1 - ρ A) * (m / (1 + h₀ * m)) + C * ρ A := by
    calc m = _ := heq A
      _ ≤ ∑ e, w A e * (m / (1 + h₀ * m)) + C * ρ A :=
        add_le_add (Finset.sum_le_sum fun e _ => hterm e) (hx A)
      _ = _ := by rw [← Finset.sum_mul, hsum A]
  have hρA : ρ A ≤ ∑ S, ρ S := Finset.single_le_sum (fun S _ => hρ S) (Finset.mem_univ A)
  have h2 : m * (h₀ * m) ≤ C * (∑ S, ρ S) * (1 + h₀ * m) := by
    have h3 : (1 - ρ A) * (m / (1 + h₀ * m)) ≤ m / (1 + h₀ * m) :=
      mul_le_of_le_one_left (by positivity) (by linarith [hρ A])
    have h4 : m ≤ m / (1 + h₀ * m) + C * ∑ S, ρ S := by
      linarith [mul_le_mul_of_nonneg_left hρA hC]
    have h5 := mul_le_mul_of_nonneg_right h4 hd.le
    rw [add_mul, div_mul_cancel₀ _ hd.ne'] at h5
    nlinarith
  have hD : 0 ≤ C * ∑ S, ρ S := mul_nonneg hC (Finset.sum_nonneg fun S _ => hρ S)
  have hm1 : m ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h3 : C * (∑ S, ρ S) * (1 + h₀ * m) ≤ C * (∑ S, ρ S) * ((1 + h₀) * m) :=
      mul_le_mul_of_nonneg_left (by linarith) hD
    have h4 := mul_lt_mul_of_pos_right hsmall hm
    have h5 := mul_le_mul_of_nonneg_left hcon.le (mul_pos hh₀ hm).le
    linarith
  have h6 : h₀ * m ^ 2 ≤ C * (1 + h₀) * ∑ S, ρ S := by
    have h3 : C * (∑ S, ρ S) * (1 + h₀ * m) ≤ C * (∑ S, ρ S) * (1 + h₀) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hD
    linarith
  have h7 : u R ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (hu R).le (hA R (Finset.mem_univ R)) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ hh₀]
  nlinarith

/-- The row sum of the matrix of the weights is the total weight of the loops at that index. -/
private lemma sum_stepMatrix (tgt : ∀ R, E R → n) (w : ∀ R, E R → ℝ) (R : n) :
    ∑ T, stepMatrix tgt w R T = ∑ e, w R e := by
  simpa [mulVec, dotProduct] using stepMatrix_mulVec tgt w (fun _ => 1) R

/-- **The loss of the loops** at an index `R`:
`Σ_e w_e · h_e u_{t(e)}² / (1 + h_e u_{t(e)})`, what the costs take from the weighted mean
`Σ_e w_e u_{t(e)}`. -/
private noncomputable def stepLoss (tgt : ∀ R, E R → n) (w h : ∀ R, E R → ℝ) (u : n → ℝ)
    (R : n) : ℝ :=
  ∑ e, w R e * (h R e * u (tgt R e) ^ 2 / (1 + h R e * u (tgt R e)))

/-- The equation of the system at an index, with nonvanishing denominators, reads
`u_R = (W u)_R − L_R + x_R`, `W` the matrix of the weights and `L` the loss. -/
private lemma eq_mulVec_sub_stepLoss {tgt : ∀ R, E R → n} {w h : ∀ R, E R → ℝ} {u x : n → ℝ}
    {R : n} (hden : ∀ e, 1 + h R e * u (tgt R e) ≠ 0)
    (heq : u R = ∑ e, w R e * (u (tgt R e) / (1 + h R e * u (tgt R e))) + x R) :
    u R = (stepMatrix tgt w *ᵥ u) R - stepLoss tgt w h u R + x R := by
  have hsplit : ∀ W H U : ℝ, 1 + H * U ≠ 0 →
      W * (U / (1 + H * U)) = W * U - W * (H * U ^ 2 / (1 + H * U)) := by
    intro W H U hne
    rw [← mul_sub]
    congr 1
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hne]
    ring
  rw [stepMatrix_mulVec, stepLoss, ← Finset.sum_sub_distrib]
  conv_lhs => rw [heq]
  congr 1
  exact Finset.sum_congr rfl fun e _ => hsplit _ _ _ (hden e)

omit [Fintype n] in
/-- The loss is nonnegative when the weights, the costs and the values at the targets are. -/
private lemma stepLoss_nonneg {tgt : ∀ R, E R → n} {w h : ∀ R, E R → ℝ} {u : n → ℝ} {R : n}
    (hw : ∀ e, 0 ≤ w R e) (hh : ∀ e, 0 ≤ h R e) (hu : ∀ e, 0 ≤ u (tgt R e)) :
    0 ≤ stepLoss tgt w h u R :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e) (div_nonneg (mul_nonneg (hh e) (sq_nonneg _))
    (add_nonneg zero_le_one (mul_nonneg (hh e) (hu e))))

omit [Fintype n] in
/-- With nonnegative weights of total at most one, costs in `[0, b]` and values at the targets in
`[0, M]`, the loss is at most `b M²`. -/
private lemma stepLoss_le {tgt : ∀ R, E R → n} {w h : ∀ R, E R → ℝ} {u : n → ℝ} {R : n}
    {b M : ℝ} (hb : 0 ≤ b) (hw : ∀ e, 0 ≤ w R e) (hsum : ∑ e, w R e ≤ 1) (hh : ∀ e, 0 ≤ h R e)
    (hhb : ∀ e, h R e ≤ b) (hu : ∀ e, 0 ≤ u (tgt R e)) (huM : ∀ e, u (tgt R e) ≤ M) :
    stepLoss tgt w h u R ≤ b * M ^ 2 := by
  have h1 : ∀ e : E R, w R e * (h R e * u (tgt R e) ^ 2 / (1 + h R e * u (tgt R e))) ≤
      w R e * (b * M ^ 2) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (hw e)
    have h2 : h R e * u (tgt R e) ^ 2 ≤ b * M ^ 2 :=
      mul_le_mul (hhb e) (pow_le_pow_left₀ (hu e) (huM e) 2) (sq_nonneg _) hb
    refine (div_le_self (mul_nonneg (hh e) (sq_nonneg _)) ?_).trans h2
    linarith [mul_nonneg (hh e) (hu e)]
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg hb (sq_nonneg _)) hsum

/-- **The rests are of the order of the square of the values**, at one set of data: if
`Σ q x = Σ q ρ u + Σ q L` with `q ≥ a > 0` of total at most `2`, `ρ ≥ 0`, `c ρ ≤ x`, `c ≥ 0`,
`u ≤ M ≤ c/2`, `L ≤ b M²` and `b ≥ 0`, then `x ≤ (4b/a) M²` at every index. -/
private lemma le_mul_sq_of_balance {q x ρ u L : n → ℝ} {a b c M : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hq : ∀ R, a ≤ q R) (hqs : ∑ R, q R ≤ 2) (hρ : ∀ R, 0 ≤ ρ R)
    (hx : ∀ R, c * ρ R ≤ x R) (hu : ∀ R, u R ≤ M) (hM : M ≤ c / 2)
    (hL : ∀ R, L R ≤ b * M ^ 2)
    (hbal : ∑ R, q R * x R = ∑ R, q R * (ρ R * u R) + ∑ R, q R * L R) (R : n) :
    x R ≤ 4 * b / a * M ^ 2 := by
  have hq0 : ∀ R, 0 ≤ q R := fun R => ha.le.trans (hq R)
  have hx0 : ∀ R, 0 ≤ x R := fun R => (mul_nonneg hc (hρ R)).trans (hx R)
  set X := ∑ R, q R * x R
  have h6 : ∑ R, q R * (ρ R * u R) ≤ X / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun R _ => ?_
    have h7 : ρ R * u R ≤ x R / 2 := by
      have h8 := mul_le_mul_of_nonneg_left ((hu R).trans hM) (hρ R)
      linarith [hx R]
    linarith [mul_le_mul_of_nonneg_left h7 (hq0 R)]
  have h9 : ∑ R, q R * L R ≤ 2 * (b * M ^ 2) := by
    refine (Finset.sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hL R) (hq0 R)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hqs (mul_nonneg hb (sq_nonneg _))
  have h11 : q R * x R ≤ X := Finset.single_le_sum
    (f := fun R => q R * x R) (fun R _ => mul_nonneg (hq0 R) (hx0 R)) (Finset.mem_univ R)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_right (hq R) (hx0 R)]

/-- **The direction of positive values with a small residual.** Let `W_i → W₀`, `W₀` irreducible
with all row sums one, `u_i > 0`, `M_i = Σ_R u_i(R) → 0` and
`|u_i(R) − (W_i u_i)(R)| ≤ K M_i²` eventually. Then `u_i(R)/M_i → 1/card n` at every `R`. -/
private lemma tendsto_div_sum_of_abs_residual_le {ι : Type*} {l : Filter ι}
    {W₀ : Matrix n n ℝ} (hirr : W₀.IsIrreducible) (hrow : ∀ R, ∑ T, W₀ R T = 1)
    {W : ι → Matrix n n ℝ} (hW : Tendsto W l (𝓝 W₀)) {u : ι → n → ℝ}
    (hu : ∀ᶠ i in l, ∀ R, 0 < u i R) (hM0 : Tendsto (fun i => ∑ R, u i R) l (𝓝 0)) {K : ℝ}
    (hres : ∀ᶠ i in l, ∀ R, |u i R - (W i *ᵥ u i) R| ≤ K * (∑ S, u i S) ^ 2) (R : n) :
    Tendsto (fun i => u i R / ∑ S, u i S) l (𝓝 ((Fintype.card n : ℝ)⁻¹)) := by
  have : Nonempty n := ⟨R⟩
  have h1 := hirr.tendsto_inv_sum_smul_of_residual (r := 1) (v := fun _ => 1)
    (fun _ => one_pos) (fun R => by simpa [mulVec, dotProduct] using hrow R) hW
    tendsto_const_nhds (y := u) (c := fun _ => 1)
    (hu.mono fun i hi R => (hi R).le) (hu.mono fun i hi h0 => by
      have := hi R
      rw [h0] at this
      exact lt_irrefl _ this) (by
        refine tendsto_pi_nhds.2 fun R => ?_
        have h2 : Tendsto (fun i => K * ∑ S, u i S) l (𝓝 0) := by
          simpa using hM0.const_mul K
        refine squeeze_zero_norm' ?_ h2
        filter_upwards [hres, hu] with i h3 h4
        have hMpos : 0 < ∑ S, u i S := Finset.sum_pos (fun S _ => h4 S) Finset.univ_nonempty
        have h5 : ((∑ S, u i S)⁻¹ • ((1 : ℝ) • u i - W i *ᵥ u i)) R =
            (∑ S, u i S)⁻¹ * (u i R - (W i *ᵥ u i) R) := by
          simp only [Pi.smul_apply, Pi.sub_apply, one_smul, smul_eq_mul]
        rw [h5, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hMpos), inv_mul_le_iff₀ hMpos]
        linarith [h3 R])
  have h2 := tendsto_pi_nhds.1 h1 R
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h2
  refine h2.congr fun i => ?_
  rw [inv_mul_eq_div]

section Limit

variable [Nonempty n] {ι : Type*} {l : Filter ι} {tgt : ∀ R, E R → n} {w h : ι → ∀ R, E R → ℝ}
  {u x ρ : ι → n → ℝ} {w₀ h₀ : ∀ R, E R → ℝ} {π : n → ℝ} {c C : ℝ}

/-- **The limit constant of a system of loops whose rests vanish.** Let `u_R > 0` satisfy
`u_R = Σ_e w_e·u_{t(e)}/(1 + h_e u_{t(e)}) + x_R` with weights of total `1 − ρ_R` and
`c·ρ_R ≤ x_R ≤ C·ρ_R`. If `ρ → 0`, the weights and the costs tend to `w₀` and to `h₀ > 0`, and the
matrix of the weights `w₀` is irreducible with the stationary law `π`, then `(Σ_R π_R x_R)/u_S²`
tends to `Σ_R π_R Σ_e w₀_e h₀_e`, at every index `S`. Here `c > 0`, `C ≥ 0`, the weights and `ρ` are
nonnegative, the costs are positive, and `π` is positive with total one. -/
theorem tendsto_sum_mul_div_sq (hc : 0 < c) (hC : 0 ≤ C) (hu : ∀ i R, 0 < u i R)
    (hw : ∀ i R e, 0 ≤ w i R e) (hh : ∀ i R e, 0 < h i R e) (hρ : ∀ i R, 0 ≤ ρ i R)
    (hsum : ∀ i R, ∑ e, w i R e = 1 - ρ i R)
    (heq : ∀ i R, u i R =
      ∑ e, w i R e * (u i (tgt R e) / (1 + h i R e * u i (tgt R e))) + x i R)
    (hx : ∀ i R, c * ρ i R ≤ x i R ∧ x i R ≤ C * ρ i R)
    (hρ0 : ∀ R, Tendsto (fun i => ρ i R) l (𝓝 0))
    (hw0 : ∀ R e, Tendsto (fun i => w i R e) l (𝓝 (w₀ R e)))
    (hh0 : ∀ R e, Tendsto (fun i => h i R e) l (𝓝 (h₀ R e))) (hh₀ : ∀ R e, 0 < h₀ R e)
    (hirr : (stepMatrix tgt w₀).IsIrreducible) (hπ : ∀ R, 0 < π R) (hπ1 : ∑ R, π R = 1)
    (hstat : π ᵥ* stepMatrix tgt w₀ = π) (S : n) :
    Tendsto (fun i => (∑ R, π R * x i R) / u i S ^ 2) l
      (𝓝 (∑ R, π R * ∑ e, w₀ R e * h₀ R e)) := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hrow0 : ∀ R, ∑ e, w₀ R e = 1 := fun R => by
    have h1 := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) => hw0 R e
    have h2 : Tendsto (fun i => ∑ e, w i R e) l (𝓝 (1 - 0)) :=
      ((hρ0 R).const_sub 1).congr fun i => (hsum i R).symm
    rw [sub_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hwle : ∀ i R, ∑ e, w i R e ≤ 1 := fun i R => by linarith [hsum i R, hρ i R]
  have hWt := tendsto_stepMatrix tgt hw0
  -- bounds of the costs
  obtain ⟨a, ha, hab⟩ : ∃ a : ℝ, 0 < a ∧ ∀ R e, a < h₀ R e :=
    (Finite.exists_pos_lt_of_forall_pos (f := fun i : Σ R, E R => h₀ i.1 i.2)
      fun i => hh₀ i.1 i.2).imp fun _ h => ⟨h.1, fun R e => h.2 ⟨R, e⟩⟩
  obtain ⟨b, hb, hbb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ R e, h₀ R e < b := by
    rcases isEmpty_or_nonempty (Σ R, E R) with he | he
    · exact ⟨1, one_pos, fun R e => (he.false ⟨R, e⟩).elim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i : Σ R, E R => h₀ i.1 i.2
      exact ⟨h₀ i.1 i.2 + 1, by linarith [hh₀ i.1 i.2], fun R e =>
        (hi ⟨R, e⟩).trans_lt (lt_add_one _)⟩
  have hha : ∀ᶠ i in l, ∀ R e, a ≤ h i R e :=
    eventually_all.2 fun R => eventually_all.2 fun e =>
      ((hh0 R e).eventually (lt_mem_nhds (hab R e))).mono fun _ h => h.le
  have hhb : ∀ᶠ i in l, ∀ R e, h i R e ≤ b :=
    eventually_all.2 fun R => eventually_all.2 fun e =>
      ((hh0 R e).eventually (gt_mem_nhds (hbb R e))).mono fun _ h => h.le
  -- the values tend to zero
  have hρs : Tendsto (fun i => ∑ R, ρ i R) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) => hρ0 R
  have hu0 : ∀ R, Tendsto (fun i => u i R) l (𝓝 0) := by
    intro R
    have h1 : Tendsto (fun i => √(C * (1 + a) / a * ∑ S, ρ i S)) l (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp (hρs.const_mul (C * (1 + a) / a))
      simpa [Function.comp_def] using this
    have h2 : ∀ᶠ i in l, C * (∑ S, ρ i S) * (1 + a) < a := by
      have := (hρs.const_mul C).mul_const (1 + a)
      rw [mul_zero, zero_mul] at this
      exact this.eventually (gt_mem_nhds ha)
    refine squeeze_zero' (Eventually.of_forall fun i => (hu i R).le) ?_ h1
    filter_upwards [h2, hha] with i hi1 hi2
    exact Real.le_sqrt_of_sq_le (sq_le_mul_sum_of_system ha hC (hu i) (hw i) hi2 (hρ i) (hsum i)
      (heq i) (fun R => (hx i R).2) hi1 R)
  set M : ι → ℝ := fun i => ∑ R, u i R with hMdef
  have hMpos : ∀ i, 0 < M i := fun i =>
    Finset.sum_pos (fun R _ => hu i R) Finset.univ_nonempty
  have huM : ∀ i R, u i R ≤ M i := fun i R =>
    Finset.single_le_sum (fun R _ => (hu i R).le) (Finset.mem_univ R)
  have hM0 : Tendsto M l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) => hu0 R
  -- the loss at a loop
  set L : ι → n → ℝ := fun i R => stepLoss tgt (w i) (h i) (u i) R with hLdef
  have heqL : ∀ i R, u i R = (stepMatrix tgt (w i) *ᵥ u i) R - L i R + x i R := fun i R =>
    eq_mulVec_sub_stepLoss
      (fun e => (add_pos one_pos (mul_pos (hh i R e) (hu i (tgt R e)))).ne') (heq i R)
  have hL0 : ∀ i R, 0 ≤ L i R := fun i R =>
    stepLoss_nonneg (hw i R) (fun e => (hh i R e).le) fun e => (hu i (tgt R e)).le
  have hLle : ∀ᶠ i in l, ∀ R, L i R ≤ b * M i ^ 2 := by
    filter_upwards [hhb] with i hi R
    exact stepLoss_le hb.le (hw i R) (hwle i R) (fun e => (hh i R e).le) (hi R)
      (fun e => (hu i (tgt R e)).le) fun e => huM i (tgt R e)
  -- stationary laws of the normalised weights
  have hρhalf : ∀ᶠ i in l, ∀ R, ρ i R ≤ 1 / 2 :=
    eventually_all.2 fun R => ((hρ0 R).eventually (gt_mem_nhds one_half_pos)).mono fun _ h => h.le
  let A : ι → Matrix n n ℝ := fun i R T => stepMatrix tgt (w i) R T / (1 - ρ i R)
  have hAt : Tendsto A l (𝓝 (stepMatrix tgt w₀)) := by
    refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun T => ?_
    have := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hWt R) T).div ((hρ0 R).const_sub 1)
      (by norm_num)
    rwa [sub_zero, div_one] at this
  have hAn : ∀ᶠ i in l, ∀ R T, 0 ≤ A i R T := by
    filter_upwards [hρhalf] with i hi R T
    refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (by linarith [hi R])
    split_ifs
    · exact hw i R e
    · exact le_rfl
  have hA1 : ∀ᶠ i in l, ∀ R, ∑ T, A i R T = 1 := by
    filter_upwards [hρhalf] with i hi R
    simp only [A]
    rw [← Finset.sum_div, sum_stepMatrix, hsum i R, div_self]
    linarith [hi R]
  obtain ⟨p, hp, hpt⟩ := hirr.exists_tendsto_stationary hπ hπ1 hstat hAt hAn hA1
  set q : ι → n → ℝ := fun i R => p i R / (1 - ρ i R) with hqdef
  have hqt : ∀ R, Tendsto (fun i => q i R) l (𝓝 (π R)) := by
    intro R
    have := (tendsto_pi_nhds.1 hpt R).div ((hρ0 R).const_sub 1) (by norm_num)
    rwa [sub_zero, div_one] at this
  -- the balance
  have hbal : ∀ᶠ i in l, ∑ R, q i R * x i R =
      ∑ R, q i R * (ρ i R * u i R) + ∑ R, q i R * L i R := by
    filter_upwards [hp, hρhalf] with i hi hi2
    have h1 : ∑ R, q i R * (stepMatrix tgt (w i) *ᵥ u i) R = ∑ T, p i T * u i T := by
      have h2 : ∑ R, q i R * (stepMatrix tgt (w i) *ᵥ u i) R = p i ⬝ᵥ (A i *ᵥ u i) := by
        simp only [dotProduct, mulVec, A, Finset.mul_sum, hqdef]
        refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => ?_
        ring
      rw [h2, dotProduct_mulVec, hi.2.2]
      rfl
    have h3 : ∀ R, q i R * x i R = q i R * u i R -
        q i R * (stepMatrix tgt (w i) *ᵥ u i) R + q i R * L i R := fun R => by
      linear_combination q i R * (-heqL i R)
    have h4 : ∀ R, q i R * (ρ i R * u i R) = q i R * u i R - p i R * u i R := fun R => by
      have : 1 - ρ i R ≠ 0 := by linarith [hi2 R]
      simp only [hqdef]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun R _ => h3 R, Finset.sum_congr rfl fun R _ => h4 R,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1]
  -- the rests are of the order of the square of the values
  obtain ⟨K, hK0, hxK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l, ∀ R, x i R ≤ K * M i ^ 2 := by
    obtain ⟨d, hd0, hdπ⟩ := Finite.exists_pos_lt_of_forall_pos hπ
    have hqlow : ∀ᶠ i in l, ∀ R, d ≤ q i R := eventually_all.2 fun R =>
      ((hqt R).eventually (lt_mem_nhds (hdπ R))).mono fun _ h => h.le
    have hqs : ∀ᶠ i in l, ∑ R, q i R ≤ 2 := by
      have h1 := tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) => hqt R
      rw [hπ1] at h1
      exact (h1.eventually (gt_mem_nhds one_lt_two)).mono fun _ h => h.le
    have hMc : ∀ᶠ i in l, M i ≤ c / 2 :=
      (hM0.eventually (gt_mem_nhds (half_pos hc))).mono fun _ h => h.le
    refine ⟨4 * b / d, div_nonneg (by positivity) hd0.le, ?_⟩
    filter_upwards [hbal, hqlow, hqs, hMc, hLle] with i h1 h2 h3 h4 h5 R
    exact le_mul_sq_of_balance hd0 hb.le hc.le h2 h3 (hρ i) (fun R => (hx i R).1)
      (huM i) h4 h5 h1 R
  -- the direction of the values
  have hdir : ∀ R, Tendsto (fun i => u i R / M i) l (𝓝 ((Fintype.card n : ℝ)⁻¹)) := by
    refine tendsto_div_sum_of_abs_residual_le hirr
      (fun R => (sum_stepMatrix tgt w₀ R).trans (hrow0 R)) hWt (Eventually.of_forall hu) hM0
      (K := K + b) ?_
    filter_upwards [hxK, hLle] with i h3 h4 R
    have h5 : u i R - (stepMatrix tgt (w i) *ᵥ u i) R = x i R - L i R := by
      linarith [heqL i R]
    have hx0 : 0 ≤ x i R := (mul_nonneg hc.le (hρ i R)).trans (hx i R).1
    have := h3 R
    have := h4 R
    have := hL0 i R
    have : 0 ≤ K * M i ^ 2 := by positivity
    have : 0 ≤ b * M i ^ 2 := by positivity
    change |u i R - (stepMatrix tgt (w i) *ᵥ u i) R| ≤ (K + b) * M i ^ 2
    rw [h5, abs_le]
    constructor <;> linarith
  -- the balance over the square of the total
  have hρM : ∀ R, Tendsto (fun i => ρ i R / M i) l (𝓝 0) := by
    intro R
    have h2 : Tendsto (fun i => K / c * M i) l (𝓝 0) := by simpa using hM0.const_mul (K / c)
    refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (hρ i R) (hMpos i).le) ?_ h2
    filter_upwards [hxK] with i h3
    rw [div_le_iff₀ (hMpos i), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [h3 R, (hx i R).1]
  have hLM : ∀ R, Tendsto (fun i => L i R / M i ^ 2) l
      (𝓝 (∑ e, w₀ R e * (h₀ R e * ((Fintype.card n : ℝ)⁻¹) ^ 2 / (1 + h₀ R e * 0)))) := by
    intro R
    have h1 := tendsto_finsetSum Finset.univ fun e (_ : e ∈ Finset.univ) =>
      (hw0 R e).mul (((hh0 R e).mul ((hdir (tgt R e)).pow 2)).div
        (((hh0 R e).mul (hu0 (tgt R e))).const_add 1) (by norm_num))
    refine h1.congr fun i => ?_
    simp only [hLdef, stepLoss, Pi.div_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hX : Tendsto (fun i => (∑ R, q i R * x i R) / M i ^ 2) l
      (𝓝 (∑ R, π R * ∑ e, w₀ R e *
        (h₀ R e * ((Fintype.card n : ℝ)⁻¹) ^ 2 / (1 + h₀ R e * 0)))) := by
    have h1 := (tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) =>
      (hqt R).mul ((hρM R).mul (hdir R))).add
      (tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) => (hqt R).mul (hLM R))
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h1 ⊢
    refine h1.congr' (hbal.mono fun i hi => ?_)
    have := (hMpos i).ne'
    beta_reduce
    rw [hi, add_div, Finset.sum_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun R _ => ?_
      field_simp
    · refine Finset.sum_congr rfl fun R _ => ?_
      rw [mul_div_assoc]
  have hd0 : Tendsto (fun i => ∑ R, (π R - q i R) * (x i R / M i ^ 2)) l (𝓝 0) := by
    have h1 : ∀ R, Tendsto (fun i => (π R - q i R) * (x i R / M i ^ 2)) l (𝓝 0) := by
      intro R
      have h2 : Tendsto (fun i => |π R - q i R| * K) l (𝓝 0) := by
        have := ((hqt R).const_sub (π R)).abs.mul_const K
        simpa using this
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [hxK] with i h3
      have hx0 : 0 ≤ x i R := (mul_nonneg hc.le (hρ i R)).trans (hx i R).1
      have hM2 : 0 < M i ^ 2 := pow_pos (hMpos i) 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hx0 hM2.le)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hM2).2 (h3 R)) (abs_nonneg _)
    simpa using tendsto_finsetSum Finset.univ fun R (_ : R ∈ Finset.univ) => h1 R
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hfin := (hX.add hd0).div ((hdir S).pow 2) (by positivity)
  have hlim : (∑ R, π R * ∑ e, w₀ R e *
      (h₀ R e * ((Fintype.card n : ℝ)⁻¹) ^ 2 / (1 + h₀ R e * 0)) + 0) /
        ((Fintype.card n : ℝ)⁻¹) ^ 2 = ∑ R, π R * ∑ e, w₀ R e * h₀ R e := by
    rw [add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have := hcard.ne'
    rw [mul_zero, add_zero, div_one]
    field_simp
  rw [hlim] at hfin
  refine hfin.congr fun i => ?_
  have := (hMpos i).ne'
  have := (hu i S).ne'
  have h1 : (∑ R, q i R * x i R) / M i ^ 2 + ∑ R, (π R - q i R) * (x i R / M i ^ 2) =
      (∑ R, π R * x i R) / M i ^ 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun R _ => by ring
  simp only [Pi.div_apply]
  rw [h1]
  field_simp

end Limit

end HarmonicLoop
