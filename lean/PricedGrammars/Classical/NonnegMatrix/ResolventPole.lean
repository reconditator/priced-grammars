/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.ResolventGap

/-!
# The simple pole of the resolvent of an irreducible nonnegative matrix

Let `A` be an irreducible nonnegative matrix with a strictly positive right eigenvector `v` and a
strictly positive left eigenvector `u` at the eigenvalue `r` (then `r` is the real spectral
radius of `A`). As `σ ↓ r`, the resolvent `(σI − A)⁻¹` blows up like `(σ − r)⁻¹` times the Perron
projection: `(σ − r)·(σI − A)⁻¹ → v uᵀ / ⟨u, v⟩`. Periodic `A` is included.

## Main results

* `Matrix.IsIrreducible.tendsto_sub_smul_inv_smul_one_sub_mulVec_of_nonneg` — for a nonnegative
  source `d` with `⟨u, d⟩ > 0`, `(σ − r)·(σI − A)⁻¹ d → (⟨u, d⟩ / ⟨u, v⟩)·v`.
* `Matrix.IsIrreducible.tendsto_sub_smul_inv_smul_one_sub` — the matrix limit
  `(σ − r)·(σI − A)⁻¹ → ⟨u, v⟩⁻¹·v uᵀ`.
* `Matrix.IsIrreducible.tendsto_sub_smul_inv_smul_one_sub_mulVec` — for every source `d`,
  `(σ − r)·(σI − A)⁻¹ d → (⟨u, d⟩ / ⟨u, v⟩)·v`.
* `Matrix.tendsto_inv_smul_one_sub` — away from a pole the resolvent is continuous: for any real
  matrix `B` with `rI − B` invertible, `(σI − B)⁻¹ → (rI − B)⁻¹` as `σ → r`.

## Modeling decisions

* The approach `σ ↓ r` is the filter `𝓝[>] r`; matrices carry the entrywise (product) topology.
* The eigenvalue `r` is not assumed to be the spectral radius: a strictly positive eigenvector
  forces it (`Matrix.realRadius_eq_of_mulVec_eq`).
* The direction of `(σI − A)⁻¹ d` is read with
  `Matrix.IsIrreducible.tendsto_inv_sum_smul_of_mulVec_le` and its scale with the exact gap
  `Matrix.sub_mul_dotProduct_inv_smul_one_sub_mulVec`.

## Scope

* Irreducibility and strict positivity of both eigenvectors are assumed for the pole; for a
  reducible matrix the pole may have higher order and the limit is not stated here.
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The resolvent is continuous at an invertible point**: `(σI − B)⁻¹ → (rI − B)⁻¹` as `σ → r`
along any filter below `𝓝 r`, when `rI − B` is invertible. -/
theorem tendsto_inv_smul_one_sub {B : Matrix n n ℝ} {r : ℝ}
    (h : IsUnit (r • (1 : Matrix n n ℝ) - B)) {l : Filter ℝ} (hl : l ≤ 𝓝 r) :
    Tendsto (fun σ => (σ • (1 : Matrix n n ℝ) - B)⁻¹) l (𝓝 ((r • (1 : Matrix n n ℝ) - B)⁻¹)) := by
  have hdet : (r • (1 : Matrix n n ℝ) - B).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 h).ne_zero
  have hinv : ContinuousAt Ring.inverse (r • (1 : Matrix n n ℝ) - B).det := by
    have : (Ring.inverse : ℝ → ℝ) = fun x => x⁻¹ := funext Ring.inverse_eq_inv
    rw [this]
    exact continuousAt_inv₀ hdet
  have hc : Continuous fun σ : ℝ => σ • (1 : Matrix n n ℝ) - B := by fun_prop
  exact ((continuousAt_matrix_inv _ hinv).tendsto.comp (hc.tendsto r)).mono_left hl

/-- **The pole of the resolvent at a nonnegative source**: for an irreducible nonnegative `A`
with strictly positive right and left eigenvectors `v`, `u` at `r`, and a nonnegative `d` with
`⟨u, d⟩ > 0`, `(σ − r)·(σI − A)⁻¹ d → (⟨u, d⟩ / ⟨u, v⟩)·v` as `σ ↓ r`. -/
theorem IsIrreducible.tendsto_sub_smul_inv_smul_one_sub_mulVec_of_nonneg [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) {r : ℝ} {v u : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (A *ᵥ v) i = r * v i) (hu : ∀ i, 0 < u i)
    (hur : ∀ j, (u ᵥ* A) j = r * u j) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hud : 0 < u ⬝ᵥ d) :
    Tendsto (fun σ => (σ - r) • ((σ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ d)) (𝓝[>] r)
      (𝓝 (((u ⬝ᵥ d) / (u ⬝ᵥ v)) • v)) := by
  have hM := hA.nonneg
  have hr0 : 0 ≤ r := by
    obtain ⟨i⟩ := ‹Nonempty n›
    have h := hvr i
    have h0 : 0 ≤ (A *ᵥ v) i := Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hv j).le
    exact nonneg_of_mul_nonneg_left (h ▸ h0) (hv i)
  have hrr : A.realRadius = r := realRadius_eq_of_mulVec_eq hM hv hr0 hvr
  set z : ℝ → n → ℝ := fun σ => (σ - r) • ((σ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ d)
  have hev : ∀ᶠ σ in 𝓝[>] r, r < σ := self_mem_nhdsWithin
  have hz0 : ∀ σ, r < σ → ∀ i, 0 ≤ z σ i := fun σ hσ i => by
    have hσ' : A.realRadius < σ := hrr ▸ hσ
    exact mul_nonneg (sub_nonneg.2 hσ.le) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_smul_one_sub_nonneg hM hσ' i j) (hd j))
  have hgap : ∀ σ, r < σ → u ⬝ᵥ z σ = u ⬝ᵥ d := fun σ hσ => by
    have hσ' : A.realRadius < σ := hrr ▸ hσ
    rw [dotProduct_smul, smul_eq_mul]
    exact sub_mul_dotProduct_inv_smul_one_sub_mulVec hM hσ' hur d
  have hsol : ∀ σ, r < σ → (σ • (1 : Matrix n n ℝ) - A) *ᵥ z σ = (σ - r) • d := fun σ hσ => by
    have hσ' : A.realRadius < σ := hrr ▸ hσ
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1
      (isUnit_smul_one_sub_of_realRadius_lt hM hσ')), one_mulVec]
  have hsup : ∀ σ, r < σ → ∀ i, (A *ᵥ z σ) i ≤ σ * z σ i := fun σ hσ i => by
    have h := congrFun (hsol σ hσ) i
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h
    nlinarith [mul_nonneg (sub_nonneg.2 hσ.le) (hd i)]
  have hzne : ∀ σ, r < σ → z σ ≠ 0 := fun σ hσ h0 => by
    have := hgap σ hσ
    rw [h0, dotProduct_zero] at this
    exact hud.ne this
  have hdir := hA.tendsto_inv_sum_smul_of_mulVec_le hv hvr (A := fun _ : ℝ => A)
    (c := fun σ => σ) (y := z) (l := 𝓝[>] r) tendsto_const_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds) (hev.mono hz0) (hev.mono hzne) (hev.mono hsup)
  set w₀ : n → ℝ := (∑ i, v i)⁻¹ • v
  have hsv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have huv : 0 < u ⬝ᵥ v := Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  have huw : u ⬝ᵥ w₀ ≠ 0 := by
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hsv.ne') huv.ne'
  have hc : Continuous fun w : n → ℝ => u ⬝ᵥ w := continuous_const.dotProduct continuous_id
  have hudir := (hc.tendsto w₀).comp hdir
  have hS := (tendsto_const_nhds (x := u ⬝ᵥ d)).div hudir huw
  have hlim := hS.smul hdir
  have hval : ((u ⬝ᵥ d) / (u ⬝ᵥ w₀)) • w₀ = ((u ⬝ᵥ d) / (u ⬝ᵥ v)) • v := by
    simp only [w₀, dotProduct_smul, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev] with σ hσ
  have hSpos : 0 < ∑ i, z σ i := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hzne σ hσ)
    exact Finset.sum_pos' (fun i _ => hz0 σ hσ i)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hz0 σ hσ j) (Ne.symm hj)⟩
  simp only [Pi.div_apply, Function.comp_apply, dotProduct_smul, smul_eq_mul, hgap σ hσ,
    smul_smul]
  rw [show u ⬝ᵥ d / ((∑ i, z σ i)⁻¹ * u ⬝ᵥ d) * (∑ i, z σ i)⁻¹ = 1 by
    field_simp, one_smul]

/-- **The pole of the resolvent**: for an irreducible nonnegative `A` with strictly positive right
and left eigenvectors `v`, `u` at `r`, `(σ − r)·(σI − A)⁻¹ → ⟨u, v⟩⁻¹·v uᵀ` as `σ ↓ r`. -/
theorem IsIrreducible.tendsto_sub_smul_inv_smul_one_sub [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsIrreducible) {r : ℝ} {v u : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (A *ᵥ v) i = r * v i) (hu : ∀ i, 0 < u i)
    (hur : ∀ j, (u ᵥ* A) j = r * u j) :
    Tendsto (fun σ => (σ - r) • (σ • (1 : Matrix n n ℝ) - A)⁻¹) (𝓝[>] r)
      (𝓝 ((u ⬝ᵥ v)⁻¹ • vecMulVec v u)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hd : ∀ k, 0 ≤ (Pi.single j (1 : ℝ) : n → ℝ) k := fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  have hud : 0 < u ⬝ᵥ (Pi.single j (1 : ℝ) : n → ℝ) := by simpa using hu j
  have h := (continuous_apply i).tendsto _ |>.comp
    (hA.tendsto_sub_smul_inv_smul_one_sub_mulVec_of_nonneg hv hvr hu hur hd hud)
  simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, mulVec_single_one] at h
  convert h using 1
  · simp [smul_apply]
  · simp [smul_apply, vecMulVec_apply]
    ring

/-- **The pole of the resolvent at every source**: for an irreducible nonnegative `A` with
strictly positive right and left eigenvectors `v`, `u` at `r` and every `d`,
`(σ − r)·(σI − A)⁻¹ d → (⟨u, d⟩ / ⟨u, v⟩)·v` as `σ ↓ r`. -/
theorem IsIrreducible.tendsto_sub_smul_inv_smul_one_sub_mulVec [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsIrreducible) {r : ℝ} {v u : n → ℝ} (hv : ∀ i, 0 < v i)
    (hvr : ∀ i, (A *ᵥ v) i = r * v i) (hu : ∀ i, 0 < u i)
    (hur : ∀ j, (u ᵥ* A) j = r * u j) (d : n → ℝ) :
    Tendsto (fun σ => (σ - r) • ((σ • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ d)) (𝓝[>] r)
      (𝓝 (((u ⬝ᵥ d) / (u ⬝ᵥ v)) • v)) := by
  have hc : Continuous fun B : Matrix n n ℝ => B *ᵥ d :=
    continuous_id.matrix_mulVec continuous_const
  have h := (hc.tendsto _).comp (hA.tendsto_sub_smul_inv_smul_one_sub hv hvr hu hur)
  simp only [Function.comp_def, smul_mulVec] at h
  convert h using 2
  rw [vecMulVec_mulVec, op_smul_eq_smul, smul_smul, div_eq_inv_mul]

end Matrix
