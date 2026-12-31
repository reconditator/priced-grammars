/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Analysis.Calculus.Deriv.Slope
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity

/-!
# The derivative of the Perron root along a curve of irreducible matrices

Let `M x` be real square matrices, irreducible for `x` near `β`, with entries differentiable at `β`
and derivative matrix `D`. The spectral radius `ρ(M x)` is then differentiable at `β`, and its
derivative is `u · D v`, where `u` and `v` are the strictly positive left and right eigenvectors of
`M β` at `ρ(M β)` with `Σ u v = 1`.

The proof uses no simplicity of the eigenvalue and no implicit function. Let `y x` be the Perron
vector of `M x` with coordinate sum one. Pairing `M x *ᵥ y x = ρ(M x) • y x` with `u` gives
`(ρ(M x) − ρ(M β)) (u · y x) = u · (M x − M β) y x`. As `x → β` the vectors `y x` converge to
`v / Σ v`, by the direction lemma for supersolutions, so the difference quotient of the radius
converges.

## Main results

* `Matrix.hasDerivAt_realRadius` — the derivative of the spectral radius along the curve.

## Modeling decisions

* **The radius** is `Matrix.realRadius`, the spectral radius of the complexified matrix as a real
  number.
* **The eigenvectors are given.** The theorem takes `u` and `v` with their eigen-equations and the
  normalisation `Σ u v = 1`; `Matrix.exists_perron_pair` supplies them at every irreducible matrix.
* **Irreducibility** is Mathlib's `Matrix.IsIrreducible`: nonnegative entries and a strongly
  connected graph of positive entries. It is asked on a neighbourhood of `β` only.

## Scope

The derivative at one point of a curve in one real variable. Nothing is stated about higher
derivatives, about the derivative of the eigenvectors, or about reducible matrices.

## Tags

nonnegative matrix, irreducible matrix, spectral radius, Perron root, derivative, eigenvector
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **The derivative of the Perron root along a curve of irreducible matrices.** The matrices `M x`
are irreducible for `x` near `β` and their entries have derivatives `D i j` at `β`; `u` and `v` are
strictly positive left and right eigenvectors of `M β` at its spectral radius, with `Σ u v = 1`.
The spectral radius of `M x` then has derivative `u · D v` at `β`. -/
theorem hasDerivAt_realRadius {M : ℝ → Matrix V V ℝ} {D : Matrix V V ℝ} {β : ℝ}
    (hirr : ∀ᶠ x in 𝓝 β, (M x).IsIrreducible)
    (hM : ∀ i j, HasDerivAt (fun x => M x i j) (D i j) β)
    {u v : V → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hul : u ᵥ* M β = (M β).realRadius • u) (hvr : M β *ᵥ v = (M β).realRadius • v)
    (huv : ∑ i, u i * v i = 1) :
    HasDerivAt (fun x => (M x).realRadius) (u ⬝ᵥ (D *ᵥ v)) β := by
  have hMcont : Tendsto M (𝓝 β) (𝓝 (M β)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hM i j).continuousAt.tendsto
  have hρcont : Tendsto (fun x => (M x).realRadius) (𝓝 β) (𝓝 (M β).realRadius) :=
    (continuous_toReal_spectralRadius_real.tendsto (M β)).comp hMcont
  have hsv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  -- the Perron vectors near `β`, of coordinate sum one
  obtain ⟨y, hypos, hyr, hylim⟩ : ∃ y : ℝ → V → ℝ, (∀ x i, 0 < y x i) ∧
      (∀ᶠ x in 𝓝 β, M x *ᵥ y x = (M x).realRadius • y x) ∧
      Tendsto y (𝓝 β) (𝓝 ((∑ i, v i)⁻¹ • v)) := by
    have hperron : ∀ x, ∃ z : V → ℝ, (∀ i, 0 < z i) ∧
        ((M x).IsIrreducible → M x *ᵥ z = (M x).realRadius • z) := by
      intro x
      by_cases hx : (M x).IsIrreducible
      · obtain ⟨z, r, hz, hr, h1, h2⟩ := exists_perron hx
        have : (M x).realRadius = r := by
          rw [realRadius, h2, ENNReal.toReal_ofReal hr.le]
        exact ⟨z, hz, fun _ => by rw [this]; exact funext h1⟩
      · exact ⟨fun _ => 1, fun _ => one_pos, fun h => absurd h hx⟩
    choose Y hY hYr using hperron
    refine ⟨fun x => (∑ i, Y x i)⁻¹ • Y x, fun x i => ?_, ?_, ?_⟩
    · exact mul_pos (inv_pos.2 (Finset.sum_pos (fun i _ => hY x i) Finset.univ_nonempty)) (hY x i)
    · filter_upwards [hirr] with x hx
      rw [mulVec_smul, hYr x hx, smul_comm]
    · exact IsIrreducible.tendsto_inv_sum_smul_of_mulVec_le hirr.self_of_nhds hv
        (fun i => congrFun hvr i) hMcont hρcont (Eventually.of_forall fun x i => (hY x i).le)
        (Eventually.of_forall fun x h => by
          obtain ⟨s⟩ := ‹Nonempty V›
          have := hY x s
          rw [h] at this
          exact lt_irrefl _ this)
        (hirr.mono fun x hx i => (congrFun (hYr x hx) i).le)
  have huy : ∀ x, 0 < u ⬝ᵥ y x := fun x =>
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hypos x i)) Finset.univ_nonempty
  have huy0 : u ⬝ᵥ ((∑ i, v i)⁻¹ • v) = (∑ i, v i)⁻¹ := by
    rw [dotProduct_smul]
    change (∑ i, v i)⁻¹ * ∑ i, u i * v i = _
    rw [huv, mul_one]
  -- the difference quotient
  have hslope : ∀ᶠ x in 𝓝 β, (u ⬝ᵥ (((x - β)⁻¹ • (M x - M β)) *ᵥ y x)) / (u ⬝ᵥ y x) =
      slope (fun x => (M x).realRadius) β x := by
    filter_upwards [hyr] with x hx
    have hkey : ((M x).realRadius - (M β).realRadius) * (u ⬝ᵥ y x) =
        u ⬝ᵥ ((M x - M β) *ᵥ y x) := by
      rw [sub_mulVec, dotProduct_sub, hx, dotProduct_mulVec u (M β), hul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, sub_mul]
    rw [div_eq_iff (huy x).ne', smul_mulVec, dotProduct_smul, ← hkey, slope_def_field,
      smul_eq_mul]
    ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hyl : ∀ i, Tendsto (fun x => y x i) (𝓝[≠] β) (𝓝 (((∑ i, v i)⁻¹ • v) i)) := fun i =>
    ((tendsto_pi_nhds.1 hylim) i).mono_left nhdsWithin_le_nhds
  have hS : ∀ i j, Tendsto (fun x => ((x - β)⁻¹ • (M x - M β)) i j) (𝓝[≠] β) (𝓝 (D i j)) :=
    fun i j => (hasDerivAt_iff_tendsto_slope.1 (hM i j)).congr fun x => by
      simp [slope_def_field, div_eq_inv_mul]
  have hnum : Tendsto (fun x => u ⬝ᵥ (((x - β)⁻¹ • (M x - M β)) *ᵥ y x)) (𝓝[≠] β)
      (𝓝 (u ⬝ᵥ (D *ᵥ ((∑ i, v i)⁻¹ • v)))) :=
    tendsto_finsetSum _ fun i _ => Tendsto.const_mul (u i)
      (tendsto_finsetSum _ fun j _ => (hS i j).mul (hyl j))
  have hden : Tendsto (fun x => u ⬝ᵥ y x) (𝓝[≠] β) (𝓝 (u ⬝ᵥ ((∑ i, v i)⁻¹ • v))) :=
    tendsto_finsetSum _ fun i _ => Tendsto.const_mul (u i) (hyl i)
  have h := hnum.div hden (by rw [huy0]; exact (inv_pos.2 hsv).ne')
  have hlim : u ⬝ᵥ (D *ᵥ ((∑ i, v i)⁻¹ • v)) / u ⬝ᵥ ((∑ i, v i)⁻¹ • v) = u ⬝ᵥ (D *ᵥ v) := by
    rw [huy0, mulVec_smul, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ (inv_pos.2 hsv).ne']
  rw [hlim] at h
  exact h.congr' (hslope.filter_mono nhdsWithin_le_nhds)

end Matrix
