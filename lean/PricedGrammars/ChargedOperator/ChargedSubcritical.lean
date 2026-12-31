/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.ChargedOperator.ChargedWellPosed
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Subcriticality without the gap: the reachability certificate

The affine-Neumann certificate proves `ρ(M) < 1` from the affine identity
`Γ̄ = d + M·Γ̄` together with a **gap** on the source vector: every coordinate
of `d` is `0` or `≥ 1`, and `Γ̄` vanishes wherever `d` does. The gap is what
turns `Γ̄` into a multiple of `d` and lets the Neumann remainder be squeezed.
It is free under the hardwired traversal charge, where every rule pays at
least one unit per step — and it fails, for instance, once a nonnegative function `γ` in place
of the charge is allowed to vanish at a rule whose fixed-point value does not.

This file replaces the gap by **reachability of the charged support**:

> for every coordinate `i` there is a `k` with `(M^k·d)(i) > 0`.

The gap implies this hypothesis at `k = 0` on the coordinates where `Γ̄` does
not vanish, and it is what `γ` supplies when it is positive on the leaves: a rule
reaches a charged production along the dependency edges.

## Main results

### The mechanism

The certificate manufactures an explicit contraction
(`exists_contraction_of_affine_reach`). Where `d` itself is too thin to
dominate `Γ̄`, its **`N`-step accumulation** is not: reachability gives a
uniform floor `Σ_{k<N} M^k·d ≥ ε·1`, and the telescoped identity
`Γ̄ − M^N·Γ̄ = Σ_{k<N} M^k·d` turns that floor into a strict decrease of the
vector `v = Σ_{k<N} M^k·Γ̄`,

    `M·v = v − (Γ̄ − M^N·Γ̄) ≤ v − ε·1 ≤ (1 − ε/B)·v`,

with `B` any ceiling for `v`. So `v` is a strictly positive Collatz–Wielandt
certificate with an explicit ratio, and the spectral bound
(`spectralRadius_lt_one_of_affine_reach`) follows from it. No Perron
eigenvector, no irreducibility, and no gap is assumed; the hypotheses are an
entrywise-nonnegative `M`, a strictly positive `Γ̄`, the affine identity, a
nonempty index type and the uniform floor (`exists_reach_uniform` turns a
pointwise reachability hypothesis with `d ≥ 0` into that floor).

### The skeleton instance

On a productive skeleton with a nonempty rule type, for a nonnegative `γ` with
no free derivation (`NoFreeDerivation`) and any strictly positive state `x`, the
equal-share charged assignment at `x` is certified subcritical
(`chargedSpectralRadius_lt_one`); `x` need not be a fixed point.
Reachability comes from the no-free-derivation condition by way of
`IsProductive.reachesCharged` and `exists_pow_mulVec_chargePerNode_pos`; the
charged coordinates of `d_γ` are the rules with a charged production
(`chargePerNode_pos_of_charge_pos`).

## Modeling decisions

* **Two layers.** The abstract certificate is about an arbitrary real matrix `M`
  and source `d` over a finite nonempty index type; the skeleton instance takes
  `M = meanMatrix P` and `d = chargePerNode γ P` at the equal-share charged
  assignment `P = chargedP γ x`.
* **Well-posedness is `NoFreeDerivation`**: no rule admits a charge-free complete
  derivation. It allows `γ` to be zero on some productions; a strictly positive
  charge on a skeleton satisfies it.
* **Spectral radius** is that of the real matrix mapped into `ℂ`, valued in
  `ℝ≥0∞`.

## Scope

* The skeleton theorems export the qualitative bound `ρ < 1`; the explicit ratio
  `1 − ε/B` of `exists_contraction_of_affine_reach` depends on a horizon `N` and a
  floor `ε` obtained by `exists_reach_uniform` without an explicit value, so no
  numerical margin is stated.
* The skeleton instance is at equal shares only, and needs a nonnegative `γ`, a
  productive skeleton and a strictly positive state; it is not claimed for a state
  with a zero coordinate. The form at a share vector is
  `Skeleton.isSubcriticalLaw_pricingOutput_of_noFreeDerivation`.
* Reachability is supplied by `NoFreeDerivation` on a productive skeleton; the
  file does not show the reachability hypothesis to be necessary for `ρ < 1`.

## Tags

skeleton, charge, spectral radius, subcriticality, Neumann series,
reachability
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

/-! ### The abstract certificate -/

section Abstract

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : Matrix V V ℝ} {d y : V → ℝ}

/-- **A uniform reachability floor from a pointwise one.** If `M` and `d` are entrywise nonnegative
and at every coordinate some power of `M` applied to `d` is positive there, a single horizon `N` and
a single floor `ε > 0` serve all coordinates at once. -/
lemma exists_reach_uniform [Nonempty V] (hM : ∀ i j, 0 ≤ M i j)
    (hd : ∀ i, 0 ≤ d i) (hreach : ∀ i, ∃ k, 0 < ((M ^ k) *ᵥ d) i) :
    ∃ (N : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ i, ε ≤ ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ d) i := by
  classical
  choose k hk using hreach
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max k
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => ((M ^ k i) *ᵥ d) i
  refine ⟨k i₁ + 1, ((M ^ k i₀) *ᵥ d) i₀, hk i₀, fun i => ?_⟩
  have hmem : k i ∈ Finset.range (k i₁ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hi₁ i))
  have hterm : ((M ^ k i) *ᵥ d) i
      ≤ ∑ m ∈ Finset.range (k i₁ + 1), ((M ^ m) *ᵥ d) i :=
    Finset.single_le_sum
      (f := fun m => ((M ^ m) *ᵥ d) i)
      (fun m _ => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hM m) hd i) hmem
  exact le_trans (hi₀ i) hterm

/-- **The reachability certificate as an explicit contraction.** Under the affine identity with a
strictly positive `y` and a uniform reachability floor, the `N`-step accumulation
`v = Σ_{k<N} M^k·y` is a strictly positive vector above `y` that `M` contracts by an explicit ratio
below one. Here `M` is entrywise nonnegative. -/
theorem exists_contraction_of_affine_reach [Nonempty V] (hM : ∀ i j, 0 ≤ M i j)
    (hy : ∀ i, 0 < y i) (hMW : y = d + M *ᵥ y)
    {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hreach : ∀ i, ε ≤ ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ d) i) :
    ∃ (v : V → ℝ) (θ : ℝ), (∀ i, 0 < v i) ∧ (∀ i, y i ≤ v i) ∧
      0 ≤ θ ∧ θ < 1 ∧ ∀ i, (M *ᵥ v) i ≤ θ * v i := by
  classical
  obtain ⟨i₀⟩ : Nonempty V := inferInstance
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hy i).le
  set v : V → ℝ := fun i => ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ y) i with hv
  have hterm_nonneg : ∀ (k : ℕ) (i : V), 0 ≤ ((M ^ k) *ᵥ y) i :=
    fun k i => Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hM k) hy0 i
  have hN : 0 < N := by
    by_contra hcon
    push Not at hcon
    have hN0 : N = 0 := Nat.le_zero.mp hcon
    have := hreach i₀
    rw [hN0] at this
    simp at this
    linarith
  have hyv : ∀ i, y i ≤ v i := by
    intro i
    have h0 : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
    have := Finset.single_le_sum
      (f := fun k => ((M ^ k) *ᵥ y) i) (fun k _ => hterm_nonneg k i) h0
    simpa using this
  have hvpos : ∀ i, 0 < v i := fun i => lt_of_lt_of_le (hy i) (hyv i)
  set B : ℝ := ∑ j, v j with hB
  have hvB : ∀ i, v i ≤ B :=
    fun i => Finset.single_le_sum (fun j _ => (hvpos j).le) (Finset.mem_univ i)
  have hB0 : 0 < B := lt_of_lt_of_le (hvpos i₀) (hvB i₀)
  -- the telescoped step identity
  have hstep : ∀ i, (M *ᵥ v) i = v i + ((M ^ N) *ᵥ y) i - y i := by
    intro i
    have h1 := sum_range_pow_mulVec_succ M y N i
    have h2 : ∑ k ∈ Finset.range (N + 1), ((M ^ k) *ᵥ y) i
        = v i + ((M ^ N) *ᵥ y) i := Finset.sum_range_succ _ _
    have h3 : ∑ j, M i j * v j = (M *ᵥ v) i := (Matrix.mulVec_apply_eq_sum _ _ _).symm
    rw [h2] at h1
    rw [hv] at h3 ⊢
    linarith [h1, h3]
  -- the accumulated source is the telescoped decrease
  have hadm : ∀ i, y i - ((M ^ N) *ᵥ y) i
      = ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ d) i := by
    intro i
    have h := Matrix.eq_sum_range_add_pow_mulVec hMW N i
    linarith
  refine ⟨v, 1 - ε / B, hvpos, hyv, ?_, ?_, fun i => ?_⟩
  · have hεB : ε ≤ B := by
      have h1 : ε ≤ ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ d) i₀ := hreach i₀
      rw [← hadm i₀] at h1
      have h2 : 0 ≤ ((M ^ N) *ᵥ y) i₀ := hterm_nonneg N i₀
      have h3 : y i₀ ≤ v i₀ := hyv i₀
      have h4 : v i₀ ≤ B := hvB i₀
      linarith
    have : ε / B ≤ 1 := (div_le_one hB0).mpr hεB
    linarith
  · have : 0 < ε / B := div_pos hε hB0
    linarith
  · have hdec : (M *ᵥ v) i ≤ v i - ε := by
      rw [hstep i]
      have := hreach i
      rw [← hadm i] at this
      linarith
    have hfrac : ε * v i / B ≤ ε := by
      rw [div_le_iff₀ hB0]
      exact mul_le_mul_of_nonneg_left (hvB i) hε.le
    have hexp : (1 - ε / B) * v i = v i - ε * v i / B := by field_simp
    rw [hexp]
    linarith

/-- **Subcriticality from reachability.** An entrywise-nonnegative matrix
admitting the affine identity with a strictly positive `y` and a uniform
reachability floor on its source vector is subcritical: `ρ(M) < 1`. The gap
hypothesis of the affine certificate is not used. -/
theorem spectralRadius_lt_one_of_affine_reach [Nonempty V]
    (hM : ∀ i j, 0 ≤ M i j) (hy : ∀ i, 0 < y i)
    (hMW : y = d + M *ᵥ y) {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hreach : ∀ i, ε ≤ ∑ k ∈ Finset.range N, ((M ^ k) *ᵥ d) i) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 := by
  obtain ⟨v, θ, hvpos, _hWv, hθ0, hθ1, hcontract⟩ :=
    exists_contraction_of_affine_reach hM hy hMW hε hreach
  refine lt_of_le_of_lt
    (Matrix.spectralRadius_le_of_mulVec_le hM hvpos hθ0 hcontract) ?_
  exact ENNReal.ofReal_lt_one.mpr hθ1

end Abstract

/-! ### The skeleton instance -/

section Instance

variable {V : Type*} [Fintype V] {G : Skeleton V}
variable {γ : ∀ R, G.Production R → ℝ} {v : V → ℝ}

/-- The charge per node is nonnegative for a nonnegative assignment
and a nonnegative function in place of the charge. -/
lemma chargePerNode_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    {P : ∀ R, G.Production R → ℝ} (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (R : V) :
    0 ≤ G.chargePerNode γ P R :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hP R p) (hγ R p)

/-- **The charged coordinates.** A rule with a charged production pays a strictly positive charge
per node under a strictly positive assignment. Here `γ` is nonnegative. -/
lemma chargePerNode_pos_of_charge_pos (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    {P : ∀ R, G.Production R → ℝ} (hP : ∀ R (p : G.Production R), 0 < P R p) {R : V}
    {p : G.Production R} (hp : 0 < γ R p) : 0 < G.chargePerNode γ P R :=
  Finset.sum_pos' (fun q _ => mul_nonneg (hP R q).le (hγ R q))
    ⟨p, Finset.mem_univ p, mul_pos (hP R p) hp⟩

variable [DecidableEq V]

/-- **Reachability of the charged support, at the skeleton.** A rule that reaches a charged
production along the dependency edges has a positive coordinate in some generation of the census of
the charge per node. Here `γ` is nonnegative and the assignment `P` is strictly positive. -/
theorem exists_pow_mulVec_chargePerNode_pos
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {P : ∀ R, G.Production R → ℝ}
    (hP : ∀ R (p : G.Production R), 0 < P R p) {R : V} (h : G.ReachesCharged γ R) :
    ∃ k, 0 < ((G.meanMatrix P ^ k) *ᵥ G.chargePerNode γ P) R := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix P i j :=
    G.meanMatrix_nonneg fun S q => (hP S q).le
  have hdnn : ∀ i, 0 ≤ G.chargePerNode γ P i :=
    chargePerNode_nonneg hγ fun S q => (hP S q).le
  induction h with
  | here R' p hp =>
      refine ⟨0, ?_⟩
      rw [pow_zero, Matrix.one_mulVec]
      exact chargePerNode_pos_of_charge_pos hγ hP hp
  | step R' p S' hS _hreach ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      have hMpos : 0 < G.meanMatrix P R' S' :=
        meanMatrix_pos_of_pos_of_mult_ne_zero (fun q => (hP R' q).le) (hP R' p) hS
      have hexp : ((G.meanMatrix P ^ (k + 1)) *ᵥ G.chargePerNode γ P) R'
          = ∑ j, G.meanMatrix P R' j
              * ((G.meanMatrix P ^ k) *ᵥ G.chargePerNode γ P) j :=
        Matrix.pow_succ_mulVec_apply_eq_sum _ _ k R'
      rw [hexp]
      refine Finset.sum_pos' (fun j _ => mul_nonneg (hMnn R' j)
        (Matrix.mulVec_nonneg (Matrix.pow_apply_nonneg hMnn k) hdnn j))
        ⟨S', Finset.mem_univ S', mul_pos hMpos hk⟩

/-- **The charge-general subcriticality theorem.** On a productive skeleton, at a strictly positive
state (a fixed point is not needed) of a nonnegative function in place of the charge with no free
derivation, the charged assignment is certified subcritical. Reachability of the charged
productions, which the no-free-derivation condition gives, takes the place of a lower bound on the
charge. -/
theorem chargedSpectralRadius_lt_one [Nonempty V]
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hG : G.Productive) (hv : ∀ S, 0 < v S) :
    spectralRadius ℂ
        ((G.meanMatrix (fun _R p => G.chargedP γ v p)).map Complex.ofReal)
      < 1 := by
  classical
  have hpay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ v p :=
    fun R p => NoFreeDerivation.prodCharge_pos hγ hnfd hv p
  have hP : ∀ (R : V) (p : G.Production R), 0 < G.chargedP γ v p :=
    fun R p => chargedP_pos hv hpay p
  have hMW := eq_chargePerNode_add_mulVec (γ := γ) (Γ := v) hpay
  obtain ⟨N, ε, hε, hreach⟩ :=
    exists_reach_uniform (G.meanMatrix_nonneg fun S q => (hP S q).le)
      (chargePerNode_nonneg hγ fun S q => (hP S q).le)
      (fun R => exists_pow_mulVec_chargePerNode_pos hγ hP
        (IsProductive.reachesCharged hγ hnfd (hG R)))
  exact spectralRadius_lt_one_of_affine_reach
    (G.meanMatrix_nonneg fun S q => (hP S q).le) hv hMW hε hreach

end Instance

end Skeleton

end PricedGrammars
