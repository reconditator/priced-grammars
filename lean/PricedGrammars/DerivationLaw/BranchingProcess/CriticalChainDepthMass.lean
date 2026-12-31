/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.KolmogorovSurvival
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailChainGeneral

/-!
# The mass of the deep derivations on a chain of two critical rules

At a proper law on a skeleton, let a critical rule `A` reference only `A` and `C`, with
`M_Q(A, C) > 0`, let a critical rule `C` reference only itself, and let both second-derivative
constants be positive: the mass of the derivations from `A` with a node at depth `n` is of order
`n ^ (-1/2)`. The survival vector `𝟙 − 𝔉_Q^n(0)` is read as that mass at any rule where the iterates
of the generating map from zero tend to one; no other rule has to finish.

## Main results

* `Skeleton.toReal_tsum_lt_height_rowsLaw_of_tendsto_one` — at a proper law, at a rule `R` with
  `𝔉_Q^n(0)_R → 1`, the mass of the derivations from `R` of height above `n` is
  `1 − 𝔉_Q^n(0)_R` at every `n`.
* `Skeleton.chain_two_critical_depthMass` — at a proper law with two distinct rules `A`, `C`, the
  productions of positive probability of `C` referencing only `C` and those of `A` only `A` and `C`,
  with `M_Q(A, A) = M_Q(C, C) = 1`, `M_Q(A, C) > 0` and both second-derivative constants
  positive: `√n` times the mass of the derivations from `A` of height above `n` tends to
  `√(β / (B_A B_C))`, and `n` times that mass tends to infinity.

## Modeling decisions

* The mass is the sum of `DerivationLaw.derivMass (G.rowsLaw Q hQ)` over the finite derivations `τ`
  from the rule with `n < DerivationLaw.height τ`, read in `ℝ`.
* The rules, the matrix `M_Q` and the constants `B_A`, `B_C` are read on the offspring system
  `G.offspringSystem Q hQ.1`, as in `DepthTail.chain_general`.

## Scope

A chain of two critical classes of one rule each. Longer chains and classes of more rules are not
treated here.

## Tags

critical, chain, depth tail, derivation height, mass
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The depth tail at a rule that finishes.** At a proper law, at a rule `R` where the iterates of
the generating map `𝔉_Q` from zero tend to one, the mass of the derivations from `R` with a node at
depth `n` is `1 − 𝔉_Q^n(0)_R`. Nothing is asked of the other rules. -/
theorem toReal_tsum_lt_height_rowsLaw_of_tendsto_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : Tendsto (fun n : ℕ => (G.offspringSystem Q hQ.1).evalReal^[n] 0 R) atTop (𝓝 1)) (n : ℕ) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0 R := by
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have h : ∀ n, (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) + ENNReal.ofReal (F.evalReal^[n] 0 R) =
        DerivationLaw.mass (G.rowsLaw Q hQ) R := fun n => by
    rw [← truncMass_rowsLaw_eq_ofReal hQ, DerivationLaw.truncMass_eq_massAt]
    exact DerivationLaw.tsum_lt_height_add_massAt _ n R
  have hmass : DerivationLaw.mass (G.rowsLaw Q hQ) R = 1 := by
    refine le_antisymm (DerivationLaw.mass_le_one _ R) ?_
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp hR
    rw [ENNReal.ofReal_one] at h1
    exact le_of_tendsto h1 (Eventually.of_forall fun n => (h n) ▸ le_add_self)
  have hn := h n
  rw [hmass] at hn
  have h1 : F.evalReal^[n] 0 R ≤ 1 := F.iterate_evalReal_le_one hF n R
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hn, ENNReal.toReal_sub_of_le
    (ENNReal.ofReal_le_one.2 h1) ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (F.iterate_evalReal_nonneg n R)]

/-- **The depth tail on a chain of two critical rules, as a mass of derivations.** At a proper law
with two distinct rules `A`, `C`, where the productions of positive probability of `C` reference
only `C` and those of `A` only `A` and `C`, `M_Q(A, A) = M_Q(C, C) = 1`, `β = M_Q(A, C) > 0` and
`B_A`, `B_C` (half the second derivatives at one) are positive: `√n` times the mass of the
derivations from `A` with a node at depth `n` tends to `√(β / (B_A B_C))`, and `n` times that mass
tends to infinity. -/
theorem chain_two_critical_depthMass [DecidableEq V] {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {A C : V} (hAC : A ≠ C)
    (hA : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff A k → ∀ S, S ≠ A → S ≠ C →
      (G.offspringSystem Q hQ.1).exponent A k S = 0)
    (hC : ∀ k, 0 < (G.offspringSystem Q hQ.1).coeff C k → ∀ S, S ≠ C →
      (G.offspringSystem Q hQ.1).exponent C k S = 0)
    (hAA : (G.offspringSystem Q hQ.1).meanMatrix A A = 1)
    (hCC : (G.offspringSystem Q hQ.1).meanMatrix C C = 1)
    (hBA : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2)
    (hBC : 0 < (G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2)
    (hβ : 0 < (G.offspringSystem Q hQ.1).meanMatrix A C) :
    Tendsto (fun n : ℕ => Real.sqrt n * (∑' τ : G.Derivation A,
        if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
          else 0).toReal) atTop
      (𝓝 (Real.sqrt ((G.offspringSystem Q hQ.1).meanMatrix A C /
        (((G.offspringSystem Q hQ.1).hessianOne (Pi.single A 1) A / 2) *
          ((G.offspringSystem Q hQ.1).hessianOne (Pi.single C 1) C / 2))))) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : G.Derivation A,
        if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
          else 0).toReal) atTop atTop := by
  obtain ⟨h1, h2⟩ := DepthTail.chain_general _ (isProbabilistic_offspringSystem hQ) hAC hA hC
    hAA hCC hBA hBC hβ
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h0 := hinv.mul h1
  rw [zero_mul] at h0
  have hone : Tendsto (fun n : ℕ => (G.offspringSystem Q hQ.1).evalReal^[n] 0 A) atTop (𝓝 1) := by
    have h3 := h0.const_sub 1
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    rw [inv_mul_cancel_left₀ hs, sub_sub_cancel]
  simp only [toReal_tsum_lt_height_rowsLaw_of_tendsto_one hQ hone]
  exact ⟨h1, h2⟩

end PricedGrammars.Skeleton
