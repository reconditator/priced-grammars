/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TangentCalculus
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.TangentPotential

/-!
# The greatest fixed point of the pass/stop chain is a potential of its tangent linearisation

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the equal shares, the passing production charged
`c^{−n}` (the witness of `PricedGrammars.Witness.CountableSolvedChargeContinuumWitness` with one
reference in the pass production), the greatest fixed point `x^⊤` is, like the least, the potential
of its tangent linearisation: `x^⊤ = Σ_k D^k Φ^lin_{x^⊤}(0)` with `D^n x^⊤ → 0`, `D` the tangent map
at `x^⊤`. The tangent map halves `x(n)²` along the chain while `x^⊤ ≥ 1`, so `(D^n x^⊤)(R_0) ≤
2^{−n}·x^⊤(R_0)²`. Being a potential of the tangent map therefore does not single out the least
fixed point.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_tangentMap_pow_smul_gfp` — at every
  `c > 0`, `(D^n x^⊤)(R) → 0` at every rule.
* `CountableSkeleton.SolvedChargeContinuumWitness.gfp_eq_potential_tangentMap` — at every `c > 0`,
  `x^⊤` is the potential of its tangent linearisation; at `c > 2` it differs from the least fixed
  point (`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`), which is one too
  (`CountableSkeleton.chargedLfp_eq_potential_solverJacobian`).

## Modeling decisions

* The tangent map and constant are those of `PricedGrammars.Countable.TangentCalculus` read at
  the greatest fixed point (`CountableSkeleton.IsSolvedCharge.eq_potential_tangentMap_iff`).

## Scope

This module is a witness: one hand-built chain grammar family with infinitely many rules; nothing
here is a result about every admissible grammar. Only one reference in the pass production is
treated.

## Tags

witness, countable skeleton, chain grammar, tangent linearisation, greatest fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- One step of the tangent map at `x` halves `x(n)²`: `D(n, n+1)·x(n+1)² ≤ x(n)²/2`. Here the
grammar is the pass/stop chain with one reference in the pass production, the charge is
`passCharge c` and the shares are equal. -/
theorem tangentStep_mul_sq_le (x : ℕ → ℝ≥0∞) (n : ℕ) :
    chainMean (fun _ b => 1 * b.toNat)
        (fun R p => (passChain 1).pricingOutput (passCharge c) halfShares x R p *
          (x R / (passChain 1).prodCharge (passCharge c) x p)) n * x (n + 1) ^ 2 ≤
      2⁻¹ * x n ^ 2 := by
  set D : ℝ≥0∞ := ((c⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) + x (n + 1)
  have hle : x (n + 1) * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  have key : chainMean (fun _ b => 1 * b.toNat)
      (fun R p => (passChain 1).pricingOutput (passCharge c) halfShares x R p *
        (x R / (passChain 1).prodCharge (passCharge c) x p)) n = 2⁻¹ * x n / D * (x n / D) := by
    rw [chainMean, tsum_bool, chain_pricingOutput_apply, chain_pricingOutput_apply,
      chain_prodCharge, chain_prodCharge]
    simp [halfShares, passCharge, D]
  rw [key]
  calc 2⁻¹ * x n / D * (x n / D) * x (n + 1) ^ 2 = 2⁻¹ * x n ^ 2 * (x (n + 1) * D⁻¹) ^ 2 := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ 2⁻¹ * x n ^ 2 * 1 := by gcongr; exact pow_le_one₀ zero_le hle
    _ = 2⁻¹ * x n ^ 2 := mul_one _

/-- **The tangent map dissipates the greatest fixed point**: at every `c > 0`, `(D^n x^⊤)(R) → 0` at
every rule, `D` the tangent map at `x^⊤`. Here the grammar is the pass/stop chain with one reference
in the pass production, the charge is `passCharge c` and the shares are equal. -/
theorem tendsto_tangentMap_pow_smul_gfp (hc : c ≠ 0) (R : ℕ) :
    Tendsto (fun n => ((passChain 1).tangentMap (passCharge c) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp ^ n •
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) R) atTop (𝓝 0) := by
  have hg := isSolvedCharge_greatest (bs := 1) hc
  set x := ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp with hxdef
  have hge : ∀ n, 1 ≤ x n := fun n => by
    have h := le_gfp hc one_ne_zero n
    norm_num at h
    exact h
  rw [tangentMap_eq_meanMatrix_of_fixed hg.fixed]
  set Q : ∀ R, (passChain 1).Production R → ℝ≥0∞ := fun R p =>
    (passChain 1).pricingOutput (passCharge c) halfShares x R p *
      (x R / (passChain 1).prodCharge (passCharge c) x p)
  have htel : ∀ j, (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat) Q (R + i)) *
      x (R + j) ^ 2 ≤ 2⁻¹ ^ j * x R ^ 2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, mul_assoc, ← add_assoc]
      calc (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat) Q (R + i)) *
            (chainMean (fun _ b => 1 * b.toNat) Q (R + j) * x (R + j + 1) ^ 2)
          ≤ (∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat) Q (R + i)) *
            (2⁻¹ * x (R + j) ^ 2) := mul_le_mul' le_rfl (tangentStep_mul_sq_le x (R + j))
        _ = 2⁻¹ * ((∏ i ∈ range j, chainMean (fun _ b => 1 * b.toNat) Q (R + i)) *
            x (R + j) ^ 2) := by ring
        _ ≤ 2⁻¹ * (2⁻¹ ^ j * x R ^ 2) := by gcongr
        _ = 2⁻¹ ^ (j + 1) * x R ^ 2 := by ring
  have hlim := tendsto_two_inv_pow_mul (a := x R ^ 2) (ENNReal.pow_ne_top (hg.ne_top R))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun j => ?_
  rw [chain_meanMatrix_pow_smul_apply]
  refine le_trans ?_ (htel j)
  refine mul_le_mul' le_rfl ?_
  calc x (R + j) = x (R + j) * 1 := (mul_one _).symm
    _ ≤ x (R + j) * x (R + j) := mul_le_mul' le_rfl (hge _)
    _ = x (R + j) ^ 2 := (sq _).symm

/-- **The greatest fixed point is a potential of its tangent linearisation**: at every `c > 0`,
`x^⊤ = Σ_k D^k Φ^lin_{x^⊤}(0)` and `(D^n x^⊤)(R) → 0` at every rule, `D` the tangent map at `x^⊤`.
Here the grammar is the pass/stop chain with one reference in the pass production, the charge is
`passCharge c` and the shares are equal. -/
theorem gfp_eq_potential_tangentMap (hc : c ≠ 0) :
    ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp =
        ((passChain 1).tangentMap (passCharge c) halfShares
          ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp).potential
          ((passChain 1).tangentConst (passCharge c) halfShares
            ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) ∧
      ∀ R, Tendsto (fun n => ((passChain 1).tangentMap (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp ^ n •
          ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) R) atTop (𝓝 0) :=
  ⟨((isSolvedCharge_greatest (bs := 1) hc).eq_potential_tangentMap_iff
      isShareProfile_halfShares.1).mpr (tendsto_tangentMap_pow_smul_gfp hc),
    tendsto_tangentMap_pow_smul_gfp hc⟩

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
