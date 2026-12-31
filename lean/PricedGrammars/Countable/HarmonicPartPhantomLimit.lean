/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PhantomShare
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.ComputablePackages
import PricedGrammars.Countable.TruncationBracketsGeneral
import PricedGrammars.Countable.UnpaidShareSplitFixedPoint

/-!
# The least fixed point minus the expected charge under a charge floor, productive or not

Under a charge floor, at a share profile `sp`, let `x = Γ̄_sp` be the least fixed point, `P_sp`
the law it prices, `y = Γ̄^γ_{P_sp}` that law's expected charge, `y_n` the partial sums
`Σ_{k<n} M^k d` of `y`, and `Φ^n(bnd)` the iterates of the charged operator from the structural
bound. On every countable skeleton, productive or not, `x − y` is the potential of the phantoms
`Σ_k M^k(dft ⊙ x)` plus the harmonic part `𝔥` of `x`, at every rule; and both `x − y_n` and
`Φ^n(bnd) − y_n` decrease to that sum, lying above it at every `n`. On a productive skeleton the
potential of the phantoms vanishes and these are the two-term statements
`CountableSkeleton.chargedLfp_sub_expectedCharge_eq_harmonicPart` and
`CountableSkeleton.harmonicPart_limit_from_above`.

## Main results

* `CountableSkeleton.expectedCharge_pricingOutput_chargedLfp_ne_top` — under a charge floor at a
  share profile, the expected charge of the law priced at the least fixed point is finite at every
  rule (it is `0` at a rule that is not productive).
* `CountableSkeleton.chargedLfp_sub_expectedCharge_eq_potential_add_harmonicPart` — under a charge
  floor at a share profile, at every rule, `x − y` is the potential of the phantoms plus `𝔥`.
* `CountableSkeleton.potential_add_harmonicPart_limit_from_above` — under a charge floor at a
  share profile, at every rule, `x − y_n` and `Φ^n(bnd) − y_n` are nonincreasing in `n`, lie above
  the potential of the phantoms plus `𝔥`, and tend to it.

## Modeling decisions

* `x` is `CountableSkeleton.chargedLfp`, `P_sp` is `CountableSkeleton.pricingOutput` at `x`, `M`
  and `d` its mean matrix and charge per node, `dft` the phantoms' share at `x`
  (`CountableSkeleton.phantomShare`, the share of the phantoms at a rule), the potential is
  `NonnegKernel.potential` of `M`, and `bnd` is `CountableSkeleton.structuralBound`. Everything is
  read in `[0, ∞]` with truncated subtraction; at a rule that is not productive `x`, `bnd`, the
  iterates from `bnd` and the potential of the phantoms plus `𝔥` are all `∞`, and `y = 0`.
* The identity is
  `CountableSkeleton.chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile`
  (`x = y + Σ_k M^k(dft ⊙ x) + 𝔥`, which needs no floor) read as a difference, `y` being finite
  under the floor; the limits come from the brackets on every countable skeleton,
  `CountableSkeleton.truncation_brackets_of_hasChargeFloor`.

## Scope

* A charge floor and a share profile are assumed throughout; nothing is claimed without them.
* The two-term forms `x − y = 𝔥` hold where the potential of the phantoms vanishes. On the skeleton
  of `PricedGrammars.Witness.CountablePhantomShareWitness` it does not vanish at the productive
  rule, where `x = 2`, `y = 1` and `𝔥 = 0`; those values are proved in that module, not here.
* No rate of convergence is stated.

## Tags

countable skeleton, harmonic part, phantom, potential, expected charge, limit from above,
structural bound, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {sp : ∀ R, G.Production R → ℝ≥0∞}

/-- **The priced law has finite expected charge at every rule** under a charge floor at a share
profile: at a productive rule it is at most the finite least fixed point, and at a rule that is not
productive it is `0`. -/
theorem expectedCharge_pricingOutput_chargedLfp_ne_top (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (R : V) :
    G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R ≠ ⊤ := by
  by_cases hR : G.IsProductive R
  · refine ne_top_of_le_ne_top (chargedLfp_ne_top_of_isProductive γ hsp.1 hR) ?_
    rw [chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile hsp R, add_assoc]
    exact le_self_add
  · rw [(chargedLfp_expectedCharge_harmonicPart_of_not_isProductive hsp.1 hfl
      (fun S => (hsp.2 S).le) hR).2.1]
    exact ENNReal.zero_ne_top

/-- **`x − y` is the potential of the phantoms plus the harmonic part**, on every countable
skeleton: under a charge floor at a share profile `sp`, at every rule, the least fixed point minus
the expected charge of the law it prices is `Σ_k M^k(dft ⊙ x)` plus `𝔥`. -/
theorem chargedLfp_sub_expectedCharge_eq_potential_add_harmonicPart (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (R : V) :
    G.chargedLfp γ sp R - G.expectedCharge γ (G.pricingOutput γ sp (G.chargedLfp γ sp)) R =
      (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S => G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R +
        G.harmonicPart γ sp (G.chargedLfp γ sp) R := by
  rw [chargedLfp_eq_expectedCharge_potential_harmonicPart_of_isShareProfile hsp R, add_assoc,
    ENNReal.add_sub_cancel_left (expectedCharge_pricingOutput_chargedLfp_ne_top hfl hsp R)]

/-- **The limit from above in three terms**, on every countable skeleton: under a charge floor at
a share profile `sp`, with `y_n = Σ_{k<n} M^k d` the partial sums of the priced law's expected
charge, at every rule `x − y_n` and `Φ^n(bnd) − y_n` are nonincreasing in `n`, lie above
`Σ_k M^k(dft ⊙ x) + 𝔥`, and tend to it. -/
theorem potential_add_harmonicPart_limit_from_above (hfl : G.HasChargeFloor γ)
    (hsp : G.IsShareProfile sp) (R : V) :
    Antitone (fun n => G.chargedLfp γ sp R - ∑ k ∈ Finset.range n,
        (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) R) ∧
      Tendsto (fun n => G.chargedLfp γ sp R - ∑ k ∈ Finset.range n,
        (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) R) atTop
        (𝓝 ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S => G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R +
          G.harmonicPart γ sp (G.chargedLfp γ sp) R)) ∧
      Antitone (fun n => (G.chargedPhiAtShares γ sp)^[n] (G.structuralBound γ sp) R -
        ∑ k ∈ Finset.range n, (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) R) ∧
      (∀ n, (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S => G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R +
          G.harmonicPart γ sp (G.chargedLfp γ sp) R ≤
        (G.chargedPhiAtShares γ sp)^[n] (G.structuralBound γ sp) R -
          ∑ k ∈ Finset.range n, (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ k •
            G.chargePerNode γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) R) ∧
      Tendsto (fun n => (G.chargedPhiAtShares γ sp)^[n] (G.structuralBound γ sp) R -
        ∑ k ∈ Finset.range n, (G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp)) ^ k •
          G.chargePerNode γ (G.pricingOutput γ sp (G.chargedLfp γ sp))) R) atTop
        (𝓝 ((G.meanMatrix (G.pricingOutput γ sp (G.chargedLfp γ sp))).potential
          (fun S => G.phantomShare γ sp (G.chargedLfp γ sp) S * G.chargedLfp γ sp S) R +
          G.harmonicPart γ sp (G.chargedLfp γ sp) R)) := by
  set x := G.chargedLfp γ sp
  set f : ℕ → ℝ≥0∞ := fun k => (G.meanMatrix (G.pricingOutput γ sp x) ^ k •
    G.chargePerNode γ (G.pricingOutput γ sp x)) R
  have hy : ∑' k, f k ≠ ⊤ := expectedCharge_pricingOutput_chargedLfp_ne_top hfl hsp R
  have hsum : Tendsto (fun n => ∑ k ∈ Finset.range n, f k) atTop (𝓝 (∑' k, f k)) :=
    ENNReal.tendsto_nat_tsum f
  have hmono : Monotone fun n => ∑ k ∈ Finset.range n, f k :=
    fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hlim : x R - ∑' k, f k = _ :=
    chargedLfp_sub_expectedCharge_eq_potential_add_harmonicPart hfl hsp R
  obtain ⟨-, hanti, hbr, hconv⟩ :=
    truncation_brackets_of_hasChargeFloor hsp.1 hfl fun S => (hsp.2 S).le
  have h1 : Antitone fun n => x R - ∑ k ∈ Finset.range n, f k :=
    fun a b hab => tsub_le_tsub_left (hmono hab) _
  have h2 : Tendsto (fun n => x R - ∑ k ∈ Finset.range n, f k) atTop (𝓝 (x R - ∑' k, f k)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hsum (Or.inr hy)
  rw [hlim] at h2
  refine ⟨h1, h2, fun a b hab => tsub_le_tsub (hanti hab R) (hmono hab), fun n => ?_, ?_⟩
  · exact (h1.le_of_tendsto h2 n).trans (tsub_le_tsub_right ((hbr n).2 R) _)
  · have h := ENNReal.Tendsto.sub (hconv R).2 hsum (Or.inr hy)
    rwa [hlim] at h

end CountableSkeleton

end PricedGrammars

end
