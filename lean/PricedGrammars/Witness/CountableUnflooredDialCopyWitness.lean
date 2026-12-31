/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import PricedGrammars.Countable.DialDepthUnrolled

/-!
# Without a floor, the depth-unrolled copy's least fixed point lies below the law's charge

The pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at the equal shares, with `γ(a) = 1` and the passing
production of `R_n` charged `4^{−n}` (no charge floor;
`PricedGrammars.CountableSkeleton.SolvedChargeContinuumWitness`, one reference in the pass
production, `c = 4`). Let `Q` be the law priced
at the greatest fixed point `x^⊤`; its read-off at share scale one is the equal shares. On the
uncapped depth-unrolled copy at share scale one, read at those shares at every depth, the least
fixed point at `(R_0, 0)` is the least fixed point `Γ̄(R_0) ∈ (1.2419, 1.2420)` of the chain, while
the expected charge of `Q` on the copy at `(R_0, 0)` is `Γ̄^γ_Q(R_0) = x^⊤(R_0) ∈ (1.3598, 1.3600)`:
without a floor the copy's least fixed point lies strictly below the law's expected charge.

## Main definitions

* `gfpLaw` — the law priced at the greatest fixed point `x^⊤`.

## Main results

* `shareScaleReadOff_one_pricedLaw_gfp` — the read-off of `Q` at share scale one is the equal
  shares.
* `chargedLfp_depthUnrolled_zero` — the copy's least fixed point at `(R_0, 0)` is
  `Γ̄(R_0)`.
* `expectedCharge_depthUnrolled_zero` — the expected charge of `Q` on the copy at `(R_0, 0)`
  is `x^⊤(R_0)`.
* `chargedLfp_depthUnrolled_lt_expectedCharge` — the first is strictly below the
  second, with the brackets `(1.2419, 1.2420)` and `(1.3598, 1.3600)`.
(All names are in this module's witness namespace.)

## Modeling decisions

* **The dial is one**, `(1 : ℝ≥0)`, read in the copy by `CountableSkeleton.depthUnrolledCharge`
  and `CountableSkeleton.depthUnrolledRows`; the read-off at share scale one is
  `CountableSkeleton.shareScaleReadOff` at `1`.
* **The composition** reads `CountableSkeleton.chargedLfp_depthUnrolled`,
  `CountableSkeleton.expectedCharge_depthUnrolled`, `CountableSkeleton.smul_shareScaleReadOff`
  and the chain's `SolvedChargeContinuumWitness.lawFamily_pricedLaw_gfp`,
  `SolvedChargeContinuumWitness.expectedCharge_pricingOutput`,
  `SolvedChargeContinuumWitness.endpoints_four`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and a charge with
no floor, at share scale one; nothing here is a result about every admissible grammar. The values
are bracketed, not computed.

## Tags

witness, countable skeleton, depth-unrolled skeleton, dial, least fixed point, no charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnflooredDialCopyWitness

open SolvedChargeContinuumWitness

/-- The greatest fixed point at `c = 4`, one reference in the pass production, is a solved charge.
Here the grammar is the pass/stop chain, the shares are equal, `γ(a) = 1` and the passing production
of `R_n` is charged `c^{−n}`. -/
theorem isSolvedCharge_gfp_four :
    (passChain 1).IsSolvedCharge (passCharge 4) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp :=
  isSolvedCharge_greatest (bs := 1) (by norm_num)

/-- **The law at the greatest fixed point** `x^⊤` (`c = 4`, one reference in the pass production):
the pricing output of the equal shares at `x^⊤`. Here the grammar is the pass/stop chain, with
`γ(a) = 1` and the passing production of `R_n` charged `c^{−n}`. -/
def gfpLaw : (passChain 1).ProperLaw := isSolvedCharge_gfp_four.pricedLaw

/-- **The read-off at share scale one of the law at `x^⊤` is the equal shares.** Here the grammar is
the pass/stop chain, with `γ(a) = 1` and the passing production of `R_n` charged `4^{−n}`. -/
theorem shareScaleReadOff_one_pricedLaw_gfp :
    (passChain 1).shareScaleReadOff (passCharge 4) 1 gfpLaw = halfShares := by
  have h := smul_shareScaleReadOff (G := passChain 1) (γ := passCharge 4) one_ne_zero
    ENNReal.one_ne_top gfpLaw
  rw [one_smul, discountedExpectedCharge_one] at h
  rw [h, gfpLaw]
  exact (lawFamily_pricedLaw_gfp (c := 4) (by norm_num)).1

/-- **The copy's least fixed point at `(R_0, 0)`**, at share scale one and the read-off of the law
at `x^⊤` at every depth, is the chain's least fixed point `Γ̄(R_0)` at the equal shares. Here the
grammar is the pass/stop chain, with `γ(a) = 1` and the passing production of `R_n` charged
`4^{−n}`. -/
theorem chargedLfp_depthUnrolled_zero :
    (passChain 1).depthUnrolled.chargedLfp ((passChain 1).depthUnrolledCharge
        (passCharge 4) 1) ((passChain 1).depthUnrolledRows
          ((passChain 1).shareScaleReadOff (passCharge 4) 1 gfpLaw)) (0, 0) =
      (passChain 1).chargedLfp (passCharge 4) halfShares 0 := by
  rw [chargedLfp_depthUnrolled _ one_ne_zero, shareScaleReadOff_one_pricedLaw_gfp]
  simp

/-- **The expected charge of the law at `x^⊤` on the copy at `(R_0, 0)`** is
`Γ̄^γ_Q(R_0) = x^⊤(R_0)`. Here the grammar is the pass/stop chain, with `γ(a) = 1` and the passing
production of `R_n` charged `4^{−n}`, and the copy is at share scale one. -/
theorem expectedCharge_depthUnrolled_zero :
    (passChain 1).depthUnrolled.expectedCharge ((passChain 1).depthUnrolledCharge
        (passCharge 4) 1) ((passChain 1).depthUnrolledRows gfpLaw.rows)
        (0, 0) =
      ((passChain 1).chargedPhiAtShares (passCharge 4) halfShares).gfp 0 := by
  rw [expectedCharge_depthUnrolled _ one_ne_zero, pow_zero, one_mul, ENNReal.coe_one,
    discountedExpectedCharge_one, gfpLaw, IsSolvedCharge.pricedLaw_rows,
    expectedCharge_pricingOutput isSolvedCharge_gfp_four]

/-- **Without a floor the copy's least fixed point lies below the law's expected charge**: at
`(R_0, 0)` the first lies in `(1.2419, 1.2420)` and the second in `(1.3598, 1.3600)`. Here the law
is the law at `x^⊤` on the pass/stop chain, with `γ(a) = 1` and the passing production of `R_n`
charged `4^{−n}`, and the copy is at share scale one. -/
theorem chargedLfp_depthUnrolled_lt_expectedCharge :
    (passChain 1).depthUnrolled.chargedLfp ((passChain 1).depthUnrolledCharge
        (passCharge 4) 1) ((passChain 1).depthUnrolledRows
          ((passChain 1).shareScaleReadOff (passCharge 4) 1 gfpLaw)) (0, 0) <
      (passChain 1).depthUnrolled.expectedCharge ((passChain 1).depthUnrolledCharge
        (passCharge 4) 1) ((passChain 1).depthUnrolledRows gfpLaw.rows)
        (0, 0) ∧
    (12419 / 10000 : ℝ) < ((passChain 1).depthUnrolled.chargedLfp
        ((passChain 1).depthUnrolledCharge (passCharge 4) 1) ((passChain 1).depthUnrolledRows
          ((passChain 1).shareScaleReadOff (passCharge 4) 1 gfpLaw))
        (0, 0)).toReal ∧
    ((passChain 1).depthUnrolled.chargedLfp
        ((passChain 1).depthUnrolledCharge (passCharge 4) 1) ((passChain 1).depthUnrolledRows
          ((passChain 1).shareScaleReadOff (passCharge 4) 1 gfpLaw))
        (0, 0)).toReal < 1242 / 1000 ∧
    (13598 / 10000 : ℝ) < ((passChain 1).depthUnrolled.expectedCharge
        ((passChain 1).depthUnrolledCharge (passCharge 4) 1)
        ((passChain 1).depthUnrolledRows gfpLaw.rows) (0, 0)).toReal ∧
    ((passChain 1).depthUnrolled.expectedCharge
        ((passChain 1).depthUnrolledCharge (passCharge 4) 1)
        ((passChain 1).depthUnrolledRows gfpLaw.rows) (0, 0)).toReal <
      1360 / 1000 := by
  rw [chargedLfp_depthUnrolled_zero, expectedCharge_depthUnrolled_zero]
  exact ⟨chargedLfp_zero_lt_gfp_zero (bs := 1) (by norm_num) one_ne_zero,
    endpoints_four⟩

end UnflooredDialCopyWitness

end CountableSkeleton

end PricedGrammars

end
