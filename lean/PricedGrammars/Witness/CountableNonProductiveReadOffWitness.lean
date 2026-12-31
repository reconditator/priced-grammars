/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableNonProductiveFixedPointWitness
import PricedGrammars.Countable.EscapeEquation

/-!
# The read-off at the fixed points of the non-productive chain

On the chain `R_n → ⟨R_{n+1}⟩` charged `2^{−n}` at the profile `sp ≡ 1` (the witness of
`PricedGrammars.Witness.CountableNonProductiveFixedPointWitness`), every rule has one production, so
the law priced at any fixed point `2^{1−n} + C` with `C` finite is the law `1` at every rule, and
its exact read-off is the profile itself, although for `C > 0` the harmonic part `C` does not
vanish.

## Main results

* `CountableSkeleton.NonProductiveFixedPointWitness.readOffPricedLaw_fixedPoint` — for every finite
  `C`, the exact read-off of the law priced at `2^{1−n} + C` is the profile `sp ≡ 1`.

## Modeling decisions

* The objects are those of `PricedGrammars.Witness.CountableNonProductiveFixedPointWitness` and the
  read-off is `CountableSkeleton.IsSolvedCharge.readOffPricedLaw`.

## Scope

This module is a witness: one hand-built skeleton with no productive rule; nothing here is a result
about every admissible grammar.

## Tags

witness, countable skeleton, chain grammar, read-off, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace NonProductiveFixedPointWitness

/-- **The read-off at the fixed point `2^{1−n} + C` of the pass-only chain is the profile**: for
every finite `C`, the exact read-off of the law priced at `2^{1−n} + C` is `sp ≡ 1`. -/
theorem readOffPricedLaw_fixedPoint {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    (isSolvedCharge_fixedPoint hC).readOffPricedLaw = unitShares := by
  have hx := isSolvedCharge_fixedPoint hC
  set P := passOnly.pricingOutput halvingCharge unitShares (fixedPoint C) with hP
  have hP1 : ∀ n (p : passOnly.Production n), P n p = 1 := fun n p => by
    have h := tsum_pricingOutput (G := passOnly) (hx.pos n) (hx.ne_top n) (congrFun hx.fixed n)
    rw [tsum_eq_single p fun q hq => absurd (Subsingleton.elim q p) hq] at h
    exact h
  set y := passOnly.expectedCharge halvingCharge P with hy
  have hprod : ∀ n (p : passOnly.Production n),
      passOnly.prodChargeAtExpected halvingCharge P n p = y n := fun n p => by
    rw [prodChargeAtExpected_apply, chain_prodCharge]
    conv_rhs => rw [hy, chain_expectedCharge_eq]
    rw [chargePerNode_apply, chainMean,
      tsum_eq_single p fun q hq => absurd (Subsingleton.elim q p) hq,
      tsum_eq_single p fun q hq => absurd (Subsingleton.elim q p) hq, hP1]
    simp
  have hyx : ∀ n, y n ≤ fixedPoint C n := fun n => by
    have h := congrFun (hx.expectedCharge_add_harmonicPart isShareProfile_unitShares.2) n
    rw [Pi.add_apply] at h
    exact h ▸ le_self_add
  have hy0 : ∀ n, y n ≠ 0 := fun n => by
    rw [← hprod n (), prodChargeAtExpected_apply]
    exact (prodCharge_pos _ (isPositiveCharge_halvingCharge n ())).ne'
  funext n p
  rw [IsSolvedCharge.readOffPricedLaw_apply, ← hP, hP1, one_mul, hprod,
    ENNReal.div_self (hy0 n) (ne_top_of_le_ne_top (hx.ne_top n) (hyx n))]
  rfl

end NonProductiveFixedPointWitness

end CountableSkeleton

end PricedGrammars
