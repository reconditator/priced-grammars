/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.ShareScalePathWitness

/-!
# The critical irreducible pair at share scale `5/4`: the resolvent in rationals

On `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the law `(2/5, 3/10, 3/10)`, `(6/7, 1/7)` and the unit
charge (`ShareScalePathWitness.irredPair`, critical and irreducible), the discounted expected
charge at share scale `5/4` is the resolvent `(5/4·I − M_Q)^{−1}𝟙 = (156/37, 956/259)`, exact
rationals (beside the value `(1701000/1601, 10207000/11207)` at `1001/1000`,
`ShareScalePathWitness.irredPair_discountedExpectedCharge`).

## Main results

* `irredPair_discountedExpectedCharge_five_fourths` — the discounted expected charge at share
  scale `5/4` is `156/37` at `A` and `956/259` at `B`.

## Modeling decisions

* The finite skeleton's discounted expected charge, read through its resolvent identity
  `Skeleton.smul_discountedExpectedCharge` at `ρ(M_Q) = 1 < 5/4`.

## Scope

This module is a witness on one finite grammar at one share scale; nothing here is a result about
every admissible grammar. The reading of these values on the uncapped depth-unrolled skeleton is
not stated here.

## Tags

witness, share scale, resolvent, discounted expected charge, critical law
-/

@[expose] public section

noncomputable section

open Matrix

namespace PricedGrammars

namespace ShareScalePathResolventWitness

open Skeleton ShareScalePathWitness

/-- **The resolvent at share scale `5/4`**: `Γ̄^{γ_u,5/4}(A) = 156/37`, `Γ̄^{γ_u,5/4}(B) = 956/259`,
on `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the unit charge and the law `(2/5, 3/10, 3/10)`,
`(6/7, 1/7)`. -/
theorem irredPair_discountedExpectedCharge_five_fourths :
    irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw (5 / 4) 0 = 156 / 37 ∧
      irredPair.discountedExpectedCharge irredPair.unitCharge irredPairLaw (5 / 4) 1 =
        956 / 259 := by
  have hs : (irredPair.meanMatrix irredPairLaw).realRadius < 5 / 4 := by
    rw [irredPair_realRadius]; norm_num
  have h := smul_discountedExpectedCharge irredPair.unitCharge
    (fun R p => (irredPair_isPositiveLaw R p).le) hs
  have hd : ∀ R, irredPair.chargePerNode irredPair.unitCharge irredPairLaw R = 1 := fun R => by
    simp only [chargePerNode, unitCharge, mul_one]
    exact irredPair_isProperLaw.2 R
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd] at h0 h1
  rw [irredPair_meanMatrix] at h0 h1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  constructor <;> linarith

end ShareScalePathResolventWitness

end PricedGrammars

end
