/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Witness.CountableCoupledPassStopChainsWitness

/-!
# The share scale of the two coupled pass/stop chains

The shares of the coupled skeleton of
`PricedGrammars.Witness.CountableCoupledPassStopChainsWitness` add up, at a rule of level `n`, to
one plus the cross share `4^{-n}/100`, so to more than one.

## Main results

* `CountableSkeleton.CoupledPassStopChainsWitness.shareScale_coupledShares` — the share scale at a
  rule of level `n` is `1 + 4^{-n}/100`.
* `CountableSkeleton.CoupledPassStopChainsWitness.one_lt_shareScale_coupledShares` — it is above
  one at every rule.

## Modeling decisions

* The share scale is `CountableSkeleton.shareScale`, the sum of the shares over the productions of
  the rule.

## Scope

* The shares of this one skeleton; its solved charges are not mentioned here.

## Tags

witness, countable skeleton, share scale, unnormalised shares
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoupledPassStopChainsWitness

/-- **The share scale of the coupled skeleton** at a rule of level `n` is `1 + 4^{-n}/100`. -/
theorem shareScale_coupledShares (R : ℕ × Bool) :
    coupledChains.shareScale coupledShares R = 1 + (4 : ℝ≥0∞)⁻¹ ^ R.1 / 100 := by
  change ∑' p : Fin 3, coupledShares R p = _
  rw [tsum_fintype]
  refine (Fin.sum_univ_three _).trans ?_
  simp [coupledShares, crossShare, ENNReal.inv_two_add_inv_two]

/-- **The shares of the coupled skeleton add up to more than one at every rule.** -/
theorem one_lt_shareScale_coupledShares (R : ℕ × Bool) :
    1 < coupledChains.shareScale coupledShares R := by
  rw [shareScale_coupledShares]
  refine ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.div_pos ?_ (by simp)).ne'
  exact pow_ne_zero _ (by simp)

end CoupledPassStopChainsWitness

end CountableSkeleton

end PricedGrammars
