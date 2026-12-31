/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedSupportRestriction
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability

/-!
# The conditioned law read on the restriction along the support: the pricing transport

A law `Q` conditioned on finishing is read, at a start `s` that finishes with positive
probability, on the restriction along the support of `Q` (`restrictToKept (supportMask Q) s _`):
its rules are the rules reached from `s` along productions of positive extinction-dual value, and
at each the productions of positive extinction-dual value
(`Skeleton.restrictToKept_supportMask_data`). This file shows that the rows read there are the
extinction-dual rows: the kept probability of the support is the finishing probability, so the
rows conditioned on the derivations applying only productions of positive law value are the rows
conditioned on finishing.

## Main results

* `Skeleton.keptMass_supportMask` — at nonnegative rows, the kept weight of a derivation along
  the support of the rows is its probability.
* `Skeleton.toReal_keptProb_supportMask` — on a skeleton, under a proper law, the kept
  probability along the support of the law is the finishing probability.
* `Skeleton.keptConditionedRows_supportMask_eq_extinctionDualRows` — the pricing transport: at a
  start of positive finishing probability, the conditioned rows on the restriction along the
  support of the law are the extinction-dual rows, production by production.

## Modeling decisions

* The restriction is formed at the start's derivation within the support, built from the start's
  positive finishing probability by `Skeleton.extinctionVector_pos_iff_isMaskProductive`.
* The comparison is made row by row at every production of the restriction; which productions
  and rules the restriction has is `Skeleton.restrictToKept_supportMask_data`'s statement.
* The statement sits apart from the conditioned rows' module because the finishing probability as
  a sum over derivations (`Skeleton.tsum_ofReal_prob_eq_ofReal_extinctionVector`) is proved in a
  module that imports it.

## Scope

The law is proper in the two main results about the finishing probability.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Along the support of nonnegative rows the kept weight is the probability**: the kept weight
of a derivation, keeping the productions of positive row value, is its probability under the
rows. -/
theorem keptMass_supportMask {Q : G.ProdFun} (hQ : ∀ T q, 0 ≤ Q T q) :
    ∀ {R : V} (τ : G.Derivation R),
      G.keptMass Q (G.supportMask Q) τ = ENNReal.ofReal (τ.prob Q)
  | R, .node p ch => by
    classical
    rw [keptMass_node, Derivation.prob_node, ENNReal.ofReal_mul (hQ R p),
      ENNReal.ofReal_prod_of_nonneg fun c _ => Derivation.prob_nonneg hQ _]
    have hp : (if p ∈ G.supportMask Q R then ENNReal.ofReal (Q R p) else 0) =
        ENNReal.ofReal (Q R p) := by
      split_ifs with h
      · rfl
      · rw [mem_supportMask, not_lt] at h
        rw [ENNReal.ofReal_of_nonpos h]
    rw [hp]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => keptMass_supportMask hQ _)

/-- **The kept probability along the support of a law is its finishing probability**, on a
skeleton under a proper law. -/
theorem toReal_keptProb_supportMask {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) : (G.keptProb Q (G.supportMask Q) R).toReal = G.extinctionVector Q R := by
  rw [keptProb_eq, tsum_congr fun τ => keptMass_supportMask hQ.1 τ,
    tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R,
    ENNReal.toReal_ofReal (extinctionVector_nonneg_of_isProperLaw hQ R)]

/-- **The pricing transport of the conditioned law.** On a skeleton, under a proper law
`Q`, at a start `s` that finishes with positive probability: at every rule `R` of the restriction
along the support of `Q` at `s` and every production `p` of it, the conditioned row
`keptConditionedRows Q (supportMask Q) s _ R p` is the extinction-dual row `Q(p | R) ·
Π_S q_S^{c_p(S)} / q_R` of the production `p` of `G`. -/
theorem keptConditionedRows_supportMask_eq_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
    (p : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R) :
    G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) R p =
      G.extinctionDualRows Q R.1 p.1 := by
  rw [keptConditionedRows_apply, extinctionDualRows_apply]
  simp only [toReal_keptProb_supportMask hQ]

end Skeleton

end PricedGrammars
