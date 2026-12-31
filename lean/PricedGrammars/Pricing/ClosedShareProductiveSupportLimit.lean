/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ClosedShareProductiveSupport
import PricedGrammars.Pricing.MaskGatePricing

/-!
# The limit of the iterates at a closed share vector, on the productive support

On a finite skeleton, at a positive charge and a closed share vector `m` (zeros
allowed, nothing asked of the support grammar), the iterates of the pricing operator from zero
converge, at every rule productive in the support grammar of `m`, to the from-zero solve at that
rule: the solve there is the limit of the iterates, not only their supremum. The shares that the
productive part of the support grammar carries are positive at every one of its productions.

## Main results

* `Skeleton.tendsto_iterate_zero_chargedLfp_of_isClosedShare_of_isProductive` — at a positive
  charge and a closed share vector `m`, at a rule productive in the
  support grammar of `m`, the iterates from zero tend to `G.chargedLfp γ m R`.
* `Skeleton.isUnnormalizedShares_productiveSupportShares` — at a closed share vector `m`, the
  rescaled shares `Skeleton.productiveSupportShares m R hR` (`hR`: `R` derives within the support
  of `m`) on the restriction along the support of `m` at `R` (the productive part of the support
  grammar seen from `R`) are positive at every production; the theorem's own hypothesis is that
  `R` is productive in the support grammar, read as deriving within the support through the mask's
  presentation.

## Modeling decisions

* The solve is the library's real-valued from-zero solve `Skeleton.chargedLfp`, the supremum of
  the iterates from zero; the convergence is stated only at the rules productive in the support
  grammar, where the iterates are bounded (`Skeleton.bddAbove_iterate_zero_iff_isProductive`).
* "Positive shares" is `Skeleton.IsUnnormalizedShares`: every value positive. The positivity
  holds for every family `m` that is nonnegative and sums to the production count at every rule.

## Scope

* At a rule that is not productive in the support grammar no limit is asserted here; the
  iterates diverge there
  (`Skeleton.tendsto_iterate_zero_atTop_of_isClosedShare_of_not_isProductive`).
* The normalisation of the rescaled shares is not treated in this module.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **At a closed share vector the iterates from zero converge to the solve at every rule
productive in the support grammar.** On a skeleton, at a positive charge and a
closed share vector `m`, the iterates of the operator from zero tend to the from-zero solve at
every rule productive in the support grammar of `m`. -/
theorem tendsto_iterate_zero_chargedLfp_of_isClosedShare_of_isProductive
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsClosedShare m) {R : V}
    (hR : (G.maskSub hm.support).IsProductive R) :
    Tendsto (fun k => (G.chargedPhiAtShares γ m)^[k] 0 R) atTop (𝓝 (G.chargedLfp γ m R)) := by
  rw [G.chargedPhiAtShares_eq_maskSub_chargedPhiAtShares_faceMult γ m hm.2.isKeptSet_supportMask
      hm.1,
    chargedLfp_eq_maskSub_chargedLfp_faceMult γ m hm.2.isKeptSet_supportMask hm.1]
  exact tendsto_iterate_zero_chargedLfp_of_isProductive
    (G.isPositiveCharge_maskCharge γ hγ _) (G.isShareVector_faceMult m hm).1
    hR

/-- **The shares of the productive part of the support grammar are positive.** At a closed share
vector `m` and a rule `R` that derives in the support grammar, the shares
`productiveSupportShares m R hR` (`hR`: `R` derives within the support of `m`, read from its
productivity in the support grammar) — the values of `m` on the kept productions rescaled by
ratios of kept to original production counts — are positive at every production
of the productive part of the support grammar seen from `R`. -/
theorem isUnnormalizedShares_productiveSupportShares {m : G.ProdFun} (hm : G.IsClosedShare m)
    (R : V) (hR : (G.maskSub hm.support).IsProductive R) :
    (G.productiveSupport m R
        ((G.maskPresentation hm.support).isProductive_iff.1 hR)).IsUnnormalizedShares
      (G.productiveSupportShares m R
        ((G.maskPresentation hm.support).isProductive_iff.1 hR)) := by
  intro T p
  have hk : 0 < (G.keptProductiveMask (G.supportMask m) T.1).card :=
    Finset.card_pos.2 ⟨p.1, p.2⟩
  have hn : 0 < G.n T.1 := lt_of_lt_of_le hk (Finset.card_le_univ _)
  exact mul_pos (div_pos (Nat.cast_pos.2 hk) (Nat.cast_pos.2 hn))
    ((G.mem_supportMask m p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1)

end Skeleton

end PricedGrammars
