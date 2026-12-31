/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.RuleTruncationGreatestFixedPoint

/-!
# On a productive skeleton the rule truncations read the greatest fixed point at every share scale

Hold every rule of index beyond `N` at `⊤`. Under the rule floor (RF), for an indexing of the rules
with finite levels, the least fixed points of these rule truncations decrease to the greatest fixed
point `x^⊤_m` of the charged operator `Φ_m`, and so does the upper system of the joint bracket of
the rule cut and the rule truncation. `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_gfp`
proves it at all shares, zero shares
allowed, whose share scale is at most one at the rules where `x^⊤_m` is `⊤`. At unnormalised shares
`x^⊤_m` is finite at every productive rule. So there the share scale is asked to be at most one only
at the rules that are not productive, and on a productive skeleton no bound on it is asked. This
module reads the general statements in that form.

## Main results

* `CountableSkeleton.HasPositiveRuleFloor.isPositiveCharge_of_isUnnormalizedShares` — (RF) at
  unnormalised shares forces a positive charge, so none of the statements below asks one.
* `CountableSkeleton.lfp_layerPhiAtShares_top_eq_top_of_not_isProductive` — finitely many rules
  outside `F`, (RF), unnormalised shares of share scale at most one at the rules
  that are not productive: the least fixed point of the layer at `F` with the value `⊤` is `⊤` at
  every rule that is not productive.
* `CountableSkeleton.gfp_le_lfp_layerPhiAtShares_top_of_nonProductiveScale` — under the same
  hypotheses the greatest fixed point of `Φ_m` lies below that least fixed point.
* `CountableSkeleton.iInf_lfp_layerPhiAtShares_top_eq_gfp_of_nonProductiveScale`,
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_gfp_of_nonProductiveScale` — for an indexing
  with finite levels, under (RF), at unnormalised shares of share scale at most one at the rules
  that are not productive, the rule truncations decrease to the greatest fixed point at every rule.
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_top_gfp_of_productive` — on a productive skeleton,
  under (RF), at unnormalised shares of any share scale, for an indexing with finite levels, the
  rule truncations converge to the greatest fixed point.
* `CountableSkeleton.tendsto_lfp_layerPhiAtShares_keptShares_gfp_of_nonProductiveScale` — for an
  increasing exhausting family of kept sets and an indexing with finite levels, under (RF), at
  unnormalised shares of share scale at most one at the rules that are not productive, the upper
  system of the joint bracket decreases to the greatest fixed point as both indices grow.

## Modeling decisions

* The truncation is `CountableSkeleton.layerPhiAtShares` with the value `⊤` on the rules held; an
  indexing is a map `e : V → ℕ`, with finite levels `{R | e R ≤ N}`. The shares are unnormalised
  (`CountableSkeleton.IsUnnormalizedShares`: positive and finite), of any sum where nothing is said.

## Scope

* Off a productive skeleton the share scale at the rules that are not productive cannot be left
  free: `CountableSkeleton.TruncationGreatestFixedPointWitness.witness_loop_truncation_ne_gfp`.
* (RF) cannot be dropped:
  `CountableSkeleton.TruncationGreatestFixedPointWitness.witness_stopOrLoops_truncation_ne_gfp`.
* At shares with a zero a productive skeleton does not make `x^⊤_m` finite, and the bound on the
  share scale is needed there: `PricedGrammars/Witness/CountableUpperSystemLimitWitness.lean`.
* The lower system of the joint bracket, whose tail stop carries the share left out, is not treated
  here.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **The positive rule floor (RF) at unnormalised shares forces a positive charge**: a production
of positive share charged `0` would make the rule series diverge. -/
theorem HasPositiveRuleFloor.isPositiveCharge_of_isUnnormalizedShares
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m) : G.IsPositiveCharge γ :=
  fun R p ↦ pos_iff_ne_zero.2 fun h0 ↦ hRF R <| top_le_iff.1 <| by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum p)
    rw [h0, ENNReal.coe_zero, ENNReal.div_zero (hm R p).1.ne']

/-- At unnormalised shares `x^⊤_m` is `⊤` at rules that are not productive only, so a share scale at
most one at the rules that are not productive gives share scale at most one wherever `x^⊤_m` is `⊤`,
which the rule truncations ask. -/
theorem shareScale_le_one_of_gfp_eq_top (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) (R : V)
    (hR : (G.chargedPhiAtShares γ m).gfp R = ⊤) : G.shareScale m R ≤ 1 :=
  hms R fun h ↦ ((gfp_le_structuralBound γ hm R).trans_lt (structuralBound_lt_top γ hm h)).ne hR

/-- **A rule that is not productive is `⊤` in every truncation with finitely many rules kept**:
under the positive rule floor (RF), at unnormalised shares of share scale at most one at the rules
that are not productive.
-/
theorem lfp_layerPhiAtShares_top_eq_top_of_not_isProductive
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {F : Set V} (hF : Fᶜ.Finite) {R : V}
    (hR : ¬ G.IsProductive R) :
    OrderHom.lfp (G.layerPhiAtShares γ m F fun _ ↦ ⊤) R = ⊤ :=
  lfp_layerPhiAtShares_top_eq_top_of_gfp_eq_top hRF (shareScale_le_one_of_gfp_eq_top hm hms) hF
    (gfp_eq_top_of_not_isProductive γ m hR)

/-- **The greatest fixed point lies below every truncation with finitely many rules kept**: under
the positive rule floor (RF), at unnormalised shares of share scale at most one at the rules that
are not productive. -/
theorem gfp_le_lfp_layerPhiAtShares_top_of_nonProductiveScale
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {F : Set V} (hF : Fᶜ.Finite) :
    (G.chargedPhiAtShares γ m).gfp ≤ OrderHom.lfp (G.layerPhiAtShares γ m F fun _ ↦ ⊤) :=
  gfp_le_lfp_layerPhiAtShares_top hRF (shareScale_le_one_of_gfp_eq_top hm hms) hF

/-- **The infimum of the rule truncations is the greatest fixed point**: for an indexing with finite
levels, under the positive rule floor (RF), at unnormalised shares of share scale at most one at the
rules that are not productive. -/
theorem iInf_lfp_layerPhiAtShares_top_eq_gfp_of_nonProductiveScale
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) :
    ⨅ N, OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) =
      (G.chargedPhiAtShares γ m).gfp :=
  iInf_lfp_layerPhiAtShares_top_eq_gfp hRF (shareScale_le_one_of_gfp_eq_top hm hms) he

/-- **The rule truncations converge to the greatest fixed point at every rule**, for an indexing
with finite levels, under the positive rule floor (RF), at unnormalised shares of share scale at
most one at the rules that are not productive. -/
theorem tendsto_lfp_layerPhiAtShares_top_gfp_of_nonProductiveScale
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) (R : V) :
    Tendsto (fun N ↦ OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) :=
  tendsto_lfp_layerPhiAtShares_top_gfp hRF (shareScale_le_one_of_gfp_eq_top hm hms) he R

/-- **On a productive skeleton no bound on the share scale is needed**: under the positive rule
floor (RF), at unnormalised shares, for an indexing with finite levels, the least fixed points of
the rule truncations converge to the greatest fixed point at every rule. -/
theorem tendsto_lfp_layerPhiAtShares_top_gfp_of_productive (hG : G.Productive)
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) (R : V) :
    Tendsto (fun N ↦ OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} fun _ ↦ ⊤) R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) :=
  tendsto_lfp_layerPhiAtShares_top_gfp hRF
    (shareScale_le_one_of_gfp_eq_top hm fun S hS ↦ absurd (hG S) hS) he R

/-- **The upper system of the joint bracket converges to the greatest fixed point**: along an
increasing family of kept sets that holds every production, for an indexing with finite levels,
under the positive rule floor (RF), at unnormalised shares of share scale at most one at the rules
that are not productive, the least fixed points of the truncations at the kept shares converge at
every rule as both indices grow. -/
theorem tendsto_lfp_layerPhiAtShares_keptShares_gfp_of_nonProductiveScale
    (hRF : G.HasPositiveRuleFloor γ m) (hm : G.IsUnnormalizedShares m)
    (hms : ∀ R, ¬ G.IsProductive R → G.shareScale m R ≤ 1) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) {e : V → ℕ}
    (he : ∀ N, {R | e R ≤ N}.Finite) (R : V) :
    Tendsto (fun k : ℕ × ℕ ↦ OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m (A k.1))
      {R | k.2 < e R} fun _ ↦ ⊤) R) atTop (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) :=
  tendsto_lfp_layerPhiAtShares_keptShares_gfp hRF (shareScale_le_one_of_gfp_eq_top hm hms) hA hex
    he R
end CountableSkeleton

end PricedGrammars
