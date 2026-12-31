/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMergeWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
public import PricedGrammars.Witness.CountableTruncationGreatestFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.RuleTruncation

/-!
# Where the upper system of the joint bracket misses the greatest fixed point

Along kept sets that increase and exhaust every rule's productions, the upper system of the joint
bracket of the rule cut and the rule truncation decreases to the greatest fixed point `x^⊤_m` of the
charged operator under (RF), for an indexing of the rules with finite levels, at shares of share
scale at most one at every rule where `x^⊤_m` is `⊤`
(`CountableSkeleton.tendsto_lfp_layerPhiAtShares_keptShares_gfp`). Four grammars show that none of
the three conditions can be dropped, and that on a productive skeleton the condition on the share
scale is still needed when a share is zero. In all four every production is kept and the index is
bounded, so from some stage on no rule is held and the upper system is the charged operator, whose
least fixed point lies below `x^⊤_m`.

## Main results

* `CountableSkeleton.UpperSystemLimitWitness.not_tendsto_upperSystem_gfp`,
  `CountableSkeleton.UpperSystemLimitWitness.not_tendsto_ruleTruncation_gfp` — with every production
  kept and a bounded index, the upper system and the rule truncation miss `x^⊤_m` at every rule
  where the least fixed point does.
* `CountableSkeleton.UpperSystemLimitWitness.witness_passChain_const_indexing` — finite levels are
  needed: the pass/stop chain at `c > 2`, every rule of index `0`.
* `CountableSkeleton.UpperSystemLimitWitness.witness_stopOrLoops_upperSystem` — (RF) is needed:
  `R → a | ⟨R⟩ | ⟨R⟩ | …`.
* `CountableSkeleton.UpperSystemLimitWitness.witness_loop_upperSystem` — the bound on the share
  scale is needed: the loop `R → ⟨R⟩` at the share `2`.
* `CountableSkeleton.UpperSystemLimitWitness.witness_passRule_zero_share_upperSystem` — and it is
  needed on a productive skeleton with a zero share: `R → a | ⟨R⟩` at the shares `(0, 2)`.

## Modeling decisions

* The kept sets are the whole rows at every stage, an increasing family that exhausts every row.
* On a skeleton with one rule every indexing has finite levels and is bounded.

## Scope

This module is a witness: hand-built skeletons; nothing here is a result about every admissible
grammar.

## Tags

witness, countable skeleton, joint bracket, rule truncation, greatest fixed point, rule floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UpperSystemLimitWitness

open SolvedChargeContinuumWitness TruncationGreatestFixedPointWitness
  LocalExtinctionCertificateWitness

/-- Holding no rule, the layer has the least fixed point of the charged operator: every rule has
index at most `n` and the rules of index above `n` are held. -/
theorem lfp_layerPhiAtShares_of_forall_le {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {e : V → ℕ} {n : ℕ}
    (he : ∀ R, e R ≤ n) :
    OrderHom.lfp (G.layerPhiAtShares γ m {R | n < e R} (fun _ => ⊤)) = G.chargedLfp γ m := by
  have hF : {R | n < e R} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun S => not_lt.2 (he S)
  refine congrArg OrderHom.lfp ?_
  ext x R
  simp [layerPhiAtShares_apply, hF]

/-- **With a bounded index the rule truncation reads the least fixed point**: it does not converge
to the greatest at a rule where the two differ. -/
theorem not_tendsto_ruleTruncation_gfp {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {e : V → ℕ} {n : ℕ}
    (he : ∀ R, e R ≤ n) {R : V} (h : G.chargedLfp γ m R ≠ (G.chargedPhiAtShares γ m).gfp R) :
    ¬ Tendsto (fun N => OrderHom.lfp (G.layerPhiAtShares γ m {R | N < e R} (fun _ => ⊤)) R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) := fun ht =>
  h (tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun _ hN =>
    (congrFun (lfp_layerPhiAtShares_of_forall_le γ m fun S => (he S).trans hN) R).symm)) ht)

/-- **With every production kept and a bounded index the upper system reads the least fixed point**:
it does not converge to the greatest at a rule where the two differ. -/
theorem not_tendsto_upperSystem_gfp {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {e : V → ℕ} {n : ℕ}
    (he : ∀ R, e R ≤ n) {R : V} (h : G.chargedLfp γ m R ≠ (G.chargedPhiAtShares γ m).gfp R) :
    ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (G.layerPhiAtShares γ
        (G.keptShares m fun _ => Set.univ) {R | k.2 < e R} (fun _ => ⊤)) R) atTop
      (𝓝 ((G.chargedPhiAtShares γ m).gfp R)) := by
  have hkept : G.keptShares m (fun _ => Set.univ) = m := by
    funext S p
    simp [keptShares_apply]
  intro ht
  rw [hkept] at ht
  refine h (tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop ((0 : ℕ), n)).mono fun k hk => ?_)) ht)
  exact (congrFun (lfp_layerPhiAtShares_of_forall_le γ m fun S => (he S).trans hk.2) R).symm

/-- **Finite levels of the indexing are needed.** On the pass/stop chain at the charge `passCharge
c`, `c > 2`, and the half shares, every rule of index `0`: the skeleton is productive, the shares
are a share profile, the charge is positive, some per-rule floor is at most every charge of its
rule, (RF) holds, and every level is infinite; at `R_0` neither the upper system with every
production kept nor the rule truncation converges to the greatest fixed point. -/
theorem witness_passChain_const_indexing {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
    (passChain 1).IsPositiveCharge (passCharge c) ∧
    (passChain 1).HasPerRuleChargeFloor (passCharge c) ∧
    (passChain 1).HasPositiveRuleFloor (passCharge c) halfShares ∧
    (∀ n : ℕ, ¬ {R : ℕ | (fun _ => 0 : ℕ → ℕ) R ≤ n}.Finite) ∧
    ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares fun _ => Set.univ)
        {R | k.2 < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤)) 0) atTop
      (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0)) ∧
    ¬ Tendsto (fun N => OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c) halfShares
        {R | N < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤)) 0) atTop
      (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0)) := by
  have hc0 : c ≠ 0 := (bot_le.trans_lt hc).ne'
  have hne := (chargedLfp_zero_lt_gfp_zero (bs := 1) (c := c) (by simpa using hc) one_ne_zero).ne
  have hpos := passCharge_pos (c := c) hc0
  refine ⟨productive_passChain, isShareProfile_halfShares, hpos, fun R =>
    ⟨min (passCharge c R false) (passCharge c R true), lt_min (hpos R false) (hpos R true),
      fun p => ?_⟩, hasPositiveRuleFloor hc0, fun n h => ?_,
    not_tendsto_upperSystem_gfp (n := 0) _ _ (fun _ => le_rfl) hne,
    not_tendsto_ruleTruncation_gfp (n := 0) _ _ (fun _ => le_rfl) hne⟩
  · cases p
    exacts [min_le_left _ _, min_le_right _ _]
  · exact Set.infinite_univ (by simpa using h)

/-- **The positive rule floor (RF) is needed.** On `R → a | ⟨R⟩ | ⟨R⟩ | …` at the charge
`loopsCharge` and the shares `loopsShares`, one rule, at every indexing: the skeleton is productive,
the shares are a share profile, the charge is positive, the levels are finite and (RF) fails; with
every production kept the upper system does not converge to the greatest fixed point. -/
theorem witness_stopOrLoops_upperSystem (e : Unit → ℕ) :
    stopOrLoops.Productive ∧ stopOrLoops.IsShareProfile loopsShares ∧
    stopOrLoops.IsPositiveCharge loopsCharge ∧ (∀ N, {R | e R ≤ N}.Finite) ∧
    ¬ stopOrLoops.HasPositiveRuleFloor loopsCharge loopsShares ∧
    ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (stopOrLoops.layerPhiAtShares loopsCharge
        (stopOrLoops.keptShares loopsShares fun _ => Set.univ) {R | k.2 < e R} (fun _ => ⊤)) ())
      atTop (𝓝 ((stopOrLoops.chargedPhiAtShares loopsCharge loopsShares).gfp ())) := by
  refine ⟨productive_stopOrLoops, isShareProfile_loopsShares, isPositiveCharge_loopsCharge,
    fun _ => Set.toFinite _, not_hasPositiveRuleFloor_loopsCharge,
    not_tendsto_upperSystem_gfp (n := e ()) _ _ (fun _ => le_rfl) fun h => ?_⟩
  have h1 := one_le_gfp_loopsCharge ()
  rw [← h, chargedLfp_loopsCharge] at h1
  exact one_ne_zero (le_antisymm h1 zero_le)

/-- **The bound on the share scale is needed where the greatest fixed point is `⊤`.** On the loop `R
→ ⟨R⟩` at the unit charge and the share `2`, one rule, at every indexing: a charge floor and the
positive rule floor (RF) hold, the share is positive and finite, the share scale is `2`, the
skeleton is not productive, the levels are finite and the greatest fixed point is `⊤`; with every
production kept the upper system does not converge to it. -/
theorem witness_loop_upperSystem (e : Unit → ℕ) :
    loop.HasChargeFloor loop.unitCharge ∧ loop.HasPositiveRuleFloor loop.unitCharge twoShares ∧
    loop.IsUnnormalizedShares twoShares ∧ loop.shareScale twoShares () = 2 ∧ ¬ loop.Productive ∧
    (∀ N, {R | e R ≤ N}.Finite) ∧
    (loop.chargedPhiAtShares loop.unitCharge twoShares).gfp = ⊤ ∧
    ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (loop.layerPhiAtShares loop.unitCharge
        (loop.keptShares twoShares fun _ => Set.univ) {R | k.2 < e R} (fun _ => ⊤)) ()) atTop
      (𝓝 ((loop.chargedPhiAtShares loop.unitCharge twoShares).gfp ())) := by
  obtain ⟨-, hRF, -, hm, hfin, hs, hnp, hlim, htop, -⟩ := witness_loop_truncation_ne_gfp e
  refine ⟨⟨1, one_pos, fun _ _ => le_rfl⟩, hRF, hm, hs, hnp, hfin, htop,
    not_tendsto_upperSystem_gfp (n := e ()) _ _ (fun _ => le_rfl) fun h => ?_⟩
  have hle1 := hlim.le ()
  rw [iInf_apply] at hle1
  have h1 : loop.chargedLfp loop.unitCharge twoShares () ≤ 1 :=
    (le_iInf fun _ => chargedLfp_le_lfp_layerPhiAtShares_top _ _ _ ()).trans hle1
  rw [h, htop] at h1
  exact absurd h1 (by simp)

/-- The shares `(0, 2)` on `R → a | ⟨R⟩`: `0` on the stop `a`, `2` on the loop. -/
def zeroTwoShares : ∀ R, MergeWitness.passRule.Production R → ℝ≥0∞ :=
  fun _ b => if b then 2 else 0

/-- **On a productive skeleton with a zero share the bound on the share scale is still needed.** On
`R → a | ⟨R⟩` at the unit charge and the shares `(0, 2)`, one rule, at every indexing: the skeleton
is productive, a charge floor and the positive rule floor (RF) hold, the shares are finite, one of
them zero, the share scale is `2`, the levels are finite and the greatest fixed point is `⊤`; with
every production kept the upper system does not converge to it. -/
theorem witness_passRule_zero_share_upperSystem (e : Unit → ℕ) :
    MergeWitness.passRule.Productive ∧
    MergeWitness.passRule.HasChargeFloor MergeWitness.passRule.unitCharge ∧
    MergeWitness.passRule.HasPositiveRuleFloor MergeWitness.passRule.unitCharge zeroTwoShares ∧
    (∀ R p, zeroTwoShares R p ≠ ⊤) ∧ zeroTwoShares () false = 0 ∧
    MergeWitness.passRule.shareScale zeroTwoShares () = 2 ∧ (∀ N, {R | e R ≤ N}.Finite) ∧
    (MergeWitness.passRule.chargedPhiAtShares MergeWitness.passRule.unitCharge zeroTwoShares).gfp
      = ⊤ ∧
    ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp (MergeWitness.passRule.layerPhiAtShares
        MergeWitness.passRule.unitCharge
        (MergeWitness.passRule.keptShares zeroTwoShares fun _ => Set.univ) {R | k.2 < e R}
        (fun _ => ⊤)) ()) atTop
      (𝓝 ((MergeWitness.passRule.chargedPhiAtShares MergeWitness.passRule.unitCharge
        zeroTwoShares).gfp ())) := by
  have hfl : MergeWitness.passRule.HasChargeFloor MergeWitness.passRule.unitCharge :=
    ⟨1, one_pos, fun _ _ => le_rfl⟩
  have hs : MergeWitness.passRule.shareScale zeroTwoShares () = 2 := by
    change ∑' b : Bool, (if b then (2 : ℝ≥0∞) else 0) = 2
    rw [tsum_bool]
    simp
  have hphi : ∀ x : Unit → ℝ≥0∞, MergeWitness.passRule.chargedPhiAtShares
      MergeWitness.passRule.unitCharge zeroTwoShares x () = (2 / (1 + x ()))⁻¹ := by
    intro x
    rw [chargedPhiAtShares_apply]
    congr 1
    change ∑' b : Bool, _ = _
    rw [tsum_bool]
    simp [zeroTwoShares, prodCharge, unitCharge]
  have h1 : MergeWitness.passRule.chargedLfp MergeWitness.passRule.unitCharge zeroTwoShares ≤
      fun _ => 1 := OrderHom.lfp_le _ fun _ => (hphi _).trans_le <| by
    rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, inv_one]
  have h2 : (MergeWitness.passRule.chargedPhiAtShares MergeWitness.passRule.unitCharge
      zeroTwoShares).gfp = ⊤ :=
    top_le_iff.1 (OrderHom.le_gfp _ fun _ => ((hphi _).trans (by simp)).ge)
  refine ⟨fun _ => .step (G := MergeWitness.passRule) false (by simp), hfl,
    hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor fun _ => by rw [hs]; exact ENNReal.ofNat_ne_top,
    fun _ b => by cases b <;> simp [zeroTwoShares], rfl, hs, fun _ => Set.toFinite _, h2,
    not_tendsto_upperSystem_gfp (n := e ()) _ _ (fun _ => le_rfl) fun h => ?_⟩
  have h3 := h1 ()
  rw [h, h2] at h3
  exact absurd h3 (by simp)

end UpperSystemLimitWitness

end CountableSkeleton

end PricedGrammars
