/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMergeWitness
public import PricedGrammars.Witness.CountableRuleCutFloorWitness
public import PricedGrammars.Witness.CountableTruncationGreatestFixedPointWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.UpperSystemIterates
import PricedGrammars.Witness.CountablePassChainUniquenessWitness
import PricedGrammars.Witness.CountableRuleTruncationIndexingWitness
import PricedGrammars.Witness.CountableSolvedChargeContinuumFloorWitness

/-!
# Where the upper system's iterates and the truncations miss the least fixed point

The iterates from `⊤` of the upper system of the joint bracket converge to its least fixed point at
shares of share scale at most one, under a charge floor or under the rule floor (RF) with finitely
many rules of index at most `n`
(`CountableSkeleton.tendsto_iterate_top_layerPhiAtShares_keptShares_lfp`). Five grammars show that
no part of this can be dropped. Two further statements are on the pass/stop chain: at the charge
`floorCharge c` and the shares `floorShares c`, `c > 2` (a charge floor, share scale `c/2`), the
cut, the rule truncation and the upper system do not converge to the least fixed point, and at the
charge `passCharge c`, `0 < c ≤ 2`, and the half shares the cut and the rescaled cut converge to it
although at `c > 1` there is no charge floor.

* **Infinitely many rules of index at most `n`, no charge floor.** The pass/stop chain at the charge
  `passCharge c`, `c > 2`, and the half shares, every rule of index `0`: productive, a share
  profile, a positive charge, (RF).
* **Neither (RF) nor a charge floor.** `R → a | ⟨R⟩ | ⟨R⟩ | …`, one rule: productive, a share
  profile, a positive charge.
* **Share scale two.** The loop `R → ⟨R⟩` at the unit charge and the share `2`, one rule: a charge
  floor and (RF); not productive.
* **Share scale three on a productive skeleton with one rule.** `R → a | ⟨R⟩` at the unit charge and
  the shares `(1, 2)`, the kept sets keeping the loop alone at level `0`: a charge floor and (RF).
* **Share scale above one on a productive skeleton, everything kept.** The pass/stop chain at the
  charge `floorCharge c` and the shares `floorShares c`, `c > 2`, every rule of index `0`: a charge
  floor, positive finite shares, share scale `c/2`.

## Main results

* `CountableSkeleton.UpperSystemIteratesWitness.witness_passChain_infinite_level`
* `CountableSkeleton.UpperSystemIteratesWitness.witness_stopOrLoops_no_ruleFloor`
* `CountableSkeleton.UpperSystemIteratesWitness.witness_loop_shareScale_two`
* `CountableSkeleton.UpperSystemIteratesWitness.witness_passRule_shareScale_three`
* `CountableSkeleton.UpperSystemIteratesWitness.witness_passChain_shareScale_gt_one`
* `CountableSkeleton.UpperSystemIteratesWitness.gfp_le_lfp_layerPhiAtShares_keptShares` — on the
  pass/stop chain, at every charge and shares, the least fixed point of a cut or truncation that
  reads no pass production from some level on is at least the greatest fixed point.
* `CountableSkeleton.UpperSystemIteratesWitness.witness_passChain_shareScale_gt_one_truncations` —
  under a charge floor at share scale `c/2`, `c > 2`, the cut, the rule truncation and the upper
  system do not converge to `Γ̄` at `R_0`.
* `CountableSkeleton.UpperSystemIteratesWitness.witness_passChain_cuts_tendsto_chargedLfp` — at
  `0 < c ≤ 2` the cut and the rescaled cut of the pass/stop chain, at the charge `passCharge c` and
  the half shares, converge to `Γ̄` at every rule.

## Modeling decisions

* Where the kept sets are the whole rows, the upper system is the charged operator with the late
  rules held at `⊤`; with every rule of index at most `n` nothing is held, and it is the charged
  operator.
* On a skeleton with one rule, `e () ≤ n` says that the rule is released.

## Scope

This module is a witness: hand-built skeletons; nothing here is a result about every admissible
grammar. What the cut and the truncations converge to at share scale above one is not stated.

## Tags

witness, countable skeleton, joint bracket, iterates, greatest fixed point, rule floor, share scale
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UpperSystemIteratesWitness

open SolvedChargeContinuumWitness TruncationGreatestFixedPointWitness
  LocalExtinctionCertificateWitness

/-- With everything kept and every rule of index at most `n`, the iterates from `⊤` miss the upper
system's least fixed point at any rule where the least and the greatest fixed point of the charged
operator differ. -/
theorem not_tendsto_of_chargedLfp_ne_gfp {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) {e : V → ℕ} {n : ℕ}
    (he : ∀ R, e R ≤ n) {R : V}
    (h : G.chargedLfp γ m R ≠ (G.chargedPhiAtShares γ m).gfp R) :
    ¬ Tendsto (fun j => (G.layerPhiAtShares γ (G.keptShares m fun _ => Set.univ) {R | n < e R}
        (fun _ => ⊤))^[j] ⊤ R) atTop
      (𝓝 (OrderHom.lfp (G.layerPhiAtShares γ (G.keptShares m fun _ => Set.univ) {R | n < e R}
        (fun _ => ⊤)) R)) := by
  refine not_tendsto_iterate_top_layerPhiAtShares_lfp _ _ _ _ ?_
  have hF : {R | n < e R} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun S => not_lt.2 (he S)
  have hkept : G.keptShares m (fun _ => Set.univ) = m := by
    ext
    simp [keptShares_apply]
  rw [hF, hkept, layerPhiAtShares_empty_top]
  exact h

/-- **Finitely many rules of index at most `n` are needed where there is no charge floor.** On the
pass/stop chain at the charge `passCharge c` with `c > 2` and the half shares, everything kept and
every rule of index `0`: the skeleton is productive, the shares a share profile, the charge is
positive, the positive rule floor (RF) holds, there is no charge floor, and at every `n` infinitely
many rules have index at most `n`; at `R_0` the iterates of the upper system from `⊤` do not
converge to its least fixed point. -/
theorem witness_passChain_infinite_level {c : ℝ≥0} (hc : 2 < c) (n : ℕ) :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
    (passChain 1).IsPositiveCharge (passCharge c) ∧
    (passChain 1).HasPositiveRuleFloor (passCharge c) halfShares ∧
    ¬ (passChain 1).HasChargeFloor (passCharge c) ∧
    ¬ {R : ℕ | (fun _ => 0 : ℕ → ℕ) R ≤ n}.Finite ∧
    ¬ Tendsto (fun j => ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares fun _ => Set.univ)
        {R | n < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤))^[j] ⊤ 0) atTop
      (𝓝 (OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares fun _ => Set.univ)
        {R | n < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤)) 0)) := by
  have hc0 : c ≠ 0 := (bot_le.trans_lt hc).ne'
  refine ⟨productive_passChain, isShareProfile_halfShares, passCharge_pos hc0,
    hasPositiveRuleFloor hc0,
    SolvedChargeContinuumWitness.not_hasChargeFloor (one_lt_two.trans hc) 1, fun h => ?_,
    not_tendsto_of_chargedLfp_ne_gfp _ _ (fun _ => Nat.zero_le n)
      (chargedLfp_zero_lt_gfp_zero (bs := 1) (by simpa using hc) one_ne_zero).ne⟩
  exact Set.infinite_univ (by simpa using h)

/-- **The rule floor (RF) is needed where there is no charge floor.** On
`R → a | ⟨R⟩ | ⟨R⟩ | …` at the charge `loopsCharge` and the shares `loopsShares`, one rule, of index
at most `n`, everything kept: the skeleton is productive, the shares a share profile, the charge is
positive, neither (RF) nor a charge floor holds, and the iterates of the upper system from `⊤` do
not converge to its least fixed point. -/
theorem witness_stopOrLoops_no_ruleFloor (e : Unit → ℕ) {n : ℕ} (hn : e () ≤ n) :
    stopOrLoops.Productive ∧ stopOrLoops.IsShareProfile loopsShares ∧
    stopOrLoops.IsPositiveCharge loopsCharge ∧
    ¬ stopOrLoops.HasPositiveRuleFloor loopsCharge loopsShares ∧
    ¬ stopOrLoops.HasChargeFloor loopsCharge ∧
    ¬ Tendsto (fun j => (stopOrLoops.layerPhiAtShares loopsCharge
        (stopOrLoops.keptShares loopsShares fun _ => Set.univ)
        {R | n < e R} (fun _ => ⊤))^[j] ⊤ ()) atTop
      (𝓝 (OrderHom.lfp (stopOrLoops.layerPhiAtShares loopsCharge
        (stopOrLoops.keptShares loopsShares fun _ => Set.univ)
        {R | n < e R} (fun _ => ⊤)) ())) := by
  refine ⟨productive_stopOrLoops, isShareProfile_loopsShares, isPositiveCharge_loopsCharge,
    not_hasPositiveRuleFloor_loopsCharge, fun hfl => not_hasPositiveRuleFloor_loopsCharge ?_,
    not_tendsto_of_chargedLfp_ne_gfp _ _ (fun _ => hn) fun h => ?_⟩
  · exact hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor fun R =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (isShareProfile_loopsShares.2 R).le
  · have h1 := one_le_gfp_loopsCharge ()
    rw [← h, chargedLfp_loopsCharge] at h1
    exact one_ne_zero (le_antisymm h1 zero_le)

/-- **Share scale at most one is needed**, under a charge floor and under the positive rule floor
(RF) alike. On the loop `R → ⟨R⟩` at the unit charge and the share `2`, one rule, of index at most
`n`, everything kept: a charge floor and (RF) hold, the shares are positive and finite, the share
scale is `2`, the skeleton is not productive, and the iterates of the upper system from `⊤` do not
converge to its least fixed point. -/
theorem witness_loop_shareScale_two (e : Unit → ℕ) {n : ℕ} (hn : e () ≤ n) :
    loop.HasChargeFloor loop.unitCharge ∧ loop.HasPositiveRuleFloor loop.unitCharge twoShares ∧
    loop.IsUnnormalizedShares twoShares ∧ loop.shareScale twoShares () = 2 ∧ ¬ loop.Productive ∧
    ¬ Tendsto (fun j => (loop.layerPhiAtShares loop.unitCharge
        (loop.keptShares twoShares fun _ => Set.univ) {R | n < e R} (fun _ => ⊤))^[j] ⊤ ()) atTop
      (𝓝 (OrderHom.lfp (loop.layerPhiAtShares loop.unitCharge
        (loop.keptShares twoShares fun _ => Set.univ) {R | n < e R} (fun _ => ⊤)) ())) := by
  obtain ⟨_, hRF, _, hm, _, hs, hnp, _, _, hne⟩ := witness_loop_truncation_ne_gfp fun _ => 0
  refine ⟨⟨1, one_pos, fun _ _ => le_rfl⟩, hRF, hm, hs, hnp,
    not_tendsto_of_chargedLfp_ne_gfp _ _ (fun _ => hn) fun h => hne ?_⟩
  rw [RuleTruncationIndexingWitness.iInf_lfp_layerPhiAtShares_const_zero]
  exact funext fun _ => h

/-- At `c > 2` the least fixed point of the pass/stop chain at the charge `floorCharge c` and the
shares `floorShares c` (a charge floor, share scale `c/2`) lies strictly below the greatest at
`R_0`. -/
theorem chargedLfp_lt_gfp_floor {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).chargedLfp (floorCharge c) (floorShares c) 0 <
      ((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)).gfp 0 := by
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  refine lt_of_le_of_lt ?_ (iSup_iterate_zero_lt_iInf_iterate_top_and_structuralBound_floor hc).1
  rw [chargedLfp_eq_iSup_iterate, iSup_apply]
  exact (hasChargeFloor_floorCharge hc).hasPerRuleChargeFloor.hasPositiveRuleFloor fun R => by
    rw [shareScale_floorShares hc]
    exact ENNReal.ofReal_ne_top

/-- **Share scale at most one is needed on a productive skeleton under a charge floor.** On the
pass/stop chain at the charge `floorCharge c` and the shares `floorShares c`, `c > 2`, everything
kept and every rule of index `0`: the skeleton is productive, there is a charge floor, the shares
are positive and finite, the share scale is `c/2` at every rule, and at `R_0` the iterates of the
upper system from `⊤` do not converge to its least fixed point. -/
theorem witness_passChain_shareScale_gt_one {c : ℝ≥0} (hc : 2 < c) (n : ℕ) :
    (passChain 1).Productive ∧ (passChain 1).HasChargeFloor (floorCharge c) ∧
    (passChain 1).IsUnnormalizedShares (floorShares c) ∧
    (∀ R : ℕ, (passChain 1).shareScale (floorShares c) R = ENNReal.ofReal ((c : ℝ) / 2)) ∧
    ¬ Tendsto (fun j => ((passChain 1).layerPhiAtShares (floorCharge c)
        ((passChain 1).keptShares (floorShares c) fun _ => Set.univ)
        {R | n < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤))^[j] ⊤ 0) atTop
      (𝓝 (OrderHom.lfp ((passChain 1).layerPhiAtShares (floorCharge c)
        ((passChain 1).keptShares (floorShares c) fun _ => Set.univ)
        {R | n < (fun _ => 0 : ℕ → ℕ) R} (fun _ => ⊤)) 0)) := by
  refine ⟨productive_passChain, hasChargeFloor_floorCharge hc,
    fun n b => floorShares_pos_ne_top hc n b, shareScale_floorShares hc,
    not_tendsto_of_chargedLfp_ne_gfp _ _ (fun _ => Nat.zero_le n) (chargedLfp_lt_gfp_floor hc).ne⟩

/-- On the pass/stop chain, at every charge and shares: if from some level on every rule is held at
`⊤` or does not keep its pass production, the least fixed point of the layer at the kept shares is
at least the greatest fixed point of the charged operator. -/
theorem gfp_le_lfp_layerPhiAtShares_keptShares (γ : ℕ → Bool → ℝ≥0) (m : ℕ → Bool → ℝ≥0∞)
    (A : ∀ n, Set ((passChain 1).Production n)) (F : Set ℕ) (N : ℕ)
    (hN : ∀ n, N ≤ n → n ∈ F ∨ true ∉ A n) :
    ((passChain 1).chargedPhiAtShares γ m).gfp ≤
      OrderHom.lfp ((passChain 1).layerPhiAtShares γ ((passChain 1).keptShares m A) F
        (fun _ => ⊤)) := by
  classical
  set L := (passChain 1).layerPhiAtShares γ ((passChain 1).keptShares m A) F (fun _ => ⊤) with hL
  set y := OrderHom.lfp L with hy
  set z := ((passChain 1).chargedPhiAtShares γ m).gfp with hz
  have hzfix : (passChain 1).chargedPhiAtShares γ m z = z := OrderHom.map_gfp _
  have hyfix : L y = y := OrderHom.map_lfp L
  have hstep : ∀ n, (true ∉ A n ∨ z (n + 1) ≤ y (n + 1)) → z n ≤ y n := by
    intro n hn
    by_cases hF : n ∈ F
    · rw [← hyfix, hL, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ hF]
      exact le_top
    · rw [← hzfix, ← hyfix, hL, layerPhiAtShares_apply, Set.piecewise_eq_of_notMem _ _ _ hF,
        chain_chargedPhiAtShares_apply, chain_chargedPhiAtShares_apply, chainPricingStep,
        chainPricingStep, tsum_bool, tsum_bool]
      have hle : y (n + 1) ≤ F.piecewise (fun _ => ⊤) y (n + 1) := by
        by_cases h : n + 1 ∈ F <;> simp [Set.piecewise, h]
      refine ENNReal.inv_le_inv.2 (add_le_add ?_ ?_)
      · simpa using ENNReal.div_le_div_right (keptShares_le m A n false) _
      · rcases hn with hn | hn
        · simp [keptShares_apply, hn]
        · refine ENNReal.div_le_div (keptShares_le m A n true) ?_
          gcongr
          exact hn.trans hle
  have key : ∀ d n, N ≤ n + d → z n ≤ y n := by
    intro d
    induction d with
    | zero =>
      intro n hn
      rcases hN n hn with h | h
      · rw [← hyfix, hL, layerPhiAtShares_apply, Set.piecewise_eq_of_mem _ _ _ h]
        exact le_top
      · exact hstep n (Or.inl h)
    | succ d ih => exact fun n hn => hstep n (Or.inr (ih (n + 1) (by omega)))
  exact fun n => key N n (by omega)

/-- **Share scale at most one is needed for the convergence of the cut, of the rule truncation and
of the upper system** under a charge floor. On the pass/stop chain at the charge `floorCharge c` and
the shares `floorShares c`, `c > 2`: the skeleton is productive, there is a charge floor, the shares
are positive and finite, the share scale is `c/2` at every rule, the front kept sets increase and
exhaust every row; and at `R_0`, for the indexing by level, none of the three least fixed points
converges to `Γ̄`. -/
theorem witness_passChain_shareScale_gt_one_truncations {c : ℝ≥0} (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).HasChargeFloor (floorCharge c) ∧
    (passChain 1).IsUnnormalizedShares (floorShares c) ∧
    (∀ R : ℕ, (passChain 1).shareScale (floorShares c) R = ENNReal.ofReal ((c : ℝ) / 2)) ∧
    (∀ N N', N ≤ N' → ∀ n, frontKept N n ⊆ frontKept N' n) ∧
    (∀ n (p : (passChain 1).Production n), ∃ N, p ∈ frontKept N n) ∧
    ¬ Tendsto (fun N => (passChain 1).chargedLfp (floorCharge c)
        ((passChain 1).keptShares (floorShares c) (frontKept N)) 0) atTop
      (𝓝 ((passChain 1).chargedLfp (floorCharge c) (floorShares c) 0)) ∧
    ¬ Tendsto (fun N => OrderHom.lfp ((passChain 1).layerPhiAtShares (floorCharge c)
        (floorShares c) {R | N < R} (fun _ => ⊤)) 0) atTop
      (𝓝 ((passChain 1).chargedLfp (floorCharge c) (floorShares c) 0)) ∧
    ¬ Tendsto (fun q : ℕ × ℕ => OrderHom.lfp ((passChain 1).layerPhiAtShares (floorCharge c)
        ((passChain 1).keptShares (floorShares c) (frontKept q.1)) {R | q.2 < R}
        (fun _ => ⊤)) 0) atTop
      (𝓝 ((passChain 1).chargedLfp (floorCharge c) (floorShares c) 0)) := by
  have hlt := chargedLfp_lt_gfp_floor hc
  have hmiss : ∀ {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (f : ι → ℝ≥0∞),
      (∀ i, ((passChain 1).chargedPhiAtShares (floorCharge c) (floorShares c)).gfp 0 ≤ f i) →
      ¬ Tendsto f atTop (𝓝 ((passChain 1).chargedLfp (floorCharge c) (floorShares c) 0)) :=
    fun f hf ht => (ge_of_tendsto' ht hf).not_gt hlt
  have hfront : ∀ N n, N ≤ n → true ∉ frontKept N n := fun N n h => by
    simp [frontKept, Nat.not_lt.mpr h]
  refine ⟨productive_passChain, hasChargeFloor_floorCharge hc,
    fun n b => floorShares_pos_ne_top hc n b, shareScale_floorShares hc, frontKept_mono,
    frontKept_exhaust, hmiss _ fun N => ?_, hmiss _ fun N => ?_, hmiss _ fun q => ?_⟩
  · have h := gfp_le_lfp_layerPhiAtShares_keptShares (floorCharge c) (floorShares c) (frontKept N)
      ∅ N (fun n hn => Or.inr (hfront N n hn)) 0
    rwa [layerPhiAtShares_empty_top] at h
  · have h := gfp_le_lfp_layerPhiAtShares_keptShares (floorCharge c) (floorShares c)
      (fun _ => Set.univ) {R | N < R} (N + 1) (fun n hn => Or.inl hn) 0
    have hkept : (passChain 1).keptShares (floorShares c) (fun _ => Set.univ) = floorShares c := by
      ext
      simp [keptShares_apply]
    rwa [hkept] at h
  · exact gfp_le_lfp_layerPhiAtShares_keptShares (floorCharge c) (floorShares c) (frontKept q.1)
      {R | q.2 < R} q.1 (fun n hn => Or.inr (hfront q.1 n hn)) 0

/-- The shares `(1, 2)` on `R → a | ⟨R⟩`: `1` on the stop `a`, `2` on the loop. -/
def oneTwoShares : ∀ R, MergeWitness.passRule.Production R → ℝ≥0∞ := fun _ b => if b then 2 else 1

/-- The kept sets that keep the loop alone at level `0` and the whole row from level `1` on. -/
def loopFirst (N : ℕ) : ∀ R, Set (MergeWitness.passRule.Production R) :=
  fun _ => if N = 0 then {true} else Set.univ

/-- **Share scale at most one is needed on a productive skeleton with finitely many rules**, under a
charge floor and under the positive rule floor (RF) alike. On `R → a | ⟨R⟩` at the unit charge and
the shares `(1, 2)`, with kept sets that increase and exhaust the row and keep the loop alone at
level `0`, the rule of index at most `n`: the skeleton is productive, a charge floor and (RF) hold,
the shares are positive and finite, the share scale is `3`, and at level `0` the iterates of the
upper system from `⊤` do not converge to its least fixed point. -/
theorem witness_passRule_shareScale_three (e : Unit → ℕ) {n : ℕ} (hn : e () ≤ n) :
    MergeWitness.passRule.Productive ∧
    MergeWitness.passRule.HasChargeFloor MergeWitness.passRule.unitCharge ∧
    MergeWitness.passRule.HasPositiveRuleFloor MergeWitness.passRule.unitCharge oneTwoShares ∧
    MergeWitness.passRule.IsUnnormalizedShares oneTwoShares ∧
    MergeWitness.passRule.shareScale oneTwoShares () = 3 ∧
    (∀ N N', N ≤ N' → ∀ R, loopFirst N R ⊆ loopFirst N' R) ∧
    (∀ R (p : MergeWitness.passRule.Production R), ∃ N, p ∈ loopFirst N R) ∧
    ¬ Tendsto (fun j => (MergeWitness.passRule.layerPhiAtShares MergeWitness.passRule.unitCharge
        (MergeWitness.passRule.keptShares oneTwoShares (loopFirst 0)) {R | n < e R}
        (fun _ => ⊤))^[j] ⊤ ()) atTop
      (𝓝 (OrderHom.lfp (MergeWitness.passRule.layerPhiAtShares MergeWitness.passRule.unitCharge
        (MergeWitness.passRule.keptShares oneTwoShares (loopFirst 0)) {R | n < e R}
        (fun _ => ⊤)) ())) := by
  have hfl : MergeWitness.passRule.HasChargeFloor MergeWitness.passRule.unitCharge :=
    ⟨1, one_pos, fun _ _ => le_rfl⟩
  have hs : MergeWitness.passRule.shareScale oneTwoShares () = 3 := by
    change ∑' b : Bool, (if b then (2 : ℝ≥0∞) else 1) = 3
    rw [tsum_bool]
    norm_num
  have hF : {R | n < e R} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ => not_lt.2 hn
  have hphi : ∀ x : Unit → ℝ≥0∞, MergeWitness.passRule.chargedPhiAtShares
      MergeWitness.passRule.unitCharge
      (MergeWitness.passRule.keptShares oneTwoShares (loopFirst 0)) x () = (2 / (1 + x ()))⁻¹ := by
    intro x
    rw [chargedPhiAtShares_apply]
    congr 1
    change ∑' b : Bool, _ = _
    rw [tsum_bool]
    simp [keptShares_apply, loopFirst, oneTwoShares, prodCharge, unitCharge]
  refine ⟨fun _ => .step (G := MergeWitness.passRule) false (by simp), hfl,
    hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor fun _ => by rw [hs]; exact ENNReal.ofNat_ne_top,
    fun _ b => by cases b <;> simp [oneTwoShares], hs, fun N N' h _ => ?_, fun _ p => ⟨1, ?_⟩,
    not_tendsto_iterate_top_layerPhiAtShares_lfp _ _ _ _ ?_⟩
  · unfold loopFirst
    split_ifs with h1 h2 <;> first | exact le_rfl | exact Set.subset_univ _ | omega
  · simp [loopFirst]
  · rw [hF, layerPhiAtShares_empty_top]
    have h1 : OrderHom.lfp (MergeWitness.passRule.chargedPhiAtShares
        MergeWitness.passRule.unitCharge
        (MergeWitness.passRule.keptShares oneTwoShares (loopFirst 0))) ≤ fun _ => 1 :=
      OrderHom.lfp_le _ fun _ => (hphi _).trans_le <| by
        rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, inv_one]
    have h2 : (fun _ => ⊤) ≤ OrderHom.gfp (MergeWitness.passRule.chargedPhiAtShares
        MergeWitness.passRule.unitCharge
        (MergeWitness.passRule.keptShares oneTwoShares (loopFirst 0))) :=
      OrderHom.le_gfp _ fun _ => ((hphi _).trans (by simp)).ge
    exact ((h1 ()).trans_lt (ENNReal.one_lt_top.trans_le (h2 ()))).ne

/-- **The cut and the rescaled cut of the pass/stop chain at `c ≤ 2`.** At `0 < c ≤ 2`, with the
charge `passCharge c`, the half shares and the kept sets `frontKept N`, the least fixed points at
the kept shares, and at the kept shares divided by their share scale, converge to `Γ̄` at every
rule. At `1 < c` there is no charge floor (`SolvedChargeContinuumWitness.not_hasChargeFloor`). -/
theorem witness_passChain_cuts_tendsto_chargedLfp {c : ℝ≥0} (hc : c ≠ 0) (hc2 : c ≤ 2) (n : ℕ) :
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares (frontKept N)) n) atTop
      (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares n)) ∧
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        (fun R p => (passChain 1).keptShares halfShares (frontKept N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares (frontKept N)) R) n) atTop
      (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares n)) := by
  rw [(chargedLfp_eq_gfp_iff (bs := 1) hc one_ne_zero).2 (by simpa using hc2)]
  exact ⟨tendsto_chargedLfp_keptShares_frontKept hc n, tendsto_chargedLfp_rescaled_frontKept hc n⟩

end UpperSystemIteratesWitness

end CountableSkeleton

end PricedGrammars
