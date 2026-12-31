/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SolverObjects
public import PricedGrammars.Witness.CountableRuleCutFloorWitness
import PricedGrammars.Countable.RuleTruncationGreatestFixedPoint

/-!
# Witness: the limit of the rule cut depends on the family

On the pass/stop chain with pass charges `c^{−n}` at `c > 2` there are two solved charges at the
ends of an interval. The rule cut tends to the least one along the family that keeps everything from
the start, and to the greatest one along the family that keeps the pass production of `R_n` only
from the stage `n + 1` on. The upper system of the joint bracket tends to the greatest one along
every increasing family of kept sets that exhausts the productions.

## Main results

* `SolvedChargeContinuumWitness.tendsto_chargedLfp_keptShares_depends_on_family` — two increasing
  exhausting families whose cuts, at `c > 2`, tend to different values at `R_0`.
* `SolvedChargeContinuumWitness.not_tendsto_lfp_layerPhiAtShares_keptShares` — at `c > 2`, along
  every increasing exhausting family, the least fixed point of the upper system does not tend to the
  least solved charge at `R_0`.

## Modeling decisions

* The chain is `passChain 1` at the charge `passCharge c` and the share profile `halfShares`; the
  second family is `frontKept`; the rules are indexed by their level.

## Scope

* At `c > 2` the chain has a charge floor at each rule and none for all rules together
  (`SolvedChargeContinuumWitness.not_tendsto_lfp_layerPhiAtShares_keptShares`).

## Tags

countable skeleton, rule cut, rule truncation, witness
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- **The limit of the cut depends on the family**: on the pass/stop chain at `c > 2`, a productive
skeleton at a share profile, the family that keeps every production at every stage and the front
family both increase and exhaust the productions; at `R_0` the first cut tends to the least fixed
point, the second to the greatest, and the two differ. Here the charge is one on `a` and `c^{−n}` on
the pass production of `R_n`, and the shares are equal. -/
theorem tendsto_chargedLfp_keptShares_depends_on_family (hc : 2 < c) :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
      (∀ N N', N ≤ N' → ∀ n, frontKept N n ⊆ frontKept N' n) ∧
      (∀ n p, ∃ N, p ∈ frontKept N n) ∧
      Tendsto (fun _ : ℕ => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares fun _ => Set.univ) 0) atTop
          (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) ∧
      Tendsto (fun N => (passChain 1).chargedLfp (passCharge c)
        ((passChain 1).keptShares halfShares (frontKept N)) 0) atTop
          (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0)) ∧
      (passChain 1).chargedLfp (passCharge c) halfShares 0 <
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp 0 := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, -⟩ := tendsto_gfp_ne_chargedLfp_frontKept hc
  have hk : (passChain 1).keptShares halfShares (fun _ => Set.univ) = halfShares := by
    funext n p
    simp [keptShares_apply]
  exact ⟨h1, h2, h3, h4, by rw [hk]; exact tendsto_const_nhds, h8 0, h7⟩

/-- **The upper system of the joint bracket misses the least solved charge without a charge floor**:
on the pass/stop chain at `c > 2` — productive, at a share profile, with a charge floor at every
rule and none for all rules together — along every family of kept sets increasing and exhausting the
productions, with the rules indexed by their level, the least fixed point of the upper system tends
at every rule to the greatest fixed point, which lies above the least at `R_0`; so it does not tend
to the least there. Here the charge is one on `a` and `c^{−n}` on the pass production of `R_n`, and
the shares are equal. -/
theorem not_tendsto_lfp_layerPhiAtShares_keptShares (hc : 2 < c)
    {A : ℕ → ∀ n, Set ((passChain 1).Production n)}
    (hA : ∀ N N', N ≤ N' → ∀ n, A N n ⊆ A N' n) (hex : ∀ n p, ∃ N, p ∈ A N n) :
    (passChain 1).Productive ∧ (passChain 1).IsShareProfile halfShares ∧
      (passChain 1).HasPerRuleChargeFloor (passCharge c) ∧
      ¬ (passChain 1).HasChargeFloor (passCharge c) ∧
      (∀ n, Tendsto (fun k : ℕ × ℕ => OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares (A k.1)) {n | k.2 < n} fun _ => ⊤) n) atTop
          (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n))) ∧
      ¬ Tendsto (fun k : ℕ × ℕ => OrderHom.lfp ((passChain 1).layerPhiAtShares (passCharge c)
        ((passChain 1).keptShares halfShares (A k.1)) {n | k.2 < n} fun _ => ⊤) 0) atTop
          (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -, -⟩ := tendsto_gfp_ne_chargedLfp_frontKept hc
  have hRF : (passChain 1).HasPositiveRuleFloor (passCharge c) halfShares :=
    h5.hasPositiveRuleFloor_of_isShareProfile h2
  have h := tendsto_lfp_layerPhiAtShares_keptShares_gfp (G := passChain 1) (e := fun n => n)
    hRF (fun n _ => (h2.2 n).le) hA hex (fun N => Set.finite_Iic N)
  exact ⟨h1, h2, h5, h6, h, fun h' => h7.ne (tendsto_nhds_unique h' (h 0))⟩

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
