/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.GrowGrammar
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GrowGrammarLimit

/-!
# At share scale at most one the grow grammars never exceed the iterates from infinity

On a countable skeleton, at shares of share scale at most one at every rule and at any charge,
the grow value `z_n(R)` (the least fixed point of the grow grammar at a copy of `R` with `n`
levels left) is at most `Φ^n(∞)(R)`, the `n`-th iterate from `∞` of the charged operator `Φ` of
the skeleton at the shares. Hence the limit superior of the grow values, and of the least fixed
points of the grow grammars at a start copy as the cap grows, is at most the greatest fixed point
of `Φ`. No charge floor, no positive charge and no productive skeleton is assumed.

The reason: a production that the grow grammar drops at level `n + 1` references a rule outside
the `n`-th productive stage, where `Φ^n(∞)` is still `∞`, so the production contributes nothing to
`Φ^{n+1}(∞)` either; and the kept shares rescaled to share scale one are at least the shares, which
only lowers the harmonic mean.

## Main results

* `CountableSkeleton.iterate_top_eq_top_of_not_mem_prodStage` — `Φ^n(∞)(S) = ∞` at every rule
  outside the `n`-th productive stage; any charge, any shares.
* `CountableSkeleton.growValue_le_iterate_top` — `z_n ≤ Φ^n(∞)` at every level, at shares of
  share scale at most one at every rule; any charge.
* `CountableSkeleton.chargedLfp_growGrammar_le_iterate_top` — the least fixed point of the grow
  grammar at the cap `K`, at the copy `(R, d)`, is at most `Φ^{K−d}(∞)(R)`.
* `CountableSkeleton.limsup_growValue_le_gfp` — `limsup_n z_n(R)` is at most the greatest fixed
  point at `R`.
* `CountableSkeleton.limsup_chargedLfp_growGrammar_le_gfp` — at a productive start `s`, the limit
  superior of the grow grammars' least fixed points at `(s, 0)` (caps `depth s + K`) is at most the
  greatest fixed point at `s`.

## Modeling decisions

* The grow values and the grow grammar are those of `PricedGrammars/Countable/GrowGrammar.lean`
  (KEEP: kept shares rescaled to share scale one); the iterates from `∞` and the greatest fixed
  point are those of `PricedGrammars/Countable/GreatestFixedPoint.lean`, where the greatest fixed
  point is the infimum of the iterates from `∞` with no hypothesis.
* The share scale enters only through the comparison of the rescaled kept shares with the shares
  (`CountableSkeleton.keptShares_le_growKeptShares`).

## Scope

Only the upper bound. Under a charge floor on a productive skeleton at a share profile the grow
values tend to the least fixed point (`CountableSkeleton.tendsto_growValue`), so there the bound is
not sharp where the two fixed points differ; without a floor the limit can be the greatest fixed
point (`CountableSkeleton.SolvedChargeContinuumWitness.growGrammar_limit_gfp`) or lie strictly
between the two (`CountableSkeleton.VanishingStopGrowWitness.growLimit_strictly_between`). The share
scale at most one at every rule is a hypothesis of every upper bound here. It is needed: on one
terminal production of share two the grow grammars' least fixed points lie above every fixed point
(`PricedGrammars/Witness/CountableDoubledTerminalShareWitness.lean`).

## Tags

countable skeleton, grow grammar, depth limit, greatest fixed point, iterates from infinity
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The iterates from `∞` stay `∞` outside the productive stages**: `Φ^n(∞)(S) = ∞` at every rule
`S` outside the `n`-th productive stage; any charge, any shares. -/
theorem iterate_top_eq_top_of_not_mem_prodStage (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ (n : ℕ) {S : V}, S ∉ G.prodStage n → (⇑(G.chargedPhiAtShares γ m))^[n] ⊤ S = ⊤
  | 0, _, _ => rfl
  | n + 1, S, hS => by
    rw [Function.iterate_succ_apply', chargedPhiAtShares_apply, ENNReal.inv_eq_top,
      ENNReal.tsum_eq_zero]
    intro p
    have hp : ∃ T, G.mult S p T ≠ 0 ∧ T ∉ G.prodStage n := by
      by_contra h
      push Not at h
      exact hS (G.mem_prodStage_succ.mpr ⟨p, h⟩)
    obtain ⟨T, hT, hTn⟩ := hp
    have htop : G.prodCharge γ ((⇑(G.chargedPhiAtShares γ m))^[n] ⊤) p = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (le_add_self.trans_eq (prodCharge_eq_tsum γ _ p).symm))
      refine le_trans ?_ (ENNReal.le_tsum T)
      rw [iterate_top_eq_top_of_not_mem_prodStage γ m n hTn,
        ENNReal.mul_top (by exact_mod_cast hT)]
    rw [htop, ENNReal.div_top]

/-- A production not kept at level `n + 1` has a reference outside the `n`-th productive stage. -/
theorem exists_not_mem_prodStage_of_not_isGrowKept {n : ℕ} {R : V} {p : G.Production R}
    (hp : ¬ G.IsGrowKept (n + 1) p) : ∃ T, G.mult R p T ≠ 0 ∧ T ∉ G.prodStage n := by
  by_contra h
  push Not at h
  refine hp fun T hT => ⟨G.isProductive_of_mem_prodStage (h T hT), ?_⟩
  exact Nat.lt_succ_of_le (G.depth_le (h T hT))

/-- **The grow values never exceed the iterates from `∞`**: `z_n ≤ Φ^n(∞)` at every level, at
shares of share scale at most one at every rule; any charge, no productive skeleton. -/
theorem growValue_le_iterate_top (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : ∀ R, G.shareScale sp R ≤ 1) :
    ∀ n, G.growValue γ sp n ≤ (⇑(G.chargedPhiAtShares γ sp))^[n] ⊤
  | 0 => le_top
  | n + 1 => fun R => by
    have ih := growValue_le_iterate_top γ hsp n
    rw [growValue_succ, Function.iterate_succ_apply', chargedPhiAtShares_apply,
      chargedPhiAtShares_apply]
    refine ENNReal.inv_le_inv.mpr (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hp : G.IsGrowKept (n + 1) p
    · have hk := keptShares_le_growKeptShares hsp (n + 1) R p
      rw [keptShares_apply, Set.indicator_of_mem (show p ∈ {p | G.IsGrowKept (n + 1) p}
        from hp)] at hk
      exact ENNReal.div_le_div hk (prodCharge_mono γ ih p)
    · obtain ⟨T, hT, hTn⟩ := exists_not_mem_prodStage_of_not_isGrowKept hp
      have htop : G.prodCharge γ ((⇑(G.chargedPhiAtShares γ sp))^[n] ⊤) p = ⊤ := by
        refine top_le_iff.1 (le_trans ?_ (le_add_self.trans_eq (prodCharge_eq_tsum γ _ p).symm))
        refine le_trans ?_ (ENNReal.le_tsum T)
        rw [iterate_top_eq_top_of_not_mem_prodStage γ sp n hTn,
          ENNReal.mul_top (by exact_mod_cast hT)]
      rw [htop, ENNReal.div_top]
      exact zero_le

/-- **The grow grammar's least fixed point is at most the iterate from `∞`**: at the cap `K`, at
the copy `(R, d)`, at most `Φ^{K−d}(∞)(R)`, at shares of share scale at most one; any charge. -/
theorem chargedLfp_growGrammar_le_iterate_top (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : ∀ R, G.shareScale sp R ≤ 1) {K : ℕ}
    (x : G.GrowRule K) :
    (G.growGrammar K).chargedLfp (G.growCharge K γ) (G.growShares K sp) x ≤
      (⇑(G.chargedPhiAtShares γ sp))^[K - x.1.2] ⊤ x.1.1 := by
  rw [chargedLfp_growGrammar]
  exact growValue_le_iterate_top γ hsp _ _

/-- **The limit superior of the grow values is at most the greatest fixed point**, at shares of
share scale at most one at every rule; any charge, no charge floor, no productive skeleton. -/
theorem limsup_growValue_le_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : ∀ R, G.shareScale sp R ≤ 1) (R : V) :
    limsup (fun n => G.growValue γ sp n R) atTop ≤
      OrderHom.gfp (G.chargedPhiAtShares γ sp) R := by
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  refine le_iInf fun N => limsup_le_of_le (by isBoundedDefault)
    (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  exact (growValue_le_iterate_top γ hsp n R).trans (antitone_iterate_top γ sp hn R)

/-- **The limit superior of the grow grammars is at most the greatest fixed point**: at a
productive start `s`, the least fixed points of the grow grammars at `(s, 0)`, at the caps
`depth s + K`, have limit superior at most the greatest fixed point at `s`; shares of share scale
at most one at every rule, any charge, no charge floor. -/
theorem limsup_chargedLfp_growGrammar_le_gfp (γ : ∀ R, G.Production R → ℝ≥0)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : ∀ R, G.shareScale sp R ≤ 1) {s : V}
    (hs : G.IsProductive s) :
    limsup (fun K => (G.growGrammar (G.depth s + K)).chargedLfp
      (G.growCharge (G.depth s + K) γ) (G.growShares (G.depth s + K) sp)
        ⟨(s, 0), hs, by simp⟩) atTop ≤ OrderHom.gfp (G.chargedPhiAtShares γ sp) s := by
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  refine le_iInf fun N => limsup_le_of_le (by isBoundedDefault)
    (eventually_atTop.mpr ⟨N, fun K hK => ?_⟩)
  refine (chargedLfp_growGrammar_le_iterate_top γ hsp _).trans
    (antitone_iterate_top γ sp ?_ s)
  simp only
  omega

end CountableSkeleton

end PricedGrammars

end
