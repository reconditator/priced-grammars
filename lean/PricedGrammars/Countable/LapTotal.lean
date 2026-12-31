/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LapBlocks

/-!
# The total of the laps, and when the stay row is the conditioned inlined row

Read a linear component `C` of a countable skeleton at its exit rules (the core rule set). The
blocks that end at an exit rule are the laps, rooted at the stays; at a rule `R` of `C` they carry
the total `Σ_{p stay} Q(p|R)·Π_S rm(S)^{c_p(S)}`, the row masses `rm` of the children outside the
exit rules. The stay row at an exit rule followed by the caller's rows gives a lap its block law
over the stay mass `Σ_{p stay} Q(p|R)`; the inlined row conditioned on the laps gives it its block
law over the laps' total. So, where the laps' total is finite and nonzero, the stay row is the
conditioned inlined row exactly when the laps carry the stay mass, which the finishing of the pieces
below the exit rules gives, and which can fail: on a witness with two stays whose side children
finish with masses `0` and `1` (`CountableSkeleton.TwoStaysWitness.stayRow_not_conditioned`).

## Main results

* `CountableSkeleton.tsum_blockLaw_blockMult_ne_zero_eq_tsum_stay` — the laps' total at a rule of
  the component, any row function.
* `CountableSkeleton.blockLaw_update_stayRow_eq_conditioned_iff` — at an exit rule where the laps'
  total is finite and nonzero: the stay row followed by the caller's rows is the inlined row
  conditioned on the laps, at every block, iff the laps carry the stay mass.

## Modeling decisions

* As in `CountableSkeleton.lap_isBlock`: the core rule set is the exit-rule set, linearity is
  the bound on the counts of references into the component, rows are row functions in `[0, ∞]`,
  "conditioned" is the identity between the given rows.

## Scope

The laps' total is stated as a series over the stays; nothing here evaluates the row masses.

## Tags

countable skeleton, component, exit rule, stay, lap, block, stay row, conditioned row
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {R₀ : V}

open Classical in
/-- **The laps' total**: in a linear component, at a rule `R` of it, the blocks of the inlining onto
the exit rules that end at an exit rule carry `Σ_{p stay} Q(p|R)·Π_S rm(S)^{c_p(S)}`, the product
over the children of `p` outside the exit rules; any row function. -/
theorem tsum_blockLaw_blockMult_ne_zero_eq_tsum_stay
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : R ∈ G.component R₀) :
    ∑' blk : G.Block (G.exitRuleSet R₀) R,
        (if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then G.blockLaw Q (G.exitRuleSet R₀) R blk
          else 0) =
      ∑' p, {p : G.Production R | G.IsStay p}.indicator (fun p => Q R p *
        ((G.killedRegion (G.exitRuleSet R₀)).mult R p).prod fun S k =>
          G.rowMass Q (G.exitRuleSet R₀) S ^ k) p := by
  rw [tsum_derivation_eq (G := G.killedRegion (G.exitRuleSet R₀)) R]
  refine tsum_congr fun p => ?_
  by_cases hp : G.IsStay p
  · rw [Set.indicator_of_mem (show p ∈ {p : G.Production R | G.IsStay p} from hp)]
    have h1 : ∀ c, G.blockMult (G.exitRuleSet R₀)
        (.node p (((G.killedRegion (G.exitRuleSet R₀)).childrenEquiv p).symm c)) ≠ 0 :=
      fun c => (blockMult_node_ne_zero_iff_isStay hlin hR p _).mpr hp
    simp only [h1, ne_eq, not_false_eq_true, if_true]
    exact tsum_blockLaw_node Q p
  · rw [Set.indicator_of_notMem (show p ∉ {p : G.Production R | G.IsStay p} from hp)]
    refine ENNReal.tsum_eq_zero.mpr fun c => if_neg ?_
    exact not_not.mpr (by_contra fun h => hp ((blockMult_node_ne_zero_iff_isStay hlin hR p _).mp h))

open Classical in
/-- **The stay row is the conditioned inlined row exactly when the laps carry the stay mass**: in a
linear component, at an exit rule `R` where the laps' total `T` is finite and nonzero, the block
law at the rows with `R`'s row replaced by its stay row equals, at every block, the inlined row
conditioned on the laps (`Q^{V₀}(blk|R)/T` on the laps, `0` elsewhere) iff `T` is the stay mass. -/
theorem blockLaw_update_stayRow_eq_conditioned_iff
    (hlin : ∀ U ∈ G.component R₀, ∀ p : G.Production U,
      ((G.mult U p).filter (· ∈ G.component R₀)).degree ≤ 1)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : R ∈ G.exitRuleSet R₀)
    (hT0 : ∑' blk' : G.Block (G.exitRuleSet R₀) R,
      (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
        G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0) ≠ 0)
    (hTt : ∑' blk' : G.Block (G.exitRuleSet R₀) R,
      (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
        G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0) ≠ ⊤) :
    (∀ blk : G.Block (G.exitRuleSet R₀) R,
      G.blockLaw (Function.update Q R (G.stayRow Q R)) (G.exitRuleSet R₀) R blk =
        if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
          G.blockLaw Q (G.exitRuleSet R₀) R blk /
            ∑' blk' : G.Block (G.exitRuleSet R₀) R,
              (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
                G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0)
        else 0) ↔
      ∑' blk' : G.Block (G.exitRuleSet R₀) R,
        (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then
          G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0) = G.stayMass Q R := by
  set T := ∑' blk' : G.Block (G.exitRuleSet R₀) R,
    (if G.blockMult (G.exitRuleSet R₀) blk' ≠ 0 then G.blockLaw Q (G.exitRuleSet R₀) R blk' else 0)
    with hT
  have hupd : ∀ blk : G.Block (G.exitRuleSet R₀) R,
      G.blockLaw (Function.update Q R (G.stayRow Q R)) (G.exitRuleSet R₀) R blk =
        if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
          G.blockLaw Q (G.exitRuleSet R₀) R blk / G.stayMass Q R else 0 := by
    intro blk
    cases blk with
    | node p ch =>
      rw [blockLaw_update_stayRow_node Q hR p ch]
      exact if_congr (blockMult_node_ne_zero_iff_isStay hlin hR.1 p ch).symm rfl rfl
  constructor
  · intro h
    have hsum : ∑' blk : G.Block (G.exitRuleSet R₀) R,
        (if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
          G.blockLaw Q (G.exitRuleSet R₀) R blk else 0) / G.stayMass Q R =
        ∑' blk : G.Block (G.exitRuleSet R₀) R,
          (if G.blockMult (G.exitRuleSet R₀) blk ≠ 0 then
            G.blockLaw Q (G.exitRuleSet R₀) R blk else 0) / T := by
      refine tsum_congr fun blk => ?_
      have h1 := (hupd blk).symm.trans (h blk)
      split_ifs at h1 ⊢ with hb
      · exact h1
      · rw [ENNReal.zero_div, ENNReal.zero_div]
    simp only [div_eq_mul_inv] at hsum
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← hT,
      ENNReal.mul_inv_cancel hT0 hTt] at hsum
    by_cases hs0 : G.stayMass Q R = 0
    · rw [hs0, ENNReal.inv_zero, ENNReal.mul_top hT0] at hsum
      exact absurd hsum ENNReal.top_ne_one
    by_cases hst : G.stayMass Q R = ⊤
    · rw [hst, ENNReal.inv_top, mul_zero] at hsum
      exact absurd hsum zero_ne_one
    rw [← div_eq_mul_inv, ENNReal.div_eq_one_iff hs0 hst] at hsum
    exact hsum
  · intro h blk
    rw [hupd blk, h]

end CountableSkeleton

end PricedGrammars

end
