/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.FlatLaw
public import PricedGrammars.Witness.CountableLeastFixedPointWitness
import PricedGrammars.Witness.CountableSizeSplitWitness

/-!
# Infinitely many derivations of one size separate the singular point from the census growth

On the one rule with infinitely many terminal productions, every derivation has size one and there
are infinitely many. The counting series is infinite at every `x ≠ 0`, so its singular point is `0`,
while the census growth reads the tail of the sizes, where there is no derivation, and is `−∞`. So
`x_G = e^{−b}` fails: the finiteness hypothesis of
`CountableSkeleton.flatSingularPoint_eq_exp_neg_censusGrowth` is needed.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.flatSingularPoint_censusGrowth_terminalSkeleton` —
  `x_G = 0` and `b = −∞` at any rows, and `x_G ≠ exp (−b)`.

## Modeling decisions

* The skeleton is `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton`.

## Scope

A witness: one skeleton with one rule.

## Tags

witness, census, counting series, singular point, infinitely many productions
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **The singular point and the census growth of the terminal rule**: `x_G = 0` and `b = −∞` at any
rows, so `x_G` is not `exp (−b)`. -/
theorem flatSingularPoint_censusGrowth_terminalSkeleton
    (P : ∀ R, terminalSkeleton.Production R → ℝ≥0∞) :
    terminalSkeleton.flatSingularPoint () = 0 ∧ terminalSkeleton.censusGrowth P () = ⊥ ∧
      terminalSkeleton.flatSingularPoint () ≠
        EReal.exp (-terminalSkeleton.censusGrowth P ()) := by
  have hb : terminalSkeleton.censusGrowth P () = ⊥ := by
    have h : (fun n => terminalSkeleton.strataSum P () n 0) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop 1] with n hn
      simp [strataSum, terminalSkeleton_nodeCount, hn.ne]
    rw [censusGrowth, pressure, ExpGrowth.expGrowthSup_congr h, ExpGrowth.expGrowthSup_zero]
  have hx : terminalSkeleton.flatSingularPoint () = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine iSup₂_le fun x hx => ?_
    by_contra hne
    have hx0 : x ≠ 0 := fun h => hne (h ▸ le_rfl)
    apply hx
    have hinj : Function.Injective fun p : ℕ => (Derivation.node (G := terminalSkeleton)
        (R := ()) p (fun S i => absurd i.2 (by simp))) := by
      intro a b hab
      injection hab
    rw [countingSeries_eq_tsum]
    refine top_unique ?_
    have : Infinite (terminalSkeleton.Derivation ()) := Infinite.of_injective _ hinj
    simp [terminalSkeleton_nodeCount, ENNReal.tsum_const_eq_top_of_ne_zero hx0]
  refine ⟨hx, hb, ?_⟩
  rw [hx, hb, EReal.neg_bot, EReal.exp_top]
  exact ENNReal.zero_ne_top

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars
