/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Witness.CountableChainWitness
public import PricedGrammars.Witness.CountableMergeWitness
import PricedGrammars.Countable.DepthUnrolledLumping

/-!
# The inexact pass/stop chain is the unrolling of one loop

The one-rule skeleton `R → a | ⟨R⟩` unrolled by depth without a bound
(`CountableSkeleton.depthUnrolled`) has the copies `(R, k)`, each with `a` and a reference to
`(R, k + 1)`: it is the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` with `n = k`
(`CountableSkeleton.passStop`). Forgetting the rule (a bijection of the copies onto `ℕ`) is a
pricing lumping onto the chain at the unit charge, at the depth-dependent profile that reads the
chain's inexact shares at each depth. So the unrolling is inexact there: the unrolling of a finite
skeleton, exact at a positive charge at every depth-independent share profile
(`CountableSkeleton.isExactProfile_depthUnrolled_of_isPositiveCharge`), is inexact at a
depth-dependent one.

## Main definitions

* `CountableSkeleton.LoopUnrollingWitness.loop` — the one-rule skeleton `R → a | ⟨R⟩`.
* `CountableSkeleton.LoopUnrollingWitness.depthShares` — the chain's shares read at each depth.

## Main results

* `CountableSkeleton.LoopUnrollingWitness.depthUnrolled_loop_mult_mapDomain` — forgetting the rule
  sends the references of a copy to the chain's references.
* `CountableSkeleton.LoopUnrollingWitness.isPricingLumpingOf_passStop` — the unrolled loop lumps
  onto the chain along the depth, at the unit charge and the depth-dependent profile.
* `CountableSkeleton.LoopUnrollingWitness.not_isExactProfile_depthShares` — the unrolled loop is
  inexact at that profile.

## Modeling decisions

* Productions are `Bool` (`false` is `a`, `true` the reference), as in the chain.
* The charge of the unrolling is the dial charge at `𝔰 = 1`, the unit charge at every depth.

## Scope

This module is a witness: one hand-built skeleton; nothing here is a result about every grammar.

## Tags

witness, depth-unrolled skeleton, pass/stop chain, inexact profile, pricing lumping
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LoopUnrollingWitness

open InexactChainWitness

/-- **The one-rule loop** `R → a | ⟨R⟩`: production `false` is the terminal `a`, production `true`
references `R` once; it is the skeleton `CountableSkeleton.MergeWitness.passRule`. -/
abbrev loop : CountableSkeleton Unit := MergeWitness.passRule

/-- **The chain's shares read at each depth** of the unrolled loop. -/
def depthShares : ∀ x, loop.depthUnrolled.Production x → ℝ≥0∞ := fun x b => shares x.2 b

/-- **Forgetting the rule sends the references of a copy to the chain's references.** -/
theorem depthUnrolled_loop_mult_mapDomain (k : ℕ) (b : Bool) :
    (loop.depthUnrolled.mult ((), k) b).mapDomain Prod.snd = passStop.mult k b := by
  change ((Finsupp.single () b.toNat).embDomain (depthEmbedding (k + 1))).mapDomain Prod.snd =
    Finsupp.single (k + 1) b.toNat
  rw [Finsupp.embDomain_single, Finsupp.mapDomain_single]
  rfl

/-- **The unrolled loop lumps onto the chain**: along the depth, at the unit charge at every depth
and the depth-dependent profile `depthShares`. -/
theorem isPricingLumpingOf_passStop :
    loop.depthUnrolled.IsPricingLumpingOf passStop Prod.snd (fun x p => loop.unitCharge x.1 p)
      depthShares passStop.unitCharge shares := by
  rintro ⟨⟨⟩, k⟩ y
  refine tsum_congr fun b => ?_
  erw [depthUnrolled_loop_mult_mapDomain]
  rfl

/-- **The unrolled loop is inexact at the unit charge and the depth-dependent profile** that reads
the chain's shares at each depth. -/
theorem not_isExactProfile_depthShares :
    ¬ loop.depthUnrolled.IsExactProfile (loop.depthUnrolledCharge loop.unitCharge 1)
      depthShares := by
  rw [depthUnrolledCharge_one]
  exact fun h => not_isExactProfile
    ((isPricingLumpingOf_passStop.isExactProfile_iff fun n => ⟨((), n), rfl⟩).mp h)

end LoopUnrollingWitness

end CountableSkeleton

end PricedGrammars

end
