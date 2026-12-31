/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.FlowsAndUses

/-!
# The tree-law expected uses of a law as a count vector

The expected uses of a law under its tree law from a start are the tree-law visitation times the
rows. Read as a count vector they have the visitation as rule totals, conserve flow with root mass
one at the start, and have the rows of the law as count frequencies wherever the visitation is
positive and finite.

## Main results

* `CountableSkeleton.ruleMass_and_countFreq_treeLawVisitation_mul` — the rule totals, the flow, the
  count frequencies, and the visitation as a least solution.

## Modeling decisions

* The start is any rule; values lie in `[0, ∞]`. A count frequency at a rule of zero or infinite
  total is `0` by the convention of `CountableSkeleton.countFreq`, so the frequencies are stated at
  the other rules.

## Scope

* Nothing is said of which count vectors are the expected uses of a law:
  `PricedGrammars.Countable.FlowsAndUses`.

## Tags

count vector, expected uses, visitation, flow conservation, count frequencies
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The tree-law expected uses as a count vector**: for a law `Q` with mean matrix `M`,
`N(p) = Gr_Q(s, R)·Q(p|R)` has the rule totals `Gr_Q(s, ·)`, conserves flow with root mass one at
`s`, and has the row of `Q` as count frequencies at every rule where `0 < Gr_Q(s, R) < ∞`; and
`Gr_Q(s, ·)` is the least solution of `v = 𝟙_s + Mᵀ v`. -/
theorem ruleMass_and_countFreq_treeLawVisitation_mul [DecidableEq V] (Q : G.ProperLaw) (s : V) :
    (∀ R, G.ruleMass (fun R p => G.treeLawVisitation Q.rows s R * Q.rows R p) R =
        G.treeLawVisitation Q.rows s R) ∧
      G.ConservesFlow (fun R p => G.treeLawVisitation Q.rows s R * Q.rows R p) (Pi.single s 1) ∧
      (∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → G.treeLawVisitation Q.rows s R ≠ ⊤ →
        ∀ p, G.countFreq (fun R p => G.treeLawVisitation Q.rows s R * Q.rows R p) R p =
          Q.rows R p) ∧
      IsLeast {v | v = Pi.single s 1 + (G.meanMatrix Q.rows).transpose • v}
        (G.treeLawVisitation Q.rows s) := by
  refine ⟨ruleMass_expectedUses Q _, ?_, fun R h0 ht p => ?_, isLeast_treeLawVisitation _ s⟩
  · have h0 : (0 : V → ℝ≥0∞) ∈ G.invariantMeasureCone Q.rows :=
      ⟨funext fun R => by simp [NonnegKernel.smul_apply], fun _ => ENNReal.zero_ne_top⟩
    simpa using conservesFlow_treeLawVisitation_add_mul (s := s) h0
  · rw [countFreq_apply, ruleMass_expectedUses, mul_comm]
    exact ENNReal.mul_div_cancel_right h0 ht

end CountableSkeleton

end PricedGrammars
