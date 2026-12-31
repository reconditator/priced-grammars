/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FlowsAndUses

/-!
# A flow of a law with a finite total

Let expected counts conserve flow from a rule `s` and have the rows of a proper law. If their rule
masses have a finite sum, they dominate the visitation of the law, so the law has a finite expected
size from `s` and finishes from `s`. This holds on every countable skeleton, with any number of
references per production.

## Main results

* `CountableSkeleton.extinctionVector_eq_one_of_tsum_ruleMass_ne_top` — the visitation lies below
  the rule masses, the expected size below their sum, and the law finishes from `s`.

## Modeling decisions

* The counts are any function on the productions with values in `[0, ∞]`; that they have the rows of
  `Q` is the equation `N(p) = v(R)·Q(p)`, `v` the rule masses.

## Scope

* The rule masses need not equal the visitation when a production has two references:
  `CountableSkeleton.UnreachedCirculationWitness.branch_counterexample`.

## Tags

flow conservation, rule mass, visitation, expected size, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A flow with the rows of a law and a finite total makes the law finish**: if `N = v·Q`
conserves flow with root mass `𝟙_s` and `Σ_R v(R)` is finite, then the visitation of `Q` from `s`
lies below `v`, the expected size of `Q` from `s` is at most `Σ_R v(R)`, and `Q` finishes from `s`.
-/
theorem extinctionVector_eq_one_of_tsum_ruleMass_ne_top [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hc : G.ConservesFlow N (Pi.single s 1)) (htot : ∑' R, G.ruleMass N R ≠ ⊤) :
    (∀ R, G.treeLawVisitation Q.rows s R ≤ G.ruleMass N R) ∧
      G.expectedSize Q.rows s ≤ ∑' R, G.ruleMass N R ∧ G.extinctionVector Q.rows s = 1 := by
  obtain ⟨ϰ, -, hϰ⟩ := exists_mem_invariantMeasureCone_eq_treeLawVisitation_add_mul hN
    (fun R => ENNReal.ne_top_of_tsum_ne_top htot R) hc
  have hle : ∀ R, G.treeLawVisitation Q.rows s R ≤ G.ruleMass N R := fun R => by
    rw [ruleMass_apply]
    simp_rw [hϰ R]
    rw [ENNReal.tsum_mul_left, Q.tsum_rows, mul_one]
    exact le_self_add
  have hsize : G.expectedSize Q.rows s ≤ ∑' R, G.ruleMass N R := by
    have h : G.expectedSize Q.rows s = ∑' R, G.treeLawVisitation Q.rows s R := by
      rw [expectedSize, ← NonnegKernel.green_smul, NonnegKernel.smul_apply]
      simp [treeLawVisitation]
    rw [h]
    exact ENNReal.tsum_le_tsum hle
  exact ⟨hle, hsize, extinctionVector_eq_one_of_expectedSize_ne_top Q
    (ne_top_of_le_ne_top htot hsize)⟩

end CountableSkeleton

end PricedGrammars
