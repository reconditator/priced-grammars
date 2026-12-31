/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableCoreLineWitness
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible

/-!
# A core rule and a line: the law is in cell 7n, where every rule has finitely many productions

The law `CountableSkeleton.CoreLineWitness.coreLineLaw` on the skeleton
`CountableSkeleton.CoreLineWitness.coreLine` (a core rule `C` and a line `R_n`) is in cell 7n: its
local rate exceeds one at every rule, and it has no strong local survival. The local rate at `C`
is at least `5/4`, and the mean matrix is irreducible, so the local rate is the same at every rule;
the finishing probability from `C` is strictly below the probability of visiting `C` at finitely
many depths, so strong local survival fails at the finite set `{C}`.

## Main results

* `CountableSkeleton.CoreLineWitness.isCell7n_coreLineLaw` — the law is in cell 7n.
* `CountableSkeleton.CoreLineWitness.hasFiniteProductions_coreLine` — every rule has finitely many
  productions (three).

## Modeling decisions

* Cell 7n is `CountableSkeleton.IsCell7n`: the local rate exceeds one at every rule and strong local
  survival (`q(R, A) = q(R)` at every finite nonempty `A` and every `R`) fails.

## Scope

* A witness: one law on one skeleton with infinitely many rules.

## Tags

witness, countable skeleton, core rule, line, cell 7n, local rate, strong local survival
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CoreLineWitness

/-- **The core-rule-and-line law is in cell 7n**: its local rate exceeds one at every rule, and it
has no strong local survival. -/
theorem isCell7n_coreLineLaw : coreLine.IsCell7n coreLineLaw.rows := by
  refine ⟨fun R => ?_, fun h => ?_⟩
  · have h54 : (1 : ℝ≥0∞) < ENNReal.ofReal (5 / 4) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    have hR : coreLine.localRate coreLineLaw.rows R = coreLine.localRate coreLineLaw.rows 0 :=
      isIrreducible_meanMatrix.convergenceNorm_eq R 0
    rw [hR]
    exact h54.trans_le le_localRate
  · have := h {0} (Set.finite_singleton 0) (Set.singleton_nonempty 0) 0
    exact extinctionVector_lt_localExtinctionProb.ne this.symm

/-- **The core-rule-and-line skeleton has finitely many productions at every rule** (three
productions at every rule). -/
theorem hasFiniteProductions_coreLine : coreLine.HasFiniteProductions := fun _ => inferInstanceAs
    (Finite (Fin 3))

end CoreLineWitness

end CountableSkeleton

end PricedGrammars
