/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableEventLocalRateWitness
public import PricedGrammars.Witness.CountableEventReturnChainWitness
import PricedGrammars.Countable.PhaseCells

/-!
# Event-sequence families packaged: return finishing, the hardness test, the local law, one each

An *event sequence* `ev : ℕ → Bool` marks the stages at which something happens. Three families
of `PricedGrammars.CountableSkeleton.EventChainWitness` turn "infinitely many events", "some event"
or "no event"
into a property of one grammar. This module states the facts of each family that are read
together as one theorem.

## Main results

* `EventChainWitness.isFinishing_returnLaw_iff` — the return law of the irreducible linear chain
  `R_t → ⟨R_{t+1}⟩ | a | ⟨R_0⟩` finishes from every rule iff there are infinitely many events.
* `EventChainWitness.eventShares_test_never_applies` — at every event sequence the root-choice law
  of the hardness profile finishes with probability below one from every rule, does not finish,
  and the terminal shares sum to at most one.
* `EventChainWitness.localLaw_family_facts` — on the chain `R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ |
  ⟨R_0⟩`: the diagonal mean entry is at least `9/5` at an event, the mean row sum at most `4/5` at
  a stage without one; local survival at a rule iff some event, local rate at most one iff none.

## Modeling decisions

* **Finishing from every rule** is `CountableSkeleton.IsFinishing`, the finishing probability equal
  to one at every rule. For the return law it is read from `R_0` through
  `CountableSkeleton.isFinishing_iff_extinctionVector_eq_one`: the law is strictly positive and its
  mean matrix irreducible.
* The families and their single facts are those of the modules
  `PricedGrammars/Witness/CountableEventChainWitness.lean`,
  `PricedGrammars/Witness/CountableEventReturnChainWitness.lean` and
  `PricedGrammars/Witness/CountableEventLocalRateWitness.lean`; nothing is redefined here.

## Scope

Three witness families, the event sequence arbitrary. Nothing here formalises computability or
the arithmetical hierarchy: no degree, no completeness and no undecidability is claimed. The sum
of the terminal shares of the hardness profile is bounded by one, not computed.

## Tags

witness, countable skeleton, event sequence, finishing, root-choice law, local survival
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness


/-- **The return law of an event sequence on `R_t → ⟨R_{t+1}⟩ | a | ⟨R_0⟩` finishes from every rule
iff there are infinitely many events.** -/
theorem isFinishing_returnLaw_iff (ev : ℕ → Bool) :
    returnChain.IsFinishing (returnLaw ev).rows ↔ {t | ev t = true}.Infinite :=
  (isFinishing_iff_extinctionVector_eq_one (isPositiveLaw_returnLaw ev)
    (isIrreducible_meanMatrix_returnLaw ev) 0).trans (extinctionVector_returnLaw_zero_eq_one_iff ev)

/-- **The test "the root-choice law finishes" never applies on the hardness family**: at every
event sequence the root-choice law of the hardness profile finishes with probability below one
from every rule, so it does not finish, and the terminal shares sum to at most one. -/
theorem eventShares_test_never_applies (ev : ℕ → Bool) :
    (∀ n, passStop.extinctionVector (eventShares ev) n < 1) ∧
      ¬ passStop.IsFinishing (eventShares ev) ∧
      ∑' n, passStop.terminalShare (eventShares ev) n ≤ 1 :=
  ⟨extinctionVector_eventShares_lt_one ev, not_isFinishing_eventShares ev,
    tsum_terminalShare_eventShares_le_one ev⟩

/-- **The local family**, the laws of the event sequences on
`R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ | ⟨R_0⟩`: at a stage with an event the diagonal mean entry is at
least `9/5`; at a stage without one the mean row sum is at most `4/5`; at every rule the law
survives locally iff some stage carries an event, and the local rate is at most one iff none does.
-/
theorem localLaw_family_facts (ev : ℕ → Bool) :
    (∀ t, ev t = true → ENNReal.ofReal (9 / 5) ≤ localChain.meanMatrix (localLaw ev).rows t t) ∧
      (∀ t, ev t = false →
        (localChain.meanMatrix (localLaw ev).rows • (1 : ℕ → ℝ≥0∞)) t ≤ ENNReal.ofReal (4 / 5)) ∧
      (∀ R, localChain.HasLocalSurvival (localLaw ev).rows R ↔ ∃ t, ev t = true) ∧
      ∀ R, localChain.localRate (localLaw ev).rows R ≤ 1 ↔ ∀ t, ev t = false :=
  ⟨fun _ h => le_meanMatrix_self_of_event ev h, fun _ h => meanMatrix_smul_one_le ev h,
    hasLocalSurvival_localLaw_iff ev, localRate_localLaw_le_one_iff ev⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars
