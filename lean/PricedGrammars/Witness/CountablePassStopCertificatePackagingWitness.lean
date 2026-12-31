/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.SingleVectorCertificate
import PricedGrammars.Witness.CountablePassStopCertificateWitness

/-!
# Pass/stop chain packaged: no compact certificate for finishing or infinite size, as one name

On the pass/stop chain `R_t → ⟨R_{t+1}⟩ | a` the strictly positive finishing laws accumulate at a
surviving law, and the strictly positive laws of infinite expected size accumulate at a safe law
(`PricedGrammars/Witness/CountablePassStopCertificateWitness.lean`). Since the laws certified by a
compact single-vector certificate are closed under entrywise limits
(`CountableSkeleton.isClosed_singleVectorCertified`), neither property has a complete certificate of
that form. This module states both facts as one theorem.

## Main results

* `PassStopChainsWitness.not_complete_singleVectorCertified` — for every compact value space and
  every family of closed rule-local conditions, the certified laws are not exactly the finishing
  laws, and not exactly the laws of infinite expected size, among the strictly positive laws of
  the pass/stop chain.

## Modeling decisions

* A single-vector certificate is `CountableSkeleton.singleVectorCertified F C`: at each rule a
  closed condition on the rule's row and the finitely or infinitely many coordinates `F R` of a
  vector with values in a compact space `Y`; no metrizability is assumed.
* "Infinite expected size" is the negation of `CountableSkeleton.HasFiniteExpectedSize`: infinite at
  some rule.

## Scope

One skeleton; completeness is refuted among the strictly positive laws, under entrywise limits of
the rows. Nothing is said about certificates of other forms.

## Tags

witness, countable skeleton, certificate, finishing, expected size, compactness
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PassStopChainsWitness


/-- **Finishing and infinite expected size have no complete compact single-vector
certificate**: for every compact value space and closed rule-local conditions, the certified laws
are neither exactly the finishing laws nor exactly the laws of infinite expected size among the
strictly positive laws of the pass/stop chain. -/
theorem not_complete_singleVectorCertified {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {F : ℕ → Set ℕ} {C : ∀ R, Set ((passStop.Production R → ℝ≥0∞) × (F R → Y))}
    (hC : ∀ R, IsClosed (C R)) :
    (¬ ∀ Q : passStop.ProperLaw, IsPositiveLaw Q →
        (passStop.IsFinishing Q.rows ↔ Q.rows ∈ passStop.singleVectorCertified F C)) ∧
      ¬ ∀ Q : passStop.ProperLaw, IsPositiveLaw Q →
        (¬ passStop.HasFiniteExpectedSize Q.rows ↔
          Q.rows ∈ passStop.singleVectorCertified F C) :=
  ⟨not_complete_singleVectorCertified_isFinishing hC,
    not_complete_singleVectorCertified_infiniteExpectedSize hC⟩

end PassStopChainsWitness

end CountableSkeleton

end PricedGrammars
