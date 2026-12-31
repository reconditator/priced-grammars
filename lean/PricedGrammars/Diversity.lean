/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Diversity.ComponentBlockLeak
public import PricedGrammars.Diversity.ComponentChargeGauge
public import PricedGrammars.Diversity.CompoundingShannonRung
public import PricedGrammars.Diversity.DiversityAcyclicCount
public import PricedGrammars.Diversity.DiversityAllExitMaximality
public import PricedGrammars.Diversity.DiversityBaseClosedForm
public import PricedGrammars.Diversity.DiversityBaseInvariance
public import PricedGrammars.Diversity.DiversityBranchingDivergence
public import PricedGrammars.Diversity.DiversityComponentEnclosure
public import PricedGrammars.Diversity.DiversityComponentLedger
public import PricedGrammars.Diversity.DiversityComponentSupply
public import PricedGrammars.Diversity.DiversityCycleDivergence
public import PricedGrammars.Diversity.DiversityDecoupling
public import PricedGrammars.Diversity.DiversityExitBalancing
public import PricedGrammars.Diversity.DiversityExportSolve
public import PricedGrammars.Diversity.DiversityFieldBounds
public import PricedGrammars.Diversity.DiversityFrozenCharge
public import PricedGrammars.Diversity.DiversityFrozenWitnesses
public import PricedGrammars.Diversity.DiversityIterationBrackets
public import PricedGrammars.Diversity.DiversityLevelFairness
public import PricedGrammars.Diversity.DiversityLevelFairnessWitness
public import PricedGrammars.Diversity.DiversityLocality
public import PricedGrammars.Diversity.DiversityMaskedBase
public import PricedGrammars.Diversity.DiversityMaxEntropy
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Diversity.DiversityPricingTheory
public import PricedGrammars.Diversity.DiversitySingleRule
public import PricedGrammars.Diversity.DiversityStayExitClosedForm
public import PricedGrammars.Diversity.DiversitySubskeletonAbstraction
public import PricedGrammars.Diversity.DiversityTicket
public import PricedGrammars.Diversity.DiversityUnitReading
public import PricedGrammars.Diversity.GrammarIsoDiversity
public import PricedGrammars.Diversity.RenyiRowLadder
public import PricedGrammars.Diversity.RowGenFamily
public import PricedGrammars.Diversity.RowPowerMeans
public import PricedGrammars.Diversity.VarietyThroughCharge

/-! # Diversity — a component-supplied cost family

This folder proves the theory of the Diversity family, one cost family among those a caller may
register against the contract of `Charge/`, and the reference instance of a component-supplied
family: its charge on a component reads the priced grammar strictly below it. A production is
charged the reciprocal of the variety it commits to below its own component: at an export vector
`pool` the charge is `1 / Π_S pool(S)^{c_p(S)}`, over the rules `S` outside that component, the cut
skeleton (each component cut off from the ones below) is priced at that charge and a share vector,
and the diversity `exp H` of the derivation law of the resulting rows, from each rule, is the export
map. Its unique fixed point is the Diversity export vector, read off in one bottom-up pass over the
condensation; the charge at that export vector is the Diversity charge, solved once at equal shares
and then held frozen. The folder proves the family's ticket, locality, naming and merge invariance,
its pricing and certificates, what its base draws, and that no share vector maximises its diversity
on a cyclic component. The standing assumption is a productive finite skeleton.

## Reading order

### The family and its pricing

- `DiversityPricing` — export vectors, the export map, the Diversity export vector, charge and base.
- `DiversityPricingTheory` — at a positive export vector: the fixed point, proper rows, the cut
  equation, a safety certificate.
- `DiversityFieldBounds` — the Diversity export vector is at least one; the charge lies in `(0, 1]`.
- `DiversityTicket` — the Diversity export vector: existence, uniqueness, bounds, where the charge
  is one; the Diversity cost family and its skeleton ticket.
- `DiversityExportSolve` — the bottom-up solve is one global lagged iteration.
- `DiversityComponentSupply` — the family is supplied component by component from below.

### Locality, invariance and freezing

- `DiversityDecoupling` — the cut solve reads charge and shares on one component only.
- `ComponentChargeGauge` — how the cut solve responds to its charge, per component.
- `DiversityLocality` — locality, merge invariance and the contract of the family.
- `DiversityBaseInvariance` — the base across agreements, relabellings and preconditioning.
- `GrammarIsoDiversity` — the pricing is read off the isomorphism class of a grammar.
- `DiversitySubskeletonAbstraction` — a sub-skeleton entered at one rule is seen through one real.
- `DiversityMaskedBase` — a mask's own new Diversity base, and the frozen charge read through a
  mask.
- `DiversityFrozenCharge` — pricing at the frozen charge, its re-charges and its lift.
- `DiversityFrozenWitnesses` — two witnesses: the charge is not a function of a production's
  content, and the base is solved on the cut skeleton, not on the grammar.

### What the base draws

- `DiversityExitBalancing` — exits balance at one level; stays are not ratio-priced.
- `DiversityAcyclicCount` — acyclic below: the Diversity export vector counts derivations and the
  law is uniform.
- `DiversityBaseClosedForm` — at equal shares: the walk count and a derivation's
  probability.
- `DiversityUnitReading` — acyclic below, the shares at which the unit charge prices the base.
- `DiversityLevelFairness` — level fairness when nothing cyclic lies below, and stay factors.
- `DiversityLevelFairnessWitness` — witnesses on the limits of level fairness.
- `DiversitySingleRule` — the base on a one-rule skeleton.
- `DiversityStayExitClosedForm` — the pricing on a stay-exit rule in closed form.
- `DiversityComponentLedger` — the log of the drawn diversity split component by component.
- `DiversityAllExitMaximality` — at an all-exit rule, equal shares maximise the row score.
- `DiversityMaxEntropy` — maximum entropy at a fixed expected Diversity charge is drawn by the
  pricing at some share vector.

### No maximiser on a cyclic component

- `ComponentBlockLeak` — bounded visits keep a component's block uniformly subcritical.
- `DiversityCycleDivergence` — diversity is unbounded along a once-referencing cycle.
- `DiversityBranchingDivergence` — diversity is unbounded on every cyclic component.

### Certificates

- `DiversityComponentEnclosure` — the base on one component enclosed from inexact data.
- `DiversityIterationBrackets` — synchronous iteration gives brackets that tighten at every rule;
  composed over the components, they close on the whole base.

### Rows, power means and the Rényi ladder

- `RowPowerMeans` — share-weighted power means of a rule and the Rényi entropies of a row.
- `RenyiRowLadder` — a priced row's Rényi ladder read through power means.
- `RowGenFamily` — the row generating function as an exponential family.
- `CompoundingShannonRung` — diversity compounds over rules at Rényi order one (order one only).

### Why variety is priced through the charge

- `VarietyThroughCharge` — three facts about other ways of pricing variety, two of them witnesses.

## Main results

Names are full; every statement assumes a finite skeleton, and the hypotheses listed are those a
reader would otherwise assume away.

- `PricedGrammars.Skeleton.existsUnique_isDiversityExportVector` — at every share
  vector there is exactly one Diversity export vector; no productivity needed.
- `PricedGrammars.Skeleton.diversityExportVectorAt_ticket` — at every share vector the
  vector `Skeleton.diversityExportVectorAt m` is the Diversity export vector at the shares, at least
  one everywhere, its entropies summable, and the charge at it in `(0, 1]` with a positive lower
  bound; productive.
- `PricedGrammars.diversityFamily_hasSkeletonTicket` — the Diversity cost family
  (`PricedGrammars.diversityFamily`, charging the Diversity charge) holds the skeleton
  ticket: its charge is positive on every active production of every preconditioned,
  productive skeleton.
- `PricedGrammars.Skeleton.diversityCharge_eq_one_iff` — the Diversity charge on a
  production is one exactly when no rule below it outside its component has two productions;
  productive.
- `PricedGrammars.Skeleton.diversityChargeAt_pos_and_le_one` — the charge at the
  export vector lies in `(0, 1]`; productive, a share vector.
- `PricedGrammars.Skeleton.diversityPricing_certificate` — at a positive export vector and a
  share vector the cut skeleton has a unique fixed point and the drawn rows are proper, strictly
  positive and subcritical; productive.
- `PricedGrammars.Skeleton.exportMap_congr_of_eq_strictlyBelow`,
  `PricedGrammars.Skeleton.exportIter_card_eq_diversityExportVectorAt` — the export map at
  a rule reads the export vector only strictly below its component, and one global lagged iteration
  computes the Diversity export vector.
- `PricedGrammars.Skeleton.readsBelow_diversitySupply` — the family's supplier reads
  only the pricing strictly below each component; on every skeleton.
- `PricedGrammars.UniformCostFamily.diversity_satisfiesContract` — the family satisfies the
  contract: ticket, locality, naming invariance, merge invariance (merges at equal shares).
- `PricedGrammars.Skeleton.diversityFrozen_contract` — at the frozen charge and
  every share vector the drawn rows are proper, strictly positive and subcritical, and exits stand
  in the share ratio times their ratio of base diversities below.
- `PricedGrammars.Skeleton.diversity_exitBalancing` — productive, positive
  export vector, at a share vector: at an exit the solved charge through the production is its
  charge and the row is `m_p·Γ̄(R)·below(p)/n_R`, so two exits stand in the share ratio times the
  ratio of what lies below them.
- `PricedGrammars.Skeleton.diversityExportVector_eq_walkCount_of_isAcyclicBelow`
  — productive: at a rule with nothing cyclic below, the Diversity export vector is the
  walk count `n_R/Γ̄(R)` read at the Diversity base's solved charges (equal shares).
- `PricedGrammars.Skeleton.diversityCharge_maxEntropy` — for each expected charge
  strictly between the cheapest derivation's and some derivation's, the entropy-maximising law
  at that expected charge is drawn by the pricing at some share vector; productive, existence only.
- `DiversityDivergence.exists_isShareVector_lt_exportMap_of_mem_cycComponents`
  — on every cyclic component reached from a rule, share vectors changed on that component alone
  drive the diversity from the rule above every bound; productive, at the Diversity export vector,
  no rate.
- `PricedGrammars.GrammarIso.Iso.diversityPricing_transport` — isomorphic grammars have
  matching Diversity charges, solved charges and rows; equal shares for the solve and chart.
- `PricedGrammars.DiversityIterationBrackets.diversity_iterationBrackets`,
  `PricedGrammars.DiversityEnclosure.diversityBase_enclosure_tendsto` — on a productive skeleton,
  finitely many iterations at each step give brackets that tighten at every rule; such brackets
  close on the whole base, and from some step on their ends enclose the Diversity export vector. No
  rate.

## Modeling decisions

- **The cut skeleton.** The pricing solves the cut skeleton (each production keeps only the
  references inside its own component) at the export vector's charge; the output rows are read, and
  the derivation law drawn, on the full skeleton.
- **Export vector, charge, base.** An export vector is one positive number per rule; a Diversity
  export vector is a fixed point of the export map; the one at equal shares,
  `Skeleton.diversityExportVector`, is the lagged iteration from the all-ones export vector stopped
  after `|V|` passes, which is that fixed point; its charge, solved at equal shares, is held frozen
  while shares move, and its pricing at equal shares is the Diversity base.
- **Uniqueness ties the Diversity export vector, not iteration.** Under a merge or an isomorphism
  the Diversity export vector is matched through its uniqueness, not through the number of passes.
- **Pricing coordinates only.** Every row is the pricing output `m_p·Γ̄(R)/(n_R·Γ̄(p))` at the
  frozen charge or the charge of an export vector, and a share vector; no row is edited, and
  witnesses are priced the same way.
- **Diversity is `exp` of the derivation entropy**, so it is at least one; the entropy's junk
  value when not summable keeps the Diversity export vector positive, which is why the ticket is
  easy and the bound `(0, 1]` on the charge is the real local content.

## Scope

- Merge invariance (`UniformCostFamily.diversity_isMergeInvariant`, the contract's clause for
  merges fusing no components) is proved at equal shares and for component-matching coarsenings
  with bijective production maps; a coarsening that fuses or splits a component is outside every
  statement.
- The re-base of a component-supplied family at a structure change is stated in
  `StructureChange/`; this folder proves the frozen charge's lift and re-charges only.
- The derivation count and uniformity are proved where nothing reached from the rule lies on a
  cycle, level fairness where nothing cyclic lies strictly below the rule's component. On a cyclic
  component the folder proves the converse facts, the closed forms of a one-rule skeleton and of a
  stay-exit rule, and the divergence.
- Unboundedness of the diversity on a cyclic component is proved at the Diversity export vector,
  with no rate; on a branching component the share vectors are obtained by contradiction, not named.
- Maximum entropy at a fixed expected charge is stated by existence of a share vector; the
  family's parameter and the value of the greatest entropy are not exposed here.
- The enclosures close qualitatively: no width bound, no rate, no model of floating-point
  arithmetic; composing the per-component step is left to the caller except in the swept form.
- Compounding over rules is proved at Rényi order one only; its failure at other orders is shown
  on one witness skeleton, and negative orders are not treated.

## Tags

Diversity, cost family, component-supplied, export vector, cut skeleton, frozen charge, entropy,
merge invariance, locality
-/
