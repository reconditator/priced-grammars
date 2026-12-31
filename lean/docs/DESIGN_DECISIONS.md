# Design decisions

Places where the formalisation departs from the obvious rendering of the mathematics, or fixes a choice the
mathematics leaves open. Each is also stated in the `## Modeling decisions` of the module named; module paths
are relative to `PricedGrammars/`, declaration names to the namespace `PricedGrammars`.

## The one rule: what enters a grammar

**What enters a grammar.** The library holds a grammar as three coordinates — a skeleton, a charge and a share vector;
the law is printed by the chart and is never held, taken in or edited. Only a coordinate enters, each by its test: a
*skeleton* by the gate (productive, pruned to the rules the start reaches) — a caller's grammar and every structure
change; a *charge* positive; a *share vector* as itself (given, a policy's, a safe move's or a checked candidate), or
from a safe law by **the chart** (a caller's table after IMPORT's test; a law the library names, by theorem — never a
law of its own making by a test), or from a count vector by **the share map** (flow-conserving from the start:
observations' counts, the caller's targets, counts the library measured). Nothing else enters: no row, probability,
score or draw. Outside, installing nothing: RECAST returns rows to the caller (who may bring
them to IMPORT, as any table), the drawing layer draws, MEASURE (the derivation law's
measurements) and ENUMERATE (derivations in order) read; what they hand back re-enters only by one of these tests, read
only as what that test takes. The install is the same whatever the source; the claim follows the caller's **promise**:
counts vouched for as observed earn the estimators' and EM's guarantees, counts from anywhere else earn that they are
attained, plus any proved ascent clause. Provenance is the caller's; the library does not check it.

To *install* is to fix one of the three coordinates; a coordinate's *test* is the hypothesis a theorem checks before
it is fixed (IMPORT's test: the table is proper, strictly positive and subcritical); the *promise* is
what the caller vouches for about where the counts come from, as above. The capitalised names — IMPORT, RECAST, CONSTRAIN, TARGET, ESTIMATE, MEASURE, ENUMERATE — are the operations of
the book's interface, the calls of its reference implementation (the Python
package `scfg`, in `python/` of this repository). In this library each is a family of theorems in
the folder named beside it, not a Lean object: IMPORT and RECAST in `Pricing/`, CONSTRAIN in `StructureChange/`,
TARGET and ESTIMATE in `Estimation/`, MEASURE and ENUMERATE in `DerivationLaw/`.

## Where the formalisation departs from the obvious rendering

- **The fixed-point theory works over `ℝ`; the law on derivations over `ℝ≥0∞`.** This is the theory on a finite
  skeleton; on a countable one (`Countable/`) the operator acts on `[0, ∞]` vectors. The state of the harmonic
  operator is `V → ℝ` with nonnegativity an explicit hypothesis; convergence is monotone bounded convergence in
  `ℝ`, and divergence is stated as `Tendsto _ atTop` (`ChargedOperator/Convergence`,
  `ChargedOperator/Divergence`, `Skeleton.tendsto_chargedIter_atTop_of_not_isProductive` in
  `ChargedOperator/ChargedUnproductiveDivergence`). Masses and expectations over derivations are in `ℝ≥0∞`,
  so sums over the countable type of derivations need no summability hypothesis
  (`DerivationLaw/BranchingProcess/DerivationMass`).

- **The surcharge is a field; the charge and the shares are parameters.** `Skeleton` carries a surcharge
  `cost` on every production (`Skeleton/Basic`), and the step charge `1 + cost` is read off it. A general
  charge `γ` and a share vector `m` are arguments of the operator, `Skeleton.chargedPhiAtShares γ m`
  (`ChargedOperator/ChargedAtShares`), both of type `Skeleton.ProdFun`; the general theory is stated
  at an arbitrary positive charge and share vector, the step charge with equal shares being one instance;
  a result proved only at the step charge or at equal shares says so in its module's Scope.

- **Shares are normalised only where a statement needs it.** The operator accepts arbitrary unnormalised shares; being
  a share vector (positive, summing to `n_R` at every rule) is the hypothesis `Skeleton.IsShareVector`
  (`ChargedOperator/ChargedSolve`). Uniqueness of the fixed point, and existence on a productive skeleton, need only
  positive unnormalised shares (`ChargedOperator/ChargedSolveDynamics`), and there the fixed point at `R` is at least `n_R·γ_min/Σ_p m_p`,
  `γ_min` the least charge (`Pricing/UnnormalizedSharePricing`). Divergence at a rule that is not productive needs
  only `Σ_p m_p ≤ n_R` at such rules (`Skeleton.tendsto_chargedIter_atTop_of_sum_le`); non-existence there, and that
  the stopping rule halts exactly on a productive skeleton, are stated at share vectors. The stopping rule ends the
  scheduled iteration at the end of the first window in which every rule is updated and no value has changed by more than a
  tolerance `ε` (`Skeleton.StopsAt`); the statement is at `0 < ε < γ_min`, from the zero vector, under a fair schedule.

- **The general charge is reduced to the step charge by rescaling.** Dividing a positive charge by a floor
  `0 < a ≤ γ` gives a skeleton with surcharge `γ/a − 1` (`Skeleton.rescaledGraph`,
  `Pricing/PricingOutput`), and `ChargedSolveDynamics.chargedPhiAtShares_eq_mul_PhiAtShares` identifies the
  charged operator at `x` with `a` times the step-charge operator of that skeleton at `x/a`; existence and uniqueness at a
  general charge are read through it (`ChargedOperator/ChargedSolveDynamics`).

- **Convergence is proved against an abstract post-fixed point.** The synchronous iteration from `0` rises
  below any nonnegative `b` with `Φ b ≤ b` and converges (`Skeleton.iter_le_postfixed`,
  `Skeleton.tendsto_iter`, `ChargedOperator/Convergence`); productivity's only job is to construct such
  a `b` (`ChargedOperator/Productivity`). This separates the analytic half from the combinatorial half.

- **The structural bound is a geometric envelope.** `ChargedOperator/Productivity` constructs the post-fixed
  point `Skeleton.bBound R = g (depth R)` with `g (k+1) = maxDeg·(1 + totalCost + maxMult·g k)`
  (`Skeleton.gBound`), by keeping in the harmonic mean only one production of each rule, one all of whose
  references have smaller productive depth (`Skeleton.exists_witness_production`). The per-rule bound by
  recursion through those productions, at a general charge and share vector, is `Skeleton.structuralBound`
  (`ChargedOperator/ChargedSolve`); since convergence accepts any post-fixed point, the envelope serves equally there.

- **Fixed points are named without existence hypotheses.** `Skeleton.stepChargedLfp` is the
  coordinatewise `⨆` of the synchronous trajectory (`ChargedOperator/Convergence`) and
  `Skeleton.chargedLfp` the from-zero solve (`ChargedOperator/ChargedSolve`); both are total
  definitions, and the statements that they are fixed points carry the hypotheses
  (`ChargedLfp.isNonnegFixedPoint_iff_chargedLfp_eq`). Without them the
  values are mathlib's junk values and no statement reads them.

- **The mean matrix lives on all rules.** `Skeleton.meanMatrix` (`ChargedOperator/Moments`) and
  `DerivationLaw.lawMeanMatrix` (`DerivationLaw/BranchingProcess/Census`) are indexed by every rule, and `ρ(M) < 1` is
  read block by block on the condensation (`Skeleton.spectralRadius_meanMatrix_lt_one_iff`,
  `ChargedOperator/CondensationRadius`).

- **Probabilities are only an output.** Rows are produced by the pricing formula from a charge, a share vector
  and the solved charges (`Skeleton.pricingOutput`, `Skeleton.chart`, `Pricing/PricingOutput`);
  no operation of the library takes a probability row as its control. An external law enters only as the
  share vector the chart reads off it, the unique share vector that prices to it (`Skeleton.chartInv`,
  `ImportedLaw.eq_chartInv_of_chart_eq` in `Pricing/ChargedChartBijection`).

- **Two layers: priced laws and draw laws.** Every grammar, charge, share vector and law the library builds, installs,
  carries through a structure change or estimates belongs to the pricing layer, where probabilities are the pricing
  output. The laws a derivation is drawn from that are not a pricing of the caller's grammar (the ramp's stage law,
  Laps' forced law, the law conditioned on acceptance) belong to the drawing layer: each is defined as a draw law, the
  image under forgetting the labels of a weight table's named law on the live part of a rooted labelled copy of the
  grammar (`LabeledCopy.drawLaw`, `StructureChange/LabeledCopy`), and is proved sound once, by the labelled-copy door
  (`LabeledCopy.door_liveRows`, `LabeledCopy.drawLaw_theory`, `StructureChange/LabeledCopyDoor`). The share vector
  that prices the named law on the live part, the door share vector, is stated under `∃!`: the draw law is defined
  without it and no draw reads it. Two names need care: `drawn` in `Skeleton.drawnChart` and its siblings names the
  rows a pricing draws (their law is the priced law, on the cut arm the cut law), and
  `Laps.DecoratedSkeleton.installedShares` names a share vector no draw reads.

- **The law on derivations is a mass function.** A derivation is an inductive finite tree
  (`Skeleton.Derivation`, `Skeleton/Derivations`), and its law is a `PMF` built from the product of the
  production probabilities (`DerivationLaw.derivPMF`, `DerivationLaw/BranchingProcess/Extinction`), so almost-sure
  finiteness is the single fact that total mass is one. Measure theory is added on top through the discrete
  σ-algebra on a countable type (`DerivationLaw/BranchingProcess/Corpus`); `docs/DERIVATION_LAW.md` gives the
  layer.

- **Admissible means three clauses.** Preconditioned at the start rule, productive, and a charge
  positive on every active production (`Skeleton.IsAdmissibleGrammar`, `Charge/AdmissibleGrammar`).
  Under preconditioning every production is active, so positivity on the active productions is positivity
  everywhere.

- **Components are indexed by their rules.** "At every component" is "at every rule", "strictly below" is
  `Condensation.StrictlyBelow` (`Skeleton/ComponentStructure`), and the local positivity condition of a
  component-supplied family (a positive charge on a component, given the pricing below
  it) is applied by well-founded induction along it, with no order of the components
  chosen (`Charge/ComponentSupplied/LocalFamilyTicket`).

## Relation to mathlib

### `Skeleton` and mathlib's `ContextFreeGrammar`

```lean
structure Skeleton (V : Type*) [Fintype V] where
  Production : V → Type                -- the productions of each rule
  eFin : ∀ R, Fintype (Production R)   -- finitely many at each rule
  nonempty : ∀ R, Nonempty (Production R)   -- at least one at each rule
  mult : ∀ R, Production R → V → ℕ     -- how often production `p` of `R` references rule `S`
  cost : ∀ R, Production R → ℝ         -- the surcharge read by the step charge `1 + cost`
  cost_nonneg : ∀ R p, 0 ≤ cost R p
```

A `Skeleton V` is the skeleton of a context-free grammar: it keeps the rules and, for each production, which rules it
references and how often, and forgets terminals and the order of symbols in a right-hand side. The theory works with
derivations; terminals and order return as an optional layer over the skeleton (`Skeleton.Body`, a `BodyAssignment`
and its `yield`, the token checkers of *Parsing by theorem* in `DRAWING_LAYER.md`). mathlib's `ContextFreeGrammar` (in
`Mathlib.Computability.ContextFreeGrammar`) is the string-rewriting object, with terminals and ordered right-hand
sides; this library provides no bridge between the two.

### mathlib's growing Perron–Frobenius theory

The general layer mints names in mathlib's own namespaces, chiefly `Matrix.*` (Perron–Frobenius, reachability,
irreducible blocks, the Neumann solver), `Complex.*` and `ProbabilityTheory.*`, and also in smaller ones (`Finset.*`,
`Path.*`, `Nat.*`), in namespaces of its own (`SetPartition`, `KuhnSimplex`, `ConvexPressure`, `Boltzmann`,
`Fekete`, …), and a few at the root (`seriesCoeff`, `cauchyConv` and their lemmas). mathlib is growing its own
Perron–Frobenius theory (`Matrix.IsIrreducible` is already there; `Matrix.isIrreducible_iff_stronglyConnectedOn_univ`
relates it to this library's reachability), so a later mathlib may introduce names that collide with these, in
`Matrix` or elsewhere. At such a bump the names here will be renamed or deprecated.
