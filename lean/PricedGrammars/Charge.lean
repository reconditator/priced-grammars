/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.ChargeFloor
public import PricedGrammars.Charge.ChargedPruning
public import PricedGrammars.Charge.CodeLengthCharge
public import PricedGrammars.Charge.ComponentSupplied.ComponentCharge
public import PricedGrammars.Charge.ComponentSupplied.DiversityExits
public import PricedGrammars.Charge.ComponentSupplied.ExportChargeOrder
public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Charge.DataFamily
public import PricedGrammars.Charge.DerivationChargeLinearity
public import PricedGrammars.Charge.ExportCharge
public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Charge.ImpliedCharge
public import PricedGrammars.Charge.PatternCharge
public import PricedGrammars.Charge.PreconditionAdmissible

/-! # Charge — charges, cost families and their contract, admissibility

A charge puts a real cost on every production of a skeleton; the solved charges and the pricing
output of an admissible grammar are read at a charge that is strictly positive on every active
production (every production of a rule reachable from the start). Positive charges, the least charge
and the closure of positivity under pointwise operations are in
`PricedGrammars.Skeleton.PositiveCharge`; this folder reads the step, export-vector and code-length
charges and the accumulated charge of a derivation production by production. It defines the
admissible grammar (preconditioned at the start rule, productive, and a charge positive on every
active production) and proves that preconditioning produces one when the rules reachable from the
start are productive and the charge is positive on the active productions. A cost family supplies a
charge on every skeleton and is registered against one contract: its ticket (positivity on every
active production of every preconditioned, productive skeleton), locality, naming invariance and
merge invariance. The step charge `1 + cost` holds the ticket and is a data family; the Diversity
family, its ticket and its failure to be a data family are in `Diversity`. The component-supplied
route covers families whose charge on a component is computed from the priced grammar strictly below
it: a local ticket, carried up the condensation, gives the ticket.

## Reading order

### Charges

* `ChargeFloor` — the step charge `1 + cost` is at least `1`, with least value at least `1`; the
  least value of a constant charge (positive charges and the least charge are
  `PricedGrammars.Skeleton.PositiveCharge`).
* `ExportCharge` — the export-vector charge, the reciprocal of the count below a production:
  positive at a positive export vector, with no charge-free derivation on the cut skeleton, and in
  `(0, 1]` when the exports are at least one.
* `CodeLengthCharge` — the code-length charge `γ + codeStat Q′` on a charge.
* `DerivationChargeLinearity` — the accumulated charge of a derivation: additive in the charge, and
  the sum of use counts times charges.
* `ImpliedCharge` — the charge that gives prescribed production charges at a fixed state, the
  inverse of the affine production charge map.

### Admissibility

* `AdmissibleGrammar` — the three-clause admissibility predicate and the ticket of a cost family.
* `PreconditionAdmissible` — preconditioning at a start rule yields an admissible grammar, when the
  reachable rules are productive and the charge is positive on the active productions.
* `ChargedPruning` — deleting the references of the rules outside a reference-closed set moves no
  component, count below or export-vector charge at a rule of the set.
* `CutSkeletonChoice` — the grammar or its cut skeleton chosen by one flag, and the cyclic
  components as an index type.

### The component-supplied route

* `ComponentCharge` — the component-shifted charge: the values outside a component priced into
  the charge additively.
* `LocalFamilyTicket` — component supplies, the local ticket, local families; the local ticket
  gives the ticket, and the step family holds it.
* `DiversityExits` — at an exit the count below is the whole product.
* `ExportChargeOrder` — the export-vector charge of a production is antitone in the exports of the
  rules it references outside its component.

### The contract

* `FamilyContractInvariance` — naming invariance, merge invariance and the contract as one
  predicate; every local family is naming invariant.
* `DataFamily` — families that charge a production by its own content; the step charge is one.
* `PatternCharge` — a merge-invariant charge that reads the multiset of the reference multiplicities
  reads only their total: it is a data family.

## Main results

* `BlockLift.derivCharge_eq_sum_prodCount` — for every skeleton, every real charge and every
  complete derivation, the accumulated charge is the sum over productions of use count times
  charge.
* `Skeleton.isAdmissibleGrammar_precondition` — if every rule reachable from `s` is
  productive, and the charge is positive on the active productions, the
  preconditioned skeleton is admissible at the restricted charge.
* `Skeleton.IsAdmissibleGrammar.charge_pos` — an admissible grammar (preconditioned by
  definition) has its charge positive on every production.
* `Skeleton.IsAdmissibleGrammar.of_isPositiveCharge` — admissibility passes to every charge
  positive on every production (the re-charge `γ·e^h` is in `Pricing`).
* `CostFamily.HasSkeletonTicket.isAdmissibleGrammar` — a family with the ticket makes every
  preconditioned, productive skeleton an admissible grammar.
* `stepFamily_hasSkeletonTicket` — the step family holds the ticket (the Diversity ticket is in
  `Diversity`).
* `CostFamily.ComponentSupply.hasSkeletonTicket_of_hasLocalTicket` — a component supply with the
  local ticket gives its family the ticket (the converse is
  `CostFamily.ComponentSupply.hasLocalTicket_of_hasSkeletonTicket`).
* `CostFamily.ComponentSupply.localTicket_priced` — with the local ticket, on every
  preconditioned, productive skeleton: the family's charge is the assembled supplied charge, the
  component-by-component solve is frozen from stage `|V|` on, its solved charges are a fixed
  point of the cut skeleton, and the cut skeleton's pricing output at the supplied charge and the
  frozen shares is positive and subcritical.
* `Condensation.prodCharge_cut_componentCharge_self` — read at the vector that supplied the shift,
  the cut production charge at the component-shifted charge is the global production charge; no
  hypothesis.
* `UniformCostFamily.IsLocal.isNamingInvariant` — every local family is naming invariant.
* `UniformCostFamily.step_satisfiesContract` — the step family satisfies the contract: ticket,
  locality, naming invariance and merge invariance.
* `stepFamily_isDataWith` — the step family is a data family on every type of rules.

## Modeling decisions

* **A charge is a real production function** (`∀ R, G.Production R → ℝ`). Identities on charges
  (accumulation, implied charge, component shift) read no sign; positivity enters only as a
  hypothesis, either on every production (`Skeleton.IsPositiveCharge`) or on the active
  productions (`Skeleton.IsActiveCharge`).
* **Admissible means three clauses and nothing else**: preconditioned at the start rule, productive,
  and a charge positive on every active production. Under preconditioning every production is
  active, so positivity on the active productions is positivity everywhere.
* **The least charge is a genuine minimum** over the finite type of productions, asked only on a
  skeleton with at least one production; it is never a junk infimum.
* **A cost family** (`CostFamily`) gives a charge on every skeleton over one type of rules; a
  uniform family (`UniformCostFamily`) does so on every type of rules, so that clauses moving
  between types of rules (naming, merge, locality) can be stated. Production data is the
  surcharge field and the references; tokens are not modelled beyond the surcharge.
* **The ticket is asked on preconditioned, productive skeletons**; the invariance
  clauses are asked among productive skeletons, without preconditioning, which makes
  them stronger.
* **Components are indexed by their rules**: "at every component" is "at every rule", "strictly
  below" is `Condensation.StrictlyBelow`, and the local ticket is applied by well-founded
  induction along it, with no order of the components chosen.
* **A component-supplied charge is frozen**: it is solved at the share vector named by its
  supply, from the solved charges of the cut skeleton below, and read as frozen thereafter; no
  share vector is quantified at the family level.

## Scope

* The contract proved here has four clauses: ticket, locality, naming invariance, merge
  invariance. What a family does to the charge at a structure change is not treated in this
  folder; the structure changes are in `StructureChange/`.
* Naming invariance is derived from locality; merge invariance is not derived from any other clause,
  and this folder proves it for no family. The Diversity family's locality, merge invariance and
  full contract are proved in `Diversity/` (`UniformCostFamily.diversity_isLocal`,
  `UniformCostFamily.diversity_isMergeInvariant`, `UniformCostFamily.diversity_satisfiesContract`).
* No component supply is built here: the Diversity family's own supply is
  `diversityComponentSupply` in `Diversity/`, which also carries its pricing and certificates.
* Nothing here solves the charged operator or prices a grammar except through the conclusions
  of `CostFamily.ComponentSupply.localTicket_priced`; the fixed point is in `ChargedOperator/`
  and the pricing output in `Pricing/`. No pruned or preconditioned grammar's solved charges or
  pricing output is compared here with the original's.

## Tags

charge, cost family, step charge, ticket, admissible grammar, preconditioning, locality,
naming invariance, merge invariance, component-supplied charge
-/
