/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module -- shake: keep-all

public import PricedGrammars.Skeleton.Basic
public import PricedGrammars.Skeleton.ChargedDerivation
public import PricedGrammars.Skeleton.ComponentDepth
public import PricedGrammars.Skeleton.ComponentShape
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Skeleton.DepthDecreasingProduction
public import PricedGrammars.Skeleton.DerivationComponentForest
public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.Skeleton.Derivations
public import PricedGrammars.Skeleton.DescendantRestrict
public import PricedGrammars.Skeleton.DownClosureSize
public import PricedGrammars.Skeleton.FragmentCut
public import PricedGrammars.Skeleton.FragmentHoleGraft
public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.Skeleton.GrammarIsoCompose
public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.LinearCycleChoice
public import PricedGrammars.Skeleton.Masks
public import PricedGrammars.Skeleton.NodeCountFiberFinite
public import PricedGrammars.Skeleton.NodeSubtree
public import PricedGrammars.Skeleton.NodeTransport
public import PricedGrammars.Skeleton.ObservedSupport
public import PricedGrammars.Skeleton.OneReferenceClass
public import PricedGrammars.Skeleton.PositiveCharge
public import PricedGrammars.Skeleton.ProductiveDepth
public import PricedGrammars.Skeleton.ProductiveDepthDecreasingProduction
public import PricedGrammars.Skeleton.ProductiveWithCost
public import PricedGrammars.Skeleton.ReachAcyclicDerivations
public import PricedGrammars.Skeleton.ReachProductivity
public import PricedGrammars.Skeleton.RefSetWithCost
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.Skeleton.RepeatRulePeeling
public import PricedGrammars.Skeleton.ReturnGraftClosure
public import PricedGrammars.Skeleton.RuleDivergence
public import PricedGrammars.Skeleton.RunRepeatPeeling
public import PricedGrammars.Skeleton.SkeletonIsoInverse
public import PricedGrammars.Skeleton.TruncatedDerivation

/-! # Skeleton — the skeleton of a grammar

The skeleton of a grammar is a finite type of rules, at each rule a finite nonempty type of
productions, and for each production the number of times it references each rule, with a nonnegative
surcharge `cost` on every production. This folder builds the objects every later folder reads off
that skeleton, solving no pricing: complete derivations as trees, their nodes, cuts and splices;
productivity (a rule is productive exactly when a complete derivation from it exists); the reach of
a start rule and preconditioning to it; masks; the condensation of the dependency graph into
components, with their shape, their order and depth, and the stays and exits of their productions;
and maps of grammars (coarsenings and isomorphisms) with what they carry. It also names positive
charges and the least charge of a skeleton, statements about a charge as a function on productions
only, and a few statements read an arbitrary row assignment (the likelihood of a cut derivation, the
product of an assignment over a derivation). 28 of the 38 modules here import a later folder (mostly
for the size `DerivationLaw.nodeCount`, derivation counts and the charged operator): the folder
order is a reading order, not a layering. The standing assumption is only a finite type of rules;
unproductive rules and unreachable rules are allowed unless a statement excludes them.

The leaves of a derivation are its nodes expanded by a production referencing no rule.

## Reading order

### The object

* `Basic` — the skeleton, its production counts, and the charged operator at the step
  charge.
* `GrammarSkeleton` — reach, preconditioning at a start rule, active charges, derivation families,
  cost families.
* `PositiveCharge` — positive charges, the least value of a charge, closure of positivity under
  pointwise operations; the step charge is positive.
* `RefSetWithCost` — the productions of a rule that reference a given rule; a skeleton with its
  surcharges replaced.
* `OneReferenceClass` — grammars whose productions reference at most one distinct rule.
* `RuleDivergence` — `RuleDivergence.uniformRow`, the row `1/n_R`, a
  probability row at every rule.

### Derivations

* `Derivations` — complete derivations as trees; a derivation from a rule exists iff the rule is
  productive.
* `TruncatedDerivation` — derivations cut at a finite height.
* `DerivationNodes` — the nodes of a derivation and their paths; finitely many nodes.
* `NodeSubtree` — the sub-derivation at a node, and families on nodes.
* `FragmentCut` — cutting a derivation at any node, and the injectivity of filling and splicing.
* `FragmentHoleGraft` — the holes of a graft, and plugging one fragment at one hole.
* `NodeCountFiberFinite` — every statistic that bounds the size has finite fibres.
* `ChargedDerivation` — the product of an assignment over a derivation, its in-component and hanging
  factors, minimal derivations.

### Productivity and masks

* `ProductiveDepth` — the productive set, the worklist stages and the productive depth (the stage at
  which a rule is admitted), with `depth ≤ |V|`.
* `DepthDecreasingProduction` — at every productive rule, a production into rules of smaller
  productive depth.
* `ProductiveDepthDecreasingProduction` — the same production with productive references, on any
  skeleton.
* `ProductiveWithCost` — productivity does not read the surcharges.
* `Masks` — the productivity test through kept productions, the subgraph of a kept set and its
  constant per-rule shares.
* `ObservedSupport` — the root of a complete derivation is productive through the productions it
  uses.

### Reachability and preconditioning

* `ReachProductivity` — the reach of a start: closed under references, carried along embeddings,
  as productivity is.
* `ReachAcyclicDerivations` — how the two reachabilities agree; on a productive skeleton, finitely
  many derivations iff every reached component is acyclic.
* `DescendantRestrict` — sets of rules closed under children and the sub-grammar they generate.

### The condensation: components, stays and exits

* `ReferenceComponents` — the dependency graph, its components, stays and exits, the stay
  multiplicity, the count below a production at an export vector, the cut skeleton, and what
  adding productions does to them.
* `ComponentStructure` — cyclic components and their shape, the cut skeleton, entry, the rank
  order.
* `ComponentShape` — the acyclic shape of a component, a property of the component.
* `DownClosureSize` — acyclic components and the down-closure of a rule.
* `ComponentDepth` — the order of the cyclic components, their depth (the number of cyclic
  components below), orders listing lower first.
* `LinearCycleChoice` — through an entry rule of a linear component, a cycle each of whose
  productions references the component once.
* `DerivationComponentForest` — how the nodes labelled in one component sit under one another.
* `ReturnGraftClosure` — completed runs inside a set of rules, their composition, the sizes of
  returns.
* `RepeatRulePeeling` — a derivation repeating a rule on a path sheds a completed return.
* `RunRepeatPeeling` — on a productive skeleton, a completed run inside a set of rules sheds a
  completed return or has bounded size.

### Maps of grammars and isomorphism

* `GrammarCoarsening` — coarsenings, the derivations they carry, and count aggregation.
* `NodeTransport` — a coarsening is a bijection on the nodes of a derivation.
* `GrammarIso` — isomorphisms of grammars; agreements on the sub-skeleton reachable from a rule,
  isomorphisms and merges of skeletons with starts.
* `GrammarIsoCompose` — isomorphisms compose, invert and restrict to masks.
* `SkeletonIsoInverse` — isomorphisms of skeletons with starts, from grammar isomorphisms;
  inverses.

## Main results

* `Skeleton.IsPositiveCharge.exists_floor` — a positive charge has a uniform positive lower
  bound, with no nonemptiness assumption.
* `Skeleton.isPositiveCharge_stepCharge`, `Skeleton.IsPositiveCharge.closed` — the
  step charge is positive; positivity survives positive combinations, products, maxima, minima
  and multiplication by `exp h` for any real production function `h`.
* `Skeleton.leastCharge_pos_iff` — on a skeleton with a production, the least charge is
  positive iff the charge is positive.
* `Skeleton.nonempty_derivation_iff`, `Skeleton.absorbing_iff_productive` — a complete
  derivation from `R` exists iff `R` is productive; no hypothesis on the skeleton.
* `Skeleton.finite_fiber_nodeCount` — on every skeleton, finitely many derivations have
  a given size.
* `Skeleton.mem_prodStage_depth`, `Skeleton.depth_le_card` — a productive rule is
  admitted at the worklist stage of its productive depth, and that depth is at most the number of
  rules.
* `DerivationNodes.Node.exists_cut_split` — every derivation is cut at any of its nodes into the
  fragment above (whose one hole is at the node) and the sub-derivation there; sizes add and the
  likelihood factors, at every row assignment.
* `Skeleton.exists_peel_of_repeatsRule`, `Skeleton.nodeCount_le_of_not_repeatsRule` —
  a derivation repeating a rule along a path sheds a completed return of positive size; one that
  repeats none has bounded size.
* `Skeleton.maskProductive_iff_maskSub_productive` — for a kept set,
  productivity through the kept productions is productivity of the masked subgraph.
* `Skeleton.reach_of_reach_of_mult_ne_zero` — the reach of a start is closed under
  references.
* `Skeleton.isProductive_map_of_embedding` — productivity is carried along an embedding that
  transports multiplicities and sends no reference outside its image.
* `DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent`,
  `DerivationCount.forall_reach_isAcyclicComponent_of_finite_derivation` — if every rule reached
  from `R` lies in an acyclic component, there are finitely many derivations from `R`; the converse
  holds on a productive skeleton.
* `Condensation.mem_component_iff` — `S` lies in the component of `R` iff `S = R` or each reaches
  the other by a nonempty chain.
* `Condensation.isStay_iff_stayMult_pos`, `Condensation.isExit_iff_stayMult_eq_zero` — a
  production stays in its component iff its stay multiplicity is positive, exits iff it is zero.
* `Condensation.exists_isExit_of_productive` — on a productive skeleton, every
  component has a rule with an exit production.
* `Condensation.strictlyBelow_of_mult_ne_zero` — a reference leaving a component goes strictly below
  every rule of it.
* `Condensation.sum_cutGraph_mult_le_one_of_isLinearComponent` — in a linear component every
  production stays at most once.
* `Skeleton.exists_isAdmissibleOrder` — the cyclic components can be listed with every
  component after every component below it.
* `GrammarCoarsening.Coarsening.prodCount_forget`, `GrammarCoarsening.Coarsening.forget_inj` — a
  coarsening aggregates use counts with no hypothesis, and is injective on derivations when every
  production map is.

## Modeling decisions

* **A production records counts, not order.** `mult R p S` is how many times production `p` of
  `R` references `S`; reference order and tokens are not modelled beyond the surcharge `cost`.
  `Production R` is a finite type per rule.
* **Derivations are complete trees.** `Skeleton.Derivation R` is an inductive tree; its
  size is the node count, `DerivationLaw.nodeCount`. Fragments carry holes, and
  cuts and splices are stated with sizes and likelihood products at an arbitrary row assignment.
* **Two reachabilities.** The reach of a start, `Skeleton.Reach`, includes the start; the
  dependency graph's `Condensation.ReachByStep` asks for a nonempty chain. A component is a strongly
  connected component of the dependency graph; "strictly below" is reachable and outside the
  component. Components are indexed by their rules.
* **Preconditioning** keeps the rules reachable from the start, as a grammar on the subtype of
  reached rules.
* **Maps.** A coarsening is a structural arrow from a fine grammar to a coarse one; an
  isomorphism of grammars matches rules, productions and multiplicities; an isomorphism of
  skeletons with starts also keeps the surcharge and the start.
* **Real-valued objects.** Operators, surcharges and rows are real. The surcharge is nonnegative by
  a field of the skeleton; the signs of states, charges and rows are explicit hypotheses.

## Scope

* Nothing in this folder prices a grammar: the fixed point of the charged operator is in
  `ChargedOperator/`, charges and admissibility in `Charge/`, the pricing output in `Pricing/`,
  and the derivation law in `DerivationLaw/`.
* The productivity predicate `Skeleton.IsProductive` is in `ProductiveDepth`, and the
  components with their stays and exits (`Condensation.component`, `Condensation.IsStay`,
  `Condensation.IsExit`) are in `ReferenceComponents`. The size `DerivationLaw.nodeCount` read here
  is named outside the folder, with the branching process.
* No trichotomy of components is proved here, and no inhabitant of the linear or branching
  shape is exhibited; non-vacuity rests on witness grammars built elsewhere.
* The peel and the run decomposition are existence statements with crude size bounds; no
  canonical cut, no growth rate.
* No isomorphism between a refinement's quotient and the original grammar is built here; the
  production clause of that round trip is in `StructureChange/QuotientRoundTrip`. Nothing here
  relates a coarsening or an isomorphism to charges, solved charges or laws; the transport of the
  pricing is in `StructureChange/`.

## Tags

skeleton, grammar, production, derivation, productivity, reachability, preconditioning,
mask, condensation, component, coarsening, isomorphism
-/
