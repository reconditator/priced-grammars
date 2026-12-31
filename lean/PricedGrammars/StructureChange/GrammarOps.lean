/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.StructureChange.KeptRestriction
public import PricedGrammars.StructureChange.ReplicatingDuplication
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask

/-!
# Grammar operations in pricing coordinates: restriction, union, composition, constraint

Four skeleton operations hand an admissible grammar (or several) to the pricing as a new skeleton, a
charge and shares, which are then re-solved: the *restriction to the productive part* (delete
the rules with no finite derivation and every production referencing one, then precondition), the
*union* of grammars under a fresh start rule (with the *model average* as the union at the start
shares realising given mixture weights), the *composition* `G₁[X := s₂]`, and the *constraint* by
a deterministic bottom-up tree automaton (replicate every rule by the states, add a fresh start
with one production to each copy of the start, and restrict along the transitions: the restriction
along a kept family, `restrictToKept`, at the productions consistent with the transitions and, at
the fresh start, those of the accepting states). The
conditional law of a pricing given acceptance, read on the constrained grammar, names a target
law; the chart's read-off of it, the conditional share vector, is reported, and may be installed as
a chart-defined share operation; never an estimate.

## Main definitions

* `productiveSet`, `productiveMask` — the productive rules (`Skeleton.IsProductive` of
  `PricedGrammars.Skeleton.ProductiveDepth`: a finite derivation applying a production at every
  node), and the productions all of whose references are such rules.
* `Skeleton.productiveRestriction` — the restriction to the productive part on the productive
  rules, every rule of which keeps a production.
* `Skeleton.restrictToProductive`, `productiveReachSet`, `restrictStart`,
  `restrictToProductiveProdFun`, `restrictCoarsening`, `restrictToProductive_prod_nonempty` — the
  restriction to the productive part at a productive start `s` (formed under the proof
  `hs : G.IsProductive s`), its rules, its start, a production function read on it, its coarsening
  onto `G`, and the production every rule keeps.
* `Skeleton.IsProductive` — the restriction to the productive part is refused at a start that does
  not derive.
* `Skeleton.IsOrphanUnder`, `IsMaskOrphan`, `IsRestrictionOrphan` — a rule reachable before a
  change and not after; under a mask (along the productions of a family, no masked grammar
  formed), and under the restriction to the productive part.
* `Skeleton.maskForget` — a derivation of a kept subgraph read in the grammar.
* `Skeleton.addStart`, `addStartProdFun`, `addStartEmbed`, `addStartForget`,
  `addStartRoot` — a fresh start rule with one production per index (over a nonempty index type),
  production functions on it, and derivations moved across it.
* `Skeleton.sigmaGraph`, `sigmaProdFun`, `sigmaEmbed` — the disjoint sum of a family of
  grammars.
* `Skeleton.unionGraph`, `unionTarget`, `unionProdFun`, `unionEmbed` — the union of a nonempty
  family, production functions on it (start charges `γ°`, start shares), and a component's
  derivation under the fresh start.
* `Skeleton.startProdCharge`, `startShares`, `componentStartChargedLfp`,
  `modelAverageShares`, `diversityStartCharge` — `Γ̄^⊔_i = γ°_i + Γ̄_i(s_i)`, the start shares
  `m^⊔_i = k·ν_i·Γ̄^⊔_i / Σ_j ν_j·Γ̄^⊔_j` realising mixture weights `ν`, the model average's shares,
  and the Diversity start charges `1/eff_D(s_i)`.
* `Skeleton.composeGraph`, `composeStart`, `composeProdFun` — the composition
  `G₁[X := s₂]`, its start, and production functions on it.
* `Skeleton.TreeAutomaton`, `TreeAutomaton.evalState`, `TreeAutomaton.IsAcceptedBy` — the
  constraint automaton, the state of a derivation, acceptance.
* `TreeAutomaton.transitionMask`, `acceptingTarget`, `stateTarget`, `productStart`,
  `constraintKept`, `IsConstrainRefused`, `ConstrainedRule`, `constrainedGrammar`,
  `constrainedStart`, `constrainedProdFun`, `constrainedCharge`, `constrainedForget` — the copies of
  the start at the accepting states and at all states, the product skeleton with a fresh start (over
  a nonempty state type) and the transitions and accepting states as its kept family, the refusal,
  the constrained grammar `G_𝒜` (the restriction along the transitions, formed when its fresh start
  derives within them; its rules and its start), the carried charge (with supplied charges at the
  fresh start), and forgetting the states of a derivation.
* `TreeAutomaton.evalOp`, `evalProb`, `conditionalRawRows`, `conditionalRows`,
  `conditionalShares` — the evaluation probabilities `P_𝒜(R, q)` as a Kleene supremum, the
  conditional rows given acceptance on `G_𝒜` (a named target law), and the chart's read-off of them
  `m_𝒜` (reported, and may be installed as a chart-defined share operation; never an estimate).

## Main results

* `Skeleton.isMaskOrphan_iff` — the orphans of a mask by any family of productions, unfolded:
  reachable from the start in `G`, not reached along the family.
* `Skeleton.isMaskOrphan_iff_maskSub` — for a kept set, reach in its masked grammar is reach
  along its productions (`Skeleton.mem_reachSet_maskSub_iff_usedReaches`), so its orphans are the
  rules reachable in `G` and not in the masked grammar.
* `Skeleton.isRestrictionOrphan_iff` — at a start that derives, the restriction orphans are the
  orphans of the change onto `restrictToProductive`.
* `Skeleton.TreeAutomaton.not_isConstrainRefused_iff`,
  `TreeAutomaton.constrainedForget_isSome_formed` — the constraint is formed exactly when the
  fresh start derives within the transitions; forgetting the states of a
  derivation from its start always reads a derivation of `G`.
* `Skeleton.TreeAutomaton.mem_transitionMask` — the transition mask of the constrained
  grammar, unfolded.
* `Skeleton.addStart_prod_nonempty` — on grammars, every rule of the skeleton with a fresh start
  keeps a production.
* `Skeleton.composeGraph_prodCharge_inl`, `Skeleton.composeGraph_chargedPhiAtShares_inl` — at a kept
  rule of `G₁`, the production charge and the operator of the composition are those of `G₁` at the
  pulled-back state, under a charge of `G₁` agreeing with the composition's there; the operator is
  read at composed shares.
* `Skeleton.composeProdFun_isUnnormalizedShares` — composing two positive unnormalised share
  assignments gives positive unnormalised shares.

## Modeling decisions

* **Pricing coordinates only.** Every operation builds a skeleton, a charge and shares; the pricing
  of the result is its own from-zero solve (`chargedLfp`) and its probabilities are outputs
  (`chart`). No probability row of an input grammar is edited, mixed, floored or renormalised. The
  conditional rows given acceptance name a target law: `conditionalRawRows` is computed from the
  rows of a law `P` of `G` by multiplying by evaluation probabilities and dividing by `P_𝒜(R, q)`
  (the start row by `Σ P_𝒜(s, q)` over accepting `q`); it is not the pricing output of a charge and
  a share vector. The chart's read-off of them `conditionalShares` is reported, and may be installed
  on the constrained grammar as a chart-defined share operation; never an estimate. Otherwise the
  constrained grammar is priced at other shares (equal shares, or shares estimated from counts).
* **Charges are separate production functions.** The `cost` field of every constructed skeleton
  is filled (inherited, `0` at fresh productions) only because the structure requires it; it is
  never read. Charges and shares are production functions built by `addStartProdFun`,
  `unionProdFun`, `composeProdFun`, `constrainedProdFun`, at any real values.
* **Rules with no production are deleted.** A restriction that produces rules with no production
  (a copy `⟨R, q⟩` reached by no transition) must delete them, so the restriction reads
  `IsProductive`.
* **The restriction is formed on the surviving rules.** `restrictToProductive s hs` is defined
  directly on the productive rules reachable from `s` along the productions all of whose
  references are productive, each with those productions; no skeleton with an emptied rule is
  formed. `productiveRestriction` is the restriction on all productive rules, without a start.
* **The mask orphan is read along the family.** `IsMaskOrphan A s R` takes any family `A` of
  productions, a family that keeps nothing at some rule included, and reads "not reached after
  the mask" as reach along the productions of `A` (`CountFlow.UsedReaches`); the masked grammar,
  formed only for a kept set, gives the same reading there (`isMaskOrphan_iff_maskSub`).
* **The constraint is a restriction along a kept family.** The product skeleton with a fresh
  start `productStart G Q s` keeps every replicated production at every copy and has a fresh
  production per state; it reads the states and not the automaton, which enters through the kept
  family alone. The transitions (`transitionMask`) and the fresh productions of the
  accepting states are its kept family `constraintKept s`, and the
  constrained grammar is `restrictToKept` along it from the fresh start, formed under
  `hs : ¬ IsConstrainRefused s`. Its rules are a subtype (`ConstrainedRule`) of the copies with
  the fresh start.
* **Fresh starts.** `addStart G target` adds the rule `none` with productions indexed by a finite
  nonempty type `ι` (`[Nonempty ι]`: the fresh rule has a production), the production `i`
  referencing `target i` once. The union uses it over the disjoint sum with `ι` the component index
  (the union of no grammars is not formed), the constraint over the replicating duplication with
  `ι` the states (`[Nonempty Q]`: the automaton has a state), the kept family selecting the
  accepting ones. The charge of a fresh production is supplied (`γ°` for a union, `γ₀` for a
  constraint, read at the accepting states).
* **The disjoint sum** has rules `Σ i, V i`; a production of `⟨i, R⟩` references `⟨j, S⟩` through a
  transport of `S` along `j = i`. Rules of the components may have any universe; the index type and
  the fresh start's production type live in `Type`.
* **Composition** has rules `{R // R ≠ X} ⊕ V₂`: the references of `G₁` to `X` count as references
  to `s₂`, `G₂` is untouched. The composition is not packaged as a structure change: a derivation
  of `G₁` using `X` has no image without a derivation of `G₂`, so there is no total tree map.
* **Start shares.** `startShares γ₀ Γ₀ ν` is the closed form of the chart's read-off on the start
  row of a union; that it is that read-off is a theorem, not the definition. The model average takes
  `Γ₀` to be the components' from-zero solves at their starts.
* **The automaton reads productions.** `step R p c` takes a state tuple `c` on the child
  occurrences of `p`, the `ReplicatingDuplication.ValueTuple` at the constant state family,
  so a production `⟨p, c⟩` of the replicating duplication by states carries exactly the data of a
  transition. The rules have type `V : Type`, as the replicating duplication requires.
* **States of derivations are optional.** `evalState` is `Option`-valued. Acceptance asks for an
  accepting state.
* **Forgetting states goes through the product skeleton.** The restriction along the transitions
  coarsens onto the product skeleton with a fresh start, which removed no production; the fresh
  root is dropped by `addStartRoot`, whose `Option` `constrainedForget` keeps (it is never `none`:
  `constrainedForget_isSome_formed`). It uses the forgetful coarsening of the replicating
  duplication.
* **Evaluation probabilities without an existence theorem.** `evalProb P R q` is the real supremum
  of the iterates of `evalOp P` from zero, total with no hypothesis on `P`.

## Junk values

* `restrictToProductive` is not formed at a non-productive start: it takes the proof that the
  start derives; the refusal is `¬ G.IsProductive s`.
* `startShares` is `0` where `Σ_j ν_j·Γ̄^⊔_j = 0`; `componentStartChargedLfp` inherits the junk
  value of `chargedLfp`; `diversityStartCharge` is `0` where the Diversity field vanishes.
* `evalProb` is `0` at a coordinate whose iterates are unbounded above; `conditionalRawRows` is `0`
  where a denominator vanishes; `conditionalShares` inherits the junk values of `chart`, `evalProb`
  and `chartInv`.

## Scope

Definitions and their unfolding lemmas (`_apply`, `_eq`, `_iff`, `_mult_*`), the non-emptiness of
the restriction's productions, that forgetting the states is never
`none` (`TreeAutomaton.constrainedForget_isSome_formed`), plus three lemmas
reading the composition at a kept rule of `G₁` (its production charge, its operator, its
unnormalised shares). Nothing here proves that a restriction, union, composition or constrained
grammar is admissible, that restriction is refused exactly when the start is lost, that
preconditioning removes exactly the non-productive and orphaned rules, that the union keeps each
component's solved charges, that the start shares price the start row at `ν` or that the union's
law is the mixture of the components' laws, that the composition keeps `G₂`'s pricing, that
forgetting states is a bijection onto the accepted derivations, that `evalProb` is the least
solution of the evaluation equations or a probability, that the conditional rows are a strictly
positive subcritical law or the conditional law given acceptance, or any bound on the size of the
constrained grammar. The charge of the fresh start production of a constrained grammar under an
inherited charge is a supplied value; no choice of it is made here. The conditional rows are
computed from the rows of a law of `G` and its evaluation probabilities (the textbook conditioning
of a branching law on acceptance); they enter the pricing only through the chart's read-off of them,
a share vector on the constrained grammar.

## Tags

grammar, restriction, productive part, orphan, union, model average, composition, tree automaton,
constraint, conditional law, chart, read-off
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### Productive rules and the restriction to the productive part -/

section Restriction

variable {V : Type*} [Fintype V] (G : Skeleton V)

open Classical in
/-- The **productive rules** as a `Finset`, formed with classical decidability. -/
noncomputable def productiveSet : Finset V := Finset.univ.filter G.IsProductive

/-- Membership in the productive rules. -/
@[simp]
theorem mem_productiveSet {R : V} : R ∈ G.productiveSet ↔ G.IsProductive R := by
  classical
  simp [productiveSet]

open Classical in
/-- The **productive kept set**: at every rule, the productions all of whose referenced rules
are productive. Formed with classical decidability. -/
noncomputable def productiveMask (R : V) : Finset (G.Production R) :=
  Finset.univ.filter fun p => ∀ S, G.mult R p S ≠ 0 → G.IsProductive S

/-- Membership in the productive kept set. -/
@[simp]
theorem mem_productiveMask {R : V} {p : G.Production R} :
    p ∈ G.productiveMask R ↔ ∀ S, G.mult R p S ≠ 0 → G.IsProductive S := by
  classical
  simp [productiveMask]

/-- **The restriction to the productive part**: the productive rules, each with the productions
all of whose referenced rules are productive, with their multiplicities and costs. Every rule keeps
a production (`Skeleton.nonempty`). -/
noncomputable def productiveRestriction : Skeleton {R : V // R ∈ G.productiveSet} where
  Production R := {p : G.Production R.1 // p ∈ G.productiveMask R.1}
  eFin R := FinsetCoe.fintype (G.productiveMask R.1)
  nonempty R := by
    obtain ⟨R, hR⟩ := R
    cases (G.mem_productiveSet).1 hR with
    | step p h => exact ⟨⟨p, (G.mem_productiveMask).2 h⟩⟩
  mult R p S := G.mult R.1 p.1 S.1
  cost R p := G.cost R.1 p.1
  cost_nonneg R p := G.cost_nonneg R.1 p.1

/-- The multiplicities of the restriction to the productive part are the ambient ones. -/
@[simp]
theorem productiveRestriction_mult (R : {R : V // R ∈ G.productiveSet})
    (p : G.productiveRestriction.Production R) (S : {R : V // R ∈ G.productiveSet}) :
    G.productiveRestriction.mult R p S = G.mult R.1 p.1 S.1 := rfl

/-- A productive start as a rule of the restriction to the productive part. -/
def productiveStart {s : V} (hs : G.IsProductive s) : {R : V // R ∈ G.productiveSet} :=
  ⟨s, (G.mem_productiveSet).2 hs⟩

open Classical in
/-- **The rules of the restriction to the productive part at a productive start `s`**: the
productive rules reachable from `s` in `productiveRestriction`. -/
noncomputable def productiveReachSet (s : V) (hs : G.IsProductive s) : Finset V :=
  Finset.univ.filter fun R => ∃ hR : R ∈ G.productiveSet,
    G.productiveRestriction.Reach (G.productiveStart hs) ⟨R, hR⟩

/-- **Membership in the restriction to the productive part at a productive start `s`**: a rule `R`
belongs to it exactly when it is reached from `s` along productions all of whose referenced rules
are productive. -/
theorem mem_productiveReachSet {s : V} (hs : G.IsProductive s) {R : V} :
    R ∈ G.productiveReachSet s hs ↔
      CountFlow.UsedReaches G (fun T q => q ∈ G.productiveMask T) s R := by
  classical
  simp only [productiveReachSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hR, h⟩
    have key : ∀ T : {R : V // R ∈ G.productiveSet},
        G.productiveRestriction.Reach (G.productiveStart hs) T →
          CountFlow.UsedReaches G (fun T q => q ∈ G.productiveMask T) s T.1 := by
      intro T hT
      induction hT with
      | refl => exact .refl
      | step _ q _ hm ih => exact ih.step q.1 q.2 hm
    exact key _ h
  · intro h
    induction h with
    | refl => exact ⟨(G.mem_productiveSet).2 hs, .refl⟩
    | step _ q hq hm ih =>
        obtain ⟨_, ih⟩ := ih
        exact ⟨(G.mem_productiveSet).2 ((G.mem_productiveMask).1 hq _ hm),
          ih.step (q := ⟨q, hq⟩) trivial hm⟩

/-- The productive start `s` lies in the restriction to the productive part at `s`. -/
theorem self_mem_productiveReachSet {s : V} (hs : G.IsProductive s) :
    s ∈ G.productiveReachSet s hs :=
  (G.mem_productiveReachSet hs).2 .refl

/-- Every rule of the restriction to the productive part at a productive start `s` is productive. -/
theorem isProductive_of_mem_productiveReachSet {s : V} (hs : G.IsProductive s) {R : V}
    (hR : R ∈ G.productiveReachSet s hs) : G.IsProductive R := by
  classical
  simp only [productiveReachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hR
  exact (G.mem_productiveSet).1 hR.1

/-- **The restriction to the productive part at a productive start `s`**: the productive rules
reachable from `s` along productions all of whose referenced rules are productive, each with those
productions, their multiplicities and costs. Formed only when the start derives (`hs`); every rule
keeps a production (`restrictToProductive_prod_nonempty`). -/
noncomputable def restrictToProductive (s : V) (hs : G.IsProductive s) :
    Skeleton {R : V // R ∈ G.productiveReachSet s hs} where
  Production R := {p : G.Production R.1 // p ∈ G.productiveMask R.1}
  eFin R := FinsetCoe.fintype (G.productiveMask R.1)
  nonempty R := by
    cases G.isProductive_of_mem_productiveReachSet hs R.2 with
    | step p h => exact ⟨⟨p, (G.mem_productiveMask).2 h⟩⟩
  mult R p S := G.mult R.1 p.1 S.1
  cost R p := G.cost R.1 p.1
  cost_nonneg R p := G.cost_nonneg R.1 p.1

/-- The productions of the restriction to the productive part at a productive start `s` are the kept
productions of `G`. -/
@[simp]
theorem restrictToProductive_production (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    (G.restrictToProductive s hs).Production R =
      {p : G.Production R.1 // p ∈ G.productiveMask R.1} :=
  rfl

/-- The multiplicities of the restriction to the productive part at a productive start `s` are the
ambient ones. -/
@[simp]
theorem restrictToProductive_mult (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) (p : (G.restrictToProductive s hs).Production R)
    (S : {R : V // R ∈ G.productiveReachSet s hs}) :
    (G.restrictToProductive s hs).mult R p S = G.mult R.1 p.1 S.1 := rfl

/-- The costs of the restriction to the productive part at a productive start `s` are the ambient
ones. -/
@[simp]
theorem restrictToProductive_cost (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs})
    (p : (G.restrictToProductive s hs).Production R) :
    (G.restrictToProductive s hs).cost R p = G.cost R.1 p.1 := rfl

/-- **Every rule of the restriction to the productive part at a productive start `s` keeps a
production**: a productive rule has a production all of whose referenced rules are productive. -/
theorem restrictToProductive_prod_nonempty (s : V) (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    Nonempty ((G.restrictToProductive s hs).Production R) := by
  cases G.isProductive_of_mem_productiveReachSet hs R.2 with
  | step p h => exact ⟨⟨p, (G.mem_productiveMask).2 h⟩⟩

/-- The productive start `s` as a rule of the restriction to the productive part at `s`. -/
def restrictStart (s : V) (hs : G.IsProductive s) : {R : V // R ∈ G.productiveReachSet s hs} :=
  ⟨s, G.self_mem_productiveReachSet hs⟩

/-- A production function of `G` read on the restriction to the productive part at a productive
start `s`. -/
def restrictToProductiveProdFun (s : V) (hs : G.IsProductive s) (f : G.ProdFun) :
    (G.restrictToProductive s hs).ProdFun :=
  fun R p => f R.1 p.1

/-- Unfolding a production function read on the restriction to the productive part at a productive
start `s`. -/
@[simp]
theorem restrictToProductiveProdFun_apply (s : V) (hs : G.IsProductive s) (f : G.ProdFun)
    (R : {R : V // R ∈ G.productiveReachSet s hs})
    (p : (G.restrictToProductive s hs).Production R) :
    G.restrictToProductiveProdFun s hs f R p = f R.1 p.1 := rfl

/-- **The restriction to the productive part at a productive start `s` coarsens onto `G`**: a rule
to itself, a kept production to itself. -/
noncomputable def restrictCoarsening (s : V) (hs : G.IsProductive s) :
    GrammarCoarsening.Coarsening (G.restrictToProductive s hs) G where
  vmap := Subtype.val
  emap := fun _ p => p.1
  ref := fun R p =>
    { toFun := fun x => ⟨⟨x.1, (G.mem_productiveReachSet hs).2
          (((G.mem_productiveReachSet hs).1 R.2).step p.1 p.2
            fun h0 => (Fin.cast h0 x.2).elim0)⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ref_fst := fun _ _ _ => rfl

/-- A rule `R` of `G` is **orphaned** by a change onto `G'` with origin map `e` (a rule of `G'`
comes from `e R'`, or is new when `e R' = none`), from the start `s` of `G` and the start `s'` of
`G'`: `R` is reachable from `s` in `G`, and no rule of `G'` coming from `R` is reachable from `s'`
in `G'`. -/
def IsOrphanUnder {V' : Type*} [Fintype V'] (G' : Skeleton V') (e : V' → Option V) (s : V)
    (s' : V') (R : V) : Prop :=
  G.Reach s R ∧ ¬ ∃ R' : V', e R' = some R ∧ G'.Reach s' R'

/-- A rule is **orphaned by the mask** of a family `A` of productions (one finite set `A R` at
every rule, possibly empty) at the start `s`: reachable from `s` in `G`, and not reached from `s`
along the productions of `A`. No masked grammar is formed. -/
def IsMaskOrphan (A : ∀ R, Finset (G.Production R)) (s R : V) : Prop :=
  G.Reach s R ∧ ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R

/-- Unfolding the mask orphan: reachable from `s` in `G`, not reached from `s` along `A`. -/
theorem isMaskOrphan_iff (A : ∀ R, Finset (G.Production R)) (s R : V) :
    G.IsMaskOrphan A s R ↔
      G.Reach s R ∧ ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R :=
  Iff.rfl

/-- **The mask orphans of a kept set, read on its masked grammar**: reachable from `s` in `G`, not
reached from `s` in `G.maskSub A`. -/
theorem isMaskOrphan_iff_maskSub (A : G.KeptSet) (s R : V) :
    G.IsMaskOrphan A s R ↔ G.Reach s R ∧ ¬ (G.maskSub A).Reach s R := by
  rw [isMaskOrphan_iff, ← (G.maskSub A).mem_reachSet, mem_reachSet_maskSub_iff_usedReaches]

/-- A rule is **orphaned by the restriction to the productive part** at the start `s`: reachable
from `s` in `G` and, where `s` derives, not a rule of the restriction at `s` (where `s` does not
derive, every reachable rule is orphaned). -/
def IsRestrictionOrphan (s R : V) : Prop :=
  G.Reach s R ∧ ∀ hs : G.IsProductive s, R ∉ G.productiveReachSet s hs

/-- Every rule of the restriction to the productive part at a productive start `s` is reached from
its start. -/
private theorem reach_restrictStart {s : V} (hs : G.IsProductive s)
    (R : {R : V // R ∈ G.productiveReachSet s hs}) :
    (G.restrictToProductive s hs).Reach (G.restrictStart s hs) R := by
  obtain ⟨R, hR⟩ := R
  have key : ∀ T : V, CountFlow.UsedReaches G (fun T q => q ∈ G.productiveMask T) s T →
      ∀ hT : T ∈ G.productiveReachSet s hs,
        (G.restrictToProductive s hs).Reach (G.restrictStart s hs) ⟨T, hT⟩ := by
    intro T hT
    induction hT with
    | refl => exact fun _ => .refl
    | step h q hq hm ih =>
        intro _
        exact (ih ((G.mem_productiveReachSet hs).2 h)).step (q := ⟨q, hq⟩) trivial hm
  exact key R ((G.mem_productiveReachSet hs).1 hR) hR

/-- **The restriction orphan is the orphan of the restriction**: at a start that derives, a rule
is orphaned by the restriction to the productive part exactly when it is orphaned under the change
onto `restrictToProductive s hs` (origin map the inclusion of its rules, start `restrictStart`). -/
theorem isRestrictionOrphan_iff {s : V} (hs : G.IsProductive s) (R : V) :
    G.IsRestrictionOrphan s R ↔
      G.IsOrphanUnder (G.restrictToProductive s hs) (fun R' => some R'.1) s
        (G.restrictStart s hs) R := by
  refine and_congr_right fun _ => ⟨fun h ⟨R', he, _⟩ => h hs (Option.some_inj.1 he ▸ R'.2),
    fun h hs' hR => h ⟨⟨R, hR⟩, rfl, G.reach_restrictStart hs ⟨R, hR⟩⟩⟩

/-- **A derivation of the kept subgraph of a kept set `A` read in `G`**, as an `Option` that is
never `none` (`Skeleton.exists_maskForget_eq_some`). -/
def maskForget (A : G.KeptSet) :
    ∀ {R : V}, (G.maskSub A).Derivation R → Option (G.Derivation R)
  | R, .node p ch =>
      if h : ∀ S (k : Fin (G.mult R p.1 S)), (maskForget A (ch S k)).isSome then
        some (.node p.1 fun S k => (maskForget A (ch S k)).get (h S k))
      else none

end Restriction

/-! ### A fresh start rule -/

section FreshStart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A fresh start rule** over `G`: the rules of `G` together with a new rule `none`, whose
productions are indexed by `ι`; the production `i` references the rule `target i` once. The rules
`some R` keep their productions and multiplicities, and reference `none` nowhere. The `cost` field
(never read) is `0` at the fresh productions and inherited elsewhere. It is formed over a nonempty
index type, so that the fresh rule has a production. -/
def addStart {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V) : Skeleton (Option V) where
  Production
    | none => ι
    | some R => G.Production R
  eFin
    | none => inferInstance
    | some R => G.eFin R
  nonempty := fun R => by cases R <;> infer_instance
  mult
    | none, i, S => if S = some (target i) then 1 else 0
    | some _, _, none => 0
    | some R, p, some S => G.mult R p S
  cost
    | none, _ => 0
    | some R, p => G.cost R p
  cost_nonneg
    | none, _ => le_rfl
    | some R, p => G.cost_nonneg R p

variable {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)

/-- **Every rule of the skeleton with a fresh start keeps a production**: the fresh rule has one
production per index. -/
theorem addStart_prod_nonempty :
    ∀ x, Nonempty ((G.addStart target).Production x)
  | none => ⟨(Classical.arbitrary ι : ι)⟩
  | some R => inferInstanceAs (Nonempty (G.Production R))

/-- The fresh production `i` references `target i` once. -/
@[simp]
theorem addStart_mult_none (i : ι) (S : Option V) :
    (G.addStart target).mult none i S = if S = some (target i) then 1 else 0 := rfl

/-- An old production keeps its multiplicities. -/
@[simp]
theorem addStart_mult_some (R : V) (p : G.Production R) (S : V) :
    (G.addStart target).mult (some R) p (some S) = G.mult R p S := rfl

/-- An old production does not reference the fresh rule. -/
@[simp]
theorem addStart_mult_some_none (R : V) (p : G.Production R) :
    (G.addStart target).mult (some R) p none = 0 := rfl

/-- A production function on the skeleton with a fresh start: `f₀ i` at the fresh production `i`,
`f` at the old productions. -/
def addStartProdFun (f : G.ProdFun) (f₀ : ι → ℝ) : (G.addStart target).ProdFun
  | none, i => f₀ i
  | some R, p => f R p

/-- A production function at a fresh production. -/
@[simp]
theorem addStartProdFun_none (f : G.ProdFun) (f₀ : ι → ℝ) (i : ι) :
    G.addStartProdFun target f f₀ none i = f₀ i := rfl

/-- A production function at an old production. -/
@[simp]
theorem addStartProdFun_some (f : G.ProdFun) (f₀ : ι → ℝ) (R : V) (p : G.Production R) :
    G.addStartProdFun target f f₀ (some R) p = f R p := rfl

/-- **A derivation of `G` read in the skeleton with a fresh start**, at the old rule it starts
from. -/
def addStartEmbed : ∀ {R : V}, G.Derivation R → (G.addStart target).Derivation (some R)
  | _, .node p ch => .node p fun
      | none => fun k => k.elim0
      | some S => fun k => addStartEmbed (ch S k)

/-- **A derivation from an old rule of the skeleton with a fresh start, read in `G`**: the same
derivation with the rules unwrapped (no node of it lies at the fresh rule). -/
def addStartForget : ∀ {x : Option V}, (G.addStart target).Derivation x →
    ∀ R : V, x = some R → G.Derivation R
  | _, .node p ch, R, hx => .node (hx ▸ p : (G.addStart target).Production (some R)) fun S k =>
      addStartForget (ch (some S) (Fin.cast (by subst hx; rfl) k)) S rfl

/-- **The root step of a derivation from the fresh start**: its start production `i` and the
derivation of `G` below it, from `target i`. -/
def addStartRoot : ∀ {x : Option V}, (G.addStart target).Derivation x → x = none →
    Option (Σ i : ι, G.Derivation (target i))
  | _, .node p ch, hx => by
      subst hx
      exact some ⟨p, G.addStartForget target
        (ch (some (target p)) (Fin.cast (if_pos rfl).symm (0 : Fin 1))) (target p) rfl⟩

end FreshStart

/-! ### The start row of a union -/

section StartRow

variable {ι : Type} [Fintype ι]

/-- **The production charge of the start production** `i` of a union,
`Γ̄^⊔_i = γ°_i + Γ̄_i(s_i)`, from the start charge `γ°_i` and the state's value `Γ̄_i(s_i)` at the
start of `G i`. -/
def startProdCharge (γ₀ Γ₀ : ι → ℝ) (i : ι) : ℝ := γ₀ i + Γ₀ i

/-- **The start shares realising mixture weights `ν`** (the chart's read-off on the start row of a
union): `m^⊔_i = k·ν_i·Γ̄^⊔_i / Σ_j ν_j·Γ̄^⊔_j`, with `k = |ι|` and `Γ̄^⊔_i = γ°_i + Γ₀_i`. JUNK
VALUE: `0` when `Σ_j ν_j·Γ̄^⊔_j = 0` (Lean's `a / 0 = 0`). That these shares price the start row at
`ν` is a theorem, not part of the definition. -/
noncomputable def startShares (γ₀ Γ₀ ν : ι → ℝ) : ι → ℝ :=
  fun i => (Fintype.card ι : ℝ) * ν i * startProdCharge γ₀ Γ₀ i /
    ∑ j, ν j * startProdCharge γ₀ Γ₀ j

end StartRow

/-! ### The union of grammars -/

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  (G : ∀ i, Skeleton (V i))

/-- **The disjoint sum** of the grammars `G i`: the rules `⟨i, R⟩`, each with the productions of
`R` in `G i`; a production of `⟨i, R⟩` references `⟨j, S⟩` as often as `R` references `S` in
`G i` when `j = i`, and not at all otherwise. The `cost` field (never read) is inherited. -/
def sigmaGraph : Skeleton (Σ i, V i) where
  Production x := (G x.1).Production x.2
  eFin x := (G x.1).eFin x.2
  nonempty _ := inferInstance
  mult x p y := if h : y.1 = x.1 then (G x.1).mult x.2 p (h ▸ y.2) else 0
  cost x p := (G x.1).cost x.2 p
  cost_nonneg x p := (G x.1).cost_nonneg x.2 p

/-- Within one summand the multiplicities are those of the summand. -/
@[simp]
theorem sigmaGraph_mult_self (i : ι) (R : V i) (p : (G i).Production R) (S : V i) :
    (sigmaGraph G).mult ⟨i, R⟩ p ⟨i, S⟩ = (G i).mult R p S := by
  simp [sigmaGraph]

/-- Across summands there is no reference. -/
theorem sigmaGraph_mult_of_ne {i j : ι} (h : j ≠ i) (R : V i) (p : (G i).Production R) (S : V j) :
    (sigmaGraph G).mult ⟨i, R⟩ p ⟨j, S⟩ = 0 := by
  simp [sigmaGraph, h]

/-- A production function on the disjoint sum, read summand by summand. -/
def sigmaProdFun (f : ∀ i, (G i).ProdFun) : (sigmaGraph G).ProdFun :=
  fun x p => f x.1 x.2 p

/-- Unfolding a production function on the disjoint sum. -/
@[simp]
theorem sigmaProdFun_apply (f : ∀ i, (G i).ProdFun) (i : ι) (R : V i) (p : (G i).Production R) :
    sigmaProdFun G f ⟨i, R⟩ p = f i R p := rfl

/-- **A derivation of `G i` read in the disjoint sum**, at the summand `i`. -/
def sigmaEmbed (i : ι) : ∀ {R : V i}, (G i).Derivation R → (sigmaGraph G).Derivation ⟨i, R⟩
  | R, .node p ch => .node p fun y k =>
      if h : y.1 = i then
        GrammarCoarsening.relabel (show (⟨i, h ▸ y.2⟩ : Σ i, V i) = y by
            obtain ⟨j, S⟩ := y
            subst h
            rfl)
          (sigmaEmbed i (ch (h ▸ y.2) (Fin.cast (by simp only [sigmaGraph, dif_pos h]) k)))
      else (Fin.cast (by simp only [sigmaGraph, dif_neg h]) k).elim0

variable [∀ i, DecidableEq (V i)]

/-- The starts of the grammars `G i`, read in the disjoint sum. -/
def unionTarget (s : ∀ i, V i) (i : ι) : Σ i, V i := ⟨i, s i⟩

/-- **The union** of the grammars `G i` with starts `s i`: the disjoint sum with a fresh start
rule `none` whose production `i` references the start `⟨i, s i⟩` once. It is formed over a
nonempty index type: the union of no grammars is no grammar. -/
def unionGraph [Nonempty ι] (s : ∀ i, V i) : Skeleton (Option (Σ i, V i)) :=
  (sigmaGraph G).addStart (unionTarget s)

/-- **A production function on the union**: `f₀ i` at the start production `i` (the start
charges `γ°_i`, or the start shares), and `f i` on the productions of `G i`. -/
def unionProdFun [Nonempty ι] (s : ∀ i, V i) (f : ∀ i, (G i).ProdFun) (f₀ : ι → ℝ) :
    (unionGraph G s).ProdFun :=
  (sigmaGraph G).addStartProdFun (unionTarget s) (sigmaProdFun G f) f₀

/-- A production function on the union at a start production. -/
@[simp]
theorem unionProdFun_none [Nonempty ι] (s : ∀ i, V i) (f : ∀ i, (G i).ProdFun) (f₀ : ι → ℝ)
    (i : ι) : unionProdFun G s f f₀ none i = f₀ i := rfl

/-- A production function on the union at a production of `G i`. -/
@[simp]
theorem unionProdFun_some [Nonempty ι] (s : ∀ i, V i) (f : ∀ i, (G i).ProdFun) (f₀ : ι → ℝ) (i : ι)
    (R : V i) (p : (G i).Production R) : unionProdFun G s f f₀ (some ⟨i, R⟩) p = f i R p := rfl

/-- **The start values of the components' from-zero solves** at charges `γ i` and shares `m i`: the
from-zero solve of `G i` read at its start `s i`. It inherits the junk value of
`chargedLfp`. -/
noncomputable def componentStartChargedLfp (s : ∀ i, V i) (γ m : ∀ i, (G i).ProdFun) : ι → ℝ :=
  fun i => (G i).chargedLfp (γ i) (m i) (s i)

/-- **The model average** at mixture weights `ν`: the shares of the union that keep every
component's shares `m i` and put the start shares realising `ν` (at the start charges `γ₀` and
the start values of the components' from-zero solves at `(γ i, m i)`) on the start row. The charge
of the model average is `unionProdFun G s γ γ₀`. -/
noncomputable def modelAverageShares [Nonempty ι] (s : ∀ i, V i) (γ m : ∀ i, (G i).ProdFun)
    (γ₀ ν : ι → ℝ) : (unionGraph G s).ProdFun :=
  unionProdFun G s m (startShares γ₀ (componentStartChargedLfp G s γ m) ν)

/-- **The Diversity start charges** of a union, `γ°_i = 1/eff_D(s_i)`: the reciprocal of the
Diversity field of `G i` at its start. JUNK VALUE: `0` where that field vanishes. -/
noncomputable def diversityStartCharge (s : ∀ i, V i) : ι → ℝ :=
  fun i => 1 / (G i).diversityExportVector (s i)

/-- **A derivation of `G i` read in the union**: the start production `i` above the derivation
read in the disjoint sum. -/
def unionEmbed [Nonempty ι] (s : ∀ i, V i) (i : ι) (τ : (G i).Derivation (s i)) :
    (unionGraph G s).Derivation none :=
  .node (show (unionGraph G s).Production none from i) fun y k =>
    if h : y = some (unionTarget s i) then
      GrammarCoarsening.relabel h.symm
        ((sigmaGraph G).addStartEmbed (unionTarget s) (sigmaEmbed G i τ))
    else (Fin.cast (by simp [unionGraph, h]) k).elim0

end Union

/-! ### Composition -/

section Composition

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- **The composition** `G₁[X := s₂]`: the rules of `G₁` other than `X`, and the rules of `G₂`.
Every reference to `X` in `G₁` is redirected to `s₂`; the productions of `X` are deleted; `G₂` is
unchanged and references no rule of `G₁`. The `cost` field (never read) is inherited. Rules of
`G₁` reachable only through `X` stay in the rule type; preconditioning removes them. -/
def composeGraph [DecidableEq V₂] : Skeleton ({R : V₁ // R ≠ X} ⊕ V₂) where
  Production
    | .inl R => G₁.Production R.1
    | .inr R => G₂.Production R
  eFin
    | .inl R => G₁.eFin R.1
    | .inr R => G₂.eFin R
  nonempty := fun R => by cases R <;> infer_instance
  mult
    | .inl R, p, .inl S => G₁.mult R.1 p S.1
    | .inl R, p, .inr S => if S = s₂ then G₁.mult R.1 p X else 0
    | .inr _, _, .inl _ => 0
    | .inr R, p, .inr S => G₂.mult R p S
  cost
    | .inl R, p => G₁.cost R.1 p
    | .inr R, p => G₂.cost R p
  cost_nonneg
    | .inl R, p => G₁.cost_nonneg R.1 p
    | .inr R, p => G₂.cost_nonneg R p

variable [DecidableEq V₂]

/-- In the composition a reference of `G₁` to `s₂` counts the references to `X`. -/
@[simp]
theorem composeGraph_mult_inl_inr (R : {R : V₁ // R ≠ X}) (p : G₁.Production R.1) (S : V₂) :
    (composeGraph G₁ X G₂ s₂).mult (.inl R) p (.inr S) = if S = s₂ then G₁.mult R.1 p X else 0 :=
  rfl

/-- In the composition the references of `G₁` among its kept rules are unchanged. -/
@[simp]
theorem composeGraph_mult_inl_inl (R S : {R : V₁ // R ≠ X}) (p : G₁.Production R.1) :
    (composeGraph G₁ X G₂ s₂).mult (.inl R) p (.inl S) = G₁.mult R.1 p S.1 := rfl

/-- In the composition `G₂` keeps its references. -/
@[simp]
theorem composeGraph_mult_inr_inr (R S : V₂) (p : G₂.Production R) :
    (composeGraph G₁ X G₂ s₂).mult (.inr R) p (.inr S) = G₂.mult R p S := rfl

/-- `G₂` references no rule of `G₁` in the composition. -/
@[simp]
theorem composeGraph_mult_inr_inl (R : V₂) (S : {R : V₁ // R ≠ X}) (p : G₂.Production R) :
    (composeGraph G₁ X G₂ s₂).mult (.inr R) p (.inl S) = 0 := rfl

/-- The start of the composition: the start `s₁ ≠ X` of `G₁`. -/
def composeStart (s₁ : V₁) (h : s₁ ≠ X) : {R : V₁ // R ≠ X} ⊕ V₂ := .inl ⟨s₁, h⟩

/-- **A production function on the composition**: `f₁` on the kept productions of `G₁`, `f₂` on
those of `G₂`. -/
def composeProdFun (f₁ : G₁.ProdFun) (f₂ : G₂.ProdFun) : (composeGraph G₁ X G₂ s₂).ProdFun
  | .inl R, p => f₁ R.1 p
  | .inr R, p => f₂ R p

/-- A production function on the composition at a production of `G₁`. -/
@[simp]
theorem composeProdFun_inl (f₁ : G₁.ProdFun) (f₂ : G₂.ProdFun) (R : {R : V₁ // R ≠ X})
    (p : G₁.Production R.1) : composeProdFun G₁ X G₂ s₂ f₁ f₂ (.inl R) p = f₁ R.1 p := rfl

/-- A production function on the composition at a production of `G₂`. -/
@[simp]
theorem composeProdFun_inr (f₁ : G₁.ProdFun) (f₂ : G₂.ProdFun) (R : V₂) (p : G₂.Production R) :
    composeProdFun G₁ X G₂ s₂ f₁ f₂ (.inr R) p = f₂ R p := rfl

end Composition

/-! ### Constraint automata and the constrained grammar -/

section Constraint

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A constraint automaton** over the productions of `G`: a deterministic bottom-up finite tree
automaton with states `Q`. At a production `p` of `R` and a state tuple `c` on the child
occurrences of `p`, the state of the node is `step R p c`; a derivation is accepted when its root
state lies in `accepting`. -/
structure TreeAutomaton (G : Skeleton V) (Q : Type) where
  /-- The transition: the state of a node from its production and the states of its children. -/
  step : ∀ (R : V) (p : G.Production R), ReplicatingDuplication.ValueTuple G (fun _ => Q) p → Q
  /-- The accepting states. -/
  accepting : Finset Q

namespace TreeAutomaton

variable {G : Skeleton V} {Q : Type} (𝒜 : G.TreeAutomaton Q)

/-- **The state of a derivation**, computed bottom-up: `some` of the
automaton's step on the children's states, and `none` when a child has no state. -/
def evalState : ∀ {R : V}, G.Derivation R → Option Q
  | R, .node p ch =>
      if h : ∀ x : Σ S, Fin (G.mult R p S), (evalState (ch x.1 x.2)).isSome then
        some (𝒜.step R p fun x => (evalState (ch x.1 x.2)).get (h x))
      else none

/-- A derivation is **accepted** by the automaton when it has a state and that state is
accepting. -/
def IsAcceptedBy {R : V} (τ : G.Derivation R) : Prop :=
  ∃ q ∈ 𝒜.accepting, 𝒜.evalState τ = some q

variable [Fintype Q] [DecidableEq Q]

/-- **The transition kept set** on the replicating duplication of `G` by the states: at the copy
`⟨R, q⟩`, the productions `⟨p, c⟩` with `step R p c = q`. -/
def transitionMask [Nonempty Q] (x : Σ _ : V, Q) :
    Finset ((ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) :=
  Finset.univ.filter fun e => 𝒜.step x.1 e.1 e.2 = x.2

/-- Membership in the transition kept set. -/
@[simp]
theorem mem_transitionMask [Nonempty Q] (R : V) (q : Q) (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p) :
    (⟨p, c⟩ : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production ⟨R, q⟩) ∈
      𝒜.transitionMask ⟨R, q⟩ ↔ 𝒜.step R p c = q :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- The copies of the start `s` at the accepting states. -/
def acceptingTarget (s : V) (q : {q : Q // q ∈ 𝒜.accepting}) : Σ _ : V, Q := ⟨s, q.1⟩

omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- The copies of the start `s` at the states: the state `q` names the copy `⟨s, q⟩`. -/
def stateTarget (s : V) (q : Q) : Σ _ : V, Q := ⟨s, q⟩

section Formed

variable [Nonempty Q]

variable (G Q) in
/-- **The product skeleton with a fresh start**: the replicating duplication of `G` by the states
(every rule `R` copied as `⟨R, q⟩`, every production `p` replicated once per state tuple `c` on its
child occurrences, every copy keeping every replicated production of its rule) with a fresh start
`none` whose production `q` references the copy `⟨s, q⟩`, one per state `q`. It is formed when the
state type is nonempty. No production is removed here; the transitions and the accepting states
of an automaton are the kept family `constraintKept`. It reads the states, not the automaton. -/
abbrev productStart (s : V) : Skeleton (Option (Σ _ : V, Q)) :=
  (ReplicatingDuplication.replicateGraph G fun _ => Q).addStart (stateTarget s)

/-- **The kept family of the constraint** on the product skeleton with a fresh start: at the fresh
start the productions of the accepting states, and at a copy `⟨R, q⟩` the transitions into `q`
(`transitionMask`). -/
def constraintKept (s : V) : ∀ x, Finset ((productStart G Q s).Production x)
  | none => 𝒜.accepting
  | some x => 𝒜.transitionMask x

/-- **At the fresh start the constraint keeps the accepting states**: the productions of the
product skeleton with a fresh start kept at its root are those of the accepting states. -/
theorem constraintKept_none (s : V) : 𝒜.constraintKept s none = 𝒜.accepting :=
  rfl

/-- The constraint is **refused** at `s` when the fresh start of the product skeleton does not
derive within the transitions (the kept family `constraintKept`). -/
def IsConstrainRefused (s : V) : Prop :=
  ¬ (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) none

/-- **The two ways of saying the constraint is formed**: it is not refused at `s` exactly when the
fresh start derives within the transitions. -/
theorem not_isConstrainRefused_iff (s : V) :
    ¬ 𝒜.IsConstrainRefused s ↔ (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) none :=
  not_not

/-- A constraint that is not refused has a fresh start that derives within the transitions. -/
theorem isMaskProductive_of_not_isConstrainRefused {s : V} (h : ¬ 𝒜.IsConstrainRefused s) :
    (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) none :=
  (𝒜.not_isConstrainRefused_iff s).1 h

/-- **The rules of the constrained grammar** at a start whose constraint is not refused: the
copies reached from the fresh start along transitions all of whose referenced copies derive
within the transitions. -/
abbrev ConstrainedRule (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) : Type :=
  {x : Option (Σ _ : V, Q) // x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)}

/-- **The constrained grammar** `G_𝒜` at a start `s` whose constraint is not refused: the
restriction of the product skeleton with a fresh start along the transitions (`restrictToKept` at
`constraintKept`), from the fresh start. Its rules are the copies `⟨R, q⟩` (and the fresh start)
reached along transitions all of whose referenced copies derive within the transitions, each with
those transitions. Every rule keeps a production (`Skeleton.nonempty`). -/
noncomputable def constrainedGrammar (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    Skeleton (𝒜.ConstrainedRule s hs) :=
  (productStart G Q s).restrictToKept (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)

/-- The start of the constrained grammar: the fresh start `none`. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
def constrainedStart (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) : 𝒜.ConstrainedRule s hs :=
  (productStart G Q s).keptStart (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)

/-- **A production function carried onto the constrained grammar**: the value of `f` at the
production each replicated production comes from, and `f₀ q` at the fresh start production `q` (a
fresh production has no production it comes from, so its value is supplied). Here the constraint of
the tree automaton `𝒜` is not refused at the start `s`. -/
def constrainedProdFun (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) (f : G.ProdFun)
    (f₀ : Q → ℝ) : (𝒜.constrainedGrammar s hs).ProdFun :=
  (productStart G Q s).keptProdFun (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
    ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun (stateTarget s)
      (fun x e => f x.1 e.1) f₀)

/-- Unfolding the carried production function. Here the constraint of the tree automaton `𝒜` is not
refused at the start `s`. -/
theorem constrainedProdFun_apply (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (f : G.ProdFun) (f₀ : Q → ℝ) (R : 𝒜.ConstrainedRule s hs)
    (e : (𝒜.constrainedGrammar s hs).Production R) :
    𝒜.constrainedProdFun s hs f f₀ R e =
      (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun (stateTarget s)
        (fun x e => f x.1 e.1) f₀ R.1 e.1 := rfl

/-- The carried production function at a replicated production. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
@[simp]
theorem constrainedProdFun_some (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (f : G.ProdFun) (f₀ : Q → ℝ) (x : Σ _ : V, Q)
    (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨some x, h⟩) :
    𝒜.constrainedProdFun s hs f f₀ ⟨some x, h⟩ e = f x.1 e.1.1 := rfl

/-- The carried production function at a fresh start production. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
@[simp]
theorem constrainedProdFun_none (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (f : G.ProdFun) (f₀ : Q → ℝ)
    (h : none ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨none, h⟩) :
    𝒜.constrainedProdFun s hs f f₀ ⟨none, h⟩ e = f₀ e.1 := rfl

/-- **The charge of the constrained grammar** for a data charge: each replicated production carries
the charge under `γ` of the production it comes from, and the fresh start productions take the
supplied charges `γ₀`. A component-supplied family is not carried: it re-bases on the constrained
grammar through its own charge there.
Here the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
def constrainedCharge (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : G.ProdFun) (γ₀ : Q → ℝ) : (𝒜.constrainedGrammar s hs).ProdFun :=
  𝒜.constrainedProdFun s hs γ γ₀

end Formed

/-- **Forgetting the states** of a derivation of the constrained grammar from its start: read it in
the product skeleton with a fresh start (`restrictToKeptCoarsening`), drop the fresh root
(`addStartRoot`), and send every copy to its rule and every replicated production to its production
(`replicateCoarsening`). It is never `none` (`constrainedForget_isSome_formed`); the `Option` is the
one of `addStartRoot`. Here the constraint of the tree automaton `𝒜` is not refused at the start
`s`. -/
noncomputable def constrainedForget [Nonempty Q] (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (τ : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)) :
    Option (G.Derivation s) :=
  ((ReplicatingDuplication.replicateGraph G fun _ => Q).addStartRoot (stateTarget s)
      (((productStart G Q s).restrictToKeptCoarsening (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).forget _ τ) rfl).map
    fun σ => (ReplicatingDuplication.replicateCoarsening G fun _ => Q).forget
      (stateTarget s σ.1) σ.2

/-- **Forgetting the states always reads a derivation of `G`**: a derivation of the constrained
grammar from its start applies a production at its root (every rule keeps one). Here the constraint
of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem constrainedForget_isSome_formed [Nonempty Q] (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (τ : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)) :
    (𝒜.constrainedForget s hs τ).isSome := by
  cases τ with
  | node p ch =>
      rfl

/-! #### The conditional law given acceptance and the conditional share vector -/

/-- **The evaluation operator** of a production function `P` (a law of `G`):
`β ↦ (R, q) ↦ Σ_p P(p|R)·Σ_{c : step R p c = q} Π_{occurrences ⟨S, i⟩ of p} β(S, c⟨S, i⟩)`. -/
def evalOp (P : G.ProdFun) (β : V → Q → ℝ) : V → Q → ℝ :=
  fun R q => ∑ p : G.Production R, P R p *
    ∑ c ∈ Finset.univ.filter (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p =>
      𝒜.step R p c = q), ∏ x : Σ S, Fin (G.mult R p S), β x.1 (c x)

/-- **The evaluation probabilities** `P_𝒜(R, q)` of a law `P`: the real supremum of the iterates of
the evaluation operator from zero (under a proper law, the probability that a derivation from `R`
evaluates to `q`, the least solution of the evaluation equations:
`TreeAutomaton.evalProb_eq_derivationMeasure`, for proper subcritical rows). JUNK VALUE: `0` at a
coordinate whose iterates are unbounded above. -/
noncomputable def evalProb (P : G.ProdFun) (R : V) (q : Q) : ℝ :=
  ⨆ k : ℕ, ((𝒜.evalOp P)^[k] 0) R q

/-- Unfolding the evaluation probabilities. -/
theorem evalProb_apply (P : G.ProdFun) (R : V) (q : Q) :
    𝒜.evalProb P R q = ⨆ k : ℕ, ((𝒜.evalOp P)^[k] 0) R q := rfl

/-- **The conditional rows given acceptance** on the product skeleton with a fresh start, a
measurement of the law `P`: at the fresh start, `q ↦ P_𝒜(s, q) / Σ_{q' accepting} P_𝒜(s, q')`; at a
replicated production `⟨p, c⟩` of `⟨R, q⟩`, `P(p|R)·Π P_𝒜(S, c⟨S, i⟩) / P_𝒜(R, q)`. The fresh row
is defined at every state and read at the accepting ones: only the transitions and the accepting
fresh productions are read on the constrained grammar. JUNK VALUE:
`0` where a denominator vanishes. -/
noncomputable def conditionalRawRows [Nonempty Q] (s : V) (P : G.ProdFun) :
    (productStart G Q s).ProdFun
  | none, q => 𝒜.evalProb P s q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q'
  | some x, e => P x.1 e.1 * (∏ y : Σ S, Fin (G.mult x.1 e.1 S), 𝒜.evalProb P y.1 (e.2 y)) /
      𝒜.evalProb P x.1 x.2

/-- **The conditional rows given acceptance**, read on the constrained grammar: the rows of the law
`P` conditioned on acceptance, transported to `G_𝒜`. It names a target law; what a grammar installs
is the chart's read-off of it, a share vector, never these rows. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
noncomputable def conditionalRows [Nonempty Q] (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) : (𝒜.constrainedGrammar s hs).ProdFun :=
  (productStart G Q s).keptProdFun (𝒜.constraintKept s) none
    (𝒜.isMaskProductive_of_not_isConstrainRefused hs) (𝒜.conditionalRawRows s P)

/-- **The conditional share vector**: the chart's read-off on the constrained grammar, at the
carried charge `constrainedProdFun s hs γ γ₀`, of the conditional rows of the pricing output
`G.chart γ m` of `G`. It is reported, and may be installed as a chart-defined share operation; never
an estimate. That the constrained grammar priced at it draws the conditional law is not proved here.
Otherwise the constrained grammar is priced at equal shares or at shares estimated from counts. It
inherits the junk values of `chart`, `evalProb` and `chartInv`. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
noncomputable def conditionalShares [Nonempty Q] (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ m : G.ProdFun) (γ₀ : Q → ℝ) : (𝒜.constrainedGrammar s hs).ProdFun :=
  (𝒜.constrainedGrammar s hs).chartInv (𝒜.constrainedProdFun s hs γ γ₀)
    (𝒜.conditionalRows s hs (G.chart γ m))

end TreeAutomaton

/-- **The pulled-back state**: a state of the composition `G₁[X := s₂]` read on the rules of
`G₁`, the value at `X` being the value at `s₂`. -/
def composePull {V₁ : Type*} {V₂ : Type*} [DecidableEq V₁] (X : V₁) (s₂ : V₂)
    (x : { R // R ≠ X } ⊕ V₂ → ℝ) : V₁ → ℝ :=
  fun S => if h : S = X then x (Sum.inr s₂) else x (Sum.inl ⟨S, h⟩)

section

variable {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- **The production charge of a production of `G₁` in the composition** is its production charge in
`G₁` at the pulled-back state, at any charge of `G₁` with the composition's value on that
production. -/
theorem composeGraph_prodCharge_inl (γ : (composeGraph G₁ X G₂ s₂).ProdFun) (γ₁ : G₁.ProdFun)
    (x : {R : V₁ // R ≠ X} ⊕ V₂ → ℝ) (R : {R : V₁ // R ≠ X}) (p : G₁.Production R.1)
    (hγ : γ₁ R.1 p = γ (Sum.inl R) p) :
    (composeGraph G₁ X G₂ s₂).prodCharge γ x (R := Sum.inl R) p =
      G₁.prodCharge γ₁ (composePull X s₂ x) (R := R.1) p := by
  have e1 : ∑ S : V₂, ((composeGraph G₁ X G₂ s₂).mult (Sum.inl R) p (Sum.inr S) : ℝ) *
      x (Sum.inr S) = (G₁.mult R.1 p X : ℝ) * x (Sum.inr s₂) := by
    simp only [composeGraph_mult_inl_inr, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e2 : ∑ S : {R : V₁ // R ≠ X},
      ((composeGraph G₁ X G₂ s₂).mult (Sum.inl R) p (Sum.inl S) : ℝ) * x (Sum.inl S) =
      ∑ S : {S : V₁ // S ≠ X}, (G₁.mult R.1 p S.1 : ℝ) * composePull X s₂ x S.1 :=
    Finset.sum_congr rfl fun S _ => by rw [composeGraph_mult_inl_inl, composePull, dif_neg S.2]
  unfold prodCharge
  rw [Fintype.sum_sum_type, e1, e2, Fintype.sum_eq_add_sum_subtype_ne _ X,
    show composePull X s₂ x X = x (Sum.inr s₂) from dif_pos rfl]
  linarith

/-- **The operator of the composition at a kept rule of `G₁`** is the operator of `G₁` at the
pulled-back state, at the composed unnormalised shares and any charge of `G₁` agreeing with the
composition's on the productions of that rule. -/
theorem composeGraph_chargedPhiAtShares_inl {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁) (X : V₁)
    (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂)
    (γ : (G₁.composeGraph X G₂ s₂).ProdFun) (γ₁ m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun)
    (x : { R // R ≠ X } ⊕ V₂ → ℝ) (R : { R // R ≠ X })
    (hγ : ∀ (p : G₁.Production (↑R : V₁)), γ₁ (↑R : V₁) p = γ (Sum.inl R) p) : (G₁.composeGraph X G₂
    s₂).chargedPhiAtShares γ (G₁.composeProdFun X G₂ s₂ m₁ m₂) x (Sum.inl R)
        = G₁.chargedPhiAtShares γ₁ m₁
    (PricedGrammars.Skeleton.composePull X s₂ x) (↑R : V₁) := by
  have h : ∀ p : G₁.Production R.1, (composeGraph G₁ X G₂ s₂).prodCharge γ x (R := Sum.inl R) p =
      G₁.prodCharge γ₁ (composePull X s₂ x) (R := R.1) p := fun p =>
    composeGraph_prodCharge_inl G₁ X G₂ s₂ γ γ₁ x R p (hγ p)
  unfold chargedPhiAtShares
  exact congrArg (fun f : G₁.Production R.1 → ℝ =>
    (G₁.n R.1 : ℝ) / ∑ p, m₁ R.1 p * (f p)⁻¹) (funext h)

/-- Composing positive unnormalised shares of the two grammars gives positive unnormalised shares
(`Skeleton.IsUnnormalizedShares`). -/
theorem composeProdFun_isUnnormalizedShares {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁) (X : V₁)
    (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂) {m₁ : G₁.ProdFun} {m₂ : G₂.ProdFun}
    (hm₁ : G₁.IsUnnormalizedShares m₁) (hm₂ : G₂.IsUnnormalizedShares m₂) : (G₁.composeGraph X G₂
    s₂).IsUnnormalizedShares (G₁.composeProdFun X G₂ s₂ m₁ m₂) := by
  intro x p
  rcases x with R | R
  · exact hm₁ R.1 p
  · exact hm₂ R p

/-- **A fresh start production is kept by the restriction to the productive part iff the rule it
references is productive.** -/
theorem mem_productiveMask_addStart_none_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V) (i : ι) :
    i ∈ (G.addStart target).productiveMask Option.none ↔ (G.addStart target).IsProductive
    (Option.some (target i)) := by
  refine ⟨fun h => (mem_productiveMask _).1 h _ ?_, fun h => (mem_productiveMask _).2
    fun S hS => ?_⟩
  · rw [addStart_mult_none, if_pos rfl]
    exact one_ne_zero
  · rw [addStart_mult_none] at hS
    split_ifs at hS with hSi
    · exact hSi ▸ h
    · exact absurd rfl hS

end

end Constraint

end Skeleton

end PricedGrammars
