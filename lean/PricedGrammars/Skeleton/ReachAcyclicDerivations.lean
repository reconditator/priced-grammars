/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.Skeleton.ReachProductivity
import PricedGrammars.ChargedOperator.CondensationRadius
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Finitely many derivations, read along the reach from a start

A skeleton carries two reachability relations. The reach from a start,
`Skeleton.Reach`, is the closure of the start under references: it contains the start
itself and every rule a chain of productions leads to. The dependency graph's reachability,
`Condensation.ReachByStep`, is the transitive closure of the reference relation: it asks for a
nonempty chain, so a rule reaches itself only when it lies on a cycle. The finiteness dichotomy for
derivations is proved with the second relation in `DerivationCountAcyclic`, through the
down-closure of a single rule.

This file proves that the reach from a start is exactly the reflexive closure of the reference
digraph's reachability, and restates the finiteness dichotomy with the reach from a start: the
derivations from a rule are finitely many when every rule the rule reaches, itself included,
lies in an acyclic component; and on a productive skeleton that sufficient condition is also
necessary.

It also compares the components of the dependency graph with reachability, and a grammar with a
masked grammar `G.maskSub A` (only the productions of a kept set `A` kept): masking only removes
references, reachability and component members, and never raises a stay multiplicity. Reach
within a family of productions is read on `G` itself, through `CountFlow.UsedReaches`, for every
family: a reach within a smaller family is one within a larger family, and a nonempty chain within
a family is a nonempty chain of references of `G`.

## Main results

* `Skeleton.reach_iff_eq_or_reach` — the reach from a start is the start together with
  every rule the start reaches along a nonempty chain of references.
* `Skeleton.reach_iff_mem_downClosure_singleton` — equivalently, membership in the
  down-closure of the start.
* `Skeleton.reach_iff_reflTransGen_refs` — the reach from a start is the reflexive-transitive
  closure of the reference relation.
* `DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent` — every rule reached from
  a start lying in an acyclic component makes the derivations from the start finitely many.
* `DerivationCount.forall_reach_isAcyclicComponent_of_finite_derivation` — on a productive skeleton,
  finitely many derivations from a start put every rule reached from it in an acyclic component.
* `Condensation.mem_component_iff_reach_and_reach` — a rule lies in the component of another exactly
  when
  each reaches the other.
* `Condensation.reach_of_reach_maskSub` — for any family of productions, a reference
  followed by a reach within the family is a nonempty chain of references of `G`;
  `Condensation.reach_of_reach_maskSub_keptSet` reads it on the masked grammar of a kept set.
* `Condensation.mem_component_of_mem_component_maskSub` — a component of the masked grammar of a
  kept set sits inside the component in `G`.
* `Skeleton.reach_maskSub_iff_of_terminal` — for a family keeping every production of every rule
  but a terminal one, a nonempty chain within the family exists exactly when one of `G` does.
* `Condensation.stayMult_maskSub_le` — a kept production stays inside its component at most as often
  as it does in `G`.
* `Skeleton.componentRadius_downClosure_of_isPreconditioned` — when every rule is reachable
  from the start, the block radius on the down-closure of the start is the whole radius.
* `Skeleton.realRadius_poweredMatrix_eq_zero_of_isAcyclicBelow` — when every rule is
  reachable from the start and no cyclic component lies below it, the powered matrix of nonnegative
  rows has radius zero at every order.

## Modeling decisions

Acyclicity of a component is `Condensation.IsAcyclicComponent`: the component is the singleton of
the rule and the rule does not reference itself. The dichotomy through the down-closure is stated
with this same predicate, so it applies once the two reachability relations are identified.

The masks are kept sets (`Skeleton.KeptSet`: a production kept at every rule), the
type on which the masked grammar `Skeleton.maskSub` is formed; the statements about the
masked grammar's own references, components and stays are at a kept set. Reach within a family is
not a statement about a masked grammar: it is `CountFlow.UsedReaches` on `G` along the family's
productions, at every family, and a nonempty chain within a family is a first reference through a
production of the family followed by such a reach.

Productivity enters through `Skeleton.absorbing_iff_productive`: a productive skeleton has a
derivation from every rule, which is the hypothesis the infinite side of the dichotomy
takes.

## Scope

Both halves of the finiteness statement are the dichotomy transported along the reachability bridge.
The statements on the masked grammar, at a kept set `A` only (a family that keeps nothing at a rule
forms no masked grammar here), compare `G.maskSub A` with `G` in one direction only (the mask has no
more references, reaches, component members or stays); only for a mask that keeps every production
except some of a terminal rule's is more proved (references and components kept; and, keeping one
production of the terminal rule of `G`, productivity when `G` is productive). The reach statements
within a family hold at every family; the equivalence for a terminal rule needs the family to keep
every production of every other rule. The sufficient condition needs no hypothesis at all. The
necessary condition asks the skeleton to be productive. No bound on the number of derivations and no
rate of growth is stated; the radius statements are at a skeleton where every rule is reachable from
the start.

## Tags

skeleton, reach, dependency graph, acyclic component, complete derivation, finite,
productive
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The reach from a start is the reflexive closure of the dependency graph's reachability.**
A chain of productions from the start is either empty, ending at the start, or a nonempty chain
of references. -/
theorem reach_iff_eq_or_reach (G : Skeleton V) {R S : V} :
    G.Reach R S ↔ S = R ∨ Condensation.ReachByStep G R S := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | step _ q _ hm ih =>
      refine Or.inr ?_
      rcases ih with rfl | hRT
      · exact Relation.TransGen.single ⟨q, hm⟩
      · exact hRT.tail ⟨q, hm⟩
  · rintro (rfl | h)
    · exact .refl
    · induction h with
      | single hRS =>
        obtain ⟨q, hq⟩ := hRS
        exact CountFlow.UsedReaches.refl.step q trivial hq
      | tail _ hTS ih =>
        obtain ⟨q, hq⟩ := hTS
        exact ih.step q trivial hq

/-- **The reach from a start is the down-closure of the start.** -/
theorem reach_iff_mem_downClosure_singleton [DecidableEq V] (G : Skeleton V) {R S : V} :
    G.Reach R S ↔ S ∈ Skeleton.downClosure G {R} := by
  rw [reach_iff_eq_or_reach, Skeleton.mem_downClosure_singleton_iff]

end Skeleton

namespace DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Acyclic components along the reach make the derivations finitely many.** If every rule
reached from `R`, `R` itself included, lies in an acyclic component, then `R` has finitely many
derivations. No hypothesis on the skeleton is needed. -/
theorem finite_derivation_of_forall_reach_isAcyclicComponent {G : Skeleton V} {R : V}
    (h : ∀ S, G.Reach R S → Condensation.IsAcyclicComponent G S) : Finite (G.Derivation R) :=
  finite_derivation_of_acyclicBelow fun T hT =>
    h T ((Skeleton.reach_iff_mem_downClosure_singleton G).mpr hT)

/-- **On a productive skeleton, finitely many derivations force acyclic components along the
reach.** If `R` has finitely many derivations, every rule reached from `R` lies in an acyclic
component. -/
theorem forall_reach_isAcyclicComponent_of_finite_derivation {G : Skeleton V} {R : V}
    (hG : G.Productive) (hfin : Finite (G.Derivation R)) :
    ∀ S, G.Reach R S → Condensation.IsAcyclicComponent G S := fun S hS =>
  ((finite_derivation_iff_acyclicBelow (G.absorbing_iff_productive.mpr hG) R).mp hfin) S
    ((Skeleton.reach_iff_mem_downClosure_singleton G).mp hS)

end DerivationCount

open scoped BigOperators in
/-- **A member of a component is reachable** from the rule of the component. -/
theorem Condensation.reach_of_mem_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V}
    (hS : S ∈ PricedGrammars.Condensation.component G R) : G.Reach R S := by
  rcases (mem_component_iff G R S).1 hS with rfl | ⟨hRS, _⟩
  · exact CountFlow.UsedReaches.refl
  · exact G.reach_iff_eq_or_reach.2 (Or.inr hRS)

open scoped BigOperators in
/-- **A rule reachable from `R` is in the component of `R` exactly when it reaches `R` back.** -/
theorem Condensation.mem_component_iff_reach {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V} (hS : G.Reach R S) : S ∈
    PricedGrammars.Condensation.component G R ↔ G.Reach S R := by
  rw [mem_component_iff]
  constructor
  · rintro (rfl | ⟨_, hSR⟩)
    · exact CountFlow.UsedReaches.refl
    · exact G.reach_iff_eq_or_reach.2 (Or.inr hSR)
  · intro hSR
    rcases G.reach_iff_eq_or_reach.1 hS with rfl | hRS
    · exact Or.inl rfl
    rcases G.reach_iff_eq_or_reach.1 hSR with rfl | hSR'
    · exact Or.inl rfl
    · exact Or.inr ⟨hRS, hSR'⟩

open scoped BigOperators in
/-- **Reachability in the cut skeleton is reachability in the skeleton.** -/
theorem Condensation.reach_of_reach_cutGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V}
    (h : (PricedGrammars.Condensation.cutGraph G).Reach R S) : G.Reach R S := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q _ hm ih =>
    obtain ⟨p, hp⟩ := refs_cutGraph G ⟨q, hm⟩
    exact ih.step p trivial hp

open scoped BigOperators in
/-- **A reference of the masked skeleton is a reference of the skeleton.** -/
theorem Condensation.refs_of_refs_maskSub {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : G.KeptSet) {R S : V}
    (h : PricedGrammars.Condensation.Refs (G.maskSub A) R S) :
    PricedGrammars.Condensation.Refs G R S :=
  let ⟨p, hp⟩ := h
  ⟨p.1, hp⟩

open scoped BigOperators in
/-- **A nonempty chain within a family is a nonempty chain of references in `G`**, for any family of
productions `A` (no rule need keep a production): a reference of `R`, through a production of `A`
or not, followed by a reach within `A`, makes `S` reachable from `R` along a nonempty chain of
references of `G`. -/
theorem Condensation.reach_of_reach_maskSub {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : ∀ R, Finset (G.Production R)) {R T S : V}
    (hRT : ∃ p, G.mult R p T ≠ 0)
    (h : CountFlow.UsedReaches G (fun X q => q ∈ A X) T S) :
    PricedGrammars.Condensation.ReachByStep G R S := by
  obtain ⟨p, hm⟩ := hRT
  induction h with
  | refl => exact .single ⟨p, hm⟩
  | step _ q _ hq ih => exact ih.tail ⟨q, hq⟩

open scoped BigOperators in
/-- **Masking by a kept set only removes reachability**: a nonempty chain of references in the
masked grammar `G.maskSub A` is one in `G`. -/
theorem Condensation.reach_of_reach_maskSub_keptSet {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : G.KeptSet) {R S : V}
    (h : PricedGrammars.Condensation.ReachByStep (G.maskSub A) R S) :
    PricedGrammars.Condensation.ReachByStep G R S := by
  obtain ⟨T, ⟨p, hm⟩, hTS⟩ := Relation.TransGen.head'_iff.mp h
  clear h
  refine reach_of_reach_maskSub G A ⟨p.1, hm⟩ ?_
  induction hTS with
  | refl => exact CountFlow.UsedReaches.refl
  | tail _ hr ih =>
    obtain ⟨q, hq⟩ := hr
    exact ih.step q.1 q.2 hq

open scoped BigOperators in
/-- **A component of the masked skeleton sits in the component of the skeleton.** -/
theorem Condensation.mem_component_of_mem_component_maskSub {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (A : G.KeptSet) [DecidableEq V]
    {R S : V} (h : S ∈ PricedGrammars.Condensation.component (G.maskSub A) R) : S ∈
    PricedGrammars.Condensation.component G R := by
  rw [mem_component_iff] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨reach_of_reach_maskSub_keptSet G A h1, reach_of_reach_maskSub_keptSet G A h2⟩

open scoped BigOperators in
/-- **A rule stripped of its stays is alone and acyclic.** If the mask keeps no stay of `R`, then
in the masked skeleton the component of `R` is `{R}` and is acyclic: a kept production of `R`
references only rules outside the component of `R` in `G`, and those do not reach back to `R`. -/
theorem Skeleton.component_maskSub_eq_singleton_of_forall_not_isStay {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (A : G.KeptSet)
    (R : V) (hmask : ∀ p ∈ A R, ¬PricedGrammars.Condensation.IsStay G R p) :
    PricedGrammars.Condensation.component (G.maskSub A) R = {R} ∧
    PricedGrammars.Condensation.IsAcyclicComponent (G.maskSub A) R := by
  have hno : ¬ Condensation.ReachByStep (G.maskSub A) R R := by
    intro h
    obtain ⟨T, hRT, hTR⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨q, hq⟩ := hRT
    refine hmask q.1 q.2 ⟨T, ?_, hq⟩
    rw [Condensation.mem_component_iff]
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTR with hTR | hTR
    · exact Or.inl hTR.symm
    · exact Or.inr ⟨Relation.TransGen.single ⟨q.1, hq⟩,
        Condensation.reach_of_reach_maskSub_keptSet G A hTR⟩
  have hcomp : Condensation.component (G.maskSub A) R = {R} := by
    ext S
    rw [Condensation.mem_component_iff, Finset.mem_singleton]
    constructor
    · rintro (hS | ⟨h1, h2⟩)
      · exact hS
      · exact (hno (h1.trans h2)).elim
    · exact Or.inl
  exact ⟨hcomp, hcomp, fun h => hno (Relation.TransGen.single h)⟩

/-- **Masking a terminal rule keeps the references**: if every production of `S` references
nothing and every other rule keeps all its productions, a rule references another in the masked
skeleton exactly when it does in `G`. -/
theorem Skeleton.refs_maskSub_iff_of_terminal {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {A : G.KeptSet} {S : V}
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = (0 : ℕ))
    (hAother : ∀ (T : V), T ≠ S → A T = Finset.univ) (R U : V) :
    PricedGrammars.Condensation.Refs (G.maskSub A) R U ↔
    PricedGrammars.Condensation.Refs G R U := by
  refine ⟨Condensation.refs_of_refs_maskSub G A, fun ⟨p, hp⟩ => ?_⟩
  have hR : R ≠ S := by
    rintro rfl
    exact hp (hterm p U)
  exact ⟨⟨p, by rw [hAother R hR]; exact Finset.mem_univ p⟩, hp⟩

/-- **Leaving out productions of a terminal rule keeps reachability** in the dependency graph, for
any family `A` keeping every production of every rule other than `S` (no production of `S` need be
kept): a nonempty chain of references through productions of `A` (a first reference through a
production of `A`, then a reach within `A`) exists exactly when one of `G` does. -/
theorem Skeleton.reach_maskSub_iff_of_terminal {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {A : ∀ R, Finset (G.Production R)} {S : V}
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = (0 : ℕ))
    (hAother : ∀ (T : V), T ≠ S → A T = Finset.univ) (R U : V) :
    (∃ T, (∃ p ∈ A R, G.mult R p T ≠ 0) ∧
      CountFlow.UsedReaches G (fun X q => q ∈ A X) T U) ↔
    PricedGrammars.Condensation.ReachByStep G R U := by
  have hA : ∀ (X : V) (q : G.Production X) (Y : V), G.mult X q Y ≠ 0 → q ∈ A X := by
    intro X q Y hq
    have hX : X ≠ S := by
      rintro rfl
      exact hq (hterm q Y)
    rw [hAother X hX]
    exact Finset.mem_univ q
  constructor
  · rintro ⟨T, ⟨p, -, hp⟩, hTU⟩
    exact Condensation.reach_of_reach_maskSub G A ⟨p, hp⟩ hTU
  · intro h
    obtain ⟨T, ⟨p, hp⟩, hTU⟩ := Relation.TransGen.head'_iff.mp h
    clear h
    refine ⟨T, ⟨p, hA R p T hp, hp⟩, ?_⟩
    induction hTU with
    | refl => exact CountFlow.UsedReaches.refl
    | tail _ hr ih =>
      obtain ⟨q, hq⟩ := hr
      exact ih.step q (hA _ q _ hq) hq

/-- **Masking a terminal rule keeps every component** of the dependency graph. -/
theorem Skeleton.component_maskSub_eq_of_terminal {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [DecidableEq V] {A : G.KeptSet}
    {S : V} (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = (0 : ℕ))
    (hAother : ∀ (T : V), T ≠ S → A T = Finset.univ) (R : V) :
    PricedGrammars.Condensation.component (G.maskSub A) R =
    PricedGrammars.Condensation.component G R := by
  have h : Condensation.Refs (G.maskSub A) = Condensation.Refs G :=
    funext fun R => funext fun U => propext (G.refs_maskSub_iff_of_terminal hterm hAother R U)
  have hreach : ∀ X Y, Condensation.ReachByStep (G.maskSub A) X Y ↔
      Condensation.ReachByStep G X Y := by
    intro X Y
    change Relation.TransGen _ X Y ↔ Relation.TransGen _ X Y
    rw [h]
  ext U
  rw [Condensation.mem_component_iff, Condensation.mem_component_iff, hreach, hreach]

/-- **Masking a terminal rule to one production keeps productivity**: every production of `G` is
sent to itself, except those of `S`, sent to the kept production `p₀`, which references nothing.
Here `G` is productive. -/
theorem Skeleton.productive_maskSub_of_terminal {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {A : G.KeptSet} {S : V}
    (hG : G.Productive)
    (hterm : ∀ (q : G.Production S) (T : V), G.mult S q T = (0 : ℕ)) (p₀ : G.Production S) (hAS : A
        S = {p₀})
    (hAother : ∀ (T : V), T ≠ S → A T = Finset.univ) : (G.maskSub A).Productive := by
  classical
  have hne : ∀ R, G.Production R → (A R).Nonempty := by
    intro R p
    by_cases hR : R = S
    · subst hR
      exact ⟨p₀, by rw [hAS]; exact Finset.mem_singleton_self p₀⟩
    · exact ⟨p, by rw [hAother R hR]; exact Finset.mem_univ p⟩
  let f : ∀ R, G.Production R → (G.maskSub A).Production R := fun R p =>
    if h : p ∈ A R then ⟨p, h⟩ else ⟨(hne R p).choose, (hne R p).choose_spec⟩
  have hf : ∀ R (p : G.Production R) (U : V), (G.maskSub A).mult R (f R p) U ≠ 0 →
      G.mult R p U ≠ 0 := by
    intro R p U hU
    by_cases h : p ∈ A R
    · simpa [f, h, maskSub] using hU
    · have hR : R = S := by
        by_contra hR
        exact h (by rw [hAother R hR]; exact Finset.mem_univ p)
      subst hR
      exact absurd (hterm _ U) (by simpa [f, h, maskSub] using hU)
  intro R
  exact Condensation.isProductive_of_productionMap G f hf (hG R)

open scoped BigOperators in
/-- **Component membership is mutual reachability**: a rule lies in the component of another exactly
when each reaches the other (paths of length zero allowed). -/
theorem Condensation.mem_component_iff_reach_and_reach {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V} : S ∈
    PricedGrammars.Condensation.component G R ↔ G.Reach R S ∧ G.Reach S R := by
  refine ⟨fun h => ⟨reach_of_mem_component G h, ?_⟩, fun h => (mem_component_iff_reach G h.1).mpr
      h.2⟩
  have hR : R ∈ component G S := by
    rw [component_eq_of_mem G h]
    exact mem_component_self G R
  exact reach_of_mem_component G hR

open Filter Set Matrix in
open scoped BigOperators ENNReal Topology in
/-- **The reach of a start is its down-closure.** -/
theorem Skeleton.mem_reachSet_iff_mem_downClosure {V : Type*} [Fintype V] [DecidableEq V]
    (H : PricedGrammars.Skeleton V) (s T : V) : T ∈ H.reachSet s ↔ T ∈
    PricedGrammars.Condensation.downClosure H s := by
  rw [mem_reachSet, reach_iff_eq_or_reach, Condensation.mem_downClosure]

/-- **The reach from a start is the reflexive-transitive closure of the reference relation**: the
two spellings of "a chain of references, the empty one included" say the same. -/
theorem Skeleton.reach_iff_reflTransGen_refs {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R S : V} :
    G.Reach R S ↔ Relation.ReflTransGen (PricedGrammars.Condensation.Refs G) R S := by
  rw [reach_iff_eq_or_reach, Relation.reflTransGen_iff_eq_or_transGen]
  rfl

section

open PricedGrammars.Condensation PricedGrammars.DerivationLaw
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (A : G.KeptSet)

/-- A kept production stays inside its component at most as often as it does in `G`. -/
theorem Condensation.stayMult_maskSub_le {R : V} (p : (G.maskSub A).Production R) :
    stayMult (G.maskSub A) R p ≤ stayMult G R p.1 :=
  Finset.sum_le_sum_of_subset (fun _ hS => mem_component_of_mem_component_maskSub G A hS)

open Filter Topology in
open scoped BigOperators in
/-- On a skeleton where every rule is reachable from `s`, every rule lies below `s`. -/
theorem Skeleton.coe_downClosure_eq_univ_of_isPreconditioned {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {s : V}
    (hpre : G.IsPreconditioned s) : (↑(PricedGrammars.Condensation.downClosure G s) : Set
        V)
    = Set.univ :=
  Set.eq_univ_of_forall fun R => Finset.mem_coe.2
    ((G.mem_reachSet_iff_mem_downClosure s R).1 ((G.mem_reachSet).2 (hpre R)))

open Filter Topology in
open scoped BigOperators in
/-- **On a preconditioned skeleton the block radius below the start is the whole radius.** -/
theorem Skeleton.componentRadius_downClosure_of_isPreconditioned {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {s : V}
    (hpre : G.IsPreconditioned s) (M : Matrix V V ℝ) : Matrix.componentRadius M
    (PricedGrammars.Condensation.downClosure G s) = Matrix.realRadius M :=
    by
  rw [Matrix.componentRadius_eq, coe_downClosure_eq_univ_of_isPreconditioned hpre,
      Matrix.blockOn_univ]

open Filter Topology in
open scoped BigOperators in
/-- **No cyclic component below the start: the powered transfer matrix has radius zero**, on a
skeleton where every rule is reachable from the start, at nonnegative rows and every order. -/
theorem Skeleton.realRadius_poweredMatrix_eq_zero_of_isAcyclicBelow {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {s : V}
    (hpre : G.IsPreconditioned s) (hac : PricedGrammars.Condensation.IsAcyclicBelow G s)
    {Q : G.ProdFun} (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) (β : ℝ) :
    Matrix.realRadius (G.poweredMatrix Q β) = (0 : ℝ) := by
  have : Nonempty V := ⟨s⟩
  have hQβ : ∀ R (p : G.Production R), 0 ≤ Q R p ^ β := fun R p => Real.rpow_nonneg (hQ R p) β
  change Matrix.realRadius (G.meanMatrix fun R p => Q R p ^ β) = 0
  rw [G.realRadius_meanMatrix_eq_iSup_componentRadius hQβ]
  have hzero : ∀ R, Matrix.componentRadius (G.meanMatrix fun R p => Q R p ^ β)
      (Condensation.component G R) = 0 := by
    intro R
    have hR : R ∈ Condensation.downClosure G s :=
      (G.mem_reachSet_iff_mem_downClosure s R).1 ((G.mem_reachSet).2 (hpre R))
    obtain ⟨hcomp, hself⟩ := hac R hR
    have hnn : ∀ i j : V, 0 ≤ (G.meanMatrix fun R p => Q R p ^ β) i j := fun i j =>
      Finset.sum_nonneg fun p _ => mul_nonneg (hQβ i p) (Nat.cast_nonneg _)
    rw [hcomp, Matrix.componentRadius_singleton hnn R, meanMatrix_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : G.mult R p R = 0 := by
      by_contra h
      exact hself ⟨p, h⟩
    simp [hp]
  simp [hzero]

end

end PricedGrammars
