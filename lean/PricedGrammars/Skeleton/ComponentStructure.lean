/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.ChargedOperator.Schedules
public import PricedGrammars.Skeleton.Derivations
public import PricedGrammars.Skeleton.ReferenceComponents

/-!
# The component structure of a skeleton

The dependency graph of a skeleton (`Condensation.Refs`), its reachability
(`Condensation.ReachByStep`, along a nonempty path) and the component `Condensation.component G R`
of a rule are defined in `ReferenceComponents` and `Condensation`, together with the stay/exit split
of a production. This file names the
combinatorial objects built on top of them that statements about components read: which
components are cyclic and of which shape, where a rule sits in the condensation, how a
component is entered, and the descent structure inside a cyclic component. Everything here
is a function of the skeleton alone: no charge, share, solved charge or law is read.

## Main definitions

* `IsAcyclicComponent`, `IsLinearComponent`, `IsBranchingComponent` — the shape of a rule's
  component:
  acyclic (the singleton component of a rule that does not reference itself), linear (cyclic,
  every production keeps at most one occurrence inside the component), branching (some
  production keeps two or more).
* `cycComponents` — the cyclic components, as a finset of finsets.
* `stayFace`, `exitFace` — the stays and the exits of a rule, as finsets of productions.
* `IsMixedStay`, `IsPlainStay`, `IsAllExit` — a stay that also references a rule outside
  the component, a stay that does not, and a rule all of whose productions are exits.
* `downClosure`, `closureSize` — a rule together with every rule it reaches, and its size.
* `StrictlyBelow`, `IsAcyclicBelow`, `IsAcyclicStrictlyBelow` — reachable and outside the
  component; every rule of the down-closure acyclic; every rule strictly below acyclic.
* `componentStep`, `componentLevel`, `componentRank`, `condensationHeight` — the levels of
  the condensation (rank `0` at the bottom, one more than the largest rank strictly below),
  and the largest rank.
* `IsOutsideUniform` — every production of every rule of a set references the same
  multiset of rules outside the set.
* `entryRules` — the rules of a set through which a derivation from a given rule enters it.
* `descentStep`, `descentLevel`, `descentRank`, `descentFace` — the descent rank inside a
  set of rules (rank `0` at a rule with a production leaving the set, otherwise one more
  than the best production's largest in-set rank), and the productions strictly lowering it.
* `IsRigid` — a cyclic component that is linear, has exactly one stay at every rule, and in which
  every rule outside it that a stay references has exactly one complete derivation.
* `IsPathClassFrom` — every production of every rule reachable from a start carries at most
  one reference occurrence.

## Main results

* `Condensation.cutGraph_mult_eq_zero_of_isAcyclicComponent` — at a rule of an acyclic component the
  cut skeleton keeps no reference.
* `Condensation.sum_cutGraph_mult_le_one_of_isLinearComponent` — at a rule of a linear component the
  cut skeleton keeps at most one reference occurrence per production.
* `Condensation.sum_component_meanMatrix_eq` — the in-component row sum of a mean matrix is the
  sum over the rule's productions of the assignment times the stay multiplicity.
* `Condensation.not_strictlyBelow_self`, `Condensation.strictlyBelow_trans` — strictly below is
  irreflexive and transitive.
* `Condensation.strictlyBelow_iff_of_mem_component` — two rules of one component have the same rules
  strictly below them.
* `Condensation.not_isBranchingComponent_of_isLinearComponent` — a linear component is not
  branching.
* `Condensation.strictlyBelow_of_mult_ne_zero` — a reference from a rule of a component to a rule
  outside the component goes strictly below every rule of the component.
* `Condensation.exists_mem_componentLevel_lt_card`,
  `Condensation.mem_componentLevel_componentRank`,
  `Condensation.componentRank_le_of_mem_componentLevel` — every rule lies in a level below the
  number of rules; its rank is the least such level.
* `Condensation.componentRank_lt_card` — the rank is below the number of rules.
* `Condensation.componentRank_lt_of_strictlyBelow` — the rank strictly decreases going strictly
  below.
* `Condensation.componentRank_eq_of_mem_component` — the rules of a component have one rank.
* `Condensation.componentRank_le_condensationHeight` — the rank is at most the height.
* `Condensation.isFair_componentRank_mod` — the schedule that updates at time `t` the rules of
  rank `t mod (height + 1)` is fair.
* `Condensation.descentLevel_mono`, `Condensation.exists_mem_descentLevel`,
  `Condensation.descentRank_le_of_mem`, `Condensation.mem_descentLevel_descentRank` — the descent
  levels increase, every rule of a set lies in one on a productive skeleton, and the
  descent rank is the least such level.

## Modeling decisions

* **Least solutions as level sets.** The descent rank and the condensation rank are least
  solutions of recursions. They are defined without any existence theorem: a monotone step
  on finsets of rules is iterated from `∅` (`descentLevel`, `componentLevel`), and the rank
  is the least level containing the rule (`Nat.find`), with junk value `Fintype.card V`
  when the rule enters no level. For the condensation every rule enters a level; for the
  descent rank a rule of the set that enters no level is one with no finite rank (it
  happens only off productive skeletons), and a rule outside the set enters no level.
* **The count strictly below is the potential.** Existence of a level for every rule is
  proved by induction on the number of rules strictly below it, which strictly decreases
  along the relation (transitivity and irreflexivity); no well-founded recursion and no new
  object is introduced, and the count appears only inside the proof.
* **The set is a free argument.** `descentRank`, `descentFace`, `entryRules` and
  `IsOutsideUniform` take a finset `C` of rules, not a rule's component; the in-set references
  and the "leaving" productions are read relative to `C`. At `C = Condensation.component G R`
  a production leaves `C` exactly when it is an exit (`Condensation.IsExit`).
* **Rigidity is a property of a finset.** `IsRigid G C` includes `C ∈ cycComponents G`, so a
  rigid set is a cyclic component; linearity is read at every member.
* **Reachability from a start is reflexive** (`downClosure`), whereas `Condensation.ReachByStep`
  is along a nonempty path; the two are kept apart by name.
* **Closure size counts rules, rank counts levels.** `closureSize G R` is the number of rules in the
  down-closure of `R`; `componentRank G R` is the index of the least condensation level
  (`componentLevel`) containing `R`; `condensationHeight G` is the largest `componentRank`, so a
  skeleton whose condensation has one level has height `0`. Reading a rank as the length of a
  longest descending chain of components is the intended picture, not proved here.
* **The largest total reference multiplicity of a production** is `Skeleton.maxMult` (in
  `ProductiveDepth`) and the largest out-degree is `Skeleton.maxDeg`; they are not redefined here.

## Scope

Objects, their unfolding lemmas, what the cut skeleton keeps at an acyclic or a linear component,
that a linear component is not branching, the order facts of the condensation rank, and the
descent-level facts above (a finite descent rank on a productive skeleton). Besides these there are
only elementary facts on the down-closure, the closure size, the relation strictly below, the rules
acyclic below, the all-exit rules, the exits, the cyclic components and a production with at most
one reference. Nothing else about them is proved here: not that a branching component is cyclic, not
that the descent face is nonempty, not that a rigid component is a single directed cycle, not that
the height is attained by a chain of components, not that a rank is the length of a longest
descending chain of components. Those are later results about these objects. Nothing here reads a
charge, shares, solved charges or a law.

## Tags

skeleton, condensation, strongly connected component, stay, exit, descent rank,
rigid component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Shapes of a component -/

/-- A rule's component is **acyclic** when it is the singleton on the rule and the rule does not
reference itself: the rule lies on no cycle of the dependency graph. -/
def IsAcyclicComponent (R : V) : Prop :=
  component G R = {R} ∧ ¬ Refs G R R

/-- A rule's component is **linear** when it is cyclic and every production of every rule of the
component keeps at most one reference occurrence inside the component. -/
def IsLinearComponent (R : V) : Prop :=
  ¬ IsAcyclicComponent G R ∧ ∀ S ∈ component G R, ∀ p : G.Production S, stayMult G S p ≤ 1

/-- A rule's component is **branching** when some production of some rule of the component keeps two
or more reference occurrences inside the component. (Such a component is cyclic; that is a fact
about the definition, not part of it.) -/
def IsBranchingComponent (R : V) : Prop :=
  ∃ S ∈ component G R, ∃ p : G.Production S, 2 ≤ stayMult G S p

open Classical in
/-- The **cyclic components** of the skeleton: the components of the rules whose component is not
acyclic, as a finset of finsets of rules. -/
noncomputable def cycComponents : Finset (Finset V) :=
  (Finset.univ.filter (fun R => ¬ IsAcyclicComponent G R)).image (component G)

/-- Membership in the cyclic components, unfolded. -/
theorem mem_cycComponents (C : Finset V) :
    C ∈ cycComponents G ↔ ∃ R, ¬ IsAcyclicComponent G R ∧ component G R = C := by
  classical
  simp [cycComponents]

/-! ### What the cut keeps at an acyclic or linear component -/

/-- **At an acyclic component the cut skeleton keeps no reference.** The only member of the
component is the rule itself, which none of its productions references. -/
theorem cutGraph_mult_eq_zero_of_isAcyclicComponent (G : Skeleton V) {R : V}
    (hR : IsAcyclicComponent G R) (p : G.Production R) (S : V) : (cutGraph G).mult R p S = 0 := by
  by_cases h : S ∈ component G R
  · rw [cutGraph_mult_of_mem G p h]
    rw [hR.1, Finset.mem_singleton] at h
    subst h
    by_contra hne
    exact hR.2 ⟨p, hne⟩
  · exact cutGraph_mult_of_not_mem G p h

/-- **At a rule of a linear component every production of the cut skeleton keeps at most one
reference occurrence.** -/
theorem sum_cutGraph_mult_le_one_of_isLinearComponent (G : Skeleton V) {R : V}
    (hR : IsLinearComponent G R) (p : G.Production R) : ∑ S, (cutGraph G).mult R p S ≤ 1 := by
  rw [sum_cutGraph_mult_eq_stayMult]
  exact hR.2 R (mem_component_self G R) p

/-! ### In-component row sums of a mean matrix -/

/-- **The in-component row sum is the sum of the assignment times the stay multiplicity.** Summing
the row of the mean matrix over the rule's own component keeps, production by production, exactly
the reference occurrences the production places inside the component. -/
theorem sum_component_meanMatrix_eq (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) (R : V)
    :
    ∑ S ∈ component G R, G.meanMatrix P R S
      = ∑ p : G.Production R, P R p * (stayMult G R p : ℝ) := by
  simp_rw [Skeleton.meanMatrix_apply, stayMult, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-! ### Stays and exits of a rule -/

open Classical in
/-- The **stay face** of a rule: its productions referencing its own component. -/
noncomputable def stayFace (R : V) : Finset (G.Production R) :=
  Finset.univ.filter (fun p => IsStay G R p)

open Classical in
/-- The **exits** of a rule: its productions referencing nothing in its own component. -/
noncomputable def exitFace (R : V) : Finset (G.Production R) :=
  Finset.univ.filter (fun p => IsExit G R p)

/-- Membership in the stay face, unfolded. -/
@[simp] theorem mem_stayFace (R : V) (p : G.Production R) : p ∈ stayFace G R ↔ IsStay G R p := by
  classical
  simp [stayFace]

/-- Membership in the exits, unfolded. -/
@[simp] theorem mem_exitFace (R : V) (p : G.Production R) : p ∈ exitFace G R ↔ IsExit G R p := by
  classical
  simp [exitFace]

/-- A stay is **mixed** when it also references a rule outside its rule's component. -/
def IsMixedStay (R : V) (p : G.Production R) : Prop :=
  IsStay G R p ∧ ∃ S ∉ component G R, G.mult R p S ≠ 0

/-- A stay is **plain** when it references no rule outside its rule's component. -/
def IsPlainStay (R : V) (p : G.Production R) : Prop :=
  IsStay G R p ∧ ∀ S ∉ component G R, G.mult R p S = 0

/-- A rule is **all-exit** when every one of its productions is an exit. -/
def IsAllExit (R : V) : Prop :=
  ∀ p : G.Production R, IsExit G R p

/-! ### Down-closure, closure size, and what lies strictly below -/

open Classical in
/-- The **down-closure** of a rule: the rule itself together with every rule it reaches in
the dependency graph (reachability from a start, reflexive). -/
noncomputable def downClosure (R : V) : Finset V :=
  Finset.univ.filter (fun S => S = R ∨ ReachByStep G R S)

/-- Membership in the down-closure, unfolded. -/
theorem mem_downClosure (R S : V) : S ∈ downClosure G R ↔ S = R ∨ ReachByStep G R S := by
  classical
  simp [downClosure]

/-- The **closure size** of a rule: the number of rules in its down-closure. -/
noncomputable def closureSize (R : V) : ℕ :=
  (downClosure G R).card

/-- `S` lies **strictly below** `R` when `R` reaches `S` and `S` is outside the component of
`R`. -/
def StrictlyBelow (S R : V) : Prop :=
  ReachByStep G R S ∧ S ∉ component G R

/-- A rule is **acyclic below** when every rule of its down-closure, the rule included, has an
acyclic component. -/
def IsAcyclicBelow (R : V) : Prop :=
  ∀ S ∈ downClosure G R, IsAcyclicComponent G S

/-- **No cyclic component lies strictly below** a rule: every rule strictly below it has an
acyclic component. The rule's own component is not constrained. -/
def IsAcyclicStrictlyBelow (R : V) : Prop :=
  ∀ S, StrictlyBelow G S R → IsAcyclicComponent G S

/-! ### Levels of the condensation -/

open Classical in
/-- One **condensation step**: from a set `X` of rules, the rules all of whose strictly-below
rules lie in `X`. -/
noncomputable def componentStep (X : Finset V) : Finset V :=
  Finset.univ.filter (fun R => ∀ S, StrictlyBelow G S R → S ∈ X)

/-- Membership in one condensation step, unfolded. -/
theorem mem_componentStep (X : Finset V) (R : V) :
    R ∈ componentStep G X ↔ ∀ S, StrictlyBelow G S R → S ∈ X := by
  classical
  simp [componentStep]

/-- The **condensation levels**: level `0` is the set of rules with nothing strictly below,
and level `k + 1` is the set of rules all of whose strictly-below rules lie in level `k`. -/
noncomputable def componentLevel : ℕ → Finset V
  | 0 => componentStep G ∅
  | k + 1 => componentStep G (componentLevel k)

/-- Level `0` unfolded. -/
@[simp] theorem componentLevel_zero : componentLevel G 0 = componentStep G ∅ := rfl

/-- Level `k + 1` unfolded. -/
@[simp] theorem componentLevel_succ (k : ℕ) :
    componentLevel G (k + 1) = componentStep G (componentLevel G k) := rfl

open Classical in
/-- The **condensation rank** of a rule: the least level containing it, so rank `0` at a rule
with nothing strictly below and otherwise one more than the largest rank strictly below.
Junk value `Fintype.card V` if the rule lies in no level. -/
noncomputable def componentRank (R : V) : ℕ :=
  if h : ∃ k, R ∈ componentLevel G k then Nat.find h else Fintype.card V

/-- The **condensation height**: the largest condensation rank (`0` for a one-level condensation,
and for an empty rule set). -/
noncomputable def condensationHeight : ℕ :=
  Finset.univ.sup (componentRank G)

/-! ### Outside-uniform sets and entry rules -/

omit [DecidableEq V] in
/-- A set `C` of rules is **outside-uniform** when every production of every rule of `C`
references one and the same multiset of rules outside `C`. -/
def IsOutsideUniform (C : Finset V) : Prop :=
  ∀ R ∈ C, ∀ R' ∈ C, ∀ (p : G.Production R) (p' : G.Production R'), ∀ S ∉ C,
    G.mult R p S = G.mult R' p' S

open Classical in
/-- The **entry rules of `C` from `R`**: `{R}` if `R ∈ C`; otherwise the rules of `C`
referenced by a production of a rule outside `C` in the down-closure of `R`. -/
noncomputable def entryRules (C : Finset V) (R : V) : Finset V :=
  if R ∈ C then {R}
  else C.filter (fun Q => ∃ T ∈ downClosure G R, T ∉ C ∧ Refs G T Q)

/-- The entry rules from a member are the member itself. -/
theorem entryRules_of_mem {C : Finset V} {R : V} (h : R ∈ C) : entryRules G C R = {R} := by
  classical
  simp [entryRules, h]

/-- Membership in the entry rules from a non-member, unfolded. -/
theorem mem_entryRules_of_notMem {C : Finset V} {R : V} (h : R ∉ C) (Q : V) :
    Q ∈ entryRules G C R ↔ Q ∈ C ∧ ∃ T ∈ downClosure G R, T ∉ C ∧ Refs G T Q := by
  classical
  simp [entryRules, h]

/-! ### Descent rank and descent face inside a set of rules -/

open Classical in
/-- One **descent step** inside `C`: from a set `X`, the rules of `C` having a production all
of whose references in `C` lie in `X`. A production with no reference in `C` qualifies
vacuously. It is monotone in `X` (`descentStep_mono`). -/
noncomputable def descentStep (C X : Finset V) : Finset V :=
  C.filter (fun R => ∃ p : G.Production R, ∀ S ∈ C, G.mult R p S ≠ 0 → S ∈ X)

/-- Membership in one descent step, unfolded. -/
theorem mem_descentStep (C X : Finset V) (R : V) :
    R ∈ descentStep G C X ↔ R ∈ C ∧ ∃ p : G.Production R, ∀ S ∈ C, G.mult R p S ≠ 0 → S ∈ X := by
  classical
  simp [descentStep]

/-- The descent step is monotone. -/
theorem descentStep_mono (C : Finset V) {X Y : Finset V} (h : X ⊆ Y) :
    descentStep G C X ⊆ descentStep G C Y := fun R hR =>
  have hR' := (mem_descentStep G C X R).1 hR
  (mem_descentStep G C Y R).2 ⟨hR'.1, hR'.2.imp fun _ hp S hS hm => h (hp S hS hm)⟩

/-- The **descent levels** inside `C`: level `0` is the set of rules of `C` with a production having
no reference in `C`, and level `k + 1` the set of rules of `C` with a production all of whose
references in `C` lie in level `k`; so level `k` consists of the rules of finite descent rank at
most `k`. -/
noncomputable def descentLevel (C : Finset V) : ℕ → Finset V
  | 0 => descentStep G C ∅
  | k + 1 => descentStep G C (descentLevel C k)

/-- Level `0` unfolded. -/
@[simp] theorem descentLevel_zero (C : Finset V) : descentLevel G C 0 = descentStep G C ∅ := rfl

/-- Level `k + 1` unfolded. -/
@[simp] theorem descentLevel_succ (C : Finset V) (k : ℕ) :
    descentLevel G C (k + 1) = descentStep G C (descentLevel G C k) := rfl

open Classical in
/-- The **descent rank** inside `C`: the least descent level containing the rule. It is the least
function with rank `0` at a rule having a production with no reference in `C`, and otherwise rank
`1 + min_p max {rank S : S ∈ C, c_p(S) ≥ 1}`, where `p` runs over the productions of the rule and
`c_p(S)` counts the references of `p` to `S`. Junk value `Fintype.card V` at a rule in no level
(every rule outside `C`, and a rule of `C` without a finite rank). -/
noncomputable def descentRank (C : Finset V) (R : V) : ℕ :=
  if h : ∃ k, R ∈ descentLevel G C k then Nat.find h else Fintype.card V

open Classical in
/-- The **descent face** of `R` inside `C`: the productions of `R` all of whose references in
`C` have descent rank strictly below that of `R`. -/
noncomputable def descentFace (C : Finset V) (R : V) : Finset (G.Production R) :=
  Finset.univ.filter
    (fun p => ∀ S ∈ C, G.mult R p S ≠ 0 → descentRank G C S < descentRank G C R)

/-- Membership in the descent face, unfolded. -/
theorem mem_descentFace (C : Finset V) (R : V) (p : G.Production R) :
    p ∈ descentFace G C R ↔
      ∀ S ∈ C, G.mult R p S ≠ 0 → descentRank G C S < descentRank G C R := by
  classical
  simp [descentFace]

/-! ### Rigid components and the path class -/

/-- A set `C` of rules is **rigid** when it is a cyclic component, the component of each member is
linear, every member has exactly one stay, and every rule outside `C` referenced by a stay
of a member has exactly one complete derivation. -/
def IsRigid (C : Finset V) : Prop :=
  C ∈ cycComponents G ∧ (∀ R ∈ C, IsLinearComponent G R) ∧ (∀ R ∈ C, ∃! p : G.Production R, IsStay G
      R p) ∧
    ∀ R ∈ C, ∀ p : G.Production R, IsStay G R p → ∀ S ∉ C, G.mult R p S ≠ 0 →
      Nonempty (Unique (G.Derivation S))

/-- The reach of `s` is in the **path class** when every production of every rule in the
down-closure of `s` carries at most one reference occurrence, `Σ_S c_p(S) ≤ 1`. -/
def IsPathClassFrom (s : V) : Prop :=
  ∀ R ∈ downClosure G s, ∀ p : G.Production R, ∑ S, G.mult R p S ≤ 1

/-! ### Strictly below is a strict order read on components -/

/-- **No rule is strictly below itself.** -/
theorem not_strictlyBelow_self (R : V) : ¬ StrictlyBelow G R R :=
  fun h => h.2 (mem_component_self G R)

/-- **Strictly below is transitive.** -/
theorem strictlyBelow_trans {T S R : V} (hTS : StrictlyBelow G T S) (hSR : StrictlyBelow G S R) :
    StrictlyBelow G T R := by
  refine ⟨hSR.1.trans hTS.1, fun hT => hSR.2 ?_⟩
  rcases (mem_component_iff G R T).1 hT with rfl | ⟨_, hTR⟩
  · exact (mem_component_iff G _ S).2 (Or.inr ⟨hSR.1, hTS.1⟩)
  · exact (mem_component_iff G R S).2 (Or.inr ⟨hSR.1, hTS.1.trans hTR⟩)

/-- **Two rules of one component have the same rules strictly below them.** -/
theorem strictlyBelow_iff_of_mem_component {R T : V} (hT : T ∈ component G R) (S : V) :
    StrictlyBelow G S T ↔ StrictlyBelow G S R := by
  unfold StrictlyBelow
  rw [component_eq_of_mem G hT]
  rcases (mem_component_iff G R T).1 hT with rfl | ⟨hRT, hTR⟩
  · exact Iff.rfl
  · exact ⟨fun h => ⟨hRT.trans h.1, h.2⟩, fun h => ⟨hTR.trans h.1, h.2⟩⟩

/-- **A reference leaving a component goes strictly below the component**: a production of a rule of
the component of `R` referencing a rule `S` outside that component puts `S` strictly below `R`. -/
theorem strictlyBelow_of_mult_ne_zero {R T S : V} (hT : T ∈ component G R) {p : G.Production T}
    (hp : G.mult T p S ≠ 0) (hS : S ∉ component G R) : StrictlyBelow G S R :=
  (strictlyBelow_iff_of_mem_component G hT S).1
    ⟨Relation.TransGen.single ⟨p, hp⟩, by rwa [component_eq_of_mem G hT]⟩

/-! ### Every rule has a rank, below the number of rules -/

/-- **Every rule lies in a condensation level below the number of rules.** -/
theorem exists_mem_componentLevel_lt_card (R : V) :
    ∃ k < Fintype.card V, R ∈ componentLevel G k := by
  classical
  let below : V → Finset V := fun R => Finset.univ.filter fun S => StrictlyBelow G S R
  have hmem : ∀ {S R : V}, S ∈ below R ↔ StrictlyBelow G S R := by
    intro S R
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : ∀ {S R : V}, StrictlyBelow G S R → (below S).card < (below R).card := by
    intro S R h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun T hT => ?_).2 ⟨S, ?_, ?_⟩)
    · exact hmem.2 (strictlyBelow_trans G (hmem.1 hT) h)
    · exact hmem.2 h
    · exact fun hS => not_strictlyBelow_self G S (hmem.1 hS)
  have hlevel : ∀ n, ∀ R, (below R).card ≤ n → R ∈ componentLevel G n := by
    intro n
    induction n with
    | zero =>
      intro R hR
      rw [componentLevel_zero, mem_componentStep]
      exact fun S hS => absurd (hlt hS) (by omega)
    | succ n ih =>
      intro R hR
      rw [componentLevel_succ, mem_componentStep]
      exact fun S hS => ih S (by have := hlt hS; omega)
  have hcard : (below R).card < Fintype.card V := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨R, Finset.mem_univ R, fun hR => not_strictlyBelow_self G R (hmem.1 hR)⟩)
  exact ⟨_, hcard, hlevel _ R le_rfl⟩

/-- **A rule lies in the level of its rank.** -/
theorem mem_componentLevel_componentRank (R : V) :
    R ∈ componentLevel G (componentRank G R) := by
  have h : ∃ k, R ∈ componentLevel G k :=
    (exists_mem_componentLevel_lt_card G R).imp fun _ hk => hk.2
  rw [componentRank, dif_pos h]
  exact Nat.find_spec h

/-- **The rank is the least level**: a rule of level `k` has rank at most `k`. -/
theorem componentRank_le_of_mem_componentLevel {R : V} {k : ℕ} (h : R ∈ componentLevel G k) :
    componentRank G R ≤ k := by
  rw [componentRank, dif_pos ⟨k, h⟩]
  exact Nat.find_min' _ h

/-- **The rank of a rule is below the number of rules.** -/
theorem componentRank_lt_card (R : V) : componentRank G R < Fintype.card V := by
  obtain ⟨k, hk, hR⟩ := exists_mem_componentLevel_lt_card G R
  exact (componentRank_le_of_mem_componentLevel G hR).trans_lt hk

/-- **The rank strictly decreases going strictly below.** -/
theorem componentRank_lt_of_strictlyBelow {S R : V} (h : StrictlyBelow G S R) :
    componentRank G S < componentRank G R := by
  have hR := mem_componentLevel_componentRank G R
  cases hk : componentRank G R with
  | zero =>
    rw [hk, componentLevel_zero, mem_componentStep] at hR
    exact absurd (hR S h) (Finset.notMem_empty S)
  | succ k =>
    rw [hk, componentLevel_succ, mem_componentStep] at hR
    exact Nat.lt_succ_of_le (componentRank_le_of_mem_componentLevel G (hR S h))

/-- **The rules of one component have one rank.** -/
theorem componentRank_eq_of_mem_component {R T : V} (hT : T ∈ component G R) :
    componentRank G T = componentRank G R := by
  have hlev : ∀ k, T ∈ componentLevel G k ↔ R ∈ componentLevel G k := by
    intro k
    cases k with
    | zero =>
      simp only [componentLevel_zero, mem_componentStep, strictlyBelow_iff_of_mem_component G hT]
    | succ k =>
      simp only [componentLevel_succ, mem_componentStep, strictlyBelow_iff_of_mem_component G hT]
  exact le_antisymm
    (componentRank_le_of_mem_componentLevel G ((hlev _).2 (mem_componentLevel_componentRank G R)))
    (componentRank_le_of_mem_componentLevel G ((hlev _).1 (mem_componentLevel_componentRank G T)))

/-! ### The rank sweep -/

/-- **The rank is at most the condensation height.** -/
theorem componentRank_le_condensationHeight (R : V) :
    componentRank G R ≤ condensationHeight G :=
  Finset.le_sup (f := componentRank G) (Finset.mem_univ R)

/-- **Sweeping the ranks cyclically is fair**: the schedule updating at time `t` the rules of
rank `t mod (height + 1)` updates every rule beyond every time. -/
theorem isFair_componentRank_mod :
    Skeleton.IsFair (fun t => Finset.univ.filter fun R =>
      componentRank G R = t % (condensationHeight G + 1)) := by
  intro R t
  refine ⟨(condensationHeight G + 1) * t + componentRank G R, ?_, ?_⟩
  · exact le_add_right (Nat.le_mul_of_pos_left t (Nat.succ_pos _))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.mul_add_mod,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (componentRank_le_condensationHeight G R))]

end Condensation

namespace SingleReferenceStrata

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A production with at most one reference and at least one reference has exactly one, and it is
simple. -/
lemma exists_single_ref {R : V} {p : G.Production R} (hle : ∑ S, G.mult R p S ≤ 1)
    (hne : ¬ ∀ S, G.mult R p S = 0) :
    ∃ T, G.mult R p T = 1 ∧ ∀ S, S ≠ T → G.mult R p S = 0 := by
  classical
  obtain ⟨T, hT⟩ := not_forall.1 hne
  have h1 : G.mult R p T ≤ 1 :=
    le_trans (Finset.single_le_sum (fun S _ => Nat.zero_le (G.mult R p S)) (Finset.mem_univ T)) hle
  refine ⟨T, by omega, fun S hS => ?_⟩
  have hpair := (Finset.sum_le_sum_of_subset (Finset.subset_univ ({T, S} : Finset V))).trans hle
  rw [Finset.sum_pair (Ne.symm hS)] at hpair
  omega

end SingleReferenceStrata

open scoped BigOperators ENNReal in
open Matrix in
open Condensation Skeleton in
/-- **A cyclic component is nonempty.** -/
theorem PoweredComponent.nonempty_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) : (↑C : Set V).Nonempty := by
  obtain ⟨R, -, rfl⟩ := (Condensation.mem_cycComponents G C).1 hC
  exact ⟨R, Condensation.mem_component_self G R⟩

open scoped BigOperators ENNReal in
open Filter in
open Condensation in
/-- A cyclic component is the component of each of its rules. -/
theorem CensusShape.component_eq_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq
    V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {R : V} (hR : R ∈ C) :
    PricedGrammars.Condensation.component G R = C := by
  obtain ⟨R', -, rfl⟩ := (mem_cycComponents G C).mp hC
  exact component_eq_of_mem G hR

open scoped BigOperators ENNReal in
open Filter in
open Condensation in
/-- No rule of a cyclic component has an acyclic component. -/
theorem CensusShape.not_isAcyclicComponent_of_mem_cycComponents {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {R₀ : V} (hR₀ : R₀ ∈ C) :
    ¬PricedGrammars.Condensation.IsAcyclicComponent G R₀ := by
  obtain ⟨R, hR, rfl⟩ := (mem_cycComponents G C).mp hC
  intro hac
  have hcomp : component G R₀ = component G R := component_eq_of_mem G hR₀
  have h1 : component G R = {R₀} := by rw [← hcomp]; exact hac.1
  have hRR : R = R₀ := Finset.mem_singleton.mp (h1 ▸ mem_component_self G R)
  subst hRR
  exact hR hac

/-- **Strictly below is well founded**: the condensation rank strictly decreases along it. -/
theorem Condensation.wellFounded_strictlyBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) : WellFounded
    (PricedGrammars.Condensation.StrictlyBelow G) :=
  Subrelation.wf (fun h => componentRank_lt_of_strictlyBelow G h)
    (InvImage.wf (componentRank G) wellFounded_lt)

/-- **Induction up the condensation**: a property holding at every rule whenever it holds at
every rule strictly below holds at every rule. -/
theorem Condensation.strictlyBelow_induction {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {P : V → Prop}
    (h : ∀ (R : V), (∀ (S : V), PricedGrammars.Condensation.StrictlyBelow G S R → P S) → P
      R)
    (R : V) : P R :=
  (wellFounded_strictlyBelow G).induction R h

/-- **The closure size strictly decreases going strictly below**: the down-closure of a rule
strictly below `R` has fewer rules than that of `R`. -/
theorem Condensation.closureSize_lt_of_strictlyBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {S R : V}
    (h : PricedGrammars.Condensation.StrictlyBelow G S R) :
    PricedGrammars.Condensation.closureSize G S < PricedGrammars.Condensation.closureSize G
        R
      :=
    by
  unfold closureSize
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun T hT => ?_).2 ⟨R, ?_, ?_⟩)
  · rw [mem_downClosure] at hT ⊢
    rcases hT with rfl | hST
    · exact Or.inr h.1
    · exact Or.inr (h.1.trans hST)
  · exact (mem_downClosure G R R).2 (Or.inl rfl)
  · intro hR
    rcases (mem_downClosure G S R).1 hR with rfl | hSR
    · exact h.2 (mem_component_self G _)
    · exact h.2 ((mem_component_iff G R S).2 (Or.inr ⟨h.1, hSR⟩))

/-- **A rule has closure size at least one**: it lies in its own down-closure. -/
theorem Condensation.one_le_closureSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R : V) : (1 : ℕ) ≤
    PricedGrammars.Condensation.closureSize G R :=
  Finset.card_pos.2 ⟨R, (mem_downClosure G R R).2 (Or.inl rfl)⟩

/-- **A rule strictly below a rule of the down-closure of `R` is strictly below `R`.** -/
theorem Condensation.strictlyBelow_of_mem_downClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R T S : V}
    (hT : T ∈ PricedGrammars.Condensation.downClosure G R)
    (hS : PricedGrammars.Condensation.StrictlyBelow G S T) :
    PricedGrammars.Condensation.StrictlyBelow G S R := by
  rcases (mem_downClosure G R T).1 hT with rfl | hRT
  · exact hS
  · by_cases hc : T ∈ component G R
    · exact (strictlyBelow_iff_of_mem_component G hc S).1 hS
    · exact strictlyBelow_trans G hS ⟨hRT, hc⟩

/-- **The down-closure of a rule of the down-closure of `R` lies inside that of `R`.** -/
theorem Condensation.downClosure_subset_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V}
    (hS : S ∈ PricedGrammars.Condensation.downClosure G R) :
    PricedGrammars.Condensation.downClosure G S ⊆
    PricedGrammars.Condensation.downClosure G R := by
  intro T hT
  rw [mem_downClosure] at hS hT ⊢
  rcases hT with rfl | hST
  · exact hS
  · rcases hS with rfl | hRS
    · exact Or.inr hST
    · exact Or.inr (hRS.trans hST)

/-- At an all-exit rule every production references nothing in the rule's own component. -/
theorem Skeleton.mult_eq_zero_of_isAllExit {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R : V}
    (hR : PricedGrammars.Condensation.IsAllExit G R) (p : G.Production R) {S : V}
    (hS : S ∈ PricedGrammars.Condensation.component G R) : G.mult R p S = (0 : ℕ) := by
  by_contra h
  exact hR p ⟨S, hS, h⟩

/-- A rule reached from a rule strictly below `R` is strictly below `R`. -/
theorem Skeleton.strictlyBelow_of_strictlyBelow_of_reach {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) {R S T : V}
    (hS : PricedGrammars.Condensation.StrictlyBelow G S R)
    (hST : PricedGrammars.Condensation.ReachByStep G S T) :
    PricedGrammars.Condensation.StrictlyBelow G T R := by
  refine ⟨hS.1.trans hST, fun hT => hS.2 ?_⟩
  refine (Condensation.mem_component_iff G R S).2 (Or.inr ⟨hS.1, ?_⟩)
  rcases (Condensation.mem_component_iff G R T).1 hT with rfl | ⟨_, hTR⟩
  · exact hST
  · exact hST.trans hTR

/-- Under no cyclic component strictly below `R`, every rule strictly below `R` is acyclic below. -/
theorem Skeleton.isAcyclicBelow_of_strictlyBelow {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S : V}
    (hbelow : PricedGrammars.Condensation.IsAcyclicStrictlyBelow G R)
    (hS : PricedGrammars.Condensation.StrictlyBelow G S R) :
    PricedGrammars.Condensation.IsAcyclicBelow G S := by
  intro T hT
  rcases (Condensation.mem_downClosure G S T).1 hT with rfl | hST
  · exact hbelow _ hS
  · exact hbelow T (G.strictlyBelow_of_strictlyBelow_of_reach hS hST)

/-- An acyclic rule with no cyclic component strictly below is acyclic below. -/
theorem Skeleton.isAcyclicBelow_of_isAcyclicComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R : V}
    (hbelow : PricedGrammars.Condensation.IsAcyclicStrictlyBelow G R)
    (hR : PricedGrammars.Condensation.IsAcyclicComponent G R) :
    PricedGrammars.Condensation.IsAcyclicBelow G R := by
  intro T hT
  rcases (Condensation.mem_downClosure G R T).1 hT with rfl | hRT
  · exact hR
  · by_cases hTC : T ∈ Condensation.component G R
    · rw [hR.1, Finset.mem_singleton] at hTC
      exact hTC ▸ hR
    · exact hbelow T ⟨hRT, hTC⟩

/-- An exit has no reference into its rule's component. -/
theorem Skeleton.not_mem_component_of_isExit {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {T : V} {p : G.Production T}
    (hp : PricedGrammars.Condensation.IsExit G T p) (c : (S : V) × Fin (G.mult T p S)) :
    c.fst ∉ PricedGrammars.Condensation.component G T :=
  fun hc => hp ⟨c.1, hc, (Fin.pos c.2).ne'⟩

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Descent levels, descent ranks and exits -/

/-- The descent levels increase by one step. -/
theorem descentLevel_subset_succ (C : Finset V) (k : ℕ) :
    descentLevel G C k ⊆ descentLevel G C (k + 1) := by
  induction k with
  | zero => exact descentStep_mono G C (Finset.empty_subset _)
  | succ k ih => exact descentStep_mono G C ih

/-- The descent levels increase. -/
theorem descentLevel_mono (C : Finset V) : Monotone (descentLevel G C) :=
  monotone_nat_of_le_succ (descentLevel_subset_succ G C)

/-- **Every rule of a set has a finite descent rank inside it**, on a productive
skeleton: it lies in some descent level. -/
theorem exists_mem_descentLevel (hprod : G.Productive) (C : Finset V)
    {R : V} (hR : R ∈ C) : ∃ k, R ∈ descentLevel G C k := by
  induction hprod R with
  | @step R p _ ih =>
    classical
    have hk : ∀ S : V, ∃ k, S ∈ C → G.mult R p S ≠ 0 → S ∈ descentLevel G C k := by
      intro S
      by_cases h : S ∈ C ∧ G.mult R p S ≠ 0
      · obtain ⟨k, hk⟩ := ih S h.2 h.1
        exact ⟨k, fun _ _ => hk⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose k hk using hk
    refine ⟨Finset.univ.sup k + 1, ?_⟩
    rw [descentLevel_succ, mem_descentStep]
    exact ⟨hR, p, fun S hS hm =>
      descentLevel_mono G C (Finset.le_sup (Finset.mem_univ S)) (hk S hS hm)⟩

/-- A rule of a descent level has descent rank at most the level. -/
theorem descentRank_le_of_mem (C : Finset V) {R : V} {k : ℕ} (h : R ∈ descentLevel G C k) :
    descentRank G C R ≤ k := by
  classical
  have hex : ∃ k, R ∈ descentLevel G C k := ⟨k, h⟩
  rw [descentRank, dif_pos hex]
  exact Nat.find_min' hex h

/-- A rule with a finite descent rank lies in the level of its rank. -/
theorem mem_descentLevel_descentRank (C : Finset V) {R : V}
    (h : ∃ k, R ∈ descentLevel G C k) : R ∈ descentLevel G C (descentRank G C R) := by
  classical
  rw [descentRank, dif_pos h]
  exact Nat.find_spec h

end Condensation

open scoped ENNReal in
/-- A rule reachable from a rule acyclic below is itself acyclic below. -/
theorem Skeleton.isAcyclicBelow_of_mem_downClosure {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) [DecidableEq V] {R T : V}
    (hR : PricedGrammars.Condensation.IsAcyclicBelow G R)
    (hT : T ∈ PricedGrammars.Condensation.downClosure G R) :
    PricedGrammars.Condensation.IsAcyclicBelow G T :=
  fun S hS => hR S (Condensation.downClosure_subset_of_mem G hT hS)

/-- **No cyclic component lies strictly below the only rule.** -/
theorem Condensation.isAcyclicStrictlyBelow_of_fin_one
    (G : PricedGrammars.Skeleton (Fin (1 : ℕ))) (R : Fin (1 : ℕ)) :
    PricedGrammars.Condensation.IsAcyclicStrictlyBelow G R :=
  fun S hS => absurd (Subsingleton.elim S R ▸ mem_component_self G R) hS.2

/-- **The component of the only rule is cyclic exactly when some production references the
rule.** -/
theorem Condensation.not_isAcyclicComponent_iff_of_fin_one
    (G : PricedGrammars.Skeleton (Fin (1 : ℕ))) (R : Fin (1 : ℕ)) :
    ¬PricedGrammars.Condensation.IsAcyclicComponent G R ↔ ∃ p, G.mult R p R ≠ (0 : ℕ) := by
  rw [IsAcyclicComponent, not_and, not_not]
  exact ⟨fun h => h (component_eq_singleton_of_fin_one G R), fun h _ => h⟩

/-- A linear component is not branching: every production of its rules keeps at most one
reference occurrence inside the component. -/
theorem Condensation.not_isBranchingComponent_of_isLinearComponent {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {R : V}
    (h : PricedGrammars.Condensation.IsLinearComponent G R) :
    ¬PricedGrammars.Condensation.IsBranchingComponent G R := by
  rintro ⟨S, hS, p, hp⟩
  have := h.2 S hS p
  omega

end PricedGrammars
