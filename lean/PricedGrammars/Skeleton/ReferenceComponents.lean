/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The dependency graph, its components, stays and exits, and the cut skeleton

A rule references another when some production of it has the other among its references;
this is the dependency graph of the grammar. Its components (strongly connected components)
partition the rules, and a production is a stay when it references its own rule's component and an
exit otherwise. This module builds the dependency graph and its components, the stay
multiplicity and the stay/exit dichotomy, the count below a production at an export vector, and
the cut skeleton that deletes every off-component reference; and it records what an embedding of
productions does to all of these. No charge, share vector or law is in force.

## Main definitions

* `Condensation.Refs`, `Condensation.ReachByStep` — the dependency graph and reachability along a
  nonempty path in it.
* `Condensation.component` — the component of `R`: `R` together with every rule mutually reachable
  with it, as a `Finset`.
* `Condensation.IsStay`, `Condensation.IsExit`, `Condensation.HasExit` — a production
  references its own rule's component; references nothing in it; a rule has an exit.
* `Condensation.stayMult` — the number of reference occurrences of a production lying in its
  own rule's component, with multiplicity.
* `Laps.inComponentChildren` — the number of reference occurrences of a production lying in a given
  set of rules.
* `Condensation.below` — the count below a production at an export vector `pool`:
  `∏_{S ∉ component G R} pool S ^ c_p(S)`.
* `Condensation.cutGraph` — the cut skeleton: the grammar's rules and productions with every
  off-component multiplicity zeroed and surcharge `cost = 0`.
* `Condensation.cutRefEquiv` — the references of a production of the cut are its references
  inside its rule's component.

## Main results

* `Condensation.mem_component_iff`, `Condensation.component_eq_of_mem`,
  `Condensation.component_eq_component_iff`,
  `Skeleton.mem_component_of_mem_component_of_mem_component`,
  `DiversityEnclosure.not_mem_of_mem_component_of_not_mem` — membership in a component is mutual
  reachability, and the components partition the rules.
* `Condensation.mem_component_of_reach_of_reach`, `Condensation.reach_of_mem_component_of_ne`,
  `CensusShape.reflTransGen_of_mem_component`,
  `CensusShape.reflTransGen_of_mem_comp'` — a component is saturated, and distinct members
  are mutually reachable.
* `Condensation.isExit_iff_stayMult_eq_zero`, `Condensation.isStay_iff_stayMult_pos`,
  `Condensation.isStay_of_two_le_stayMult` — the stay/exit dichotomy read off the stay
  multiplicity; `Skeleton.isExit_of_forall_mult_eq_zero` — a production making no children
  is an exit.
* `Condensation.exists_isExit_of_productive` — on a productive grammar every component
  has a rule with an exit.
* `Condensation.refs_of_addProductions`, `Condensation.reach_of_addProductions`,
  `Condensation.reach_of_refs_addProductions`, `Condensation.reach_addProductions_iff`,
  `Condensation.component_addProductions_eq`, `Skeleton.isProductive_of_addProductions`
  — under an embedding of productions preserving multiplicities, references, reachability and
  productivity only grow, and reachability and every component are unchanged when each added
  production references only rules already reachable from its own rule.
* `Condensation.refs_congr_outside` — two grammars whose productions agree outside a set of
  rules have the same references from outside it.
* `Condensation.below_pos`, `Condensation.one_le_below` — the count below a production is
  positive at a positive export vector, and at least one when every off-component export it reads is
  at least one.
* `Condensation.refs_cutGraph`, `Condensation.reach_cutGraph`,
  `Condensation.component_cutGraph_subset`, `Condensation.cutGraph_productive`,
  `Condensation.sum_cutGraph_mult_eq_stayMult`, `Condensation.two_le_sum_cutGraph_mult_iff`,
  `Condensation.mem_component_of_cutGraph_ref` — the cut adds no reference, keeps
  productivity, and keeps exactly the stay multiplicity of each production.
* `Condensation.component_eq_singleton_of_fin_one`, `Condensation.isStay_iff_of_fin_one`,
  `Condensation.stayMult_eq_of_fin_one` — on a one-rule grammar the component is the rule, and a
  production is a stay exactly when it references the rule.

## Modeling decisions

* **`component G R` is a component of the dependency graph, taken as a `Finset`.** `R` is always
  a member (`Condensation.mem_component_self`), so a rule on no cycle and with no
  self-reference has the singleton component `{R}` and every one of its productions is an exit.
* **The cut skeleton deletes the off-component references instead of redirecting them.**
  `cutGraph G` keeps the grammar's productions and out-degrees, zeroes the multiplicity of
  every off-component reference, and carries `cost = 0`.
* **`pool` is a free export vector.** `below` reads it only off the production's own component; no
  consistency of `pool` with any solve is assumed.
* **Namespaces.** The objects live in the namespace `Condensation`, the name of the
  condensation of the dependency graph into its components.

## Scope

* Components, stays and exits are statements about the skeleton only; whether a component is linear,
  branching or acyclic is not decided here.
* `exists_isExit_of_productive` needs a productive grammar.
* The positivity and lower bound on `below` need a positive export vector, respectively one at
  least one off the component; nothing is claimed at other export vectors.
* The charge read off the count below, its locality in the export vector, and the charged base built
  on the cut are not here (`PricedGrammars.Charge.ExportCharge`,
  `PricedGrammars.Pricing.ChargedLocality`,
  `PricedGrammars.Pricing.Condensation`).

## Tags

skeleton, dependency graph, strongly connected component, stay, exit, cut skeleton
-/

@[expose] public section

namespace PricedGrammars

namespace Laps

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The in-component children** of a production `p` of `R`: the number of its child occurrences
whose rule lies in `C`, multiplicities counted. -/
def inComponentChildren (C : Finset V) (R : V) (p : G.Production R) : ℕ := ∑ S ∈ C, G.mult R p S

end Laps

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable (pool : V → ℝ)

/-! ### The dependency graph and its components -/

/-- The **dependency graph**: `R` references `S` when some production of `R`
carries `S` among its references. -/
def Refs (R S : V) : Prop := ∃ p : G.Production R, G.mult R p S ≠ 0

/-- **Reachability in at least one step**: `S` is reached from `R` along a nonempty path of
references. A rule reaches itself in this sense exactly when it lies on a cycle or references
itself; the reachability that includes the start is `Skeleton.Reach`
(`Skeleton.reach_iff_eq_or_reach` joins the two). -/
def ReachByStep : V → V → Prop := Relation.TransGen (Refs G)

open Classical in
/-- The **component of `R`**: `R` itself together with every rule mutually
reachable with it in the dependency graph. A rule that lies on no cycle and
does not reference itself has the singleton component `{R}`. -/
noncomputable def component (R : V) : Finset V :=
  Finset.univ.filter (fun S => S = R ∨ (ReachByStep G R S ∧ ReachByStep G S R))

/-- **Membership in a component.** A rule `S` lies in the component of `R` exactly when `S = R` or
each of `R` and `S` reaches the other along a nonempty chain of references. -/
lemma mem_component_iff (R S : V) :
    S ∈ component G R ↔ S = R ∨ (ReachByStep G R S ∧ ReachByStep G S R) := by
  classical
  simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every rule is a member of its own component. -/
@[simp] lemma mem_component_self (R : V) : R ∈ component G R :=
  (mem_component_iff G R R).mpr (Or.inl rfl)

/-- **Membership is an equivalence on the component**: the component of a member is
the component itself, so the components of the dependency graph partition the
rules. -/
lemma component_eq_of_mem {R S : V} (h : S ∈ component G R) : component G S = component G R := by
  rcases (mem_component_iff G R S).mp h with rfl | ⟨hRS, hSR⟩
  · rfl
  · refine Finset.ext fun T => ?_
    simp only [mem_component_iff]
    constructor
    · rintro (rfl | ⟨hST, hTS⟩)
      · exact Or.inr ⟨hRS, hSR⟩
      · exact Or.inr ⟨hRS.trans hST, hTS.trans hSR⟩
    · rintro (rfl | ⟨hRT, hTR⟩)
      · exact Or.inr ⟨hSR, hRS⟩
      · exact Or.inr ⟨hSR.trans hRT, hTR.trans hRS⟩

/-- **A component is saturated**: a rule that a member reaches and that reaches a member back
is itself a member. -/
theorem mem_component_of_reach_of_reach (G : Skeleton V) {T R S U : V} (hR : R ∈ component G
    T)
    (hS : S ∈ component G T) (hRU : ReachByStep G R U) (hUS : ReachByStep G U S) :
    U ∈ component G T := by
  rw [mem_component_iff]
  refine Or.inr ⟨?_, ?_⟩
  · rcases (mem_component_iff G T R).mp hR with rfl | ⟨hTR, _⟩
    · exact hRU
    · exact hTR.trans hRU
  · rcases (mem_component_iff G T S).mp hS with rfl | ⟨_, hST⟩
    · exact hUS
    · exact hUS.trans hST

/-- **Distinct members of a component are mutually reachable** in the dependency graph. -/
theorem reach_of_mem_component_of_ne (G : Skeleton V) {T R S : V} (hR : R ∈ component G T)
    (hS : S ∈ component G T) (hne : R ≠ S) : ReachByStep G R S := by
  have hRT : Relation.ReflTransGen (Refs G) R T := by
    rcases (mem_component_iff G T R).mp hR with h | ⟨_, hRT⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact hRT.to_reflTransGen
  have hTS : Relation.ReflTransGen (Refs G) T S := by
    rcases (mem_component_iff G T S).mp hS with h | ⟨hTS, _⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact hTS.to_reflTransGen
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hRT.trans hTS) with h | h
  · exact absurd h.symm hne
  · exact h

/-- A production is a **stay** when it references its rule's own component. -/
def IsStay (R : V) (p : G.Production R) : Prop := ∃ S ∈ component G R, G.mult R p S ≠ 0

/-- A production is an **exit** when it references nothing in its rule's own
component. -/
def IsExit (R : V) (p : G.Production R) : Prop := ¬ IsStay G R p

/-- A rule **has an exit** when one of its productions is an exit. -/
def HasExit (R : V) : Prop := ∃ p : G.Production R, IsExit G R p

/-- The **stay multiplicity** of a production: the number of its reference occurrences
that lie in its own rule's component, multiplicities counted. A production with stay
multiplicity `0` leaves the component altogether; one with stay multiplicity `2` or more keeps
two occurrences inside it. -/
noncomputable def stayMult (G : Skeleton V) (R : V) (p : G.Production R) : ℕ :=
  ∑ S ∈ component G R, G.mult R p S

/-- **An exit is a production of stay multiplicity zero.** -/
theorem isExit_iff_stayMult_eq_zero (G : Skeleton V) (R : V) (p : G.Production R) :
    IsExit G R p ↔ stayMult G R p = 0 := by
  simp [IsExit, IsStay, stayMult, Finset.sum_eq_zero_iff]

/-- **A stay is a production of positive stay multiplicity.** -/
theorem isStay_iff_stayMult_pos (G : Skeleton V) (R : V) (p : G.Production R) :
    IsStay G R p ↔ 0 < stayMult G R p := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ← isExit_iff_stayMult_eq_zero]
  exact not_not.symm

/-- **Two stay occurrences make a stay.** A production of `R` with stay multiplicity at least two is
a stay. -/
theorem isStay_of_two_le_stayMult (G : Skeleton V) {R : V} {p : G.Production R}
    (h : 2 ≤ stayMult G R p) : IsStay G R p :=
  (isStay_iff_stayMult_pos G R p).mpr (lt_of_lt_of_le Nat.zero_lt_two h)

/-! ### The dependency graph under added productions -/

omit [DecidableEq V] in
/-- **References survive added productions.** If the productions of every rule of `G` map into
those of `G'` preserving multiplicities, every reference of `G` is a reference of `G'`. -/
theorem refs_of_addProductions (G G' : Skeleton V) (ι : ∀ R, G.Production R → G'.Production R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S) {R S : V}
    (h : Refs G R S) : Refs G' R S := by
  obtain ⟨p, hp⟩ := h
  exact ⟨ι R p, by rwa [hmult]⟩

omit [DecidableEq V] in
/-- **Reference reachability survives added productions.** If the productions of every rule of
`G` map into those of `G'` preserving multiplicities, every reachable pair of `G` is reachable
in `G'`. -/
theorem reach_of_addProductions (G G' : Skeleton V) (ι : ∀ R, G.Production R → G'.Production
    R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S) {R S : V}
    (h : ReachByStep G R S) : ReachByStep G' R S :=
  Relation.TransGen.mono (fun _ _ => refs_of_addProductions G G' ι hmult) _ _ h

omit [DecidableEq V] in
/-- **A reference of the enlarged skeleton is a path of the original**, when the productions of
every rule of `G` map into those of `G'` preserving multiplicities, and every added production (a
production of `G'` outside the image) references only rules reachable from its rule in `G`. -/
theorem reach_of_refs_addProductions (G G' : Skeleton V)
    (ι : ∀ R, G.Production R → G'.Production R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S)
    (hnew : ∀ R (p' : G'.Production R), (∀ p : G.Production R, ι R p ≠ p') →
      ∀ S, G'.mult R p' S ≠ 0 → ReachByStep G R S) {R S : V} (h : Refs G' R S) :
      ReachByStep G R S := by
  obtain ⟨p', hp'⟩ := h
  by_cases hrange : ∃ p : G.Production R, ι R p = p'
  · obtain ⟨p, rfl⟩ := hrange
    exact Relation.TransGen.single ⟨p, by rwa [hmult] at hp'⟩
  · exact hnew R p' (fun p hp => hrange ⟨p, hp⟩) S hp'

omit [DecidableEq V] in
/-- **Reference reachability is unchanged by added productions** whose references are already
reachable from their rule in the original skeleton. -/
theorem reach_addProductions_iff (G G' : Skeleton V) (ι : ∀ R, G.Production R → G'.Production
    R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S)
    (hnew : ∀ R (p' : G'.Production R), (∀ p : G.Production R, ι R p ≠ p') →
      ∀ S, G'.mult R p' S ≠ 0 → ReachByStep G R S) {R S : V} : ReachByStep G' R S ↔
      ReachByStep G R S :=
  ⟨fun h => Relation.TransGen.closed
      (fun _ _ => reach_of_refs_addProductions G G' ι hmult hnew) _ _ h,
    reach_of_addProductions G G' ι hmult⟩

/-- **Every component is unchanged by added productions** whose references are already reachable
from their rule in the original skeleton. -/
theorem component_addProductions_eq (G G' : Skeleton V)
    (ι : ∀ R, G.Production R → G'.Production R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S)
    (hnew : ∀ R (p' : G'.Production R), (∀ p : G.Production R, ι R p ≠ p') →
      ∀ S, G'.mult R p' S ≠ 0 → ReachByStep G R S) (R : V) : component G' R = component G R := by
  ext S
  rw [mem_component_iff, mem_component_iff, reach_addProductions_iff G G' ι hmult hnew,
    reach_addProductions_iff G G' ι hmult hnew]

/-! ### The count below a production -/

/-- The **count below a production**: the product of what its off-component
references export, with multiplicity. The empty product is `1`, so a
production referencing nothing outside its own component — one emitting only
terminals, or only rules of its own component — has count `1`. -/
noncomputable def below (R : V) (p : G.Production R) : ℝ :=
  ∏ S ∈ Finset.univ.filter (fun S => S ∉ component G R), pool S ^ G.mult R p S

/-- The count below a production is positive when the exports are. -/
lemma below_pos (hpool : ∀ S, 0 < pool S) (R : V) (p : G.Production R) :
    0 < below G pool R p :=
  Finset.prod_pos fun S _ => pow_pos (hpool S) _

/-! ### The cut skeleton -/

open Classical in
/-- The **cut skeleton**: `G`'s rules and productions with every off-component
reference deleted, and surcharge zero. Out-degrees, and therefore the
harmonic means taken over them, are `G`'s. -/
noncomputable def cutGraph : Skeleton V where
  Production := G.Production
  eFin := G.eFin
  nonempty := fun _ => inferInstance
  mult R p S := if S ∈ component G R then G.mult R p S else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- In-component multiplicities survive the cut. -/
lemma cutGraph_mult_of_mem {R S : V} (p : G.Production R) (h : S ∈ component G R) :
    (cutGraph G).mult R p S = G.mult R p S := if_pos h

/-- Off-component multiplicities are deleted by the cut. -/
lemma cutGraph_mult_of_not_mem {R S : V} (p : G.Production R) (h : S ∉ component G R) :
    (cutGraph G).mult R p S = 0 := if_neg h

/-- **A reference of the cut skeleton is a reference of the skeleton.** Cutting deletes
references and adds none. -/
theorem refs_cutGraph {R S : V} (h : Refs (cutGraph G) R S) : Refs G R S := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  by_cases hmem : S ∈ component G R
  · rwa [cutGraph_mult_of_mem G p hmem] at hp
  · exact absurd (cutGraph_mult_of_not_mem G p hmem) hp

/-- **Reaching in the cut skeleton is reaching in the skeleton.** -/
theorem reach_cutGraph {R S : V} (h : ReachByStep (cutGraph G) R S) : ReachByStep G R S :=
  Relation.TransGen.mono (fun _ _ h' => refs_cutGraph G h') R S h

/-- **A component of the cut skeleton lies inside the component of the skeleton.** -/
theorem component_cutGraph_subset (R : V) : component (cutGraph G) R ⊆ component G R := by
  intro S hS
  rcases (mem_component_iff (cutGraph G) R S).mp hS with rfl | ⟨h1, h2⟩
  · exact mem_component_self G S
  · exact (mem_component_iff G R S).mpr (Or.inr ⟨reach_cutGraph G h1, reach_cutGraph G h2⟩)

omit [DecidableEq V] in
/-- Productivity transfers along a map of productions that can only delete
references. -/
lemma isProductive_of_productionMap {H : Skeleton V}
    (f : ∀ R : V, G.Production R → H.Production R)
    (hmult : ∀ (R : V) (p : G.Production R) (S : V),
      H.mult R (f R p) S ≠ 0 → G.mult R p S ≠ 0)
    {R : V}
    (h : G.IsProductive R) : H.IsProductive R := by
  induction h with
  | step p _hp ih => exact .step (f _ p) fun S hS => ih S (hmult _ p S hS)

/-- **The cut skeleton is productive whenever `G` is**: cutting removes
references and adds none, so a witness of productivity in `G` is one in the
cut. -/
lemma cutGraph_productive (hG : G.Productive) : (cutGraph G).Productive :=
  fun R => isProductive_of_productionMap G (H := cutGraph G) (fun _ p => p)
    (fun R p S hS => by
      by_cases h : S ∈ component G R
      · rwa [cutGraph_mult_of_mem G p h] at hS
      · exact absurd (cutGraph_mult_of_not_mem G p h) hS)
    (hG R)

/-! ### What the cut keeps at a production -/

/-- **The cut skeleton keeps exactly the stay multiplicity.** The reference occurrences of a
production of the cut skeleton, counted with multiplicity, number the occurrences the original
production keeps inside its rule's component. -/
theorem sum_cutGraph_mult_eq_stayMult (G : Skeleton V) (R : V) (p : G.Production R) :
    ∑ S, (cutGraph G).mult R p S = stayMult G R p := by
  have hsplit : ∀ S, (cutGraph G).mult R p S = if S ∈ component G R then G.mult R p S else 0 :=
    fun S => by
      by_cases h : S ∈ component G R
      · rw [if_pos h, cutGraph_mult_of_mem G p h]
      · rw [if_neg h, cutGraph_mult_of_not_mem G p h]
  simp_rw [hsplit]
  rw [Finset.sum_ite_mem, Finset.univ_inter, stayMult]

/-- **A production of the cut skeleton branches exactly when its stay multiplicity is two or
more.** -/
theorem two_le_sum_cutGraph_mult_iff (G : Skeleton V) (R : V) (p : G.Production R) :
    2 ≤ ∑ S, (cutGraph G).mult R p S ↔ 2 ≤ stayMult G R p := by
  rw [sum_cutGraph_mult_eq_stayMult]

/-! ### A productive grammar leaves every component -/

/-- **No component of a productive grammar is closed under its own
productions.** Some rule of every component has a production referencing nothing
inside the component. Were there none, no rule of the component could be productive: every
production of every member returns to the component, so the productivity witness would descend
forever inside it. -/
theorem exists_isExit_of_productive (G : Skeleton V)
    (hG : G.Productive) (R : V) :
    ∃ S ∈ Condensation.component G R, ∃ p : G.Production S, Condensation.IsExit G S p := by
  by_contra hcon
  have hstay : ∀ S ∈ Condensation.component G R, ∀ p : G.Production S, Condensation.IsStay G S p
      := by
    intro S hS p
    by_contra hp
    exact hcon ⟨S, hS, p, hp⟩
  have key : ∀ S : V, G.IsProductive S → S ∉ Condensation.component G R := by
    intro S hprod
    induction hprod with
    | @step T p _h ih =>
        intro hT
        obtain ⟨U, hU, hne⟩ := hstay T hT p
        rw [Condensation.component_eq_of_mem G hT] at hU
        exact ih U hne hU
  exact key R (hG R) (Condensation.mem_component_self G R)

/-! ### Locality: two skeletons agreeing outside a set -/

omit [DecidableEq V] in
/-- Two skeletons whose productions, with their multiplicities, agree at every rule outside a set
`D` have the same references from those rules. -/
lemma refs_congr_outside (G G' : Skeleton V) {D : Finset V}
    (e : ∀ R : V, R ∉ D → (G'.Production R ≃ G.Production R))
    (hm : ∀ (R : V) (h : R ∉ D) (p : G'.Production R) (S : V), G'.mult R p S = G.mult R (e R h p) S)
    {R : V} (hR : R ∉ D) (S : V) : Refs G' R S ↔ Refs G R S := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨e R hR p, fun hz => hp (by rw [hm R hR p S, hz])⟩
  · rintro ⟨q, hq⟩
    refine ⟨(e R hR).symm q, fun hz => hq ?_⟩
    rw [← Equiv.apply_symm_apply (e R hR) q, ← hm R hR ((e R hR).symm q) S, hz]

end Condensation

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Productivity under added productions -/

/-- **Productivity survives added productions.** If the productions of every rule of `G` map
into those of `G'` preserving multiplicities, then every productive rule of `G` is productive in
`G'`. -/
theorem isProductive_of_addProductions (G G' : Skeleton V)
    (ι : ∀ R, G.Production R → G'.Production R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S)
    {R : V} (h : G.IsProductive R) :
    G'.IsProductive R :=
  Condensation.isProductive_of_productionMap G ι
    (fun R p S hS => hmult R p S ▸ hS) h

end Skeleton

open Condensation in
/-- A rule of the component of `T` reaches `T` along references. -/
theorem CensusShape.reflTransGen_of_mem_component {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {T S : V}
    (h : S ∈ PricedGrammars.Condensation.component G T) : Relation.ReflTransGen
    (PricedGrammars.Condensation.Refs G) S T := by
  rcases (mem_component_iff G T S).mp h with rfl | ⟨-, h2⟩
  · exact Relation.ReflTransGen.refl
  · exact h2.to_reflTransGen

open Condensation in
/-- A rule of the component of `T` is reached from `T` along references. -/
theorem CensusShape.reflTransGen_of_mem_comp' {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {T S : V}
    (h : S ∈ PricedGrammars.Condensation.component G T) : Relation.ReflTransGen
    (PricedGrammars.Condensation.Refs G) T S := by
  rcases (mem_component_iff G T S).mp h with rfl | ⟨h1, -⟩
  · exact Relation.ReflTransGen.refl
  · exact h1.to_reflTransGen

/-- **The count below a production is at least one** when every rule it references outside its
component exports at least one. -/
theorem Condensation.one_le_below {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {pool : V → ℝ} {R : V} {p : G.Production R}
    (h : ∀ S ∉ PricedGrammars.Condensation.component G R, G.mult R p S ≠ (0 : ℕ) → (1 : ℝ)
        ≤
      pool S) :
    (1 : ℝ) ≤ PricedGrammars.Condensation.below G pool R p := by
  rw [below]
  calc (1 : ℝ) = ∏ _S ∈ Finset.univ.filter (fun S => S ∉ component G R), (1 : ℝ) :=
        Finset.prod_const_one.symm
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun S hS => by
        by_cases hm : G.mult R p S = 0
        · rw [hm, pow_zero]
        · exact one_le_pow₀ (h S (Finset.mem_filter.mp hS).2 hm)

open PricedGrammars.Condensation in
/-- Two components that share a rule are equal: a rule of the component of `S` lying in the
component of `R` puts `S` in the component of `R`. -/
lemma Skeleton.mem_component_of_mem_component_of_mem_component {V : Type*} [Fintype V]
    [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R S T : V}
    (hT : T ∈ PricedGrammars.Condensation.component G S)
    (hTR : T ∈ PricedGrammars.Condensation.component G R) : S ∈
    PricedGrammars.Condensation.component G R := by
  have h : component G S = component G R := (component_eq_of_mem G hT).symm.trans
      (component_eq_of_mem G hTR)
  exact h ▸ mem_component_self G S

/-- A reference of a production of the cut skeleton lies in the component of the production's
rule. -/
theorem Condensation.mem_component_of_cutGraph_ref {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) {R : V} (p : G.Production R)
    (x : (S : V) × Fin ((PricedGrammars.Condensation.cutGraph G).mult R p S)) : x.fst ∈
    PricedGrammars.Condensation.component G R := by
  by_contra h
  exact (Fin.cast (cutGraph_mult_of_not_mem G p h) x.2).elim0

section

open PricedGrammars.Condensation
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The references of a production of the cut skeleton** are the references of the
production whose rule lies in the component of the production's rule. -/
noncomputable def Condensation.cutRefEquiv (G : Skeleton V) {R : V} (p : G.Production R) :
    (Σ S : V, Fin ((cutGraph G).mult R p S)) ≃
      {y : Σ S : V, Fin (G.mult R p S) // y.1 ∈ component G R} where
  toFun x := ⟨⟨x.1, Fin.cast (cutGraph_mult_of_mem G p (mem_component_of_cutGraph_ref G p x)) x.2⟩,
    mem_component_of_cutGraph_ref G p x⟩
  invFun y := ⟨y.1.1, Fin.cast (cutGraph_mult_of_mem G p y.2).symm y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two components that share a rule coincide: a rule off the component of `R₀` has its whole
component off it. -/
theorem DiversityEnclosure.not_mem_of_mem_component_of_not_mem {V : Type*} [Fintype V] [DecidableEq
    V]
    (G : PricedGrammars.Skeleton V) {R₀ R S : V}
    (hR : R ∉ PricedGrammars.Condensation.component G R₀)
    (hS : S ∈ PricedGrammars.Condensation.component G R) : S ∉
    PricedGrammars.Condensation.component G R₀ := by
  intro hS₀
  apply hR
  rw [← Condensation.component_eq_of_mem G hS₀, Condensation.component_eq_of_mem G hS]
  exact Condensation.mem_component_self G R

/-- Two rules have the same component exactly when the second lies in the component of the first. -/
theorem Condensation.component_eq_component_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R S : V) :
    PricedGrammars.Condensation.component G R
        = PricedGrammars.Condensation.component G S ↔
        S
    ∈ PricedGrammars.Condensation.component G R :=
  ⟨fun h => h ▸ mem_component_self G S, fun h => (component_eq_of_mem G h).symm⟩

/-- **The component of the only rule is the rule itself.** -/
theorem Condensation.component_eq_singleton_of_fin_one
    (G : PricedGrammars.Skeleton (Fin (1 : ℕ))) (R : Fin (1 : ℕ)) :
    PricedGrammars.Condensation.component G R = {R} := by
  ext S
  simp only [Finset.mem_singleton, Subsingleton.elim S R, mem_component_self]

/-- **A production of the only rule is a stay exactly when it references the rule.** -/
theorem Condensation.isStay_iff_of_fin_one (G : PricedGrammars.Skeleton (Fin (1 :
    ℕ)))
    (R : Fin (1 : ℕ)) (p : G.Production R) : PricedGrammars.Condensation.IsStay G R p ↔
        G.mult R p
    R ≠ (0 : ℕ) := by
  rw [IsStay, component_eq_singleton_of_fin_one]
  simp

/-- **The stay multiplicity of a production of the only rule is its multiplicity at the rule.** -/
theorem Condensation.stayMult_eq_of_fin_one
    (G : PricedGrammars.Skeleton (Fin (1 : ℕ))) (R : Fin (1 : ℕ)) (p : G.Production
        R) :
    PricedGrammars.Condensation.stayMult G R p = G.mult R p R := by
  rw [stayMult, component_eq_singleton_of_fin_one, Finset.sum_singleton]

end

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A production making no children is an exit**, whatever its rule's component
is: an exit is a production referencing nothing inside the component, and this one
references nothing at all. -/
theorem isExit_of_forall_mult_eq_zero (G : Skeleton V) {R : V}
    {p : G.Production R} (h : ∀ S : V, G.mult R p S = 0) : Condensation.IsExit G R p :=
  fun ⟨S, _, hne⟩ => hne (h S)

end Skeleton

end PricedGrammars
