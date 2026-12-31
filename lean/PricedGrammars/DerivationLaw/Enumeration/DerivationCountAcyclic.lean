/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Census.CriticalOrder
public import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
import PricedGrammars.DerivationLaw.Collision.ProgenyTail
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Nothing on a cycle below a rule makes its derivations finitely many

`DerivationCount.finite_derivation_of_isAcyclic` settles the finite side of the derivation
count for a *ranked* grammar — one carrying a rank that strictly decreases along every
reference of the whole grammar. That is stronger than what the local condition asks: a rule
all of whose reachable rules, itself included, lie in singleton components that do not reference
themselves, in a grammar that may be as cyclic as it likes elsewhere. This file settles the
finite side under exactly that local condition, and pairs it with the cyclic side into an
equivalence.

The bound is a crude one and that is the point: every production expands at most `maxOffspring G`
reference occurrences, and along the down-closure of an acyclic rule the closure size
strictly falls at every reference, so a derivation from a rule of closure size `h` is a tree of
height at most `h` and branching at most `maxOffspring G`, hence of at most `(maxOffspring G + 1) ^
h` nodes. A bound on the size of every derivation makes the derivation type finite.

Pairing that with the cyclic side gives the dichotomy: the derivations from a rule are
finitely many exactly when nothing below the rule lies on a cycle. The forward direction
needs absorption — a grammar whose only rule's only production references that rule is cyclic
below its rule and has no derivation at all, so its derivation type is empty and finite — and
the backward direction needs nothing.

## Main definitions

* `DerivationCount.maxOffspring` — the largest number of reference occurrences in one
  production of the grammar.

## Main results

* `DerivationCount.sum_mult_le_maxOffspring` — every production expands at most that many
  reference occurrences.
* `DerivationCount.nodeCount_le_pow_closureSize_of_acyclicBelow` — below an acyclic
  down-closure the size of a derivation is at most `maxOffspring G + 1` raised to the
  closure size.
* `DerivationCount.finite_derivation_of_acyclicBelow` — hence such a rule has finitely many
  derivations.
* `Condensation.reach_self_of_not_isAcyclicComponent` — a rule whose component is not acyclic lies
  on a cycle.
* `DerivationCount.infinite_derivation_of_not_acyclicBelow` — on an absorbing grammar, a rule with a
  non-acyclic component below it has infinitely many derivations.
* `DerivationCount.finite_derivation_iff_acyclicBelow` — the dichotomy, as an equivalence, on an
  absorbing grammar.
* `DerivationLaw.criticalOrder_eq_bot_of_acyclicBelow`,
  `DerivationLaw.criticalOrder_eq_bot_iff_acyclicBelow`,
  `DerivationLaw.zero_le_criticalOrder_iff_not_acyclicBelow` — at a subcritical law with no
  null derivation, the critical order `DerivationLaw.criticalOrder` of a rule is `⊥` exactly
  when nothing below it lies on a cycle, and at least zero otherwise.
* `DerivationLaw.criticalOrder_eq_bot_iff_acyclicBelow_of_pos`,
  `DerivationLaw.zero_le_criticalOrder_iff_not_acyclicBelow_of_pos` — the same at a strictly
  positive assignment, where no derivation is null for free.
* `Skeleton.infinite_setOf_measure_nodeCount_ne_zero` — for a productive grammar and a
  proper, strictly positive, subcritical law, a cyclic reach makes the set of sizes carrying
  mass infinite.
* `PressureWeightForm.frequently_nonempty_stratum_of_infinite`,
  `PoweredComponent.reach_self_of_mem_cycComponents`, `PoweredComponent.reach_of_mem_cycComponents`,
  `PoweredComponent.exists_stay_of_mem_cycComponents` — supporting facts: infinitely many
  derivations
  reach infinitely many size grades; the rules of a cyclic component lie on cycles, reach each
  other, and each carries a production staying in the component.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` over a finite rule type, read through its
  dependency graph. The local condition is that every rule of the down-closure
  (`Skeleton.downClosure`) is a `Condensation.IsAcyclicComponent`: a singleton component that
  does not reference itself. The rest of the grammar may be cyclic.
* **Absorption.** The infinite direction and the dichotomy assume `Skeleton.Absorbing`
  (every rule has a complete derivation); at a law, subcriticality supplies it.
* **Laws are given, not built.** The law-level results take an arbitrary offspring law `L` or
  the tree law of a strictly positive, row-normalized assignment; the critical-order
  equivalences ask the law to be subcritical and to give no derivation mass zero. Nothing here
  constructs or changes a law.

## Scope

The size bound `(maxOffspring G + 1) ^ h` is crude and not claimed sharp. No size gauge is shown
finite here, at any parameter or on any component, below a cycle-free closure or elsewhere. The
critical-order equivalences are proved only under the hypothesis that no derivation from the rule is
null. `Skeleton.infinite_setOf_measure_nodeCount_ne_zero` asks a productive grammar and a
proper, strictly positive, subcritical law, and concludes that infinitely many sizes carry mass,
not that every large size does.

## Implementation notes

The size bound is proved by structural recursion on the derivation, in the shape of
`DerivationLaw.nodeCount_le_sizeBound`, with the induction hypothesis quantified over
membership in the down-closure rather than over a rank. That quantification is what lets the
recursion step: a reference of a production of a rule in the down-closure is itself in the
down-closure, and at an acyclic component it lies outside the rule's own component, so its
closure size is strictly smaller.

`maxOffspring` sums multiplicities over the references of one production and takes the supremum
over the productions of the whole grammar, indexed by the sigma type of rules and their
productions. A grammar with no production at all has `maxOffspring G = 0`, and the statements below
are still true — the exponential base is `maxOffspring G + 1`, never `0`.

## Tags

skeleton, complete derivation, dependency graph, acyclic, condensation, height,
total progeny, finite, infinite, down closure, critical order
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A rule whose component is not acyclic lies on a cycle.** A component fails to be acyclic in
one of two ways: it holds a second rule, and then the two are mutually reachable and the rule
reaches itself the long way round; or the rule references itself outright. -/
theorem reach_self_of_not_isAcyclicComponent (G : Skeleton V) {T : V}
    (h : ¬ Condensation.IsAcyclicComponent G T) : ReachByStep G T T := by
  classical
  rw [IsAcyclicComponent, not_and_or, not_not] at h
  rcases h with hcomp | hrefs
  · have hsub : ({T} : Finset V) ⊆ component G T :=
      Finset.singleton_subset_iff.mpr (mem_component_self G T)
    obtain ⟨S, hS, hne⟩ : ∃ S ∈ component G T, S ∉ ({T} : Finset V) :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hcomp⟩)
    rw [Finset.mem_singleton] at hne
    rcases (mem_component_iff G T S).mp hS with rfl | ⟨hTS, hST⟩
    · exact absurd rfl hne
    · exact hTS.trans hST
  · exact Relation.TransGen.single hrefs

end Condensation

namespace DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The largest number of references in one production -/

/-- **The largest number of references in one production**: the largest number of reference
occurrences any single production
of the grammar expands, multiplicities counted. It is `0` on a grammar all of whose
productions are terminating. -/
def maxOffspring (G : Skeleton V) : ℕ :=
  Finset.univ.sup fun x : Σ R : V, G.Production R => ∑ S : V, G.mult x.1 x.2 S

omit [DecidableEq V] in
/-- Every production expands at most `maxOffspring G` reference occurrences. -/
theorem sum_mult_le_maxOffspring (G : Skeleton V) {R : V} (p : G.Production R) :
    ∑ S : V, G.mult R p S ≤ maxOffspring G :=
  Finset.le_sup (f := fun x : Σ R : V, G.Production R => ∑ S : V, G.mult x.1 x.2 S)
    (Finset.mem_univ (⟨R, p⟩ : Σ R : V, G.Production R))

/-! ### The size bound below an acyclic down-closure -/

/-- **Below an acyclic down-closure a derivation is boundedly small.** At an acyclic component
every reference of every production leaves the component, so the closure size strictly
falls at each reference; a derivation from a rule of closure size `h` is therefore a tree of height
at most `h` whose nodes each expand at most `maxOffspring G` occurrences, and such a tree has at
most `(maxOffspring G + 1) ^ h` expanding nodes. The hypothesis is carried over the whole
down-closure of `R`, which is what lets the recursion descend. -/
theorem nodeCount_le_pow_closureSize_of_acyclicBelow {R : V}
    (hacyc : ∀ T ∈ Skeleton.downClosure G {R}, Condensation.IsAcyclicComponent G T) :
    ∀ {T : V} (t : G.Derivation T), T ∈ Skeleton.downClosure G {R} →
      nodeCount t ≤ (maxOffspring G + 1) ^ Condensation.closureSize G T
  | T, .node p ch, hT => by
      obtain ⟨k, hk⟩ : ∃ k : ℕ, Condensation.closureSize G T = k + 1 :=
        ⟨Condensation.closureSize G T - 1, by
          have := Condensation.closureSize_pos G T
          omega⟩
      have hchild : ∀ (U : V) (i : Fin (G.mult T p U)),
          nodeCount (ch U i) ≤ (maxOffspring G + 1) ^ k := by
        intro U i
        have hne : G.mult T p U ≠ 0 := by
          have := i.pos
          omega
        have hU : U ∈ Skeleton.downClosure G {R} :=
          Skeleton.mem_downClosure_of_mult_ne_zero G {R} hT p hne
        have hlt : Condensation.closureSize G U < Condensation.closureSize G T :=
          Condensation.closureSize_lt_of_strictlyBelow G
            ⟨Relation.TransGen.single ⟨p, hne⟩,
              Skeleton.not_mem_component_of_mult_ne_zero_of_isAcyclicComponent G (hacyc T hT) hne⟩
        calc nodeCount (ch U i)
            ≤ (maxOffspring G + 1) ^ Condensation.closureSize G U :=
              nodeCount_le_pow_closureSize_of_acyclicBelow hacyc (ch U i) hU
          _ ≤ (maxOffspring G + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hsum : ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2)
          ≤ maxOffspring G * (maxOffspring G + 1) ^ k := by
        calc ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2)
            = ∑ U : V, ∑ i : Fin (G.mult T p U), nodeCount (ch U i) := by
              rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
          _ ≤ ∑ U : V, G.mult T p U * (maxOffspring G + 1) ^ k :=
              Finset.sum_le_sum fun U _ => by
                calc ∑ i : Fin (G.mult T p U), nodeCount (ch U i)
                    ≤ ∑ _i : Fin (G.mult T p U), (maxOffspring G + 1) ^ k :=
                      Finset.sum_le_sum fun i _ => hchild U i
                  _ = G.mult T p U * (maxOffspring G + 1) ^ k := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = (∑ U : V, G.mult T p U) * (maxOffspring G + 1) ^ k := by rw [← Finset.sum_mul]
          _ ≤ maxOffspring G * (maxOffspring G + 1) ^ k :=
              Nat.mul_le_mul_right _ (sum_mult_le_maxOffspring G p)
      have hone : 1 ≤ (maxOffspring G + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      rw [nodeCount_node, hk, pow_succ]
      calc 1 + ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2)
          ≤ 1 + maxOffspring G * (maxOffspring G + 1) ^ k := Nat.add_le_add_left hsum 1
        _ ≤ (maxOffspring G + 1) ^ k + maxOffspring G * (maxOffspring G + 1) ^ k :=
            Nat.add_le_add_right hone _
        _ = (maxOffspring G + 1) ^ k * (maxOffspring G + 1) := by ring

/-! ### The acyclic half -/

/-- **Nothing on a cycle below a rule makes its derivations finitely many.** The size bound at
the rule's own closure size confines the derivation type to one sublevel set of the size. No
absorption, no law, no positivity: this half is structural. -/
theorem finite_derivation_of_acyclicBelow {R : V}
    (hacyc : ∀ T ∈ Skeleton.downClosure G {R}, Condensation.IsAcyclicComponent G T) :
    Finite (G.Derivation R) :=
  Skeleton.finite_derivation_of_forall_nodeCount_le G
    ((maxOffspring G + 1) ^ Condensation.closureSize G R)
    fun t => nodeCount_le_pow_closureSize_of_acyclicBelow hacyc t
      (Skeleton.self_mem_downClosure_singleton G R)

/-! ### The converse -/

/-- **A rule with a non-acyclic component below it has infinitely many derivations.** The offending
rule lies on a cycle, and it is the rule itself or a rule the rule reaches, so the cyclic bridge
applies. Here every rule has a complete derivation. -/
theorem infinite_derivation_of_not_acyclicBelow (hG : G.Absorbing) {R : V}
    (h : ¬ ∀ T ∈ Skeleton.downClosure G {R}, Condensation.IsAcyclicComponent G T) :
    Infinite (G.Derivation R) := by
  push Not at h
  obtain ⟨T, hT, hTacyc⟩ := h
  have hTT : Condensation.ReachByStep G T T :=
    Condensation.reach_self_of_not_isAcyclicComponent G hTacyc
  rcases (Skeleton.mem_downClosure_singleton_iff G R T).mp hT with rfl | hRT
  · exact infinite_derivation_of_cyclic hG ⟨T, hTT, hTT⟩
  · exact infinite_derivation_of_cyclic hG ⟨T, hRT, hTT⟩

/-! ### The dichotomy -/

/-- **The derivations from a rule are finitely many exactly when nothing below the rule lies
on a cycle.** Absorption is used in the forward direction only — the backward direction is
structural — and there it cannot be dropped: the one-rule grammar whose only production
references its own rule is cyclic below its rule and has no complete derivation at all, so
its derivation type is empty, hence finite. -/
theorem finite_derivation_iff_acyclicBelow (hG : G.Absorbing) (R : V) :
    Finite (G.Derivation R) ↔
      ∀ T ∈ Skeleton.downClosure G {R}, Condensation.IsAcyclicComponent G T := by
  constructor
  · intro hfin
    by_contra h
    exact (not_finite_iff_infinite.mpr
      (infinite_derivation_of_not_acyclicBelow hG h)) hfin
  · exact finite_derivation_of_acyclicBelow

/-! ### Witnesses

The one-rule grammar with a single childless production has an acyclic component, so the finite half
is not vacuous; the chain skeleton's single rule references itself, so the infinite half is not
vacuous either. -/

example : Finite (DerivationLaw.unitAcyclic.Derivation 0) :=
  finite_derivation_of_acyclicBelow fun _ _ =>
    ⟨Finset.eq_singleton_iff_unique_mem.2
      ⟨Condensation.mem_component_self _ _, fun _ _ => Subsingleton.elim _ _⟩, fun ⟨_, h⟩ => h rfl⟩

end DerivationCount

namespace DerivationLaw

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The critical order at a law -/

/-- **Nothing on a cycle below a rule puts the rule's critical order at `⊥`.** The derivations are
finitely many, and with no null derivation among them every exponent is admissible. -/
theorem criticalOrder_eq_bot_of_acyclicBelow (L : ProperLaw G)
    {R : V} (hpos : ∀ w : G.Derivation R, derivMass L w ≠ 0)
    (hacyc : ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T) :
    criticalOrder L R = ⊥ :=
  have : Finite (G.Derivation R) :=
    DerivationCount.finite_derivation_of_acyclicBelow hacyc
  criticalOrder_eq_bot_of_finite L hpos

/-- **The critical order is `⊥` exactly when nothing below the rule lies on a cycle.** Absorption is
not a hypothesis here: subcriticality supplies it. Here the law is subcritical and no derivation
from the rule has mass zero. -/
theorem criticalOrder_eq_bot_iff_acyclicBelow (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (hpos : ∀ w : G.Derivation R, derivMass L w ≠ 0) :
    criticalOrder L R = ⊥ ↔ ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T := by
  constructor
  · intro hbot
    by_contra h
    have : Infinite (G.Derivation R) :=
      DerivationCount.infinite_derivation_of_not_acyclicBelow
        (absorbing_of_isSubcritical L hsub) h
    have h0 : (0 : EReal) ≤ criticalOrder L R := zero_le_criticalOrder_of_infinite L
    rw [hbot] at h0
    exact absurd h0 (not_le.mpr EReal.bot_lt_zero)
  · exact criticalOrder_eq_bot_of_acyclicBelow L hpos

/-- **The critical order is at least zero exactly when something below the rule lies on a cycle.**
This is the previous equivalence read at the other end. Here `L` is subcritical and every derivation
from `R` has nonzero mass. -/
theorem zero_le_criticalOrder_iff_not_acyclicBelow (L : ProperLaw G) (hsub : IsSubcritical L)
    {R : V} (hpos : ∀ w : G.Derivation R, derivMass L w ≠ 0) :
    (0 : EReal) ≤ criticalOrder L R ↔ ¬ ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T
        := by
  constructor
  · intro h0 hacyc
    rw [criticalOrder_eq_bot_of_acyclicBelow L hpos hacyc] at h0
    exact absurd h0 (not_le.mpr EReal.bot_lt_zero)
  · intro h
    have : Infinite (G.Derivation R) :=
      DerivationCount.infinite_derivation_of_not_acyclicBelow
        (absorbing_of_isSubcritical L hsub) h
    exact zero_le_criticalOrder_of_infinite L

/-- **The same equivalence at a strictly positive assignment**, where no derivation is null for
free. Here `Q` is subcritical and every row of `Q` sums to one. -/
theorem criticalOrder_eq_bot_iff_acyclicBelow_of_pos (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (R : V) :
    criticalOrder (ResidualLedger.lawOf G Q) R = ⊥ ↔
      ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T :=
  criticalOrder_eq_bot_iff_acyclicBelow _ hsub (forall_weight_ne_zero_of_pos G Q hQpos hQnorm)

/-- **The other end at a strictly positive assignment.** Here `Q` is subcritical and every row of
`Q` sums to one. -/
theorem zero_le_criticalOrder_iff_not_acyclicBelow_of_pos (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) (R : V) :
    (0 : EReal) ≤ criticalOrder (ResidualLedger.lawOf G Q) R ↔
      ¬ ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T :=
  zero_le_criticalOrder_iff_not_acyclicBelow _ hsub
    (forall_weight_ne_zero_of_pos G Q hQpos hQnorm)

end DerivationLaw

namespace PressureWeightForm

open Filter
open GradedCensusStratum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Unbounded derivations and the grades they reach -/

/-- **Infinitely many derivations make infinitely many grades achievable.** Every grade holds
only finitely many derivations, so a bound on the grades that are achievable would bound the
size of every derivation and make the derivation type finite. -/
theorem frequently_nonempty_stratum_of_infinite {R : V} (h : Infinite (G.Derivation R)) :
    ∃ᶠ n in atTop, Nonempty (Stratum G n R) := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra hcon
  push Not at hcon
  refine (not_finite_iff_infinite.2 h)
    (Skeleton.finite_derivation_of_forall_nodeCount_le G N fun t => ?_)
  by_contra hlt
  exact (hcon (nodeCount t) (le_of_not_ge hlt)).false (⟨t, rfl⟩ : Stratum G (nodeCount t) R)

end PressureWeightForm

open Matrix in
open Condensation Skeleton in
/-- **Every rule of a cyclic component lies on a cycle.** -/
theorem PoweredComponent.reach_self_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {i : V} (hi : i ∈ C) :
    PricedGrammars.Condensation.ReachByStep G i i := by
  obtain ⟨R, hR, rfl⟩ := (Condensation.mem_cycComponents G C).1 hC
  have hRR : Condensation.ReachByStep G R R :=
      Condensation.reach_self_of_not_isAcyclicComponent G hR
  rcases (Condensation.mem_component_iff G R i).1 hi with rfl | ⟨hRi, hiR⟩
  · exact hRR
  · exact hiR.trans hRi

open Matrix in
open Condensation Skeleton in
/-- **Two rules of a cyclic component reach each other.** -/
theorem PoweredComponent.reach_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {i j : V} (hi : i ∈ C) (hj : j ∈
        C) :
    PricedGrammars.Condensation.ReachByStep G i j := by
  obtain ⟨R, -, rfl⟩ := (Condensation.mem_cycComponents G C).1 hC
  by_cases hij : i = j
  · subst hij
    exact reach_self_of_mem_cycComponents hC hi
  · exact Condensation.reach_of_mem_component_of_ne G hi hj hij

open Matrix in
open Condensation Skeleton in
/-- **Every rule of a cyclic component carries a production that references the component.** The
rule lies on a cycle, and the first step of that cycle stays inside the component. -/
theorem PoweredComponent.exists_stay_of_mem_cycComponents {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {i : V} (hi : i ∈ C) : ∃ p, ∃ j
        ∈ C,
    G.mult i p j ≠ (0 : ℕ) := by
  have hii : Condensation.ReachByStep G i i := reach_self_of_mem_cycComponents hC hi
  obtain ⟨j, ⟨p, hp⟩, hji⟩ := Relation.TransGen.head'_iff.1 hii
  refine ⟨p, j, ?_, hp⟩
  have hcomp : Condensation.component G i = C := by
    obtain ⟨R, -, rfl⟩ := (Condensation.mem_cycComponents G C).1 hC
    exact Condensation.component_eq_of_mem G hi
  rw [← hcomp, Condensation.mem_component_iff]
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hji with rfl | hji'
  · exact Or.inl rfl
  · exact Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, hji'⟩

open MeasureTheory Filter Topology in
open scoped NNReal in
/-- **A cyclic reach makes the sizes carrying base mass unbounded**: when a cyclic component is
reachable from the start of a productive grammar, a proper, strictly positive, subcritical law
gives positive mass to derivations of infinitely many sizes. -/
theorem Skeleton.infinite_setOf_measure_nodeCount_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (hG : G.Productive) {s : V}
    (hcyc : ¬PricedGrammars.Condensation.IsAcyclicBelow G s) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) : {n |
    (G.derivationMeasure P hPp s : Set (G.Derivation s) → ENNReal)
    (PricedGrammars.DerivationLaw.nodeCount ⁻¹' {n}) ≠ (0 : ENNReal)}.Infinite := by
  rw [Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent] at hcyc
  push Not at hcyc
  obtain ⟨T, hT, hTacyc⟩ := hcyc
  have hTT := Condensation.reach_self_of_not_isAcyclicComponent G hTacyc
  have hreach : ∃ T : V, Condensation.ReachByStep G s T ∧ Condensation.ReachByStep G T T := by
    rcases (Skeleton.mem_downClosure_singleton_iff G s T).1 hT with rfl | hsT
    · exact ⟨T, hTT, hTT⟩
    · exact ⟨T, hsT, hTT⟩
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨t, ht⟩ :=
    DerivationCount.exists_nodeCount_gt_of_cyclic ((G.absorbing_iff_productive).2 hG) hreach n
  refine ⟨DerivationLaw.nodeCount t, fun h0 => ?_, ht⟩
  have hsub : ({t} : Set (G.Derivation s)) ⊆
      DerivationLaw.nodeCount ⁻¹' {DerivationLaw.nodeCount t} :=
    Set.singleton_subset_iff.2 (Set.mem_preimage.2 (Set.mem_singleton _))
  exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub t (measure_mono_null hsub h0)

end PricedGrammars
