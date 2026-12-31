/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Acyclic
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Entropy.CountableResidual
public import PricedGrammars.DerivationLaw.Entropy.MostProbableDerivation
public import PricedGrammars.Skeleton.ReferenceComponents
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Collision.DiversityLadder
import PricedGrammars.Skeleton.NodeCountFiberFinite

/-!
# How many complete derivations a rule has: a bounded node count makes them finite, a reachable
  cycle makes their size unbounded

At a subcritical law, the critical order of a rule (`DerivationLaw.criticalOrder`) is `⊥` when
the rule has finitely many derivations, none of them null
(`DerivationLaw.criticalOrder_eq_bot_of_finite`), and at least zero when it has infinitely many
(`DerivationLaw.zero_le_criticalOrder_of_infinite`); those results take the cardinality of the
derivation type as a hypothesis. This module relates that cardinality to the shape of the
grammar, through the size of a derivation in both directions.

* **Finite.** When every complete derivation from a rule has at most `N` nodes, there are only
  finitely many: the whole derivation type is one node-count sublevel set, and those are finite
  for every skeleton. A ranked grammar — one carrying a rank that strictly decreases along
  every reference — has a recursive bound on the size of a derivation, hence finitely many.
* **Infinite.** A derivation type with derivations of unbounded size cannot be finite, because a
  finite type has a largest derivation. On a grammar where every rule has a complete derivation, a
  rule that reaches a cycle in the dependency graph has, for every bound, a complete derivation
  larger than the bound, hence infinitely many derivations. The construction is a graft: a
  production of a rule that references a second rule can carry a given derivation of that second
  rule at one of its references, the remaining ones being filled from absorption, which supplies a
  derivation of every rule. The grafted derivation contains the given one as a subtree together with
  the grafted node itself, so its size is strictly larger. Following a reachability path grafts once
  per reference, and following a cycle from a rule back to itself grafts a bounded number of times,
  so iterating the cycle passes every bound.
* **The entropy gap.** The same infinitude, with total mass one and no null derivation, separates
  the min-entropy from the entropy strictly. The entropy of a law is at least the logarithm of the
  reciprocal of its largest atom, with equality only when every atom carries that largest mass;
  infinitely many atoms of one mass exhaust any total, so with total mass one some atom is strictly
  lighter than the heaviest.

Absorption is what the grafting needs and it is not a formality: a grammar whose only production
of its only rule references that rule has no complete derivation at all, and every statement on
the infinite side is empty for it. A subcritical offspring law supplies absorption
(`DerivationLaw.absorbing_of_isSubcritical`).

## Main definitions

* `DerivationCount.graft` — a production, carrying a given derivation of a rule it references at
  the first reference to that rule and a filling derivation at every other reference. Its size is
  bounded below by the grafted derivation's exactly when the production does reference that
  rule.

## Main results

### Finitely many derivations

* `Skeleton.finite_derivation_of_forall_nodeCount_le` — a uniform bound on the node count
  of the complete derivations from `s` makes their type finite.
* `DerivationCount.finite_derivation_of_isAcyclic` — a ranked grammar has finitely many
  complete derivations from every rule.
* `Skeleton.productive_of_isAcyclic` — a ranked skeleton is
  productive.

### Infinitely many derivations

* `DerivationCount.exists_nodeCount_le_of_finite` — finitely many derivations means a largest
  one.
* `DerivationCount.infinite_derivation_of_unbounded_nodeCount` — derivations of unbounded
  size make the type infinite.
* `DerivationCount.nodeCount_lt_nodeCount_graft` — the graft is strictly larger than the
  derivation grafted into it.
* `DerivationCount.nodeCount_graft_le` — the graft's quantitative side: it grows the derivation
  by a bounded pad, the application node and the filling derivations.
* `DerivationCount.exists_nodeCount_lt_of_reach` — on an absorbing grammar, along a reachability
  path, every derivation of the reached rule is beaten by a derivation of the reaching rule.
* `DerivationCount.exists_nodeCount_gt_of_reach_self` — on an absorbing grammar, a rule that
  reaches itself has derivations of unbounded size.
* `DerivationCount.exists_nodeCount_gt_of_cyclic`,
  `DerivationCount.infinite_derivation_of_cyclic` — on an absorbing grammar, a rule reaching a
  cycle has derivations of unbounded size, hence infinitely many of them.
* `DerivationLaw.absorbing_of_isSubcritical` — a subcritical offspring law makes the grammar
  absorbing.
* `CensusShape.exists_ne_derivation` — an absorbing grammar has two distinct derivations at
  a rule on a cycle.

### The entropy gap

* `DerivationLaw.ofReal_neg_log_maxMass_lt_treeEntropy_of_infinite` — with infinitely many
  derivations, all of positive mass, and total mass one, the min-entropy is strictly below the
  entropy.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` over a finite rule type, read through its
  dependency graph; its derivations from a rule are the complete derivation trees
  `Skeleton.Derivation`, sized by `DerivationLaw.nodeCount`, the number of expanded
  nodes. "Reaches a cycle" is `Condensation.ReachByStep` from the rule to a rule that reaches
  itself.
* **No law on the structural side.** The cardinality results involve no law, charge or share
  vector: every statement is about the derivation type of the skeleton.
* **Ranked means globally ranked.** The ranked result assumes `Skeleton.IsAcyclic`, a rank
  strictly decreasing along every reference of the whole grammar (see the implementation notes).
* **Absorption.** The infinite-side structural results assume `Skeleton.Absorbing`; at a
  subcritical law it holds by `DerivationLaw.absorbing_of_isSubcritical`.
* **The entropy gap assumes infinitude directly**, together with total mass one and no null
  derivation, and no subcriticality.
* **Laws are given, not built.** The law-level results take an arbitrary offspring law. Nothing
  here constructs or changes a law.

## Scope

* The ranked result needs the whole grammar ranked; a grammar acyclic below one rule and cyclic
  elsewhere is handled in `PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic`
  (`DerivationCount.finite_derivation_of_acyclicBelow`), not here.
  `Skeleton.productive_of_isAcyclic` needs a rank.
* Infinitude and unbounded size only: no growth rate for the number of derivations of a given
  size, and no rate for their mass. Without absorption every statement on the infinite side is
  empty, as the one-rule self-referencing grammar shows.
* The strict entropy gap needs infinitely many derivations, all of positive mass, and total mass
  one; no diversity form of it, no statement on the mass or the critical order at a cycle, and no
  witness inhabiting its hypotheses is given here.
* No truncated statistic, entropy chain rule or witness grammar is defined or studied here.

## Implementation notes

`Skeleton.IsAcyclic` is the existence of a rank function that strictly decreases along every
reference of the whole grammar. The weaker local condition — every rule *below* a given one lies in
a singleton strongly connected component that does not reference itself — is not used here.

The reference carrying the grafted derivation is picked by a decidable test on the referenced rule
and the position; the graft's size bound is a single-summand bound.

The strict gap is proved on the extended nonnegative reals, where the entropy is a total sum and
no summability side condition arises.

## Tags

skeleton, complete derivation, acyclic, rank, total progeny, finite, infinite, node-count
stratum, dependency graph, cycle, reachability, entropy, min-entropy
-/

@[expose] public section
section NodeCountBound

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V]

/-- **A bound on the node count makes the derivation type finite**: the whole
type is then one node-count sublevel set. -/
theorem finite_derivation_of_forall_nodeCount_le (G : Skeleton V) (N : ℕ)
    {s : V} (hbdd : ∀ t : G.Derivation s, nodeCount t ≤ N) :
    Finite (G.Derivation s) := by
  have hfin : Finite {t : G.Derivation s // nodeCount t ≤ N} :=
    finite_derivation_of_nodeCount_le G N s
  exact Finite.of_surjective
    (fun t : {t : G.Derivation s // nodeCount t ≤ N} => t.1)
    fun t => ⟨⟨t, hbdd t⟩, rfl⟩

end Skeleton

end PricedGrammars

end NodeCountBound

section RankedFinite

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A ranked grammar has finitely many complete derivations from every rule.** The rank
bounds the size of a derivation recursively, and a bound on the size confines the derivation
type to one sublevel set of the size, which is finite. -/
theorem finite_derivation_of_isAcyclic (G : Skeleton V) (hG : G.IsAcyclic) (R : V) :
    Finite (G.Derivation R) := by
  obtain ⟨rank, hrank⟩ := hG
  exact Skeleton.finite_derivation_of_forall_nodeCount_le G
    (G.sizeBound hrank R) (fun t => nodeCount_le_sizeBound hrank t)

omit [DecidableEq V] in
/-- **Finitely many derivations means a largest one.** The sizes are then a finite set of
natural numbers. -/
theorem exists_nodeCount_le_of_finite (G : Skeleton V) {R : V}
    [Finite (G.Derivation R)] : ∃ N : ℕ, ∀ t : G.Derivation R, nodeCount t ≤ N := by
  have hfin : (Set.range (fun t : G.Derivation R => nodeCount t)).Finite :=
    Set.finite_range _
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨N, fun t => hN ⟨t, rfl⟩⟩

omit [DecidableEq V] in
/-- **Derivations of unbounded size make the derivation type infinite.** -/
theorem infinite_derivation_of_unbounded_nodeCount (G : Skeleton V) {R : V}
    (h : ∀ N : ℕ, ∃ t : G.Derivation R, N < nodeCount t) : Infinite (G.Derivation R) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  obtain ⟨N, hN⟩ := exists_nodeCount_le_of_finite G (R := R)
  obtain ⟨t, ht⟩ := h N
  exact absurd (hN t) (not_le.2 ht)

end DerivationCount

/-- **An acyclic skeleton is productive.** -/
theorem Skeleton.productive_of_isAcyclic {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (hG : G.IsAcyclic) :
    G.Productive := by
  obtain ⟨rank, hrank⟩ := hG
  suffices h : ∀ k, ∀ R, rank R = k → G.IsProductive R from fun R => h _ R rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R hR
    exact .step (Classical.arbitrary _) fun S hS => ih _ (hR ▸ hrank _ hS) S rfl

end PricedGrammars

end RankedFinite

section CyclicInfinite

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationCount

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The graft -/

/-- **The graft.** Apply the production `p` of `T`, put the derivation `w` of the rule `S` at the
first reference to `S` and fill every other reference from `fill`. When `p` does not reference `S`
there is no such reference and the graft is the production filled throughout; the count below is
stated exactly where that reference exists. -/
def graft {T S : V} (p : G.Production T) (w : G.Derivation S)
    (fill : ∀ U : V, G.Derivation U) : G.Derivation T :=
  .node p fun U i => if h : U = S ∧ i.val = 0 then cast (by rw [h.1]) w else fill U

/-- **The graft is strictly larger than what is grafted into it**, at a production that references
the grafted rule. The grafted derivation sits at one reference of the applied production, and the
application node itself adds one more. -/
theorem nodeCount_lt_nodeCount_graft {T S : V} (p : G.Production T) (hS : G.mult T p S ≠ 0)
    (w : G.Derivation S) (fill : ∀ U : V, G.Derivation U) :
    nodeCount w < nodeCount (graft p w fill) := by
  classical
  have href : (0 : ℕ) < G.mult T p S := Nat.pos_of_ne_zero hS
  set ch : ∀ U : V, Fin (G.mult T p U) → G.Derivation U := fun U i =>
    if h : U = S ∧ i.val = 0 then cast (by rw [h.1]) w else fill U with hch
  have hnode : nodeCount (graft p w fill)
      = 1 + ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2) := nodeCount_node p ch
  have hterm : nodeCount (ch S ⟨0, href⟩) = nodeCount w := by
    rw [hch]
    simp
  have hmem : (⟨S, ⟨0, href⟩⟩ : Σ U : V, Fin (G.mult T p U)) ∈
      (Finset.univ : Finset (Σ U : V, Fin (G.mult T p U))) := Finset.mem_univ _
  have hsum : nodeCount (ch S ⟨0, href⟩)
      ≤ ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2) :=
    Finset.single_le_sum (f := fun c : Σ U : V, Fin (G.mult T p U) => nodeCount (ch c.1 c.2))
      (fun c _ => Nat.zero_le _) hmem
  omega

/-- **The graft pays a bounded pad**, at a production that references the grafted rule. The grafted
derivation gains the application node and the filling derivations hung at the production's remaining
references, and nothing else. -/
theorem nodeCount_graft_le {T S : V} (p : G.Production T) (hS : G.mult T p S ≠ 0)
    (w : G.Derivation S) (fill : ∀ U : V, G.Derivation U) :
    nodeCount (graft p w fill)
      ≤ nodeCount w + (1 + ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (fill c.1)) := by
  classical
  have href : (0 : ℕ) < G.mult T p S := Nat.pos_of_ne_zero hS
  set ch : ∀ U : V, Fin (G.mult T p U) → G.Derivation U := fun U i =>
    if h : U = S ∧ i.val = 0 then cast (by rw [h.1]) w else fill U with hch
  set j : Σ U : V, Fin (G.mult T p U) := ⟨S, ⟨0, href⟩⟩ with hj
  have hjval : nodeCount (ch j.1 j.2) = nodeCount w := by
    rw [hch, hj]
    simp
  have hother : ∀ c ∈ Finset.univ.erase j, nodeCount (ch c.1 c.2) = nodeCount (fill c.1) := by
    rintro ⟨U, i⟩ hc
    have hcj : (⟨U, i⟩ : Σ U : V, Fin (G.mult T p U)) ≠ j := Finset.ne_of_mem_erase hc
    have hneg : ¬(U = S ∧ i.val = 0) := by
      rintro ⟨rfl, hi⟩
      exact hcj (by simp [hj, Fin.ext_iff, hi])
    simp [hch, hneg]
  have hnode : nodeCount (graft p w fill)
      = 1 + ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2) := nodeCount_node p ch
  have hsum : ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (ch c.1 c.2)
      ≤ nodeCount w + ∑ c : Σ U : V, Fin (G.mult T p U), nodeCount (fill c.1) := by
    rw [← Finset.add_sum_erase _ (fun c : Σ U : V, Fin (G.mult T p U) => nodeCount (ch c.1 c.2))
      (Finset.mem_univ j), hjval, Finset.sum_congr rfl hother]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)) _
  omega

/-! ### Along a reference, along a path, round a cycle -/

omit [DecidableEq V] in
/-- **One reference.** If `T` references `S` then every derivation of `S` is beaten in size by a
derivation of `T`: apply the referencing production and graft. Here every rule has a complete
derivation. -/
theorem exists_nodeCount_lt_of_refs (hG : G.Absorbing) {T S : V} (h : Condensation.Refs G T S)
    (w : G.Derivation S) : ∃ w' : G.Derivation T, nodeCount w < nodeCount w' := by
  classical
  obtain ⟨p, hp⟩ := h
  exact ⟨graft p w (fun U => (hG U).some), nodeCount_lt_nodeCount_graft p hp w _⟩

omit [DecidableEq V] in
/-- **A reachability path.** Grafting once per reference along the path turns a derivation of the
reached rule into a strictly larger derivation of the reaching rule. Here every rule has a complete
derivation. -/
theorem exists_nodeCount_lt_of_reach (hG : G.Absorbing) {T S : V}
    (h : Condensation.ReachByStep G T S)
    (w : G.Derivation S) : ∃ w' : G.Derivation T, nodeCount w < nodeCount w' := by
  induction h with
  | single hb => exact exists_nodeCount_lt_of_refs hG hb w
  | tail _ hbc ih =>
      obtain ⟨w₁, hw₁⟩ := exists_nodeCount_lt_of_refs hG hbc w
      obtain ⟨w', hw'⟩ := ih w₁
      exact ⟨w', hw₁.trans hw'⟩

omit [DecidableEq V] in
/-- **Round the cycle.** A rule that reaches itself has derivations past every bound: start from any
derivation of the rule and go round once more for each unit of the bound. Here every rule has a
complete derivation. -/
theorem exists_nodeCount_gt_of_reach_self (hG : G.Absorbing) {T : V}
    (h : Condensation.ReachByStep G T T) (N : ℕ) : ∃ w : G.Derivation T, N < nodeCount w := by
  induction N with
  | zero =>
      obtain ⟨w₀⟩ := hG T
      obtain ⟨w, hw⟩ := exists_nodeCount_lt_of_reach hG h w₀
      exact ⟨w, Nat.lt_of_le_of_lt (Nat.zero_le _) hw⟩
  | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', hw'⟩ := exists_nodeCount_lt_of_reach hG h w
      exact ⟨w', by omega⟩

/-! ### The bridge -/

omit [DecidableEq V] in
/-- **A rule that reaches a cycle has derivations of unbounded size.** A rule lying on a cycle
itself is the case `T = R`. Here every rule has a complete derivation. -/
theorem exists_nodeCount_gt_of_cyclic (hG : G.Absorbing) {R : V}
    (hcyc : ∃ T : V, Condensation.ReachByStep G R T ∧ Condensation.ReachByStep G T T) (N : ℕ) :
    ∃ t : G.Derivation R, N < nodeCount t := by
  obtain ⟨T, hRT, hTT⟩ := hcyc
  obtain ⟨w, hw⟩ := exists_nodeCount_gt_of_reach_self hG hTT N
  obtain ⟨t, ht⟩ := exists_nodeCount_lt_of_reach hG hRT w
  exact ⟨t, hw.trans ht⟩

omit [DecidableEq V] in
/-- **A rule that reaches a cycle has infinitely many derivations.** Unbounded size makes the
derivation type infinite. Here every rule has a complete derivation. -/
theorem infinite_derivation_of_cyclic (hG : G.Absorbing) {R : V}
    (hcyc : ∃ T : V, Condensation.ReachByStep G R T ∧ Condensation.ReachByStep G T T) :
    Infinite (G.Derivation R) :=
  infinite_derivation_of_unbounded_nodeCount G (exists_nodeCount_gt_of_cyclic hG hcyc)

end DerivationCount

namespace DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Absorption from a subcritical law -/

/-- **A subcritical law makes its grammar absorbing.** Total mass one leaves no rule without a
derivation to carry it. -/
theorem absorbing_of_isSubcritical (L : ProperLaw G) (hsub : IsSubcritical L) :
    G.Absorbing := fun R => nonempty_derivation_of_isSubcritical L hsub R

/-! ### The min-entropy is strictly below the entropy -/

omit [DecidableEq V] in
/-- **The min-entropy is strictly below the entropy when the derivations are infinitely many.**
Every derivation weighs at most the heaviest one, so its own exponent is at least the heaviest
one's; were they all equal to the heaviest, infinitely many of one positive mass would exhaust the
total, so one derivation is strictly lighter and contributes strictly more than the comparison. The
comparison family totals the heaviest derivation's exponent exactly, because the law has mass one.
Here the derivations from the rule have total mass one and none has mass zero. -/
theorem ofReal_neg_log_maxMass_lt_treeEntropy_of_infinite (L : ProperLaw G) {R : V}
    [Infinite (G.Derivation R)] (hmass : mass L R = 1)
    (hpos : ∀ t : G.Derivation R, derivMass L t ≠ 0) :
    ENNReal.ofReal (-Real.log (MostProbableDerivation.maxMass L R).toReal)
      < CountableResidual.treeEntropy G (fun t : G.Derivation R => derivMass L t) := by
  classical
  have hmass' : ∑' t : G.Derivation R, derivMass L t = 1 := by
    simpa [DerivationLaw.mass] using hmass
  set m := MostProbableDerivation.maxMass L R with hm
  have hm1 : m ≤ 1 := MostProbableDerivation.maxMass_le_one L R
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm1
  obtain ⟨t1⟩ : Nonempty (G.Derivation R) := inferInstance
  have hm0 : m ≠ 0 := by
    intro h
    have hle : derivMass L t1 ≤ 0 := h ▸ MostProbableDerivation.weight_le_maxMass L t1
    exact hpos t1 (le_antisymm hle (by simp))
  have hex : ∃ t : G.Derivation R, derivMass L t < m := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have heq : ∀ t : G.Derivation R, derivMass L t = m :=
      fun t => le_antisymm (MostProbableDerivation.weight_le_maxMass L t) (hcon t)
    have htop : ∑' t : G.Derivation R, derivMass L t = ⊤ := by
      rw [tsum_congr heq]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hm0
    rw [hmass'] at htop
    exact ENNReal.one_ne_top htop
  obtain ⟨t0, ht0⟩ := hex
  have hmrpos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmtop
  have hmr1 : m.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hm1
    simpa using this
  have hcnn : 0 ≤ -Real.log m.toReal := by
    have := Real.log_nonpos hmrpos.le hmr1
    linarith
  have hwtop : ∀ t : G.Derivation R, derivMass L t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hmtop (MostProbableDerivation.weight_le_maxMass L t)
  have hxpos : ∀ t : G.Derivation R, 0 < (derivMass L t).toReal := fun t =>
    ENNReal.toReal_pos (hpos t) (hwtop t)
  have hxle : ∀ t : G.Derivation R, (derivMass L t).toReal ≤ m.toReal := fun t =>
    ENNReal.toReal_mono hmtop (MostProbableDerivation.weight_le_maxMass L t)
  have hle : ∀ t : G.Derivation R,
      ENNReal.ofReal ((derivMass L t).toReal * -Real.log m.toReal)
        ≤ ENNReal.ofReal (Real.negMulLog (derivMass L t).toReal) := by
    intro t
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (derivMass L t).toReal ≤ Real.log m.toReal :=
      Real.log_le_log (hxpos t) (hxle t)
    rw [Real.negMulLog]
    nlinarith [hxpos t]
  have hlt : ENNReal.ofReal ((derivMass L t0).toReal * -Real.log m.toReal)
      < ENNReal.ofReal (Real.negMulLog (derivMass L t0).toReal) := by
    have hx0 : (derivMass L t0).toReal < m.toReal := (ENNReal.toReal_lt_toReal (hwtop t0) hmtop).2
        ht0
    have hlog : Real.log (derivMass L t0).toReal < Real.log m.toReal := Real.log_lt_log (hxpos t0)
        hx0
    have hx01 : (derivMass L t0).toReal < 1 := lt_of_lt_of_le hx0 hmr1
    have hlogneg : Real.log (derivMass L t0).toReal < 0 := Real.log_neg (hxpos t0) hx01
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_
    · rw [Real.negMulLog]
      nlinarith [hxpos t0]
    · rw [Real.negMulLog]
      nlinarith [hxpos t0]
  have hsum : ∑' t : G.Derivation R,
      ENNReal.ofReal ((derivMass L t).toReal * -Real.log m.toReal)
        = ENNReal.ofReal (-Real.log m.toReal) := by
    have hterm : ∀ t : G.Derivation R,
        ENNReal.ofReal ((derivMass L t).toReal * -Real.log m.toReal)
          = derivMass L t * ENNReal.ofReal (-Real.log m.toReal) := by
      intro t
      rw [ENNReal.ofReal_mul (hxpos t).le, ENNReal.ofReal_toReal (hwtop t)]
    rw [tsum_congr hterm, ENNReal.tsum_mul_right, hmass', one_mul]
  have hne : ∑' t : G.Derivation R,
      ENNReal.ofReal ((derivMass L t).toReal * -Real.log m.toReal) ≠ ⊤ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  have hfinal := ENNReal.tsum_lt_tsum (i := t0) hne hle hlt
  rw [hsum] at hfinal
  exact hfinal

end DerivationLaw

open Filter ExpGrowth in
open Condensation DerivationCount in
/-- **Two derivations at a rule on a cycle.** Here every rule has a complete derivation. -/
theorem CensusShape.exists_ne_derivation {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (habs : G.Absorbing) {U : V}
    (h : PricedGrammars.Condensation.ReachByStep G U U) : ∃ x y : G.Derivation U, x ≠ y := by
  obtain ⟨w₀⟩ := habs U
  obtain ⟨w, hw⟩ := exists_nodeCount_gt_of_reach_self habs h (nodeCount w₀)
  exact ⟨w, w₀, fun hEq => absurd (hEq ▸ hw) (lt_irrefl _)⟩

end PricedGrammars

end CyclicInfinite
