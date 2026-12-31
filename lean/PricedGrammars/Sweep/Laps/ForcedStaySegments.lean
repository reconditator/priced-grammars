/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# Forced-stay segments, the forced-stay factor and no-choice components

Fix a law `P` (rows) of a grammar `G` and a set `C` of rules, in practice a cyclic component. A
*forced stay* at an exit rule `R` of `C` (a rule of a cyclic component with an exit) chooses a stay
`p` of `R` with the row of `P` restricted to the stays and renormalised (`Laps.stayRow`); one
in-component child of `p` continues and the other in-component children are *side references*. From
the continuing child the walk goes down through exit-free rules of `C`, at each one choosing a
production by the row of `P` and one in-component child to continue with, until it reaches an exit
rule of `C`. A *segment* is such a forced stay together with that walk; for a number `c` its *mass*
is the product of the conditional probabilities of its productions times `c` to the number of side
references it creates. The *forced-stay factor* is the supremum of the segment masses: the most one
forced stay and the walk to the next exit rule can leave of a mass when every side reference is
priced at `c`.

The file also names the largest probability of a derivation from a rule of `C`, the exit rules of
`C` and the exit-rule passes of a derivation, the *no-choice* components (every rule one stay with
one in-component child), and the events "`L` exit-rule passes, then the exit `e`".

## Main definitions

* `Laps.stayRow` — a row of `P` restricted to the stays of its rule and renormalised.
* `Laps.largestSubtreeMass` — the supremum of the probabilities of the derivations from
  the rules of `C`.
* `Laps.ExitRuleWalk` — a walk inside `C` through exit-free rules down to an exit rule, with its
  `ExitRuleWalk.length`, `ExitRuleWalk.mass` and `ExitRuleWalk.IsLossy`.
* `Laps.Segment` — an exit rule, a production of it, an in-component child and an exit-rule walk
  from that child, with `Segment.mass` and `Segment.IsLossy`.
* `Laps.forcedStayFactor` — the supremum of the segment masses.
* `Laps.largestExitRuleWalkMass` — the supremum of the masses of the exit-rule walks of `C` from a
  rule.
* `Laps.IsNoChoice` — every rule of `C` has exactly one stay, with one in-component child.
* `Laps.exitRuleCount`, `Laps.exitRulePassCount` — the exit rules of `C`; the nodes of a
  derivation at an exit rule of `C` applying a stay.
* `Laps.ExitsVia`, `Laps.exitRulePassCountExitEvent` — a derivation applies the exit `e` at
  a rule of `C`; the set of derivations with `L` exit-rule passes applying the exit `e`.

## Main results

* `Laps.DecoratedSkeleton.rows_apply_of_isCyclicExitRule` — at an exit rule with a positive count,
  the decorated
  skeleton's rows are `stayRow` times the label factor, for every row `P`.
* `Laps.stayRow_nonneg`, `Laps.stayRow_le_one` — for a nonnegative row.
* `Laps.prob_le_largestSubtreeMass`, `Laps.largestSubtreeMass_le_one` — for a
  proper law.
* `Laps.Segment.mass_nonneg`, `Laps.Segment.mass_le_one`,
  `Laps.Segment.mass_le_forcedStayFactor`, `Laps.forcedStayFactor_nonneg`,
  `Laps.forcedStayFactor_le_one` — for a proper law and `0 ≤ c ≤ 1`.
* `Laps.forcedStayFactor_lt_one_iff` — for a proper law and `0 ≤ c < 1`: the forced-stay factor
  is below one exactly when every segment is lossy, i.e. has a production of conditional
  probability below one or a side reference. The supremum can range over infinitely many segments (a
  cycle of exit-free rules); it stays below one because the lossy factors take finitely many
  values.
* `Laps.largestExitRuleWalkMass_nonneg`, `Laps.largestExitRuleWalkMass_le_one`,
  `Laps.bddAbove_range_exitRuleWalk_mass` — for a proper law and `0 ≤ c ≤ 1`;
  `Laps.one_le_largestExitRuleWalkMass` — at least one at an exit rule of `C`, under the same
  hypotheses.
* `Laps.mul_largestExitRuleWalkMass_le_of_isExitFree`,
  `Laps.stayRow_mul_largestExitRuleWalkMass_le` — for a proper law and `0 ≤ c ≤ 1`: one step
  through an exit-free rule does not raise the largest exit-rule-walk mass, and a forced stay
  followed by an exit-rule walk from its continuation weighs at most the forced-stay factor.
* `Laps.card_filter_mem_eq_inComponentChildren`,
  `Laps.prod_le_mul_pow_inComponentChildren` — counting the in-component child occurrences, and
  a product over the occurrences with one designated in-component occurrence.
* `Laps.DecoratedSkeleton.keepRow_keptSet_of_isCyclicExitRule` — at an exit rule carrying a positive
  count the restricted row is the stay row.
* Node by node: `Laps.exitRulePassCount_node`, `Laps.exitsVia_node` (the exit-rule passes
  and the exit of a branching derivation, from its root and its children);
  `Laps.rule_not_mem_of_not_reach`, `Laps.not_reach_of_refs_of_not_mem`,
  `Laps.exitRulePassCount_eq_zero_of_not_reach`, `Laps.not_prod_eq_of_not_reach`
  (below a rule that cannot reach `C` there is no node in `C`, no exit-rule pass and no production
  of a rule of `C`; a child outside a cyclic component `C` of a rule of `C` cannot reach `C`).
* With at most one in-component child occurrence: `Laps.eq_of_mem_of_inComponentChildren_le_one`,
  `Laps.sum_exitRulePassCount_eq_of_inComponentChildren_le_one`,
  `Laps.exitsVia_node_iff_of_isStay` — two in-component occurrences coincide; at a rule of a
  cyclic component the children's exit-rule passes are those of the in-component child, and below a
  stay the exit is that of the in-component child.
* `Laps.stayRow_eq_one_of_isNoChoice` — in a no-choice component the stay row is one at
  the stay; `Laps.stayRow_eq_zero_of_not_isStay` — the stay row vanishes off the
  stays, for every row.
* `Laps.exists_lt_one_forall_isCyclicExitRule_isStay_le` — for a proper, strictly positive law some
  `ρ < 1` bounds the probability of every stay at every exit rule;
  `Laps.prod_le_apply_of_le_one` — a product of factors in `[0, 1]` is at most any one of
  them.

## Modeling decisions

* **The set of rules is a parameter.** Everything is stated for a finset `C`; the intended reading
  is a cyclic component (`Condensation.cycComponents`), where "in-component" (membership in `C`)
  agrees with `Condensation.component` and so with `Condensation.IsStay`. Exit rules and exit-free
  rules are `Laps.IsCyclicExitRule` and `Laps.IsExitFree`.
* **A segment ends at an exit rule.** Between two forced stays the chain passes only exit-free
  rules, every production of which is a stay, so the walk never leaves `C` before reaching an exit
  rule; a segment is therefore a walk ending at an exit rule of `C`. The forced stay's production is
  any production with an in-component child; when `C` is a cyclic component it is a stay, and
  otherwise `stayRow` gives it mass `0`, which leaves the supremum unchanged.
* **Side references and children outside `C`.** A production with `k` child occurrences in `C`
  creates `k − 1` side references beside the one the walk continues with; each is priced at `c`.
  Children outside `C` are priced at `1` (their subtrees have probability at most one).
* **The stay row is the row the decorated law uses.** `stayRow` is `Laps.keepRow`
  on the stays, the row the decorated skeleton's rows apply at an exit rule with a positive count
  (`DecoratedSkeleton.rows_apply_of_isCyclicExitRule`). It names a conditional probability of the
  law `P`; no row is
  installed or edited here.
* **The forced-stay factor is a supremum over all segments**, of arbitrary length. Junk values: `0`
  when `C` has no segment (a real `iSup` over an empty type); a supremum over an unbounded family is
  `0` in `ℝ`, which never happens for a proper law and `0 ≤ c ≤ 1` (`Segment.mass_le_one`).
  `largestSubtreeMass` is likewise `0` when `C` is empty.
* **Exit-rule passes and the exit.** `exitRulePassCount` counts the nodes of a derivation of `G`
  whose rule is an exit rule of `C` and which apply a stay; from an entry into a no-choice component
  this is the drawn count plus the overrun of the caller's law. `ExitsVia` asks for some node of the
  derivation to apply the exit `e` at a rule of `C`; in a no-choice component from a rule of `C`
  that node is unique, which is not proved here.

## Scope

This file defines the objects and proves only the facts listed above. It does not prove: that the
largest subtree mass is below one; any bound on the forced law (`Laps.DecoratedSkeleton.forcedLaw`)
in terms of the forced-stay factor; that a no-choice component has forced-stay factor one, a single
segment shape, or one derivation per pass count and exit (the in-component part); that the events
`exitRulePassCountExitEvent` at different exits are disjoint; or any mass identity for these events.
The forced-stay factor is defined for every `c`; the bounds above need `0 ≤ c ≤ 1`, and the
characterisation `forcedStayFactor_lt_one_iff` needs `c < 1` and a proper law.

## Tags

forced stay, segment, exit rule, exit-free rule, cyclic component, side reference, no-choice
component
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### In-component children and the stay row -/

section Rows

variable (G : Skeleton V)

open Classical in
/-- **The stay row** of `P` at `R`: the row of `P` restricted to the stays of `R`
(`Condensation.IsStay`) and renormalised, `0` off the stays. JUNK VALUE (from
`Laps.keepRow`): uniform on the stays when they carry total mass `0`. -/
def stayRow (P : G.ProdFun) (R : V) (p : G.Production R) : ℝ :=
  keepRow (P R) (Finset.univ.filter fun q => IsStay G R q) p

variable {G}

/-- **The stay row is nonnegative.** Here the entries of `P` are nonnegative. -/
theorem stayRow_nonneg {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (R : V) (p : G.Production R) :
    0 ≤ stayRow G P R p :=
  keepRow_nonneg (hP R) _ _

/-- **Every entry of the stay row is at most one.** Here the entries of `P` are nonnegative. -/
theorem stayRow_le_one {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) (R : V) (p : G.Production R) :
    stayRow G P R p ≤ 1 := by
  classical
  unfold stayRow
  by_cases hA : (Finset.univ.filter fun q => IsStay G R q).Nonempty
  · rw [← sum_keepRow (P R) hA]
    exact Finset.single_le_sum (fun i _ => keepRow_nonneg (hP R) _ i) (Finset.mem_univ p)
  · have hp : p ∉ Finset.univ.filter fun q => IsStay G R q := fun h => hA ⟨p, h⟩
    rw [keepRow_of_not_mem hp]
    exact zero_le_one

/-- **The decorated skeleton's rows at a forced stay**: at a copy of an exit rule carrying a
positive count, the decorated skeleton's rows of `P` are the stay row `stayRow` times the label
factor. -/
theorem DecoratedSkeleton.rows_apply_of_isCyclicExitRule (σ : DecoratedSkeleton G) (P : G.ProdFun)
    {R : V} (hR
    : IsCyclicExitRule G R)
    {j : σ.Label} (hj : (j.1 : ℕ) ≠ 0) (p : G.Production R)
    (c : ValueTuple G (fun _ => σ.Label) p) :
    σ.rows P ⟨R, j⟩ ⟨p, c⟩ = stayRow G P R p * σ.labelFactor R j p c := by
  classical
  rw [DecoratedSkeleton.rows_apply]
  congr 1
  have hC : component G R ∈ cycComponents G := (mem_cycComponents G _).2 ⟨R, hR.1, rfl⟩
  obtain ⟨q, S, hS, hq⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC (mem_component_self
      G R)
  have hne : (Finset.univ.filter fun q => IsStay G R q).Nonempty :=
    ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, S, hS, hq⟩⟩
  have hcand : σ.keptCandidates R j = Finset.univ.filter fun q => IsStay G R q := by
    unfold DecoratedSkeleton.keptCandidates
    rw [if_pos ⟨hR.1, hj, hR.2⟩]
  have hkept : σ.keptSet R j = Finset.univ.filter fun q => IsStay G R q := by
    rw [DecoratedSkeleton.keptSet_eq_ite_keptCandidates]
    rw [hcand, if_pos hne]
  rw [hkept, stayRow]

end Rows

/-! ### The largest subtree mass -/

section Subtree

variable (G : Skeleton V)

/-- **The largest subtree mass** of `C` under rows `P`: the supremum, over the rules `R ∈ C` and the
derivations `τ` from `R`, of the probability `τ.prob P`. JUNK VALUE `0` when `C` is empty (and a
rule with no derivation contributes `0`, as does one whose derivations have unbounded probabilities,
excluded for a proper law). -/
def largestSubtreeMass (P : G.ProdFun) (C : Finset V) : ℝ :=
  ⨆ R : C, ⨆ τ : G.Derivation (R : V), τ.prob P

variable {G}

omit [DecidableEq V] in
/-- **The largest subtree mass is at most one.** Here `P` is proper. -/
theorem largestSubtreeMass_le_one {P : G.ProdFun} (hP : G.IsProperLaw P) (C : Finset V) :
    largestSubtreeMass G P C ≤ 1 :=
  Real.iSup_le (fun _ => Real.iSup_le (fun τ => EntropyLedger.prob_le_one hP τ) zero_le_one)
    zero_le_one

omit [DecidableEq V] in
/-- Every derivation from a rule of `C` has probability at most the largest subtree mass. Here `P`
is proper. -/
theorem prob_le_largestSubtreeMass {P : G.ProdFun} (hP : G.IsProperLaw P) {C : Finset V}
    {R : V} (hR : R ∈ C) (τ : G.Derivation R) : τ.prob P ≤ largestSubtreeMass G P C := by
  have hin : ∀ S : V, BddAbove (Set.range fun τ : G.Derivation S => τ.prob P) :=
    fun S => ⟨1, by rintro _ ⟨τ, rfl⟩; exact EntropyLedger.prob_le_one hP τ⟩
  have hout : BddAbove (Set.range fun S : C => ⨆ τ : G.Derivation (S : V), τ.prob P) :=
    ⟨1, by
      rintro _ ⟨S, rfl⟩
      exact Real.iSup_le (fun τ => EntropyLedger.prob_le_one hP τ) zero_le_one⟩
  exact (le_ciSup (hin R) τ).trans
    (le_ciSup (f := fun S : C => ⨆ τ : G.Derivation (S : V), τ.prob P) hout ⟨R, hR⟩)

end Subtree

/-! ### Exit-rule walks and segments -/

/-- **An exit-rule walk** of `C` from `S`: a walk inside `C` that, at each exit-free rule, applies a
production and continues with one of its in-component children, until it arrives at an exit rule of
`C`. -/
inductive ExitRuleWalk (G : Skeleton V) (C : Finset V) : V → Type
  /-- The walk has arrived at an exit rule of `C`. -/
  | arrive {S : V} (hS : S ∈ C) (hg : IsCyclicExitRule G S) : ExitRuleWalk G C S
  /-- At an exit-free rule of `C`, apply `q` and continue with the child `T`. -/
  | step {S : V} (hS : S ∈ C) (hf : IsExitFree G S) (q : G.Production S) {T : V}
      (hT : G.mult S q T ≠ 0) (w : ExitRuleWalk G C T) : ExitRuleWalk G C S

namespace ExitRuleWalk

variable {G : Skeleton V} {C : Finset V}

/-- The first rule of an exit-rule walk lies in `C`. -/
theorem mem : ∀ {S : V}, ExitRuleWalk G C S → S ∈ C
  | _, .arrive hS _ => hS
  | _, .step hS _ _ _ _ => hS

/-- **The length** of an exit-rule walk: the number of productions it applies. -/
def length : ∀ {S : V}, ExitRuleWalk G C S → ℕ
  | _, .arrive _ _ => 0
  | _, .step _ _ _ _ w => w.length + 1

/-- **The mass** of an exit-rule walk under rows `P`, pricing side references at `c`: the product,
over its steps, each applying a production `q` at a rule `S`, of
`P(q | S) · c ^ (inComponentChildren − 1)`; `1` for a walk that has arrived. -/
def mass (P : G.ProdFun) (c : ℝ) : ∀ {S : V}, ExitRuleWalk G C S → ℝ
  | _, .arrive _ _ => 1
  | S, .step _ _ q _ w => P S q * c ^ (inComponentChildren G C S q - 1) * w.mass P c

/-- **A lossy exit-rule walk**: some step applies a production of probability below one or creates a
side reference. -/
def IsLossy (P : G.ProdFun) : ∀ {S : V}, ExitRuleWalk G C S → Prop
  | _, .arrive _ _ => False
  | S, .step _ _ q _ w => P S q < 1 ∨ 1 < inComponentChildren G C S q ∨ w.IsLossy P

end ExitRuleWalk

/-- **A segment** of `C`: an exit rule `R` of `C`, a production `stay` of it (the forced stay), an
in-component child of that production (the continuation) and an exit-rule walk from the child down
to the next exit rule. -/
structure Segment (G : Skeleton V) (C : Finset V) where
  /-- The exit rule at which the forced stay happens. -/
  exitRule : V
  /-- The exit rule lies in `C`. -/
  exitRule_mem : exitRule ∈ C
  /-- It is an exit rule. -/
  isCyclicExitRule : IsCyclicExitRule G exitRule
  /-- The production chosen at the forced stay. -/
  stay : G.Production exitRule
  /-- The continuation: an in-component child of the production. -/
  child : V
  /-- The continuation is a child of the production. -/
  mult_ne_zero : G.mult exitRule stay child ≠ 0
  /-- The walk from the continuation down to the next exit rule. -/
  walk : ExitRuleWalk G C child

namespace Segment

variable {G : Skeleton V} {C : Finset V}

/-- The continuation of a segment of `C` lies in `C`. -/
theorem child_mem (s : Segment G C) : s.child ∈ C := s.walk.mem

/-- On a cyclic component the production of a segment is a stay. -/
theorem isStay (s : Segment G C) (hC : C ∈ cycComponents G) : IsStay G s.exitRule s.stay := by
  obtain ⟨R, -, rfl⟩ := (mem_cycComponents G C).1 hC
  refine ⟨s.child, ?_, s.mult_ne_zero⟩
  rw [component_eq_of_mem G s.exitRule_mem]
  exact s.child_mem

/-- **The mass** of a segment under rows `P`, pricing side references at `c`: the stay row at
its production times `c ^ (inComponentChildren − 1)`, times the mass of its walk. -/
def mass (s : Segment G C) (P : G.ProdFun) (c : ℝ) : ℝ :=
  stayRow G P s.exitRule s.stay * c ^ (inComponentChildren G C s.exitRule s.stay - 1) * s.walk.mass
      P c

/-- **A lossy segment**: its forced stay has conditional probability below one or creates a side
reference, or its walk is lossy. -/
def IsLossy (s : Segment G C) (P : G.ProdFun) : Prop :=
  stayRow G P s.exitRule s.stay < 1 ∨ 1 < inComponentChildren G C s.exitRule s.stay ∨ s.walk.IsLossy
      P

end Segment

/-- **The forced-stay factor** of `C` under rows `P`, pricing side references at `c`: the supremum
of the masses of the segments of `C`. JUNK VALUES: `0` when `C` has no segment, and `0` if the
masses were unbounded (excluded for a proper law and `0 ≤ c ≤ 1`, `Segment.mass_le_one`). -/
def forcedStayFactor (G : Skeleton V) (C : Finset V) (P : G.ProdFun) (c : ℝ) : ℝ :=
  ⨆ s : Segment G C, s.mass P c

/-! ### Bounds on the masses -/

section Bounds

variable {G : Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}

/-- A step factor `x · c ^ (k − 1)` with `0 ≤ x ≤ 1` and `0 ≤ c ≤ 1` lies in `[0, 1]`. -/
theorem stepFactor_mem (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k : ℕ) : 0 ≤ x * c ^ (k - 1) ∧ x * c ^ (k - 1) ≤ 1 :=
  ⟨mul_nonneg hx0 (pow_nonneg hc0 _), mul_le_one₀ hx1 (pow_nonneg hc0 _) (pow_le_one₀ hc0 hc1)⟩

/-- A lossy step factor is below one: `x · c ^ (k − 1) < 1` for `0 ≤ x ≤ 1` and `0 ≤ c < 1` when
`x < 1` or `1 < k`. -/
theorem stepFactor_lt_one (hc0 : 0 ≤ c) (hc1 : c < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {k : ℕ} (h : x < 1 ∨ 1 < k) : x * c ^ (k - 1) < 1 := by
  rcases h with h | h
  · exact lt_of_le_of_lt (mul_le_of_le_one_right hx0 (pow_le_one₀ hc0 hc1.le)) h
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg hc0 _) hx1)
      (pow_lt_one₀ hc0 hc1 (by omega))

namespace ExitRuleWalk

/-- **The mass of an exit-rule walk lies in `[0, 1]`.** Here `P` is proper and the price `c` of a
side reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_nonneg_and_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ {S : V} (w : ExitRuleWalk G C S), 0 ≤ w.mass P c ∧ w.mass P c ≤ 1
  | _, .arrive _ _ => ⟨zero_le_one, le_rfl⟩
  | S, .step _ _ q _ w => by
      have hf := stepFactor_mem hc0 hc1 (hP.1 S q) (PoweredComponent.apply_le_one hP q)
        (inComponentChildren G C S q)
      have hw := mass_nonneg_and_le_one hP hc0 hc1 w
      exact ⟨mul_nonneg hf.1 hw.1, mul_le_one₀ hf.2 hw.1 hw.2⟩

/-- A walk that is not lossy has mass one. Here `P` is proper. -/
theorem mass_eq_one_of_not_isLossy (hP : G.IsProperLaw P) :
    ∀ {S : V} (w : ExitRuleWalk G C S), ¬ w.IsLossy P → w.mass P c = 1
  | _, .arrive _ _, _ => rfl
  | S, .step _ _ q _ w, h => by
      simp only [IsLossy, not_or, not_lt] at h
      have hq : P S q = 1 := le_antisymm (PoweredComponent.apply_le_one hP q) h.1
      have hk : inComponentChildren G C S q - 1 = 0 := by omega
      simp only [mass, hq, hk, pow_zero, one_mul, mass_eq_one_of_not_isLossy hP w h.2.2]

/-- A lossy walk has mass at most any `θ` that is an upper bound of the step factors lying below
one. Here `P` is proper and the price `c` of a side reference satisfies `0 ≤ c < 1`. -/
theorem mass_le_of_isLossy (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c < 1) {θ : ℝ}
    (hθ : ∀ (S : V) (q : G.Production S), P S q * c ^ (inComponentChildren G C S q - 1) < 1 →
      P S q * c ^ (inComponentChildren G C S q - 1) ≤ θ) :
    ∀ {S : V} (w : ExitRuleWalk G C S), w.IsLossy P → w.mass P c ≤ θ
  | _, .arrive _ _, h => h.elim
  | S, .step _ _ q _ w, h => by
      have hx1 := PoweredComponent.apply_le_one hP q
      have hf := stepFactor_mem hc0 hc1.le (hP.1 S q) hx1 (inComponentChildren G C S q)
      have hw := mass_nonneg_and_le_one hP hc0 hc1.le w
      change P S q * c ^ (inComponentChildren G C S q - 1) * w.mass P c ≤ θ
      rcases h with h | h | h
      · exact (mul_le_of_le_one_right hf.1 hw.2).trans
          (hθ S q (stepFactor_lt_one hc0 hc1 (hP.1 S q) hx1 (Or.inl h)))
      · exact (mul_le_of_le_one_right hf.1 hw.2).trans
          (hθ S q (stepFactor_lt_one hc0 hc1 (hP.1 S q) hx1 (Or.inr h)))
      · exact (mul_le_of_le_one_left hw.1 hf.2).trans (mass_le_of_isLossy hP hc0 hc1 hθ w h)

end ExitRuleWalk

namespace Segment

/-- **The mass of a segment is nonnegative.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : Segment G C) :
    0 ≤ s.mass P c :=
  mul_nonneg (stepFactor_mem hc0 hc1 (stayRow_nonneg hP.1 _ _) (stayRow_le_one hP.1 _ _) _).1
    (s.walk.mass_nonneg_and_le_one hP hc0 hc1).1

/-- **The mass of a segment is at most one.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : Segment G C) :
    s.mass P c ≤ 1 :=
  mul_le_one₀ (stepFactor_mem hc0 hc1 (stayRow_nonneg hP.1 _ _) (stayRow_le_one hP.1 _ _) _).2
    (s.walk.mass_nonneg_and_le_one hP hc0 hc1).1 (s.walk.mass_nonneg_and_le_one hP hc0 hc1).2

/-- A segment that is not lossy has mass one. Here `P` is proper. -/
theorem mass_eq_one_of_not_isLossy (hP : G.IsProperLaw P) (s : Segment G C)
    (h : ¬ s.IsLossy P) : s.mass P c = 1 := by
  simp only [IsLossy, not_or, not_lt] at h
  have hq : stayRow G P s.exitRule s.stay = 1 := le_antisymm (stayRow_le_one hP.1 _ _) h.1
  have hk : inComponentChildren G C s.exitRule s.stay - 1 = 0 := by omega
  simp only [mass, hq, hk, pow_zero, one_mul, s.walk.mass_eq_one_of_not_isLossy hP h.2.2]

theorem bddAbove_range_mass (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    BddAbove (Set.range fun s : Segment G C => s.mass P c) :=
  ⟨1, by rintro _ ⟨s, rfl⟩; exact s.mass_le_one hP hc0 hc1⟩

/-- **The mass of a segment is at most the forced-stay factor.** Here `P` is proper and the price
`c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_le_forcedStayFactor (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s : Segment G C) : s.mass P c ≤ forcedStayFactor G C P c :=
  le_ciSup (bddAbove_range_mass hP hc0 hc1) s

end Segment

/-- **The forced-stay factor is nonnegative.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem forcedStayFactor_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ forcedStayFactor G C P c :=
  Real.iSup_nonneg fun s => s.mass_nonneg hP hc0 hc1

/-- **The forced-stay factor is at most one.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem forcedStayFactor_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    forcedStayFactor G C P c ≤ 1 :=
  Real.iSup_le (fun s => s.mass_le_one hP hc0 hc1) zero_le_one

/-- Two families of reals over one finite index type have a common bound below one for all their
members below one. -/
theorem exists_bound_of_lt_one {ι : Type*} [Finite ι] (f g : ι → ℝ) :
    ∃ θ < 1, (∀ i, f i < 1 → f i ≤ θ) ∧ ∀ i, g i < 1 → g i ≤ θ := by
  classical
  have := Fintype.ofFinite ι
  set F : Finset ℝ :=
    insert 0 ((Finset.univ.image f ∪ Finset.univ.image g).filter fun x => x < 1) with hF
  have hne : F.Nonempty := Finset.insert_nonempty _ _
  refine ⟨F.max' hne, ?_, fun i hi => F.le_max' _ ?_, fun i hi => F.le_max' _ ?_⟩
  · rw [Finset.max'_lt_iff]
    intro x hx
    rw [hF, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨-, hx⟩
    · exact zero_lt_one
    · exact hx
  · simp [hF, hi]
  · simp [hF, hi]

/-- **The forced-stay factor is below one exactly when every segment is lossy**: for a proper law
and `0 ≤ c < 1`, `forcedStayFactor G C P c < 1` if and only if every segment of `C` applies a
production of conditional probability below one or creates a side reference. -/
theorem forcedStayFactor_lt_one_iff (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    forcedStayFactor G C P c < 1 ↔ ∀ s : Segment G C, s.IsLossy P := by
  constructor
  · intro h s
    by_contra hs
    have := (s.mass_le_forcedStayFactor hP hc0 hc1.le).trans_lt h
    rw [s.mass_eq_one_of_not_isLossy hP hs] at this
    exact lt_irrefl _ this
  · intro h
    obtain ⟨θ, hθ1, hf, hg⟩ := exists_bound_of_lt_one
      (fun e : Σ S : V, G.Production S => P e.1 e.2 * c ^ (inComponentChildren G C e.1 e.2 - 1))
      (fun e : Σ S : V, G.Production S => stayRow G P e.1 e.2 * c ^ (inComponentChildren G C e.1 e.2
          - 1))
    rcases isEmpty_or_nonempty (Segment G C) with hE | hE
    · rw [forcedStayFactor, Real.iSup_of_isEmpty]
      exact zero_lt_one
    refine lt_of_le_of_lt (ciSup_le fun s => ?_) hθ1
    have hx0 := stayRow_nonneg hP.1 s.exitRule s.stay
    have hx1 := stayRow_le_one hP.1 s.exitRule s.stay
    have hfac := stepFactor_mem hc0 hc1.le hx0 hx1 (inComponentChildren G C s.exitRule s.stay)
    have hw := s.walk.mass_nonneg_and_le_one hP hc0 hc1.le
    change stayRow G P s.exitRule s.stay * c ^ (inComponentChildren G C s.exitRule s.stay - 1) *
      s.walk.mass P c ≤ θ
    rcases h s with h | h | h
    · exact (mul_le_of_le_one_right hfac.1 hw.2).trans
        (hg ⟨s.exitRule, s.stay⟩ (stepFactor_lt_one hc0 hc1 hx0 hx1 (Or.inl h)))
    · exact (mul_le_of_le_one_right hfac.1 hw.2).trans
        (hg ⟨s.exitRule, s.stay⟩ (stepFactor_lt_one hc0 hc1 hx0 hx1 (Or.inr h)))
    · exact (mul_le_of_le_one_left hw.1 hfac.2).trans
        (s.walk.mass_le_of_isLossy hP hc0 hc1 (fun S q => hf ⟨S, q⟩) h)

end Bounds

/-! ### Exit rules, exit-rule passes, no-choice components and the exit events -/

section Events

variable (G : Skeleton V)

open Classical in
/-- **The exit rules of `C`**: the number of rules of `C` that are exit rules
(`Laps.IsCyclicExitRule`). On a no-choice component, which is one cycle, these are the exit rules on
the cycle. -/
def exitRuleCount (C : Finset V) : ℕ := (C.filter fun R => IsCyclicExitRule G R).card

/-- **The exit-rule passes of `C` in a derivation**: the number of nodes of a derivation of `G`
whose rule is an exit rule of `C` and which apply a stay (`Condensation.IsStay`). -/
def exitRulePassCount (C : Finset V) {R : V} (τ : G.Derivation R) : ℕ :=
  Nat.card {n : DerivationNodes.Node τ // n.rule ∈ C ∧ IsCyclicExitRule G n.rule ∧
    ∃ e, n.prod = some e ∧ IsStay G e.1 e.2}

/-- **A no-choice component**: every rule of `C` has exactly one stay, and that stay has exactly one
child occurrence in `C`. -/
def IsNoChoice (C : Finset V) : Prop :=
  ∀ R ∈ C, (∃! p : G.Production R, IsStay G R p) ∧
    ∀ p : G.Production R, IsStay G R p → inComponentChildren G C R p = 1

/-- **A derivation leaves `C` by the exit `e` at `T`**: `T` lies in `C`, `e` is an exit of `T`
(`Condensation.IsExit`), and some node of the derivation applies `e`. -/
def ExitsVia (C : Finset V) {R : V} (τ : G.Derivation R) (T : V) (e : G.Production T) : Prop :=
  T ∈ C ∧ IsExit G T e ∧ ∃ n : DerivationNodes.Node τ, n.prod = some ⟨T, e⟩

/-- **The event "`L` exit-rule passes, then the exit `e`"**: the derivations from `R` with `L`
exit-rule passes of `C` (`exitRulePassCount`) that leave `C` by the exit `e` at `T` (`ExitsVia`).
From a rule of a no-choice component with one exit rule, under a forced law with minimum `L` and
width `1`, this is the event "`L` forced stays, then the caller's exit". -/
def exitRulePassCountExitEvent (C : Finset V) (R : V) (L : ℕ) (T : V) (e : G.Production T) :
    Set (G.Derivation R) :=
  {τ | exitRulePassCount G C τ = L ∧ ExitsVia G C τ T e}

variable {G}

open MeasureTheory PricedGrammars.ReplicatingAnnotation in
open scoped ENNReal in
/-- **The largest exit-rule-walk mass** from `S`: the supremum of the masses
(`Laps.ExitRuleWalk.mass`) of the exit-rule walks of `C` from `S`, side references priced at `c`.
JUNK VALUES: `0` when `C` has no exit-rule walk from `S`, and `0` if the masses were unbounded
(excluded for a proper law and `0 ≤ c ≤ 1`, `Laps.bddAbove_range_exitRuleWalk_mass`). -/
def largestExitRuleWalkMass {V : Type} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (C : Finset V) (P : G.ProdFun) (c : ℝ) (S : V) :
    ℝ :=
  ⨆ w : ExitRuleWalk G C S, w.mass P c

section

open MeasureTheory PricedGrammars.ReplicatingAnnotation
open scoped ENNReal
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {C : Finset V} {P : G.ProdFun} {c : ℝ}

/-- **The masses of the exit-rule walks from a rule are bounded above.** Here `P` is proper and the
price `c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem bddAbove_range_exitRuleWalk_mass (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (S : V) : BddAbove (Set.range fun w : ExitRuleWalk G C S => w.mass P c) :=
  ⟨1, by rintro _ ⟨w, rfl⟩; exact (w.mass_nonneg_and_le_one hP hc0 hc1).2⟩

/-- **The largest exit-rule-walk mass is nonnegative.** Here `P` is proper and the price `c` of a
side reference satisfies `0 ≤ c ≤ 1`. -/
theorem largestExitRuleWalkMass_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : (0 : ℝ) ≤ c) (hc1 : c ≤ (1 : ℝ)) (S : V) : (0 : ℝ) ≤
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c S :=
  Real.iSup_nonneg fun w => (w.mass_nonneg_and_le_one hP hc0 hc1).1

/-- **The largest exit-rule-walk mass is at most one.** Here `P` is proper and the price `c` of a
side reference satisfies `0 ≤ c ≤ 1`. -/
theorem largestExitRuleWalkMass_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : (0 : ℝ) ≤ c) (hc1 : c ≤ (1 : ℝ)) (S : V) :
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c S ≤ (1 : ℝ) :=
  Real.iSup_le (fun w => (w.mass_nonneg_and_le_one hP hc0 hc1).2) zero_le_one

/-- From an exit rule the largest exit-rule-walk mass is at least one (the walk that has arrived).
Here `P` is proper, the price `c` of a side reference satisfies `0 ≤ c ≤ 1`, and the rule `S` lies
in the component `C`. -/
theorem one_le_largestExitRuleWalkMass {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : (0 : ℝ) ≤ c) (hc1 : c ≤ (1 : ℝ)) {S : V} (hS : S ∈ C)
    (hg : PricedGrammars.Laps.IsCyclicExitRule G S) : (1 : ℝ) ≤
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c S :=
  le_ciSup (bddAbove_range_exitRuleWalk_mass hP hc0 hc1 S) (ExitRuleWalk.arrive hS hg)

/-- One step through an exit-free rule does not raise the largest exit-rule-walk mass. Here `P` is
proper, the price `c` of a side reference satisfies `0 ≤ c ≤ 1`, and the rule `S` lies in the
component `C`. -/
theorem mul_largestExitRuleWalkMass_le_of_isExitFree {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : (0 : ℝ) ≤ c) (hc1 : c ≤ (1 : ℝ)) {S : V} (hS : S ∈ C)
    (hf : PricedGrammars.Laps.IsExitFree G S) (q : G.Production S) {T : V}
    (hT : G.mult S q T ≠ (0 : ℕ)) : P S q * c ^
    (PricedGrammars.Laps.inComponentChildren G C S q - (1 : ℕ)) *
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c T ≤
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c S := by
  unfold largestExitRuleWalkMass
  rw [Real.mul_iSup_of_nonneg (mul_nonneg (hP.1 S q) (pow_nonneg hc0 _))]
  exact Real.iSup_le (fun w => le_ciSup (bddAbove_range_exitRuleWalk_mass hP hc0 hc1 S)
    (ExitRuleWalk.step hS hf q hT w)) (largestExitRuleWalkMass_nonneg hP hc0 hc1 S)

/-- A forced stay followed by any exit-rule walk from its continuation weighs at most the
forced-stay factor. Here `P` is proper, the price `c` of a side reference satisfies `0 ≤ c ≤ 1`, and
`S` is an exit rule in the component `C`. -/
theorem stayRow_mul_largestExitRuleWalkMass_le {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : (0 : ℝ) ≤ c) (hc1 : c ≤ (1 : ℝ)) {S : V} (hS : S ∈ C)
    (hg : PricedGrammars.Laps.IsCyclicExitRule G S) (p : G.Production S) {T : V}
    (hT : G.mult S p T ≠ (0 : ℕ)) : PricedGrammars.Laps.stayRow G P S p * c ^
    (PricedGrammars.Laps.inComponentChildren G C S p - (1 : ℕ)) *
    PricedGrammars.Laps.largestExitRuleWalkMass G C P c T ≤
    PricedGrammars.Laps.forcedStayFactor G C P c := by
  unfold largestExitRuleWalkMass
  rw [Real.mul_iSup_of_nonneg (mul_nonneg (stayRow_nonneg hP.1 S p) (pow_nonneg hc0 _))]
  exact Real.iSup_le (fun w => Segment.mass_le_forcedStayFactor hP hc0 hc1 ⟨S, hS, hg, p, T, hT, w⟩)
    (forcedStayFactor_nonneg hP hc0 hc1)

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The child occurrences of `p` lying in `C` number `inComponentChildren G C S p`. -/
theorem card_filter_mem_eq_inComponentChildren (C : Finset V) {S : V} (p : G.Production S) :
    (Finset.univ.filter fun o : Σ U, Fin (G.mult S p U) => o.1 ∈ C).card =
      inComponentChildren G C S p := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  unfold inComponentChildren
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
  rw [Finset.sum_congr rfl fun x hx => by rw [Finset.sum_congr rfl fun y _ =>
    if_pos (Finset.mem_filter.mp hx).2]]
  rw [Finset.sum_congr (s₁ := Finset.univ.filter (fun x => x ∉ C)) rfl fun x hx => by
    rw [Finset.sum_congr rfl fun y _ => if_neg (Finset.mem_filter.mp hx).2]]
  simp

/-- **A product over the child occurrences with one designated in-component occurrence**: when the
factors are nonnegative, every other in-component factor is at most `c` and every factor outside `C`
at most one, the product is at most the designated factor times `c ^ (inComponentChildren − 1)`. -/
theorem prod_le_mul_pow_inComponentChildren {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {S : V} {p : G.Production S} {c :
        ℝ}
    (A : (U : V) × Fin (G.mult S p U) → ℝ)
    (hA0 : ∀ (o : (U : V) × Fin (G.mult S p U)), (0 : ℝ) ≤ A o) {o₀ : (U : V) × Fin (G.mult S p U)}
    (ho₀ : o₀.fst ∈ C) (hin : ∀ (o : (U : V) × Fin (G.mult S p U)), o ≠ o₀ → o.fst ∈ C → A o ≤ c)
    (hout : ∀ (o : (U : V) × Fin (G.mult S p U)), o.fst ∉ C → A o ≤ (1 : ℝ)) : ∏ o, A o ≤ A o₀ * c ^
    (PricedGrammars.Laps.inComponentChildren G C S p - (1 : ℕ)) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o₀)]
  refine mul_le_mul_of_nonneg_left ?_ (hA0 o₀)
  calc ∏ o ∈ Finset.univ.erase o₀, A o
      ≤ ∏ o ∈ Finset.univ.erase o₀, (if o.1 ∈ C then c else 1) :=
        Finset.prod_le_prod (fun o _ => hA0 o) fun o ho => by
          split_ifs with h
          · exact hin o (Finset.ne_of_mem_erase ho) h
          · exact hout o h
    _ = c ^ (inComponentChildren G C S p - 1) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_erase, Finset.card_erase_of_mem (by simpa using ho₀),
          card_filter_mem_eq_inComponentChildren]

/-- At an exit rule carrying a positive count the restricted row is the stay row. -/
theorem DecoratedSkeleton.keepRow_keptSet_of_isCyclicExitRule {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} {R : V}
    (hR : PricedGrammars.Laps.IsCyclicExitRule G R) {v : σ.Label}
    (hv : (↑v.1 : ℕ) ≠ (0 : ℕ)) (p : G.Production R) : PricedGrammars.Laps.keepRow (P R)
    (σ.keptSet R v) p = PricedGrammars.Laps.stayRow G P R p := by
  rw [keepRow_keptSet_eq_sum_rows]
  simp_rw [rows_apply_of_isCyclicExitRule σ P hR hv]
  rw [← Finset.mul_sum, sum_labelFactor, mul_one]

section

open PricedGrammars.DerivationNodes
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **Exit-rule passes at a node**: the exit-rule passes of a branching derivation are the root's
(one when its rule is an exit rule of `C` applying a stay) plus those of the children. -/
theorem exitRulePassCount_node (C : Finset V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    exitRulePassCount G C (Derivation.node p ch) =
      (if R ∈ C ∧ IsCyclicExitRule G R ∧ IsStay G R p then 1 else 0) +
        ∑ o : Σ S, Fin (G.mult R p S), exitRulePassCount G C (ch o.1 o.2) := by
  classical
  have hfin : ∀ (o : Σ S, Fin (G.mult R p S)), Finite (Node (ch o.1 o.2)) :=
    fun o => Node.finite _
  unfold exitRulePassCount
  rw [Nat.card_congr (nodeSubtypeEquiv p ch fun T x =>
    T ∈ C ∧ IsCyclicExitRule G T ∧ ∃ e, x = some e ∧ IsStay G e.1 e.2), Nat.card_sum,
        Nat.card_sigma]
  congr 1
  by_cases h : R ∈ C ∧ IsCyclicExitRule G R ∧ IsStay G R p
  · rw [if_pos h]
    have : Unique {_u : Unit // R ∈ C ∧ IsCyclicExitRule G R ∧
        ∃ e, some (⟨R, p⟩ : Σ T, G.Production T) = some e ∧ IsStay G e.1 e.2} :=
      { default := ⟨(), h.1, h.2.1, ⟨R, p⟩, rfl, h.2.2⟩
        uniq := fun _ => rfl }
    exact Nat.card_unique
  · rw [if_neg h]
    have : IsEmpty {_u : Unit // R ∈ C ∧ IsCyclicExitRule G R ∧
        ∃ e, some (⟨R, p⟩ : Σ T, G.Production T) = some e ∧ IsStay G e.1 e.2} :=
      ⟨fun ⟨_, h1, h2, e, he, h3⟩ => by
        obtain rfl := Option.some_injective _ he
        exact h ⟨h1, h2, h3⟩⟩
    exact Nat.card_of_isEmpty

section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The exit at a node**: a branching derivation leaves `C` by `e` at `T` exactly when `T ∈ C`,
`e` is an exit, and the root applies `e` at `T` or some node of a child does. -/
theorem exitsVia_node (C : Finset V) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (T : V) (e : G.Production T) :
    ExitsVia G C (Derivation.node p ch) T e ↔ T ∈ C ∧ IsExit G T e ∧
      ((⟨R, p⟩ : Σ U, G.Production U) = ⟨T, e⟩ ∨
        ∃ o : Σ S, Fin (G.mult R p S), ∃ n : Node (ch o.1 o.2), n.prod = some ⟨T, e⟩) := by
  unfold ExitsVia
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    cases n with
    | root => exact Or.inl (Option.some_injective _ hn)
    | child S i n => exact Or.inr ⟨⟨S, i⟩, n, hn⟩
  · rintro (h | ⟨⟨S, i⟩, n, hn⟩)
    · exact ⟨.root _, congrArg some h⟩
    · exact ⟨.child S i n, hn⟩

open Classical in
/-- In a component where a production has at most one in-component child occurrence, two
in-component occurrences of it are the same. -/
theorem eq_of_mem_of_inComponentChildren_le_one {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} {C : Finset V} {S : V} {p : G.Production S}
    (hp : PricedGrammars.Laps.inComponentChildren G C S p ≤ (1 : ℕ))
    {o o' : (U : V) × Fin (G.mult S p U)} (ho : o.fst ∈ C) (ho' : o'.fst ∈ C) : o = o' := by
  classical
  have hcard := card_filter_mem_eq_inComponentChildren (G := G) C p
  exact Finset.card_le_one.mp (hcard ▸ hp) o (by simpa using ho) o' (by simpa using ho')

open Classical in
/-- In a no-choice component, the stay row is one at the stay. -/
theorem stayRow_eq_one_of_isNoChoice {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hnc : PricedGrammars.Laps.IsNoChoice G C) {P : G.ProdFun} {S : V}
    (hS : S ∈ C) {q : G.Production S} (hq : PricedGrammars.Condensation.IsStay G S q) :
    PricedGrammars.Laps.stayRow G P S q = (1 : ℝ) := by
  classical
  have hA : (Finset.univ.filter fun p => IsStay G S p) = {q} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hp => (hnc S hS).1.unique hp hq, fun h => h ▸ hq⟩
  have h1 := sum_keepRow (P S) (A := Finset.univ.filter fun p => IsStay G S p) ⟨q, by simpa⟩
  rw [Fintype.sum_eq_single q fun p hp => keepRow_of_not_mem (by rw [hA]; simpa using hp)] at h1
  exact h1

open Classical in
/-- The stay row vanishes off the stays, at every rule and for every `P`. -/
theorem stayRow_eq_zero_of_not_isStay {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun} {S : V} {p : G.Production S}
    (hp : ¬PricedGrammars.Condensation.IsStay G S p) :
    PricedGrammars.Laps.stayRow G P S p = (0 : ℝ) := by
  classical
  unfold stayRow
  exact keepRow_of_not_mem (by simpa using hp)

end

end

end

end

end Events

section NotReach

open DerivationNodes

variable {G : Skeleton V}

/-! ### Exit-rule passes and exits, node by node -/

omit [DecidableEq V] in
/-- **A derivation from a rule that cannot reach `C` has no node in `C`.** -/
theorem rule_not_mem_of_not_reach {C : Finset V} :
    ∀ {T : V} {τ : G.Derivation T} (n : Node τ),
      (∀ U ∈ C, ¬ Relation.ReflTransGen (Refs G) T U) → n.rule ∉ C
  | _, _, .root _, hT => fun h => hT _ h Relation.ReflTransGen.refl
  | T, _, @Node.child _ _ _ _ p ch S i n, hT => by
      refine rule_not_mem_of_not_reach n fun U hU hSU => hT U hU ?_
      exact Relation.ReflTransGen.head ⟨p, fun h0 => by have := i.isLt; omega⟩ hSU

/-- A child outside a cyclic component `C` of a rule of `C` cannot reach `C`. -/
theorem not_reach_of_refs_of_not_mem {C : Finset V} (hC : C ∈ cycComponents G) {S U : V}
    (hS : S ∈ C) (hSU : Refs G S U) (hU : U ∉ C) :
    ∀ U' ∈ C, ¬ Relation.ReflTransGen (Refs G) U U' := by
  intro U' hU' h
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with h | h
  · exact hU (h ▸ hU')
  · obtain ⟨R, -, rfl⟩ := (mem_cycComponents G C).1 hC
    exact hU (mem_component_of_reach_of_reach G hS hU' (Relation.TransGen.single hSU) h)

/-- Below a rule that cannot reach `C` there is no exit-rule pass of `C`. -/
theorem exitRulePassCount_eq_zero_of_not_reach {C : Finset V} {T : V}
    (hT : ∀ U ∈ C, ¬ Relation.ReflTransGen (Refs G) T U) (τ : G.Derivation T) :
    exitRulePassCount G C τ = 0 := by
  unfold exitRulePassCount
  have : IsEmpty {n : Node τ // n.rule ∈ C ∧ IsCyclicExitRule G n.rule ∧
      ∃ e, n.prod = some e ∧ IsStay G e.1 e.2} :=
    ⟨fun ⟨n, hn, _⟩ => rule_not_mem_of_not_reach n hT hn⟩
  exact Nat.card_of_isEmpty

omit [DecidableEq V] in
/-- Below a rule that cannot reach `C` no node applies a production of a rule of `C`. -/
theorem not_prod_eq_of_not_reach {C : Finset V} {T : V}
    (hT : ∀ U ∈ C, ¬ Relation.ReflTransGen (Refs G) T U) (τ : G.Derivation T) {T' : V}
    (hT' : T' ∈ C) (e : G.Production T') (n : Node τ) : n.prod ≠ some ⟨T', e⟩ := fun h =>
  rule_not_mem_of_not_reach n hT (Node.fst_prod_eq_rule G n _ h ▸ hT')

/-! ### No-choice components, production by production -/

/-- In a cyclic component, below a production with one in-component occurrence `o₀`, the exit-rule
passes of the children are those of the child at `o₀`. -/
theorem sum_exitRulePassCount_eq_of_inComponentChildren_le_one {C : Finset V} (hC : C ∈
    cycComponents G)
    {S : V} (hS : S ∈ C) {p : G.Production S} (hp : inComponentChildren G C S p ≤ 1)
    {o₀ : Σ U, Fin (G.mult S p U)} (ho₀ : o₀.1 ∈ C)
    (ch : ∀ U, Fin (G.mult S p U) → G.Derivation U) :
    ∑ o : Σ U, Fin (G.mult S p U), exitRulePassCount G C (ch o.1 o.2) =
      exitRulePassCount G C (ch o₀.1 o₀.2) := by
  refine Fintype.sum_eq_single o₀ fun o ho => ?_
  have hoC : o.1 ∉ C := fun h => ho (eq_of_mem_of_inComponentChildren_le_one hp h ho₀)
  exact exitRulePassCount_eq_zero_of_not_reach (not_reach_of_refs_of_not_mem hC hS
    ⟨p, fun h0 => by have := o.2.isLt; omega⟩ hoC) _

/-- In a cyclic component, below a stay with one in-component occurrence `o₀`, a node derivation
leaves `C` by `e` at `T` exactly when the child at `o₀` does. -/
theorem exitsVia_node_iff_of_isStay {C : Finset V} (hC : C ∈ cycComponents G) {S : V} (hS : S ∈ C)
    {q : G.Production S} (hq : IsStay G S q) (hp : inComponentChildren G C S q ≤ 1)
    {o₀ : Σ U, Fin (G.mult S q U)} (ho₀ : o₀.1 ∈ C)
    (ch : ∀ U, Fin (G.mult S q U) → G.Derivation U) (T : V) (e : G.Production T) :
    ExitsVia G C (Derivation.node q ch) T e ↔ ExitsVia G C (ch o₀.1 o₀.2) T e := by
  rw [exitsVia_node]
  unfold ExitsVia
  refine and_congr_right fun hT => and_congr_right fun he => ⟨?_, ?_⟩
  · rintro (h | ⟨o, n, hn⟩)
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
      exact absurd (eq_of_heq h2 ▸ hq) he
    · by_cases ho : o = o₀
      · subst ho
        exact ⟨n, hn⟩
      · have hoC : o.1 ∉ C := fun h => ho (eq_of_mem_of_inComponentChildren_le_one hp h ho₀)
        exact absurd hn (not_prod_eq_of_not_reach (not_reach_of_refs_of_not_mem hC hS
          ⟨q, fun h0 => by have := o.2.isLt; omega⟩ hoC) _ hT e n)
  · rintro ⟨n, hn⟩
    exact Or.inr ⟨o₀, n, hn⟩

open MeasureTheory PricedGrammars.ReplicatingAnnotation in
open scoped ENNReal in
/-- **A bound below one on the stays of the exit rules**: for a proper, strictly positive law there
is `0 ≤ ρ < 1` bounding the row of every stay of every exit rule (an exit rule also has an exit, of
positive mass). -/
theorem exists_lt_one_forall_isCyclicExitRule_isStay_le {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) : ∃ ρ, (0 : ℝ) ≤ ρ ∧ ρ < (1 : ℝ) ∧ ∀ (R : V),
    PricedGrammars.Laps.IsCyclicExitRule G R → ∀ (p : G.Production R),
    PricedGrammars.Condensation.IsStay G R p → P R p ≤ ρ := by
  classical
  obtain ⟨θ, hθ1, hθ, -⟩ := exists_bound_of_lt_one
    (fun e : Σ S : V, G.Production S => P e.1 e.2) (fun e : Σ S : V, G.Production S => P e.1 e.2)
  refine ⟨max θ 0, le_max_right _ _, max_lt hθ1 one_pos, fun R hR p hp =>
    le_trans (hθ ⟨R, p⟩ ?_) (le_max_left _ _)⟩
  obtain ⟨q, hq⟩ := hR.2
  have hqp : q ≠ p := fun h => hq (h ▸ hp)
  have hsum := hPp.2 R
  have hpair : P R q + P R p ≤ ∑ r, P R r := by
    rw [← Finset.sum_pair hqp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun r _ _ => hPp.1 R r
  have := hPpos R q
  change P R p < 1
  linarith

open MeasureTheory PricedGrammars.ReplicatingAnnotation in
open scoped ENNReal in
/-- A product of factors in `[0, 1]` is at most any one of them. -/
theorem prod_le_apply_of_le_one {ι : Type*} [Fintype ι] (A : ι → ℝ) (h0 : ∀ (i : ι), (0 : ℝ) ≤ A i)
    (h1 : ∀ (i : ι), A i ≤ (1 : ℝ)) (i : ι) : ∏ j, A j ≤ A i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (Finset.prod_le_one (fun j _ => h0 j) fun j _ => h1 j)

end NotReach

end Laps

end PricedGrammars
