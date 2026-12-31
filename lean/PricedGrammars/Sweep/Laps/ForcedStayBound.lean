/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Sweep.Laps.DecoratedLaw

/-!
# Forced components, entries, pass loops and forced-stay counts of a Laps setting

The vocabulary of the forced-stay bound of a Laps setting `σ` (see
`PricedGrammars.Sweep.Laps.DecoratedSkeleton`): which cyclic components the setting forces, how
often a derivation enters them, the pass-loop condition on exit-free rules (a *pass loop* is a cycle
of exit-free rules), the forced stays a labelled derivation makes in a component (applications at
an exit rule, a rule of the component that offers an exit, while a positive count is owed), and the
exponent `D̄` that bounds the density of the forced law against the base.

## Main definitions

* `Laps.IsForcedComponent` — a cyclic component whose range is not `(0, 1)`.
* `Laps.EntriesAtMost` — every derivation from `s` enters every forced component at most
  `K` times (`Skeleton.entryCount`).
* `Laps.IsExitFreeStep`, `Laps.NoFreshOnPassLoop` — a step between exit-free
  rules, and the condition that no exit-free rule lies on a cycle of exit-free rules through a
  production with a second in-component child.
* `Laps.IsForcedStayAt`, `Laps.forcedStayCount` — a forced-stay copy of a component (an exit
  rule with a positive remaining count), and the number of applications of a labelled derivation at
  forced-stay copies.
* `Laps.IsForcedStayBound` — every labelled derivation of positive likelihood rooted at an
  entry label of a component has at most `R C` forced stays of that component.
* `Laps.leastExitRuleStayMass`, `Laps.switchTerm`, `Laps.forcedStayDensityExponent`
  — the least stays-mass `π_C` of an exit rule, the switch term `S_sw`, and
  `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw`.

## Main results

None: this file holds definitions only. The forced-stay bound and the density bound built on them
are in `PricedGrammars.Sweep.Laps.ForcedStayDensity`.

## Modeling decisions

* **Components as `Skeleton.CycComponent`.** Every per-class quantity is indexed by the cyclic
  components; a forced-stay copy is tested against the component's finset of rules.
* **Counts of applications.** `forcedStayCount` counts entries of the multiset of applications of a
  labelled derivation (`Skeleton.Derivation.uses`), so a node is counted once, at its own
  copy; the predicate is decided classically.
* **Junk values.** `leastExitRuleStayMass` is the infimum in `ℝ` over the exit rules of the
  component: `0` when the component has no exit rule, where `ln(1/π_C)` reads `0`. `switchTerm` is
  `0` when the switch is off.
* **Laws are read, not edited.** `leastExitRuleStayMass` and `switchTerm` read masses of the
  caller's rows `P`; nothing here builds or changes a law.

## Scope

Definitions only: nothing here proves that a forced-stay bound exists, that the entries are bounded,
or that the exponent bounds anything.

## Tags

decorated skeleton, forced component, entry, forced stay, exit rule, pass loop, density exponent
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

/-- **A forced-stay copy of a component**: a rule-and-label `⟨R, ℓ⟩` of the decorated skeleton
whose rule lies in `C`, is an exit rule (`Laps.IsCyclicExitRule`) and carries a positive remaining
count. -/
def IsForcedStayAt {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (C : Finset V) (x : Σ _ : V, σ.Label) : Prop :=
  x.1 ∈ C ∧ Laps.IsCyclicExitRule G x.1 ∧ (x.2.1 : ℕ) ≠ 0

/-- **A forced component**: a cyclic component whose range under the setting, its minimum and its
width, is not `(0, 1)`. -/
def IsForcedComponent {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (C : G.CycComponent) : Prop :=
  σ.minimum C ≠ 0 ∨ σ.width C ≠ 1

/-- **Every derivation enters every forced component at most `K` times**: for every forced component
`C` and every derivation from `s`, the entries into `C` (`Skeleton.entryCount`, summed over
the rules of `C`; the start counts when it lies in `C`) number at most `K`. -/
def EntriesAtMost {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (s : V) (K : ℕ) : Prop :=
  ∀ C : G.CycComponent, IsForcedComponent σ C → ∀ τ : G.Derivation s,
    ∑ T ∈ C.1, G.entryCount C.1 T τ ≤ K

/-- **A step between exit-free rules**: `A` and `B` are exit-free (`Laps.IsExitFree`)
and some production of `A` has `B` as a child. -/
def IsExitFreeStep {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (A B : V) :
    Prop :=
  Laps.IsExitFree G A ∧ Laps.IsExitFree G B ∧ ∃ q : G.Production A, G.mult A q B ≠ 0

/-- **No fresh reference on a pass loop** in a cyclic component `C`: no production `p` of an
exit-free rule `R` of `C` with at least two in-component children (`Laps.inComponentChildren`)
has an exit-free child `S` from which `R` is reached by steps between exit-free rules — that is,
no exit-free rule of `C` lies on a cycle of exit-free rules through a production with a second
in-component child. -/
def NoFreshOnPassLoop {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (C : G.CycComponent) : Prop :=
  ∀ R ∈ C.1, Laps.IsExitFree G R → ∀ p : G.Production R,
    2 ≤ Laps.inComponentChildren G C.1 R p → ∀ S : V, G.mult R p S ≠ 0 →
      Laps.IsExitFree G S → ¬ Relation.ReflTransGen (IsExitFreeStep G) S R

open Classical in
/-- **The forced stays of a component in a labelled derivation**: the number of applications in a
derivation of the decorated skeleton at a forced-stay copy of `C` (`IsForcedStayAt`: an exit rule of
`C` carrying a positive remaining count). -/
noncomputable def forcedStayCount {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (C : Finset V) {x : Σ _ : V, σ.Label}
    (u : σ.replicate.Derivation x) : ℕ :=
  Multiset.card (u.uses.filter fun q => IsForcedStayAt σ C q.1)

/-- **Every forced prefix carries at most `R_C` forced stays**: every labelled derivation of
positive likelihood under the rows `σ.rows P`, rooted at a rule `T` of a cyclic component `C` with
an entry label (`σ.entryFactor T v ≠ 0`), has at most `R C` forced stays of `C`. -/
def IsForcedStayBound {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (R : G.CycComponent → ℕ) : Prop :=
  ∀ (C : G.CycComponent) (T : V), T ∈ C.1 → ∀ v : σ.Label, σ.entryFactor T v ≠ 0 →
    ∀ u : σ.replicate.Derivation ⟨T, v⟩, u.prob (σ.rows P) ≠ 0 → forcedStayCount σ C.1 u ≤ R C

open Classical in
/-- **The least stays-mass of an exit rule** `π_C`: the least, over the exit rules `R` of `C`
(`Laps.IsCyclicExitRule`), of the mass the caller's row `P R` puts on the stays
(`Condensation.IsStay`). JUNK VALUE `0` (the infimum over an empty type in `ℝ`) when `C` has no
exit rule; then `ln(1/π_C)` reads `0`. -/
noncomputable def leastExitRuleStayMass {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)
    (P : G.ProdFun) (C : Finset V) : ℝ :=
  ⨅ R : {R : V // R ∈ C ∧ Laps.IsCyclicExitRule G R},
    ∑ p ∈ Finset.univ.filter (fun q => Condensation.IsStay G R.1 q), P R.1 p

open Classical in
/-- **The switch term** `S_sw`: `0` at `sw = off`; at `sw = on`, the sum, over the rules `R`
reachable from `s` (`Condensation.downClosure`) whose component is acyclic and from which a cyclic
component is reachable, of `ln` of one over the caller's mass on the productions kept at a labelled
node (`σ.keptSet R (0, true)`: the productions with a child from which a cyclic component is
reachable). JUNK VALUE: a rule whose kept productions carry mass `0` enters as `0`. -/
noncomputable def switchTerm {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (s : V) : ℝ :=
  if σ.switch then
    ∑ R ∈ (Condensation.downClosure G s).filter
        (fun R => Condensation.IsAcyclicComponent G R ∧ ¬ Condensation.IsAcyclicBelow G R),
      Real.log (1 / ∑ p ∈ σ.keptSet R ((0 : Fin (σ.bound + 1)), true), P R p)
  else 0

/-- **The forced-stay density exponent** `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw`, the sum over the
cyclic components `C`, `K` the bound on the entries into a component, `R_C` the bound on the forced
stays per entry, `π_C` the least stays-mass of an exit rule of `C` (`leastExitRuleStayMass`) and
`S_sw` the switch term (`switchTerm`). JUNK VALUE: a component with `π_C = 0` enters as `0`. -/
noncomputable def forcedStayDensityExponent {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (σ : Laps.DecoratedSkeleton G) (P : G.ProdFun) (s : V) (K : ℕ)
    (R : G.CycComponent → ℕ) : ℝ :=
  ∑ C : G.CycComponent, (K : ℝ) * (R C : ℝ) * Real.log (1 / leastExitRuleStayMass G P C.1)
      + switchTerm σ P s

end Laps

end PricedGrammars
