/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
public import PricedGrammars.Countable.Components
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stays, exits and the stay row at rules with countably many productions

A production of a rule `R` of a countable skeleton is a *stay* when it references a rule that
reaches back to `R` (a rule of `R`'s component), and an *exit* otherwise. A rule is an *exit rule*
when it has an exit and *exit-free* when every production is a stay. The *stay row* of a row
function `Q` at `R` is `Q`'s row restricted to the stays of `R` and divided by their total mass
(the forced stay of Laps reads it at the exit rules of a cyclic component); it is the zero row
where the stays carry no mass, and the rows may be countable.

## Main definitions

* `CountableSkeleton.IsStay`, `CountableSkeleton.IsExit` — stays and exits.
* `CountableSkeleton.IsExitRule`, `CountableSkeleton.IsExitFree` — a rule with an exit; a rule
  all of whose productions are stays.
* `CountableSkeleton.stayMass`, `CountableSkeleton.stayRow` — the mass of the stays of a row and
  the row conditioned on the stays.

## Main results

* `CountableSkeleton.isStay_iff_exists_mem_component` — a stay references a rule of its rule's
  component.
* `CountableSkeleton.stayRow_of_not_isStay`, `CountableSkeleton.stayRow_of_isStay` — the stay
  row vanishes off the stays and is `Q(p|R)/Q(stays|R)` on them.
* `CountableSkeleton.tsum_stayRow` — the stay row sums to one where the stays carry a positive
  finite mass; `CountableSkeleton.stayRow_eq_zero_of_stayMass_eq_zero` — it is the zero row where
  they carry none.
* `CountableSkeleton.stayRow_le_one` — every entry of the stay row is at most one where the stay
  mass is finite.

## Modeling decisions

* **Stays by reach.** A stay references some `S` with `S` reaching `R`; since `R` reaches `S`
  through the production, `S` lies in `R`'s component (`CountableSkeleton.component`). A rule of
  an acyclic component has no stay.
* **Values in `[0, ∞]`.** Row functions are `ℝ≥0∞`-valued as the countable layer's laws are.
* **The conditional at zero mass is the zero row** (`0 / 0 = 0`); the finite library's
  `Laps.stayRow` puts the uniform row there, which has no countable form.

## Scope

Only the definitions and their row facts. Nothing is said about a law that draws the stay row
(Laps' forced law) or about its finishing; the link to the blocks of an inlining is a separate
statement.

## Tags

countable skeleton, stay, exit, exit rule, stay row, conditional row, Laps
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **A stay**: a production of `R` referencing a rule that reaches `R`, i.e. a rule of `R`'s
component. -/
def IsStay {R : V} (p : G.Production R) : Prop := ∃ S, G.mult R p S ≠ 0 ∧ G.Reach S R

/-- **An exit**: a production that is not a stay; it references no rule of its rule's component.
-/
def IsExit {R : V} (p : G.Production R) : Prop := ¬ G.IsStay p

/-- **An exit rule**: a rule with at least one exit. -/
def IsExitRule (R : V) : Prop := ∃ p : G.Production R, G.IsExit p

/-- **An exit-free rule**: every production is a stay. -/
def IsExitFree (R : V) : Prop := ∀ p : G.Production R, G.IsStay p

/-- **The stay mass** of a row function at `R`: the total of its row over the stays of `R`. -/
def stayMass (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, {p : G.Production R | G.IsStay p}.indicator (Q R) p

/-- **The stay row** of a row function `Q` at `R`: `Q(p|R)` divided by the stay mass on the stays of
`R`, zero on the exits; the zero row where the stays carry no mass or an infinite mass. -/
def stayRow (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) : ℝ≥0∞ :=
  {p : G.Production R | G.IsStay p}.indicator (Q R) p / G.stayMass Q R

variable {G}

/-- A production is a stay exactly when it references a rule of its rule's component. -/
theorem isStay_iff_exists_mem_component {R : V} (p : G.Production R) :
    G.IsStay p ↔ ∃ S, G.mult R p S ≠ 0 ∧ S ∈ G.component R := by
  refine exists_congr fun S => and_congr_right fun hS => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  exact Relation.ReflTransGen.single ⟨p, hS⟩

/-- An exit rule is not exit-free. -/
theorem IsExitRule.not_isExitFree {R : V} (h : G.IsExitRule R) : ¬ G.IsExitFree R :=
  fun hf => h.elim fun p hp => hp (hf p)

/-- The stay row vanishes at an exit. -/
theorem stayRow_of_not_isStay (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} {p : G.Production R}
    (hp : ¬ G.IsStay p) : G.stayRow Q R p = 0 := by
  rw [stayRow, Set.indicator_of_notMem (show p ∉ {p | G.IsStay p} from hp), ENNReal.zero_div]

/-- The stay row at a stay is `Q(p|R)` over the stay mass. -/
theorem stayRow_of_isStay (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} {p : G.Production R}
    (hp : G.IsStay p) : G.stayRow Q R p = Q R p / G.stayMass Q R := by
  rw [stayRow, Set.indicator_of_mem (show p ∈ {p | G.IsStay p} from hp)]

/-- **The stay row is the zero row where the stays carry no mass.** -/
theorem stayRow_eq_zero_of_stayMass_eq_zero (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (h : G.stayMass Q R = 0) (p : G.Production R) : G.stayRow Q R p = 0 := by
  rw [stayRow]
  rw [stayMass, ENNReal.tsum_eq_zero] at h
  rw [h p, ENNReal.zero_div]

/-- **The stay row sums to one** where the stays carry a positive finite mass. -/
theorem tsum_stayRow (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (h0 : G.stayMass Q R ≠ 0)
    (htop : G.stayMass Q R ≠ ⊤) : ∑' p, G.stayRow Q R p = 1 := by
  simp only [stayRow, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← stayMass, ENNReal.mul_inv_cancel h0 htop]

/-- Every entry of the stay row is at most one where the stay mass is finite. -/
theorem stayRow_le_one (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} (htop : G.stayMass Q R ≠ ⊤)
    (p : G.Production R) : G.stayRow Q R p ≤ 1 := by
  by_cases h0 : G.stayMass Q R = 0
  · rw [stayRow_eq_zero_of_stayMass_eq_zero Q h0]
    exact zero_le_one
  · rw [← tsum_stayRow Q h0 htop]
    exact ENNReal.le_tsum p

end CountableSkeleton

end PricedGrammars

end
