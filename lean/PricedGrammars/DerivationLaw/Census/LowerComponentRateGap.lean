/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DominantComponentPressure
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# A uniform gap below a lowest dominant cyclic component

A cyclic component is **dominant** from a start when the start reaches it and its growth rate is the
growth rate from the start; it is **lowest dominant** when no cyclic component strictly below it in
the condensation is dominant as well. This file reads off the quantitative content of "lowest": the
growth rate of every cyclic component strictly below such a component is *strictly* smaller than the
growth rate from the start, and — the finitely many components being finitely many — one value
bounds them all at once, strictly below the growth rate from the start.

The cap is then transported to rules: a rule reached from a rule of the component but lying outside
the component has growth rate at most the cap. This is the form a renewal argument inside the
component consumes, where the pieces hanging off the component must be shown to carry a strictly
smaller rate.

## Main definitions

* `Skeleton.belowCap` — a value bounding the growth rate of every cyclic component strictly
  below a given component, obtained as a finite supremum over the components.

## Main results

* `Skeleton.reach_of_cycBelow` — a component below a component the start reaches is itself
  reached from the start.
* `Skeleton.componentPressure_lt_of_cycBelow` — at a lowest dominant component, at strictly positive
  rows on a skeleton where every rule has a complete derivation, every cyclic component strictly
  below it has growth rate strictly smaller than the growth rate from the start.
* `Skeleton.belowCap_lt` — under the same hypotheses, the cap is strictly below the growth rate from
  the start where that rate is above the bottom value.
* `Skeleton.le_belowCap_of_not_mem` — a rule reached from a rule of the component but outside the
  component has growth rate at most the cap, under the same hypotheses on the rows and the skeleton.

## Modeling decisions

* **Pricing coordinates.** Nothing here forms, reweights or normalises a law: the rows are the
  caller's, the only hypothesis on them is strict positivity, and the growth rates are those of the
  given rows. No probability row is touched.
* **Branching components are not excluded.** Nothing here reads the number of references a
  production keeps inside its own component, and no period of the dependency graph is read or
  imported. The cap is a supremum of component growth rates, which count the finished branches
  hanging off a path.
* **The cap is a finite supremum, with the bottom value at the components that are not below.** The
  cyclic components form a finite type, so the supremum is over a `Finset`; a component that is not
  strictly below contributes the bottom value, which is harmless because the growth rate from the
  start is above the bottom value under the stated hypothesis.
* **Strictness comes from lowest dominance and from nothing else.** The proof uses only that the
  component is dominant, that the components below are reached from the start, and that the growth
  rate from the start is the supremum of the component growth rates it reaches.

## Scope

Not proved here: that a lowest dominant component exists (proved elsewhere), that it is unique — two
incomparable ones may both be lowest; anything about the strata at a single size, about completed
returns, spans, occupied residues or convergence along a set of sizes; any closed form for the cap.
The cap is not claimed to be attained, and no witness grammar is built.

## Tags

cyclic component, condensation, dominant component, growth rate, uniform gap
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A component below a component the start reaches is itself reached from the start.** -/
theorem reach_of_cycBelow {s : V} {C D : G.CycComponent} (hD : G.CycBelow D C)
    (hC : ∃ R ∈ C.1, R ∈ Condensation.downClosure G s) : ∃ S ∈ D.1, S ∈ Condensation.downClosure G s
        := by
  obtain ⟨R, hRC, hRs⟩ := hC
  obtain ⟨R', hR'C, S, hSD, hbelow⟩ := hD
  refine ⟨S, hSD, ?_⟩
  have hRR' : R = R' ∨ Condensation.ReachByStep G R R' :=
    Or.inr (PoweredComponent.reach_of_mem_cycComponents C.2 hRC hR'C)
  have hR'S : Condensation.ReachByStep G R' S := hbelow.1
  have hRS : Condensation.ReachByStep G R S := by
    rcases hRR' with rfl | h
    · exact hR'S
    · exact h.trans hR'S
  rcases (mem_downClosure G s R).mp hRs with rfl | hsR
  · exact (mem_downClosure G _ S).mpr (Or.inr hRS)
  · exact (mem_downClosure G s S).mpr (Or.inr (hsR.trans hRS))

/-- **At a lowest dominant component the components strictly below it drop strictly.** Such a
component is reached from the start, so its growth rate is at most the growth rate from the start;
were it equal, the component would be dominant too, contradicting lowest dominance. Here `Q` is
strictly positive and every rule has a complete derivation. -/
theorem componentPressure_lt_of_cycBelow {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (habs : G.Absorbing) {s : V} {C : G.CycComponent} {β : ℝ}
    (hC : G.IsLowestDominantComponent Q s C β) {D : G.CycComponent} (hD : G.CycBelow D C) :
    G.componentPressure Q D β < G.pressure Q s β := by
  have hreach : ∃ S ∈ D.1, S ∈ Condensation.downClosure G s := reach_of_cycBelow hD hC.1.1
  have hle : G.componentPressure Q D β ≤ G.pressure Q s β := by
    rw [pressure_eq_iSup_componentPressure hQ habs s β]
    exact le_iSup₂ (f := fun E (_ : E ∈ {E : G.CycComponent | ∃ R ∈ E.1, R ∈
        Condensation.downClosure G s}) =>
      G.componentPressure Q E β) D hreach
  exact lt_of_le_of_ne hle fun heq => hC.2 D hD ⟨hreach, heq⟩

open Classical in
/-- **A uniform gap below a component**: a value bounding the growth rate of every cyclic component
strictly below `C`, read as a finite supremum over the cyclic components with the bottom value at
the components that are not strictly below. -/
noncomputable def belowCap (Q : G.ProdFun) (C : G.CycComponent) (β : ℝ) : EReal :=
  Finset.univ.sup fun D : G.CycComponent => if G.CycBelow D C then G.componentPressure Q D β else ⊥

/-- **The gap is strict**: at a lowest dominant component whose growth rate from the start is above
the bottom value, the cap is strictly below that growth rate. Here `Q` is strictly positive and
every rule has a complete derivation. -/
theorem belowCap_lt {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing)
    {s : V} {C : G.CycComponent} {β : ℝ}
    (hC : G.IsLowestDominantComponent Q s C β) (hbot : G.pressure Q s β ≠ ⊥) :
    belowCap Q C β < G.pressure Q s β := by
  classical
  have hpos : (⊥ : EReal) < G.pressure Q s β := lt_of_le_of_ne bot_le (Ne.symm hbot)
  refine (Finset.sup_lt_iff hpos).mpr fun D _ => ?_
  by_cases h : G.CycBelow D C
  · simpa [h] using componentPressure_lt_of_cycBelow hQ habs hC h
  · simpa [h] using hpos

open Classical in
/-- **A rule reached from the component but lying outside it is under the cap.** Every cyclic
component that rule reaches is reached from the component and misses it, hence is strictly below it.
Here `Q` is strictly positive and every rule has a complete derivation. -/
theorem le_belowCap_of_not_mem {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) (habs : G.Absorbing)
    {C : G.CycComponent} {X Z : V} (hX : X ∈ C.1)
    (hreach : Condensation.ReachByStep G X Z) (hZ : Z ∉ C.1) (β : ℝ) :
    G.pressure Q Z β ≤ belowCap Q C β := by
  rw [pressure_eq_iSup_componentPressure hQ habs Z β]
  refine iSup₂_le fun E hE => ?_
  obtain ⟨U, hUE, hUZ⟩ := hE
  have hXU : Condensation.ReachByStep G X U := by
    rcases (mem_downClosure G Z U).mp hUZ with rfl | h
    · exact hreach
    · exact hreach.trans h
  have hcompX : Condensation.component G X = C.1 :=
    CensusShape.component_eq_of_mem_cycComponents C.2 hX
  have hUC : U ∉ C.1 := by
    intro hUC
    rcases (mem_downClosure G Z U).mp hUZ with rfl | hZU
    · exact hZ hUC
    · refine hZ ?_
      rw [← hcompX] at hUC ⊢
      exact Condensation.mem_component_of_reach_of_reach G (Condensation.mem_component_self G X) hUC
        hreach hZU
  have hbelow : G.CycBelow E C := ⟨X, hX, U, hUE, hXU, by rw [hcompX]; exact hUC⟩
  calc G.componentPressure Q E β
      = (if G.CycBelow E C then G.componentPressure Q E β else ⊥) := (if_pos hbelow).symm
    _ ≤ belowCap Q C β := Finset.le_sup (f := fun D : G.CycComponent =>
        if G.CycBelow D C then G.componentPressure Q D β else ⊥) (Finset.mem_univ E)

end Skeleton

end PricedGrammars
