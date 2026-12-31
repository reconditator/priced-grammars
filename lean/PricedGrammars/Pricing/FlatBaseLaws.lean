/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning

/-!
# The pricing output of the Boltzmann share vector is a proper, positive, subcritical law

The Boltzmann share vector from a start `s` is the share vector the chart reads off, at the unit
charge, the size-tilted rows at the tuned parameter `x_U`. The tuned parameter lies strictly below
the radius of convergence of the counting series from `s` (infinite when the derivations from `s`
are finitely many); there the size-tilted rows are proper, strictly positive and subcritical, so
pricing undoes reading off: pricing the Boltzmann share vector at the unit charge returns exactly
the size-tilted rows. In particular the pricing output is proper, strictly positive and subcritical,
with no hypothesis on the output itself.

## Main results

* `Skeleton.chart_boltzmannShares_laws` — on a productive grammar preconditioned
  at `s`, the pricing output of the Boltzmann share vector at the unit charge is proper, strictly
  positive and subcritical; `laws_of_eq_chart_boltzmannShares` for any rows equal to it. The
  identity of that output with the size-tilted law at the tuned parameter is
  `Skeleton.chart_unitCharge_boltzmannShares`.

## Modeling decisions

* **Admissible grammars.** Productive, preconditioned at `s`; the unit charge is
  positive on every production.
* **Laws named, not built.** The law is the pricing output (`chart`) of a share vector. The identity
  with the size-tilted rows is a fact about that output.

## Scope

Only the unit charge is treated. The results hold whether or not a cyclic component lies below the
start; no statement here describes the counting series at its radius of convergence.

## Tags

Boltzmann share vector, chart, size tilt, proper law, subcritical law
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The pricing output of the Boltzmann share vector is proper, positive and subcritical.** On a
productive grammar preconditioned at `s`, the chart at the unit charge of the Boltzmann
share vector is a proper, strictly positive, subcritical law. -/
theorem chart_boltzmannShares_laws (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) :
    G.IsProperLaw (G.chart G.unitCharge (G.boltzmannShares s)) ∧
    G.IsPositiveLaw (G.chart G.unitCharge (G.boltzmannShares s)) ∧
    G.IsSubcriticalLaw (G.chart G.unitCharge (G.boltzmannShares s)) := by
  obtain ⟨hprop, hpos, hsub⟩ := sizeTiltRows_boltzmannParameter_safe hG hpre
  rw [chart_unitCharge_boltzmannShares hG hpre]
  exact ⟨hprop, hpos, hsub⟩

/-- **Rows priced from the Boltzmann share vector are proper, positive and subcritical.** On a
productive grammar preconditioned at `s`, any rows `P` equal to the chart at the unit
charge of the Boltzmann share vector are a proper, strictly positive, subcritical law. -/
theorem laws_of_eq_chart_boltzmannShares (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hflat : P = G.chart G.unitCharge (G.boltzmannShares s)) :
    G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P := by
  subst hflat
  exact chart_boltzmannShares_laws hG hpre

end Skeleton

end PricedGrammars
