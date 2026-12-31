/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.PointingTable
public import PricedGrammars.Countable.WeightTable
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Pointing through the labelled-copy door

On a productive countable skeleton with a charge floor, at a share profile `sp` with output
`P = P_sp`, the pointing table of `P` (`CountableSkeleton.LabeledCopy.pointingTable`) has a finite,
nonzero tree total at the root of the rooted labelled copy. Its narrowed live part from the fresh
start is therefore a countable skeleton, productive and preconditioned there; the named law of the
table on it reads the conditioned rows of the table, is strictly positive and finishes; and at
every charge of the narrowed part with a charge floor under which the named law has finite
expected charge,
exactly one exact share profile prices to the named law: its exact read-off, the countable form of
the door share vector.

## Main results

* `CountableSkeleton.LabeledCopy.pointingTable_door_narrowPart` — the statement above, on the
  narrowed live part (`CountableSkeleton.narrowPart`): the tree total of the pointing table at the
  root is nonzero and finite, and the narrowed part drops no live copy.

## Modeling decisions

* **The charge on the live part** is any charge `γL` of the live part with a charge floor; the
  charge that keeps `γ` on the copied productions and puts a positive charge on the fresh start's
  production is one of them when it has a floor.
* **The size-weighted total** of the table is not a hypothesis: the named law finishes because its
  tree totals are finite, and finite expected charge on the live part is assumed where it is used.
* **The narrowed live part.** `pointingTable_door_narrowPart` reads the narrowed live part, which
  needs only the root's tree total nonzero and finite, and states that the narrowed part drops no
  live copy (every live copy is kept).
* **Nothing is formed or installed**: every object is a reading of the pricing output; the exact
  profile pricing the named law is a theorem about the chart of the live part.

## Scope

Finite expected charge of the named law on the live part is a hypothesis; it is not derived from
moments of `P`. The draw law (the push-forward of the named law under forgetting) is not treated
here.

## Tags

pointing, labelled-copy door, live part, named law, exact profile, door share vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LabeledCopy

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-- **The pointing table through the labelled-copy door, on the narrowed part**: on a productive
skeleton with a charge floor, at a share profile `sp` with output `P = P_sp`, the tree total of the
pointing table of `P` at the root is nonzero and finite, and the narrowed live part of the table
from the root drops no live copy; the narrowed part is productive and preconditioned at the root;
the named law on it reads the conditioned rows of the table, is strictly positive and finishes;
and at every charge of the narrowed part with a charge floor under which that named law has finite
expected charge, exactly one exact share profile prices to it, its exact read-off. -/
theorem pointingTable_door_narrowPart (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (s : V) :
    ∃ (hs : (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) none ≠ 0)
      (hs' : (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) none ≠ ⊤),
      (∀ x, (rootedCopy G (fun _ => Bool) s).IsLive (pointingTable G (G.chart γ m) γ s) none x →
        CountableSkeleton.IsKept (pointingTable G (G.chart γ m) γ s) none x) ∧
      (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s) none
          hs).Productive ∧
        (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s) none
          hs).IsPreconditioned ((rootedCopy G (fun _ => Bool) s).liveStart
            ((rootedCopy G (fun _ => Bool) s).productiveTable (pointingTable G (G.chart γ m) γ s))
            none) ∧
        (∀ x p, (narrowLaw (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s)
            none hs hs').rows x p =
          (rootedCopy G (fun _ => Bool) s).extinctionDualRows
            (pointingTable G (G.chart γ m) γ s) x.1 p.1) ∧
        IsPositiveLaw (narrowLaw (rootedCopy G (fun _ => Bool) s)
          (pointingTable G (G.chart γ m) γ s) none hs hs') ∧
        (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s) none
          hs).IsFinishing (narrowLaw (rootedCopy G (fun _ => Bool) s)
            (pointingTable G (G.chart γ m) γ s) none hs hs').rows ∧
        ∀ γL : ∀ x, (narrowPart (rootedCopy G (fun _ => Bool) s)
            (pointingTable G (G.chart γ m) γ s) none hs).Production x → ℝ≥0,
          (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s) none
            hs).HasChargeFloor γL →
          (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s) none
            hs).HasFiniteExpectedCharge γL (narrowLaw (rootedCopy G (fun _ => Bool) s)
              (pointingTable G (G.chart γ m) γ s) none hs hs').rows →
          ∀ m', ((narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s)
                none hs).IsShareProfile m' ∧
              (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s)
                none hs).IsExactProfile γL m' ∧
              (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s)
                none hs).chart γL m' = (narrowLaw (rootedCopy G (fun _ => Bool) s)
                  (pointingTable G (G.chart γ m) γ s) none hs hs').rows) ↔
            m' = (narrowPart (rootedCopy G (fun _ => Bool) s) (pointingTable G (G.chart γ m) γ s)
              none hs).chartInv γL (narrowLaw (rootedCopy G (fun _ => Bool) s)
                (pointingTable G (G.chart γ m) γ s) none hs hs') := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  have hfin : G.IsFinishing hx.pricedLaw.rows :=
    isFinishing_of_hasFiniteExpectedSize hx.pricedLaw
      (hx.hasFiniteExpectedSize_pricingOutput hms hfl)
  have h0 := extinctionVector_pointingTable_ne_zero hfl.hasPerRuleChargeFloor.isPositiveCharge
    hx.pricedLaw s hfin
  have htop := extinctionVector_pointingTable_ne_top hx.pricedLaw s hfin
    (hx.hasFiniteExpectedCharge_pricingOutput hms)
  obtain ⟨hprod, hpre, hpos, hfinL, hdoor⟩ := door_narrowLaw _ none (h0 none) (htop none)
  exact ⟨h0 none, htop none, ((h0_iff _ none).mp fun x _ => h0 x).2, hprod, hpre,
    narrowLaw_rows_apply _ none (h0 none) (htop none), hpos, hfinL, hdoor⟩

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
