/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeBiasedShares
public import PricedGrammars.Pricing.SizeTiltLimitMiddle

/-!
# Maximal critical components, wall directions and wall shares

A critical component of a table `Q` is a cyclic component whose block of the mean matrix has radius
one (`Skeleton.IsCriticalComponent`). This module names what the limits of share vectors at a rule
`R` read when critical components are reachable from it: which of them are maximal for `R`, the
direction `y` that the one maximal component gives, and the share of a production in a direction.

## Main definitions

* `Skeleton.ReachesRule`, `Skeleton.ReachesComponent` — a rule, or some rule of a set of rules, is
  reachable from `R`.
* `Skeleton.IsMaximalCritical`, `Skeleton.IsUniqueMaximalCritical` — a critical component reachable
  from `R` that no other such component reaches; the only one.
* `Skeleton.IsWallDirection` — a wall direction at `R` for a component `C`.
* `Skeleton.wallShare` — the share `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`.

## Main results

* `Skeleton.not_reachesCritical_iff` — a rule reaches no critical component exactly when every
  critical component is out of its reach. The module is otherwise definitions.

## Modeling decisions

* Reachability is the reflexive-transitive closure of the reference relation: a rule reaches itself.
* Components, reachability and mean matrices are those of the skeleton given; on the cut arm that
  skeleton is `G.cutIf true`.
* A wall direction is described by the equations it solves, at the rules reachable from `R` only.
* `wallShare` reads the table `Q` and forms no row.

## Scope

* A finite skeleton. That a wall direction exists, and that shares converge to the wall share, are
  not treated here.
* `wallShare` is `0` where `y(R) = 0`, by the convention for division.

## Tags

critical component, wall direction, size-biased shares
-/

@[expose] public section

open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `T` is reachable from `R` in the dependency graph of `G`, `R` itself included: the
reflexive-transitive closure of `Condensation.Refs`. It is the reach `G.Reach R T`, by
`Skeleton.reach_iff_reflTransGen_refs`. -/
def ReachesRule (G : Skeleton V) (R T : V) : Prop :=
  Relation.ReflTransGen (Condensation.Refs G) R T

/-- A set of rules `C` is reachable from `R`: some rule of `C` is. See also `Skeleton.ReachesSet`,
which asks for a rule of `C` in the reflexive down-closure of `R`. -/
def ReachesComponent (G : Skeleton V) (R : V) (C : Finset V) : Prop :=
  ∃ T ∈ C, ReachesRule G R T

/-- A critical component `C` of `Q` reachable from `R` is **maximal for `R`**: no other critical
component of `Q` reachable from `R` reaches `C`. -/
def IsMaximalCritical (G : Skeleton V) (Q : G.ProdFun) (R : V) (C : Finset V) : Prop :=
  IsCriticalComponent G Q C ∧ ReachesComponent G R C ∧
    ∀ C', IsCriticalComponent G Q C' → ReachesComponent G R C' → C' ≠ C →
      ¬ ∃ T ∈ C', ReachesComponent G T C

/-- Exactly one critical component of `Q`, namely `C`, is maximal for `R`. -/
def IsUniqueMaximalCritical (G : Skeleton V) (Q : G.ProdFun) (R : V) (C : Finset V) : Prop :=
  IsMaximalCritical G Q R C ∧ ∀ C', IsMaximalCritical G Q R C' → C' = C

/-- **A wall direction** `y` at a rule `R` for a component `C`: a right Perron vector of the block
of the mean matrix `M_Q` on `C`; zero at the rules reachable from `R` from which `C` is not
reachable; and `y = M_Q y` at the other rules reachable from `R`, outside `C`, from which `C` is
reachable. -/
def IsWallDirection (G : Skeleton V) (Q : G.ProdFun) (C : Finset V) (R : V) (y : V → ℝ) :
    Prop :=
  G.IsRightPerronVectorOn Q C y ∧
    (∀ T, ReachesRule G R T → ¬ ReachesComponent G T C → y T = 0) ∧
    ∀ T, ReachesRule G R T → ReachesComponent G T C → T ∉ C → y T = (G.meanMatrix Q *ᵥ y) T

/-- **The wall share** of the production `p` of `R` in the direction `y`:
`n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`. JUNK VALUE: `0` where `y(R) = 0`. -/
noncomputable def wallShare (G : Skeleton V) (Q : G.ProdFun) (y : V → ℝ) (R : V)
    (p : G.Production R) : ℝ :=
  G.n R * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) / y R

/-- A rule reaches no critical component exactly when every critical component is out of its
reach. -/
theorem not_reachesCritical_iff {G : Skeleton V} {Q : G.ProdFun} {R : V} :
    ¬ ReachesCritical G Q R ↔ ∀ C, IsCriticalComponent G Q C → ¬ ReachesComponent G R C := by
  simp only [ReachesCritical, ReachesComponent, ReachesRule, not_exists, not_and]

end Skeleton

end PricedGrammars
