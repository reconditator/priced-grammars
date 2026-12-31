/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.SizeTiltLimitExistence
import PricedGrammars.Pricing.SizeTiltLimitCutSkeleton

/-!
# The wall of the size tilt is the radius at the start

When every rule is reachable from `s`, the least radius of convergence of the size series over
the rules is the radius of the series from `s`, so a safe law's size tilt reaches the wall
`tiltWall` exactly when the parameter reaches `x_P`.

## Main results

* `Skeleton.tiltWall_eq_sizeWall` — `tiltWall Q = sizeWall Q s` at a positive law on a productive
  skeleton all of whose rules are reachable from `s`.
* `Skeleton.exists_tendsto_chartInv_cutIf_sizeTiltRows_safe` — the shares read on either arm from
  the size tilts of a safe law converge as the parameter reaches the radius `x_P`, whether or not
  the size series diverges there.

## Modeling decisions

* "Safe" is proper, strictly positive and subcritical (the library's `IsSubcriticalLaw`); `x_P` is
  `sizeWall P s`.

## Scope

A positive charge, a finite productive skeleton; reachability of every rule from `s` is used only
for the equality of the walls.

## Tags

size tilt, wall, radius of convergence, safe law
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The wall is the radius at the start.** At a strictly positive law on a productive skeleton
all of whose rules are reachable from `s`, the least radius of convergence over the rules is the
radius from `s`. -/
theorem tiltWall_eq_sizeWall (hprod : G.Productive) {Q : G.ProdFun} (hpos : G.IsPositiveLaw Q)
    {s : V} (hs : G.IsPreconditioned s) : G.tiltWall Q = G.sizeWall Q s := by
  refine le_antisymm (iInf_le _ s) (le_iInf fun R => ?_)
  unfold sizeWall
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun hfin => ?_
  refine ofReal_le_sizeWall hx ?_
  have hR := hs R
  induction hR with
  | refl => exact hfin
  | step _ p _ hm ih => exact BranchingGap.sizeTransform_ne_top_of_mult hprod hpos hx p hm ih

/-- **The shares read from the size tilts of a safe law converge at the radius**, on either arm.
Let `G` be admissible at `s` with charge `γ` and `P` safe. At every rule and production the share
read on `G.cutIf cut` from the size tilt of `P` has a limit as `x ↑ x_P` when `x_P < ∞`, and as
`x → ∞` when `x_P = ∞`, where `x_P` is the radius of convergence of the size series from `s`. -/
theorem exists_tendsto_chartInv_cutIf_sizeTiltRows_safe {s : V} {γ P : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (hsub : G.IsSubcriticalLaw P) (R : V) (p : G.Production R) :
    (∀ w : ℝ, G.sizeWall P s = ENNReal.ofReal w →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p) (𝓝[<] w)
        (𝓝 L)) ∧
    (G.sizeWall P s = ⊤ →
      ∃ L, Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows P x) R p) atTop (𝓝 L)) := by
  have hwall := tiltWall_eq_sizeWall hadm.productive hpos hadm.preconditioned
  have hρ : (G.meanMatrix P).realRadius ≤ 1 := ((Matrix.realRadius_lt_one_iff _).2 hsub).le
  have := exists_tendsto_chartInv_cutIf_sizeTiltRows cut hadm.productive
    (fun R p => hadm.charge_pos R p) hP hpos hρ R p
  rwa [hwall] at this

end Skeleton

end PricedGrammars

end
