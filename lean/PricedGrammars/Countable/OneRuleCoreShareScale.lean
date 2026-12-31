/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Countable.InliningResolvent
import PricedGrammars.Countable.InliningShareScale

/-!
# A core rule's share scale at a one-rule core rule set

At a one-rule core rule set `{o}`, the first-entrance mean `M^{{o}}(o, o)` is the first-return mass
`frm_o` of the priced law, so the share scale identity on the inlined grammar reads
`ms^{{o}}_o·x(o) = d^{{o}}(o) + frm_o·x(o)`. The expected charge of the piece is positive at a
positive charge, so, at a closed share profile and a solved charge whose priced law has row mass one
at `{o}`, the core rule's share scale lies strictly above the first-return mass, and at most one.

## Main results

* `CountableSkeleton.firstReturnMass_lt_coreShareScale_le_one` — positive charge, closed share
  profile, solved charge whose priced law has row mass one at `{o}`:
  `frm_o < ms^{{o}}_o ≤ 1`.

## Modeling decisions

* **The first-return mass** is `CountableSkeleton.firstReturnMass` of the pricing output at `o`,
  identified with `M^{{o}}(o, o)` by `NonnegKernel.firstEntranceKernel_singleton_apply_self`.
* **Row mass one at `{o}` as a hypothesis**: on a productive skeleton, under a charge floor, at a
  share profile's least fixed point it holds
  (`CountableSkeleton.rowMass_pricingOutput_chargedLfp_eq_one`); neither the floor nor productivity
  is read.

## Scope

Only the one-rule core rule set is treated; at a larger core rule set the core rules' share
scales are not compared here.

## Tags

countable skeleton, core rule set, share scale, first-return mass
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **At a one-rule core rule set the core rule's share scale lies in `(frm_o, 1]`**: at a
positive charge, a closed share profile and a solved charge `x` whose priced law has row mass one
at `{o}`, the first-return mass of the priced law at `o` is strictly below the core rule's share
scale, which is at most one. -/
theorem firstReturnMass_lt_coreShareScale_le_one {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hx : G.IsSolvedCharge γ m x) (o : V)
    (hrm : ∀ R : ({o} : Set V), G.rowMass (G.pricingOutput γ m x) {o} R = 1) :
    G.firstReturnMass (G.pricingOutput γ m x) o <
        G.coreShareScale γ m x {o} ⟨o, Set.mem_singleton o⟩ ∧
      G.coreShareScale γ m x {o} ⟨o, Set.mem_singleton o⟩ ≤ 1 := by
  set P := G.pricingOutput γ m x
  set R₀ : ({o} : Set V) := ⟨o, Set.mem_singleton o⟩
  have hle := coreShareScale_le_one {o} hγ hm hx hrm R₀
  refine ⟨?_, hle⟩
  have hid := coreShareScale_mul_eq {o} hx hrm R₀
  -- the first-entrance mean at `o` is the first-return mass
  have hfe : ((G.meanMatrix P).firstEntranceKernel {o} • fun S : ({o} : Set V) => x S) R₀ =
      G.firstReturnMass P o * x o := by
    rw [NonnegKernel.smul_apply, tsum_eq_single R₀ fun S hS => absurd (Subsingleton.elim S R₀) hS,
      NonnegKernel.firstEntranceKernel_singleton_apply_self, firstReturnMass_eq]
  rw [hfe] at hid
  have hd : 0 < G.pieceExpectedCharge γ P {o} R₀ :=
    (chargePerNode_pos hγ hx.pricedLaw o).trans_le (by
      rw [hx.pricedLaw_rows]; exact chargePerNode_le_pieceExpectedCharge {o} _ R₀)
  have hfin : G.firstReturnMass P o * x o ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
      (hx.ne_top o)) (le_add_self.trans_eq hid.symm)
  have hlt : G.firstReturnMass P o * x o < G.coreShareScale γ m x {o} R₀ * x o := by
    rw [hid]
    exact (ENNReal.lt_add_right hfin hd.ne').trans_eq (add_comm _ _)
  exact (ENNReal.mul_lt_mul_iff_left (hx.pos o).ne' (hx.ne_top o)).mp hlt

end CountableSkeleton

end PricedGrammars

end
