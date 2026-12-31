/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar

/-!
# The readout of a priced grammar, and the re-charge `γ̄·exp h`

Two small objects on any skeleton `G`. A *readout* `SolvedChargeReadout G` bundles what a pricing
puts on `G`: its charge, its shares, its solved charges per rule and its solved charges per
production — and no probability row. The *re-charge* `rechargedCharge γ̄ h` multiplies a charge
`γ̄` production by production by `exp h` for a real vector `h` on the productions; it is again a
charge, and positive when `γ̄` is.

## Main definitions

* `PricingReadout.SolvedChargeReadout` — a charge, shares, solved charges per rule and per
  production (no rows).
* `Recharge.rechargedCharge` — `γ̄·exp h` on any skeleton.

## Main results

* `Recharge.rechargedCharge_zero` — at `h = 0` the re-charge is the charge it starts from.
* `Recharge.rechargedCharge_pos` — a positive charge stays positive under every `h`.
* `Recharge.rechargedCharge_apply_of_eq_zero` — where `h` vanishes on a production, the
  re-charge there is the charge it starts from.
* `Recharge.isAdmissibleGrammar_rechargedCharge` — admissibility
  (`Skeleton.IsAdmissibleGrammar`) passes to every re-charge `γ·e^h` of the charge.

## Modeling decisions

* **Pricing coordinates only.** A readout has no row field; the re-charge is an operation on a
  charge, so every law built from it is the pricing output of a charge and a share vector. No
  row is edited, mixed, floored or tilted, and no `cost` field is read.
* **Every `h`.** The exponent is any real production function; no bound is built in, and
  `h ≡ 0` returns the charge (`rechargedCharge_zero`).

## Scope

Objects and definitional lemmas: unfolding equations, the value at `h = 0`, positivity at a
positive charge, the value on a production where `h` vanishes, and admissibility under a
re-charge. Nothing here relates a readout
to a solved pricing; that is done where a readout is built.

## Tags

readout, charge, re-charge, exponential, pricing coordinates
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace PricingReadout

open Skeleton

/-! ### The readout of a priced grammar -/

section Readout

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The readout of a priced grammar** on `G`: its charge, its shares, the solved charge of each
rule and the solved charge through each production. It has no row field, and no relation between the
four is asked. -/
structure SolvedChargeReadout where
  /-- The charge `γ`. -/
  charge : G.ProdFun
  /-- The shares `m`. -/
  shares : G.ProdFun
  /-- The solved charge `Γ̄(R)` of each rule. -/
  solvedCharge : V → ℝ
  /-- The solved charge `Γ̄(p)` through each production. -/
  prodSolvedCharge : G.ProdFun

end Readout

end PricingReadout

namespace Recharge

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The re-charge on any skeleton -/

/-- **The re-charge** `γ̄·exp h` of a charge `γ̄` by a real vector `h` on the productions,
production by production. -/
noncomputable def rechargedCharge (γbar h : G.ProdFun) : G.ProdFun :=
  fun R p => γbar R p * Real.exp (h R p)

/-- Unfolding the re-charge. -/
@[simp]
lemma rechargedCharge_apply (γbar h : G.ProdFun) (R : V) (p : G.Production R) :
    rechargedCharge γbar h R p = γbar R p * Real.exp (h R p) := rfl

/-- At `h = 0` the re-charge is the charge it starts from. -/
@[simp]
lemma rechargedCharge_zero (γbar : G.ProdFun) : rechargedCharge γbar 0 = γbar := by
  funext R p
  simp

/-- The re-charge of a positive charge is positive, at every `h`. -/
lemma rechargedCharge_pos {γbar : G.ProdFun} (hγ : G.IsPositiveCharge γbar)
    (h : G.ProdFun) : G.IsPositiveCharge (rechargedCharge γbar h) :=
  fun R p => mul_pos (hγ R p) (Real.exp_pos _)

/-- **The re-charge is unchanged on a production where `h` vanishes.** -/
theorem rechargedCharge_apply_of_eq_zero (γbar h : G.ProdFun) {R : V} {p : G.Production R}
    (hp : h R p = (0 : ℝ)) : rechargedCharge γbar h R p = γbar R p := by
  rw [rechargedCharge_apply, hp, Real.exp_zero, mul_one]

end Recharge

open PricedGrammars.Recharge in
/-- **Admissibility passes to every modulation of the charge**: `γ·e^h` is positive wherever `γ` is,
and the other admissibility clauses do not read the charge. -/
theorem Recharge.isAdmissibleGrammar_rechargedCharge {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (h : G.ProdFun) : G.IsAdmissibleGrammar s
    (PricedGrammars.Recharge.rechargedCharge γ h) where
  preconditioned := hadm.preconditioned
  productive := hadm.productive
  activeCharge := (rechargedCharge_pos (fun R p => hadm.charge_pos R p) h).isActiveCharge s

end PricedGrammars
