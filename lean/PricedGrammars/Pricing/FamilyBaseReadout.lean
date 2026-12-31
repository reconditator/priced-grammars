/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityTicket
public import PricedGrammars.Pricing.ChargeReadoutRecharge
public import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ReferencelessRulePricing
import PricedGrammars.Solver.StepChargeEqualShareBridge

/-!
# The base readout of a cost family

A cost family `F` charges every skeleton. Its *base* on a skeleton `G` is the cut pricing of `G`
at the family's charge `F.charge G` and equal shares, solved once from zero: the values at
the rules are the from-zero solve of the cut skeleton, the production charges are
those of the cut skeleton at that solution, and the rows are the pricing output.
The *base readout* `PricingReadout.familyReadout` packages the charge, shares and both kinds of
solved charge (no rows) as a `PricingReadout.SolvedChargeReadout`; the *base rows*
`PricingReadout.familyBaseRows` are the pricing output.

## Main definitions

* `PricingReadout.familyReadout`, `PricingReadout.familyBaseRows` — the base readout and base rows
  of a family on a skeleton.

## Main results

* `PricingReadout.familyBaseRows_diversity` — at the Diversity family the base rows are the rows of
  the Diversity base (by `rfl`).
* `Condensation.baseChargedLfp_eq_chargedLfp`, `Condensation.baseAssign_eq_chart` — at positive
  pooled values, the base solved charge and the base assignment of a skeleton are the from-zero
  solve and the chart of its cut skeleton at the charge of the pooled values and equal
  shares;
  `PricingReadout.familyBaseRows_diversity_eq_baseAssign` — the Diversity base rows are the base
  assignment at the export vector.
* `PricingReadout.familyReadout_solvedCharge_of_forall_isAcyclicComponent`,
  `PricingReadout.familyBaseRows_of_forall_isAcyclicComponent` — on a skeleton all of whose
  components are acyclic, at a family charge positive on every production, the base solved charge of
  a rule `L` with `n_L` productions is `n_L / Σ_q 1/γ(q)`, the sum over its productions `q`, and its
  base row at a production `p` is `(1/γ(p)) / Σ_q 1/γ(q)` (equal shares).

## Modeling decisions

* **Pricing coordinates only.** Everything is a charge, shares, a from-zero solve (with its
  production charges), or a pricing output; no row is edited, mixed, floored or tilted.
* **The base of a family is the cut base at equal shares**, solved from zero with the library's
  `chargedLfp` (JUNK VALUE `0` at unbounded coordinates, inherited), as the Diversity base
  is.

## Scope

Objects and definitional lemmas, the identification of the base of a skeleton with the charged
solve and the chart of its cut skeleton, and the closed form of the base solved charges and rows
on a skeleton whose components are all acyclic. Nothing here proves that a family's base
from-zero solve is a fixed point in general, or that its base rows are proper or subcritical.
The closed forms are proved only when every component is acyclic.

## Tags

cost family, base readout, pricing coordinates, solved charge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace PricingReadout

open Skeleton

/-! ### The base readout of a family -/

section Readout

variable {V : Type*} [Fintype V] [DecidableEq V] (F : CostFamily V) (G : Skeleton V)

/-- **The base readout of a cost family** on `G`: the family's charge, equal shares, the
from-zero solves of the cut skeleton at that charge and those shares, and the solved
charges through the productions of the cut skeleton at those (its rows are not read). -/
noncomputable def familyReadout : SolvedChargeReadout G where
  charge := F.charge G
  shares := G.equalShares
  solvedCharge := (Condensation.cutGraph G).chargedLfp (F.charge G) G.equalShares
  prodSolvedCharge := (Condensation.cutGraph G).prodChargeFun (F.charge G)
    ((Condensation.cutGraph G).chargedLfp (F.charge G) G.equalShares)

/-- The charge of the base readout is the family's charge. -/
@[simp]
lemma familyReadout_charge : (familyReadout F G).charge = F.charge G := rfl

/-- The shares of the base readout are equal shares. -/
@[simp]
lemma familyReadout_shares : (familyReadout F G).shares = G.equalShares := rfl

/-- The `solvedCharge` field of the base readout is the from-zero solve of the cut skeleton at the
family's charge and equal shares. -/
lemma familyReadout_solvedCharge :
    (familyReadout F G).solvedCharge =
      (Condensation.cutGraph G).chargedLfp (F.charge G) G.equalShares := rfl

/-- **The base rows of a cost family** on `G`: the pricing output of the cut skeleton at the
family's charge, equal shares and the base from-zero solve. JUNK VALUE: `0` where
`n_R·Γ̄(p) = 0`. -/
noncomputable def familyBaseRows : G.ProdFun :=
  (Condensation.cutGraph G).pricingOutput (F.charge G) G.equalShares (familyReadout F
      G).solvedCharge

/-- Unfolding the base rows: the pricing output of the cut skeleton at the family's charge, equal
shares and the solved charge of the base readout. -/
lemma familyBaseRows_eq :
    familyBaseRows F G =
      (Condensation.cutGraph G).pricingOutput (F.charge G) G.equalShares
        (familyReadout F G).solvedCharge := rfl

/-- At the Diversity family the base rows are the rows of the Diversity base. -/
lemma familyBaseRows_diversity : familyBaseRows (diversityFamily V) G = G.diversityBase.rows :=
  rfl

variable {G}

end Readout

/-! ### The base of a cut skeleton at pooled values

`Condensation.baseChargedLfp` solves the cut skeleton of `G`, charged at pooled values, as a
rescaled harmonic solve of a skeleton with changed costs. It is the from-zero solve of the cut
skeleton at that charge and equal shares, the object the readouts above are made of. -/

section CutBase

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The base solved charge is the charged solve of the cut skeleton**: at positive pooled values,
`Condensation.baseChargedLfp` is the solve from zero of the cut skeleton at the charge
`Condensation.charge` and equal shares. No productivity is needed. -/
theorem _root_.PricedGrammars.Condensation.baseChargedLfp_eq_chargedLfp {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) :
    Condensation.baseChargedLfp G pool =
      (Condensation.cutGraph G).chargedLfp (Condensation.charge G pool) G.equalShares := by
  have hc := Condensation.cmin_pos G pool hpool
  have hstep : Condensation.cmin G pool •
      (Condensation.costGraph G pool (Condensation.cmin G pool)).stepCharge =
        Condensation.charge G pool := by
    funext R p
    change Condensation.cmin G pool * _ = _
    refine (congrArg (Condensation.cmin G pool * ·) (Condensation.costGraph_stepCharge G pool hc
      (Condensation.cmin_le_charge G pool) R p)).trans ?_
    field_simp
  have h := ChargeRescale.chargedLfp_smul (Condensation.costGraph G pool (Condensation.cmin G pool))
    (Condensation.costGraph G pool (Condensation.cmin G pool)).stepCharge
    (Condensation.costGraph G pool (Condensation.cmin G pool)).equalShares hc.le
  rw [hstep] at h
  funext R
  rw [Condensation.baseChargedLfp, stepChargedLfp_eq_chargedLfp]
  exact (congrFun h R).symm

/-- **The base assignment is a pricing**: at positive pooled values, `Condensation.baseAssign` is
the chart of the cut skeleton at the charge `Condensation.charge` and equal shares. -/
theorem _root_.PricedGrammars.Condensation.baseAssign_eq_chart {pool : V → ℝ}
    (hpool : ∀ S, 0 < pool S) :
    Condensation.baseAssign G pool =
      (Condensation.cutGraph G).chart (Condensation.charge G pool) G.equalShares := by
  funext R p
  rw [Condensation.baseAssign, Condensation.baseP_eq_chargedP,
    Condensation.baseChargedLfp_eq_chargedLfp G hpool]
  simp only [chart, pricingOutput, chargedPAtShares, chargedP, equalShares]
  congr 1
  exact (one_mul _).symm

/-- **The Diversity base rows are the base assignment at the export vector.** -/
theorem familyBaseRows_diversity_eq_baseAssign :
    familyBaseRows (diversityFamily V) G = Condensation.baseAssign G G.diversityExportVector := by
  rw [Condensation.baseAssign_eq_chart G G.diversityExportVector_pos]
  rfl

end CutBase

/-! ### Closed forms when every component is acyclic -/

section Acyclic

open PricedGrammars.Condensation in
/-- On a skeleton all of whose components are acyclic, at a family charge `γ` positive on every
production and at equal shares, the base solved charge of a cost family at a rule `L` is
`n_L / Σ_q 1/γ(q)`, the sum over the `n_L` productions `q` of `L`. -/
theorem familyReadout_solvedCharge_of_forall_isAcyclicComponent {V : Type*} [Fintype V]
    [DecidableEq V]
    (F : PricedGrammars.CostFamily V) (G : PricedGrammars.Skeleton V)
    (hac : ∀ (S : V), PricedGrammars.Condensation.IsAcyclicComponent G S)
    (hpos : G.IsPositiveCharge (F.charge G)) (L : V) :
    (PricedGrammars.PricingReadout.familyReadout F G).solvedCharge L = (↑(G.n L) : ℝ) / ∑
        q,
    G.equalShares L q / F.charge G L q := by
  have hcut : ∀ R (p : G.Production R) S, (cutGraph G).mult R p S = 0 := fun R p S =>
    cutGraph_mult_eq_zero_of_isAcyclicComponent G (hac R) p S
  have hprod : (cutGraph G).Productive := fun R =>
    have : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
    .step (Classical.arbitrary (G.Production R)) fun S h => absurd (hcut R _ S) h
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp (G := cutGraph G)
    (γ := F.charge G) (m := G.equalShares) hpos isShareVector_equalShares.1 hprod
  exact fixedPoint_of_forall_mult_eq_zero (cutGraph G) (hcut L) (hW.2 L)

open PricedGrammars.Condensation in
/-- On a skeleton all of whose components are acyclic, at a family charge `γ` positive on every
production and at equal shares, the base row of a cost family at a rule `L` and a production `p` is
`(1/γ(p)) / Σ_q 1/γ(q)`, the sum over the productions `q` of `L`. -/
theorem familyBaseRows_of_forall_isAcyclicComponent {V : Type*} [Fintype V] [DecidableEq V]
    (F : PricedGrammars.CostFamily V) (G : PricedGrammars.Skeleton V)
    (hac : ∀ (S : V), PricedGrammars.Condensation.IsAcyclicComponent G S)
    (hpos : G.IsPositiveCharge (F.charge G)) (L : V) (p : G.Production L) :
    PricedGrammars.PricingReadout.familyBaseRows F G L p = G.equalShares L p / F.charge G L
        p /
    ∑ q, G.equalShares L q / F.charge G L q := by
  have hcut : ∀ R (p : G.Production R) S, (cutGraph G).mult R p S = 0 := fun R p S =>
    cutGraph_mult_eq_zero_of_isAcyclicComponent G (hac R) p S
  have hprod : (cutGraph G).Productive := fun R =>
    have : Nonempty (G.Production R) := Fintype.card_pos_iff.1 (G.n_pos R)
    .step (Classical.arbitrary (G.Production R)) fun S h => absurd (hcut R _ S) h
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp (G := cutGraph G)
    (γ := F.charge G) (m := G.equalShares) hpos isShareVector_equalShares.1 hprod
  exact pricingOutput_of_forall_mult_eq_zero (cutGraph G) (hcut L) (hW.2 L) p

end Acyclic

end PricingReadout

end PricedGrammars
