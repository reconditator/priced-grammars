/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# A witness: a share transfer at one rule moves the row of the rule above it

On the acyclic grammar `R → ⟨T⟩ | r`, `T → t | u` (start `R`) at the charge `1, 2, 1, 3` on
`R → ⟨T⟩`, `R → r`, `T → t`, `T → u`, the pricing is computed exactly at two share vectors: the
equal shares, and the share vector obtained from them by moving `1/2` from `u` to `t` at `T`
(`3/2` on `t`, `1/2` on `u`, the row of `R` untouched). At equal shares `Γ̄(T) = 3/2`,
`Γ̄(R) = 20/9`, `P(t|T) = 3/4` and `P(⟨T⟩|R) = 4/9`; after the transfer `Γ̄(T) = 6/5`,
`Γ̄(R) = 44/21`, `P(t|T) = 9/10` and `P(⟨T⟩|R) = 10/21`. The solved charges fall most at `T`
(by the factor `4/5`), less through `R → ⟨T⟩` (`22/25`), less again at `R` (`33/35`), and not at
all through `R → r` (`1`); the row of `R`, whose shares did not move, shifts toward the production
that references `T`.

## Main definitions

* `ShareTransferWitness.graph` — the skeleton, on `Fin 2` (`R = 0`, `T = 1`).
* `ShareTransferWitness.charge` — the charge `1, 2, 1, 3`.
* `ShareTransferWitness.shares` — the share vector after the transfer.

## Main results

* `ShareTransferWitness.transfer` — the grammar is admissible at `R` at `charge`, and `shares` is
  a share vector equal to the equal shares plus `1/2` on `t`, minus `1/2` on `u`, and equal to
  them on the productions of `R`.
* `ShareTransferWitness.values_before` — the exact solved charges and chart values at `charge`
  and equal shares.
* `ShareTransferWitness.values_after` — the exact solved charges and chart values at `charge`
  and `shares`.
* `ShareTransferWitness.growth` — the four growth factors `4/5 < 22/25 < 33/35 < 1` between the
  two pricings, and the rise of the chart of `R → ⟨T⟩`.
* `ShareTransferWitness.rootFraction_and_chargePerNode_div` — at equal shares, at `R`, the
  probability-weighted root part of the solved charges through the productions is `11/15`, and the
  charge per node over the solved charge is `7/10`.

## Modeling decisions

* `Γ̄` is `Skeleton.chargedLfp`, the solved charge through a production is
  `Skeleton.prodChargeFun` at it, and the probabilities are `Skeleton.chart`, the pricing
  output at the from-zero solve. The solution is identified with an explicit rational vector by
  the uniqueness of the nonnegative fixed point at a positive charge and positive shares.
* Productions are indexed by `Fin 2`; the productions of `R` are `0 = ⟨T⟩`, `1 = r`, those of `T`
  are `0 = t`, `1 = u`. The skeleton carries no traversal cost.
* The transfer is an edit of the share vector itself; the charge is the same at both pricings.

## Scope

One labelled witness grammar at one charge and two share vectors. It shows that a transfer of
share at one rule changes the solved charges of the rules above it and moves their rows,
though their shares are unchanged; it says nothing about other grammars, other charges or other
transfers.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ShareTransferWitness

open Skeleton

/-- The skeleton `R → ⟨T⟩ | r`, `T → t | u` on `Fin 2` (`R = 0`, `T = 1`; the productions of `R`
are `0 = ⟨T⟩`, `1 = r`, those of `T` are `0 = t`, `1 = u`), with no traversal cost. -/
abbrev graph : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ p.val = 0 ∧ S = 1 then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The charge `1` on `R → ⟨T⟩`, `2` on `R → r`, `1` on `T → t`, `3` on `T → u`. -/
noncomputable abbrev charge : graph.ProdFun :=
  fun R p => if R = 0 then (if p.val = 0 then 1 else 2) else (if p.val = 0 then 1 else 3)

/-- The share vector `3/2` on `T → t`, `1/2` on `T → u`, `1` on both productions of `R`: the
equal shares with `1/2` moved from `u` to `t`. -/
noncomputable abbrev shares : graph.ProdFun :=
  fun R p => if R = 1 then (if p.val = 0 then 3 / 2 else 1 / 2) else 1

/-- The charge is positive on every production. -/
lemma charge_pos : graph.IsPositiveCharge charge := by
  intro R p
  unfold charge
  split_ifs <;> norm_num

/-- The transferred shares form a share vector. -/
lemma isShareVector_shares : graph.IsShareVector shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · unfold shares
    split_ifs <;> norm_num
  · change ∑ p : Fin 2, shares R p = ((Fintype.card (Fin 2) : ℕ) : ℝ)
    fin_cases R <;> norm_num [shares, Fin.sum_univ_two]

/-- `(20/9, 3/2)` is a nonnegative fixed point at `charge` and equal shares. -/
lemma isNonnegFixedPoint_equalShares :
    graph.IsNonnegFixedPoint charge graph.equalShares ![20 / 9, 3 / 2] := by
  have hn : ∀ R, graph.n R = 2 := fun _ => Fintype.card_fin 2
  refine ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R <;> norm_num
  · unfold chargedPhiAtShares
    rw [hn]
    fin_cases R <;> simp [prodCharge, Fin.sum_univ_two, equalShares, unitCharge, charge] <;>
      norm_num

/-- `(44/21, 6/5)` is a nonnegative fixed point at `charge` and `shares`. -/
lemma isNonnegFixedPoint_shares :
    graph.IsNonnegFixedPoint charge shares ![44 / 21, 6 / 5] := by
  have hn : ∀ R, graph.n R = 2 := fun _ => Fintype.card_fin 2
  refine ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R <;> norm_num
  · unfold chargedPhiAtShares
    rw [hn]
    fin_cases R <;> simp [prodCharge, Fin.sum_univ_two, charge] <;> norm_num

/-- The solved charges at `charge` and equal shares. -/
lemma chargedLfp_equalShares :
    graph.chargedLfp charge graph.equalShares = ![20 / 9, 3 / 2] :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint charge_pos
    isShareVector_equalShares.1 isNonnegFixedPoint_equalShares

/-- The solved charges at `charge` and `shares`. -/
lemma chargedLfp_shares :
    graph.chargedLfp charge shares = ![44 / 21, 6 / 5] :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint charge_pos
    isShareVector_shares.1 isNonnegFixedPoint_shares

/-- **The grammar and the transfer.** The grammar is admissible at `R` at `charge`, and `shares`
is a share vector: the equal shares with `1/2` moved from `u` to `t` at `T`, equal to them on the
productions of `R`. -/
theorem transfer :
    graph.IsAdmissibleGrammar 0 charge ∧
    graph.IsShareVector shares ∧
    shares 1 (0 : Fin 2) = graph.equalShares 1 (0 : Fin 2) + 1 / 2 ∧
    shares 1 (1 : Fin 2) = graph.equalShares 1 (1 : Fin 2) - 1 / 2 ∧
    ∀ r : graph.Production 0, shares 0 r = graph.equalShares 0 r := by
  refine ⟨⟨fun R => ?_,
    ChargedSolveDynamics.productive_of_isNonnegFixedPoint charge_pos
      isShareVector_equalShares isNonnegFixedPoint_equalShares,
    charge_pos.isActiveCharge 0⟩, isShareVector_shares, ?_, ?_, fun r => ?_⟩
  · fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 2) trivial
        (by decide)
  · norm_num [shares, equalShares, unitCharge]
  · norm_num [shares, equalShares, unitCharge]
  · simp [equalShares, unitCharge]

/-- **The values at `charge` and equal shares.** `Γ̄(t) = 1`, `Γ̄(u) = 3`, `Γ̄(T) = 3/2`,
`Γ̄(R → ⟨T⟩) = 5/2`, `Γ̄(R) = 20/9`, `P(t|T) = 3/4`, `P(⟨T⟩|R) = 4/9`. -/
theorem values_before :
    let Γ := graph.chargedLfp charge graph.equalShares
    graph.prodChargeFun charge Γ 1 (0 : Fin 2) = 1 ∧
    graph.prodChargeFun charge Γ 1 (1 : Fin 2) = 3 ∧
    Γ 1 = 3 / 2 ∧
    graph.prodChargeFun charge Γ 0 (0 : Fin 2) = 5 / 2 ∧
    Γ 0 = 20 / 9 ∧
    graph.chart charge graph.equalShares 1 (0 : Fin 2) = 3 / 4 ∧
    graph.chart charge graph.equalShares 0 (0 : Fin 2) = 4 / 9 := by
  intro Γ
  have hn : ∀ R, graph.n R = 2 := fun _ => Fintype.card_fin 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Γ, chart_eq, chargedLfp_equalShares, pricingOutput_apply,
      prodChargeFun_apply, hn] <;>
    simp [prodCharge, equalShares, unitCharge, charge] <;> norm_num

/-- **The values at `charge` and the transferred shares.** `Γ̄(T) = 6/5`, `Γ̄(R → ⟨T⟩) = 11/5`,
`Γ̄(R) = 44/21`, `P(t|T) = 9/10`, `P(⟨T⟩|R) = 10/21`. -/
theorem values_after :
    let Γ' := graph.chargedLfp charge shares
    Γ' 1 = 6 / 5 ∧
    graph.prodChargeFun charge Γ' 0 (0 : Fin 2) = 11 / 5 ∧
    Γ' 0 = 44 / 21 ∧
    graph.chart charge shares 1 (0 : Fin 2) = 9 / 10 ∧
    graph.chart charge shares 0 (0 : Fin 2) = 10 / 21 := by
  intro Γ'
  have hn : ∀ R, graph.n R = 2 := fun _ => Fintype.card_fin 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Γ', chart_eq, chargedLfp_shares, pricingOutput_apply,
      prodChargeFun_apply, hn] <;>
    simp [prodCharge, charge] <;> norm_num

/-- **The growth chain.** Between the pricings at `charge` at equal shares and at `shares`, the
growth factors are `g(T) = 4/5 < g(R → ⟨T⟩) = 22/25 < g(R) = 33/35 < g(R → r) = 1`, and the chart of
`R → ⟨T⟩` rises although the shares of `R` are unchanged. -/
theorem growth :
    let Γ := graph.chargedLfp charge graph.equalShares
    let Γ' := graph.chargedLfp charge shares
    let gT := Γ' 1 / Γ 1
    let gRT := graph.prodChargeFun charge Γ' 0 (0 : Fin 2) /
      graph.prodChargeFun charge Γ 0 (0 : Fin 2)
    let gR := Γ' 0 / Γ 0
    let gRr := graph.prodChargeFun charge Γ' 0 (1 : Fin 2) /
      graph.prodChargeFun charge Γ 0 (1 : Fin 2)
    gT = 4 / 5 ∧ gRT = 22 / 25 ∧ gR = 33 / 35 ∧ gRr = 1 ∧
    gT < gRT ∧ gRT < gR ∧ gR < gRr ∧
    graph.chart charge graph.equalShares 0 (0 : Fin 2) <
      graph.chart charge shares 0 (0 : Fin 2) := by
  intro Γ Γ' gT gRT gR gRr
  have hb := values_before
  have ha := values_after
  have hRr : ∀ x : Fin 2 → ℝ, graph.prodChargeFun charge x 0 (1 : Fin 2) = 2 := by
    intro x
    simp [prodChargeFun_apply, charge]
  have h1 : gT = 4 / 5 := by
    simp only [gT, Γ', Γ, ha.1, hb.2.2.1]
    norm_num
  have h2 : gRT = 22 / 25 := by
    simp only [gRT, Γ', Γ, ha.2.1, hb.2.2.2.1]
    norm_num
  have h3 : gR = 33 / 35 := by
    simp only [gR, Γ', Γ, ha.2.2.1, hb.2.2.2.2.1]
    norm_num
  have h4 : gRr = 1 := by
    simp only [gRr, hRr]
    norm_num
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2]; norm_num
  · rw [h2, h3]; norm_num
  · rw [h3, h4]; norm_num
  · rw [hb.2.2.2.2.2.2, ha.2.2.2.2]; norm_num

/-- **Two different readings of what a rule pays at its root.** At `charge` and equal shares, at the
rule `R`, the probability-weighted part of the solved charge through each production paid at the
production, `Σ_p P(p|R)·γ(p)/Γ̄(p)`, is `11/15`, and the charge per node over the solved charge,
`d(R)/Γ̄(R)`, is `7/10`. -/
theorem rootFraction_and_chargePerNode_div :
    let Γ := graph.chargedLfp charge graph.equalShares
    ∑ p : graph.Production 0, graph.chart charge graph.equalShares 0 p * charge 0 p /
        graph.prodChargeFun charge Γ 0 p = 11 / 15 ∧
      graph.chargePerNode charge (graph.chart charge graph.equalShares) 0 / Γ 0 = 7 / 10 := by
  intro Γ
  have hn : ∀ R, graph.n R = 2 := fun _ => Fintype.card_fin 2
  refine ⟨?_, ?_⟩ <;>
    simp only [Γ, chart_eq, chargedLfp_equalShares, pricingOutput_apply, chargePerNode_apply,
      prodChargeFun_apply, hn] <;>
    simp [prodCharge, equalShares, unitCharge, charge, Fin.sum_univ_two] <;> norm_num

end ShareTransferWitness

end PricedGrammars
