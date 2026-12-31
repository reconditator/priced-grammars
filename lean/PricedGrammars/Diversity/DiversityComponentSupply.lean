/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Diversity.DiversityIterationBrackets
import PricedGrammars.Pricing.ChargedLocality
import PricedGrammars.Pricing.ComponentPassSolve

/-!
# The Diversity family is component-supplied by a supplier that reads a state

The Diversity charge `γ_D` is the charge read from the Diversity field, and the field at a rule is
the diversity of the derivation law of the rows the cut skeleton prices. Those rows are the
pricing-output formula at the charge read from the field, at equal shares and at the from-zero
solve of the cut skeleton. This file hands a state in from outside: given any
state `x`, it runs the lagged export pass at `x` (start at the all-ones field; a pass
takes a field to the diversity, from every rule, of the pricing-output rows at the charge read from
the field, at equal shares and at `x`), stops after `|V|` passes and reads the charge. This is a
supplier of charges from states, and it makes the Diversity family component-supplied
at equal shares, on every skeleton.

## Main definitions

* `Skeleton.diversityRowsAt` — the pricing-output rows of the cut skeleton at the charge
  read from a field, at equal shares and at a handed state `x`.
* `Skeleton.exportMapAt` — one export pass at `x`: the diversity of those rows, rule by rule.
* `Skeleton.diversityExportVectorFrom` — pass `|V|` of the export pass at `x` from the all-ones
  field.
* `Skeleton.diversitySupply` — the charge read from that field: the supplier.
* `diversityComponentSupply` — the Diversity family's component supply: equal shares and the
  supplier above.

## Main results

* `Skeleton.diversityRowsAt_congr`, `Skeleton.exportMapAt_congr` — triangularity:
  the rows at a rule read the field strictly below it and `x` on its component; a pass at `R` reads
  the field strictly below `R` and `x` on the down-closure of `R`.
* `Skeleton.exportMapAt_iterate_congr` — every pass at `R` reads `x` only on the
  down-closure of `R`.
* `Skeleton.readsBelow_diversitySupply` — the supplier reads below, on every skeleton.
* `Skeleton.exportMapAt_iterate_eq_of_fixed` — one pass: from the pass numbered by the closure size
  of `R` (the number of rules in its down-closure) on, the export pass at `x` from any start equals
  at `R` any field it fixes.
* `Skeleton.diversitySupply_diversityChargedLfp` — at the Diversity from-zero solve
  (the field the Diversity field, equal shares) the supplier returns `γ_D`.
* `Skeleton.suppliedChargedLfp_diversitySupply`,
  `Skeleton.suppliedCharge_diversitySupply` — the class-by-class supplied pass assembles
  exactly the Diversity from-zero solve and the Diversity charge, on every skeleton (no
  productivity condition).
* `Skeleton.diversityCharge_pos_and_le_one_of_strictlyBelow` — on a skeleton,
  at a rule whose rules strictly below are all productive, `γ_D` lies in `(0, 1]` on every
  production of the rule; the rule's own component need not be productive.
* `suppliedCharge_diversityComponentSupply_mem_Ioc` — the supply assembles a charge in `(0, 1]` at
  every rule of a skeleton whose rules strictly below are productive.
* `diversityComponentSupply_shares`, `diversityComponentSupply_supply`,
  `diversityComponentSupply_hasLocalTicket` — the shares, the supplied charge and the local ticket
  of the Diversity component supply.

## Modeling decisions

* **Pricing coordinates only.** The supplier reads the rows that the pricing-output formula gives
  at a charge, equal shares and the handed state, and measures them by the
  diversity; it installs no row and edits no probability.
* **The supplier is defined at every `x`.** At states `x` that are not the fixed point
  (non-positive ones included) the rows may be improper and the diversity takes its junk value;
  the supplier is still a function of `x`, and reading below and the assembled identity do not
  need any property of `x`.
* **Equal shares** are the frozen shares of the supply, as for the Diversity charge itself.
* **The lower part is productive** is read as every rule strictly below `R` being productive; the
  component of `R` and the rest of the skeleton are not asked to be productive or preconditioned.

## Scope

* The local ticket (`CostFamily.ComponentSupply.HasLocalTicket`) is weak here: its positivity holds
  because the diversity is an exponential (the entropy family's junk value `1` when it is not
  summable keeps the field positive), and it follows from the Diversity family's skeleton ticket
  (`CostFamily.ComponentSupply.hasLocalTicket_of_hasSkeletonTicket`). The real local content is the
  bound `(0, 1]` of `Skeleton.diversityCharge_pos_and_le_one_of_strictlyBelow`.
* At states `x` other than the from-zero solve the supplier's values are not claimed to
  be anything in particular; only its value at the from-zero solve is identified (it
  is `γ_D`).
* Reading below does not say the supplier genuinely depends on `x`; no witness of dependence is
  proved here.

## Tags

diversity, component supply, supplied pass, local ticket, export pass
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The Diversity rows at a handed state** `x`: the pricing output of the cut skeleton
at the charge `γ_pool` read from the field `pool`, at equal shares and at `x`. -/
def diversityRowsAt (x pool : V → ℝ) : G.ProdFun :=
  (Condensation.cutGraph G).pricingOutput (Condensation.charge G pool) G.equalShares x

/-- **One export pass at a handed state** `x`: the field `pool` goes to the diversity,
from every rule, of the Diversity rows at `x` and `pool`. JUNK VALUE: `1` where the entropy series
of the rows diverges. -/
def exportMapAt (x pool : V → ℝ) : V → ℝ :=
  fun T => G.derivationDiversity (G.diversityRowsAt x pool) T

/-- **The field at a handed state** `x`: pass `|V|` of the export pass at `x` from the
all-ones field. -/
def diversityExportVectorFrom (x : V → ℝ) : V → ℝ :=
  (G.exportMapAt x)^[Fintype.card V] fun _ => 1

/-- **The Diversity supplier**: the charge read from the field at a handed state. -/
def diversitySupply (x : V → ℝ) : G.ProdFun :=
  Condensation.charge G (G.diversityExportVectorFrom x)

/-- The Diversity rows at `x` at a rule `T` read the field only strictly below `T` and `x` only on
the component of `T`. -/
theorem diversityRowsAt_congr {x x' pool pool' : V → ℝ} {T : V}
    (hpool : ∀ S, Condensation.StrictlyBelow G S T → pool S = pool' S)
    (hx : ∀ S ∈ Condensation.component G T, x S = x' S) (p : G.Production T) :
    G.diversityRowsAt x pool T p = G.diversityRowsAt x' pool' T p := by
  have e (y q : V → ℝ) : G.diversityRowsAt y q T p = G.equalShares T p * y T /
      ((G.n T : ℝ) * (Condensation.cutGraph G).prodCharge (Condensation.charge G q) y p) := rfl
  rw [e, e, hx T (Condensation.mem_component_self G T),
    DiversityIterationBrackets.cutGraph_prodCharge_congr G (Condensation.mem_component_self G T)
      (fun q => Condensation.charge_congr_of_eq_off_component G pool pool'
        (fun U hU hTU => hpool U ⟨hTU, hU⟩) (Condensation.mem_component_self G T) q) hx p]

/-- **Triangularity of the export pass at `x`**: at `R` it reads the field only strictly below
`R` and `x` only on the down-closure of `R`. -/
theorem exportMapAt_congr {x x' pool pool' : V → ℝ} {R : V}
    (hpool : ∀ S, Condensation.StrictlyBelow G S R → pool S = pool' S)
    (hx : ∀ S ∈ Condensation.downClosure G R, x S = x' S) :
    G.exportMapAt x pool R = G.exportMapAt x' pool' R :=
  G.derivationDiversity_congr_of_eqOn_downClosure fun T hT p =>
    G.diversityRowsAt_congr
      (fun S hS => hpool S (Condensation.strictlyBelow_of_mem_downClosure G hT hS))
      (fun S hS => hx S (Condensation.downClosure_subset_of_mem G hT
        ((Condensation.mem_downClosure G T S).2
          (((Condensation.mem_component_iff G T S).1 hS).imp_right And.left)))) p

/-- Every pass of the export pass at `x`, at a rule `R`, reads `x` only on the down-closure
of `R`. -/
theorem exportMapAt_iterate_congr {x x' : V → ℝ} (pool : V → ℝ) (k : ℕ) :
    ∀ R, (∀ S ∈ Condensation.downClosure G R, x S = x' S) →
      (G.exportMapAt x)^[k] pool R = (G.exportMapAt x')^[k] pool R := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro R hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine G.exportMapAt_congr (fun S hS => ih S fun U hU => hx U ?_) hx
    exact Condensation.downClosure_subset_of_mem G
      ((Condensation.mem_downClosure G R S).2 (Or.inr hS.1)) hU

/-- **The Diversity supplier reads below**, on every skeleton. -/
theorem readsBelow_diversitySupply : G.ReadsBelow (X := fun _ => ℝ) G.diversitySupply := by
  intro x y R hxy p
  refine Condensation.charge_congr_of_eq_off_component G (G.diversityExportVectorFrom x)
    (G.diversityExportVectorFrom y) (fun T hT hRT => ?_) (Condensation.mem_component_self G R) p
  refine G.exportMapAt_iterate_congr _ _ T fun U hU => hxy U ?_
  rcases (Condensation.mem_downClosure G T U).1 hU with rfl | hTU
  · exact ⟨hRT, hT⟩
  · exact G.strictlyBelow_of_strictlyBelow_of_reach ⟨hRT, hT⟩ hTU

/-- **One pass at `x`**: if a field `F` is fixed by the export pass at `x`, then, from the pass
numbered by the closure size of `R` (the number of rules in its down-closure) on, the export pass at
`x` from any start equals `F` at `R`. -/
theorem exportMapAt_iterate_eq_of_fixed {x F : V → ℝ} (hF : G.exportMapAt x F = F)
    (pool : V → ℝ) (R : V) :
    ∀ k, Condensation.closureSize G R ≤ k → (G.exportMapAt x)^[k] pool R = F R := by
  induction R using Condensation.strictlyBelow_induction G with
  | h R ih =>
    intro k hk
    have h1 := Condensation.one_le_closureSize G R
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.mpr (by omega)
    rw [Function.iterate_succ_apply', ← congrFun hF R]
    refine G.exportMapAt_congr (fun S hS => ?_) (fun _ _ => rfl)
    have := Condensation.closureSize_lt_of_strictlyBelow G hS
    exact ih S hS k (by omega)

/-- **At the Diversity from-zero solve the field after `|V|` export passes from the all-ones field
is the Diversity field.** Here the from-zero solve is the one at the Diversity field and equal
shares. -/
theorem diversityExportVectorFrom_diversityChargedLfp :
    G.diversityExportVectorFrom (G.diversityChargedLfp G.diversityExportVector G.equalShares) =
      G.diversityExportVector :=
  funext fun R => G.exportMapAt_iterate_eq_of_fixed
    (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2 _ R _ (Finset.card_le_univ
        _)

/-- **At the Diversity from-zero solve the supplier returns the Diversity charge.** Here the
from-zero solve is the one at the Diversity field and equal shares. -/
theorem diversitySupply_diversityChargedLfp :
    G.diversitySupply (G.diversityChargedLfp G.diversityExportVector G.equalShares) =
      G.diversityCharge := by
  rw [diversitySupply, diversityExportVectorFrom_diversityChargedLfp, diversityCharge_eq]

/-- The supplied pass of the Diversity supplier at equal shares agrees with the Diversity
from-zero solve from stage `n` on at every rule of component rank below `n`. -/
theorem suppliedPassStage_diversitySupply (n : ℕ) :
    ∀ R, Condensation.componentRank G R < n →
      G.suppliedPassStage G.diversitySupply G.equalShares n R =
        G.diversityChargedLfp G.diversityExportVector G.equalShares R := by
  induction n with
  | zero => exact fun R h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro R h
    have hΓ : G.diversityChargedLfp G.diversityExportVector G.equalShares R =
        (Condensation.cutGraph G).chargedLfp
          (G.diversitySupply (G.diversityChargedLfp G.diversityExportVector G.equalShares))
          G.equalShares R := by
      rw [diversitySupply_diversityChargedLfp]
      rfl
    rw [suppliedPassStage_succ, hΓ]
    refine G.cutGraph_chargedLfp_congr _ fun T hT p =>
      G.readsBelow_diversitySupply _ _ T (fun S hS => (ih S ?_).symm) p
    exact (Condensation.componentRank_lt_of_strictlyBelow G
      ((Condensation.strictlyBelow_iff_of_mem_component G hT S).1 hS)).trans_le (Nat.lt_succ_iff.1
          h)

/-- **The assembled supplied from-zero solve is the Diversity from-zero solve** at equal shares, on
every skeleton. -/
theorem suppliedChargedLfp_diversitySupply :
    G.suppliedChargedLfp G.diversitySupply G.equalShares =
      G.diversityChargedLfp G.diversityExportVector G.equalShares :=
  funext fun R => G.suppliedPassStage_diversitySupply _ R (Condensation.componentRank_lt_card G R)

/-- **The assembled supplied charge is the Diversity charge**, on every skeleton. Here the supplier
is the Diversity supplier and the shares are equal shares. -/
theorem suppliedCharge_diversitySupply :
    G.suppliedCharge G.diversitySupply G.equalShares = G.diversityCharge := by
  rw [suppliedCharge_eq, suppliedChargedLfp_diversitySupply,
    diversitySupply_diversityChargedLfp]

/-- **The Diversity charge lies in `(0, 1]` at a rule whose lower part is productive**: on a
skeleton, at a rule `R` every rule strictly below which is productive, on every
production of `R`. Neither the component of `R` nor the rest of the skeleton is asked to be
productive. -/
theorem diversityCharge_pos_and_le_one_of_strictlyBelow {R : V}
    (hR : ∀ T, Condensation.StrictlyBelow G T R → G.IsProductive T) (p : G.Production R) :
    0 < G.diversityCharge R p ∧ G.diversityCharge R p ≤ 1 := by
  rw [diversityCharge_eq]
  refine Condensation.charge_pos_and_le_one G fun S hS hp => ?_
  have hSR := Condensation.strictlyBelow_of_mult_ne_zero G (Condensation.mem_component_self G R) hp
      hS
  refine one_le_diversityExportVectorAt_of_downClosure isShareVector_equalShares fun U hU
      => hR U ?_
  rcases (Condensation.mem_downClosure G S U).1 hU with rfl | hSU
  · exact hSR
  · exact G.strictlyBelow_of_strictlyBelow_of_reach hSR hSU

end Skeleton

/-- **The Diversity component supply**: on every skeleton, equal shares and the Diversity
supplier, which reads a state of the cut skeleton below and returns the charge read
from the field after `|V|` export passes at that state. -/
def diversityComponentSupply (V : Type*) [Fintype V] [DecidableEq V] :
    (diversityFamily V).ComponentSupply where
  shares G := G.equalShares
  shares_isShareVector _ := Skeleton.isShareVector_equalShares
  supply G := G.diversitySupply
  readsBelow G := G.readsBelow_diversitySupply
  charge_eq G := G.suppliedCharge_diversitySupply.symm

/-- **The charge the Diversity component supply assembles lies in `(0, 1]`.** At a rule
whose rules strictly below are productive, the supplied charge of the Diversity
component supply lies in `(0, 1]` on every production of the rule. (Its shares are equal shares and
its supplier is the charge read after `|V|` export passes from the all-ones field, by definition;
it has the local ticket by `CostFamily.ComponentSupply.hasLocalTicket_of_hasSkeletonTicket`.) -/
theorem suppliedCharge_diversityComponentSupply_mem_Ioc (V : Type*) [Fintype V] [DecidableEq V]
    (G : Skeleton V) (R : V)
    (hR : ∀ T, Condensation.StrictlyBelow G T R → G.IsProductive T) (p : G.Production R) :
    0 < G.suppliedCharge ((diversityComponentSupply V).supply G)
        ((diversityComponentSupply V).shares G) R p ∧
      G.suppliedCharge ((diversityComponentSupply V).supply G)
        ((diversityComponentSupply V).shares G) R p ≤ 1 := by
  change 0 < G.suppliedCharge G.diversitySupply G.equalShares R p ∧
    G.suppliedCharge G.diversitySupply G.equalShares R p ≤ 1
  rw [G.suppliedCharge_diversitySupply]
  exact G.diversityCharge_pos_and_le_one_of_strictlyBelow hR p

open scoped BigOperators in
/-- The Diversity component supply prices at equal shares. -/
theorem diversityComponentSupply_shares (V : Type*) [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) :
    (PricedGrammars.diversityComponentSupply V).shares G = G.equalShares :=
  rfl

open scoped BigOperators in
/-- The Diversity component supply supplies, at a state `x`, the charge read after `|V|` export
passes at `x` and equal shares from the all-ones field. -/
theorem diversityComponentSupply_supply (V : Type*) [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (x : V → ℝ) (R : V) (p : G.Production R) :
    (PricedGrammars.diversityComponentSupply V).supply G x R p =
    PricedGrammars.Condensation.charge G ((fun pool T ↦ G.derivationDiversity
    ((PricedGrammars.Condensation.cutGraph G).pricingOutput
    (PricedGrammars.Condensation.charge G pool) G.equalShares x) T)^[Fintype.card V] fun _
    ↦ (1 : ℝ)) R p :=
  rfl

open scoped BigOperators in
/-- The Diversity component supply has the local ticket. -/
theorem diversityComponentSupply_hasLocalTicket (V : Type*) [Fintype V] [DecidableEq V] :
    (PricedGrammars.diversityComponentSupply V).HasLocalTicket :=
  CostFamily.ComponentSupply.hasLocalTicket_of_hasSkeletonTicket _
    (diversityFamily_hasSkeletonTicket V)

end PricedGrammars
