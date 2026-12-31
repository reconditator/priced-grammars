/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ReferenceInlining
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.StructureChange.ReferenceInliningTheory

/-!
# Two witnesses for inlining a reference

Two small grammars show what inlining does and does not keep.

* **A self-reference.** On one rule `R → ⟨R⟩ | e`, inlining `R` at `R → ⟨R⟩` sends the derivation
  `p(p(e))` — three nodes, two uses of `p` — to `p[i := p](e)`: two nodes, one of them lifted. When
  the inlined rule is the rule holding the reference, a chain of uses of `p` pairs up from the top,
  and one node is removed, not two.
* **The law moves at equal shares.** On `R → ⟨X⟩ | c`, `X → a | b` at the unit charge and equal
  shares, the pricing is `1/3` on `R → ⟨X⟩`, `2/3` on `c` and `1/2` on each production of `X`.
  Inlining `X` gives `R → a | b | c`, priced `1/3` on each at equal shares; the law carried along
  the tree map (`1/6, 1/6, 2/3`) is the pricing at the share vector `(1/2, 1/2, 2)`.

The second witness shows that the share vector of
`InlineSite.existsUnique_chart_eq_preconditionedRows`, which prices the carried law, need not be the
equal shares even when the law was priced at equal shares.

## Main results

* `SelfInlineWitness.chain_theory` — the node counts of the self-reference witness.
* `TerminalInlineWitness.chart_equalShares`, `TerminalInlineWitness.result_chart_equalShares` —
  the pricings of the second witness before and after inlining, at the unit charge and equal
  shares.
* `TerminalInlineWitness.resultCarryShares`,
  `TerminalInlineWitness.isShareVector_resultCarryShares`,
  `TerminalInlineWitness.result_chart_resultCarryShares` — the share vector carrying the law.

## Modeling decisions

* **Derivations named by their shape.** The derivation `p(p(e))` is built explicitly, and its image
  under the tree map is identified as the expansion's preimage.

## Scope

This module is a witness: two hand-built grammars showing that inlining a rule at its own
self-reference removes one node from `p(p(e))`, not two, and that the share vector of
`PricedGrammars.Skeleton.InlineSite.existsUnique_chart_eq_preconditionedRows`
pricing the carried law need not be the equal shares when the law was priced at equal shares;
nothing here is a result about every admissible grammar.

Two concrete computations; nothing general.

## Tags

inlining, witness, tree map, node count, equal shares, carried law
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace SelfInlineWitness

open Skeleton BlockLift

/-- **The self-reference grammar**: one rule `R` with `R → ⟨R⟩ | e` (productions `0`, written `p`,
and `1`, written `e`), zero surcharge. -/
abbrev chainGraph : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The self-reference site** of the self-reference grammar: `R` inlined at `R → ⟨R⟩`, its one
reference. -/
def chainSite : chainGraph.InlineSite where
  rule := ()
  prod := 0
  target := ()
  ref := ⟨0, by decide⟩

/-- The terminal production `e` of the self-reference grammar has no child. -/
theorem not_lt_mult_one (i : Fin (chainGraph.mult () 1 ())) : False := by
  have h := i.2
  simp at h

/-- The derivation `e` of the self-reference grammar: one node applying the terminal production. -/
def leafDeriv : chainGraph.Derivation () := .node 1 fun _ i => (not_lt_mult_one i).elim

/-- The derivation `p(p(e))` of the self-reference grammar: two nodes applying `R → ⟨R⟩` above one
applying `e`. -/
def chainDeriv : chainGraph.Derivation () :=
  .node 0 fun _ _ => .node 0 fun _ _ => leafDeriv

/-- The kept terminal production `e` of the inlined self-reference grammar. -/
abbrev keptLeaf : chainSite.graph.Production () := chainSite.baseProduction (1 : Fin 2) (by decide)

/-- The kept terminal production of the inlined self-reference grammar has no child. -/
theorem not_lt_mult_keptLeaf (i : Fin (chainSite.graph.mult () keptLeaf ())) : False :=
  not_lt_mult_one i

/-- The terminal node of the inlined self-reference grammar: the derivation applying the kept
terminal production `e`. -/
noncomputable def keptLeafDeriv : chainSite.graph.Derivation () :=
  .node keptLeaf fun _ i => (not_lt_mult_keptLeaf i).elim

/-- The derivation `p[i := p](e)` of the inlined self-reference grammar: one node of the lifted
production `p[i := p]` with the terminal node as its child. -/
noncomputable def imageDeriv : chainSite.graph.Derivation () :=
  .node (chainSite.liftedProduction 0) fun _ _ => keptLeafDeriv

/-- The lifted production `p[i := p]` of the inlined self-reference grammar has one child. -/
theorem mult_liftedProduction : chainSite.graph.mult () (chainSite.liftedProduction 0) () = 1 := by
  have h := chainSite.sum_graph_mult_liftedProduction 0
  simpa [chainSite] using h

/-- The terminal node of the inlined self-reference grammar expands to the derivation `e` of the
self-reference grammar. -/
theorem expand_keptLeafDeriv : chainSite.expand keptLeafDeriv = leafDeriv := by
  rw [keptLeafDeriv, InlineSite.expand_baseProduction, leafDeriv]
  congr 1
  funext S i
  exact (not_lt_mult_one i).elim

/-- **The image of `p(p(e))` under the tree map is `p[i := p](e)`.** Here the tree map is that of
the self-reference site, from the self-reference grammar to the inlined one. -/
theorem contract_chainDeriv : chainSite.contract chainDeriv = imageDeriv := by
  apply chainSite.expand_injective
  rw [InlineSite.expand_contract, imageDeriv, InlineSite.expand_liftedProduction]
  simp only [expand_keptLeafDeriv]
  rw [InlineSite.block_eq, Fragment.fill_node, chainDeriv]
  congr 1
  funext S i
  cases S
  have hi : i = chainSite.ref := Fin.ext (by
    have h : i.1 < 1 := i.2
    change i.1 = 0
    omega)
  subst hi
  rw [replaceChild_self, Fragment.fill_node]
  rfl

/-- The terminal node of the inlined self-reference grammar is a derivation of one node. -/
theorem nodeCount_keptLeafDeriv : DerivationLaw.nodeCount keptLeafDeriv = 1 := by
  rw [keptLeafDeriv, DerivationLaw.nodeCount_node_sum]
  simp

/-- The terminal node of the inlined self-reference grammar has no lifted node. -/
theorem liftedUses_keptLeafDeriv : chainSite.liftedUses keptLeafDeriv = 0 := by
  rw [keptLeafDeriv, InlineSite.liftedUses_baseProduction]
  simp

/-- **The self-reference witness**: a derivation of the self-reference grammar, `p(p(e))`, has three
nodes and two uses of `R → ⟨R⟩`, while its image under the tree map of the self-reference site has
two nodes, one of them lifted. -/
theorem chain_theory :
    ∃ τ : chainGraph.Derivation (),
      DerivationLaw.nodeCount τ = 3 ∧
      ResidualLedger.prodCount chainGraph (T := ()) (0 : Fin 2) τ = 2 ∧
      DerivationLaw.nodeCount (chainSite.contract τ) = 2 ∧
      chainSite.liftedUses (chainSite.contract τ) = 1 := by
  refine ⟨chainDeriv, ?_, ?_, ?_, ?_⟩
  · simp [chainDeriv, leafDeriv, DerivationLaw.nodeCount_node_sum]
  · simp [chainDeriv, leafDeriv, ResidualLedger.prodCount, Fintype.sum_sigma]
  · rw [contract_chainDeriv, imageDeriv, DerivationLaw.nodeCount_node_sum]
    simp [mult_liftedProduction, nodeCount_keptLeafDeriv]
  · rw [contract_chainDeriv, imageDeriv, InlineSite.liftedUses_liftedProduction]
    simp [liftedUses_keptLeafDeriv]

end SelfInlineWitness

namespace TerminalInlineWitness

open Skeleton

/-- **The witness grammar**: rules `R = 0`, `X = 1`; `R → ⟨X⟩ | c` (productions `0`, `1`),
`X → a | b` (productions `0`, `1`), zero surcharge. -/
abbrev pairGraph : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness site**: `X` inlined at `R → ⟨X⟩` in the witness grammar. -/
def pairSite : pairGraph.InlineSite where
  rule := 0
  prod := 0
  target := 1
  ref := ⟨0, by decide⟩

/-- **The pricing of the witness grammar** at the unit charge and equal shares: `1/3` on `R → ⟨X⟩`,
`2/3` on `c`, `1/2` on each production of `X`. -/
theorem chart_equalShares :
    pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 0 0 = 1 / 3 ∧
    pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 0 1 = 2 / 3 ∧
    ∀ x : pairGraph.Production 1,
      pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 1 x = 1 / 2 := by
  have hn : ∀ R, pairGraph.n R = 2 := fun _ => Fintype.card_fin 2
  have hW : pairGraph.chargedLfp pairGraph.unitCharge pairGraph.equalShares = ![4
      / 3, 1] := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      (fun _ _ => one_pos) ⟨fun R => ?_, fun R => ?_⟩
    · fin_cases R <;> norm_num
    · unfold chargedPhiAtShares
      rw [hn]
      fin_cases R
      · simp [prodCharge, Fin.sum_univ_two]
        norm_num
      · simp [prodCharge]
  refine ⟨?_, ?_, fun x => ?_⟩ <;> rw [chart_eq, hW, pricingOutput_apply, hn]
  · simp [prodCharge, unitCharge, equalShares]
    norm_num
  · simp [prodCharge, unitCharge, equalShares]
    norm_num
  · simp [prodCharge, unitCharge, equalShares]

/-- Every production of the inlined witness grammar is terminal. -/
theorem graph_mult_eq_zero (R : Fin 2) (e : pairSite.graph.Production R) (S : Fin 2) :
    pairSite.graph.mult R e S = 0 := by
  rcases pairSite.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · rw [InlineSite.graph_mult_baseProduction]
    change (if R = 0 ∧ q = 0 ∧ S = 1 then 1 else 0) = 0
    rw [if_neg]
    rintro ⟨rfl, rfl, -⟩
    exact hq rfl
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    have h1 := pairSite.sum_graph_mult_liftedProduction x
    have h2 : ∑ S, pairGraph.mult pairSite.rule pairSite.prod S +
        ∑ S, pairGraph.mult pairSite.target x S = 1 := by
      simp [pairSite]
    rw [h2] at h1
    have h3 : ∑ S, pairSite.graph.mult pairSite.rule (pairSite.liftedProduction x) S = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 h3) S (Finset.mem_univ _)

/-- Only the start `R` is reachable from it in the inlined witness grammar. -/
theorem eq_zero_of_mem_reachSet {R : Fin 2} (h : R ∈ pairSite.graph.reachSet 0) : R = 0 := by
  rw [mem_reachSet] at h
  induction h with
  | refl => rfl
  | step _ q _ hm _ => exact absurd (graph_mult_eq_zero _ q _) hm

/-- The start of the inlined witness grammar has three productions: `c` and the two lifted
productions. -/
theorem graph_n_zero : pairSite.graph.n 0 = 3 := by
  have h := pairSite.graph_n_rule
  have h1 : pairGraph.n pairSite.rule = 2 := Fintype.card_fin 2
  have h2 : pairGraph.n pairSite.target = 2 := Fintype.card_fin 2
  change pairSite.graph.n pairSite.rule = 3
  omega

/-- The preconditioned inlined witness grammar: the witness grammar with `X` inlined, preconditioned
at its start. -/
noncomputable abbrev resultGraph : Skeleton {R : Fin 2 // R ∈ pairSite.graph.reachSet 0} :=
  pairSite.graph.precondition 0

/-- The preconditioned inlined witness grammar has three productions at every rule. -/
theorem result_n (R : {R : Fin 2 // R ∈ pairSite.graph.reachSet 0}) : resultGraph.n R = 3 := by
  obtain ⟨r, hr⟩ := R
  obtain rfl := eq_zero_of_mem_reachSet hr
  exact graph_n_zero

/-- At the unit charge every production of the preconditioned inlined witness grammar has production
charge `1`, at every state. -/
theorem result_prodCharge (x : {R : Fin 2 // R ∈ pairSite.graph.reachSet 0} → ℝ)
    (R : {R : Fin 2 // R ∈ pairSite.graph.reachSet 0}) (e : resultGraph.Production R) :
    resultGraph.prodCharge (fun _ _ => 1) x e = 1 := by
  unfold prodCharge
  rw [Finset.sum_eq_zero fun S _ => mul_eq_zero_of_left
    (by exact_mod_cast graph_mult_eq_zero R.1 e S.1) _]
  ring

/-- **At the unit charge the preconditioned inlined witness grammar prices in proportion to the
shares**: for every share vector, the pricing is the share divided by three. -/
theorem result_chart (m : resultGraph.ProdFun) (hm : resultGraph.IsShareVector m)
    (R : {R : Fin 2 // R ∈ pairSite.graph.reachSet 0}) (e : resultGraph.Production R) :
    resultGraph.chart resultGraph.unitCharge m R e = m R e / 3 := by
  have hW : resultGraph.chargedLfp resultGraph.unitCharge m = fun _ => 1 := by
    refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
        _ => one_pos)
      hm.1 ⟨fun _ => zero_le_one, fun R => ?_⟩
    unfold chargedPhiAtShares
    rw [result_n]
    simp only [result_prodCharge, inv_one, mul_one]
    rw [hm.2 R, result_n]
    norm_num
  rw [chart_eq, hW, pricingOutput_apply, result_n]
  change m R e * 1 / (3 * resultGraph.prodCharge (fun _ _ => 1) (fun _ => (1 : ℝ)) e) = _
  rw [result_prodCharge]
  ring

/-- The shares `2` on the kept production and `1/2` on each lifted production, at the start of the
inlined witness grammar. -/
noncomputable def carryShare (e : pairSite.graph.Production pairSite.rule) : ℝ :=
  if e.1.isLeft then 2 else 1 / 2

/-- The production of the start of the witness grammar that the inlining keeps is `c`. -/
theorem eq_one_of_baseProduction {q : pairGraph.Production 0}
    (hq : (⟨0, q⟩ : Σ R', pairGraph.Production R') ≠ ⟨pairSite.rule, pairSite.prod⟩) : q = 1 := by
  fin_cases q
  · exact absurd rfl hq
  · rfl

/-- The carrying shares (`carryShare`) at the start of the inlined witness grammar sum to three. -/
theorem sum_carryShare : ∑ e, carryShare e = 3 := by
  rw [pairSite.sum_graph_production_rule]
  have hsub : ∀ (inst : Fintype {q : pairGraph.Production pairSite.rule // q ≠ pairSite.prod})
      (f : {q : pairGraph.Production pairSite.rule // q ≠ pairSite.prod} → ℝ),
      ∑ q, f q = f ⟨1, by decide⟩ := by
    intro inst f
    refine Fintype.sum_eq_single _ fun q hq => absurd ?_ hq
    obtain ⟨q, hq'⟩ := q
    apply Subtype.ext
    change q = 1
    fin_cases q
    · exact absurd rfl hq'
    · rfl
  rw [hsub, Fin.sum_univ_two]
  change (if true = true then (2 : ℝ) else 1 / 2) + ((if false = true then (2 : ℝ) else 1 / 2) +
    (if false = true then (2 : ℝ) else 1 / 2)) = 3
  norm_num

/-- **At the unit charge and equal shares the preconditioned inlined witness grammar prices every
production at `1/3`.** -/
theorem result_chart_equalShares (R : {R : Fin 2 // R ∈ pairSite.graph.reachSet 0})
    (e : (pairSite.graph.precondition 0).Production R) :
    (pairSite.graph.precondition 0).chart (pairSite.graph.precondition 0).unitCharge
      (pairSite.graph.precondition 0).equalShares R e = 1 / 3 := by
  rw [result_chart _ isShareVector_equalShares]
  simp [equalShares, unitCharge]

/-- The **carrying share vector** of the preconditioned inlined witness grammar: `2` on the kept
`c`, `1/2` on each lifted production. -/
noncomputable def resultCarryShares : (pairSite.graph.precondition 0).ProdFun :=
  fun _ e => if e.1.isLeft then 2 else 1 / 2

/-- **The carrying shares are a share vector** of the preconditioned inlined witness grammar. -/
theorem isShareVector_resultCarryShares :
    (pairSite.graph.precondition 0).IsShareVector resultCarryShares := by
  have hm'pos : resultGraph.IsUnnormalizedShares resultCarryShares := fun R e => by
    simp only [resultCarryShares]
    split_ifs <;> norm_num
  have hsum : ∀ R, ∑ e : resultGraph.Production R, resultCarryShares R e = 3 := by
    rintro ⟨r, hr⟩
    obtain rfl := eq_zero_of_mem_reachSet hr
    exact sum_carryShare
  exact ⟨hm'pos, fun R => by rw [hsum, result_n]; norm_num⟩

/-- **The carrying shares carry the law**: at the unit charge they price the preconditioned inlined
witness grammar to the carried law of the pricing of the witness grammar at the unit charge and
equal shares. -/
theorem result_chart_resultCarryShares :
    (pairSite.graph.precondition 0).chart (pairSite.graph.precondition 0).unitCharge
        resultCarryShares =
      pairSite.preconditionedRows 0
        (pairGraph.chart pairGraph.unitCharge pairGraph.equalShares) := by
  obtain ⟨h00, h01, h1⟩ := chart_equalShares
  funext R e
  rw [result_chart resultCarryShares isShareVector_resultCarryShares]
  obtain ⟨r, hr⟩ := R
  obtain rfl := eq_zero_of_mem_reachSet hr
  change carryShare e / 3 = pairSite.carriedRows _ 0 e
  rcases pairSite.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · obtain rfl := eq_one_of_baseProduction hq
    change (if true = true then (2 : ℝ) else 1 / 2) / 3 =
      pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 0 1
    rw [h01]
    norm_num
  · obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    change carryShare (pairSite.liftedProduction x) / 3 =
      pairSite.carriedRows _ pairSite.rule (pairSite.liftedProduction x)
    rw [InlineSite.carriedRows_liftedProduction]
    change (if false = true then (2 : ℝ) else 1 / 2) / 3 =
      pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 0 0 *
        pairGraph.chart pairGraph.unitCharge pairGraph.equalShares 1 x
    rw [h00, h1]
    norm_num

end TerminalInlineWitness

end PricedGrammars
