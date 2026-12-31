/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.StructureChange.UnitElimination
public import PricedGrammars.StructureChange.UnitEliminationChains
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.InlineCarriedLaw

/-!
# Unit-production elimination with chains: what each production holds, and the accumulated charge
  along the chains

Along a run of unit-production elimination with chains (`Skeleton.UnitElimChainStep`) from
the initial state `Skeleton.unitElimChainInit G s U`, every production of a reached skeleton
carries a chain of productions of `G`: the productions it contracts. This module proves what a
production holds in terms of its chain, at every reached state, and tracks the accumulated charge
of the image of every derivation `τ` of `G` from `s` under the composite tree map.

* A production whose chain is one production `p` of `G` (no first productions) is `p` itself as
  far as the data go: it sits at the rule of `p`, has the surcharge and references of `p`, its chain
  charge under any charge `γ` of `G` is `γ p`, and a family whose charge is a fixed function of
  (surcharge, reference count) charges it as it charges `p`.
* When every production of `U` is one-reference, every production has the summed surcharge of its
  chain as its surcharge, is marked exactly when its chain's last production is in `U`, has its
  chain's first productions in `U` and the references of its chain's last production, so a family
  reading (surcharge, reference count) charges it on the chain's summed data and last references.
* For any rows `Q` of `G`, the rows that put on each production the product of `Q` along its chain
  give the image of every derivation of `G` from `s` under the composite tree map the probability
  the derivation has under `Q`.
* Under the charge reading a charge `γ` of `G` along each production's chain, the image of `τ`
  accumulates exactly the accumulated charge of `τ` under `γ`; under a data-charge family, each
  node of the image adds to the accumulated charge of `τ` on `G` the constant of its production.

## Main results

### What each production holds

* `Skeleton.unitElimChain_run_single` — a production with no first productions in its chain
  is the one-element chain of a production `p` of `G` at the same rule, with the surcharge and
  references of `p`.
* `Skeleton.unitElimChain_run_kept` — the same, with the chain charge `γ p` under every
  charge `γ` and the charge of every family whose charge is `φ (surcharge, reference count)`.
* `Skeleton.unitElimChain_run_invariant` — under one-reference marks (`Σ_S c_e(S) = 1` for
  every `e ∈ U`): every production's first productions are in `U`, its mark is the mark of its
  last production, its surcharge is its chain's summed surcharge and its references are its last
  production's.
* `Skeleton.unitElimChain_run_invariant_and_charge` — under one-reference marks, the same for every
  production, with first productions or without, and the charge of every family reading (surcharge,
  reference count).
* `Skeleton.unitElimChain_run_rows` — the chain-product rows of any rows `Q` carry the
  probability of every derivation from `s` to its image.
* `Skeleton.unitElimChain_run_productive`, `Skeleton.unitElimChain_run_rows_isSafeLaw` — a reached
  skeleton of a productive `G` is productive, and the chain-product rows of a proper, strictly
  positive, subcritical law are such a law on it.
* `Skeleton.unitElimChain_run_rows_existsUnique_chart` — for a productive `G`, a positive charge and
  a share vector, the chain-product rows of the pricing, read on the preconditioned reached
  skeleton, are at every positive charge its pricing at exactly one share vector.

### The accumulated charge along the chains

* `Skeleton.unitElimChain_run_derivCharge_chainCharge` — for every real charge `γ` of `G`,
  the image of `τ` accumulates, under the charge reading `γ` along each production's chain
  (`UnitElimChainState.chainCharge`), exactly the accumulated charge of `τ` under `γ`. No
  hypothesis on the marks, the skeleton or the charge.
* `Skeleton.unitElimChain_run_derivCharge_family` — under a data-charge family (a `CostFamily`
  whose charge on every skeleton is one function `φ` of surcharge and reference count) and
  one-reference marks, the accumulated charge of the image on the reached skeleton is the
  accumulated charge of `τ` on `G`, plus, summed over the productions of the reached skeleton, the
  number of nodes of the image applying the production (`ResidualLedger.prodCount`) times its
  constant: `φ` of the chain's summed surcharge and its last production's references, less the
  chain sum of the family's charges on `G`.

## Modeling decisions

* **A run is a reflexive-transitive chain of steps.** Every statement holds at every state `y`
  with `Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y`, in particular
  at the start and at the state where no mark is left; no order of steps is fixed.
* **"A production of `G`" is a chain without first productions** (`init = []`); "contracting" is
  `init ≠ []`. A lifted production always has first productions (the inlined production's whole
  chain), so a production without them is always a kept one.
* **Marks.** "Marked" is membership in the caller's set `U` for a production of `G`, and in the
  state's marks for a production of the current skeleton.
* **Data-charge families.** A family is read through its hypothesis
  `F.charge H R q = φ (H.cost R q) (Σ_S H.mult R q S)` on every skeleton `H`, for one `φ`.
* **Rows.** `Q` is any production function of `G` (a law, a chart, or neither); the rows of a
  production are the product of `Q` along its chain (`ProdChain.toList`).
* **The accumulated charge** is `BlockLift.derivCharge`, on the reached skeleton at the image
  `y.1.2.2 τ` and on `G` at `τ`. The constant of a production is read on its chain: a production
  of `G` that is still present (a one-element chain) has constant `0`, since its data are its own.

## Scope

* The references clause and the lifted clause assume that every production of `U` is
  one-reference; without that hypothesis nothing is stated here about the references of a
  contracting production, and the family charge identity likewise assumes one-reference marks. The
  surcharge and mark facts for every production are stated only together with the references, under
  the same hypothesis. The kept clause, the rows identity and the chain-charge identity at a fixed
  charge `γ` assume nothing on `G`, `U`, `s`, the charge or the rows.
* Admissibility, acyclicity of the unit relation, termination of the run and positivity of `φ`
  are not assumed; the statements hold at every reached state, the end skeleton among them.
  Nothing here proves that a run terminates; the charge identities are on single derivations.
* The charge of a family on a contracting production is its `φ` read on the chain's summed
  surcharge and last references, not the chain sum of the family's charge on `G`; no relation
  between the two is claimed beyond the family charge identity above. A family reading anything
  other than the surcharge and the reference count of a production is not covered.

## Tags

unit production, inlining, chain, summed data, carried law, accumulated charge, data-charge
family
-/

@[expose] public section
section ChainHoldings

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A production without first productions is a production of `G`**: along a run with chains,
a production whose chain has no first productions is the one-element chain of a production `p`
of `G` at the same rule, with the surcharge and the references of `p`. -/
theorem unitElimChain_run_single (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R))
    :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (e : y.1.1.Production R), (y.2 R e).init = [] →
        ∃ p : G.Production R, y.2 R e = ProdChain.single ⟨R, p⟩ ∧
          y.1.1.cost R e = G.cost R p ∧ ∀ S : V, y.1.1.mult R e S = G.mult R p S := by
  intro y hy
  induction hy with
  | refl => exact fun R p _ => ⟨p, rfl, rfl, fun _ => rfl⟩
  | @tail x y _ hst ih =>
    obtain ⟨ι, -, rfl⟩ := hst
    intro R e he
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
    · obtain ⟨p, hp, hc, hm⟩ := ih R q he
      exact ⟨p, hp, (ι.graph_cost_baseProduction q hq).trans hc,
        fun S => (ι.graph_mult_baseProduction q hq S).trans (hm S)⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
      obtain rfl := eq_of_heq h
      exfalso
      change (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).init = [] at he
      rw [ι.stepChains_liftedProduction] at he
      exact (x.2 ι.rule ι.prod).toList_ne_nil (List.append_eq_nil_iff.1 he).1

/-- **Kept productions keep their data and their charge**: along a run with chains, a production
whose chain has no first productions is the one-element chain of a production `p` of `G` at the same
rule, with the surcharge and references of `p`, the chain charge `γ p` under every charge `γ`, and
the charge of `p` under every family whose charge on every skeleton is one function
`φ (surcharge, reference count)`. -/
theorem unitElimChain_run_kept (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R)) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (e : y.1.1.Production R), (y.2 R e).init = [] →
        ∃ p : G.Production R, y.2 R e = ProdChain.single ⟨R, p⟩ ∧
          y.1.1.cost R e = G.cost R p ∧ (∀ S : V, y.1.1.mult R e S = G.mult R p S) ∧
          (∀ γ : G.ProdFun, y.chainCharge γ R e = γ R p) ∧
          ∀ (F : CostFamily V) (φ : ℝ → ℕ → ℝ),
            (∀ (H : Skeleton V) (R' : V) (q : H.Production R'),
              F.charge H R' q = φ (H.cost R' q) (∑ S, H.mult R' q S)) →
            F.charge y.1.1 R e = F.charge G R p := by
  intro y hy R e he
  obtain ⟨p, hp, hc, hm⟩ := unitElimChain_run_single G s U y hy R e he
  refine ⟨p, hp, hc, hm, fun γ => ?_, fun F φ hF => ?_⟩
  · change (y.2 R e).sum γ = γ R p
    rw [hp, ProdChain.sum_single]
  · rw [hF, hF, hc]
    simp only [hm]

/-- **What every production holds along a run with one-reference marks** (the marked set `U` of
`G`): every production's first productions are in `U`, it is marked exactly when its last production
is in `U`, its surcharge is its chain's summed surcharge, and its references are its last
production's. -/
theorem unitElimChain_run_invariant (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (e : y.1.1.Production R),
        (∀ f ∈ (y.2 R e).init, f ∈ U) ∧
          ((⟨R, e⟩ : Σ R', y.1.1.Production R') ∈ y.1.2.1 ↔ (y.2 R e).last ∈ U) ∧
          y.1.1.cost R e = y.chainCharge G.cost R e ∧
          ∀ S : V, y.1.1.mult R e S = (y.2 R e).lastMult S := by
  intro y hy
  induction hy with
  | refl =>
    exact fun R p => ⟨fun _ h => absurd h List.not_mem_nil, Iff.rfl,
      (ProdChain.sum_single G.cost ⟨R, p⟩).symm, fun _ => rfl⟩
  | @tail x y _ hst ih =>
    obtain ⟨ι, hι, rfl⟩ := hst
    intro R e
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih R q
      exact ⟨h1, (mem_inlineMarks_baseProduction ι x.1.2.1 q hq).trans h2,
        (ι.graph_cost_baseProduction q hq).trans h3,
        fun S => (ι.graph_mult_baseProduction q hq S).trans (h4 S)⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
      obtain rfl := eq_of_heq h
      obtain ⟨p1, p2, p3, p4⟩ := ih ι.rule ι.prod
      obtain ⟨z1, z2, z3, z4⟩ := ih ι.target z
      have hlast : (x.2 ι.rule ι.prod).last ∈ U := p2.1 hι
      have hone : ∑ S, x.1.1.mult ι.rule ι.prod S = 1 := by
        simp only [p4]
        exact hU _ hlast
      have hc := ι.stepChains_liftedProduction x.2 z
      change (∀ f ∈ (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).init, f ∈ U) ∧
        ((⟨ι.rule, ι.liftedProduction z⟩ : Σ R', ι.graph.Production R') ∈ inlineMarks ι x.1.2.1 ↔
          (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).last ∈ U) ∧
        ι.graph.cost ι.rule (ι.liftedProduction z) =
          (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).sum G.cost ∧
        ∀ S : V, ι.graph.mult ι.rule (ι.liftedProduction z) S =
          (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).lastMult S
      rw [hc]
      refine ⟨fun f hf => ?_, ?_, ?_, fun S => ?_⟩
      · change f ∈ (x.2 ι.rule ι.prod).toList ++ (x.2 ι.target z).init at hf
        rcases List.mem_append.1 hf with hf | hf
        · rcases List.mem_append.1 hf with hf | hf
          · exact p1 f hf
          · rw [List.mem_singleton.1 hf]
            exact hlast
        · exact z1 f hf
      · exact (mem_inlineMarks_liftedProduction ι x.1.2.1 z).trans z2
      · rw [ι.graph_cost_liftedProduction, ProdChain.sum_append, p3, z3]
        rfl
      · rw [ι.graph_mult_liftedProduction_of_sum_eq_one hone, ProdChain.lastMult_append, z4]

/-- **Contracting productions are charged on their content**: along a run from a marked set `U` of
one-reference productions, a production has the first productions of its chain in `U`, is marked
exactly when its last production is, has the chain's summed surcharge and the last production's
references, and is charged `φ` of the chain's summed surcharge and the last reference count by every
family whose charge on every skeleton is one function `φ (surcharge, reference count)`. -/
theorem unitElimChain_run_invariant_and_charge (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R))
    (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (e : y.1.1.Production R),
        (∀ f ∈ (y.2 R e).init, f ∈ U) ∧
          ((⟨R, e⟩ : Σ R', y.1.1.Production R') ∈ y.1.2.1 ↔ (y.2 R e).last ∈ U) ∧
          y.1.1.cost R e = y.chainCharge G.cost R e ∧
          (∀ S : V, y.1.1.mult R e S = (y.2 R e).lastMult S) ∧
          ∀ (F : CostFamily V) (φ : ℝ → ℕ → ℝ),
            (∀ (H : Skeleton V) (R' : V) (q : H.Production R'),
              F.charge H R' q = φ (H.cost R' q) (∑ S, H.mult R' q S)) →
            F.charge y.1.1 R e = φ (y.chainCharge G.cost R e) (∑ S, (y.2 R e).lastMult S) := by
  intro y hy R e
  obtain ⟨h1, h2, h3, h4⟩ := unitElimChain_run_invariant G s U hU y hy R e
  refine ⟨h1, h2, h3, h4, fun F φ hF => ?_⟩
  rw [hF, h3]
  simp only [h4]

/-- **The law is carried along the chains**: along a run with chains, for any rows `Q` of `G`, the
rows putting on each production the product of `Q` along its chain give the image of every
derivation of `G` from `s` the probability the derivation has under `Q`. -/
theorem unitElimChain_run_rows (G : Skeleton V) (s : V) (U : Set (Σ R : V, G.Production R))
    (Q : G.ProdFun) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ τ : G.Derivation s,
        (y.1.2.2 τ).prob (fun R e => ((y.2 R e).toList.map fun f => Q f.1 f.2).prod) =
          τ.prob Q := by
  intro y hy
  induction hy with
  | refl =>
    intro τ
    change τ.prob (fun R p => ([(⟨R, p⟩ : Σ R', G.Production R')].map fun f => Q f.1 f.2).prod) = _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  | @tail x y _ hst ih =>
    obtain ⟨ι, -, rfl⟩ := hst
    intro τ
    have hrows : (fun R e => ((ι.stepChains x.2 R e).toList.map fun f => Q f.1 f.2).prod) =
        ι.carriedRows (fun R e => ((x.2 R e).toList.map fun f => Q f.1 f.2).prod) := by
      funext R e
      rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
      · rw [ι.stepChains_baseProduction, ι.carriedRows_baseProduction]
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
        obtain rfl := eq_of_heq h
        rw [ι.stepChains_liftedProduction, ι.carriedRows_liftedProduction, ProdChain.toList_append,
          List.map_append, List.prod_append]
    change (ι.contract (x.1.2.2 τ)).prob
      (fun R e => ((ι.stepChains x.2 R e).toList.map fun f => Q f.1 f.2).prod) = _
    rw [hrows, ι.prob_contract]
    exact ih τ

/-- Every skeleton a run with chains reaches from a productive skeleton is productive. -/
theorem unitElimChain_run_productive (G : Skeleton V) (s : V) (hprod : G.Productive)
    (U : Set (Σ R : V, G.Production R)) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
        y.1.1.Productive := by
  intro y hy
  induction hy with
  | refl => exact hprod
  | tail _ hst ih =>
    obtain ⟨ι, -, rfl⟩ := hst
    exact ι.graph_productive ih

/-- **The chain rows are a safe law of the reached skeleton**: along a run with chains, the rows
putting on each production the product of a proper, strictly positive, subcritical law along its
chain are a proper, strictly positive, subcritical law of the reached skeleton. -/
theorem unitElimChain_run_rows_isSafeLaw (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (P : G.ProdFun)
    (hP : G.IsProperLaw P ∧ G.IsPositiveLaw P ∧ G.IsSubcriticalLaw P) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      y.1.1.IsProperLaw (fun R e => ((y.2 R e).toList.map fun f => P f.1 f.2).prod) ∧
        y.1.1.IsPositiveLaw (fun R e => ((y.2 R e).toList.map fun f => P f.1 f.2).prod) ∧
        y.1.1.IsSubcriticalLaw (fun R e => ((y.2 R e).toList.map fun f => P f.1 f.2).prod) := by
  intro y hy
  induction hy with
  | refl =>
    have h : (fun R (p : G.Production R) =>
        ([(⟨R, p⟩ : Σ R', G.Production R')].map fun f => P f.1 f.2).prod) = P := by
      funext R p
      simp
    change G.IsProperLaw (fun R p => ([(⟨R, p⟩ : Σ R', G.Production R')].map _).prod) ∧
      G.IsPositiveLaw (fun R p => ([(⟨R, p⟩ : Σ R', G.Production R')].map _).prod) ∧
      G.IsSubcriticalLaw (fun R p => ([(⟨R, p⟩ : Σ R', G.Production R')].map _).prod)
    rw [h]
    exact hP
  | @tail x y _ hst ih =>
    obtain ⟨ι, -, rfl⟩ := hst
    have hrows : (fun R e => ((ι.stepChains x.2 R e).toList.map fun f => P f.1 f.2).prod) =
        ι.carriedRows (fun R e => ((x.2 R e).toList.map fun f => P f.1 f.2).prod) := by
      funext R e
      rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
      · rw [ι.stepChains_baseProduction, ι.carriedRows_baseProduction]
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
        obtain rfl := eq_of_heq h
        rw [ι.stepChains_liftedProduction, ι.carriedRows_liftedProduction, ProdChain.toList_append,
          List.map_append, List.prod_append]
    change ι.graph.IsProperLaw (fun R e => ((ι.stepChains x.2 R e).toList.map _).prod) ∧
      ι.graph.IsPositiveLaw (fun R e => ((ι.stepChains x.2 R e).toList.map _).prod) ∧
      ι.graph.IsSubcriticalLaw (fun R e => ((ι.stepChains x.2 R e).toList.map _).prod)
    rw [hrows]
    exact ⟨ι.isProperLaw_carriedRows ih.1, ι.isPositiveLaw_carriedRows ih.2.1,
      ι.isSubcriticalLaw_carriedRows ih.1 ih.2.2⟩

/-- **The chain rows are priced by exactly one share vector at every positive charge**: at every
state a run with chains reaches from a productive skeleton, the products along the chains of the
rows of the pricing `G.chart γ m`, at a positive charge `γ` and a share vector `m`, read on the
preconditioned reached skeleton, are at every positive charge the chart of exactly one share vector.
-/
theorem unitElimChain_run_rows_existsUnique_chart (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hprod : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (U : Set (Σ R : V, G.Production R)) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ γ' : (y.1.1.precondition s).ProdFun, (y.1.1.precondition s).IsPositiveCharge γ' →
        ∃! m' : (y.1.1.precondition s).ProdFun, (y.1.1.precondition s).IsShareVector m' ∧
          (y.1.1.precondition s).chart γ' m' = y.1.1.restrictProdFun s
            (fun R e => ((y.2 R e).toList.map fun f => G.chart γ m f.1 f.2).prod) := by
  intro y hy γ' hγ'
  have hQ := unitElimChain_run_rows_isSafeLaw G s U (G.chart γ m)
    (ChargedChartBijection.chart_mem hprod hγ hm) y hy
  have hpr := unitElimChain_run_productive G s hprod U y hy
  obtain ⟨-, hpr'⟩ := precondition_isPreconditioned_productive s hpr
  exact existsUnique_chart_eq_of_isSubcriticalLaw hpr'
    (IsProperLaw.restrictProdFun hQ.1 _) (isPositiveLaw_restrictProdFun _ _ hQ.2.1)
    (isSubcriticalLaw_restrictProdFun _ _ hQ.1.1 hQ.2.2) hγ'

end Skeleton

end PricedGrammars

end ChainHoldings

section ChainCharge

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The accumulated charge is carried along the chains**: along a run with chains, for every
charge `γ` of `G`, the image of a complete derivation `τ` of `G` accumulates, under the charge
reading `γ` along each production's chain, exactly the accumulated charge of `τ` under `γ`. -/
theorem unitElimChain_run_derivCharge_chainCharge (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (γ : G.ProdFun) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ τ : G.Derivation s,
        BlockLift.derivCharge (y.chainCharge γ) (y.1.2.2 τ) = BlockLift.derivCharge γ τ := by
  intro y hy τ
  have hrows := unitElimChain_run_rows G s U (fun R p => Real.exp (γ R p)) y hy τ
  have hrow : (fun R e => ((y.2 R e).toList.map fun f => Real.exp (γ f.1 f.2)).prod) =
      fun R e => Real.exp (y.chainCharge γ R e) := by
    funext R e
    simp only [UnitElimChainState.chainCharge, ProdChain.sum, Real.exp_list_sum, List.map_map]
    rfl
  rw [hrow, Derivation.prob_eq_exp_pathStat (fun _ _ => Real.exp_pos _),
    Derivation.prob_eq_exp_pathStat (fun _ _ => Real.exp_pos _)] at hrows
  simp only [Real.log_exp] at hrows
  rw [derivCharge_eq_pathStat, derivCharge_eq_pathStat]
  exact Real.exp_injective hrows

/-- **Unit-production elimination under a data-charge family**: along a run with one-reference
marks, for a family whose charge on every skeleton is one function `φ` of surcharge and reference
count, the accumulated charge of the image of a derivation `τ` on the reached skeleton is the
accumulated charge of `τ` on `G` plus, for every production of the reached skeleton, its number of
uses times its constant: `φ` of the chain's summed surcharge and its last production's references,
less the chain sum of the family's charges on `G`. -/
theorem unitElimChain_run_derivCharge_family (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (F : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ τ : G.Derivation s,
        BlockLift.derivCharge (F.charge y.1.1) (y.1.2.2 τ) =
          BlockLift.derivCharge (F.charge G) τ +
            ∑ e : Σ R : V, y.1.1.Production R,
              (ResidualLedger.prodCount y.1.1 e.2 (y.1.2.2 τ) : ℝ) *
                (φ (y.chainCharge G.cost e.1 e.2) (∑ S, (y.2 e.1 e.2).lastMult S) -
                  y.chainCharge (F.charge G) e.1 e.2) := by
  intro y hy τ
  have hcharge : F.charge y.1.1 = fun R e => y.chainCharge (F.charge G) R e +
      (φ (y.chainCharge G.cost R e) (∑ S, (y.2 R e).lastMult S) - y.chainCharge (F.charge G) R e)
          := by
    funext R e
    obtain ⟨-, -, hcost, hmult⟩ := unitElimChain_run_invariant G s U hU y hy R e
    rw [hF, hcost]
    simp only [hmult, add_sub_cancel]
  rw [hcharge, BlockLift.derivCharge_add, unitElimChain_run_derivCharge_chainCharge G s U _ y hy τ,
    BlockLift.derivCharge_eq_sum_prodCount y.1.1 _ (y.1.2.2 τ)]

end Skeleton

end PricedGrammars

end ChainCharge
