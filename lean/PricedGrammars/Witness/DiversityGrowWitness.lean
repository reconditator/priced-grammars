/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.DepthLimitWitness
import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityStayExitClosedForm
import PricedGrammars.StructureChange.HandOnSafety
import PricedGrammars.StructureChange.ReplicatingDerivationCount
import PricedGrammars.StructureChange.SelfLoopWitnessDerivations

/-!
# The one-rule cyclic grammar s → a | ⟨s⟩ under a depth limit: the Diversity base need not
  return to the base, and the law at depth 0 on the terminal production

This module is a witness on the one-rule cyclic grammar `s → a | ⟨s⟩` (`DepthLimitWitness.graph`),
read on its grow skeleton `G^{≤K}`, the depth-limited copy of the grammar at a bound `K`.

* **Re-basing does not return to the base.** The Diversity family's base readout puts `√2/2` on the
  terminal production `a`. The grow skeleton at a bound `K ≥ 1` has no cycle and exactly `K`
  derivations from its start, one of each height `1, …, K`, so its own Diversity base readout is
  uniform on them: each has probability `1/K`, and the start puts `1/K` on the copy of `a`. As `K`
  grows this tends to `0`, not to `√2/2`: re-basing the Diversity family on the depth-limited
  grammar does not recover the base pricing of the grammar.
* **The law at depth 0.** At unit charge and equal shares, the grow skeleton at the bound `2`
  prices the copy `(s, 0)` with the law `(2/3, 1/3)`, and the production carrying `2/3` is the copy
  of the terminal production `a`, which references no rule.

## Main definitions

* `DepthLimitWitness.growExit` — the copy of the terminal production at a surviving copy of the
  rule.

## Main results

The pricing at the re-based Diversity charge (Diversity family, every bound `K ≥ 1`):

* `DepthLimitWitness.familyBaseRows_diversity_false` — the base puts `√2/2` on `a`.
* `DepthLimitWitness.natCard_growGrammar` — `G^{≤K}` has `K` derivations from its start.
* `DepthLimitWitness.prob_growGrammar` — each has probability `1/K` under the Diversity base
  readout of `G^{≤K}`.
* `DepthLimitWitness.sum_familyBaseRows_growStart` — that readout puts `1/K` on `a` at the start.
* `DepthLimitWitness.tendsto_sum_familyBaseRows_growStart` — along `K = j + 1`, this tends to `0`.
* `DepthLimitWitness.diversity_rebased_witness` — the base value on `a`, the uniform law, its value
  on `a` and the limit, together.

The law at depth 0 (bound `2`, unit charge, equal shares):

* `DepthLimitWitness.growChart_terminal_law` — at the copy `(s, 0)` there are two distinct
  productions `p`, `q` with `p` referencing no rule, priced `2/3` and `1/3` respectively.

## Modeling decisions

* **The bound.** The grow skeleton is formed only at a bound where it is not refused; on this
  grammar every bound `K ≥ 1` is unrefused (`DepthLimitWitness.not_isGrowRefused_of_pos`), and
  every statement here reads `G^{≤K}` at that proof (at the bound `2`, at
  `DepthLimitWitness.not_isGrowRefused`). The limit runs along `K = j + 1`, from the first
  unrefused bound `1`.
* **The pricing at the re-based charge** is the base readout `PricingReadout.familyBaseRows` of the
  Diversity family `UniformCostFamily.diversity`, read on the grow skeleton `growGrammar` at its
  start `growStart`; on any skeleton it is the Diversity base
  (`PricingReadout.familyBaseRows_diversity`).
* **`P(a)` on `G^{≤K}`** is the start row summed over the productions lying over `a` under
  forgetting the depth (`depthForgetProduction`); exactly one production does, `growExit`.
* **Uniformity** is the Diversity base's count on a part with no cycle below
  (`diversityExportVector_acyclicBelow_count`), the grow skeleton being ranked by the remaining
  depth (`growGrammar_rankDecreasing`) and admissible at the copied unit charge
  (`growGrammar_isAdmissibleGrammar`).
* **The count `K`** is read through the bijection of the grow skeleton's derivations onto the
  base derivations of height at most `K` (`growGrammar_derivations`) and the count of those
  (`DepthLimitWitness.natCard_height_le`).
* **The copied charge.** At depth 0 the grow skeleton is charged by `DepthLimitWitness.growUnit`,
  the unit charge read through forgetting the depth.
* **The named production.** At depth 0, `p` is the production of `(s, 0)` lying over the terminal
  production `false` of the witness, through `DepthLimitWitness.productionEquiv0`; "references no
  rule"
  is that its multiplicity is `0` at every surviving copy.

## Scope

One witness grammar. The re-basing statement is under the Diversity family only; nothing here says
whether the pricing at another cost family's re-based charge returns to its base as the bound grows.
The depth-0 law is at one bound, at the unit charge and equal shares; nothing general is claimed.

## Tags

witness, depth limit, grow skeleton, Diversity base, re-basing, uniform law, terminal production
-/

@[expose] public section
section RebasedDiversity

open scoped BigOperators

namespace PricedGrammars

namespace DepthLimitWitness

open Skeleton DerivationLaw GrammarCoarsening

/-- **The Diversity base of `s → a | ⟨s⟩` puts `√2/2` on the terminal production.** -/
theorem familyBaseRows_diversity_false :
    PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family Unit) graph () false =
      Real.sqrt 2 / 2 := by
  have hle : graph.IsStayExit () true false :=
    ⟨fun h => Bool.noConfusion h, fun p => by cases p; exacts [Or.inr rfl, Or.inl rfl],
      fun S => by cases S; rfl, fun S => rfl⟩
  change PricingReadout.familyBaseRows (diversityFamily Unit) graph () false = _
  rw [PricingReadout.familyBaseRows_diversity, diversityBase_rows,
    hle.diversityRows_exit_eq RigidSelfLoopWitness.skeleton_productive
      (fun S => graph.diversityExportVector_pos S) isShareVector_equalShares]
  change Real.sqrt (1 / 2) = _
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  linear_combination (1 / 4 : ℝ) * hs

/-- The grow skeleton of `s → a | ⟨s⟩` is not refused at any positive bound. -/
theorem not_isGrowRefused_of_pos (K : ℕ) [NeZero K] : ¬ graph.IsGrowRefused () K := fun h =>
  (graph.isGrowRefused_iff ()).1 h
    ⟨leafDeriv, height_leafDeriv_le.trans (Nat.one_le_iff_ne_zero.2 (NeZero.ne K))⟩

/-- **The grow skeleton of `s → a | ⟨s⟩` at a bound `K ≥ 1` has exactly `K` derivations** from its
start. -/
theorem natCard_growGrammar (K : ℕ) [NeZero K] :
    Nat.card ((graph.growGrammar () K (not_isGrowRefused_of_pos K)).Derivation
      (graph.growStart () K (not_isGrowRefused_of_pos K))) = K := by
  obtain ⟨c, hst, -, -, hbij, -⟩ :=
    graph.growGrammar_derivations () (not_isGrowRefused_of_pos K) graph.unitCharge
  refine (Nat.card_univ.symm.trans (Nat.card_congr hbij.equiv)).trans ?_
  exact natCard_height_le K

/-- **The Diversity base of the grow skeleton is uniform**: for `s → a | ⟨s⟩` at a bound `K ≥ 1`,
every derivation from its start has probability `1/K`. -/
theorem prob_growGrammar (K : ℕ) [NeZero K]
    (τ' : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Derivation
      (graph.growStart () K (not_isGrowRefused_of_pos K))) :
    τ'.prob (PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
      (graph.growGrammar () K (not_isGrowRefused_of_pos K))) = 1 / K := by
  have hK := not_isGrowRefused_of_pos K
  have hadm := graph.growGrammar_isAdmissibleGrammar () (γ := graph.unitCharge)
    (fun _ _ _ => one_pos) hK
  have hR := (graph.growGrammar () K hK).isAcyclicBelow_of_isAcyclic
    ⟨_, graph.growGrammar_rankDecreasing () K hK⟩ hadm.productive (graph.growStart () K hK)
  have h := ((graph.growGrammar () K hK).diversityExportVector_acyclicBelow_count
    hadm.productive hR).2 _ ((Condensation.mem_downClosure _ _ _).2 (Or.inl rfl))
  change τ'.prob (PricingReadout.familyBaseRows (diversityFamily _)
    (graph.growGrammar () K hK)) = _
  rw [PricingReadout.familyBaseRows_diversity, h.2.2.2.2 τ', natCard_growGrammar]

/-- A production of the grow skeleton of `s → a | ⟨s⟩` at a bound `K ≥ 1` copying the terminal
production references nothing. -/
theorem growGrammar_mult_eq_zero (K : ℕ) [NeZero K]
    {x : graph.GrowRule () K (not_isGrowRefused_of_pos K)}
    (q : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Production x)
    (hq : graph.depthForgetProduction q.1 = false)
    (S : graph.GrowRule () K (not_isGrowRefused_of_pos K)) :
    (graph.growGrammar () K (not_isGrowRefused_of_pos K)).mult x q S = 0 := by
  by_contra h
  have h' : (graph.depthReplicate K).mult x.1 q.1 S.1 ≠ 0 := h
  have := (depthReplicate_mult_ne_zero
    (((graph.depthReplicate K).mem_keptProductiveMask (graph.depthMask K)).1 q.2).1 h').2
  change graph.mult () (graph.depthForgetProduction q.1) S.1.1 ≠ 0 at this
  rw [hq] at this
  exact this rfl

/-- **The copy of the terminal production** at a surviving copy of the rule, in the grow skeleton of
`s → a | ⟨s⟩` at a bound `K ≥ 1`. -/
noncomputable def growExit (K : ℕ) [NeZero K]
    (x : graph.GrowRule () K (not_isGrowRefused_of_pos K)) :
    (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Production x :=
  have hmem : (⟨false, fun y => (Nat.not_lt_zero _ y.2.isLt).elim⟩ :
      (graph.depthReplicate K).Production x.1) ∈ graph.depthMask K x.1 :=
    (graph.mem_depthMask _).2 fun y => (Nat.not_lt_zero _ y.2.isLt).elim
  ⟨_, ((graph.depthReplicate K).mem_keptProductiveMask (graph.depthMask K)).2
    ⟨hmem, fun _ hS => absurd rfl (depthReplicate_mult_ne_zero hmem hS).2⟩⟩

open scoped Classical in
/-- **The pricing at the re-based charge puts `1/K` on `a`**: at the start of the grow skeleton of
`s → a | ⟨s⟩` at a bound `K ≥ 1`, the Diversity base summed over the productions copying the
terminal production is `1/K`. -/
theorem sum_familyBaseRows_growStart (K : ℕ) [NeZero K] :
    ∑ q : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Production
        (graph.growStart () K (not_isGrowRefused_of_pos K)),
      (if graph.depthForgetProduction q.1 = false then
        PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
          (graph.growGrammar () K (not_isGrowRefused_of_pos K))
          (graph.growStart () K (not_isGrowRefused_of_pos K)) q
      else 0) = 1 / K := by
  set q0 := growExit K (graph.growStart () K (not_isGrowRefused_of_pos K))
  have h0 : graph.depthForgetProduction q0.1 = false := rfl
  have hk : ∀ q : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Production
      (graph.growStart () K (not_isGrowRefused_of_pos K)), q.1 ∈ graph.depthMask K _ :=
    fun q => (((graph.depthReplicate K).mem_keptProductiveMask (graph.depthMask K)).1 q.2).1
  rw [Fintype.sum_eq_single q0 fun q hq => if_neg fun h => hq (Subtype.ext
    (eq_of_mem_depthMask (hk q) (hk q0) (h.trans h0.symm))),
    if_pos h0]
  have hm := growGrammar_mult_eq_zero K q0 h0
  have hp := prob_growGrammar K (.node q0 fun S j => (Fin.cast (hm S) j).elim0)
  rw [Derivation.prob_node, Finset.prod_eq_one fun c _ => (Fin.cast (hm c.1) c.2).elim0,
    mul_one] at hp
  exact hp

open scoped Classical in
/-- **The value on `a` of the pricing at the re-based Diversity charge for `s → a | ⟨s⟩` tends to
`0`** as the bound grows, along `K = j + 1` (every bound `K ≥ 1` is unrefused). -/
theorem tendsto_sum_familyBaseRows_growStart :
    Filter.Tendsto
      (fun j : ℕ =>
        letI : NeZero (j + 1) := ⟨Nat.succ_ne_zero j⟩
        ∑ q : (graph.growGrammar () (j + 1) (not_isGrowRefused_of_pos (j + 1))).Production
            (graph.growStart () (j + 1) (not_isGrowRefused_of_pos (j + 1))),
          (if graph.depthForgetProduction q.1 = false then
            PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
              (graph.growGrammar () (j + 1) (not_isGrowRefused_of_pos (j + 1)))
              (graph.growStart () (j + 1) (not_isGrowRefused_of_pos (j + 1))) q
          else 0))
      Filter.atTop (nhds 0) := by
  refine (tendsto_one_div_add_atTop_nhds_zero_nat).congr fun j => ?_
  have : NeZero (j + 1) := ⟨Nat.succ_ne_zero j⟩
  rw [sum_familyBaseRows_growStart (j + 1), Nat.cast_add, Nat.cast_one]

open scoped Classical in
/-- **The pricing at the re-based charge need not return to the base.** On the grammar `s → a | ⟨s⟩`
the Diversity base puts `√2/2` on `a`; on the grow skeleton at every bound `K ≥ 1` (never refused)
it gives every derivation from the start probability `1/K` and puts `1/K` on `a`, which tends to
`0`. -/
theorem diversity_rebased_witness :
    PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family Unit) graph ()
        false = Real.sqrt 2 / 2 ∧
    (∀ (K : ℕ) [NeZero K],
      ¬ graph.IsGrowRefused () K ∧
      (∀ τ' : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Derivation
          (graph.growStart () K (not_isGrowRefused_of_pos K)),
        τ'.prob (PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
          (graph.growGrammar () K (not_isGrowRefused_of_pos K))) = 1 / K) ∧
      ∑ q : (graph.growGrammar () K (not_isGrowRefused_of_pos K)).Production
          (graph.growStart () K (not_isGrowRefused_of_pos K)),
          (if graph.depthForgetProduction q.1 = false then
            PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
              (graph.growGrammar () K (not_isGrowRefused_of_pos K))
              (graph.growStart () K (not_isGrowRefused_of_pos K)) q
          else 0) = 1 / K) ∧
    Filter.Tendsto
      (fun j : ℕ =>
        letI : NeZero (j + 1) := ⟨Nat.succ_ne_zero j⟩
        ∑ q : (graph.growGrammar () (j + 1) (not_isGrowRefused_of_pos (j + 1))).Production
            (graph.growStart () (j + 1) (not_isGrowRefused_of_pos (j + 1))),
          (if graph.depthForgetProduction q.1 = false then
            PricingReadout.familyBaseRows (UniformCostFamily.diversity.{0}.family _)
              (graph.growGrammar () (j + 1) (not_isGrowRefused_of_pos (j + 1)))
              (graph.growStart () (j + 1) (not_isGrowRefused_of_pos (j + 1))) q
          else 0))
      Filter.atTop (nhds 0) :=
  ⟨familyBaseRows_diversity_false, fun K _ => ⟨not_isGrowRefused_of_pos K, prob_growGrammar K,
    sum_familyBaseRows_growStart K⟩, tendsto_sum_familyBaseRows_growStart⟩

end DepthLimitWitness

end PricedGrammars

end RebasedDiversity

section TerminalAtDepthZero

namespace PricedGrammars

namespace DepthLimitWitness

open Skeleton

/-- **The law at depth `0`, on the terminal production.** At the copy `(s, 0)` of the grow skeleton
at the bound `2` (not refused), under the copied unit charge and equal shares, the production lying
over the terminal production references no rule and is priced `2/3`; the other production is
priced `1/3`. -/
theorem growChart_terminal_law :
    ∃ p q : (graph.growGrammar () 2 not_isGrowRefused).Production
        ⟨⟨(), 0⟩, mem_reachSet_zero⟩, p ≠ q ∧
      (∀ x, (graph.growGrammar () 2 not_isGrowRefused).mult ⟨⟨(), 0⟩, mem_reachSet_zero⟩ p x = 0) ∧
      (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
        (graph.growGrammar () 2 not_isGrowRefused).equalShares
        ⟨⟨(), 0⟩, mem_reachSet_zero⟩ p = 2 / 3 ∧
      (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
        (graph.growGrammar () 2 not_isGrowRefused).equalShares
        ⟨⟨(), 0⟩, mem_reachSet_zero⟩ q = 1 / 3 := by
  refine ⟨productionEquiv0.symm false, productionEquiv0.symm true, fun h => ?_,
    growGrammar_mult_eq_zero 2 (x := x0) _ (productionEquiv0.apply_symm_apply false), ?_, ?_⟩
  · have := congrArg productionEquiv0 h
    simp at this
  · change (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares x0
      (productionEquiv0.symm false) = 2 / 3
    rw [chart_eq, pricingOutput_apply, growChargedLfp_eq, n_x0, prodCharge_x0,
      Equiv.apply_symm_apply, growSolvedCharge_x0]
    simp only [equalShares, unitCharge]
    norm_num
  · change (graph.growGrammar () 2 not_isGrowRefused).chart growUnit
      (graph.growGrammar () 2 not_isGrowRefused).equalShares x0
      (productionEquiv0.symm true) = 1 / 3
    rw [chart_eq, pricingOutput_apply, growChargedLfp_eq, n_x0, prodCharge_x0,
      Equiv.apply_symm_apply, growSolvedCharge_x0]
    simp only [equalShares, unitCharge]
    norm_num

end DepthLimitWitness

end PricedGrammars

end TerminalAtDepthZero
