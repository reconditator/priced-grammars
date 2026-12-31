/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ReachAcyclicDerivations -- shake: keep (name)
public import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.Charge.ComponentSupplied.DiversityExits
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.StructureChange.DuplicationCutWitness
import PricedGrammars.StructureChange.GroupingDiversityBase

/-!
# Inlining between two all-exit rules keeps the Diversity base

Inlining a rule `X` at a child occurrence of a production `p` of a rule `R` (an `InlineSite`)
replaces `p` by the productions `p[i := x]`. When `R` and `X` are both *all-exit* (no production
of either references its own component, so neither lies on a cycle), the components of the inlined
skeleton are the components of `G`, and `R` stays all-exit. The Diversity base of the inlined
skeleton is then the base of `G` carried along the tree map: every export of `G` is kept, and the
base rows are the carried rows of the base rows. Preconditioning at a start keeps both at the
surviving rules.

## Main results

* `InlineSite.reach_graph`, `InlineSite.component_graph_eq` — reachability in the dependency graph
  of the inlined skeleton implies reachability in `G`, and, when `R` is all-exit, the components are
  those of `G`.
* `InlineSite.reach_graph_of_not_reach` — from a rule not reaching `R`, reachability in `G` is
  reachability in the inlined skeleton; `InlineSite.agreementOfNotReach` — such a rule agrees,
  below it, with itself in the inlined skeleton.
* `InlineSite.isAllExit_graph` — when the rule holding the reference is all-exit in `G`, it is
  all-exit in the inlined skeleton.
* `InlineSite.below_graph_baseProduction`, `InlineSite.below_graph_liftedProduction_mul` — the
  counts below the productions of the inlined skeleton, when `R` is all-exit (for the lifted
  productions, `X` as well).
* `InlineSite.diversityChargedLfp_graph`, `InlineSite.diversityRows_graph` — for `G` productive and
  `R` all-exit (for the rows, `X` as well), at equal shares, the cut solved charges of the inlined
  skeleton at every strictly positive `pool`, and its Diversity rows at every such `pool` whose
  value at the inlined rule is the sum of `below` over that rule's productions, the Diversity field
  of `G` among them.
* `InlineSite.derivationEntropy_carriedRows` — the carried rows keep every derivation entropy.
* `InlineSite.diversityExportVector_graph`, `InlineSite.diversityBase_rows_graph` — for `G`
  productive and `R` and `X` all-exit, the Diversity field of the inlined skeleton is that of `G`,
  and its base rows are the carried base rows of `G`.
* `InlineSite.precondition_diversityBase_rows`, `InlineSite.precondition_diversityExportVector` —
  under the same hypotheses, the base rows and the Diversity field of the preconditioned result.

## Modeling decisions

* **Glue and uniqueness.** The Diversity field of `G` is shown to be a Diversity export vector of
  the inlined skeleton (its derivation entropies are those of `G`, through the tree map); the
  uniqueness of export vectors identifies it with the Diversity field.
* **Solved charges by their fixed point.** The cut solved charges of the inlined skeleton are
  identified by exhibiting a nonnegative fixed point: the cut solved charges of `G` at every rule
  but `R`, and the all-exit value at `R`.

## Scope

The Diversity base in the all-exit case only; when `R` lies on a cycle the export can move
(`SelfLoopInlineWitness.field_before` and `SelfLoopInlineWitness.field_after`), and nothing is
stated here when only `X` does. Productive skeletons. The reach and agreement statements for a rule
not reaching `R` need neither hypothesis.

## Tags

diversity, inlining, all-exit, export vector, carried law, cut solved charges
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

open Condensation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-! ### The dependency graph of the inlined skeleton -/

omit [DecidableEq V] in
/-- The production holding the reference has the inlined rule among its children. -/
theorem mult_prod_target_ne_zero : G.mult ι.rule ι.prod ι.target ≠ 0 :=
  (Fin.pos ι.ref).ne'

omit [DecidableEq V] in
/-- The rule holding the reference references the inlined rule. -/
theorem refs_target : Refs G ι.rule ι.target := ⟨ι.prod, ι.mult_prod_target_ne_zero⟩

/-- A reference in the inlined skeleton is a path in `G`: the lifted production of a production `x`
of the inlined rule references what `prod` and `x` reference, through the inlined rule. -/
theorem reach_of_refs_graph {A B : V} (h : Refs ι.graph A B) : Condensation.ReachByStep G A B := by
  obtain ⟨e, he⟩ := h
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · exact Relation.TransGen.single ⟨q, he⟩
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    have hf := ι.block_frontierMult x B
    rw [graph_mult_liftedProduction] at he
    by_cases hp : G.mult ι.rule ι.prod B = 0
    · have hx0 : G.mult ι.target x B ≠ 0 := by
        split_ifs at hf <;> omega
      exact Relation.TransGen.head ι.refs_target (Relation.TransGen.single ⟨x, hx0⟩)
    · exact Relation.TransGen.single ⟨ι.prod, hp⟩

/-- **Reachability in the inlined skeleton implies reachability in `G`.** -/
theorem reach_graph {A B : V} (h : Condensation.ReachByStep ι.graph A B) :
    Condensation.ReachByStep G A B := by
  induction h with
  | single h => exact ι.reach_of_refs_graph h
  | tail _ h ih => exact ih.trans (ι.reach_of_refs_graph h)

/-- A reference of `G` from a rule other than `rule` is a reference of the inlined skeleton. -/
theorem refs_graph_of_ne {A B : V} (h : Refs G A B) (hA : A ≠ ι.rule) : Refs ι.graph A B := by
  obtain ⟨q, hq⟩ := h
  exact ⟨ι.baseProduction q (ι.sigma_ne_of_ne hA q), hq⟩

section AllExit

variable {ι} (hR : IsAllExit G ι.rule)
include hR

/-- The rule holding the reference is not reached back from anything it references. Here that rule
is all-exit. -/
theorem not_reflTransGen_rule {U : V} (hU : Refs G ι.rule U) :
    ¬ Relation.ReflTransGen (Refs G) U ι.rule := by
  obtain ⟨q, hq⟩ := hU
  intro h
  refine hR q ⟨U, ?_, hq⟩
  rw [mem_component_iff]
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨Relation.TransGen.single ⟨q, hq⟩, h⟩

/-- **The rule holding the reference lies on no cycle.** Here that rule is all-exit. -/
theorem not_reach_rule_rule : ¬ Condensation.ReachByStep G ι.rule ι.rule := fun h => by
  obtain ⟨U, hU, hUR⟩ := Relation.TransGen.head'_iff.1 h
  exact not_reflTransGen_rule hR hU hUR

/-- The rule holding the reference is in no other rule's component. Here the rule holding the
reference is all-exit. -/
theorem rule_not_mem_component {S : V} (hS : S ≠ ι.rule) : ι.rule ∉ component G S := by
  rw [mem_component_iff]
  rintro (h | ⟨h1, h2⟩)
  · exact hS h.symm
  · exact not_reach_rule_rule hR (h2.trans h1)

/-- The component of the rule holding the reference is the rule alone. Here that rule is all-exit.
-/
theorem mem_component_rule_iff {T : V} : T ∈ component G ι.rule ↔ T = ι.rule := by
  rw [mem_component_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact h
    · exact absurd (h1.trans h2) (not_reach_rule_rule hR)
  · exact Or.inl

omit hR in
/-- A path of `G` from a rule `A` to a rule that reaches `A` back is a path of the inlined skeleton,
when `rule` is not in the component of `A`. -/
theorem transGen_graph_of_reach {A : V} (hA : ι.rule ∉ component G A) {B : V}
    (h : Relation.TransGen (Refs G) A B) (hB : Condensation.ReachByStep G B A) :
    Relation.TransGen (Refs ι.graph) A B := by
  have hAR : A ≠ ι.rule := fun h => hA (h ▸ mem_component_self G A)
  induction h with
  | single h => exact Relation.TransGen.single (ι.refs_graph_of_ne h hAR)
  | @tail C B h1 h2 ih =>
    have hCA : Condensation.ReachByStep G C A := (Relation.TransGen.single h2).trans hB
    have hC : C ≠ ι.rule := by
      rintro rfl
      exact hA ((mem_component_iff G A ι.rule).2 (Or.inr ⟨h1, hCA⟩))
    exact (ih hCA).tail (ι.refs_graph_of_ne h2 hC)

/-- **The components of the inlined skeleton are the components of `G`.** Here the rule holding the
reference is all-exit. -/
theorem component_graph_eq (S : V) : component ι.graph S = component G S := by
  ext T
  rw [mem_component_iff, mem_component_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ι.reach_graph h1, ι.reach_graph h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · by_cases hS : S = ι.rule
      · subst hS
        exact absurd (h1.trans h2) (not_reach_rule_rule hR)
      · have hA := rule_not_mem_component hR hS
        have hT : T ∈ component G S := (mem_component_iff G S T).2 (Or.inr ⟨h1, h2⟩)
        have hA' : ι.rule ∉ component G T := by rw [component_eq_of_mem G hT]; exact hA
        exact Or.inr ⟨transGen_graph_of_reach hA h1 h2, transGen_graph_of_reach hA' h2 h1⟩

/-- **The rule holding the reference stays all-exit**: when it is all-exit in `G`, it is all-exit in
the inlined skeleton. -/
theorem isAllExit_graph : IsAllExit ι.graph ι.rule := by
  rintro e ⟨T, hT, hm⟩
  rw [component_graph_eq hR, mem_component_rule_iff hR] at hT
  subst hT
  exact not_reach_rule_rule hR (ι.reach_graph (Relation.TransGen.single ⟨e, hm⟩))

/-- A kept base production has, at every `pool`, the same count below it as in `G`. Here the rule
holding the reference is all-exit. -/
theorem below_graph_baseProduction (pool : V → ℝ) {S : V} (q : G.Production S)
    (hq : (⟨S, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) :
    below ι.graph pool S (ι.baseProduction q hq) = below G pool S q := by
  unfold below
  rw [component_graph_eq hR]
  rfl

variable (hX : IsAllExit G ι.target)
include hX

/-- **The count below a lifted production**: times the value of `pool` at the inlined rule, the
count below the lifted production of a production `x` of that rule is the count below `prod` times
the count below `x`, all read at the same `pool`. Here the rule holding the reference and the
inlined rule are both all-exit. -/
theorem below_graph_liftedProduction_mul (pool : V → ℝ) (x : G.Production ι.target) :
    below ι.graph pool ι.rule (ι.liftedProduction x) * pool ι.target =
      below G pool ι.rule ι.prod * below G pool ι.target x := by
  rw [Skeleton.below_eq_prod_of_isExit _ _ (isAllExit_graph hR _),
    Skeleton.below_eq_prod_of_isExit _ _ (hR _),
    Skeleton.below_eq_prod_of_isExit _ _ (hX x)]
  have h : pool ι.target = ∏ T, pool T ^ (if ι.target = T then 1 else 0) := by
    simp [pow_ite]
  rw [h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [← pow_add, ← pow_add, graph_mult_liftedProduction, ι.block_frontierMult]

end AllExit

/-! ### Cut solved charges and rows at the Diversity field of `G` -/

/-- The **values carried to the inlined skeleton**: the Diversity from-zero solve of `G` at `pool`
and equal shares at every rule but `rule`, and at `rule` the all-exit value `n / Σ below` of the
inlined skeleton, `n` its production count there and the sum over its productions there. JUNK VALUE:
`0` at `rule` where `Σ below = 0`. -/
noncomputable def inlinedCutValue (pool : V → ℝ) : V → ℝ := fun S =>
  if S = ι.rule then (ι.graph.n ι.rule : ℝ) / ∑ e, below ι.graph pool ι.rule e
  else G.diversityChargedLfp pool G.equalShares S

section AllExit

variable {ι} (hR : IsAllExit G ι.rule)
include hR

/-- At the Diversity charge of one `pool` on both skeletons, a kept base production has the cut
production charge it has in `G`, at states agreeing on the component of its rule. Here the rule
holding the reference is all-exit. -/
theorem prodCharge_cutGraph_baseProduction (pool : V → ℝ) (x x' : V → ℝ) {S : V} (q : G.Production
    S)
    (hq : (⟨S, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (hx : ∀ T ∈ component G S, x' T = x T) :
    (cutGraph ι.graph).prodCharge (charge ι.graph pool) x'
        (show (cutGraph ι.graph).Production S from ι.baseProduction q hq) =
      (cutGraph G).prodCharge (charge G pool) x (show (cutGraph G).Production S from q) := by
  unfold prodCharge
  unfold charge
  rw [below_graph_baseProduction hR]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T ∈ component G S
  · rw [cutGraph_mult_of_mem _ _ (by rw [component_graph_eq hR]; exact hT), cutGraph_mult_of_mem _ _
        hT,
      hx T hT]
    rfl
  · rw [cutGraph_mult_of_not_mem _ _ (by rw [component_graph_eq hR]; exact hT),
      cutGraph_mult_of_not_mem _ _ hT, Nat.cast_zero, zero_mul, zero_mul]

variable (hG : G.Productive) {pool : V → ℝ} (hpool : ∀ S, 0 < pool S)
include hG hpool

/-- **The cut solved charges of the inlined skeleton** at equal shares are the carried values. Here
`G` is productive, every production of `ι.rule` is an exit and `pool` is strictly positive. -/
theorem diversityChargedLfp_graph :
    ι.graph.diversityChargedLfp pool ι.graph.equalShares = ι.inlinedCutValue pool := by
  obtain ⟨hW, hWpos⟩ := G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool
    G.isShareVector_equalShares.1
  have hn := ι.graph.n_ne_zero
  have hsum_pos : 0 < ∑ e, below ι.graph pool ι.rule e :=
    Finset.sum_pos (fun e _ => below_pos ι.graph pool hpool _ e) (by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]
      exact Nat.pos_of_ne_zero (hn ι.rule))
  rw [diversityChargedLfp_eq]
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
    (G := cutGraph ι.graph) (m := ι.graph.equalShares)
    (charge_pos ι.graph pool hpool) (fun _ _ => one_pos) ⟨fun S => ?_, fun S => ?_⟩
  · unfold inlinedCutValue
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) hsum_pos.le
    · exact (hWpos S).le
  · by_cases hS : S = ι.rule
    · subst hS
      rw [Grouping.chargedPhiAtShares_cutGraph_of_isAllExit ι.graph pool _ _ (isAllExit_graph hR)]
      simp only [equalShares, unitCharge, one_mul]
      unfold inlinedCutValue
      rw [if_pos rfl]
    · have hfix := hW.2 S
      unfold inlinedCutValue
      rw [if_neg hS, ← hfix]
      unfold chargedPhiAtShares
      have hn : (cutGraph ι.graph).n S = (cutGraph G).n S := ι.graph_n_of_ne hS
      rw [hn]
      congr 1
      refine (ι.sum_graph_production_of_ne hS (fun e => ι.graph.equalShares S e *
        ((cutGraph ι.graph).prodCharge (charge ι.graph pool) (ι.inlinedCutValue pool)
          (show (cutGraph ι.graph).Production S from e))⁻¹)).trans
        (Finset.sum_congr rfl fun q _ => ?_)
      have hc := prodCharge_cutGraph_baseProduction hR pool (G.diversityChargedLfp pool
          G.equalShares)
        (ι.inlinedCutValue pool) q (ι.sigma_ne_of_ne hS q) (fun T hT => by
          have hT' : T ≠ ι.rule := fun h => rule_not_mem_component hR hS (h ▸ hT)
          unfold inlinedCutValue
          rw [if_neg hT'])
      change (1 : ℝ) * _ = 1 * _
      rw [← hc]

variable (hX : IsAllExit G ι.target)
include hX

/-- **The Diversity rows of the inlined skeleton** at `pool` and equal shares are the carried rows
of the Diversity rows of `G`. Here `G` is productive, every production of `ι.rule` and of `ι.target`
is an exit, and `pool` is strictly positive, its value at the target being the sum over the target's
productions of the products below them. -/
theorem diversityRows_graph (hfield : pool ι.target = ∑ x, below G pool ι.target x) :
    ι.graph.diversityRows pool ι.graph.equalShares =
      ι.carriedRows (G.diversityRows pool G.equalShares) := by
  have hG' := ι.graph_productive hG
  have hm' := ι.graph.isShareVector_equalShares
  have hbG : ∀ (T : V) (q : G.Production T), 0 < below G pool T q := below_pos G pool hpool
  have hXpos : 0 < pool ι.target := hpool _
  have hrow : ∀ (T : V) (hT : IsAllExit G T) (q : G.Production T),
      G.diversityRows pool G.equalShares T q =
      below G pool T q / ∑ q' : G.Production T, below G pool T q' := by
    intro T hT q
    rw [G.diversityRows_eq_div_of_isAllExit hG hpool G.isShareVector_equalShares hT q]
    simp only [equalShares, unitCharge, one_mul]
  have hlift : ∀ x : G.Production ι.target, below ι.graph pool ι.rule (ι.liftedProduction x) =
      below G pool ι.rule ι.prod * below G pool ι.target x / pool ι.target := fun x => by
    rw [← below_graph_liftedProduction_mul hR hX pool x, mul_div_cancel_right₀ _ hXpos.ne']
  have hsum : ∑ e, below ι.graph pool ι.rule e = ∑ q, below G pool ι.rule q := by
    rw [ι.sum_graph_production_rule, ← ι.sum_ne_prod_add (below G pool ι.rule)]
    congr 1
    · exact Finset.sum_congr rfl fun q _ => below_graph_baseProduction hR pool q.1 _
    · simp only [hlift]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hfield, mul_div_cancel_right₀ _ hXpos.ne']
  have he : ∀ T (e : ι.graph.Production T), ι.graph.equalShares T e = 1 := fun _ _ => rfl
  funext S e
  by_cases hS : S = ι.rule
  · subst hS
    rw [ι.graph.diversityRows_eq_div_of_isAllExit hG' hpool hm' (isAllExit_graph hR) e]
    simp only [he, one_mul]
    rw [hsum]
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [carriedRows_baseProduction, hrow _ hR, below_graph_baseProduction hR]
    · obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h
      rw [carriedRows_liftedProduction, hrow _ hR, hrow _ hX, ← hfield, hlift]
      field_simp
  · rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [carriedRows_baseProduction, diversityRows_apply, diversityRows_apply,
        diversityChargedLfp_graph hR hG hpool,
            diversityProdCharge_eq, diversityProdCharge_eq,
        diversityChargedLfp_graph hR hG hpool, ι.graph_n_of_ne hS]
      have hc := prodCharge_cutGraph_baseProduction hR pool (G.diversityChargedLfp pool
          G.equalShares)
        (ι.inlinedCutValue pool) q hq (fun T hT => by
          have hT' : T ≠ ι.rule := fun h => rule_not_mem_component hR hS (h ▸ hT)
          unfold inlinedCutValue
          rw [if_neg hT'])
      change 1 * ι.inlinedCutValue pool S / (_ * (cutGraph ι.graph).prodCharge _ _
        (show (cutGraph ι.graph).Production S from ι.baseProduction q hq)) =
        1 * _ / (_ * (cutGraph G).prodCharge _ _ (show (cutGraph G).Production S from q))
      unfold inlinedCutValue
      rw [if_neg hS, ← hc]
      rfl
    · exact absurd (Sigma.mk.inj_iff.1 hx).1 hS

end AllExit

/-! ### The export vector -/

/-- **The carried rows keep every derivation entropy**: the tree map is a bijection keeping every
likelihood. -/
theorem derivationEntropy_carriedRows (Q : G.ProdFun) (R : V) :
    ι.graph.derivationEntropy (ι.carriedRows Q) R = G.derivationEntropy Q R := by
  rw [derivationEntropy_eq, derivationEntropy_eq, ← (ι.contractEquiv R).tsum_eq]
  congr 1
  funext τ
  rw [contractEquiv_apply, prob_contract]

section AllExit

variable {ι} (hG : G.Productive) (hR : IsAllExit G ι.rule)
  (hX : IsAllExit G ι.target)
include hG hR hX

/-- **The Diversity field of `G` is a Diversity export vector** of the inlined skeleton at equal
shares. Here `G` is productive, every production of `ι.rule` is an exit and every production of
`ι.target` is an exit. -/
theorem isDiversityExportVector_graph :
    ι.graph.IsDiversityExportVector ι.graph.equalShares G.diversityExportVector := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hrows := diversityRows_graph hR hG hpool hX
    (ParentSplitWitness.diversityExportVector_eq_sum_below_of_isAllExit G hG hX)
  refine ⟨hpool, funext fun R => ?_⟩
  rw [exportMap_apply, hrows, derivationDiversity_eq, ι.derivationEntropy_carriedRows,
    ← derivationDiversity_eq, ← exportMap_apply]
  have h := (G.isDiversityExportVector_diversityExportVectorAt G.equalShares).2
  rw [← diversityExportVector_eq] at h
  exact congrFun h R

/-- **The Diversity field of the inlined skeleton is the Diversity field of `G`.** Here `G` is
productive, every production of `ι.rule` is an exit and every production of `ι.target` is an exit.
-/
theorem diversityExportVector_graph : ι.graph.diversityExportVector = G.diversityExportVector := by
  obtain ⟨huniq, hfield, -⟩ := ι.graph.diversityExportVectorAt_ticket (ι.graph_productive hG)
    ι.graph.equalShares ι.graph.isShareVector_equalShares
  rw [diversityExportVector_eq]
  exact huniq.unique hfield (isDiversityExportVector_graph hG hR hX)

/-- **The Diversity base rows of the inlined skeleton are the carried base rows of `G`.** Here `G`
is productive, every production of `ι.rule` is an exit and every production of `ι.target` is an
exit. -/
theorem diversityBase_rows_graph :
    ι.graph.diversityBase.rows = ι.carriedRows G.diversityBase.rows := by
  rw [diversityBase_rows, diversityBase_rows, diversityExportVector_graph hG hR hX]
  exact diversityRows_graph hR hG G.diversityExportVector_pos hX
    (ParentSplitWitness.diversityExportVector_eq_sum_below_of_isAllExit G hG hX)

end AllExit

/-- **Inlining between two all-exit rules keeps the Diversity base rows**: on a productive
`G`, when the rule holding the reference and the inlined rule are both all-exit, the
base rows of the preconditioned inlined skeleton are the carried base rows of `G`. -/
theorem precondition_diversityBase_rows (G : Skeleton V) (s : V)
    (hp : G.Productive) (ι : G.InlineSite) (hR : IsAllExit G ι.rule) (hX : IsAllExit G ι.target) :
    (ι.graph.precondition s).diversityBase.rows = ι.preconditionedRows s G.diversityBase.rows := by
  have hP := ι.graph.diversityBase_precondition (ι.graph_productive hp) s
  refine funext fun R => funext fun e => ?_
  rw [(hP R).2.2.2 e, diversityBase_rows_graph hp hR hX]
  rfl

/-- **Inlining between two all-exit rules keeps the Diversity field**: on a productive
`G`, when the rule holding the reference and the inlined rule are both all-exit, the Diversity
field of the preconditioned inlined skeleton at every surviving rule is the Diversity field of `G`
there. -/
theorem precondition_diversityExportVector (G : Skeleton V) (s : V)
    (hp : G.Productive) (ι : G.InlineSite) (hR : IsAllExit G ι.rule) (hX : IsAllExit G ι.target)
    (R : {R : V // R ∈ ι.graph.reachSet s}) :
    (ι.graph.precondition s).diversityExportVector R = G.diversityExportVector R.1 := by
  rw [(ι.graph.diversityBase_precondition (ι.graph_productive hp) s R).1,
    diversityExportVector_graph hp hR hX]

/-- From a rule that does not reach the rule holding the inlined reference, every rule reachable
in `G` is reachable in the inlined skeleton. -/
theorem reach_graph_of_not_reach {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite) {R T : V}
    (hR : ¬G.Reach R ι.rule) (h : G.Reach R T) : ι.graph.Reach R T := by
  rcases (G.reach_iff_eq_or_reach).1 h with rfl | hT
  · exact CountFlow.UsedReaches.refl
  · clear h
    refine (ι.graph.reach_iff_eq_or_reach).2 (Or.inr ?_)
    induction hT with
    | single h => exact .single (ι.refs_graph_of_ne h fun e => hR (e ▸ CountFlow.UsedReaches.refl))
    | tail hU h ih =>
      exact ih.tail (ι.refs_graph_of_ne h fun e =>
        hR (e ▸ (G.reach_iff_eq_or_reach).2 (Or.inr hU)))

/-- **Away from the rule holding the inlined reference the inlined skeleton agrees with `G`**:
from a rule that does not reach it, the reachable rules are the same in both skeletons, with the
same productions, multiplicities and surcharges. -/
noncomputable def agreementOfNotReach {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite) (R : V)
    (hR : ¬G.Reach R ι.rule) : G.ReachAgreement ι.graph R R where
  ruleEquiv := Equiv.subtypeEquivRight fun _ =>
    ⟨ι.reach_graph_of_not_reach hR, fun h =>
      (G.reach_iff_eq_or_reach).2 (((ι.graph.reach_iff_eq_or_reach).1 h).imp id ι.reach_graph)⟩
  ruleEquiv_root := rfl
  productionEquiv T := ι.baseEquiv T.1 fun h => hR (h ▸ T.2)
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end InlineSite

end Skeleton

end PricedGrammars
