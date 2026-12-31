/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.MaskShares
public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.CounterAutomata
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.NamedLawSupport
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Conditioned laws as named laws

Three ways of conditioning the pricing output `P = chart γ m` of an admissible grammar — on the
derivations a tree automaton accepts, on the derivations using only a kept set of productions, and
on the derivations of height at most a bound — each produce a law on a new skeleton. This module
shows that each such law is the named law (`Skeleton.namedRows`) of a weight table that
simply carries `P(p|R)` to every copy of a production, and that the table meets the hypotheses of
the chart theorem `NamedLaw.door`: strictly positive weights with a finite size-weighted total. The
tree total of the table is, in each case, the probability that conditions: the evaluation
probability `β(R, q)` of the automaton (and the acceptance probability at the fresh start), the
kept probability, and the height-bounded mass.

## Main results

* `Skeleton.TreeAutomaton.constrained_namedLaw_door` — on an admissible grammar at a share
  vector, with the constraint of the automaton not refused, on the constrained grammar from its
  fresh start: the carried weights (`P(p|R)` at a replicated
  production, `1` at a fresh start production) are strictly positive, their tree total is
  `β(R, q)` at a copy and `Σ_{q accepting} β(s, q)` at the fresh start, their named law is the
  conditional law given acceptance, and their size-weighted total from the fresh start is at most
  `1 + 𝔼_P|τ|`, finite.
* `Skeleton.heightAutomaton_namedLaw_door` — the same at the height automaton with bound
  `K`, assuming some derivation from `s` has height at most `K`.
* `Skeleton.mask_namedLaw_door` — on an admissible grammar at a share vector, for a kept family
  within which the start `s` derives, on the restriction along it at `s`: the weights `P` on its
  productions are strictly positive, their tree total is the kept probability, their named law is
  `Skeleton.maskConditionedRowsAt` of `ConditionedKeptLaw`, and their size-weighted total is
  finite from every rule. `Skeleton.keptConditionedRow_eq_dite_maskConditionedRowsAt` — on a
  grammar, at a rule of the restriction (every rule deriving within the family is one),
  the conditioned row of `G` at a production of the family is the restriction's row through its
  production embedding, and `0` at the productions the restriction drops.
  `Skeleton.maskSub_namedLaw_totals` — an analogue at a kept set (the mask of a kept set, not
  pruned, whether or not the start derives within it): the weights are strictly positive,
  their tree total is the kept probability and their size-weighted total is finite at every rule.
* `Skeleton.depth_namedLaw_door` — on an admissible grammar at a share vector, for a depth
  limit that is not refused: the weights `P` carried to every copy of the grow skeleton are
  strictly positive, their tree total at the copy `(R, d)` is the height-bounded mass
  `heightMass P (K − d) R`, their named law is `Skeleton.depthConditionedRows` (both of
  `ConditionedKeptLaw`), and their size-weighted total is finite from every copy.
* Supporting identities: `NamedLaw.namedRows_apply_treeTotal` (the named law written with
  tree totals, at nonnegative weights); `Skeleton.prod_pow_precondition_mult` (a
  product over the rules of a preconditioned skeleton raised to multiplicities);
  `TreeSystem.treeTotal_restrictToKept` (tree totals on the restriction along a kept family
  are those of `G` at the table zeroed off the family);
  `TreeSystem.treeTotal_eq_zero_of_not_isMaskProductive` (where the start does not derive within
  the family, so that no restriction is formed, the tree total zeroed off the family is `0`);
  `TreeSystem.derivFactor_eq_prod_uses` (the accumulated factor of a derivation is the product
  over its applications) and `TreeSystem.uses_mem_of_derivFactor_ne_zero` (a
  derivation of nonzero factor at a table zeroed off a family stays within it);
  `Skeleton.treeTotal_restrictToKept`,
  `Skeleton.treeTotal_growGrammar`,
  `Skeleton.TreeAutomaton.treeTotal_constrainedProdFun_some`,
  `Skeleton.TreeAutomaton.treeTotal_constrainedProdFun_constrainedStart` (the three tree
  totals); `Skeleton.TreeAutomaton.prob_constrainedProdFun_of_constrainedForget` (the
  carried weight of a constrained derivation is the start value times the probability of its
  forgotten derivation); the size comparisons `Skeleton.sizeTotal_keptProdFun_le`,
  `Skeleton.sizeTotal_growGrammar_le` and
  `Skeleton.TreeAutomaton.sizeTotal_constrainedProdFun_le`.
* Over the restriction to the productive part: `Skeleton.prod_pow_restrictToProductive_mult`
  (a product over its rules raised to multiplicities is the product over all rules; along a kept
  family it is `Skeleton.prod_pow_restrictToKept_mult` of
  `PricedGrammars.StructureChange.KeptRestriction`);
  `Skeleton.heightAutomaton_not_isConstrainRefused` (the height
  automaton's constraint is not refused when some derivation has height at most `K`).
* `NamedLaw.namedRows_nonneg` — the named law of a nonnegative weight table is nonnegative.
* `NamedLaw.treeTotal_ne_top_of_reach` — finite tree totals carry from a rule to every rule
  it reaches through productions of positive weight, when none of those has tree total `0`.
* `NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos` — for a nonnegative table, every rule
  referenced by a production of positive named-law weight has a tree total neither `0` nor
  `∞`.
* `NamedLaw.namedRows_pos` — for a nonnegative table, the named law is positive at a
  production of positive weight whose own rule and referenced rules have positive finite
  tree totals.
* `NamedLaw.namedRows_eq_self_of_treeTotal_eq_one` — a nonnegative table whose tree total
  is `1` at every rule is its own named law.

## Modeling decisions

* **The skeletons are the ones.** The constrained grammar `constrainedGrammar s hs` is read from
  its fresh start `constrainedStart s hs` (formed under the proof `hs` that the constraint is not
  refused, that is, that the fresh start derives along the transitions); the masked grammar is
  the restriction along the kept family `A` at `s`, `restrictToKept A s hs` (formed under the
  proof `hs` that `s` derives within `A`: masking, then keeping what the start still reaches, as
  one step); the depth limit is the grow skeleton `growGrammar s K`. The weights are the
  production functions read there: `constrainedProdFun s hs P (fun _ => 1)`, `keptProdFun A s hs
  P`, and
  `P x.1.1 (depthForgetProduction e.1)` on the grow skeleton.
* **Weights name a law; nothing is installed here.** The weights are the pricing output `P`
  carried along the change of skeleton. Each theorem identifies the named law of these weights
  with the conditioned rows (`conditionalRows`, `maskConditionedRowsAt`,
  `depthConditionedRows`); what a grammar installs is the share vector the chart reads off that
  law, which `NamedLaw.door` supplies once its hypotheses (proved here) are met.
* **Tree totals in `[0, ∞]`.** `NamedLaw.treeTotal` is a tree total in `ℝ≥0∞`; the
  conditioning probabilities are compared through `ENNReal.ofReal` (the evaluation probabilities
  and the height-bounded mass are real) or directly (the kept probability is in `ℝ≥0∞`).
* **Transport.** Tree totals carry over to a preconditioned skeleton at every reached rule
  (`TreeSystem.treeTotal_precondition`); the constrained grammar is itself the restriction of the
  product skeleton with a fresh start along the transitions (`restrictToKept`), so its tree totals
  are read there directly; on the restriction along a kept family they carry over to `G` at the
  table zeroed off the family, at every rule of the restriction: a derivation of nonzero factor
  there stays within the family, so it is read from the restriction. On the grow
  skeleton the tree total is
  computed by descending induction on the depth, the children of a copy at depth `d` lying at depth
  `d + 1`.
* **Size.** The size-weighted total `NamedLaw.sizeTotal` is compared with that of `P` through the
  derivation maps of the library: the reading of the restriction along a kept family, the depth
  forgetting and the state forgetting, each injective and keeping the applied productions (the
  state forgetting adds the fresh root node, whence the `1 +`). Finiteness then comes from the
  finite expected size of a proper subcritical law (`tsum_nodeCount_mul_ofReal_prob_ne_top`).

## Scope

* Every chart theorem here assumes an admissible grammar (`IsAdmissibleGrammar`) priced at a share
  vector at its charge; the charge enters only through the positivity, properness and subcriticality
  of the pricing output (`ChargedChartBijection.chart_mem`), so the results hold at the general
  charge.
* The constraint theorem needs the constraint not refused; the height-automaton corollary
  replaces this by the existence of a derivation of height at most `K`. The depth theorem needs
  the depth limit not refused.
* The mask theorem assumes the start derives within the kept family, the condition under which the
  restriction is formed; where it does not, nothing is formed, and on a grammar the kept probability
  at the start is `0` (`Skeleton.keptProb_eq_zero_of_not_isMaskProductive`; for a general table,
  `TreeSystem.treeTotal_eq_zero_of_not_isMaskProductive`). It does not claim the kept probability
  positive. The size comparison assumes nothing beyond that the start derives within the family.
* The size bound for the constraint is read at the fresh start only; at the other rules of the
  constrained grammar finiteness is the content of `NamedLaw.door_of_start`, whose
  hypotheses `TreeAutomaton.constrained_admissible` supplies; it is not restated here. The bounds
  are upper bounds, not identities.
* The conclusions of the chart theorem itself (properness, subcriticality, the unique share vector)
  are not restated: this module proves its hypotheses and the identification of the named law.
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

/-! ### Reading through a preconditioning -/

section Generic

variable {W : Type*} [Fintype W] (H : Skeleton W) (r : W)

/-- Over the rules of the skeleton preconditioned at `r`, the product of a function of the
ambient rule raised to the multiplicities of a production is the product over all ambient rules:
a production of a reached rule references only reached rules. -/
theorem prod_pow_precondition_mult {M : Type*} [CommMonoid M]
    (R : {R : W // R ∈ H.reachSet r}) (e : (H.precondition r).Production R) (F : W → M) :
    ∏ S, F S.1 ^ (H.precondition r).mult R e S = ∏ y, F y ^ H.mult R.1 e y := by
  classical
  change ∏ S : {y // y ∈ H.reachSet r}, F S.1 ^ H.mult R.1 e S.1 = _
  rw [Finset.prod_coe_sort (H.reachSet r) (fun y => F y ^ H.mult R.1 e y)]
  refine Finset.prod_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hm : H.mult R.1 e y = 0
  · rw [hm, pow_zero]
  · exact absurd ((H.mem_reachSet).2 (H.reach_of_reach_of_mult_ne_zero
      ((H.mem_reachSet).1 R.2) e hm)) hy

/-- Over the rules of the restriction to the productive part at a productive start `r`, the
product of a function of the ambient rule raised to the multiplicities of a production is the
product over all ambient rules: a kept production of a surviving rule references only surviving
rules. -/
theorem prod_pow_restrictToProductive_mult {M : Type*} [CommMonoid M] (hr : H.IsProductive r)
    (R : {R : W // R ∈ H.productiveReachSet r hr}) (e : (H.restrictToProductive r hr).Production R)
    (F : W → M) :
    ∏ S, F S.1 ^ (H.restrictToProductive r hr).mult R e S = ∏ y, F y ^ H.mult R.1 e.1 y := by
  classical
  change ∏ S : {y // y ∈ H.productiveReachSet r hr}, F S.1 ^ H.mult R.1 e.1 S.1 = _
  rw [Finset.prod_coe_sort (H.productiveReachSet r hr) (fun y => F y ^ H.mult R.1 e.1 y)]
  refine Finset.prod_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hm : H.mult R.1 e.1 y = 0
  · rw [hm, pow_zero]
  · exact absurd ((H.mem_productiveReachSet hr).2
      (((H.mem_productiveReachSet hr).1 R.2).step e.1 e.2 hm)) hy

end Generic

end Skeleton

namespace NamedLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The named law written with tree totals**: at nonnegative weights the named law at a
production `p` of `R` is `ω(p)·Π_S Z_ω(S)^{c_p(S)} / Z_ω(R)`, the tree totals read in `ℝ`. -/
theorem namedRows_apply_treeTotal (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (R : V) (p : G.Production R) :
    G.namedRows ω R p =
      ω R p * (∏ S, treeTotal ω S ^ G.mult R p S).toReal / (treeTotal ω R).toReal := by
  rw [Skeleton.namedRows_apply, ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow, TreeSystem.sizeTransform_one_eq_treeTotal ω hω]
  rfl

end NamedLaw

namespace TreeSystem

variable {V : Type*} [Fintype V] {G : Skeleton V}

open Classical in
/-- The tree operator of the masked skeleton of a kept set at the restricted table, at every rule,
is the tree operator of `G` at the table zeroed off the mask. -/
theorem treeStep_maskSub_apply (A : G.KeptSet) (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (Y : V → ℝ≥0∞) {R : V} :
    treeStep (G := G.maskSub A) (fun T p => w T p.1) Y R
      = treeStep (fun T p => if p ∈ A T then w T p else 0) Y R := by
  rw [treeStep_apply _ _, treeStep_apply _ _]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_attach (A R) fun p => w R p * ∏ S, Y S ^ G.mult R p S

/-- **The accumulated factor of a derivation is the product over its applications**: the product
of the table's value at every production the derivation applies. -/
theorem derivFactor_eq_prod_uses (ζ : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V} (τ : G.Derivation R),
      ScoreTransform.derivFactor ζ τ = (τ.uses.map fun u => ζ u.1 u.2).prod
  | R, .node p ch => by
      rw [ScoreTransform.derivFactor_node, Skeleton.Derivation.uses_node, Multiset.map_cons,
        Multiset.prod_cons, EntropyLedger.prod_map_finsetSum]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => derivFactor_eq_prod_uses ζ _)

open Classical in
/-- **A derivation of nonzero factor at a table zeroed off a family `K` of productions stays within
`K`**: from a rule the start `s` reaches along productions of `K`, a derivation whose accumulated
factor at the table zeroed off `K` is nonzero applies only productions of `K`. -/
theorem uses_mem_of_derivFactor_ne_zero (K : ∀ R, Finset (G.Production R)) {s : V}
    (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V} (τ : G.Derivation R), CountFlow.UsedReaches G (fun T q => q ∈ K T) s R →
      ScoreTransform.derivFactor (fun T p => if p ∈ K T then w T p else 0) τ ≠ 0 →
      ∀ u ∈ τ.uses, u.2 ∈ K u.1 := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro hR h0
    rw [ScoreTransform.derivFactor_node] at h0
    have hp : p ∈ K R := by
      by_contra hp
      rw [if_neg hp, zero_mul] at h0
      exact h0 rfl
    have hch : ∀ S (k : Fin (G.mult R p S)), ∀ u ∈ (ch S k).uses, u.2 ∈ K u.1 :=
      fun S k => ih S k (hR.step p hp fun h => (Fin.cast h k).elim0) fun hc =>
        h0 (by rw [Finset.prod_eq_zero (Finset.mem_univ ⟨S, k⟩) hc, mul_zero])
    intro u hu
    rw [Skeleton.Derivation.uses_node, Multiset.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hp
    · obtain ⟨c, -, hc⟩ := Multiset.mem_sum.1 hu
      exact hch c.1 c.2 u hc

open Classical in
/-- **The tree total zeroed off a family `K` of productions vanishes where the restriction is not
formed**: at a rule the start reaches along productions of `K` that does not derive within `K`, the
tree total of `G` at the table zeroed off `K` is `0`. -/
theorem treeTotal_eq_zero_of_not_isMaskProductive (K : ∀ R, Finset (G.Production R)) {s : V}
    (w : ∀ T : V, G.Production T → ℝ≥0∞) {R : V}
    (hR : CountFlow.UsedReaches G (fun T q => q ∈ K T) s R) (hng : ¬ G.IsMaskProductive K R) :
    treeTotal (fun T p => if p ∈ K T then w T p else 0) R = 0 :=
  ENNReal.tsum_eq_zero.2 fun τ => by_contra fun h0 => by
    have hu := uses_mem_of_derivFactor_ne_zero K w τ hR h0
    exact hng (Skeleton.isMaskProductive_and_uses_mem_keptProductiveMask K τ hu).1

open Classical in
/-- **Tree totals on the restriction along a kept family**: at a start `s` that derives within the
family `K`, the tree total of the restriction along `K` at `s` at the restricted table is, at each
of its rules, the tree total of `G` at the table zeroed off `K` (a production of `K` left out of the
restriction references a rule that does not derive within `K`, of tree total `0`). -/
theorem treeTotal_restrictToKept (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s)
    (w : ∀ T : V, G.Production T → ℝ≥0∞) (x : {R : V // R ∈ G.keptReachSet K s hs}) :
    treeTotal (G := G.restrictToKept K s hs) (fun T p => w T.1 p.1) x
      = treeTotal (fun T p => if p ∈ K T then w T p else 0) x.1 := by
  have hx : CountFlow.UsedReaches G (fun T q => q ∈ K T) s x.1 :=
    ((G.mem_keptReachSet K hs).1 x.2).mono fun T q hq => ((G.mem_keptProductiveMask K).1 hq).1
  have hval : ∀ t : (G.restrictToKept K s hs).Derivation x,
      ScoreTransform.derivFactor (fun T p => if p ∈ K T then w T p else 0)
          ((G.restrictToKeptCoarsening K s hs).forget x t) =
        ScoreTransform.derivFactor (G := G.restrictToKept K s hs) (fun T p => w T.1 p.1) t := by
    intro t
    rw [derivFactor_eq_prod_uses, derivFactor_eq_prod_uses,
      GrammarCoarsening.Coarsening.uses_forget, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun u _ => ?_)
    exact if_pos ((G.mem_keptProductiveMask K).1 u.2.2).1
  change ∑' t : (G.restrictToKept K s hs).Derivation x, _ = ∑' τ : G.Derivation x.1, _
  simp only [← hval]
  refine (G.injective_restrictToKeptCoarsening_forget K s hs x).tsum_eq
    (f := fun τ : G.Derivation x.1 =>
      ScoreTransform.derivFactor (fun T p => if p ∈ K T then w T p else 0) τ)
    fun τ hτ => ?_
  have hu := uses_mem_of_derivFactor_ne_zero K w τ hx hτ
  exact G.exists_restrictToKeptCoarsening_forget_eq K s hs τ x.2
    (Skeleton.isMaskProductive_and_uses_mem_keptProductiveMask K τ hu).2

end TreeSystem

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A mask -/

/-- **The tree total of the restricted weights on the restriction along a kept family is the kept
probability**, at a start `s` that derives within the family `A`. -/
theorem treeTotal_restrictToKept (A : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive A s)
    (Q : G.ProdFun)
    (x : {R : V // R ∈ G.keptReachSet A s hs}) :
    NamedLaw.treeTotal (G.keptProdFun A s hs Q) x = G.keptProb Q A x.1 :=
  (TreeSystem.treeTotal_restrictToKept A s hs (fun T p => ENNReal.ofReal (Q T p))
    x).trans (keptProb_eq_treeTotal Q A x.1).symm

/-- **The size-weighted total on the restriction along a kept family is at most that of `G`**: at a
start `s` that derives within the family `A`, a derivation of the restriction along `A` at `s` is
read as a derivation of `G` applying the same productions, and distinct derivations stay distinct.
-/
theorem sizeTotal_keptProdFun_le (A : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive A s) (f : G.ProdFun) (x : {R : V // R ∈ G.keptReachSet A s hs}) :
    NamedLaw.sizeTotal (G.keptProdFun A s hs f) x ≤ NamedLaw.sizeTotal f x.1 := by
  classical
  have hval : ∀ t : (G.restrictToKept A s hs).Derivation x,
      (nodeCount ((G.restrictToKeptCoarsening A s hs).forget x t) : ℝ≥0∞) *
          ENNReal.ofReal (((G.restrictToKeptCoarsening A s hs).forget x t).prob f) =
        (nodeCount t : ℝ≥0∞) * ENNReal.ofReal (t.prob (G.keptProdFun A s hs f)) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget (G.restrictToKeptCoarsening A s hs) x t
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  change ∑' t : (G.restrictToKept A s hs).Derivation x, _ ≤ ∑' τ : G.Derivation x.1, _
  simp only [← hval]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (G.injective_restrictToKeptCoarsening_forget A s hs x)
    (fun τ : G.Derivation x.1 => (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob f))

/-- **The law conditioned on a kept family is a named law.** On an admissible grammar priced at a
share vector, at a start `s` that derives within the kept family `A`, on the restriction along
`A` at `s`: the weights `P(p|R)` of the pricing output on its productions are strictly positive,
their tree total is the kept probability, their named law is the conditioned law
`maskConditionedRowsAt`, and their size-weighted total is finite from every rule. -/
theorem mask_namedLaw_door (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (A : ∀ R, Finset (G.Production R)) (hs : G.IsMaskProductive A s) :
    (∀ x (e : (G.restrictToKept A s hs).Production x),
      0 < G.keptProdFun A s hs (G.chart γ m) x e) ∧
    (∀ x, NamedLaw.treeTotal (G.keptProdFun A s hs (G.chart γ m)) x =
      G.keptProb (G.chart γ m) A x.1) ∧
    (G.restrictToKept A s hs).namedRows (G.keptProdFun A s hs (G.chart γ m)) =
      G.maskConditionedRowsAt s (G.chart γ m) A hs ∧
    ∀ x, NamedLaw.sizeTotal (G.keptProdFun A s hs (G.chart γ m)) x ≠ ⊤ := by
  classical
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hZ := treeTotal_restrictToKept A s hs (G.chart γ m)
  refine ⟨fun x e => hPpos x.1 e.1, hZ, ?_, fun x => ne_top_of_le_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub x.1)
    (sizeTotal_keptProdFun_le A s hs (G.chart γ m) x)⟩
  have hω : ∀ x (e : (G.restrictToKept A s hs).Production x),
      0 ≤ G.keptProdFun A s hs (G.chart γ m) x e :=
    fun x e => (hPpos x.1 e.1).le
  funext x p
  rw [NamedLaw.namedRows_apply_treeTotal _ hω, hZ x]
  simp only [hZ]
  rw [prod_pow_restrictToKept_mult G s A hs x p (fun y => G.keptProb (G.chart γ m) A y),
    ENNReal.toReal_prod]
  simp only [ENNReal.toReal_pow]
  rfl

open Classical in
/-- **The conditioned row of `G` at a rule that derives within the family is the restriction's row,
and zero at the productions the restriction drops.** On `G`, for every table `Q`, family `A` of
productions, start `s` deriving within `A` and rule `x` of the restriction along `A` at `s` (every
rule deriving within `A` is one, at itself as start): at a production `p ∈ A x` the value `Q(p | x)
· Π_S z(S)^{c_p(S)} / z(x)` (`z` the real part of the kept probability) is the conditioned row
`maskConditionedRowsAt` at `p` through the restriction's production embedding when `p` is a kept
productive production, and `0` otherwise: a production of `A x` the restriction drops references a
rule that does not derive within `A`, whose kept probability is `0`. At the pricing output of an
admissible grammar at a share vector, the named law on the restriction (`mask_namedLaw_door`) is the
conditioned row of `G` at every production of the family, its zero entries included. -/
theorem keptConditionedRow_eq_dite_maskConditionedRowsAt (Q : G.ProdFun)
    (A : ∀ R, Finset (G.Production R)) (s : V) (hs : G.IsMaskProductive A s)
    (x : {R : V // R ∈ G.keptReachSet A s hs}) {p : G.Production x.1} (hp : p ∈ A x.1) :
    Q x.1 p * (∏ S : V, (G.keptProb Q A S).toReal ^ G.mult x.1 p S) /
        (G.keptProb Q A x.1).toReal =
      if h : p ∈ G.keptProductiveMask A x.1 then G.maskConditionedRowsAt s Q A hs x ⟨p, h⟩
      else 0 := by
  split_ifs with h
  · rfl
  · obtain ⟨S, hS, hng⟩ : ∃ S, G.mult x.1 p S ≠ 0 ∧ ¬ G.IsMaskProductive A S := by
      by_contra hc
      exact h ((G.mem_keptProductiveMask A).2
        ⟨hp, fun S hS => by_contra fun hn => hc ⟨S, hS, hn⟩⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ S)
      (by rw [keptProb_eq_zero_of_not_isMaskProductive Q A hng, ENNReal.toReal_zero,
        zero_pow hS]),
      mul_zero, zero_div]

/-- **The pricing output on the mask of a kept set, unpruned**: on an admissible grammar priced at
a share vector, for a kept set `A` (whether or not the start derives within it), the weights
`P(p|R)` of the pricing output on the kept productions are strictly positive, their tree total
at every rule is the kept probability, and their size-weighted total is finite at every rule.
It is an analogue of `mask_namedLaw_door` at a kept set (the mask of a kept set, not pruned), not
a statement at the refused case: where the start does not derive within a family the mask is
refused and nothing is formed. -/
theorem maskSub_namedLaw_totals (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (A : G.KeptSet) :
    (∀ R (e : (G.maskSub A).Production R), 0 < G.maskRestrict A (G.chart γ m) R e) ∧
    (∀ R, NamedLaw.treeTotal (G.maskRestrict A (G.chart γ m)) R =
      G.keptProb (G.chart γ m) A R) ∧
    ∀ R, NamedLaw.sizeTotal (G.maskRestrict A (G.chart γ m)) R ≠ ⊤ := by
  classical
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  refine ⟨fun R e => hPpos R e.1, fun R => ?_, fun R => ?_⟩
  · exact (TreeSystem.treeTotal_maskSub A (fun T p => ENNReal.ofReal (G.chart γ m T p)) R).trans
      (keptProb_eq_treeTotal (G.chart γ m) A R).symm
  have hsome : ∀ t : (G.maskSub A).Derivation R, (G.maskForget A t).isSome := fun t => by
    obtain ⟨σ, hσ⟩ := G.exists_maskForget_eq_some A t
    rw [hσ]
    rfl
  have hg : ∀ t : (G.maskSub A).Derivation R,
      G.maskForget A t = some ((G.maskForget A t).get (hsome t)) :=
    fun t => (Option.some_get _).symm
  have hval : ∀ t : (G.maskSub A).Derivation R,
      (DerivationLaw.nodeCount ((G.maskForget A t).get (hsome t)) : ℝ≥0∞) *
          ENNReal.ofReal (((G.maskForget A t).get (hsome t)).prob (G.chart γ m)) =
        (DerivationLaw.nodeCount t : ℝ≥0∞) *
          ENNReal.ofReal (t.prob (G.maskRestrict A (G.chart γ m))) := by
    intro t
    have hp : t.prob (G.maskRestrict A (G.chart γ m)) =
        ((G.maskForget A t).get (hsome t)).prob (G.chart γ m) :=
      prob_restrict_of_maskForget (G.chart γ m) A t (hg t)
    rw [hp, ← Derivation.card_uses, ← Derivation.card_uses, uses_maskForget A t (hg t),
      Multiset.card_map]
  refine ne_top_of_le_ne_top (tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub R) ?_
  change ∑' t : (G.maskSub A).Derivation R, _ ≤ ∑' τ : G.Derivation R, _
  simp only [← hval]
  refine ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun t : (G.maskSub A).Derivation R => (G.maskForget A t).get (hsome t))
    (fun t₁ t₂ h => maskForget_injective A t₁ t₂ (hg t₁) ?_) _
  have h₂ := hg t₂
  simp only at h
  rwa [← h] at h₂

/-! ### A depth limit -/

section Depth

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- Over the depth values of a child rule, a production of the copy `⟨R, d⟩` of the depth
replication kept by the depth kept set raises the height-bounded masses at the bounds `K − k` to
the power of its references: the result is the mass at the bound `K − d − 1` raised to the number
of references of the production it comes from. -/
theorem prod_heightMass_pow_depthUnrolled_mult (Q : G.ProdFun) {K : ℕ} [NeZero K] {R : V}
    {d : Fin K}
    {e : (G.depthReplicate K).Production ⟨R, d⟩} (he : e ∈ G.depthMask K ⟨R, d⟩) (S : V) :
    ∏ k : Fin K, ENNReal.ofReal (G.heightMass Q (K - k) S) ^
        (G.depthReplicate K).mult ⟨R, d⟩ e ⟨S, k⟩ =
      ENNReal.ofReal (G.heightMass Q (K - d - 1) S) ^ G.mult R (G.depthForgetProduction e) S := by
  by_cases hd : (d : ℕ) + 1 < K
  · rw [Finset.prod_eq_single (⟨(d : ℕ) + 1, hd⟩ : Fin K) (fun k _ hk => by
      rw [depthReplicate_mult_of_ne he S k fun h => hk (Fin.ext h), pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), depthReplicate_mult_succ hd he S, Nat.sub_sub]
    rfl
  · have hlast : (d : ℕ) + 1 = K := by have := d.isLt; omega
    have hm : G.mult R (G.depthForgetProduction e) S = 0 :=
      (G.mem_depthMask_of_last (x := ⟨R, d⟩) hlast e).1 he S
    rw [hm, pow_zero]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [depthReplicate_mult_of_ne he S k (by have := k.isLt; omega), pow_zero]

variable (s : V) (K : ℕ) [NeZero K]

/-- On the grow skeleton of a depth limit `K` that is not refused, the product over the rules of the
height-bounded masses at their remaining bounds, raised to the references of a production of the
copy `(R, d)`, is the mass at the bound `K − d − 1` raised to the numbers of references of the
production it comes from. -/
theorem prod_heightMass_pow_growGrammar_mult (hnr : ¬ G.IsGrowRefused s K) (Q : G.ProdFun)
    (x : G.GrowRule s K hnr)
    (e : (G.growGrammar s K hnr).Production x) :
    ∏ S : G.GrowRule s K hnr, ENNReal.ofReal (G.heightMass Q (K - S.1.2) S.1.1) ^
        (G.growGrammar s K hnr).mult x e S =
      ∏ S : V, ENNReal.ofReal (G.heightMass Q (K - x.1.2 - 1) S) ^
        G.mult x.1.1 (G.depthForgetProduction e.1) S := by
  have h := prod_pow_restrictToKept_mult (G.depthReplicate K) (depthStart s K) (G.depthMask K)
    (isMaskProductive_of_not_isGrowRefused hnr) x e
    (fun y => ENNReal.ofReal (G.heightMass Q (K - y.2) y.1))
  refine h.trans ?_
  change ∏ y : Σ _ : V, Fin K, ENNReal.ofReal (G.heightMass Q (K - y.2) y.1) ^
    (G.depthReplicate K).mult x.1 e.1 y = _
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ =>
    prod_heightMass_pow_depthUnrolled_mult (R := x.1.1) (d := x.1.2) Q
      (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 S

/-- The one-step recursion of the height-bounded mass read on the grow skeleton of a depth limit `K`
that is not refused: at a surviving copy `(R, d)` the masses at the bound `K − d − 1` below the
productions the grow skeleton keeps sum, weighted by a strictly positive law `Q`, to the mass at the
bound `K − d`. -/
theorem sum_growGrammar_heightMass {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hnr) :
    ∑ e : (G.growGrammar s K hnr).Production x, Q x.1.1 (G.depthForgetProduction e.1) *
        ∏ S : V, G.heightMass Q (K - x.1.2 - 1) S ^ G.mult x.1.1 (G.depthForgetProduction e.1) S =
      G.heightMass Q (K - x.1.2) x.1.1 := by
  have hh := (heightMass_pos_of_isMaskProductive hQ
    (isMaskProductive_growRule_of_not_isGrowRefused hnr x)).ne'
  have h := sum_depthConditionedRows hnr Q x hh
  simp only [depthConditionedRows_apply] at h
  rwa [← Finset.sum_div, div_eq_one_iff_eq hh] at h

/-- **The tree total of the grow skeleton is the height-bounded mass**: at a strictly positive law
`Q` carried to every copy, the tree total from the surviving copy `(R, d)` of a depth limit that
is not refused is the probability under `Q` that a derivation from `R` has height at most
`K − d`. -/
theorem treeTotal_growGrammar {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hnr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hnr) :
    NamedLaw.treeTotal (G := G.growGrammar s K hnr)
        (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) x =
      ENNReal.ofReal (G.heightMass Q (K - x.1.2) x.1.1) := by
  have hQ0 : ∀ R p, 0 ≤ Q R p := fun R p => (hQ R p).le
  set w : ∀ T : G.GrowRule s K hnr, (G.growGrammar s K hnr).Production T → ℝ≥0∞ :=
    fun x e => ENNReal.ofReal (Q x.1.1 (G.depthForgetProduction e.1)) with hw
  set Y : G.GrowRule s K hnr → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (G.heightMass Q (K - x.1.2) x.1.1) with hY
  -- `Y` solves the tree system
  have hfix : ∀ x, TreeSystem.treeStep w Y x = Y x := by
    intro x
    rw [TreeSystem.treeStep_apply _ _, hY]
    simp only [prod_heightMass_pow_growGrammar_mult s K hnr Q x]
    rw [← sum_growGrammar_heightMass s K hQ hnr x, ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (hQ0 _ _) (Finset.prod_nonneg fun S _ => pow_nonneg (heightMass_nonneg hQ0 _ S) _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hQ0 _ _), ENNReal.ofReal_prod_of_nonneg fun S _ =>
      pow_nonneg (heightMass_nonneg hQ0 _ S) _]
    simp only [ENNReal.ofReal_pow (heightMass_nonneg hQ0 _ _)]
    rfl
  -- the tree total agrees with `Y`, by descending induction on the depth
  have key : ∀ n : ℕ, ∀ x : G.GrowRule s K hnr, K - (x.1.2 : ℕ) ≤ n → TreeSystem.treeTotal w x = Y x
      := by
    intro n
    induction n with
    | zero => intro x hx; have := x.1.2.isLt; omega
    | succ n ih =>
      intro x hx
      rw [← congrFun (TreeSystem.treeStep_treeTotal w) x, ← hfix x,
        TreeSystem.treeStep_apply _ _, TreeSystem.treeStep_apply _ _]
      refine Finset.sum_congr rfl fun e _ => congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
      by_cases hm : (G.growGrammar s K hnr).mult x e S = 0
      · rw [hm, pow_zero, pow_zero]
      · have hd := (depthReplicate_mult_ne_zero
          (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 (y := S.1) hm).1
        rw [ih S (by omega)]
  exact key _ x le_rfl

/-- **The size-weighted total of the grow skeleton is at most that of `G`**, at a depth limit that
is not refused: forgetting the depths sends the derivations from a surviving copy `(R, d)`
injectively to derivations of `G` from `R`, keeping their size and the product of the carried
weights. -/
theorem sizeTotal_growGrammar_le (hnr : ¬ G.IsGrowRefused s K) (Q : G.ProdFun)
    (x : G.GrowRule s K hnr) :
    NamedLaw.sizeTotal (G := G.growGrammar s K hnr)
        (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) x ≤
      NamedLaw.sizeTotal Q x.1.1 := by
  set c := G.growForget s K hnr with hc
  have hinj : Function.Injective (c.forget x) := G.growForget_forget_injective s K hnr x
  have hval : ∀ t : (G.growGrammar s K hnr).Derivation x,
      (nodeCount (c.forget x t) : ℝ≥0∞) * ENNReal.ofReal ((c.forget x t).prob Q) =
        (nodeCount t : ℝ≥0∞) *
          ENNReal.ofReal (Derivation.prob (G := G.growGrammar s K hnr)
            (fun x e => Q x.1.1 (G.depthForgetProduction e.1)) t) := by
    intro t
    have h2 : nodeCount (c.forget x t) = nodeCount t :=
      (Derivation.card_uses _).symm.trans
        (((congrArg Multiset.card (GrammarCoarsening.Coarsening.uses_forget c x t)).trans
          (Multiset.card_map _ _)).trans (Derivation.card_uses t))
    rw [h2]
    exact congrArg (fun r => (nodeCount t : ℝ≥0∞) * ENNReal.ofReal r)
      (GrammarCoarsening.Coarsening.prob_forget c Q t)
  exact (tsum_congr hval).symm.trans_le (ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun τ : G.Derivation x.1.1 => (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q)))

/-- **The law conditioned on height at most `K` is a named law.** On an admissible grammar priced
at a share vector, with the depth limit not refused: the weights `P(p|R)` of the pricing output
carried to every copy of the grow skeleton are strictly positive, their tree total at the
copy `(R, d)` is the probability that a derivation from `R` has height at most `K − d`, their named
law is the conditioned law `depthConditionedRows`, and their size-weighted total is finite from
every copy. -/
theorem depth_namedLaw_door (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hnr : ¬ G.IsGrowRefused s K) :
    (∀ x (e : (G.growGrammar s K hnr).Production x), 0 < G.chart γ m x.1.1 (G.depthForgetProduction
        e.1)) ∧
    (∀ x, NamedLaw.treeTotal (G := G.growGrammar s K hnr)
        (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) x =
      ENNReal.ofReal (G.heightMass (G.chart γ m) (K - x.1.2) x.1.1)) ∧
    (G.growGrammar s K hnr).namedRows (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) =
      G.depthConditionedRows s K hnr (G.chart γ m) ∧
    ∀ x, NamedLaw.sizeTotal (G := G.growGrammar s K hnr)
      (fun x e => G.chart γ m x.1.1 (G.depthForgetProduction e.1)) x ≠ ⊤ := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hZ := treeTotal_growGrammar s K hPpos hnr
  have hP0 : ∀ R p, 0 ≤ G.chart γ m R p := fun R p => (hPpos R p).le
  refine ⟨fun x e => hPpos _ _, hZ, ?_, fun x => ne_top_of_le_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub x.1.1)
    (sizeTotal_growGrammar_le s K hnr (G.chart γ m) x)⟩
  have hω : ∀ (x : G.GrowRule s K hnr) (e : (G.growGrammar s K hnr).Production x),
      0 ≤ G.chart γ m x.1.1 (G.depthForgetProduction e.1) := fun x e => hP0 _ _
  funext x e
  rw [NamedLaw.namedRows_apply_treeTotal _ hω, hZ x]
  simp only [hZ]
  rw [prod_heightMass_pow_growGrammar_mult s K hnr (G.chart γ m) x e]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (heightMass_nonneg hP0 _ _)]
  rfl

end Depth

/-! ### A constraint automaton -/

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

/-- **The carried weight of a derivation of the constrained grammar**, when the constraint is not
refused, is the start value of the accepting state at its fresh root times the probability of its
forgotten derivation. No kept production reads the start values `f₀` off the accepting states. -/
theorem prob_constrainedProdFun_of_constrainedForget [Nonempty Q] (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (P : G.ProdFun)
    (f₀ : Q → ℝ)
    {τ' : (𝒜.constrainedGrammar s hs).Derivation (𝒜.constrainedStart s hs)}
    {τ : G.Derivation s} (h : 𝒜.constrainedForget s hs τ' = some τ) :
    ∃ q : {q : Q // q ∈ 𝒜.accepting},
      τ'.prob (𝒜.constrainedProdFun s hs P f₀) = f₀ q.1 * τ.prob P := by
  obtain ⟨q, ρ, h₁, -, h₃⟩ := 𝒜.exists_of_constrainedForget_eq_some s hs h
  have hτ : τ.uses = ρ.uses.map (ReplicatingDuplication.replicateCoarsening G fun _ => Q).imgProd :=
    by subst h₃; exact GrammarCoarsening.Coarsening.uses_forget _ _ ρ
  refine ⟨q, ?_⟩
  rw [Derivation.prob_eq, Derivation.prob_eq, hτ]
  have e₁ : (τ'.uses.map fun u => 𝒜.constrainedProdFun s hs P f₀ u.1 u.2) =
      (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart G Q s).Production x)).map
        fun v => (ReplicatingDuplication.replicateGraph G fun _ => Q).addStartProdFun
          (stateTarget s) (fun x e => P x.1 e.1) f₀ v.1 v.2 := by
    rw [Multiset.map_map]
    rfl
  rw [e₁, h₁, Multiset.map_cons, Multiset.prod_cons]
  simp only [Multiset.map_map]
  rfl

/-- **The tree total at a copy is the evaluation probability**: at a proper law `P`, when the
constraint is not refused, the tree total of the carried weights at a copy `(R, q)` of the
constrained grammar is `P_𝒜(R, q)`. No kept production reads the values of `f₀` off the accepting
states. -/
theorem treeTotal_constrainedProdFun_some [Nonempty Q] {P : G.ProdFun}
    (hP : G.IsProperLaw P) {s : V}
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) (f₀ : Q → ℝ)
    (x : 𝒜.ConstrainedRule s hrefuse) {R : V} {q : Q} (hx : x.1 = some ⟨R, q⟩) :
    NamedLaw.treeTotal (𝒜.constrainedProdFun s hrefuse P f₀) x =
      ENNReal.ofReal (𝒜.evalProb P R q) := by
  obtain ⟨y, hy⟩ := x
  dsimp only at hx
  subst hx
  exact (𝒜.ofReal_evalProb_eq_treeTotal hP s _ f₀ hy).symm

/-- **The tree total at the fresh start is the acceptance probability**: at a proper law `P` of a
grammar, when the constraint is not refused, the tree
total of the carried weights with value `1` at every fresh start production, at the fresh start
of the constrained grammar, is `Σ_{q accepting} β(s, q)`. -/
theorem treeTotal_constrainedProdFun_constrainedStart [Nonempty Q] {P : G.ProdFun}
    (hP : G.IsProperLaw P)
    {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    NamedLaw.treeTotal (𝒜.constrainedProdFun s hrefuse P fun _ => 1)
        (𝒜.constrainedStart s hrefuse) =
      ENNReal.ofReal (∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q) := by
  classical
  have hk := 𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse
  have hβ0 := 𝒜.zero_le_evalProb P
  set w : ∀ x, (𝒜.constrainedGrammar s hrefuse).Production x → ℝ≥0∞ :=
    fun x e => ENNReal.ofReal (𝒜.constrainedProdFun s hrefuse P (fun _ => 1) x e) with hw
  change TreeSystem.treeTotal w (𝒜.constrainedStart s hrefuse) = _
  rw [← congrFun (TreeSystem.treeStep_treeTotal w) _, TreeSystem.treeStep_apply _ _]
  have hterm : ∀ e : (𝒜.constrainedGrammar s hrefuse).Production (𝒜.constrainedStart s hrefuse),
      w _ e * ∏ S, TreeSystem.treeTotal w S ^ (𝒜.constrainedGrammar s hrefuse).mult _ e S =
        ENNReal.ofReal (𝒜.evalProb P s e.1) := by
    intro e
    have hm1 : (productStart G Q s).mult none e.1 (some ⟨s, e.1⟩) = 1 :=
      (Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
        (stateTarget s) e.1 _).trans (if_pos rfl)
    have hm0 : ∀ S : 𝒜.ConstrainedRule s hrefuse, S.1 ≠ some (stateTarget s e.1) →
        (𝒜.constrainedGrammar s hrefuse).mult (𝒜.constrainedStart s hrefuse) e S = 0 :=
      fun S h => (Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
        (stateTarget s) e.1 S.1).trans (if_neg h)
    have hm1' : ∀ hmem : some ⟨s, e.1⟩ ∈
        (productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk,
        (𝒜.constrainedGrammar s hrefuse).mult (𝒜.constrainedStart s hrefuse) e
          ⟨some ⟨s, e.1⟩, hmem⟩ = 1 := fun _ => hm1
    have hmem : some ⟨s, e.1⟩ ∈
        (productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk :=
      ((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s) hk).2
        (CountFlow.UsedReaches.step (((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s)
          hk).1 (𝒜.constrainedStart s hrefuse).2) e.1 e.2
          fun h0 => one_ne_zero (hm1.symm.trans h0))
    rw [Finset.prod_eq_single ⟨some ⟨s, e.1⟩, hmem⟩ (fun S _ hS => by
        rw [hm0 S (fun h => hS (Subtype.ext h)), pow_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [hm1' hmem, pow_one, ← 𝒜.ofReal_evalProb_eq_treeTotal hP s hrefuse _ hmem]
    change ENNReal.ofReal 1 * _ = _
    rw [ENNReal.ofReal_one, one_mul]
  simp only [hterm]
  change ∑ e : {e // e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) none},
    (fun q : Q => ENNReal.ofReal (𝒜.evalProb P s q)) e.1 = _
  rw [Finset.sum_coe_sort ((productStart G Q s).keptProductiveMask (𝒜.constraintKept s) none)
    (fun q : Q => ENNReal.ofReal (𝒜.evalProb P s q))]
  have hsub' : (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) none ⊆
      𝒜.accepting := fun q hq =>
    (((productStart G Q s).mem_keptProductiveMask (𝒜.constraintKept s)).1 hq).1
  refine (Finset.sum_subset hsub' fun q hqa hq => ?_).trans
    (ENNReal.ofReal_sum_of_nonneg fun q _ => hβ0 s q).symm
  · rw [(productStart G Q s).mem_keptProductiveMask (𝒜.constraintKept s)] at hq
    simp only [not_and, not_forall] at hq
    obtain ⟨S, hS, hng⟩ := hq hqa
    have hS' : S = some ⟨s, q⟩ := by
      by_contra hne
      exact hS ((Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
        (stateTarget s) q _).trans (if_neg hne))
    subst hS'
    rw [𝒜.evalProb_eq_zero_of_not_isMaskProductive_productStart s P hng, ENNReal.ofReal_zero]

/-- **The named law of the carried weights is the conditional law given acceptance**: at a
proper law `P` of a grammar, when the constraint is not refused, the
rows of the named law of the carried weights (value `1` at every fresh start production) on
the constrained grammar are the conditional rows given acceptance. -/
theorem namedRows_constrainedProdFun [Nonempty Q] {P : G.ProdFun} (hP : G.IsProperLaw P)
    {s : V}
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    (𝒜.constrainedGrammar s hrefuse).namedRows (𝒜.constrainedProdFun s hrefuse P fun _ => 1) =
      𝒜.conditionalRows s hrefuse P := by
  have hβ0 := 𝒜.zero_le_evalProb P
  set ω : (𝒜.constrainedGrammar s hrefuse).ProdFun :=
    𝒜.constrainedProdFun s hrefuse P fun _ => 1 with hωdef
  set β' : Option (Σ _ : V, Q) → ℝ≥0∞ := fun y =>
    Option.elim y (ENNReal.ofReal (∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q))
      fun y => ENNReal.ofReal (𝒜.evalProb P y.1 y.2) with hβ'
  have hZ : ∀ x, NamedLaw.treeTotal ω x = β' x.1 := by
    rintro ⟨y, hy⟩
    cases y with
    | none => exact 𝒜.treeTotal_constrainedProdFun_constrainedStart hP hrefuse
    | some y => exact 𝒜.treeTotal_constrainedProdFun_some hP hrefuse _ ⟨some y, hy⟩ rfl
  have hω : ∀ x e, 0 ≤ ω x e := by
    rintro ⟨y, hy⟩ e
    cases y with
    | none => exact zero_le_one
    | some y => exact hP.1 _ _
  funext x e
  rw [NamedLaw.namedRows_apply_treeTotal _ hω]
  simp only [hZ]
  have hprod : ∏ S, β' S.1 ^ (𝒜.constrainedGrammar s hrefuse).mult x e S =
      ∏ y, β' y ^ (productStart G Q s).mult x.1 e.1 y :=
    prod_pow_restrictToKept_mult (productStart G Q s) none (𝒜.constraintKept s)
      (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse) x e β'
  rw [hprod]
  obtain ⟨y, hy⟩ := x
  cases y with
  | none =>
    have h2 : ∏ T, β' T ^ (productStart G Q s).mult none e.1 T =
        ENNReal.ofReal (𝒜.evalProb P s e.1) := by
      have hm1 : (productStart G Q s).mult none e.1 (some ⟨s, e.1⟩) = 1 :=
        (Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
          (stateTarget s) e.1 _).trans (if_pos rfl)
      have hm0 : ∀ T, T ≠ some (stateTarget s e.1) → (productStart G Q s).mult none e.1 T = 0 :=
        fun T h => (Skeleton.addStart_mult_none (ReplicatingDuplication.replicateGraph G fun _ => Q)
          (stateTarget s) e.1 T).trans (if_neg h)
      rw [Finset.prod_eq_single (some ⟨s, e.1⟩)
        (fun T _ hT => by rw [hm0 T hT, pow_zero])
        (fun h => absurd (Finset.mem_univ _) h), hm1, pow_one]
      rfl
    change (1 : ℝ) * (∏ T, β' T ^ (productStart G Q s).mult none e.1 T).toReal /
        (ENNReal.ofReal (∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q)).toReal =
      𝒜.evalProb P s e.1 / ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q
    rw [h2]
    have key : ∀ a Z : ℝ, 0 ≤ a → 0 ≤ Z →
        (1 : ℝ) * (ENNReal.ofReal a).toReal / (ENNReal.ofReal Z).toReal = a / Z :=
      fun a Z ha hZ => by rw [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hZ, one_mul]
    exact key _ _ (hβ0 _ _) (Finset.sum_nonneg fun q _ => hβ0 _ _)
  | some y =>
    have h2 : ∏ T, β' T ^ (productStart G Q s).mult (some y) e.1 T =
        ENNReal.ofReal (∏ z : Σ S, Fin (G.mult y.1
            (e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).1 S),
          𝒜.evalProb P z.1
            ((e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).2 z)) :=
      (prod_pow_productStart_mult s y e.1 β').trans
        (ENNReal.ofReal_prod_of_nonneg fun z _ => hβ0 _ _).symm
    change P y.1 (e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).1 *
        (∏ T, β' T ^ (productStart G Q s).mult (some y) e.1 T).toReal /
          (ENNReal.ofReal (𝒜.evalProb P y.1 y.2)).toReal =
      P y.1 (e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).1 *
        (∏ z : Σ S, Fin (G.mult y.1
            (e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).1 S),
          𝒜.evalProb P z.1
            ((e.1 : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production y).2 z)) /
        𝒜.evalProb P y.1 y.2
    rw [h2, ENNReal.toReal_ofReal (Finset.prod_nonneg fun z _ => hβ0 _ _),
      ENNReal.toReal_ofReal (hβ0 _ _)]

/-- **The size-weighted total from the fresh start is at most the base total plus the base expected
size**, when the constraint is not refused: forgetting the states sends the derivations of the
constrained grammar from its fresh start injectively to derivations of `G` from `s`, adding one root
node and keeping the product of the carried weights (value `1` at the fresh start productions). -/
theorem sizeTotal_constrainedProdFun_le [Nonempty Q] {s : V}
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) (P : G.ProdFun) :
    NamedLaw.sizeTotal (𝒜.constrainedProdFun s hrefuse P fun _ => 1)
        (𝒜.constrainedStart s hrefuse) ≤
      (∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob P)) + NamedLaw.sizeTotal P s := by
  classical
  have hex := 𝒜.constrainedForget_isSome s hrefuse
  let g : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse) →
      G.Derivation s :=
    fun u => Classical.choose (hex u)
  have hg : ∀ u, 𝒜.constrainedForget s hrefuse u = some (g u) := fun u =>
    (Classical.choose_spec (hex u)).1
  have hginj : Function.Injective g := fun u₁ u₂ h =>
    𝒜.constrainedForget_injective s hrefuse (hg u₁) (h ▸ hg u₂)
  have hval : ∀ u : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse),
      (nodeCount u : ℝ≥0∞) *
          ENNReal.ofReal (u.prob (𝒜.constrainedProdFun s hrefuse P fun _ => 1)) =
        ((nodeCount (g u) : ℝ≥0∞) + 1) * ENNReal.ofReal ((g u).prob P) := by
    intro u
    have hn := 𝒜.nodeCount_constrainedForget s hrefuse (hg u)
    obtain ⟨q, hq⟩ :=
      𝒜.prob_constrainedProdFun_of_constrainedForget s hrefuse P (fun _ => 1) (hg u)
    rw [hq, one_mul, hn, Nat.cast_add, Nat.cast_one]
  change ∑' u : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse),
    (nodeCount u : ℝ≥0∞) *
      ENNReal.ofReal (u.prob (𝒜.constrainedProdFun s hrefuse P fun _ => 1)) ≤ _
  simp only [hval]
  refine (ENNReal.tsum_comp_le_tsum_of_injective hginj (fun τ : G.Derivation s =>
    ((nodeCount τ : ℝ≥0∞) + 1) * ENNReal.ofReal (τ.prob P))).trans (le_of_eq ?_)
  simp only [add_mul, one_mul]
  rw [ENNReal.tsum_add, add_comm]
  rfl

/-- **The law conditioned on acceptance is a named law.** On an admissible grammar with pricing `P`
at a share vector, with the constraint not refused, on the constrained grammar: the weights `P(p|R)`
at every replicated production `(p, c)` and `1` at every fresh start production are strictly
positive; their tree total is `β(R, q)` at every copy `(R, q)` and `Σ_{q accepting} β(s, q)` at the
fresh start; their named law is the conditional law given acceptance; and their size-weighted total
from the fresh start is at most one plus the expected size of `P` from `s`, hence finite. -/
theorem constrained_namedLaw_door [Nonempty Q] (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    (∀ x (e : (𝒜.constrainedGrammar s hrefuse).Production x),
      0 < 𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1) x e) ∧
    (∀ (x : 𝒜.ConstrainedRule s hrefuse) (R : V) (q : Q),
      x.1 = some ⟨R, q⟩ →
        NamedLaw.treeTotal (𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1)) x =
          ENNReal.ofReal (𝒜.evalProb (G.chart γ m) R q)) ∧
    NamedLaw.treeTotal (𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1))
        (𝒜.constrainedStart s hrefuse) =
      ENNReal.ofReal (∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q) ∧
    (𝒜.constrainedGrammar s hrefuse).namedRows
        (𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1)) =
      𝒜.conditionalRows s hrefuse (G.chart γ m) ∧
    NamedLaw.sizeTotal (𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1))
        (𝒜.constrainedStart s hrefuse) ≤
      1 + NamedLaw.sizeTotal (G.chart γ m) s ∧
    NamedLaw.sizeTotal (𝒜.constrainedProdFun s hrefuse (G.chart γ m) (fun _ => 1))
        (𝒜.constrainedStart s hrefuse) ≠ ⊤ := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hsize := (𝒜.sizeTotal_constrainedProdFun_le hrefuse (G.chart γ m)).trans
    (add_le_add (tsum_ofReal_prob_le_one hPr s) le_rfl)
  refine ⟨?_, fun x R q hx => 𝒜.treeTotal_constrainedProdFun_some hPr hrefuse _ x hx,
    𝒜.treeTotal_constrainedProdFun_constrainedStart hPr hrefuse,
    𝒜.namedRows_constrainedProdFun hPr hrefuse, hsize,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub s⟩) hsize⟩
  rintro ⟨y, hy⟩ e
  cases y with
  | none => exact zero_lt_one
  | some y => exact hPpos _ _

end TreeAutomaton

/-- **The height automaton's constraint is not refused** as soon as some derivation from `s` has
height at most `K`, on a grammar. -/
theorem heightAutomaton_not_isConstrainRefused {V : Type} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {s : V} {K : ℕ}
    (hK : ∃ τ : G.Derivation s, DerivationLaw.height τ ≤ K) :
    ¬ (G.heightAutomaton K).IsConstrainRefused s := fun h => by
  obtain ⟨τ, hτ⟩ := hK
  exact ((G.heightAutomaton K).constrained_admissible s).1.1 h
    ⟨τ, (heightAutomaton_isAcceptedBy_iff K τ).2 hτ⟩

/-- **The height automaton: the law conditioned on height at most `K` is a named law.** The
statement of `TreeAutomaton.constrained_namedLaw_door` at the height automaton `heightAutomaton K`,
whose constraint is not refused as soon as some derivation from `s` has height at most `K`
(`heightAutomaton_not_isConstrainRefused`). Here `G` is admissible from `s` at the charge `γ`, `m`
is a share vector and some derivation from `s` has height at most `K`. -/
theorem heightAutomaton_namedLaw_door {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (K : ℕ)
    (hK : ∃ τ : G.Derivation s, DerivationLaw.height τ ≤ K) :
    (∀ x (e : ((G.heightAutomaton K).constrainedGrammar s
        (G.heightAutomaton_not_isConstrainRefused hK)).Production x),
      0 < (G.heightAutomaton K).constrainedProdFun s
        (G.heightAutomaton_not_isConstrainRefused hK)
        (G.chart γ m) (fun _ => 1) x e) ∧
    (∀ (x : (G.heightAutomaton K).ConstrainedRule s
        (G.heightAutomaton_not_isConstrainRefused hK)) (R : V) (q : Fin (K + 1)),
      x.1 = some ⟨R, q⟩ →
        NamedLaw.treeTotal
            ((G.heightAutomaton K).constrainedProdFun s
              (G.heightAutomaton_not_isConstrainRefused hK)
              (G.chart γ m) (fun _ => 1)) x =
          ENNReal.ofReal ((G.heightAutomaton K).evalProb (G.chart γ m) R q)) ∧
    NamedLaw.treeTotal
        ((G.heightAutomaton K).constrainedProdFun s
          (G.heightAutomaton_not_isConstrainRefused hK)
          (G.chart γ m) (fun _ => 1))
        ((G.heightAutomaton K).constrainedStart s
          (G.heightAutomaton_not_isConstrainRefused hK)) =
      ENNReal.ofReal
        (∑ q ∈ (G.heightAutomaton K).accepting, (G.heightAutomaton K).evalProb (G.chart γ m) s q) ∧
    ((G.heightAutomaton K).constrainedGrammar s
        (G.heightAutomaton_not_isConstrainRefused hK)).namedRows
        ((G.heightAutomaton K).constrainedProdFun s
          (G.heightAutomaton_not_isConstrainRefused hK)
          (G.chart γ m) (fun _ => 1)) =
      (G.heightAutomaton K).conditionalRows s
        (G.heightAutomaton_not_isConstrainRefused hK) (G.chart γ m) ∧
    NamedLaw.sizeTotal
        ((G.heightAutomaton K).constrainedProdFun s
          (G.heightAutomaton_not_isConstrainRefused hK)
          (G.chart γ m) (fun _ => 1))
        ((G.heightAutomaton K).constrainedStart s
          (G.heightAutomaton_not_isConstrainRefused hK)) ≤
      1 + NamedLaw.sizeTotal (G.chart γ m) s ∧
    NamedLaw.sizeTotal
        ((G.heightAutomaton K).constrainedProdFun s
          (G.heightAutomaton_not_isConstrainRefused hK)
          (G.chart γ m) (fun _ => 1))
        ((G.heightAutomaton K).constrainedStart s
          (G.heightAutomaton_not_isConstrainRefused hK)) ≠ ⊤ :=
  (G.heightAutomaton K).constrained_namedLaw_door s γ m hadm hm
    (G.heightAutomaton_not_isConstrainRefused hK)

end Skeleton

open MeasureTheory in
/-- The named law of a nonnegative weight table is nonnegative. -/
theorem NamedLaw.namedRows_nonneg {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {ω : G.ProdFun} (hω : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ ω T p) (R : V)
    (p : G.Production R) : (0 : ℝ) ≤ G.namedRows ω R p := by
  rw [namedRows_apply_treeTotal ω hω]
  exact div_nonneg (mul_nonneg (hω _ _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

open MeasureTheory in
/-- **Finite totals carry along the support**: for a weight table, if the tree total is
finite at `r` and nonzero at every rule reached from `r` through productions of positive weight,
then it is finite at every such rule. -/
theorem NamedLaw.treeTotal_ne_top_of_reach {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {ω : G.ProdFun} {r x : V}
    (hx : PricedGrammars.CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask ω T) r x)
    (hlive : ∀ (y : V),
      PricedGrammars.CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask ω T) r y →
        PricedGrammars.NamedLaw.treeTotal ω y ≠ (0 : ENNReal))
    (hr : PricedGrammars.NamedLaw.treeTotal ω r ≠ ⊤) :
    PricedGrammars.NamedLaw.treeTotal ω x ≠ ⊤ := by
  classical
  induction hx with
  | refl => exact hr
  | @step T S hT q hqA hm ih =>
    intro hS
    have hq : 0 < ω T q := (G.mem_supportMask ω q).1 hqA
    apply ih
    rw [treeTotal, ← TreeSystem.treeStep_treeTotal, TreeSystem.treeStep_apply _ _,
      eq_top_iff]
    refine le_trans ?_ (Finset.single_le_sum (f := fun p => ENNReal.ofReal (ω T p) *
      ∏ U, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) U ^ G.mult T p U)
      (fun _ _ => zero_le) (Finset.mem_univ q))
    have hprod : ∏ U, TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) U ^ G.mult T q U
        = ⊤ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S)]
      change treeTotal ω S ^ _ * _ = ⊤
      rw [hS, ENNReal.top_pow (show G.mult T q S ≠ 0 from hm)]
      refine ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun U _ => ?_)
      by_cases h : G.mult T q U = 0
      · rw [h, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (hlive U (CountFlow.UsedReaches.step hT q hqA h))
    rw [hprod, ENNReal.mul_top (ENNReal.ofReal_pos.2 hq).ne']

open MeasureTheory in
/-- **A production of positive named-law weight has children of positive finite total**: for a
nonnegative weight table, if the named law puts positive weight on `p`, every rule `p` references
has a tree total that is neither `0` nor `∞`. -/
theorem NamedLaw.treeTotal_ne_zero_ne_top_of_namedRows_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {ω : G.ProdFun}
    (hω : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ ω T p) {R : V} {p : G.Production R}
    (h : (0 : ℝ) < G.namedRows ω R p) {S : V} (hS : G.mult R p S ≠ (0 : ℕ)) :
    PricedGrammars.NamedLaw.treeTotal ω S ≠ (0 : ENNReal) ∧ PricedGrammars.NamedLaw.treeTotal ω S ≠
    ⊤ := by
  classical
  rw [namedRows_apply_treeTotal ω hω] at h
  have hprod : (∏ S, treeTotal ω S ^ G.mult R p S).toReal ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at h
    exact lt_irrefl _ h
  obtain ⟨hne0, hnetop⟩ := ENNReal.toReal_ne_zero.1 hprod
  have hall : ∀ T, treeTotal ω T ^ G.mult R p T ≠ 0 :=
    fun T => Finset.prod_ne_zero_iff.1 hne0 T (Finset.mem_univ _)
  have hS0 : treeTotal ω S ≠ 0 := fun h0 => hall S (by rw [h0, zero_pow hS])
  refine ⟨hS0, fun hSt => hnetop ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hSt, ENNReal.top_pow hS,
    ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun T _ => hall T)]

open MeasureTheory in
/-- **The named law is positive where the table is**: at a production of positive weight whose
referenced rules and own rule all have positive finite tree totals, the named law of a
nonnegative table is positive. -/
theorem NamedLaw.namedRows_pos {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    {ω : G.ProdFun} (hω : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ ω T p) {R : V}
    {p : G.Production R} (hp : (0 : ℝ) < ω R p)
    (hS : ∀ (S : V), G.mult R p S ≠ (0 : ℕ) →
      PricedGrammars.NamedLaw.treeTotal ω S ≠ (0 : ENNReal) ∧
        PricedGrammars.NamedLaw.treeTotal ω S ≠ ⊤)
    (hR0 : PricedGrammars.NamedLaw.treeTotal ω R ≠ (0 : ENNReal))
    (hRt : PricedGrammars.NamedLaw.treeTotal ω R ≠ ⊤) : (0 : ℝ) < G.namedRows ω R p := by
  rw [namedRows_apply_treeTotal ω hω]
  have hprod0 : ∏ S, treeTotal ω S ^ G.mult R p S ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun S _ => by
      by_cases h : G.mult R p S = 0
      · rw [h, pow_zero]; exact one_ne_zero
      · exact pow_ne_zero _ (hS S h).1
  have hprodt : ∏ S, treeTotal ω S ^ G.mult R p S ≠ ⊤ :=
    ENNReal.prod_ne_top fun S _ => by
      by_cases h : G.mult R p S = 0
      · rw [h, pow_zero]; exact ENNReal.one_ne_top
      · exact ENNReal.pow_ne_top (hS S h).2
  exact div_pos (mul_pos hp (ENNReal.toReal_pos hprod0 hprodt)) (ENNReal.toReal_pos hR0 hRt)

open MeasureTheory in
/-- A nonnegative weight table whose tree total is `1` at every rule is its own named law. -/
theorem NamedLaw.namedRows_eq_self_of_treeTotal_eq_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {ω : G.ProdFun}
    (hω : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ ω T p)
    (h1 : ∀ (R : V), PricedGrammars.NamedLaw.treeTotal ω R = (1 : ENNReal)) :
    G.namedRows ω = ω := by
  funext R p
  rw [namedRows_apply_treeTotal ω hω]
  simp [h1]

end PricedGrammars
