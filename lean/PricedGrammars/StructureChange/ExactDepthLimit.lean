/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.CounterAutomata
public import PricedGrammars.StructureChange.DepthLimitWitness
public import PricedGrammars.StructureChange.NamedLawInstancesConditional
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarSize
import PricedGrammars.StructureChange.ConstrainedRejectionLaw
import PricedGrammars.StructureChange.HeightAutomatonProductionCharges
import PricedGrammars.StructureChange.SelfLoopWitnessDerivations

/-!
# The exact depth limit

Constraining a grammar by the height automaton with bound `K` keeps exactly the derivations of
height at most `K`. This file reads that constraint as a law: let `G` be admissible at a charge,
`P` its pricing at a share vector, and let some derivation from the start have height at most `K`.
Installed at the chart's read-off of the conditional rows, at any positive charge of the
constrained grammar, the constrained grammar gives every derivation the probability
`P(τ | height ≤ K)` of the derivation `τ` it is forgotten to. As `K` grows these conditional
probabilities return to `P(τ)`. On the one-rule grammar `s → a | ⟨s⟩` with `K = 2` the two values
are computed exactly; and the constrained grammar has at most `K` rules over each rule of `G`.

## Main results

* `Skeleton.heightAutomaton_exact_depth_limit` — for `G` admissible at a charge, priced at a
  share vector, and the height automaton with bound `K`, under the hypothesis that some derivation
  has height at most `K`: the forgetting map is a bijection onto the derivations of height at most
  `K`, the chart's read-off of the conditional rows is a share vector pricing the
  constrained grammar to those rows at any positive charge, and a derivation priced there has the
  probability of its forgotten derivation under the derivation law of `G` conditioned on height
  at most `K` (`ProbabilityTheory.cond`). The last clause is read off the same statement for any
  tree automaton whose constraint is not refused,
  `Skeleton.TreeAutomaton.prob_eq_cond_isAcceptedBy` (in `ConstrainedRejectionLaw`).
* `DepthLimitWitness.not_isConstrainRefused_heightAutomaton_two` — witness: on `s → a | ⟨s⟩` the
  constraint by the height automaton with `K = 2` is not refused.
* `Skeleton.tendsto_cond_height_le` — under a proper subcritical law, the probability of a
  derivation conditioned on height at most `K` tends to its probability as `K → ∞`.
* `Skeleton.heightAutomaton_constrained_size` — once the constrained grammar is formed (the
  constraint is not refused), at most `K` of its rules over each rule of `G`, and at most
  `(K - 1) ^ Σ_S c_p(S)` of its productions over each production `p` (`0 ^ 0 = 1`); no hypothesis
  on `G`.
* `DepthLimitWitness.exact_depth_limit_two` — witness: on `s → a | ⟨s⟩` at the unit charge and
  equal shares with `K = 2`, the derivations over `a` and over `⟨s⟩ a` have probabilities
  `(√2/2)/(√2 − 1/2)` and `(√2/2 − 1/2)/(√2 − 1/2)`, both occur, and the first is not `2/3`.

## Modeling decisions

* **Pricing coordinates.** The conditional law is named by the pricing of the
  constrained grammar at a share vector, the chart's read-off of the conditional rows, at an
  arbitrary positive charge. The conditional law it is compared with is
  `ProbabilityTheory.cond` of the derivation measure of `P`.
* **Reading derivations.** The constrained grammar `constrainedGrammar s hs` is formed under the
  proof `hs` that the constraint is not refused
  (`Skeleton.heightAutomaton_not_isConstrainRefused`, in `NamedLawInstancesConditional`, from
  the hypothesis that some derivation has height at most `K`). A derivation of it from
  `constrainedStart s hs` is forgotten to a derivation of `G` by `constrainedForget s hs`.
* **Heights.** The height is `DerivationLaw.height`; a derivation has height at least one, so
  the hypothesis that some derivation has height at most `K` forces `K ≥ 1`.
* **Masses** are in `ℝ≥0∞`; the witness values are real numbers, the probabilities themselves.

## Scope

* The laws treated are pricing outputs at share vectors of a grammar admissible at the charge;
  the limit statement holds for every proper subcritical law.
* The limit is pointwise, derivation by derivation; no rate and no uniformity is claimed.
* The size bound counts rules and productions; it says nothing about the solved charges.
* The exact values are computed on one witness only, at `K = 2`.

## Tags

witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The exact depth limit.** Let `G` be admissible at the charge `γ`, priced at the share
vector `m`, and let some derivation from `s` have height at most `K`. Forgetting the states of the
height automaton is a bijection from the derivations of the constrained grammar onto the
derivations of `G` of height at most `K`; at every positive charge of the
constrained grammar the chart's read-off of the conditional rows is a share vector pricing it to
those rows, and a derivation priced there has the probability of the derivation it is forgotten to
under the derivation law of `G` conditioned on height at most `K`. -/
theorem heightAutomaton_exact_depth_limit (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (K : ℕ)
    (hK : ∃ τ : G.Derivation s, DerivationLaw.height τ ≤ K) :
    (∀ τ' : ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).Derivation
        ((G.heightAutomaton K).constrainedStart s
          (heightAutomaton_not_isConstrainRefused hK)),
      ∃ τ, (G.heightAutomaton K).constrainedForget s
          (heightAutomaton_not_isConstrainRefused hK) τ' = some τ ∧
        DerivationLaw.height τ ≤ K) ∧
    (∀ (τ₁ τ₂ : ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).Derivation
        ((G.heightAutomaton K).constrainedStart s
          (heightAutomaton_not_isConstrainRefused hK)))
        (τ : G.Derivation s),
      (G.heightAutomaton K).constrainedForget s
          (heightAutomaton_not_isConstrainRefused hK) τ₁ = some τ →
        (G.heightAutomaton K).constrainedForget s
          (heightAutomaton_not_isConstrainRefused hK) τ₂ = some τ → τ₁ = τ₂) ∧
    (∀ τ : G.Derivation s, DerivationLaw.height τ ≤ K →
      ∃ τ' : ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).Derivation
        ((G.heightAutomaton K).constrainedStart s
          (heightAutomaton_not_isConstrainRefused hK)),
        (G.heightAutomaton K).constrainedForget s
          (heightAutomaton_not_isConstrainRefused hK) τ' = some τ) ∧
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∀ γ' : ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).ProdFun,
        ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).IsPositiveCharge γ' →
        ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).IsShareVector
            (((G.heightAutomaton K).constrainedGrammar s
               (heightAutomaton_not_isConstrainRefused hK)).chartInv γ'
              ((G.heightAutomaton K).conditionalRows s
                (heightAutomaton_not_isConstrainRefused hK) (G.chart γ m))) ∧
        ((G.heightAutomaton K).constrainedGrammar s
          (heightAutomaton_not_isConstrainRefused hK)).chart γ'
            (((G.heightAutomaton K).constrainedGrammar s
               (heightAutomaton_not_isConstrainRefused hK)).chartInv γ'
              ((G.heightAutomaton K).conditionalRows s
                (heightAutomaton_not_isConstrainRefused hK) (G.chart γ m))) =
          (G.heightAutomaton K).conditionalRows s
            (heightAutomaton_not_isConstrainRefused hK) (G.chart γ m) ∧
        ∀ (τ' : ((G.heightAutomaton K).constrainedGrammar s
                (heightAutomaton_not_isConstrainRefused hK)).Derivation
              ((G.heightAutomaton K).constrainedStart s
                (heightAutomaton_not_isConstrainRefused hK)))
          (τ : G.Derivation s),
          (G.heightAutomaton K).constrainedForget s
              (heightAutomaton_not_isConstrainRefused hK) τ' = some τ →
            ENNReal.ofReal (τ'.prob
              (((G.heightAutomaton K).constrainedGrammar s
                 (heightAutomaton_not_isConstrainRefused hK)).chart γ'
                (((G.heightAutomaton K).constrainedGrammar s
                   (heightAutomaton_not_isConstrainRefused hK)).chartInv γ'
                  ((G.heightAutomaton K).conditionalRows s
                    (heightAutomaton_not_isConstrainRefused hK)
                    (G.chart γ m))))) =
              ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
                {σ | DerivationLaw.height σ ≤ K} {τ} := by
  have hiff : ∀ τ : G.Derivation s, (G.heightAutomaton K).IsAcceptedBy τ ↔
      DerivationLaw.height τ ≤ K := heightAutomaton_isAcceptedBy_iff K
  have hrefuse : ¬ (G.heightAutomaton K).IsConstrainRefused s := by
    rw [TreeAutomaton.isConstrainRefused_iff, not_not]
    obtain ⟨τ, hτ⟩ := hK
    exact ⟨τ, (hiff τ).2 hτ⟩
  have hset : {σ : G.Derivation s | (G.heightAutomaton K).IsAcceptedBy σ} =
      {σ | DerivationLaw.height σ ≤ K} := Set.ext hiff
  have h1 := (G.heightAutomaton K).constrainedForget_isSome s hrefuse
  obtain ⟨-, -, -, -, -, -, -, hchart⟩ :=
    TreeAutomaton.conditional_law_theory (G.heightAutomaton K) s γ m hadm hm hrefuse
  obtain ⟨hP, hdraw⟩ :=
    TreeAutomaton.prob_eq_cond_isAcceptedBy G s (G.heightAutomaton K) γ m hadm hm hrefuse
  refine ⟨fun τ' => ?_,
    fun _ _ _ h₁ h₂ => (G.heightAutomaton K).constrainedForget_injective s
      (heightAutomaton_not_isConstrainRefused hK) h₁ h₂,
    fun τ hτ => (G.heightAutomaton K).exists_constrainedForget_eq s τ ((hiff τ).2 hτ),
    hP, fun γ' hγ' =>
    ⟨(hchart γ' hγ').1, (hchart γ' hγ').2.1, fun τ' τ hf => hset ▸ hdraw γ' hγ' τ' τ hf⟩⟩
  obtain ⟨τ, hf, hτ⟩ := h1 τ'
  exact ⟨τ, hf, (hiff τ).1 hτ⟩

/-- **Conditioning on height at most `K` returns to the law as `K` grows.** Under a proper
subcritical law, the probability of a derivation conditioned on the derivations of height at most
`K` tends to its probability. -/
theorem tendsto_cond_height_le (G : Skeleton V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} (τ : G.Derivation R) :
    Filter.Tendsto
      (fun K : ℕ => ProbabilityTheory.cond (G.derivationMeasure Q hQ R)
        {σ | DerivationLaw.height σ ≤ K} {τ})
      Filter.atTop (nhds (G.derivationMeasure Q hQ R {τ})) := by
  have := isProbabilityMeasure_derivationMeasure hQ hsub R
  set μ := G.derivationMeasure Q hQ R
  have hmono : Monotone fun K : ℕ => {σ : G.Derivation R | DerivationLaw.height σ ≤ K} :=
    fun _ _ hab _ hσ => le_trans hσ hab
  have hU : (⋃ K : ℕ, {σ : G.Derivation R | DerivationLaw.height σ ≤ K}) = Set.univ :=
    Set.eq_univ_of_forall fun σ =>
      Set.mem_iUnion.2 ⟨DerivationLaw.height σ, Set.mem_ofPred.2 le_rfl⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU, measure_univ] at hlim
  have hinv := ENNReal.Tendsto.mul_const (tendsto_inv_iff.2 hlim)
    (Or.inr (measure_ne_top μ {τ}))
  rw [inv_one, one_mul] at hinv
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (DerivationLaw.height τ)] with K hK
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    Set.inter_eq_right.2 (Set.singleton_subset_iff.2
      (show τ ∈ {σ : G.Derivation R | DerivationLaw.height σ ≤ K} from hK))]
  rfl

open scoped Classical in
/-- **The size of the grammar constrained by the height automaton** with bound `K`, formed when the
constraint is not refused at the start. Over each rule of `G` lie at most `K` rules of the
constrained grammar (a surviving copy is unsaturated), and over each production `p` lie at most
`(K - 1) ^ Σ_S c_p(S)` productions, summed over the copies of its rule, with `c_p(S)` the number of
references of `p` to `S`: a surviving copy has height at most `K`, so the children of its
productions have heights at most `K - 1`. At `K = 1` only the productions without references remain
(`0 ^ 0 = 1`). -/
theorem heightAutomaton_constrained_size (G : Skeleton V) (s : V) (K : ℕ)
    (hs : ¬ (G.heightAutomaton K).IsConstrainRefused s) :
    (∀ R : V,
      Fintype.card {x : (G.heightAutomaton K).ConstrainedRule s hs //
        ∃ i : Fin (K + 1), x.1 = some ⟨R, i⟩} ≤ K) ∧
    ∀ (R : V) (p : G.Production R),
      ∑ i : {i : Fin (K + 1) // some ⟨R, i⟩ ∈
          (TreeAutomaton.productStart G (Fin (K + 1)) s).keptReachSet
            ((G.heightAutomaton K).constraintKept s) none
            ((G.heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs)},
          Fintype.card {e : ((G.heightAutomaton K).constrainedGrammar s hs).Production
            ⟨some ⟨R, i.1⟩, i.2⟩ // e.1.1 = p} ≤
        (K - 1) ^ (∑ S : V, G.mult R p S) := by
  refine ⟨fun R => ?_, fun R p => ?_⟩
  · have hlt : ∀ x : {x : (G.heightAutomaton K).ConstrainedRule s hs //
        ∃ i : Fin (K + 1), x.1 = some ⟨R, i⟩}, ((Classical.choose x.2 : Fin (K + 1)) : ℕ) < K :=
      fun x => heightAutomaton_lt_of_reach s K hs x.1.2 _ (Classical.choose_spec x.2)
    calc _ ≤ Fintype.card (Fin K) := by
          refine Fintype.card_le_of_injective
            (fun x => (⟨(Classical.choose x.2 : Fin (K + 1)), hlt x⟩ : Fin K)) ?_
          intro x y hxy
          have hc : Classical.choose x.2 = Classical.choose y.2 :=
            Fin.ext (congrArg Fin.val hxy :)
          have hx := Classical.choose_spec x.2
          have hy := Classical.choose_spec y.2
          rw [hc] at hx
          exact Subtype.ext (Subtype.ext (hx.trans hy.symm))
      _ = K := Fintype.card_fin K
  · refine ((G.heightAutomaton K).sum_card_constrainedGrammar_production_le_of_forall_mem s R hs p
      (Finset.univ.filter fun i : Fin (K + 1) => (i : ℕ) < K - 1) fun i hi c hc x => ?_).trans ?_
    · have hiK : (i : ℕ) < K := heightAutomaton_lt_of_reach s K hs hi _ rfl
      have hlt := heightAutomaton_step_lt hc hiK x
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    · refine Nat.pow_le_pow_left ?_ _
      calc (Finset.univ.filter fun i : Fin (K + 1) => (i : ℕ) < K - 1).card
          ≤ (Finset.range (K - 1)).card :=
            Finset.card_le_card_of_injOn (fun i : Fin (K + 1) => (i : ℕ))
              (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
              fun _ _ _ _ h => Fin.ext h
        _ = K - 1 := Finset.card_range _

end Skeleton

namespace DepthLimitWitness

open Skeleton DerivationLaw

/-- **The constraint by the height automaton with `K = 2` on `s → a | ⟨s⟩` is not refused**:
the derivation over `a` has height one. -/
theorem not_isConstrainRefused_heightAutomaton_two :
    ¬ (graph.heightAutomaton 2).IsConstrainRefused () :=
  heightAutomaton_not_isConstrainRefused
    ⟨leafDeriv, height_leafDeriv_le.trans (by norm_num)⟩

/-- **The exact depth limit at `K = 2` on `s → a | ⟨s⟩`.** At the unit charge and equal shares,
at every positive charge of the grammar constrained by the height automaton with
`K = 2`, priced at the chart's read-off of the conditional rows: derivations lying over the base
derivations of heights one and two both occur, every derivation lies over one of height at most
two, and those over `a` and `⟨s⟩ a` have probabilities `(√2/2)/(√2 − 1/2)` and
`(√2/2 − 1/2)/(√2 − 1/2)`; the first is not `2/3`. -/
theorem exact_depth_limit_two
    (γ' : ((graph.heightAutomaton 2).constrainedGrammar ()
      not_isConstrainRefused_heightAutomaton_two).ProdFun)
    (hγ' : ((graph.heightAutomaton 2).constrainedGrammar ()
      not_isConstrainRefused_heightAutomaton_two).IsPositiveCharge γ') :
    (∀ h : ℕ, h = 1 ∨ h = 2 →
      ∃ (τ' : ((graph.heightAutomaton 2).constrainedGrammar ()
            not_isConstrainRefused_heightAutomaton_two).Derivation
              ((graph.heightAutomaton 2).constrainedStart ()
                not_isConstrainRefused_heightAutomaton_two))
        (τ : graph.Derivation ()),
        (graph.heightAutomaton 2).constrainedForget () not_isConstrainRefused_heightAutomaton_two τ'
          =
            some τ ∧
          DerivationLaw.height τ = h) ∧
    (∀ (τ' : ((graph.heightAutomaton 2).constrainedGrammar ()
          not_isConstrainRefused_heightAutomaton_two).Derivation
            ((graph.heightAutomaton 2).constrainedStart ()
              not_isConstrainRefused_heightAutomaton_two))
      (τ : graph.Derivation ()),
      (graph.heightAutomaton 2).constrainedForget () not_isConstrainRefused_heightAutomaton_two τ' =
          some τ →
        DerivationLaw.height τ ≤ 2 ∧
        τ'.prob
            (((graph.heightAutomaton 2).constrainedGrammar ()
                not_isConstrainRefused_heightAutomaton_two).chart γ'
              (((graph.heightAutomaton 2).constrainedGrammar ()
                  not_isConstrainRefused_heightAutomaton_two).chartInv γ'
                ((graph.heightAutomaton 2).conditionalRows ()
                  not_isConstrainRefused_heightAutomaton_two
                  (graph.chart graph.unitCharge graph.equalShares)))) =
          if DerivationLaw.height τ = 1 then (Real.sqrt 2 / 2) / (Real.sqrt 2 - 1 / 2)
          else (Real.sqrt 2 / 2 - 1 / 2) / (Real.sqrt 2 - 1 / 2)) ∧
    (Real.sqrt 2 / 2) / (Real.sqrt 2 - 1 / 2) ≠ 2 / 3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hZ : (0 : ℝ) < Real.sqrt 2 - 1 / 2 := by linarith
  have hadm : graph.IsAdmissibleGrammar () graph.unitCharge :=
    graph_isAdmissibleGrammar fun _ _ => one_pos
  have hm := graph.isShareVector_equalShares
  have hK : ∃ τ : graph.Derivation (), height τ ≤ 2 :=
    ⟨leafDeriv, height_leafDeriv_le.trans (by norm_num)⟩
  obtain ⟨h1, -, h3, hP, hdraw⟩ :=
    heightAutomaton_exact_depth_limit graph () _ _ hadm hm 2 hK
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hp : ∀ n, @Derivation.prob Unit _ graph (graph.chart graph.unitCharge graph.equalShares)
      () (BlockLift.chainDeriv n) = graph.chart graph.unitCharge graph.equalShares () true ^ n *
        graph.chart graph.unitCharge graph.equalShares () false :=
    BlockLift.prob_chainDeriv _
  have hc : ∀ n, @height Unit _ graph () (BlockLift.chainDeriv n) = n + 1 :=
    BlockLift.height_chainDeriv
  obtain ⟨c0, hc0⟩ : ∃ c : graph.Derivation (), c = BlockLift.chainDeriv 0 := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : graph.Derivation (), c = BlockLift.chainDeriv 1 := ⟨_, rfl⟩
  have hh0 : height c0 = 1 := hc0 ▸ hc 0
  have hh1 : height c1 = 2 := hc1 ▸ hc 1
  have hp0 : c0.prob (graph.chart graph.unitCharge graph.equalShares) = Real.sqrt 2 / 2 := by
    rw [hc0, hp, chart_false]; ring
  have hp1 : c1.prob (graph.chart graph.unitCharge graph.equalShares) =
      Real.sqrt 2 / 2 - 1 / 2 := by
    rw [hc1, hp, chart_false, chart_true]; linear_combination (-1 / 4 : ℝ) * hs
  have hle : ∀ σ : graph.Derivation (), height σ ≤ 2 ↔ σ = c0 ∨ σ = c1 := by
    intro σ
    rw [hc0, hc1, ← height_eq_iff, ← height_eq_iff]
    have := one_le_height σ
    omega
  have hne : c0 ≠ c1 := fun h => by rw [h] at hh0; omega
  set P := graph.chart graph.unitCharge graph.equalShares
  set μ := graph.derivationMeasure P hP ()
  have hA : {σ : graph.Derivation () | height σ ≤ 2} = {c0} ∪ {c1} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    exact hle σ
  have hμA : μ {σ : graph.Derivation () | height σ ≤ 2} =
      ENNReal.ofReal (Real.sqrt 2 - 1 / 2) := by
    rw [hA, measure_union (Set.disjoint_singleton.2 hne) MeasurableSet.of_discrete,
      RootConditioning.derivationMeasure_singleton graph hP hsub,
      RootConditioning.derivationMeasure_singleton graph hP hsub, hp0, hp1,
      ← ENNReal.ofReal_add (by positivity) (by linarith)]
    congr 1
    ring
  have key : ∀ x y : ℝ, 0 < y → max x 0 = y → x = y := fun x y hy h => by
    rcases le_total 0 x with hx | hx
    · rwa [max_eq_left hx] at h
    · rw [max_eq_right hx] at h
      exact absurd h hy.ne
  refine ⟨fun h hh => ?_, fun τ' τ hf => ?_, ?_⟩
  · obtain ⟨τ, hτ, hτh⟩ : ∃ τ : graph.Derivation (), height τ ≤ 2 ∧ height τ = h := by
      rcases hh with rfl | rfl
      · exact ⟨c0, by omega, hh0⟩
      · exact ⟨c1, by omega, hh1⟩
    obtain ⟨τ', hτ'⟩ := h3 τ hτ
    exact ⟨τ', τ, hτ', hτh⟩
  · obtain ⟨τ₀, hf₀, hτ₀⟩ := h1 _
    obtain rfl : τ₀ = τ := Option.some_injective _ (hf₀.symm.trans hf)
    refine ⟨hτ₀, ?_⟩
    have hd := (hdraw γ' hγ').2.2 τ' τ₀ hf
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2
        (show τ₀ ∈ {σ : graph.Derivation () | height σ ≤ 2} from hτ₀)),
      hμA, RootConditioning.derivationMeasure_singleton graph hP hsub, mul_comm, ← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos hZ] at hd
    have hpos : 0 < τ₀.prob P := by
      rcases (hle τ₀).1 hτ₀ with rfl | rfl
      · rw [hp0]; positivity
      · rw [hp1]; linarith
    have hy : 0 < τ₀.prob P / (Real.sqrt 2 - 1 / 2) := div_pos hpos hZ
    have hd' := congrArg ENNReal.toReal hd
    rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal hy.le] at hd'
    refine (key _ _ hy hd').trans ?_
    rcases (hle τ₀).1 hτ₀ with rfl | rfl
    · rw [if_pos hh0, hp0]
    · rw [if_neg (by omega), hp1]
  · intro h
    rw [div_eq_iff hZ.ne'] at h
    nlinarith

end DepthLimitWitness

end PricedGrammars
