/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.StructureChange.DrawLawInstances
public import PricedGrammars.StructureChange.DrawLawReadings
public import PricedGrammars.StructureChange.ImageLaw
import PricedGrammars.Classical.InformationTheory.JeffreyRule
import PricedGrammars.Classical.InformationTheory.JeffreyRuleAnyPartition
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.QuotaLaw
import PricedGrammars.StructureChange.RegularMixture
import PricedGrammars.StructureChange.RegularMixtureTheory
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The regular mixture as the closest law to a pricing output with a given image law

Let `G` be admissible with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`,
read on the derivations from `s` as the derivation law `Pd`, and `𝒜` a tree automaton of `G`. A
law `q` on the states of `𝒜`, positive only where the evaluation probabilities `P_𝒜(s, ·)` are,
is a target image law. Read `𝒜` with the states of positive `q` accepting; the regular mixture of
`P` at the factor `q(k)/P_𝒜(s, k)` is Jeffrey's update of `Pd` on the partition of the
derivations by their state. So it is the unique law of least relative entropy from `Pd` among the
laws with image law `q`, its relative entropy is `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`, every other law
with image law `q` exceeds it by the `q`-average of the relative entropies of its conditional laws
given the state, and it keeps `Pd`'s odds between derivations with the same state. Three
instances follow: a constraint putting the mass of the accepted set in an interval, the quota law
(the node counter), and the conditional law given acceptance.

## Main results

* `Skeleton.TreeAutomaton.imageLaw_closest_theory` — at an admissible grammar, any share vector,
  any tree automaton and any law `q` on its states positive only where `P_𝒜(s, ·)` is: the
  regular mixture exists, is a probability law with image law `q`, has the relative entropy
  above, is the unique closest law with image law `q`, satisfies the excess identity, and keeps
  `Pd`'s odds within each state.
* `Skeleton.TreeAutomaton.imageLaw_closest_door` — in the same setting, the start law of the
  mixture is `q` and the entry conditions of the labelled-copy door hold.
* `Skeleton.TreeAutomaton.imageLaw_interval_closest_theory` — for an accepted set `A` with
  `0 < P(A) < 1` and an interval `[a, b] ⊆ [0, 1]`: the mixture at the image law putting the point
  `x` of `[a, b]` nearest `P(A)` on `A` (and `1 − x` off it, each in `P`'s proportions) has
  `M(A) ∈ [a, b]`, is the unique closest law to `Pd` with `μ(A) ∈ [a, b]`, and is `Pd` when
  `P(A) ∈ [a, b]`.
* `Skeleton.TreeAutomaton.quotaLaw_imageLaw_closest` — the quota law is the mixture at the node
  counter, with size law `q`, relative entropy `Σ_i q_i ln(q_i/P_𝒜(s, i))`, and is the unique
  closest law with size law `q`.
* `Skeleton.TreeAutomaton.cond_imageLaw_closest` — for `𝒜` not refused at `s`, the law of `Pd`
  given acceptance is the mixture at the image law carried by the accepting states in `P`'s
  proportions, and is the unique closest law with that image law.
* Auxiliary: `Skeleton.TreeAutomaton.evalState_mk_step`,
  `Skeleton.TreeAutomaton.measure_setOf_isAcceptedBy`,
  `Skeleton.TreeAutomaton.not_isConstrainRefused_mk_filter_pos`,
  `Skeleton.TreeAutomaton.div_evalProb_pos_of_mem_filter_pos`,
  `Skeleton.TreeAutomaton.startLaw_mk_filter_pos_div_evalProb`,
  `Skeleton.TreeAutomaton.regularMixture_mk_step_eq`.

## Modeling decisions

* "`𝒜` read with the states of positive `q` accepting" is the automaton
  `⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩`, written out at every use (no new definition).
  The state of a derivation reads only the transition (`evalState_mk_step`), so the image law of a
  law under it is the image law under `𝒜`.
* A law on the states is a real function `q ≥ 0` with `Σ_k q k = 1`; the image law of a measure
  `μ` is `TreeAutomaton.imageLaw` in `[0, ∞]`, and "image law `q`" is
  `𝒜.imageLaw μ k = ENNReal.ofReal (q k)` for every state. The factor `q(k)/P_𝒜(s, k)` uses the
  real `x / 0 = 0`; it is read only on the accepting states, where it is positive.
* The relative entropy is `InformationTheory.discreteRelEntropy` in `[0, ∞]`; its value at the
  mixture is `ENNReal.ofReal` of the real sum; the conditional laws are Mathlib's
  `ProbabilityTheory.cond` at `{τ | 𝒜.evalState τ = some k}`. The competitors are probability
  laws on the derivations from `s`; no absolute continuity is assumed.
* The regular mixture's two proof arguments (the live part formed — the root derives within the
  productions of positive weight — and proper named rows there) are existentials; the measure
  does not depend on which proofs are supplied.
* The door statement gives the entry conditions in the form `regularMixture_theory_chart` gives
  them: the copies the root reaches are those reached through productions of positive weight of
  the completed table (`CountFlow.UsedReaches` along its support), and the size-weighted total
  is that of the live part, which is formed.
* In the interval result, `A = {τ | 𝒜.IsAcceptedBy τ}`, `P(A)` is the real
  `Σ_{k accepting} P_𝒜(s, k)` (the derivation law gives `A` its `ENNReal.ofReal`), the interval
  is `[a, b]` with `0 ≤ a ≤ b ≤ 1`, `μ(A) ∈ [a, b]` is read in `[0, ∞]` through `ENNReal.ofReal`,
  and the nearest point is `max a (min P(A) b)`.
* `P` enters only as the pricing output of the charge `γ` and the share vector `m`; the mixture
  is the draw law of a weight table on the rooted labelled copy (the drawing layer). Nothing is
  installed on `G`, and no row of `P` is changed.

## Scope

* The automaton has finitely many states; Jeffrey's rule over an arbitrary partition, without an
  automaton, is `InformationTheory.jeffrey_closest_theory`.
* The interval result constrains the mass of one accepted set; constraints on several sets are
  covered only as image-law constraints of a product automaton (`imageLaw_closest_theory` at
  `TreeAutomaton.prod`).
* The door statement gives the entry conditions of the labelled-copy door; the door share vector
  of the mixture is not formed.
* `0 < P(A) < 1` is assumed in the interval result: at `P(A) ∈ {0, 1}` the two-sided image law is
  not defined by the formula used here.

## Tags

regular mixture, image law, Jeffrey's rule, relative entropy, tree automaton, quota law,
conditional law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

open ReplicatingDuplication LabeledCopy

section Reading

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type}

/-- The state of a derivation reads only the transition: an automaton with the transition of `𝒜`
and any accepting states gives every derivation the state `𝒜` gives it. -/
theorem evalState_mk_step (𝒜 : G.TreeAutomaton Q) (F : Finset Q) {R : V} (τ : G.Derivation R) :
    (⟨𝒜.step, F⟩ : G.TreeAutomaton Q).evalState τ = 𝒜.evalState τ := by
  induction τ with
  | node p ch ih => simp only [evalState, ih]

/-- **The accepted derivations carry the image law of the accepting states**: for every tree
automaton `𝒜` and every measure `μ` on the derivations from `s`,
`μ{τ accepted} = Σ_{k accepting} μ_𝒜(s, k)`, with `μ_𝒜(s, k)` the mass of the derivations of state
`k`. -/
theorem measure_setOf_isAcceptedBy (𝒜 : G.TreeAutomaton Q) {s : V}
    (μ : Measure (G.Derivation s)) :
    μ {τ | 𝒜.IsAcceptedBy τ} = ∑ k ∈ 𝒜.accepting, 𝒜.imageLaw μ k := by
  have hset : {τ : G.Derivation s | 𝒜.IsAcceptedBy τ} =
      ⋃ q ∈ 𝒜.accepting, {τ | 𝒜.evalState τ = some q} := by
    ext τ
    simp only [IsAcceptedBy, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [hset, measure_biUnion_finset]
  · rfl
  · intro q _ q' _ hqq'
    refine Set.disjoint_left.mpr fun τ hq hq' => hqq' ?_
    exact Option.some_injective _ (hq.symm.trans hq')
  · exact fun _ _ => MeasurableSet.of_discrete

end Reading

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Reading `𝒜` with the states of positive mass accepting is not refused.** Let `G` be admissible
with start `s`, `P = G.chart γ m` its pricing output at a share vector `m`, and `q` a law on the
states of a tree automaton `𝒜` (any reals summing to one) positive only where the evaluation
probabilities `P_𝒜(s, ·)` are. The automaton with the transition of `𝒜` and the accepting states
`{k | 0 < q k}` accepts some derivation from `s`. -/
theorem not_isConstrainRefused_mk_filter_pos [Nonempty Q] (G : Skeleton V) (s : V)
    (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (q : Q → ℝ) (hq1 : ∑ k, q k = 1)
    (hqpos : ∀ k, 0 < q k → 0 < 𝒜.evalProb (G.chart γ m) s k) :
    ¬ (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).IsConstrainRefused s := by
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨k, hk⟩ : ∃ k, 0 < q k := by
    by_contra h
    push Not at h
    have : ∑ k, q k ≤ 0 := Finset.sum_nonpos fun k _ => h k
    linarith
  have he := hqpos k hk
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub] at he
  obtain ⟨τ, hτ⟩ : Set.Nonempty {τ : G.Derivation s | 𝒜.evalState τ = some k} := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at he
    exact lt_irrefl _ he
  rw [isConstrainRefused_iff, not_not]
  exact ⟨τ, k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩,
    (evalState_mk_step 𝒜 _ τ).trans hτ⟩

/-- **The factor of a law on the states is positive on the states it charges**: with `q` positive
only where the evaluation probabilities `P_𝒜(s, ·)` of a tree automaton `𝒜` are,
`q(k)/P_𝒜(s, k) > 0` on every state of positive `q`. -/
theorem div_evalProb_pos_of_mem_filter_pos {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)
    (P : G.ProdFun) (s : V) (q : Q → ℝ)
    (hqpos : ∀ k, 0 < q k → 0 < 𝒜.evalProb P s k) :
    ∀ k ∈ (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).accepting,
      0 < q k / 𝒜.evalProb P s k := fun k hk => by
  have h := (Finset.mem_filter.1 hk).2
  exact div_pos h (hqpos k h)

/-- **The start law at the factor of a law on the states is that law**: with the accepting states
`{k | 0 < q k}` and the factor `q(k)/P_𝒜(s, k)`, the start law of a tree automaton `𝒜` read with
these accepting states is `q`, for `q ≥ 0` summing to one and positive only where the evaluation
probabilities `P_𝒜(s, ·)` are. -/
theorem startLaw_mk_filter_pos_div_evalProb {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)
    (P : G.ProdFun) (s : V) (q : Q → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    (hqpos : ∀ k, 0 < q k → 0 < 𝒜.evalProb P s k) :
    (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s P
      (fun k => q k / 𝒜.evalProb P s k) = q := by
  have hN : ∑ k ∈ Finset.univ.filter (fun k => 0 < q k),
      𝒜.evalProb P s k * (q k / 𝒜.evalProb P s k) = 1 := by
    rw [← hq1, ← Finset.sum_filter_of_ne (p := fun k => 0 < q k) fun k _ hk =>
      lt_of_le_of_ne (hq0 k) (Ne.symm hk)]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact mul_div_cancel₀ _ (hqpos k (Finset.mem_filter.1 hk).2).ne'
  funext k
  rw [startLaw_apply]
  change (if k ∈ Finset.univ.filter (fun k => 0 < q k) then
    𝒜.evalProb P s k * (q k / 𝒜.evalProb P s k) / ∑ k ∈ Finset.univ.filter (fun k => 0 < q k),
      𝒜.evalProb P s k * (q k / 𝒜.evalProb P s k) else 0) = q k
  rw [hN, div_one]
  split_ifs with hk
  · exact mul_div_cancel₀ _ (hqpos k (Finset.mem_filter.1 hk).2).ne'
  · exact (le_antisymm (not_lt.1 fun h => hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩))
      (hq0 k)).symm

/-- **The regular mixture reads the automaton through its transition and its start law**: an
automaton with the transition of `𝒜` and other accepting states, at a factor whose start law is that
of `𝒜` at another factor, has the regular mixture of `𝒜` at that other factor. Here, for both
automata, the root of the rooted labelled copy derives within the productions of positive weight,
and the named rows of the live part are proper. -/
theorem regularMixture_mk_step_eq [Nonempty Q] {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)
    (F : Finset Q) {w w' : Q → ℝ} {P : G.ProdFun} {s : V}
    (h : (⟨𝒜.step, F⟩ : G.TreeAutomaton Q).startLaw s P w = 𝒜.startLaw s P w')
    (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).startLaw s P w)
          ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).conditionalTable P))) none)
    (hQ : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).startLaw s P w)
        ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).startLaw s P w)
            ((⟨𝒜.step, F⟩ : G.TreeAutomaton Q).conditionalTable P)) hr))
    (hr' : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P))) none)
    (hQ' : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P)) hr').IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P)) hr')) :
    (⟨𝒜.step, F⟩ : G.TreeAutomaton Q).regularMixture w P s hr hQ =
      𝒜.regularMixture w' P s hr' hQ' := by
  have hT : (⟨𝒜.step, F⟩ : G.TreeAutomaton Q).conditionalTable P = 𝒜.conditionalTable P := rfl
  unfold regularMixture
  revert hr hQ
  rw [h, hT]
  intro hr hQ
  rfl


variable [Nonempty Q]

/-- **The regular mixture is the closest law with a given image law.** Let `G` be admissible with
start `s`, `P = G.chart γ m` its pricing output at a share vector `m` read on the derivations from
`s` as `Pd`, `𝒜` a tree automaton and `q` a law on its states positive only where the evaluation
probabilities `P_𝒜(s, ·)` are. Read `𝒜` with the accepting states `{k | 0 < q k}`; the regular
mixture `M` of `P` at the factor `q(k)/P_𝒜(s, k)` exists and is a probability law with image law
`q`; its relative entropy from `Pd` is `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`; every probability law `μ` with
image law `q` is at least as far from `Pd`, exceeds `M` by `Σ_k q(k)·KL(μ(· | k) ‖ Pd(· | k))`, and
equals `M` when it is no farther; and `M` keeps `Pd`'s odds between two derivations with the same
state. -/
theorem imageLaw_closest_theory (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (q : Q → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    (hqpos : ∀ k, 0 < q k → 0 < 𝒜.evalProb (G.chart γ m) s k) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
                (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ :
                G.TreeAutomaton Q).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr)),
      ∀ Pd M : Measure (G.Derivation s), Pd = G.derivationMeasure (G.chart γ m) hP s →
        M = (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).regularMixture
          (fun k => q k / 𝒜.evalProb (G.chart γ m) s k) (G.chart γ m) s hr hQ →
        IsProbabilityMeasure M ∧ (∀ k, 𝒜.imageLaw M k = ENNReal.ofReal (q k)) ∧
        InformationTheory.discreteRelEntropy M Pd =
          ENNReal.ofReal (∑ k, q k * Real.log (q k / 𝒜.evalProb (G.chart γ m) s k)) ∧
        (∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          (∀ k, 𝒜.imageLaw μ k = ENNReal.ofReal (q k)) →
          InformationTheory.discreteRelEntropy M Pd ≤ InformationTheory.discreteRelEntropy μ Pd ∧
          (InformationTheory.discreteRelEntropy μ Pd ≤ InformationTheory.discreteRelEntropy M Pd →
            μ = M) ∧
          InformationTheory.discreteRelEntropy μ Pd = InformationTheory.discreteRelEntropy M Pd +
            ∑ k, ENNReal.ofReal (q k) * InformationTheory.discreteRelEntropy
              (ProbabilityTheory.cond μ {τ | 𝒜.evalState τ = some k})
              (ProbabilityTheory.cond Pd {τ | 𝒜.evalState τ = some k})) ∧
        ∀ τ τ' : G.Derivation s, 𝒜.evalState τ = 𝒜.evalState τ' →
          M {τ} * Pd {τ'} = M {τ'} * Pd {τ} := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  set 𝒜' : G.TreeAutomaton Q := ⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ with h𝒜'
  have hrefuse := not_isConstrainRefused_mk_filter_pos G s 𝒜 γ m hadm hm q hq1 hqpos
  obtain ⟨-, hr, hQ, hprob, hmass, -⟩ := regularMixture_theory_chart G s 𝒜' γ m hadm hm hrefuse
    _ (div_evalProb_pos_of_mem_filter_pos 𝒜 (G.chart γ m) s q hqpos)
  refine ⟨hP, hr, hQ, fun Pd M hPd hM => ?_⟩
  have hPdP : IsProbabilityMeasure Pd := hPd ▸ isProbabilityMeasure_derivationMeasure hP hsub s
  have he0 : ∀ k, 0 ≤ 𝒜.evalProb (G.chart γ m) s k := fun k =>
    𝒜.zero_le_evalProb _ s k
  -- the partition by the state and the class law `q`, with no mass on `none`
  set cls : G.Derivation s → Option Q := fun τ => 𝒜.evalState τ with hcls
  set qN : Option Q → ℝ≥0 := fun c => c.elim 0 fun k => (q k).toNNReal with hqN
  have hnone : cls ⁻¹' {none} = ∅ := Set.eq_empty_of_forall_notMem fun τ hτ => by
    have h := 𝒜.evalState_isSome τ
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hτ
    rw [hcls] at hτ
    simp only at hτ
    rw [hτ] at h
    exact absurd h (by simp)
  have hPcell : ∀ k, Pd (cls ⁻¹' {some k}) = ENNReal.ofReal (𝒜.evalProb (G.chart γ m) s k) :=
      fun k => by
    rw [hPd]
    exact 𝒜.imageLaw_derivationMeasure hP hsub s k
  have hqN0 : ∀ c, Pd (cls ⁻¹' {c}) = 0 → qN c = 0 := by
    rintro (_ | k) h
    · rfl
    · rw [hPcell, ENNReal.ofReal_eq_zero] at h
      have hk : ¬ 0 < q k := fun hk => absurd h (not_le.2 (hqpos k hk))
      have : q k = 0 := le_antisymm (not_lt.1 hk) (hq0 k)
      simp [hqN, this]
  have hqN1 : ∑ c, qN c = 1 := by
    rw [Fintype.sum_option]
    simp only [hqN, Option.elim_none, Option.elim_some, zero_add]
    rw [← Real.toNNReal_sum_of_nonneg fun k _ => hq0 k, hq1, Real.toNNReal_one]
  have hNorm : ∑ k ∈ 𝒜'.accepting,
      𝒜'.evalProb (G.chart γ m) s k * (q k / 𝒜.evalProb (G.chart γ m) s k) = 1 := by
    change ∑ k ∈ 𝒜'.accepting,
      𝒜.evalProb (G.chart γ m) s k * (q k / 𝒜.evalProb (G.chart γ m) s k) = 1
    rw [← hq1, h𝒜', ← Finset.sum_filter_of_ne (p := fun k => 0 < q k) fun k _ hk =>
      lt_of_le_of_ne (hq0 k) (Ne.symm hk)]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact mul_div_cancel₀ _ (hqpos k (Finset.mem_filter.1 hk).2).ne'
  -- the mixture is Jeffrey's update of `Pd` on the partition by the state
  have hMJ : M = InformationTheory.jeffreyUpdate Pd cls qN := by
    refine Measure.ext_of_singleton fun τ => ?_
    rw [InformationTheory.jeffreyUpdate_singleton Pd cls qN hqN0 hqN1, hM, hmass τ, hNorm]
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (𝒜.evalState_isSome τ)
    have hk' : 𝒜'.evalState τ = some k := (evalState_mk_step 𝒜 _ τ).trans hk
    have hclsτ : cls τ = some k := hk
    simp only [hk', Option.some.injEq, div_one]
    rw [Finset.sum_ite_eq, hclsτ, hPcell, hPd,
      RootConditioning.derivationMeasure_singleton G hP hsub]
    by_cases hqk : 0 < q k
    · have hek := hqpos k hqk
      rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ k, hqk⟩), ENNReal.ofReal_mul
        (div_nonneg (hq0 k) hek.le), ENNReal.ofReal_div_of_pos hek, div_eq_mul_inv]
      rfl
    · have h0 : q k = 0 := le_antisymm (not_lt.1 hqk) (hq0 k)
      rw [if_neg (show k ∉ 𝒜'.accepting from fun h => hqk (Finset.mem_filter.1 h).2)]
      simp [hqN, h0]
  have hJprob := InformationTheory.isProbabilityMeasure_jeffreyUpdate Pd cls qN hqN0 hqN1
  -- every law with image law `q` has the class masses `qN`
  have hclass : ∀ μ : Measure (G.Derivation s), (∀ k, 𝒜.imageLaw μ k = ENNReal.ofReal (q k)) →
      ∀ c, μ (cls ⁻¹' {c}) = qN c := by
    rintro μ hμ (_ | k)
    · rw [hnone, measure_empty]
      rfl
    · exact hμ k
  have hMc := hclass M fun k => by
    rw [hMJ]
    exact InformationTheory.jeffreyUpdate_preimage_singleton Pd cls qN hqN0 hqN1 (some k)
  refine ⟨hM ▸ hprob, fun k => hMc (some k), ?_, fun μ _ hμ => ?_, fun τ τ' h => ?_⟩
  · rw [hMJ, InformationTheory.discreteRelEntropy_jeffreyUpdate Pd cls qN hqN0 hqN1,
      Fintype.sum_option]
    congr 1
    simp only [hqN, Option.elim_none, NNReal.coe_zero, zero_mul, zero_add, Option.elim_some]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.coe_toNNReal _ (hq0 k), hPcell, ENNReal.toReal_ofReal (he0 k)]
  · have hμc := hclass μ hμ
    rw [hMJ]
    refine ⟨InformationTheory.discreteRelEntropy_jeffreyUpdate_le Pd cls qN hqN0 hqN1 μ hμc,
      fun hle => InformationTheory.eq_jeffreyUpdate_of_discreteRelEntropy_le Pd cls qN hqN0 hqN1
        μ hμc hle, ?_⟩
    rw [InformationTheory.discreteRelEntropy_eq_jeffreyUpdate_add Pd cls qN hqN0 hqN1 μ hμc,
      Fintype.sum_option]
    simp only [hqN, Option.elim_none, ENNReal.coe_zero, zero_mul, zero_add, Option.elim_some]
    rfl
  · rw [hMJ, InformationTheory.jeffreyUpdate_singleton Pd cls qN hqN0 hqN1,
      InformationTheory.jeffreyUpdate_singleton Pd cls qN hqN0 hqN1]
    have hc : cls τ = cls τ' := h
    rw [hc]
    ring

/-- **The closest law with the mass of an accepted set in an interval.** Let `G` be admissible with
start `s`, `P = G.chart γ m` its pricing output at a share vector `m` read as `Pd`, `𝒜` a tree
automaton whose accepted set `A` has `P(A) = Σ_{k accepting} P_𝒜(s, k) ∈ (0, 1)`, with `P_𝒜(s, ·)`
the evaluation probabilities, and `[a, b] ⊆ [0, 1]` a nonempty interval. Let `x` be the point of
`[a, b]` nearest `P(A)` and `qx` the image law putting `x` on the accepting states and `1 − x` on
the others, each in `P`'s proportions. The regular mixture `M` of `imageLaw_closest_theory` at `qx`
is a probability law with image law `qx` and `M(A) ∈ [a, b]`; every probability law `μ` with
`μ(A) ∈ [a, b]` is at least as far from `Pd` in relative entropy and equals `M` when it is no
farther; and `M = Pd` when `P(A) ∈ [a, b]`. -/
theorem imageLaw_interval_closest_theory (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hA0 : 0 < ∑ k ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k)
    (hA1 : ∑ k ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k < 1) :
    ∀ x : ℝ, x = max a (min (∑ k ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k) b) →
    ∀ qx : Q → ℝ, qx = (fun k => if k ∈ 𝒜.accepting then
        x * 𝒜.evalProb (G.chart γ m) s k / ∑ k' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k'
      else (1 - x) * 𝒜.evalProb (G.chart γ m) s k /
        (1 - ∑ k' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k')) →
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).startLaw s
                (G.chart γ m) fun k => qx k / 𝒜.evalProb (G.chart γ m) s k)
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ :
                G.TreeAutomaton Q).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => qx k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => qx k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr)),
      ∀ Pd M : Measure (G.Derivation s), Pd = G.derivationMeasure (G.chart γ m) hP s →
        M = (⟨𝒜.step, Finset.univ.filter fun k => 0 < qx k⟩ : G.TreeAutomaton Q).regularMixture
          (fun k => qx k / 𝒜.evalProb (G.chart γ m) s k) (G.chart γ m) s hr hQ →
        IsProbabilityMeasure M ∧ (∀ k, 𝒜.imageLaw M k = ENNReal.ofReal (qx k)) ∧
        M {τ | 𝒜.IsAcceptedBy τ} ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b) ∧
        (∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          μ {τ | 𝒜.IsAcceptedBy τ} ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b) →
          InformationTheory.discreteRelEntropy M Pd ≤ InformationTheory.discreteRelEntropy μ Pd ∧
          (InformationTheory.discreteRelEntropy μ Pd ≤ InformationTheory.discreteRelEntropy M Pd →
            μ = M)) ∧
        (∑ k ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k ∈ Set.Icc a b → M = Pd) := by
  intro x hx qx hqx
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  set pA := ∑ k ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k with hpA
  have he0 : ∀ k, 0 ≤ 𝒜.evalProb (G.chart γ m) s k := fun k =>
    𝒜.zero_le_evalProb _ s k
  have hrest : ∑ k ∈ 𝒜.acceptingᶜ, 𝒜.evalProb (G.chart γ m) s k = 1 - pA := by
    rw [← 𝒜.sum_evalProb_eq_one hP hsub s, ← Finset.sum_add_sum_compl 𝒜.accepting,
      hpA]
    ring
  have hxa : a ≤ x := hx ▸ le_max_left _ _
  have hxb : x ≤ b := hx ▸ max_le hab (min_le_right _ _)
  have hx0 : 0 ≤ x := ha.trans hxa
  have hpA1 : 0 < 1 - pA := by linarith
  have hqx_in : ∀ k ∈ 𝒜.accepting, qx k = x * 𝒜.evalProb (G.chart γ m) s k / pA :=
    fun k hk => by rw [hqx]; exact if_pos hk
  have hqx_out : ∀ k ∈ 𝒜.acceptingᶜ, qx k = (1 - x) * 𝒜.evalProb (G.chart γ m) s k / (1 - pA) :=
    fun k hk => by rw [hqx]; exact if_neg (Finset.mem_compl.1 hk)
  have hq0 : ∀ k, 0 ≤ qx k := fun k => by
    by_cases hk : k ∈ 𝒜.accepting
    · rw [hqx_in k hk]
      exact div_nonneg (mul_nonneg hx0 (he0 k)) hA0.le
    · rw [hqx_out k (Finset.mem_compl.2 hk)]
      exact div_nonneg (mul_nonneg (by linarith) (he0 k)) hpA1.le
  have hq1 : ∑ k, qx k = 1 := by
    rw [← Finset.sum_add_sum_compl 𝒜.accepting, Finset.sum_congr rfl hqx_in,
      Finset.sum_congr rfl hqx_out, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.mul_sum, hrest, ← hpA]
    field_simp
    ring
  have hqpos : ∀ k, 0 < qx k → 0 < 𝒜.evalProb (G.chart γ m) s k := fun k hk => by
    by_contra h0
    have he : 𝒜.evalProb (G.chart γ m) s k = 0 := le_antisymm (not_lt.1 h0) (he0 k)
    by_cases hk' : k ∈ 𝒜.accepting
    · rw [hqx_in k hk', he, mul_zero, zero_div] at hk
      exact lt_irrefl 0 hk
    · rw [hqx_out k (Finset.mem_compl.2 hk'), he, mul_zero, zero_div] at hk
      exact lt_irrefl 0 hk
  obtain ⟨hP', hr, hQ, hmain⟩ := imageLaw_closest_theory G s 𝒜 γ m hadm hm qx hq0 hq1 hqpos
  refine ⟨hP', hr, hQ, fun Pd M hPd hM => ?_⟩
  obtain ⟨hMprob, hMimg, hMKL, -, -⟩ := hmain Pd M hPd hM
  have hPdprob : IsProbabilityMeasure Pd := hPd ▸ isProbabilityMeasure_derivationMeasure hP' hsub s
  set A := {τ : G.Derivation s | 𝒜.IsAcceptedBy τ} with hAdef
  have hPdA : Pd A = ENNReal.ofReal pA := by
    rw [measure_setOf_isAcceptedBy, hpA, ENNReal.ofReal_sum_of_nonneg fun k _ => he0 k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hPd]
    exact 𝒜.imageLaw_derivationMeasure hP' hsub s k
  have hMA : M A = ENNReal.ofReal x := by
    rw [measure_setOf_isAcceptedBy, Finset.sum_congr rfl fun k _ => hMimg k,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => hq0 k, Finset.sum_congr rfl hqx_in,
      ← Finset.sum_div, ← Finset.mul_sum, ← hpA, mul_div_assoc, div_self hA0.ne', mul_one]
  -- the relative entropy of the mixture is the coin divergence at `x`
  have hcell : ∀ (y r : ℝ) (k : Q), 0 < r →
      y * 𝒜.evalProb (G.chart γ m) s k / r *
          Real.log (y * 𝒜.evalProb (G.chart γ m) s k / r / 𝒜.evalProb (G.chart γ m) s k) =
        𝒜.evalProb (G.chart γ m) s k * (y / r * Real.log (y / r)) := by
    intro y r k hr
    rcases (he0 k).eq_or_lt with h0 | hk
    · rw [← h0]
      simp
    · rw [show y * 𝒜.evalProb (G.chart γ m) s k / r / 𝒜.evalProb (G.chart γ m) s k = y / r by
        field_simp]
      ring
  have hMKL' : InformationTheory.discreteRelEntropy M Pd =
      ENNReal.ofReal (x * Real.log (x / pA) + (1 - x) * Real.log ((1 - x) / (1 - pA))) := by
    have hin : ∑ k ∈ 𝒜.accepting, qx k * Real.log (qx k / 𝒜.evalProb (G.chart γ m) s k) =
        x * Real.log (x / pA) := by
      rw [Finset.sum_congr rfl fun k hk => (by rw [hqx_in k hk, hcell x pA k hA0] :
        qx k * Real.log (qx k / 𝒜.evalProb (G.chart γ m) s k) =
          𝒜.evalProb (G.chart γ m) s k * (x / pA * Real.log (x / pA))), ← Finset.sum_mul, ← hpA]
      field_simp
    have hout : ∑ k ∈ 𝒜.acceptingᶜ, qx k * Real.log (qx k / 𝒜.evalProb (G.chart γ m) s k) =
        (1 - x) * Real.log ((1 - x) / (1 - pA)) := by
      rw [Finset.sum_congr rfl fun k hk => (by rw [hqx_out k hk, hcell (1 - x) (1 - pA) k hpA1] :
        qx k * Real.log (qx k / 𝒜.evalProb (G.chart γ m) s k) =
          𝒜.evalProb (G.chart γ m) s k * ((1 - x) / (1 - pA) * Real.log ((1 - x) / (1 - pA)))),
        ← Finset.sum_mul, hrest]
      field_simp
    rw [hMKL, ← Finset.sum_add_sum_compl 𝒜.accepting, hin, hout]
  have hclose : ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      μ A ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b) →
      InformationTheory.discreteRelEntropy M Pd ≤ InformationTheory.discreteRelEntropy μ Pd ∧
      (InformationTheory.discreteRelEntropy μ Pd ≤ InformationTheory.discreteRelEntropy M Pd →
        μ = M) := by
    intro μ hμ hμA
    have hat : a ≤ (μ A).toReal := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hμA.1
    have htb : (μ A).toReal ≤ b := ENNReal.toReal_le_of_le_ofReal (ha.trans hab) hμA.2
    have hbet : min pA (μ A).toReal ≤ x ∧ x ≤ max pA (μ A).toReal := by
      rw [hx]
      exact ⟨(min_le_min_left _ htb).trans (le_max_right _ _),
        max_le (hat.trans (le_max_right _ _)) ((min_le_left _ _).trans (le_max_left _ _))⟩
    exact InformationTheory.discreteRelEntropy_le_and_eq_of_le_coinDiv_of_between hA0 hA1 hPdA
      hMA hMKL'.le μ hbet
  refine ⟨hMprob, hMimg, ?_, hclose, fun hpAI => ?_⟩
  · rw [hMA]
    exact ⟨ENNReal.ofReal_le_ofReal hxa, ENNReal.ofReal_le_ofReal hxb⟩
  · have hPdI : Pd A ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b) := by
      rw [hPdA]
      exact ⟨ENNReal.ofReal_le_ofReal hpAI.1, ENNReal.ofReal_le_ofReal hpAI.2⟩
    exact ((hclose Pd hPdprob hPdI).2
      (by rw [InformationTheory.discreteRelEntropy_self]; exact bot_le)).symm

/-- **The closest law is a draw law.** Let `G` be admissible with start `s`, `P = G.chart γ m` its
pricing output at a share vector `m`, `𝒜` a tree automaton and `q` a law on its states positive only
where the evaluation probabilities `P_𝒜(s, ·)` are. The start law of the automaton read with the
accepting states `{k | 0 < q k}` at the factor `q(k)/P_𝒜(s, k)` is `q`, and the entry conditions of
the labelled-copy door hold: the start law sums to one, every copy the root reaches through
productions of positive weight of the completed table has a nonzero tree total, and the live part is
formed with a finite size-weighted total of its live table. -/
theorem imageLaw_closest_door (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (q : Q → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    (hqpos : ∀ k, 0 < q k → 0 < 𝒜.evalProb (G.chart γ m) s k) :
    (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s (G.chart γ m)
      (fun k => q k / 𝒜.evalProb (G.chart γ m) s k) = q ∧
    ∑ k, (⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
      (G.chart γ m) (fun k => q k / 𝒜.evalProb (G.chart γ m) s k) k = 1 ∧
    (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
        (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) T) none x →
      NamedLaw.treeTotal
        (rootTable G (fun _ => Q) s
          ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
            (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
          ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
            (G.chart γ m))) x ≠ 0) ∧
    ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
        ((rootedCopy G (fun _ => Q) s).supportMask
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m)))) none,
      NamedLaw.sizeTotal
        (liveTable G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr)
        (liveStart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => q k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < q k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr) ≠ ⊤ :=
  ⟨startLaw_mk_filter_pos_div_evalProb 𝒜 (G.chart γ m) s q hq0 hq1 hqpos,
    (regularMixture_theory_chart G s _ γ m hadm hm
      (not_isConstrainRefused_mk_filter_pos G s 𝒜 γ m hadm hm q hq1 hqpos) _
      (div_evalProb_pos_of_mem_filter_pos 𝒜 (G.chart γ m) s q hqpos)).1⟩

/-- **The conditional law given acceptance is the closest law with its image law.** Let `G` be
admissible with start `s`, `P = G.chart γ m` its pricing output at a share vector `m` read as `Pd`,
`𝒜` a tree automaton whose constraint is not refused at `s`, `P_𝒜(s, ·)` its evaluation
probabilities, and `qA` the image law carried by the accepting states in `P`'s proportions
(`P_𝒜(s, k)/Σ_{k' accepting} P_𝒜(s, k')` on an accepting state, `0` elsewhere). The law of `Pd`
given acceptance is the regular mixture of `imageLaw_closest_theory` at `qA`, has image law `qA`,
and is the unique law of least relative entropy from `Pd` among the probability laws with image law
`qA`. -/
theorem cond_imageLaw_closest (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∀ qA : Q → ℝ, qA = (fun k => if k ∈ 𝒜.accepting then
        𝒜.evalProb (G.chart γ m) s k / ∑ k' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k'
      else 0) →
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).startLaw s
                (G.chart γ m) fun k => qA k / 𝒜.evalProb (G.chart γ m) s k)
              ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ :
                G.TreeAutomaton Q).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => qA k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).startLaw s
              (G.chart γ m) fun k => qA k / 𝒜.evalProb (G.chart γ m) s k)
            ((⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).conditionalTable
              (G.chart γ m))) hr)),
      ∀ Pd M : Measure (G.Derivation s), Pd = G.derivationMeasure (G.chart γ m) hP s →
        M = ProbabilityTheory.cond Pd {τ | 𝒜.IsAcceptedBy τ} →
        M = (⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ : G.TreeAutomaton Q).regularMixture
          (fun k => qA k / 𝒜.evalProb (G.chart γ m) s k) (G.chart γ m) s hr hQ ∧
        (∀ k, 𝒜.imageLaw M k = ENNReal.ofReal (qA k)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          (∀ k, 𝒜.imageLaw μ k = ENNReal.ofReal (qA k)) →
          InformationTheory.discreteRelEntropy M Pd ≤ InformationTheory.discreteRelEntropy μ Pd ∧
          (InformationTheory.discreteRelEntropy μ Pd ≤ InformationTheory.discreteRelEntropy M Pd →
            μ = M) := by
  intro qA hqA
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have he0 : ∀ k, 0 ≤ 𝒜.evalProb (G.chart γ m) s k := fun k =>
    𝒜.zero_le_evalProb _ s k
  have hS : 0 < ∑ k' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s k' := by
    have h := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse
      (f := fun _ => 1) fun _ _ => one_pos
    simpa only [mul_one] using h
  have hq0 : ∀ k, 0 ≤ qA k := fun k => by
    rw [hqA]
    dsimp only
    split_ifs
    exacts [div_nonneg (he0 k) hS.le, le_rfl]
  have hq1 : ∑ k, qA k = 1 := by
    rw [hqA, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hS.ne']
  have hqpos : ∀ k, 0 < qA k → 0 < 𝒜.evalProb (G.chart γ m) s k := fun k hk => by
    rw [hqA] at hk
    dsimp only at hk
    split_ifs at hk
    · exact (div_pos_iff_of_pos_right hS).1 hk
    · exact absurd hk (lt_irrefl 0)
  have hstart : 𝒜.startLaw s (G.chart γ m) (fun _ => 1) = qA := by
    funext k
    rw [startLaw_apply, hqA]
    simp only [mul_one]
  obtain ⟨hP', hr, hQ, hmain⟩ := imageLaw_closest_theory G s 𝒜 γ m hadm hm qA hq0 hq1 hqpos
  obtain ⟨hP₁, hr₁, hQ₁, hcond⟩ := cond_regularMixture G s 𝒜 γ m hadm hm hrefuse
  refine ⟨hP', hr, hQ, fun Pd M hPd hM => ?_⟩
  have hMeq : M = (⟨𝒜.step, Finset.univ.filter fun k => 0 < qA k⟩ :
      G.TreeAutomaton Q).regularMixture (fun k => qA k / 𝒜.evalProb (G.chart γ m) s k)
        (G.chart γ m) s hr hQ := by
    rw [hM, hPd, ← hcond]
    exact (regularMixture_mk_step_eq 𝒜 _
      ((startLaw_mk_filter_pos_div_evalProb 𝒜 _ s qA hq0 hq1 hqpos).trans hstart.symm)
      hr hQ hr₁ hQ₁).symm
  obtain ⟨-, himg, -, hclose, -⟩ := hmain Pd M hPd hMeq
  exact ⟨hMeq, himg, fun μ hμ hμq => ⟨(hclose μ hμ hμq).1, (hclose μ hμ hμq).2.1⟩⟩

/-- **The quota law is the closest law with a given size law.** Let `G` be admissible with start
`s`, `P = G.chart γ m` its pricing output at a share vector `m` read as `Pd`, `J ≥ 1` a frontier and
`q` quotas on the size classes (nonnegative, summing to one, positive only on classes of positive
base mass). The quota law is the regular mixture of `imageLaw_closest_theory` at the node counter;
it has size law `q`, its relative entropy from `Pd` is `Σ_i q_i ln(q_i/P_𝒜(s, i))`, with `P_𝒜(s, i)`
the base mass of the class `i`, and it is the unique law of least relative entropy from `Pd` among
the probability laws with size law `q`. -/
theorem quotaLaw_imageLaw_closest (G : Skeleton V) (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (J : ℕ) [NeZero J] (q : Fin J → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hqpos : ∀ i, 0 < q i → 0 < (G.nodeCounter J).evalProb (G.chart γ m) s i) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr' : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask (quotaRootTable G (G.chart γ m) s J q))
          none)
      (hQ' : (livePart G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr').IsProperLaw
        (liveRows G (fun _ => Fin J) s (quotaRootTable G (G.chart γ m) s J q) hr')),
    ∃ (hr : (rootedCopy G (fun _ => Fin J) s).IsMaskProductive
          ((rootedCopy G (fun _ => Fin J) s).supportMask
            (rootTable G (fun _ => Fin J) s
              ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
                G.TreeAutomaton (Fin J)).startLaw s (G.chart γ m)
                (fun k => q k / (G.nodeCounter J).evalProb (G.chart γ m) s k))
              ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
                G.TreeAutomaton (Fin J)).conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
              G.TreeAutomaton (Fin J)).startLaw s (G.chart γ m)
              (fun k => q k / (G.nodeCounter J).evalProb (G.chart γ m) s k))
            ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
              G.TreeAutomaton (Fin J)).conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Fin J) s
          (rootTable G (fun _ => Fin J) s
            ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
              G.TreeAutomaton (Fin J)).startLaw s (G.chart γ m)
              (fun k => q k / (G.nodeCounter J).evalProb (G.chart γ m) s k))
            ((⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
              G.TreeAutomaton (Fin J)).conditionalTable (G.chart γ m))) hr)),
      ∀ Pd M : Measure (G.Derivation s), Pd = G.derivationMeasure (G.chart γ m) hP s →
        M = quotaLaw G (G.chart γ m) s J q hr' hQ' →
        M = (⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
            G.TreeAutomaton (Fin J)).regularMixture
          (fun k => q k / (G.nodeCounter J).evalProb (G.chart γ m) s k) (G.chart γ m) s hr hQ ∧
        (∀ i, (G.nodeCounter J).imageLaw M i = ENNReal.ofReal (q i)) ∧
        InformationTheory.discreteRelEntropy M Pd =
          ENNReal.ofReal
            (∑ i, q i * Real.log (q i / (G.nodeCounter J).evalProb (G.chart γ m) s i)) ∧
        ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
          (∀ i, (G.nodeCounter J).imageLaw μ i = ENNReal.ofReal (q i)) →
          InformationTheory.discreteRelEntropy M Pd ≤ InformationTheory.discreteRelEntropy μ Pd ∧
          (InformationTheory.discreteRelEntropy μ Pd ≤ InformationTheory.discreteRelEntropy M Pd →
            μ = M) := by
  obtain ⟨hP, hr, hQ, hmain⟩ :=
    imageLaw_closest_theory G s (G.nodeCounter J) γ m hadm hm q hq0 hq1 hqpos
  obtain ⟨hr₁, hQ₁, hr', hQ', hquota⟩ :=
    quota_regularMixture G s γ m hadm hm J q hq0 hq1 hqpos
  refine ⟨hP, hr', hQ', hr, hQ, fun Pd M hPd hM => ?_⟩
  have hMeq : M = (⟨(G.nodeCounter J).step, Finset.univ.filter fun k => 0 < q k⟩ :
      G.TreeAutomaton (Fin J)).regularMixture
        (fun k => q k / (G.nodeCounter J).evalProb (G.chart γ m) s k) (G.chart γ m) s hr hQ := by
    rw [hM, ← hquota]
    exact (regularMixture_mk_step_eq (G.nodeCounter J) _
      ((startLaw_mk_filter_pos_div_evalProb _ _ s q hq0 hq1 hqpos).trans
        (startLaw_nodeCounter_quotaFactor G (G.chart γ m) s J q hq0 hq1 hqpos).symm)
      hr hQ hr₁ hQ₁).symm
  obtain ⟨-, himg, hKL, hclose, -⟩ := hmain Pd M hPd hMeq
  exact ⟨hMeq, himg, hKL, fun μ hμ hμq => ⟨(hclose μ hμ hμq).1, (hclose μ hμ hμq).2.1⟩⟩

end TreeAutomaton

end Skeleton

end PricedGrammars
