/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.SynchronizedState
import PricedGrammars.Classical.Probability.ImportanceIdentity
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Estimation.CountingBridgeForget
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.RecordedChangeTheory
import PricedGrammars.StructureChange.SynchronizedLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Unique runs give the conditional law

Let `𝒮` be a synchroniser of a grammar `G` with a kept set `κ`, and `⟨s, q₀⟩` a start copy at
which the synchronised grammar is not refused. When every derivation of `G` from `s` has at most
one run from `q₀`, forgetting the labels maps the derivations of the synchronised grammar onto
the event "admits a run from `q₀`", and the pricing `P` of an admissible `G`, carried
to the kept productions, has as its named law the law of `P` given
that event. Expected counts under that conditional are read off the synchronised grammar.

The constraint by a tree automaton (the transition mask of the state synchroniser) and the two
depth masks are instances, state by state.

## Main results

* `Skeleton.Synchronizer.uniqueRun_conditional_theory` — `G` admissible at the charge `γ`,
  `m` a share vector, the synchronised grammar unrefused at `⟨s, q₀⟩`, at most one run from `q₀`
  on every derivation from `s`: the event "admits a run" has positive mass; a derivation of the
  synchronised grammar forgetting to `τ` has, under the named law of the carried pricing, the mass
  `P(τ)/P(event)`; that named law is proper, strictly positive and subcritical, priced by exactly
  one share vector at every positive charge; and the expected count of a production of `G` under
  the conditional is the sum of its copies' expected uses at that share vector, at every positive
  charge.
* `Skeleton.Synchronizer.setOf_forget_eq` — on `G`, the image of forgetting at
  an unrefused start copy is the event "admits a run".
* `Skeleton.Synchronizer.nonempty_run_of_forget_eq_some`,
  `Skeleton.Synchronizer.isMaskProductive_iff_exists` — what forgets onto `τ` at an
  unrefused start copy carries a run on `τ`; unrefused exactly when some derivation carries a run.
* `Skeleton.transitionMask_uniqueRun_theory` — on `G`, for every state `q` of
  an automaton: unique runs of the transition mask from `q`, the event is "evaluates to `q`", and
  the start copy is unrefused exactly when the event is nonempty; acceptance is the union of the
  events over the accepting states.
* `Skeleton.depthMask_uniqueRun_theory` — on `G`, at a depth bound `K ≥ 1`:
  unique runs from depth `0` at the depth and the full mask; the events are "height at most `K`"
  and "every leaf at depth `K`"; unrefused exactly when the event is nonempty.
* `Skeleton.Synchronizer.lintegral_cond_eq_tsum_forget_of_subsingleton_run` — `G` admissible, a
  share vector, an unrefused start copy and at most one run on each derivation: an integral under
  the conditional law is a sum over the derivations of the synchronised grammar.

## Modeling decisions

* The conditional law is Mathlib's `ProbabilityTheory.cond` of the derivation measure of `P` at the
  event `{τ | Nonempty (𝒮.Run κ s τ q₀)}`; expected counts are `Skeleton.expectedCountsUnder`.
* The carried pricing is `Synchronizer.carry` of `P`; its named law is `namedRows` on the
  synchronised grammar `𝒮.atStart κ ⟨s, q₀⟩`. The surcharges of the synchroniser (its `cost`
  field) are not read.
* The indicator of a production carried to the copies is stated at any decision procedure `d` for
  equality of the pairs `⟨R, p⟩`, an implicit argument, so that a classical one is included.
* Uniqueness of runs is assumed from the start copy only, for the derivations of `G` from `s`.

## Scope

* The conditional statement needs an unrefused start
  copy and unique runs from `q₀`; without uniqueness nothing is claimed about the carried named
  law here.
* The instances cover the transition mask of a tree automaton and the two depth masks; that the
  conditional rows of the constraint are a mixture over the accepting states is not restated.

## Tags

synchroniser, run, conditional law, named law, counting bridge, tree automaton, depth limit
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace Synchronizer

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

/-- **What forgets onto `τ` carries a run on `τ`**: on `G`, at an unrefused start copy
`x₀`, a derivation of the synchronised grammar from a copy `x` that forgets to `τ` gives a run on
`τ` from the state of `x`. -/
theorem nonempty_run_of_forget_eq_some {x₀ x : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) {τ : G.Derivation x.1}
    (ht : 𝒮.forget κ hs h t = some τ) : Nonempty (𝒮.Run κ x.1 τ x.2) := by
  rw [𝒮.forget_eq_runEquiv κ hs h t, Option.some_inj] at ht
  subst ht
  exact ⟨(𝒮.runEquiv κ hs h t).2⟩

/-- **The image of forgetting at the start copy is the event "admits a run"**: at an
unrefused start copy `x₀`, the derivations of `G` from the rule of `x₀` onto which some
derivation of the synchronised grammar forgets are those carrying a run from the state of `x₀`. -/
theorem setOf_forget_eq (x₀ : Σ _ : V, Q)
    (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    {τ : G.Derivation x₀.1 | ∃ t, 𝒮.forget κ hs
        (𝒮.graph.keptStart κ x₀ hs).2 t =
          some τ} =
      {τ | Nonempty (𝒮.Run κ x₀.1 τ x₀.2)} := by
  ext τ
  constructor
  · rintro ⟨t, ht⟩
    exact 𝒮.nonempty_run_of_forget_eq_some κ hs _ t ht
  · rintro ⟨r⟩
    refine ⟨(𝒮.runEquiv κ hs _).symm ⟨τ, r⟩, ?_⟩
    rw [𝒮.forget_eq_runEquiv κ hs, Equiv.apply_symm_apply]
    rfl

omit [DecidableEq V] in
/-- When every derivation of `G` from the rule `R` has at most one run from the state `q`, two pairs
of a derivation from `R` and a run on it from `q` are equal as soon as their derivations are. -/
theorem sigma_run_ext {R : V} {q : Q} (huniq : ∀ τ : G.Derivation R, Subsingleton (𝒮.Run κ R τ q))
    {a b : Σ τ : G.Derivation R, 𝒮.Run κ R τ q} (h : a.1 = b.1) : a = b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain rfl : a₁ = b₁ := h
  rw [(huniq a₁).elim a₂ b₂]

/-- **Unique runs give the conditional law.** Let `G` be admissible with start `s` at the charge
`γ`, `m` a share vector and `P` the pricing at `(γ, m)`; let a synchroniser with a kept set `κ` be
unrefused at the start copy `⟨s, q₀⟩`, and let every derivation of `G` from `s` have at most one
run from `q₀`. Then the event "admits a run from `q₀`" has positive mass; every derivation of the
synchronised grammar forgetting to `τ` has, under the named law of the carried pricing, the mass
`P(τ)/P(admits a run)`; that named law is proper, strictly positive and subcritical, priced by
exactly one share vector at every positive charge; and at every positive charge the expected count
of a production of `G` under the conditional law is the sum, over its copies, of their expected
uses at that share vector. -/
theorem uniqueRun_conditional_theory {d : DecidableEq (Σ S : V, G.Production S)} (s : V)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (q₀ : Q)
    (hs : 𝒮.graph.IsMaskProductive κ ⟨s, q₀⟩)
    (huniq : ∀ τ : G.Derivation s, Subsingleton (𝒮.Run κ s τ q₀)) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      0 < G.derivationMeasure (G.chart γ m) hP s {τ | Nonempty (𝒮.Run κ s τ q₀)} ∧
      (∀ (t : (𝒮.atStart κ ⟨s, q₀⟩ hs).Derivation
          (𝒮.graph.keptStart κ ⟨s, q₀⟩
            hs)) (τ : G.Derivation s),
        𝒮.forget κ hs (𝒮.graph.keptStart κ ⟨s, q₀⟩
            hs).2 t = some τ →
          t.prob ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) =
            τ.prob (G.chart γ m) / (G.derivationMeasure (G.chart γ m) hP s
              {τ | Nonempty (𝒮.Run κ s τ q₀)}).toReal) ∧
      (𝒮.atStart κ ⟨s, q₀⟩ hs).IsProperLaw
        ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) ∧
      (𝒮.atStart κ ⟨s, q₀⟩ hs).IsPositiveLaw
        ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) ∧
      (𝒮.atStart κ ⟨s, q₀⟩ hs).IsSubcriticalLaw
        ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) ∧
      (∀ γ' : (𝒮.atStart κ ⟨s, q₀⟩ hs).ProdFun, (𝒮.atStart κ ⟨s, q₀⟩ hs).IsPositiveCharge γ' →
        ∃! m' : (𝒮.atStart κ ⟨s, q₀⟩ hs).ProdFun, (𝒮.atStart κ ⟨s, q₀⟩ hs).IsShareVector m' ∧
          (𝒮.atStart κ ⟨s, q₀⟩ hs).chart γ' m' =
            (𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) ∧
      ∀ γ' : (𝒮.atStart κ ⟨s, q₀⟩ hs).ProdFun, (𝒮.atStart κ ⟨s, q₀⟩ hs).IsPositiveCharge γ' →
        ∀ (R : V) (p : G.Production R),
          G.expectedCountsUnder (ProbabilityTheory.cond
              (G.derivationMeasure (G.chart γ m) hP s) {τ | Nonempty (𝒮.Run κ s τ q₀)}) R p =
            ∑ y, ∑ e : (𝒮.atStart κ ⟨s, q₀⟩ hs).Production y,
              𝒮.carry κ ⟨s, q₀⟩ hs (fun R' p' =>
                  @ite ℝ ((⟨R', p'⟩ : Σ S : V, G.Production S) = ⟨R, p⟩) (d _ _) 1 0) y e *
                (𝒮.atStart κ ⟨s, q₀⟩ hs).drawnUses false γ'
                  ((𝒮.atStart κ ⟨s, q₀⟩ hs).chartInv γ'
                    ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))))
                  (𝒮.graph.keptStart κ ⟨s, q₀⟩
                    hs) y e := by
  let _ := d
  have hg := hs
  obtain ⟨hP, hpos, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  set P := G.chart γ m with hPdef
  set E : Set (G.Derivation s) := {τ | Nonempty (𝒮.Run κ s τ q₀)} with hEdef
  have h₀ := (𝒮.graph.keptStart κ ⟨s, q₀⟩ hg).2
  obtain ⟨hpreH, hprodH⟩ := (𝒮.atStart_refusal κ ⟨s, q₀⟩).2 hs
  let F : (𝒮.atStart κ ⟨s, q₀⟩ hs).Derivation
      (𝒮.graph.keptStart κ ⟨s, q₀⟩ hg) → G.Derivation s :=
    fun t => (𝒮.runEquiv κ hs h₀ t).1
  have hF : Function.Injective F := fun t t' htt =>
    (𝒮.runEquiv κ hs h₀).injective (𝒮.sigma_run_ext κ huniq htt)
  have hFE : ∀ t, F t ∈ E := fun t => ⟨(𝒮.runEquiv κ hs h₀ t).2⟩
  have hrange : ∀ τ ∈ E, ∃ t, F t = τ := by
    rintro τ ⟨r⟩
    exact ⟨(𝒮.runEquiv κ hs h₀).symm ⟨τ, r⟩, by simp [F]⟩
  have hω : ∀ y (e : (𝒮.atStart κ ⟨s, q₀⟩ hs).Production y), 0 < 𝒮.carry κ ⟨s, q₀⟩ hs P y e :=
    fun _ _ => hpos _ _
  have hprobF : ∀ t, t.prob (𝒮.carry κ ⟨s, q₀⟩ hs P) = (F t).prob P := fun t =>
    𝒮.prob_carry_runEquiv κ hs h₀ t hpos
  have hsize₀ : NamedLaw.sizeTotal (𝒮.carry κ ⟨s, q₀⟩ hs P)
      (𝒮.graph.keptStart κ ⟨s, q₀⟩ hg) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub s) ?_
    rw [NamedLaw.sizeTotal]
    have he : ∀ t : (𝒮.atStart κ ⟨s, q₀⟩ hs).Derivation
        (𝒮.graph.keptStart κ ⟨s, q₀⟩ hg),
        (DerivationLaw.nodeCount t : ℝ≥0∞) * ENNReal.ofReal (t.prob (𝒮.carry κ ⟨s, q₀⟩ hs P)) =
          (DerivationLaw.nodeCount (F t) : ℝ≥0∞) * ENNReal.ofReal ((F t).prob P) := fun t => by
      rw [hprobF]
      congr 2
      exact 𝒮.nodeCount_runEquiv κ hs h₀ t
    rw [tsum_congr he]
    exact ENNReal.tsum_comp_le_tsum_of_injective hF
      (fun τ => (DerivationLaw.nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P))
  have hsizeAll := NamedLaw.door_of_start hprodH hpreH hω hsize₀
  obtain ⟨hZ, hprob, hQ, hQpos, hQsub, hex, -⟩ := NamedLaw.door hprodH hω hsizeAll
  have hZE : NamedLaw.treeTotal (𝒮.carry κ ⟨s, q₀⟩ hs P)
      (𝒮.graph.keptStart κ ⟨s, q₀⟩ hg) =
        G.derivationMeasure P hP s E := by
    rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ fun y e => (hω y e).le,
      SizeEquipartition.derivationMeasure_eq_tsum hP hsub]
    simp_rw [hprobF]
    have hsupp : Function.support (E.indicator fun τ => ENNReal.ofReal (τ.prob P)) ⊆
        Set.range F := fun τ hτ => hrange τ (Set.mem_of_indicator_ne_zero hτ)
    rw [← hF.tsum_eq hsupp]
    exact tsum_congr fun t =>
      (Set.indicator_of_mem (hFE t) (fun τ => ENNReal.ofReal (τ.prob P))).symm
  have hEtop : G.derivationMeasure P hP s E ≠ ⊤ :=
    TreeAutomaton.derivationMeasure_ne_top hP s E
  have hEpos : 0 < G.derivationMeasure P hP s E := by
    rw [← hZE]
    exact (hZ _).1
  refine ⟨hP, hEpos, fun t τ ht => ?_, hQ, hQpos, hQsub, hex, fun γ' hγ' R p => ?_⟩
  · rw [hprob t, hprobF, hZE]
    congr 2
    exact (𝒮.forget_eq_some_iff κ hs h₀ t τ).1 ht
  · refine expectedCountsUnder_eq_sum_drawnUses_of_injective hpreH hprodH hγ' hQ hQpos
      hQsub _ F hF (fun t => ?_) (fun τ hτ => ?_) p _ (fun y e => ?_) (fun t => ?_)
    · rw [ProbabilityTheory.cond_singleton_of_mem _ (hFE t),
        RootConditioning.derivationMeasure_singleton G hP hsub,
        RootConditioning.derivationMeasure_singleton (𝒮.atStart κ ⟨s, q₀⟩ hs) hQ hQsub, hprob t,
        hprobF, hZE,
        ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hEpos.ne' hEtop),
        ENNReal.ofReal_toReal hEtop, div_eq_mul_inv, mul_comm]
    · have hτE : τ ∉ E := fun h => hτ (hrange τ h)
      rw [ProbabilityTheory.cond_apply (DiscreteMeasurableSpace.forall_measurableSet _),
        Set.inter_singleton_eq_empty.2 hτE, measure_empty, mul_zero]
    · simp only [carry]
      split_ifs <;> norm_num
    · refine (derivProductionCount_eq_ofReal_derivCharge G R p (F t)).trans ?_
      congr 1
      exact (𝒮.derivCharge_runEquiv κ hs h₀ t _).symm

omit [DecidableEq V] in
/-- **Unrefused exactly when some derivation carries a run**: on `G`, the
synchronised grammar at `x₀` is not refused iff some derivation of `G` from the rule of `x₀` has a
run from its state. -/
theorem isMaskProductive_iff_exists (x₀ : Σ _ : V, Q) :
    𝒮.graph.IsMaskProductive κ x₀ ↔
      ∃ τ : G.Derivation x₀.1, Nonempty (𝒮.Run κ x₀.1 τ x₀.2) := by
  refine not_not.symm.trans ((not_congr (𝒮.not_isMaskProductive_iff_isEmpty κ x₀)).trans ?_)
  rw [not_isEmpty_iff]
  exact ⟨fun ⟨⟨τ, r⟩⟩ => ⟨τ, ⟨r⟩⟩, fun ⟨τ, ⟨r⟩⟩ => ⟨⟨τ, r⟩⟩⟩

/-- **Integrals under the conditional law, on the synchronised grammar**: let `G` be admissible
at `γ`, `P` the pricing at a share vector `m`, and let the synchroniser be unrefused at the start
copy `⟨s, q₀⟩` with at most one run from `q₀` on every derivation from `s`. Then the integral of
any `f` under `P` conditioned on the derivations with a run is the sum, over the derivations of the
synchronised grammar, of `f` at the forgotten derivation times its mass under the named law of the
carried pricing, whose rows are taken proper. -/
theorem lintegral_cond_eq_tsum_forget_of_subsingleton_run (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (q₀ : Q)
    (hs : 𝒮.graph.IsMaskProductive κ ⟨s, q₀⟩)
    (huniq : ∀ τ : G.Derivation s, Subsingleton (𝒮.Run κ s τ q₀))
    (hP : G.IsProperLaw (G.chart γ m))
    (hQ : (𝒮.atStart κ ⟨s, q₀⟩ hs).IsProperLaw
      ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))))
    (f : G.Derivation s → ℝ≥0∞) :
    ∫⁻ τ, f τ ∂ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
        {τ | Nonempty (𝒮.Run κ s τ q₀)} =
      ∑' t, f (𝒮.runEquiv κ hs (𝒮.graph.keptStart κ ⟨s, q₀⟩ hs).2 t).1 *
        (𝒮.atStart κ ⟨s, q₀⟩ hs).derivationMeasure
          ((𝒮.atStart κ ⟨s, q₀⟩ hs).namedRows (𝒮.carry κ ⟨s, q₀⟩ hs (G.chart γ m))) hQ
          (𝒮.graph.keptStart κ ⟨s, q₀⟩ hs) {t} := by
  obtain ⟨-, -, hsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  obtain ⟨_, hEpos, hmass, _, -, hQsub, -, -⟩ :=
    𝒮.uniqueRun_conditional_theory κ (d := Classical.decEq _) s γ m hadm hm q₀ hs huniq
  have h₀ : (⟨s, q₀⟩ : Σ _ : V, Q) ∈ 𝒮.graph.keptReachSet κ ⟨s, q₀⟩ hs :=
    (𝒮.graph.keptStart κ ⟨s, q₀⟩ hs).2
  set E : Set (G.Derivation s) := {τ | Nonempty (𝒮.Run κ s τ q₀)} with hEdef
  set μ := G.derivationMeasure (G.chart γ m) hP s with hμdef
  set e := 𝒮.runEquiv κ hs h₀ with hedef
  have hF : Function.Injective fun t => (e t).1 := fun t t' htt =>
    e.injective (𝒮.sigma_run_ext κ huniq htt)
  have hrange : ∀ τ ∈ E, ∃ t, (e t).1 = τ := by
    rintro τ ⟨r⟩
    exact ⟨e.symm ⟨τ, r⟩, by simp⟩
  have hEtop : μ E ≠ ⊤ := TreeAutomaton.derivationMeasure_ne_top hP s E
  have hEreal : 0 < (μ E).toReal := ENNReal.toReal_pos hEpos.ne' hEtop
  have hmassF : ∀ t, (𝒮.atStart κ ⟨s, q₀⟩ hs).derivationMeasure _ hQ _ {t} =
      (μ E)⁻¹ * ENNReal.ofReal ((e t).1.prob (G.chart γ m)) := fun t => by
    rw [RootConditioning.derivationMeasure_singleton _ hQ hQsub]
    refine (congrArg ENNReal.ofReal
      (hmass t (e t).1 (𝒮.forget_eq_runEquiv κ hs h₀ t))).trans ?_
    rw [ENNReal.ofReal_div_of_pos hEreal, ENNReal.ofReal_toReal hEtop, div_eq_mul_inv, mul_comm]
  have hcond : ∀ τ : G.Derivation s, ProbabilityTheory.cond μ E {τ} =
      E.indicator (fun τ => (μ E)⁻¹ * ENNReal.ofReal (τ.prob (G.chart γ m))) τ := fun τ => by
    by_cases hτ : τ ∈ E
    · rw [Set.indicator_of_mem hτ, ProbabilityTheory.cond_singleton_of_mem _ hτ,
        RootConditioning.derivationMeasure_singleton G hP hsub]
    · rw [Set.indicator_of_notMem hτ,
        ProbabilityTheory.cond_apply (DiscreteMeasurableSpace.forall_measurableSet _),
        Set.inter_singleton_eq_empty.2 hτ, measure_empty, mul_zero]
  rw [lintegral_countable']
  have hsupp : Function.support (fun τ => f τ * ProbabilityTheory.cond μ E {τ}) ⊆
      Set.range fun t => (e t).1 := by
    intro τ hτ
    by_contra hn
    refine hτ ?_
    have hτE : τ ∉ E := fun h => hn (hrange τ h)
    simp only [hcond, Set.indicator_of_notMem hτE, mul_zero]
  rw [← hF.tsum_eq hsupp]
  refine tsum_congr fun t => ?_
  have hFE : (e t).1 ∈ E := ⟨(e t).2⟩
  rw [hcond, Set.indicator_of_mem hFE]
  exact congrArg (f (e t).1 * ·) (hmassF t).symm

end Synchronizer

section Instances

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The constraint by a tree automaton has unique runs, state by state.** On `G`,
for an automaton `𝒜` and every state `q`, the state synchroniser at the transition mask has at
most one run from `q` on every derivation from `s`; the event "admits a run from `q`" is "evaluates
to `q`"; the start copy `⟨s, q⟩` is unrefused exactly when some derivation evaluates to `q`. The
accepted derivations are the union of these events over the accepting states. -/
theorem transitionMask_uniqueRun_theory (s : V) {Q : Type} [Fintype Q]
    [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) :
    (∀ q : Q,
      (∀ τ : G.Derivation s,
        Subsingleton ((G.stateSynchronizer Q).Run 𝒜.transitionMask s τ q)) ∧
      {τ : G.Derivation s | Nonempty ((G.stateSynchronizer Q).Run 𝒜.transitionMask s τ q)} =
        {τ | 𝒜.evalState τ = some q} ∧
      ((G.stateSynchronizer Q).graph.IsMaskProductive 𝒜.transitionMask ⟨s, q⟩ ↔
        ∃ τ : G.Derivation s, 𝒜.evalState τ = some q)) ∧
    {τ : G.Derivation s | 𝒜.IsAcceptedBy τ} =
      ⋃ q ∈ 𝒜.accepting,
        {τ : G.Derivation s | Nonempty ((G.stateSynchronizer Q).Run 𝒜.transitionMask s τ q)} := by
  have hset : ∀ q : Q,
      {τ : G.Derivation s | Nonempty ((G.stateSynchronizer Q).Run 𝒜.transitionMask s τ q)} =
        {τ | 𝒜.evalState τ = some q} := fun q =>
    Set.ext fun τ => (run_transitionMask_theory 𝒜 s τ q).2
  refine ⟨fun q => ⟨fun τ => (run_transitionMask_theory 𝒜 s τ q).1, hset q, ?_⟩, ?_⟩
  · refine ((G.stateSynchronizer Q).isMaskProductive_iff_exists 𝒜.transitionMask
      ⟨s, q⟩).trans ?_
    exact exists_congr fun τ => (run_transitionMask_theory 𝒜 s τ q).2
  · ext τ
    simp only [Set.mem_iUnion, hset, Set.mem_ofPred_eq, TreeAutomaton.IsAcceptedBy, exists_prop]

/-- **The depth masks have unique runs.** On `G`, for a depth bound `K ≥ 1`, the state
synchroniser by the depths has at most one run from depth `0` on every derivation from `s`, at the
depth mask and at the full mask; the event "admits a run from depth `0`" is "height at most `K`"
(depth mask), resp. "every leaf at depth `K`" (full mask); the start copy `⟨s, 0⟩` is unrefused
exactly when the event is nonempty. -/
theorem depthMask_uniqueRun_theory (s : V) (K : ℕ) [NeZero K] :
    ((∀ τ : G.Derivation s,
        Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) s τ 0)) ∧
      {τ : G.Derivation s | Nonempty ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) s τ 0)} =
        {τ | DerivationLaw.height τ ≤ K} ∧
      ((G.stateSynchronizer (Fin K)).graph.IsMaskProductive (G.depthMask K) ⟨s, 0⟩ ↔
        ∃ τ : G.Derivation s, DerivationLaw.height τ ≤ K)) ∧
    (∀ τ : G.Derivation s,
        Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) s τ 0)) ∧
      {τ : G.Derivation s | Nonempty ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) s τ 0)} =
        {τ | τ.LeafLevel K 0} ∧
      ((G.stateSynchronizer (Fin K)).graph.IsMaskProductive (G.fullMask K) ⟨s, 0⟩ ↔
        ∃ τ : G.Derivation s, τ.LeafLevel K 0) := by
  have hd : ∀ τ : G.Derivation s, Nonempty ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) s
      τ 0) ↔ DerivationLaw.height τ ≤ K := fun τ => by
    rw [(run_depthMask_theory K s τ 0).2, Fin.val_zero, add_zero]
  have hf : ∀ τ : G.Derivation s, Nonempty ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) s
      τ 0) ↔ τ.LeafLevel K 0 := fun τ => by
    rw [(run_fullMask_theory K s τ 0).2, Fin.val_zero]
  refine ⟨⟨fun τ => (run_depthMask_theory K s τ 0).1, Set.ext hd, ?_⟩,
    fun τ => (run_fullMask_theory K s τ 0).1, Set.ext hf, ?_⟩
  · exact ((G.stateSynchronizer (Fin K)).isMaskProductive_iff_exists (G.depthMask K)
      ⟨s, 0⟩).trans (exists_congr hd)
  · exact ((G.stateSynchronizer (Fin K)).isMaskProductive_iff_exists (G.fullMask K)
      ⟨s, 0⟩).trans (exists_congr hf)

end Instances

end Skeleton

end PricedGrammars
