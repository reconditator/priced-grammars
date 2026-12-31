/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.PriorPseudoCounts
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Estimation.CountingBridgeForget
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.ConstrainedRejectionLaw

/-!
# The counting bridge of a constraint automaton

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, and
`𝒜` a constraint automaton (a deterministic bottom-up tree automaton over the productions of `G`)
whose CONSTRAIN is not refused. The expected number of uses of a production `p` of `G` under the
law of `P` given acceptance by `𝒜` is computed on the constrained grammar `G_𝒜`
(`𝒜.constrainedGrammar s hs`, formed under the proof `hs` that the constraint is not refused) by
one linear solve: it is the sum, over the
productions of `G_𝒜` that are copies of `p`, of their expected uses at the conditional share
vector `m_𝒜 = χ_{γ'}⁻¹(Q_𝒜)` at any positive charge `γ'` of `G_𝒜`.

## Main definitions

* `Skeleton.TreeAutomaton.copyExpectedUses` — the sum of the expected uses of the copies of
  a production of `G` in `G_𝒜` at the conditional share vector.

## Main results

* `Skeleton.TreeAutomaton.expectedCountsUnder_cond_isAcceptedBy` — the counting bridge:
  admissible `G` at `γ`, share vector `m`, `𝒜` not refused, every positive charge `γ'` of `G_𝒜`;
  the expected count `G.expectedCountsUnder (cond μ_P {τ | 𝒜.IsAcceptedBy τ}) R p` equals
  `𝒜.copyExpectedUses s hs P γ' R p = Σ_y Σ_e ι_p(y, e) · drawnUses false γ' m_𝒜 (start) y e`,
  `ι_p` the indicator of `p` carried onto `G_𝒜` by `constrainedProdFun` (`0` at the fresh start
  productions) and read on `G_𝒜`.

## Modeling decisions

* The conditional law is Mathlib's `ProbabilityTheory.cond` of the derivation measure of `P` at
  the accepted set; its expected counts are `expectedCountsUnder`.
* The copies of `p` in `G_𝒜` are marked by the indicator of `p` (at any decision procedure for
  equality of the pairs `⟨R', p'⟩`, an implicit argument read off the statement) carried by
  `constrainedProdFun s hs` with start value `0`; the expected uses are `drawnUses false` from
  `𝒜.constrainedStart s hs` at the chart's read-off of the conditional rows
  `conditionalRows s hs P`, so the right-hand side is a pricing output of `G_𝒜`.
* The proof carries the derivation measure of `G_𝒜` onto the conditional law through forgetting
  (`constrainedForget s hs`), an injection onto the accepted derivations, by the general bridge
  `Skeleton.expectedCountsUnder_eq_sum_drawnUses_of_injective`.

## Scope

Stated for one automaton at a time, not refused, at a positive charge of `G_𝒜`; when CONSTRAIN is
refused the conditional law is the zero measure and nothing is claimed. The identity concerns
expected production counts only, not higher moments.

## Tags

counting bridge, constraint automaton, expected counts, conditional law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

/-- **The expected uses of the copies of a production** on the constrained grammar `G_𝒜`
(`𝒜.constrainedGrammar s hs`, formed when the constraint of the tree automaton `𝒜` is not refused at
`s`): the sum, over the productions of `G_𝒜`, of the indicator of the production `p` of `R` carried
onto `G_𝒜` (`1` at the copies of `p`, `0` elsewhere and at the fresh start productions) times their
expected uses (`drawnUses false`) from the start `𝒜.constrainedStart s hs` at the share vector
`χ_{γ'}⁻¹(Q_𝒜)` read off the conditional rows `Q_𝒜` of `P` at the charge `γ'`. -/
noncomputable def copyExpectedUses {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
    [DecidableEq (Σ S : V, G.Production S)] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (P : G.ProdFun) (γ' : (𝒜.constrainedGrammar s hs).ProdFun) (R : V)
    (p : G.Production R) : ℝ :=
  ∑ y, ∑ e : (𝒜.constrainedGrammar s hs).Production y,
    𝒜.constrainedProdFun s hs
        (fun R' p' => if (⟨R', p'⟩ : Σ S : V, G.Production S) = ⟨R, p⟩ then 1 else 0)
        (fun _ => 0) y e *
      (𝒜.constrainedGrammar s hs).drawnUses false γ'
        ((𝒜.constrainedGrammar s hs).chartInv γ' (𝒜.conditionalRows s hs P))
        (𝒜.constrainedStart s hs) y e

/-- **The counting bridge of a constraint automaton.** Let `G` be admissible with start `s` at the
charge `γ`, `P` its pricing at the share vector `m`, and CONSTRAIN by `𝒜` not refused. At every
positive charge `γ'` of the constrained grammar `G_𝒜`, the expected count of every production `p`
of `R` under the law of `P` given acceptance by `𝒜` is the sum of the expected uses of its copies
in `G_𝒜` at the share vector `χ_{γ'}⁻¹(Q_𝒜)` of the conditional rows `Q_𝒜`
(`copyExpectedUses`). -/
theorem expectedCountsUnder_cond_isAcceptedBy {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {decP : DecidableEq (Σ S : V, G.Production S)} (s : V) {Q : Type}
    [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      ∀ γ' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
        (𝒜.constrainedGrammar s hrefuse).IsPositiveCharge γ' →
        ∀ (R : V) (p : G.Production R),
          G.expectedCountsUnder (ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
              {τ | 𝒜.IsAcceptedBy τ}) R p =
            𝒜.copyExpectedUses s hrefuse (G.chart γ m) γ' R p := by
  obtain ⟨hP, hcond⟩ := TreeAutomaton.prob_eq_cond_isAcceptedBy G s 𝒜 γ m hadm hm hrefuse
  obtain ⟨-, -, -, -, hQp, hQpos, hQsub, -⟩ :=
    TreeAutomaton.conditional_law_theory 𝒜 s γ m hadm hm hrefuse
  obtain ⟨hpre', hprod'⟩ := ((𝒜.constrained_admissible s).2 hrefuse).1
  refine ⟨hP, fun γ' hγ' R p => ?_⟩
  have hsome := fun t => 𝒜.constrainedForget_isSome s hrefuse t
  let F := fun t => Classical.choose (hsome t)
  have hFspec : ∀ t, 𝒜.constrainedForget s hrefuse t = some (F t) :=
    fun t => (Classical.choose_spec (hsome t)).1
  have hFinj : Function.Injective F := by
    intro t₁ t₂ h
    have h2 := hFspec t₂
    rw [← h] at h2
    exact 𝒜.constrainedForget_injective s hrefuse (hFspec t₁) h2
  have hchart := ChargedChartBijection.chart_chartInv hγ' hQp hQpos hQsub
  refine expectedCountsUnder_eq_sum_drawnUses_of_injective hpre' hprod' hγ' hQp hQpos hQsub
    _ F hFinj (fun t => ?_) (fun τ hτ => ?_) p _ (fun y e => ?_) (fun t => ?_)
  · have := hcond γ' hγ' t (F t) (hFspec t)
    rw [hchart] at this
    rw [RootConditioning.derivationMeasure_singleton _ hQp hQsub, this]
  · have hacc : ¬ 𝒜.IsAcceptedBy τ := by
      intro hτa
      obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hτa
      exact hτ ⟨τ', Option.some_injective _ ((hFspec τ').symm.trans hτ')⟩
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    have : {σ | 𝒜.IsAcceptedBy σ} ∩ {τ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun σ hσ => hacc (Set.mem_singleton_iff.mp hσ.2 ▸ hσ.1)
    rw [this, measure_empty, mul_zero]
  · obtain ⟨_ | x, hx⟩ := y
    · exact le_rfl
    · change 0 ≤ ite _ _ _
      split_ifs <;> norm_num
  · obtain ⟨q, -, hq⟩ := 𝒜.derivCharge_constrainedForget s hrefuse
      (fun R' p' => if (⟨R', p'⟩ : Σ S : V, G.Production S) = ⟨R, p⟩ then (1 : ℝ) else 0)
      (fun _ => 0) (hFspec t)
    rw [derivProductionCount_eq_ofReal_derivCharge]
    exact congrArg ENNReal.ofReal (hq.trans (zero_add _)).symm
end TreeAutomaton

end Skeleton

end PricedGrammars
