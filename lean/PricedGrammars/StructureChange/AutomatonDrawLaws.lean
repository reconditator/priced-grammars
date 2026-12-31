/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedRejectionLaw
import PricedGrammars.StructureChange.LabeledCopyMixture
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The draw laws of an automaton's conditional table

Let `𝒜` be a deterministic bottom-up tree automaton over a grammar `G`, and `P` a
proper, strictly positive, subcritical law of `G` with evaluation probabilities `β`. Take the
rooted labelled copy with the states as values, the conditional table of `𝒜` at `P`
(`TreeAutomaton.conditionalTable`) as weight table, and the start law at a positive factor `g`
(`TreeAutomaton.startLaw`) at the root. Its draw law gives a derivation `τ` of `G` from `s` the
mass `g(q)·P(τ) / Σ_{q' accepting} β(s, q')·g(q')` when `τ` evaluates to an accepting state `q`,
and `0` when `τ` is not accepted. At the factor `1`, and at the pricing output of an admissible
grammar, this is the law of `P` conditioned on acceptance.

## Main results

* `Skeleton.TreeAutomaton.namedRows_maskedTable` — on a grammar, for `P` proper
  and subcritical and a nonempty state type, the named law of the transition-masked table is the
  conditional table.
* `Skeleton.TreeAutomaton.drawLaw_startLaw_conditionalTable` — for `P`
  proper, strictly positive and subcritical, a factor `g > 0` with positive normaliser: the draw
  law exists (the live part is formed and its named law proper), is a probability law, and has
  the masses above.
* `Skeleton.TreeAutomaton.conditional_drawLaw_theory` — for `G` admissible with start `s`,
  `P = G.chart γ m` its pricing output at any share vector, and an automaton not refused at `s`:
  the draw law of the conditional table with the start law at the factor `1` is
  `ProbabilityTheory.cond` of the derivation law of `P` at the accepted derivations, and the tree
  total of the transition-masked table at `⟨R, q⟩` is `β(R, q)`.

## Modeling decisions

* The law of `P` is `Skeleton.derivationMeasure`; "accepted" is
  `TreeAutomaton.IsAcceptedBy`; the conditional law is Mathlib's `ProbabilityTheory.cond`.
* The draw law is the one of `LabeledCopy.drawLaw`: it exists under the two existentials (the
  live part formed, i.e. the root derives within the productions of positive weight, and proper
  named rows) that `conditional_drawLaw_theory` supplies. Nothing is
  installed; the conditional table names the law the rooted labelled copy draws from.

## Scope

`drawLaw_startLaw_conditionalTable` needs `P` proper, positive and subcritical,
`g > 0` and a positive normaliser; `conditional_drawLaw_theory` takes the pricing output of an
admissible grammar and an automaton not refused at the start (the conditional law is undefined
otherwise). The door share vector of the table's named law on the live part is not computed here,
and the rooted labelled copy is not identified with any other skeleton carrying the same law.

## Tags

tree automaton, draw law, conditional law, rooted labelled copy, acceptance
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

open ReplicatingDuplication ReplicatingAnnotation LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

open Classical in
/-- **The draw law of an automaton's conditional table at a positive factor.** For `P` proper,
strictly positive and subcritical, and a factor `g > 0` whose normaliser
`N = Σ_{q accepting} β(s, q)·g(q)` is positive: the live part of the conditional table completed
by the start law at `g` is formed (the root derives within the productions of positive weight),
its named law is proper, its draw law is a probability law,
and it gives `τ` the mass `g(q)·P(τ)/N` when `τ` evaluates to the accepting state `q`, and `0`
when `τ` is not accepted. -/
theorem drawLaw_startLaw_conditionalTable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hpos : G.IsPositiveLaw P) (s : V)
    {g : Q → ℝ} (hg : ∀ q, 0 < g q)
    (hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * g q) :
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr)),
      IsProbabilityMeasure (drawLaw G (fun _ => Q) s
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr hQ) ∧
      ∀ τ : G.Derivation s, drawLaw G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P g) (𝒜.conditionalTable P)) hr hQ {τ} =
        ∑ q ∈ 𝒜.accepting, if 𝒜.evalState τ = some q then
          ENNReal.ofReal (g q * τ.prob P / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * g q')
        else 0 := by
  have hπ : ∀ q, 0 < 𝒜.startLaw s P g q → q ∈ 𝒜.accepting ∧ 0 < 𝒜.evalProb P s q :=
    fun _ h => 𝒜.evalProb_pos_of_startLaw_pos s h
  obtain ⟨hr, hQ, hprob, hmass⟩ := drawLaw_rootTable G (fun _ => Q) s (𝒜.startLaw s P g)
    (𝒜.startLaw_nonneg s fun q => (hg q).le) (𝒜.sum_startLaw s g hN.ne')
    (𝒜.conditionalTable_nonneg hP)
    (fun a ha => 𝒜.treeTotal_conditionalTable hP hsub (hπ _ ha).2)
    (fun a ha => 𝒜.sizeTotal_conditionalTable_ne_top hP hsub (hπ _ ha).2)
  refine ⟨hr, hQ, hprob, fun τ => ?_⟩
  rw [hmass τ]
  have hoff : ∀ q ∈ (Finset.univ : Finset Q), q ∉ 𝒜.accepting →
      ENNReal.ofReal (𝒜.startLaw s P g q) *
        ∑' u : (replicateGraph G fun _ => Q).Derivation ⟨s, q⟩,
          (if (eraseValues u : G.Derivation s) = τ then
            ENNReal.ofReal (u.prob (𝒜.conditionalTable P)) else 0) = 0 := by
    intro q _ hq
    rw [𝒜.startLaw_apply, if_neg hq, ENNReal.ofReal_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hoff]
  refine Finset.sum_congr rfl fun q hq => ?_
  rcases (𝒜.zero_le_evalProb _ s q).lt_or_eq with hβ | hβ
  · rw [𝒜.tsum_fiber_conditionalTable hP hsub hβ τ]
    split_ifs
    · rw [← ENNReal.ofReal_mul (𝒜.startLaw_nonneg s (fun q => (hg q).le) q)]
      congr 1
      rw [𝒜.startLaw_apply, if_pos hq]
      field_simp
    · rw [mul_zero]
  · have hz : 𝒜.startLaw s P g q = 0 := by
      rw [𝒜.startLaw_apply, if_pos hq, ← hβ, zero_mul, zero_div]
    rw [hz, ENNReal.ofReal_zero, zero_mul, if_neg]
    intro hτ
    have h1 := 𝒜.prob_le_evalProb hP hsub hτ
    rw [← hβ] at h1
    exact absurd h1 (not_le.2 (RootConditioning.prob_pos hpos τ))

/-- **The conditional law given acceptance is a draw law.** Let `G` be admissible with start `s`,
`P = G.chart γ m` its pricing output at a share vector `m`, and `𝒜` an automaton not refused at
`s`. The draw law of the conditional table of `𝒜` at `P`, completed at the root by the start law
`β(s, q)/Σ_{q' accepting} β(s, q')` on the accepting states, is the law of `P` conditioned on
acceptance; and the tree total of the transition-masked table at `⟨R, q⟩` is `β(R, q)`. -/
theorem conditional_drawLaw_theory (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
              (𝒜.conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr)),
      drawLaw G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) fun _ => 1)
            (𝒜.conditionalTable (G.chart γ m))) hr hQ =
        ProbabilityTheory.cond (G.derivationMeasure (G.chart γ m) hP s)
          {τ | 𝒜.IsAcceptedBy τ} ∧
      ∀ (R : V) (q : Q),
        NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Q)
            (𝒜.maskedTable (G.chart γ m)) ⟨R, q⟩ =
          ENNReal.ofReal (𝒜.evalProb (G.chart γ m) R q) := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  have hN0 := 𝒜.sum_evalProb_accepting_pos hP hsub hrefuse hpos
  have hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q * (fun _ => (1 : ℝ)) q := by
    simpa using hN0
  obtain ⟨hr, hQ, -, hmass⟩ := 𝒜.drawLaw_startLaw_conditionalTable hP hsub hpos s
    (fun _ => one_pos) hN
  refine ⟨hP, hr, hQ, Measure.ext_of_singleton fun τ => ?_,
    fun R q => 𝒜.treeTotal_maskedTable hP hsub R q⟩
  rw [hmass τ, ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
    𝒜.derivationMeasure_isAcceptedBy hP s]
  have hβ : ∀ q, G.derivationMeasure (G.chart γ m) hP s {τ | 𝒜.evalState τ = some q} =
      ENNReal.ofReal (𝒜.evalProb (G.chart γ m) s q) := fun q => by
    rw [𝒜.evalProb_eq_derivationMeasure hP hsub, ENNReal.ofReal_toReal
      (derivationMeasure_ne_top hP s _)]
  simp_rw [hβ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => 𝒜.zero_le_evalProb _ s q]
  by_cases hacc : 𝒜.IsAcceptedBy τ
  · obtain ⟨q₀, hq₀, hτ⟩ := hacc
    have hint : {σ : G.Derivation s | 𝒜.IsAcceptedBy σ} ∩ {τ} = {τ} :=
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ⟨q₀, hq₀, hτ⟩)
    rw [Finset.sum_eq_single_of_mem q₀ hq₀ fun q _ hq => if_neg fun h =>
        hq (Option.some_injective _ (h.symm.trans hτ)), if_pos hτ,
      hint,
      RootConditioning.derivationMeasure_singleton G hP hsub, one_mul,
      ENNReal.ofReal_div_of_pos hN0, div_eq_mul_inv, mul_comm]
  · rw [Finset.sum_eq_zero fun q hq => if_neg fun h => hacc ⟨q, hq, h⟩]
    have he : {τ | 𝒜.IsAcceptedBy τ} ∩ {τ} = (∅ : Set (G.Derivation s)) := by
      ext σ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro h rfl
      exact hacc h
    rw [he, measure_empty, mul_zero]

/-- **The named law of the transition-masked table is the conditional table**: for `P` proper
and subcritical, normalising the masked table by its tree totals (the evaluation
probabilities) gives the automaton's conditional table. -/
theorem namedRows_maskedTable {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    :
    (PricedGrammars.ReplicatingDuplication.replicateGraph G fun _ ↦ Q).namedRows
      (𝒜.maskedTable P) = 𝒜.conditionalTable P := by
  have key : ∀ (R : V) (q : Q) (p : G.Production R) (c : ValueTuple G (fun _ => Q) p),
      (replicateGraph G fun _ => Q).namedRows (𝒜.maskedTable P) ⟨R, q⟩
          (⟨p, c⟩ : (replicateGraph G fun _ => Q).Production ⟨R, q⟩) =
        𝒜.conditionalTable P ⟨R, q⟩ ⟨p, c⟩ := by
    intro R q p c
    refine (NamedLaw.namedRows_apply_treeTotal _ (𝒜.maskedTable_nonneg hP.1) _ _).trans ?_
    simp_rw [𝒜.treeTotal_maskedTable hP hsub]
    rw [prod_pow_mult_eq_prod_occ q c fun y => ENNReal.ofReal (𝒜.evalProb P y.1 y.2),
      ENNReal.toReal_ofReal (𝒜.zero_le_evalProb _ R q),
      ← ENNReal.ofReal_prod_of_nonneg fun o _ => 𝒜.zero_le_evalProb _ _ _,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun o _ => 𝒜.zero_le_evalProb _ _ _)]
    simp only [maskedTable, conditionalTable]
    split_ifs <;> simp
  funext x e
  exact key x.1 x.2 e.1 e.2

end TreeAutomaton

end Skeleton

end PricedGrammars
