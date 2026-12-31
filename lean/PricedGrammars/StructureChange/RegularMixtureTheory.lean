/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DrawLawReadings
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.AutomatonDrawLaws
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyEntry
import PricedGrammars.StructureChange.LabeledCopyTotals
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The regular mixture is a draw law

Let `G` be a grammar with start `s`, `P` a proper, strictly positive and subcritical law on `G` and
`𝒜` a tree automaton not refused at `s`. The regular mixture of `P` by `𝒜` at a factor `w`
(`TreeAutomaton.regularMixture`) is the draw law of `𝒜`'s conditional table at `P` on the rooted
labelled copy, completed at the root by the start law at the factor `w`. This module shows that, for
`w > 0` on the accepting states (its other values are free), the regular mixture meets the entry
conditions of the labelled-copy door, is a probability law, has finite expected size, and gives a
derivation `τ` evaluating to the accepting state `q` the mass `w(q)·P(τ)/N` with
`N = Σ_{q' accepting} P_𝒜(s, q')·w(q')`, and a rejected derivation the mass `0`.

## Main results

* `TreeAutomaton.regularMixture_theory` — for `P` proper, strictly positive and
  subcritical, `𝒜` not refused at `s` and `w > 0` on the accepting states: the three entry
  conditions of the labelled-copy door, and the regular mixture exists, is a probability law with
  the masses above, and has finite expected node count.
* `TreeAutomaton.regularMixture_theory_chart` — the same at the pricing output `G.chart γ m` of
  an admissible grammar at a share vector.
* `TreeAutomaton.regularMixture_singleton_ne_zero` — at the pricing output, for `𝒜` not refused at
  `s` and `w > 0` on the accepting states: the regular mixture exists and charges every accepted
  derivation `τ` with `φ(τ)·P{τ} ≠ 0`, for every statistic `φ ≥ 0` vanishing off the accepted
  derivations.
* `TreeAutomaton.regularMixture_theory_of_nonneg` — for `P` proper, strictly positive and
  subcritical, `w ≥ 0` on the accepting states and `N > 0`: the start law sums to one and the
  regular mixture exists, is a probability law with the masses above, and has finite expected node
  count; `w` may vanish on some accepting states.
* `TreeAutomaton.regularMixture_eq_sum_smul_cond` — under the same hypotheses the regular mixture is
  the sum over the accepting states `q` of `π(q)` times `P` conditioned on evaluating to `q`, where
  `π` is the start law.
* `TreeAutomaton.startLaw_keepAccepting` — for `w ≥ 0` on the accepting states the start law reads
  only the accepting states where `w > 0`; `TreeAutomaton.not_isConstrainRefused_of_evalProb_pos` —
  for `P` proper and subcritical, an automaton with an accepting state of positive probability at
  `s` is not refused at `s`.

## Modeling decisions

* The factor `w` is read on the accepting states only; its values elsewhere are arbitrary
  reals, since the start law is `0` off the accepting states and its normaliser sums over the
  accepting states only (`TreeAutomaton.startLaw_congr_accepting`). The results are reached through
  a factor positive everywhere that agrees with `w` on the accepting states. A factor that vanishes
  on some of them is read on the automaton that accepts the others only
  (`TreeAutomaton.keepAccepting`): the start law and the conditional table are the same.
* The two arguments of the regular mixture (the live part formed — the root derives within the
  productions of positive weight — and a proper named law there) are existentials; the measure
  does not depend on which proofs are supplied.
* The entry conditions are stated in the form
  `TreeAutomaton.liveConditions_startLaw_conditionalTable` gives them: the copies the root
  reaches are those reached through productions of positive weight of the completed table
  (`CountFlow.UsedReaches` along its support), and the size-weighted total is that of the live
  part, which is formed.
* Masses are in `ℝ≥0∞`, `P(τ)` being `τ.prob P` carried by `ENNReal.ofReal`; the expected size is
  the lower integral of the node count, finite meaning `≠ ⊤`.

## Scope

The entry conditions of the labelled-copy door are stated in `regularMixture_theory`, for `w`
positive on every accepting state; at a factor that vanishes on some accepting state
`regularMixture_theory_of_nonneg` gives the draw law, its masses and its finite expected size, and
does not restate those conditions. `P` is assumed strictly positive, which holds at the pricing
output of a productive grammar at a positive charge and a share vector
(`Skeleton.chart_pos_of_isShareVector`). The door share vector of the regular mixture is not stated
here. `regularMixture_singleton_ne_zero` is one-sided: the regular mixture charges the accepted
derivations the pricing output charges; that it charges nothing else is read off the mass formula,
not stated as a separate result.

## Tags

regular mixture, draw law, tree automaton, labelled-copy door
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

open ReplicatingDuplication LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q]

variable [Nonempty Q]

/-- **The regular mixture is a draw law.** Let `P` be proper, strictly positive and subcritical, `𝒜`
a tree automaton not refused at the start `s`, and the factor `w > 0` on the accepting states. The
start law at `w` sums to one, every copy the root reaches through productions of positive weight of
the completed table has a nonzero tree total, and the live part is formed with a finite
size-weighted total of its live table; the regular mixture is formed and is a probability law giving
`τ` the mass `w(q)·P(τ)/N` when `τ` evaluates to the accepting state `q` (`N` the normaliser) and
`0` when `τ` is rejected; and its expected node count is finite. -/
theorem regularMixture_theory (𝒜 : G.TreeAutomaton Q) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hpos : G.IsPositiveLaw P) {s : V}
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) {w : Q → ℝ} (hw : ∀ q ∈ 𝒜.accepting, 0 < w q) :
    (∑ q, 𝒜.startLaw s P w q = 1 ∧
      (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
          (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) T) none x →
        NamedLaw.treeTotal
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) x ≠ 0) ∧
      ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none,
        NamedLaw.sizeTotal
          (liveTable G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr)
          (liveStart G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr) ≠ ⊤) ∧
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr)),
      IsProbabilityMeasure (𝒜.regularMixture w P s hr hQ) ∧
      (∀ τ : G.Derivation s, 𝒜.regularMixture w P s hr hQ {τ} =
        ∑ q ∈ 𝒜.accepting, if 𝒜.evalState τ = some q then
          ENNReal.ofReal (w q * τ.prob P / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * w q')
        else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂𝒜.regularMixture w P s hr hQ ≠ ⊤ := by
  obtain ⟨w', hw', hagree⟩ : ∃ w' : Q → ℝ, (∀ q, 0 < w' q) ∧ ∀ q ∈ 𝒜.accepting, w q = w' q :=
    ⟨fun q => if q ∈ 𝒜.accepting then w q else 1,
      fun q => by dsimp only; split_ifs with h; exacts [hw q h, one_pos],
      fun q hq => (if_pos hq).symm⟩
  have hL := 𝒜.startLaw_congr_accepting (P := P) s hagree
  have hN := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse fun q _ => hw' q
  have hNeq : ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * w' q' =
      ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * w q' :=
    Finset.sum_congr rfl fun q hq => by rw [hagree q hq]
  obtain ⟨h1, hlive, hsize⟩ := 𝒜.liveConditions_startLaw_conditionalTable hP hsub s hw' hN
  obtain ⟨hr, hQ, hprob, hmass⟩ := 𝒜.drawLaw_startLaw_conditionalTable hP hsub hpos s hw' hN
  have hω := isWeightTableOn_rootTable G (fun _ => Q) s _
    (𝒜.conditionalTable_nonneg hP) (𝒜.startLaw_nonneg (P := P) s fun q => (hw' q).le)
  have hsize' : NamedLaw.sizeTotal
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P)) none ≠ ⊤ := by
    obtain ⟨hr0, hs0⟩ := hsize
    rwa [sizeTotal_liveTable_liveStart G (fun _ => Q) s _ hω.nonneg hr0] at hs0
  obtain ⟨_, _, -, -, -, hfin, -⟩ :=
    drawLaw_theory G (fun _ => Q) s _ _ hω (hlive none CountFlow.UsedReaches.refl) hsize'
  unfold regularMixture
  rw [hL]
  refine ⟨⟨h1, hlive, hsize⟩, hr, hQ, hprob, fun τ => ?_, hfin⟩
  rw [hmass τ, hNeq]
  exact Finset.sum_congr rfl fun q hq => by rw [hagree q hq]

/-- **The regular mixture at the pricing output is a draw law.** Let `G` be admissible with start
`s`, `P = G.chart γ m` its pricing output at the charge `γ` and a share vector `m`, `𝒜` a tree
automaton not refused at `s`, and the factor `w > 0` on the accepting states. The conclusions of
`regularMixture_theory` hold at `P`: the labelled-copy door's entry conditions, and the regular
mixture is a probability law with the mass `w(q)·P(τ)/N` on a derivation `τ` evaluating to the
accepting state `q` (`N` the normaliser) and `0` on the rejected ones, of finite expected node
count. -/
theorem regularMixture_theory_chart (G : Skeleton V) (s : V) (𝒜 : G.TreeAutomaton Q)
    (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) (w : Q → ℝ) (hw : ∀ q ∈ 𝒜.accepting, 0 < w q) :
    (∑ q, 𝒜.startLaw s (G.chart γ m) w q = 1 ∧
      (∀ x, CountFlow.UsedReaches (rootedCopy G (fun _ => Q) s)
          (fun T e => e ∈ (rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) T) none x →
        NamedLaw.treeTotal
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) x ≠ 0) ∧
      ∃ hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m)))) none,
        NamedLaw.sizeTotal
          (liveTable G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) hr)
          (liveStart G (fun _ => Q) s
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m))) hr) ≠ ⊤) ∧
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr)),
      IsProbabilityMeasure (𝒜.regularMixture w (G.chart γ m) s hr hQ) ∧
      (∀ τ : G.Derivation s, 𝒜.regularMixture w (G.chart γ m) s hr hQ {τ} =
        ∑ q ∈ 𝒜.accepting, if 𝒜.evalState τ = some q then
          ENNReal.ofReal (w q * τ.prob (G.chart γ m) /
            ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q' * w q')
        else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂𝒜.regularMixture w (G.chart γ m) s hr hQ ≠ ⊤ := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact 𝒜.regularMixture_theory hP hsub hpos hrefuse hw

/-- **The regular mixture charges the accepted derivations the pricing output charges.** Let `G` be
admissible with start `s`, `P = G.chart γ m` its pricing output at the charge `γ` and a share vector
`m`, `𝒜` a tree automaton not refused at `s` and the factor `w > 0` on the accepting states. The
regular mixture exists and, for every statistic `φ ≥ 0` vanishing off the accepted derivations,
charges every `τ` with `φ(τ)·P{τ} ≠ 0`. -/
theorem regularMixture_singleton_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (hrefuse : ¬ 𝒜.IsConstrainRefused s) (w : Q → ℝ)
    (hw : ∀ q ∈ 𝒜.accepting, 0 < w q) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
              (𝒜.conditionalTable (G.chart γ m)))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s (G.chart γ m) w)
            (𝒜.conditionalTable (G.chart γ m))) hr)),
      ∀ φ : G.Derivation s → ℝ≥0∞, (∀ τ, φ τ ≠ 0 → 𝒜.IsAcceptedBy τ) →
        ∀ τ, φ τ * G.derivationMeasure (G.chart γ m) hP s {τ} ≠ 0 →
          𝒜.regularMixture w (G.chart γ m) s hr hQ {τ} ≠ 0 := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨-, hr, hQ, -, hmass, -⟩ := regularMixture_theory_chart G s 𝒜 γ m hadm hm hrefuse w hw
  refine ⟨hP, hr, hQ, fun φ hφ τ h => ?_⟩
  obtain ⟨q, hq, hev⟩ := hφ τ (left_ne_zero_of_mul h)
  have hN := 𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse hw
  rw [hmass τ]
  intro hzero
  have hterm := (Finset.sum_eq_zero_iff.1 hzero) q hq
  rw [if_pos hev] at hterm
  exact (ENNReal.ofReal_pos.2
    (div_pos (mul_pos (hw q hq) (RootConditioning.prob_pos hpos τ)) hN)).ne' hterm

/-! ### A factor that may vanish, and the mixture formula -/

omit [Nonempty Q] in
open Classical in
/-- **The start law reads the accepting states of positive factor**: for a factor `w ≥ 0` on the
accepting states, the start law at `w` is that of the automaton accepting only the accepting states
where `w > 0`. -/
theorem startLaw_keepAccepting (𝒜 : G.TreeAutomaton Q) (P : G.ProdFun) (s : V) {w : Q → ℝ}
    (hw : ∀ q ∈ 𝒜.accepting, 0 ≤ w q) :
    (𝒜.keepAccepting (Finset.univ.filter fun q => 0 < w q)).startLaw s P w =
      𝒜.startLaw s P w := by
  have h0 : ∀ q ∈ 𝒜.accepting, q ∉ 𝒜.accepting ∩ Finset.univ.filter (fun q => 0 < w q) →
      w q = 0 := fun q hq hn =>
    ((hw q hq).eq_or_lt.resolve_right fun h =>
      hn (Finset.mem_inter.2 ⟨hq, Finset.mem_filter.2 ⟨Finset.mem_univ q, h⟩⟩)).symm
  have hN : ∑ q ∈ 𝒜.accepting ∩ Finset.univ.filter (fun q => 0 < w q), 𝒜.evalProb P s q * w q =
      ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * w q :=
    Finset.sum_subset Finset.inter_subset_left fun q hq hn => by rw [h0 q hq hn, mul_zero]
  funext q
  rw [startLaw_apply, startLaw_apply, evalProb_keepAccepting, keepAccepting_accepting, hN]
  by_cases hq : q ∈ 𝒜.accepting
  · rw [if_pos hq]
    split_ifs with hn
    · rfl
    · rw [h0 q hq hn, mul_zero, zero_div]
  · rw [if_neg hq, if_neg fun h => hq (Finset.mem_inter.1 h).1]

/-- **An accepting state of positive probability is evaluated by a derivation**: at a proper
subcritical law, an automaton with an accepting state `q` whose evaluation probability `P_𝒜(s, q)`
at the start `s` is positive is not refused at `s`. -/
theorem not_isConstrainRefused_of_evalProb_pos (𝒜 : G.TreeAutomaton Q)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) {s : V} {q : Q}
    (hq : q ∈ 𝒜.accepting) (h : 0 < 𝒜.evalProb P s q) : ¬ 𝒜.IsConstrainRefused s := by
  rw [isConstrainRefused_iff, not_not]
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub] at h
  have hne : G.derivationMeasure P hP s {τ | 𝒜.evalState τ = some q} ≠ 0 := fun h0 => by
    rw [h0, ENNReal.toReal_zero] at h
    exact lt_irrefl _ h
  obtain ⟨τ, hτ⟩ := nonempty_of_measure_ne_zero hne
  exact ⟨τ, q, hq, hτ⟩

/-- **The regular mixture is a draw law at a factor that may vanish.** Let `P` be proper, strictly
positive and subcritical and the factor `w ≥ 0` on the accepting states of a tree automaton `𝒜`,
with `N = Σ_{q accepting} P_𝒜(s, q)·w(q) > 0`, `P_𝒜(s, q)` the evaluation probabilities of `P` at
the start `s`. The start law at `w` sums to one; the live part is formed and its named law is
proper; the regular mixture is a probability law giving `τ` the mass `w(q)·P(τ)/N` when `τ`
evaluates to the accepting state `q` and `0` when `τ` is rejected; and its expected node count is
finite. -/
theorem regularMixture_theory_of_nonneg (𝒜 : G.TreeAutomaton Q) {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (hpos : G.IsPositiveLaw P) {s : V}
    {w : Q → ℝ} (hw : ∀ q ∈ 𝒜.accepting, 0 ≤ w q)
    (hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * w q) :
    ∑ q, 𝒜.startLaw s P w q = 1 ∧
    ∃ (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
          ((rootedCopy G (fun _ => Q) s).supportMask
            (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none)
      (hQ : (livePart G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr)),
      IsProbabilityMeasure (𝒜.regularMixture w P s hr hQ) ∧
      (∀ τ : G.Derivation s, 𝒜.regularMixture w P s hr hQ {τ} =
        ∑ q ∈ 𝒜.accepting, if 𝒜.evalState τ = some q then
          ENNReal.ofReal (w q * τ.prob P / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * w q')
        else 0) ∧
      ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂𝒜.regularMixture w P s hr hQ ≠ ⊤ := by
  classical
  set F : Finset Q := Finset.univ.filter fun q => 0 < w q with hF
  have hmem : ∀ {q}, q ∈ (𝒜.keepAccepting F).accepting ↔ q ∈ 𝒜.accepting ∧ 0 < w q := fun {q} => by
    rw [keepAccepting_accepting, Finset.mem_inter, hF, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, Finset.mem_univ q, h.2⟩⟩
  have h0 : ∀ q ∈ 𝒜.accepting, q ∉ (𝒜.keepAccepting F).accepting → w q = 0 := fun q hq hn =>
    ((hw q hq).eq_or_lt.resolve_right fun h => hn (hmem.2 ⟨hq, h⟩)).symm
  have hNeq : ∑ q ∈ (𝒜.keepAccepting F).accepting, 𝒜.evalProb P s q * w q =
      ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * w q :=
    Finset.sum_subset Finset.inter_subset_left fun q hq hn => by rw [h0 q hq hn, mul_zero]
  obtain ⟨q₀, hq₀, hpos₀⟩ : ∃ q ∈ 𝒜.accepting, 0 < 𝒜.evalProb P s q * w q := by
    by_contra h
    push Not at h
    exact absurd hN (not_lt.2 (Finset.sum_nonpos h))
  have hw₀ : 0 < w q₀ := lt_of_le_of_ne (hw q₀ hq₀) fun h => by
    rw [← h, mul_zero] at hpos₀; exact lt_irrefl _ hpos₀
  have hrefuse := (𝒜.keepAccepting F).not_isConstrainRefused_of_evalProb_pos hP hsub
    (hmem.2 ⟨hq₀, hw₀⟩) ((mul_pos_iff_of_pos_right hw₀).1 hpos₀)
  obtain ⟨-, hr, hQ, hprob, hmass, hfin⟩ := (𝒜.keepAccepting F).regularMixture_theory hP hsub hpos
    hrefuse (w := w) fun q hq => (hmem.1 hq).2
  have hL : (𝒜.keepAccepting F).startLaw s P w = 𝒜.startLaw s P w :=
    𝒜.startLaw_keepAccepting P s hw
  have hT : (𝒜.keepAccepting F).conditionalTable P = 𝒜.conditionalTable P := rfl
  refine ⟨𝒜.sum_startLaw s w hN.ne', ?_⟩
  unfold regularMixture at hprob hmass hfin ⊢
  revert hr hQ
  rw [hL, hT]
  intro hr hQ hprob hmass hfin
  refine ⟨hr, hQ, hprob, fun τ => ?_, hfin⟩
  rw [hmass τ, evalProb_keepAccepting, hNeq]
  simp only [evalState_keepAccepting]
  refine Finset.sum_subset Finset.inter_subset_left fun q hq hn => ?_
  rw [h0 q hq hn, zero_mul, zero_div, ENNReal.ofReal_zero, ite_self]

/-- **The regular mixture is the mixture of the laws given each accepting state.** Let `P` be
proper, strictly positive and subcritical and the factor `w ≥ 0` on the accepting states of a tree
automaton `𝒜`, with `Σ_{q accepting} P_𝒜(s, q)·w(q) > 0`, `P_𝒜(s, q)` the evaluation probabilities
of `P` at the start `s`. The regular mixture is the sum, over the accepting states `q` with the
weights `π(q)` of the start law, of the law `P` on the derivations from `s` conditioned on
evaluating to `q`. -/
theorem regularMixture_eq_sum_smul_cond (𝒜 : G.TreeAutomaton Q) {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (hpos : G.IsPositiveLaw P) {s : V}
    {w : Q → ℝ} (hw : ∀ q ∈ 𝒜.accepting, 0 ≤ w q)
    (hN : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * w q)
    (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none)
    (hQ : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr)) :
    𝒜.regularMixture w P s hr hQ =
      ∑ q ∈ 𝒜.accepting, ENNReal.ofReal (𝒜.startLaw s P w q) •
        ProbabilityTheory.cond (G.derivationMeasure P hP s) {τ | 𝒜.evalState τ = some q} := by
  obtain ⟨-, _, _, -, hmass, -⟩ := 𝒜.regularMixture_theory_of_nonneg hP hsub hpos hw hN
  refine Measure.ext_of_singleton fun τ => ?_
  rw [hmass τ, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Measure.smul_apply, smul_eq_mul, ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
  split_ifs with hτ
  · have hint : {σ : G.Derivation s | 𝒜.evalState σ = some q} ∩ {τ} = {τ} :=
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hτ)
    have hβ : 0 < 𝒜.evalProb P s q :=
      (RootConditioning.prob_pos hpos τ).trans_le (𝒜.prob_le_evalProb hP hsub hτ)
    have hE : G.derivationMeasure P hP s {τ | 𝒜.evalState τ = some q} =
        ENNReal.ofReal (𝒜.evalProb P s q) := by
      rw [𝒜.evalProb_eq_derivationMeasure hP hsub, ENNReal.ofReal_toReal
        (derivationMeasure_ne_top hP s _)]
    rw [hint, hE, RootConditioning.derivationMeasure_singleton G hP hsub,
      ← ENNReal.ofReal_inv_of_pos hβ, ← ENNReal.ofReal_mul (inv_nonneg.2 hβ.le),
      ← ENNReal.ofReal_mul' (mul_nonneg (inv_nonneg.2 hβ.le) (RootConditioning.prob_pos hpos τ).le),
      𝒜.startLaw_apply, if_pos hq]
    congr 1
    field_simp
  · have hint : {σ : G.Derivation s | 𝒜.evalState σ = some q} ∩ {τ} = ∅ :=
      Set.inter_singleton_eq_empty.2 hτ
    rw [hint, measure_empty, mul_zero, mul_zero]

end TreeAutomaton

end Skeleton

end PricedGrammars
