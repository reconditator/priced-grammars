/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.SigmaStart
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.CorpusPricing
import PricedGrammars.Countable.DerivationConstructors

/-!
# Shares fitted from derivations that begin at different rules

Finitely many derivations that begin at different rules form a corpus once a start rule is put over
those rules. At every positive charge, the shares fitted from it, with one derivation at least,
price a law that finishes from the start and from every rule a derivation visits, and the row at the
start rule is the relative weight of the derivations that begin at each rule.

## Main definitions

* `CountableSkeleton.startEmbed` — a derivation of a skeleton, read on the skeleton with a start
  rule.
* `CountableSkeleton.startNode` — a derivation put under the start rule.
* `CountableSkeleton.startCorpus` — weighted derivations from the targets of a start rule, as a
  corpus.

## Main results

* `CountableSkeleton.startCorpus_prices` — at a positive charge and at least one derivation, the law
  priced by the fitted shares: that it finishes, its row at the start, its rows at the visited rules
  and its expected charge.

## Modeling decisions

* The start rule is the added start of the skeleton, with one production for every target; its
  productions carry charges of their own.
* The weights are positive numbers.

## Scope

Any countable skeleton and any countable nonempty family of targets, at any positive charge. Nothing
is said at the rules no derivation visits.

## Tags

countable skeleton, corpus, start rule, plug-in shares, relative frequency
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u w

variable {V : Type u} {G : CountableSkeleton.{u, w} V}

variable {ι : Type w} [Countable ι] [Nonempty ι] (target : ι → V)

/-- **A derivation of a skeleton as a derivation of the skeleton with a start rule.** -/
def startEmbed : ∀ {R : V}, G.Derivation R → (G.addStart target).Derivation (some R)
  | R, .node p ch => .node (G := G.addStart target) (R := some R) p fun S => match S with
        | none => fun i => (i.cast (addStart_mult_some_none target R p)).elim0
        | some S => fun i => startEmbed (ch S (i.cast (addStart_mult_some_some target R p S)))

open scoped Classical in
/-- **The derivation from the start rule** that takes the production `i` and goes on with a
derivation of the rule it aims at. -/
def startNode (i : ι) (τ : G.Derivation (target i)) : (G.addStart target).Derivation none :=
  .node (G := G.addStart target) (R := none) i fun S j =>
    if h : some (target i) = S then h ▸ startEmbed target τ
    else (j.cast ((addStart_mult_none target i S).trans (if_neg h))).elim0

theorem statisticSum_startEmbed (f : ∀ x, (G.addStart target).Production x → ℝ≥0∞) {R : V}
    (τ : G.Derivation R) :
    (startEmbed target τ).statisticSum f = τ.statisticSum fun R p => f (some R) p := by
  induction τ with
  | node p ch ih =>
    rename_i R
    rw [startEmbed, Derivation.statisticSum, Derivation.statisticSum,
      Derivation.nodeSum_node_eq_tsum, Derivation.nodeSum_node_eq_tsum]
    congr 1
    rw [ENNReal.tsum_option]
    have h0 : ∀ g : Fin ((G.addStart target).mult (some R) p none) → ℝ≥0∞, ∑ i, g i = 0 :=
      fun g => Finset.sum_eq_zero fun i _ =>
        (i.cast (addStart_mult_some_none target R p)).elim0
    refine (congrArg₂ (· + ·) (h0 _) (tsum_congr fun S => ?_)).trans (zero_add _)
    refine Eq.trans ?_ (Equiv.sum_comp (finCongr (addStart_mult_some_some target R p S)) _)
    exact Finset.sum_congr rfl fun i _ => ih S _

theorem statisticSum_startNode (f : ∀ x, (G.addStart target).Production x → ℝ≥0∞) (i : ι)
    (τ : G.Derivation (target i)) :
    (startNode target i τ).statisticSum f =
      f none i + τ.statisticSum fun R p => f (some R) p := by
  classical
  rw [startNode, Derivation.statisticSum, Derivation.nodeSum_node_eq_tsum]
  congr 1
  rw [tsum_eq_single (some (target i)) fun S hS => Finset.sum_eq_zero fun j _ =>
    (j.cast ((addStart_mult_none target i S).trans (if_neg (Ne.symm hS)))).elim0]
  have h1 : (G.addStart target).mult none i (some (target i)) = 1 :=
    (addStart_mult_none target i _).trans (if_pos rfl)
  rw [← statisticSum_startEmbed target f τ]
  set N := (startEmbed target τ).statisticSum f with hN
  refine (Finset.sum_congr rfl fun j _ => ?_ : _ = ∑ _ : Fin _, N).trans
    ((Finset.sum_const _).trans ?_)
  · rw [dif_pos rfl]
    rfl
  · rw [Finset.card_univ, Fintype.card_fin, h1, one_smul]

/-- **The corpus of finitely many derivations with positive weights**, each read from the start
rule: the `i`-th takes the production at the start that aims at its rule. -/
def startCorpus {n : ℕ} (runs : Fin n → Σ i, G.Derivation (target i)) (w : Fin n → ℝ≥0)
    (hw : ∀ i, 0 < w i) : (G.addStart target).Corpus none where
  size := n
  tree i := startNode target (runs i).1 (runs i).2
  weight := w
  weight_pos := hw

section StartCorpus

variable {target} {n : ℕ} {runs : Fin n → Σ i, G.Derivation (target i)} {w : Fin n → ℝ≥0}
  {hw : ∀ i, 0 < w i}

open scoped Classical in
theorem startCorpus_count_none (j : ι) :
    (startCorpus target runs w hw).count none j =
      ∑ i, if (runs i).1 = j then (w i : ℝ≥0∞) else 0 := by
  rw [Corpus.count_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg ((w i : ℝ≥0∞) * ·) (statisticSum_startNode target _ _ _)).trans ?_
  have h1 : ∀ (R : V) (p : G.Production R),
      (⟨some R, p⟩ : Σ x, (G.addStart target).Production x) ≠ ⟨none, j⟩ := fun R p h =>
    Option.some_ne_none R (congrArg Sigma.fst h)
  simp only [h1, if_false, Derivation.statisticSum_zero, add_zero]
  by_cases h : (runs i).1 = j
  · rw [if_pos h, if_pos (by rw [h]), mul_one]
  · rw [if_neg h, if_neg fun h2 => h (eq_of_heq (Sigma.mk.inj h2).2), mul_zero]

theorem startCorpus_count_some (R : V) (p : G.Production R) :
    (startCorpus target runs w hw).count (some R) p =
      ∑ i, (w i : ℝ≥0∞) * (runs i).2.useCount p := by
  classical
  rw [Corpus.count_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg ((w i : ℝ≥0∞) * ·) ?_
  refine (statisticSum_startNode target _ _ _).trans ?_
  rw [if_neg fun h => Option.some_ne_none R (congrArg Sigma.fst h).symm, zero_add]
  refine congrArg (runs i).2.statisticSum (funext fun S => funext fun q => ?_)
  by_cases h : (⟨S, q⟩ : Σ T, G.Production T) = ⟨R, p⟩
  · cases h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg fun h2 => h ?_]
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h2
    cases Option.some.inj h3
    exact congrArg _ (eq_of_heq h4)

theorem startCorpus_ruleCount_none :
    (startCorpus target runs w hw).ruleCount none = ∑ i, (w i : ℝ≥0∞) := by
  classical
  rw [Corpus.ruleCount_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (congrArg ((w i : ℝ≥0∞) * ·) (statisticSum_startNode target _ _ _)).trans ?_
  simp only [reduceCtorEq, if_false, if_true, Derivation.statisticSum_zero, add_zero, mul_one]

theorem startCorpus_ruleCount_some (R : V) :
    (startCorpus target runs w hw).ruleCount (some R) =
      ∑ i, (w i : ℝ≥0∞) * (runs i).2.visitCount R := by
  classical
  rw [Corpus.ruleCount_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg ((w i : ℝ≥0∞) * ·) ?_
  refine (statisticSum_startNode target _ _ _).trans ?_
  simp only [reduceCtorEq, if_false, zero_add, Option.some.injEq]
  rfl

open scoped Classical in
/-- **Shares fitted from finitely many derivations price a law that finishes.** Add a start rule to
a countable skeleton, and fit shares from finitely many derivations, one at least, with positive
weights, each from a rule the start aims at. At every positive charge, and whatever the base shares
at the rules no derivation visits, the priced law finishes from the start and from every visited
rule; at the start it takes the production `j` with the relative weight of the derivations that
begin by it; at a visited rule it has the relative frequencies of the productions; and its expected
charge from the start is the weighted mean charge of the derivations, the charge of the production
at the start included. -/
theorem startCorpus_prices (hn : n ≠ 0) {γ : ∀ x, (G.addStart target).Production x → ℝ≥0}
    (hγ : (G.addStart target).IsPositiveCharge γ)
    (m0 : ∀ x, (G.addStart target).Production x → ℝ≥0∞) :
    let P := (G.addStart target).chart γ ((startCorpus target runs w hw).plugInEstimate γ m0)
    (G.addStart target).extinctionVector P none = 1 ∧
      (∀ R, (∃ i, (runs i).2.visitCount R ≠ 0) →
        (G.addStart target).extinctionVector P (some R) = 1) ∧
      (∀ j, P none j = (∑ i, if (runs i).1 = j then (w i : ℝ≥0∞) else 0) / ∑ i, (w i : ℝ≥0∞)) ∧
      (∀ R, (∃ i, (runs i).2.visitCount R ≠ 0) → ∀ p : G.Production R, P (some R) p =
        (∑ i, (w i : ℝ≥0∞) * (runs i).2.useCount p) / ∑ i, (w i : ℝ≥0∞) * (runs i).2.visitCount R) ∧
      (G.addStart target).expectedCharge γ P none =
        (∑ i, (w i : ℝ≥0∞) * (γ none (runs i).1 +
          (runs i).2.statisticSum fun R p => (γ (some R) p : ℝ≥0∞))) / ∑ i, (w i : ℝ≥0∞) := by
  intro P
  set c := startCorpus target runs w hw with hc
  have hw0 : ∑ i, (w i : ℝ≥0∞) ≠ 0 := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨i⟩ := this
    exact ne_of_gt (lt_of_lt_of_le (ENNReal.coe_pos.2 (hw i))
      (Finset.single_le_sum (f := fun i => (w i : ℝ≥0∞)) (fun _ _ => zero_le) (Finset.mem_univ i)))
  have h0 : c.ruleCount none ≠ 0 := by rw [startCorpus_ruleCount_none]; exact hw0
  have hv : ∀ R, (∃ i, (runs i).2.visitCount R ≠ 0) → c.ruleCount (some R) ≠ 0 := by
    rintro R ⟨i, hi⟩
    rw [startCorpus_ruleCount_some]
    exact fun h => mul_ne_zero (ENNReal.coe_pos.2 (hw i)).ne' hi
      ((Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i))
  obtain ⟨-, h2, h3⟩ := c.plugInEstimate_prices hγ m0
  refine ⟨(h3 none h0).1, fun R hR => (h3 _ (hv R hR)).1, fun j => ?_, fun R hR p => ?_, ?_⟩
  · refine (h2 none h0 j).trans ?_
    rw [countFreq_apply, startCorpus_count_none]
    exact congrArg _ startCorpus_ruleCount_none
  · refine (h2 _ (hv R hR) p).trans ?_
    rw [countFreq_apply, startCorpus_count_some]
    exact congrArg _ (startCorpus_ruleCount_some R)
  · refine (h3 none h0).2.trans ((c.countSystemSolution_start hw0 γ).trans ?_)
    refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => congrArg _ ?_) rfl
    exact statisticSum_startNode target (fun x p => (γ x p : ℝ≥0∞)) _ _

end StartCorpus

end CountableSkeleton

end PricedGrammars
