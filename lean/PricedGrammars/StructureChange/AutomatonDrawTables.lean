/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.ConstrainedStartRow
public import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The weight tables of a tree automaton on the replicating duplication

Let `𝒜` be a deterministic bottom-up tree automaton over a grammar `G` with states `Q`, and `P` a
proper subcritical law of `G` with evaluation probabilities `β(R, q) = P_𝒜(R, q)`. On the
replicating duplication of `G` by the states (the copy `⟨R, q⟩` of every rule, the production
`⟨p, c⟩` for every production `p` and state tuple `c` on its child occurrences) three objects are
read off `P` and `𝒜`:

* the **transition-masked table**: `P(p|R)` at `⟨p, c⟩` of `⟨R, q⟩` when the automaton steps to `q`
  from `c`, and `0` otherwise;
* the **conditional table**: `P(p|R)·Π_i β(S_i, c_i) / β(R, q)` at the same productions, `0`
  otherwise;
* the **start law at a factor** `g`: `β(s, q)·g(q) / Σ_{q' accepting} β(s, q')·g(q')` at the
  accepting states, `0` elsewhere.

The derivations of the duplication forgetting to a derivation `τ` of `G` carry, under the masked
table, the total weight `P(τ)` when `τ` evaluates to the state of the root copy and `0` otherwise;
under the conditional table that total is divided by `β` of the root copy. Summing, the tree total
of the masked table at `⟨R, q⟩` is `β(R, q)`, and that of the conditional table is `1` wherever
`β(R, q) > 0`.

## Main definitions

* `Skeleton.TreeAutomaton.maskedTable` — the transition-masked table.
* `Skeleton.TreeAutomaton.conditionalTable` — the conditional table.
* `Skeleton.TreeAutomaton.startLaw` — the start law at a factor.

## Main results

* `Skeleton.TreeAutomaton.fiberMass_maskedTable` — on a grammar, the fibre mass
  of `τ` at `q` under the masked table is `P(τ)` if `τ` evaluates to `q`, else `0`.
* `Skeleton.TreeAutomaton.fiberMass_conditionalTable_mul` — for `P` proper and subcritical
  on a grammar, the fibre mass under the conditional table times `β(R, q)` is the
  fibre mass under the masked table.
* `Skeleton.TreeAutomaton.treeTotal_maskedTable` — the tree total of the masked table at
  `⟨R, q⟩` is `β(R, q)` (same hypotheses).
* `Skeleton.TreeAutomaton.tsum_fiber_conditionalTable`,
  `Skeleton.TreeAutomaton.treeTotal_conditionalTable`,
  `Skeleton.TreeAutomaton.sizeTotal_conditionalTable_ne_top` — for `P` proper and subcritical, at a
  copy with `β(R, q) > 0`: the fibre of `τ` has mass `P(τ)/β(R, q)` when `τ` evaluates to `q` (else
  `0`), the tree total is `1`, and the size-weighted total is finite.
* `Skeleton.TreeAutomaton.evalProb_pos_of_conditionalTable_pos` — a production of positive
  conditional weight references only copies of positive evaluation probability.
* `Skeleton.TreeAutomaton.startLaw_nonneg`, `Skeleton.TreeAutomaton.sum_startLaw`,
  `Skeleton.TreeAutomaton.evalProb_pos_of_startLaw_pos`,
  `Skeleton.TreeAutomaton.startLaw_div_evalProb` — the start law at a nonnegative factor is
  nonnegative, sums to one when its normaliser does not vanish, charges only accepting states of
  positive evaluation probability, and there divided by `β(s, q)` is `g(q)` over the normaliser.
* `Skeleton.TreeAutomaton.startLaw_congr_accepting` — the start law reads the factor only on
  the accepting states: two factors that agree there give the same start law (no hypothesis).
* `Skeleton.TreeAutomaton.conditionalTable_pos_iff`,
  `Skeleton.TreeAutomaton.startLaw_pos_iff` — for `P` proper,
  strictly positive and subcritical (and, for the start law, the automaton not refused at `s` and
  `g > 0`): the conditional table is positive exactly on the productions whose transition matches
  and whose child copies derive within the transitions on the replicating duplication; the start
  law is positive exactly on the accepting states whose start copy derives within them.
* `Skeleton.TreeAutomaton.mem_keptProductiveMask_productStart_none_iff`,
  `Skeleton.TreeAutomaton.mem_keptProductiveMask_productStart_some_iff` — the productions of the
  product skeleton with a fresh start kept productive along the kept family of the constraint,
  read on the replicating duplication and its transitions (no hypothesis).

## Modeling decisions

* The tables are production functions of
  `ReplicatingDuplication.replicateGraph G (fun _ => Q)`; their tree totals and size-weighted
  totals are `NamedLaw.treeTotal` and `NamedLaw.sizeTotal`, in `[0, ∞]`.
* Divisions by a vanishing `β` follow the field convention `x / 0 = 0`: the conditional table is
  `0` at a copy of zero evaluation probability, and so are the rows that reference one. This is
  why the conditional table, not the masked table, is the one whose tree total is `1` at every
  copy reached through positive weights.
* The start law is a function on all states, `0` off the accepting ones, read off
  `TreeAutomaton.rootStateStartRow`.
* Fibre masses are `ReplicatingAnnotation.fiberMass`, the total weight of the derivations of the
  duplication forgetting (`ReplicatingAnnotation.eraseValues`) to a given derivation of `G`;
  sums over the duplication are turned into sums of fibre masses by
  `ReplicatingAnnotation.tsum_eraseValues_mul` and `ReplicatingAnnotation.nodeCount_eraseValues`
  (`PricedGrammars.StructureChange.ReplicatingLaw`), and a derivation's probability is
  bounded by its evaluation probability through `Skeleton.TreeAutomaton.prob_le_evalProb`
  (`PricedGrammars.StructureChange.TreeAutomatonEvaluation`).

## Scope

The identities are stated, from the
conditional table on, under `P` proper and subcritical (so that `β` is the probability of
evaluating to a state). The results on the conditional table at a single copy need
`β(R, q) > 0`; at a copy of zero evaluation probability its tree total is not computed here.
Nothing here is a statement about a draw law; the tables are inputs to one.

## Tags

tree automaton, replicating duplication, evaluation probability, fibre mass, tree total
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace ReplicatingAnnotation

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Φ : V → Type}
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

end ReplicatingAnnotation

namespace Skeleton

namespace TreeAutomaton

open ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The transition-masked table** of an automaton at a law `P`: on the copy `⟨R, q⟩` of the
replicating duplication by the states, the production `⟨p, c⟩` gets `P(p|R)` when
`δ_𝒜(p, c) = q` and `0` otherwise. -/
noncomputable def maskedTable (P : G.ProdFun) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun :=
  fun (x : Σ _ : V, Q) (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) =>
    if 𝒜.step x.1 e.1 e.2 = x.2 then P x.1 e.1 else 0

/-- **The conditional table** of an automaton at a law `P`: on the copy `⟨R, q⟩`, the production
`⟨p, c⟩` gets `P(p|R)·Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)` when `δ_𝒜(p, c) = q` and `0` otherwise, `P_𝒜`
the evaluation probabilities. At a copy with `P_𝒜(R, q) = 0` every value is `0` (division by zero).
-/
noncomputable def conditionalTable (P : G.ProdFun) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q).ProdFun :=
  fun (x : Σ _ : V, Q) (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) =>
    if 𝒜.step x.1 e.1 e.2 = x.2 then
      P x.1 e.1 * (∏ y : (Σ S : V, Fin (G.mult x.1 e.1 S)), 𝒜.evalProb P y.1 (e.2 y)) /
        𝒜.evalProb P x.1 x.2
    else 0

omit [Nonempty Q] in
/-- **The start law of an automaton at a factor** `g`:
`q ↦ P_𝒜(s, q)·g(q) / Σ_{q' accepting} P_𝒜(s, q')·g(q')` on the accepting states, `0` elsewhere.
When the normaliser vanishes every value is `0` (division by zero). -/
noncomputable def startLaw (s : V) (P : G.ProdFun) (g : Q → ℝ) (q : Q) : ℝ :=
  if q ∈ 𝒜.accepting then 𝒜.rootStateStartRow s P g q else 0

variable {P : G.ProdFun}

/-- The masked table is nonnegative under a nonnegative law. -/
theorem maskedTable_nonneg (hP0 : ∀ R p, 0 ≤ P R p) (x : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) :
    0 ≤ 𝒜.maskedTable P x e := by
  unfold maskedTable
  split_ifs
  exacts [hP0 _ _, le_rfl]

omit [Nonempty Q] in
/-- Unfolding the start law at a factor. -/
theorem startLaw_apply (s : V) (g : Q → ℝ) (q : Q) :
    𝒜.startLaw s P g q = if q ∈ 𝒜.accepting then
      𝒜.evalProb P s q * g q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * g q' else 0 := by
  unfold startLaw
  split_ifs <;> rfl

omit [Nonempty Q] in
/-- **The start law reads the factor only on the accepting states.** Two factors that agree on
the accepting states of `𝒜` give the same start law. -/
theorem startLaw_congr_accepting (s : V) {w w' : Q → ℝ} (h : ∀ q ∈ 𝒜.accepting, w q = w' q) :
    𝒜.startLaw s P w = 𝒜.startLaw s P w' := by
  funext q
  rw [𝒜.startLaw_apply, 𝒜.startLaw_apply,
    Finset.sum_congr rfl fun q' hq' => by rw [h q' hq']]
  split_ifs with hq
  · rw [h q hq]
  · rfl

omit [Nonempty Q] in
/-- **The start law sums to one** when its normaliser does not vanish. -/
theorem sum_startLaw (s : V) (g : Q → ℝ) (hN : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * g q ≠ 0) :
    ∑ q, 𝒜.startLaw s P g q = 1 := by
  simp_rw [𝒜.startLaw_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, div_self hN]

omit [Nonempty Q] in
/-- At an accepting state of positive evaluation probability, the start law divided by
`β(s, q)` is the factor over the normaliser. -/
theorem startLaw_div_evalProb (s : V) (g : Q → ℝ) {q : Q} (hq : q ∈ 𝒜.accepting)
    (hβ : 𝒜.evalProb P s q ≠ 0) :
    𝒜.startLaw s P g q / 𝒜.evalProb P s q =
      g q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' * g q' := by
  rw [𝒜.startLaw_apply, if_pos hq]
  field_simp

/-- **The fibre mass under the masked table**: on a grammar, the derivations of the
duplication from `⟨R, q⟩` forgetting to `τ` weigh `P(τ)` in total when `τ` evaluates to `q`, and
`0` otherwise. -/
theorem fiberMass_maskedTable {R : V} (τ : G.Derivation R) (q : Q) :
    fiberMass (𝒜.maskedTable P) τ q = if 𝒜.evalState τ = some q then τ.prob P else 0 := by
  induction τ generalizing q with
  | @node R p ch ih =>
    rw [fiberMass.eq_1]
    simp_rw [ih]
    by_cases hall : ∀ o : Σ S, Fin (G.mult R p S), (𝒜.evalState (ch o.1 o.2)).isSome
    · set c₀ : ValueTuple G (fun _ => Q) p := fun o => (𝒜.evalState (ch o.1 o.2)).get (hall o)
        with hc₀
      have hc : ∀ o : Σ S, Fin (G.mult R p S), 𝒜.evalState (ch o.1 o.2) = some (c₀ o) :=
        fun o => (Option.some_get (hall o)).symm
      have hev : 𝒜.evalState (Derivation.node p ch) = some (𝒜.step R p c₀) := by
        rw [evalState, dif_pos hall]
      rw [Finset.sum_eq_single c₀, hev]
      · simp only [hc, if_true, Derivation.prob_node, maskedTable, Option.some.injEq]
        split_ifs <;> simp
      · intro c _ hne
        obtain ⟨o, ho⟩ : ∃ o, c o ≠ c₀ o := by
          by_contra h
          push Not at h
          exact hne (funext h)
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) ?_)
        rw [hc o, if_neg fun h => ho (Option.some_injective _ h).symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    · push Not at hall
      obtain ⟨o, ho⟩ := hall
      have hnone : 𝒜.evalState (ch o.1 o.2) = none := Option.not_isSome_iff_eq_none.1 ho
      have hev : 𝒜.evalState (Derivation.node p ch) = none := by
        rw [evalState, dif_neg]
        exact fun h => ho (h o)
      rw [hev, if_neg (by simp)]
      refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ o) ?_
      rw [hnone, if_neg (by simp)]

variable (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

omit hsub in
/-- The conditional table is nonnegative. Here `P` is proper. -/
theorem conditionalTable_nonneg (x : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) :
    0 ≤ 𝒜.conditionalTable P x e := by
  unfold conditionalTable
  split_ifs
  · exact div_nonneg (mul_nonneg (hP.1 _ _) (Finset.prod_nonneg fun y _ =>
      𝒜.zero_le_evalProb _ _ _)) (𝒜.zero_le_evalProb _ _ _)
  · exact le_rfl

/-- **The conditional table telescopes**: its fibre mass at `⟨R, q⟩` times `β(R, q)` is the fibre
mass of the masked table. Here `P` is proper and subcritical. -/
theorem fiberMass_conditionalTable_mul {R : V} (τ : G.Derivation R) (q : Q) :
    fiberMass (𝒜.conditionalTable P) τ q * 𝒜.evalProb P R q =
      fiberMass (𝒜.maskedTable P) τ q := by
  by_cases hβ : 𝒜.evalProb P R q = 0
  · rw [hβ, mul_zero, 𝒜.fiberMass_maskedTable]
    split_ifs with hτ
    · exact le_antisymm ((𝒜.prob_le_evalProb hP hsub hτ).trans hβ.le)
        (Derivation.prob_nonneg hP.1 τ) |>.symm
    · rfl
  induction τ generalizing q with
  | @node R p ch ih =>
    rw [fiberMass.eq_1, fiberMass.eq_1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hs : 𝒜.step R p c = q
    · have hC : 𝒜.conditionalTable P ⟨R, q⟩ ⟨p, c⟩ =
          P R p * (∏ y : (Σ S : V, Fin (G.mult R p S)), 𝒜.evalProb P y.1 (c y)) /
            𝒜.evalProb P R q := if_pos hs
      have hM : 𝒜.maskedTable P ⟨R, q⟩ ⟨p, c⟩ = P R p := if_pos hs
      rw [hC, hM]
      have hch : ∀ o : Σ S, Fin (G.mult R p S),
          fiberMass (𝒜.maskedTable P) (ch o.1 o.2) (c o) =
            fiberMass (𝒜.conditionalTable P) (ch o.1 o.2) (c o) * 𝒜.evalProb P o.1 (c o) := by
        intro o
        by_cases ho : 𝒜.evalProb P o.1 (c o) = 0
        · rw [ho, mul_zero, 𝒜.fiberMass_maskedTable]
          split_ifs with hτ
          · exact le_antisymm ((𝒜.prob_le_evalProb hP hsub hτ).trans ho.le)
              (Derivation.prob_nonneg hP.1 _)
          · rfl
        · exact (ih o.1 o.2 (c o) ho).symm
      rw [Finset.prod_congr rfl fun o _ => hch o, Finset.prod_mul_distrib]
      field_simp
    · have hC : 𝒜.conditionalTable P ⟨R, q⟩ ⟨p, c⟩ = 0 := if_neg hs
      have hM : 𝒜.maskedTable P ⟨R, q⟩ ⟨p, c⟩ = 0 := if_neg hs
      rw [hC, hM, zero_mul, zero_mul, zero_mul]

omit hP hsub in
/-- A production of positive conditional weight references only copies of positive evaluation
probability. -/
theorem evalProb_pos_of_conditionalTable_pos {x : Σ _ : V, Q}
    {e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x}
    (h : 0 < 𝒜.conditionalTable P x e) {y : Σ _ : V, Q}
    (hy : (ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e y ≠ 0) :
    0 < 𝒜.evalProb P y.1 y.2 := by
  obtain ⟨R, q⟩ := x
  obtain ⟨p, c⟩ := e
  obtain ⟨S, k⟩ := y
  unfold conditionalTable at h
  split_ifs at h with hs
  · rw [replicateGraph_mult] at hy
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hy
    rw [Finset.mem_filter] at hi
    have hprod : ∏ y : (Σ S : V, Fin (G.mult R p S)), 𝒜.evalProb P y.1 (c y) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_div] at h
      exact lt_irrefl _ h
    have h1 := Finset.prod_ne_zero_iff.1 hprod ⟨S, i⟩ (Finset.mem_univ _)
    rw [hi.2] at h1
    exact lt_of_le_of_ne (𝒜.zero_le_evalProb _ _ _) (Ne.symm h1)
  · exact absurd h (lt_irrefl 0)

omit [Nonempty Q] hP hsub in
/-- The start law at a nonnegative factor is nonnegative. -/
theorem startLaw_nonneg (s : V) {g : Q → ℝ} (hg : ∀ q, 0 ≤ g q) (q : Q) :
    0 ≤ 𝒜.startLaw s P g q := by
  rw [𝒜.startLaw_apply]
  split_ifs
  · exact div_nonneg (mul_nonneg (𝒜.zero_le_evalProb _ _ _) (hg q))
      (Finset.sum_nonneg fun q' _ => mul_nonneg (𝒜.zero_le_evalProb _ _ _) (hg q'))
  · exact le_rfl

omit [Nonempty Q] hP hsub in
/-- The start law charges only accepting states of positive evaluation probability. -/
theorem evalProb_pos_of_startLaw_pos (s : V) {g : Q → ℝ} {q : Q}
    (h : 0 < 𝒜.startLaw s P g q) : q ∈ 𝒜.accepting ∧ 0 < 𝒜.evalProb P s q := by
  rw [𝒜.startLaw_apply] at h
  split_ifs at h with hq
  · refine ⟨hq, lt_of_le_of_ne (𝒜.zero_le_evalProb _ _ _) fun h0 => ?_⟩
    rw [← h0, zero_mul, zero_div] at h
    exact lt_irrefl _ h
  · exact absurd h (lt_irrefl 0)

/-- At a copy `⟨R, q⟩` of positive evaluation probability `β(R, q)` the conditional table's fibre
mass is the masked one divided by `β(R, q)`. Here `P` is proper and subcritical. -/
theorem fiberMass_conditionalTable {R : V} {q : Q}
    (hq : 0 < 𝒜.evalProb P R q) (τ : G.Derivation R) :
    fiberMass (𝒜.conditionalTable P) τ q =
      fiberMass (𝒜.maskedTable P) τ q / 𝒜.evalProb P R q :=
  eq_div_of_mul_eq hq.ne' (𝒜.fiberMass_conditionalTable_mul hP hsub τ q)

/-- **The masked table's fibre masses sum to the evaluation probability** at a proper subcritical
law `P`: `Σ_τ fiberMass(τ, q) = P_𝒜(R, q)` over the derivations of `G` from `R`. -/
theorem tsum_ofReal_fiberMass_maskedTable (R : V) (q : Q) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (fiberMass (𝒜.maskedTable P) τ q) =
      ENNReal.ofReal (𝒜.evalProb P R q) := by
  classical
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub, ENNReal.ofReal_toReal
    (derivationMeasure_ne_top hP R _), SizeEquipartition.derivationMeasure_eq_tsum hP hsub]
  refine tsum_congr fun τ => ?_
  rw [𝒜.fiberMass_maskedTable]
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- **The tree total of the masked table at `⟨R, q⟩` is the evaluation probability** `β(R, q)`. Here
`P` is proper and subcritical. -/
theorem treeTotal_maskedTable (R : V) (q : Q) :
    NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Q)
        (𝒜.maskedTable P) ⟨R, q⟩ = ENNReal.ofReal (𝒜.evalProb P R q) := by
  have hM := 𝒜.maskedTable_nonneg hP.1
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hM]
  have h := tsum_eraseValues_mul hM (R := R) q fun _ => 1
  simp only [one_mul] at h
  rw [h, 𝒜.tsum_ofReal_fiberMass_maskedTable hP hsub]

open Classical in
/-- **The fibre of a derivation under the conditional table**: at a copy `⟨R, q⟩` with
`β(R, q) > 0`, the derivations of the duplication forgetting to `τ` weigh `P(τ)/β(R, q)` in total
when `τ` evaluates to `q`, and `0` otherwise. Here `P` is proper and subcritical. -/
theorem tsum_fiber_conditionalTable {R : V} {q : Q}
    (hq : 0 < 𝒜.evalProb P R q) (τ : G.Derivation R) :
    ∑' u : (ReplicatingDuplication.replicateGraph G fun _ => Q).Derivation ⟨R, q⟩,
        (if (eraseValues u : G.Derivation R) = τ then
          ENNReal.ofReal (u.prob (𝒜.conditionalTable P)) else 0) =
      if 𝒜.evalState τ = some q then ENNReal.ofReal (τ.prob P / 𝒜.evalProb P R q) else 0 := by
  rw [tsum_fiber_eq_fiberMass (𝒜.conditionalTable_nonneg hP) τ q,
    𝒜.fiberMass_conditionalTable hP hsub hq, 𝒜.fiberMass_maskedTable]
  split_ifs <;> simp

/-- **The tree total of the conditional table is one** at a copy of positive evaluation probability,
for `P` proper and subcritical. -/
theorem treeTotal_conditionalTable {R : V} {q : Q}
    (hq : 0 < 𝒜.evalProb P R q) :
    NamedLaw.treeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Q)
        (𝒜.conditionalTable P) ⟨R, q⟩ = 1 := by
  have hC := 𝒜.conditionalTable_nonneg hP
  rw [NamedLaw.treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hC]
  have h := tsum_eraseValues_mul hC (R := R) q fun _ => 1
  simp only [one_mul] at h
  rw [h]
  have hfib : ∀ τ : G.Derivation R,
      ENNReal.ofReal (fiberMass (𝒜.conditionalTable P) τ q) =
        ENNReal.ofReal (fiberMass (𝒜.maskedTable P) τ q) *
          ENNReal.ofReal (𝒜.evalProb P R q)⁻¹ := fun τ => by
    rw [𝒜.fiberMass_conditionalTable hP hsub hq, div_eq_mul_inv,
      ENNReal.ofReal_mul (fiberMass_nonneg (𝒜.maskedTable_nonneg hP.1) τ q)]
  simp_rw [hfib]
  rw [ENNReal.tsum_mul_right, 𝒜.tsum_ofReal_fiberMass_maskedTable hP hsub,
    ← ENNReal.ofReal_mul hq.le, mul_inv_cancel₀ hq.ne', ENNReal.ofReal_one]

/-- **The size-weighted total of the conditional table is finite** at a copy of positive evaluation
probability. Here `P` is proper and subcritical. -/
theorem sizeTotal_conditionalTable_ne_top {R : V} {q : Q}
    (hq : 0 < 𝒜.evalProb P R q) :
    NamedLaw.sizeTotal (G := ReplicatingDuplication.replicateGraph G fun _ => Q)
        (𝒜.conditionalTable P) ⟨R, q⟩ ≠ ⊤ := by
  have hC := 𝒜.conditionalTable_nonneg hP
  rw [NamedLaw.sizeTotal]
  simp_rw [← nodeCount_eraseValues]
  rw [tsum_eraseValues_mul hC q fun τ => (DerivationLaw.nodeCount τ : ℝ≥0∞)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (tsum_nodeCount_mul_ofReal_prob_ne_top hP hsub R) ENNReal.ofReal_ne_top
    (b := ENNReal.ofReal (𝒜.evalProb P R q)⁻¹)) ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ)]
  refine mul_le_mul_right ?_ _
  refine ENNReal.ofReal_le_ofReal ?_
  rw [𝒜.fiberMass_conditionalTable hP hsub hq, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ hq.le
  rw [𝒜.fiberMass_maskedTable]
  split_ifs
  exacts [le_rfl, Derivation.prob_nonneg hP.1 τ]

end TreeAutomaton

/-! ### The supports of the conditional table and the start law -/

namespace TreeAutomaton

open ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

section Automaton

variable {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)

/-- **A fresh start production of the product skeleton is kept productive along the constraint**
exactly when its state `q` is accepting and its start copy `⟨s, q⟩` derives within the
transitions. The fresh start has one production per state; the constraint keeps the accepting
ones. -/
theorem mem_keptProductiveMask_productStart_none_iff (s : V)
    (q : (productStart G Q s).Production none) :
    q ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) none ↔
      q ∈ 𝒜.accepting ∧
        (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask ⟨s, q⟩ := by
  rw [mem_keptProductiveMask, ← 𝒜.isMaskProductive_productStart_some_iff s]
  refine and_congr Iff.rfl ⟨fun h => h _ ?_, fun h S hS => ?_⟩
  · change (if _ = _ then 1 else 0) ≠ 0
    exact (if_pos rfl).trans_ne one_ne_zero
  · change (if _ = _ then 1 else 0) ≠ 0 at hS
    split_ifs at hS with hSi
    · exact hSi ▸ h
    · exact absurd rfl hS

/-- **A replicated production of the product skeleton is kept productive along the constraint**
exactly when it is a transition into its copy and every child copy it carries derives within the
transitions. -/
theorem mem_keptProductiveMask_productStart_some_iff (s : V) (x : Σ _ : V, Q)
    (e : (productStart G Q s).Production (some x)) :
    e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) (some x) ↔
      e ∈ 𝒜.transitionMask x ∧ ∀ o : Σ S, Fin (G.mult x.1 e.1 S),
        (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask ⟨o.1, e.2 o⟩ := by
  rw [mem_keptProductiveMask]
  refine and_congr Iff.rfl ⟨fun h o => ?_, fun h S hS => ?_⟩
  · refine (𝒜.isMaskProductive_productStart_some_iff s).1 (h _ ?_)
    exact (replicateGraph_mult_ne_zero_iff x e _).2 ⟨o, rfl⟩
  · cases S with
    | none => exact absurd rfl hS
    | some y =>
      obtain ⟨o, rfl⟩ := (replicateGraph_mult_ne_zero_iff x e y).1 hS
      exact (𝒜.isMaskProductive_productStart_some_iff s).2 (h o)

section Law

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
  (hpos : G.IsPositiveLaw P)

include hP hsub hpos in
/-- **The support of the conditional table**: for `P` proper, strictly
positive and subcritical, the production `⟨p, c⟩` of the copy `⟨R, q⟩` has positive conditional
weight exactly when its transition gives `q` and every child copy `⟨S_i, c_i⟩` derives within the
transitions on the replicating duplication. -/
theorem conditionalTable_pos_iff (x : Σ _ : V, Q)
    (e : (replicateGraph G fun _ => Q).Production x) :
    0 < 𝒜.conditionalTable P x e ↔
      𝒜.step x.1 e.1 e.2 = x.2 ∧ ∀ o : Σ S, Fin (G.mult x.1 e.1 S),
        (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask ⟨o.1, e.2 o⟩ := by
  constructor
  · intro h
    have hs : 𝒜.step x.1 e.1 e.2 = x.2 := by
      by_contra hs
      unfold conditionalTable at h
      rw [if_neg hs] at h
      exact lt_irrefl _ h
    refine ⟨hs, fun o => ?_⟩
    by_contra hg
    have h0 := 𝒜.evalProb_eq_zero_of_not_isMaskProductive hP hsub hg
    unfold conditionalTable at h
    rw [if_pos hs, Finset.prod_eq_zero (Finset.mem_univ o) h0, mul_zero, zero_div] at h
    exact lt_irrefl _ h
  · rintro ⟨hs, hg⟩
    have hx : (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask x := by
      refine .step e (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩) fun y hy => ?_
      obtain ⟨o, rfl⟩ := (replicateGraph_mult_ne_zero_iff x e y).1 hy
      exact hg o
    unfold conditionalTable
    rw [if_pos hs]
    exact div_pos (mul_pos (hpos _ _) (Finset.prod_pos fun o _ =>
      𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos (hg o)))
      (𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos hx)

variable {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s) {g : Q → ℝ} (hg : ∀ q, 0 < g q)

include hP hsub hpos hrefuse hg in
/-- **The support of the start law**: for `P` proper, strictly positive and subcritical, the
automaton not refused at `s` and a factor `g > 0`, the start law charges `q` exactly when `q` is
accepting and the start copy `⟨s, q⟩` derives within the transitions on the replicating duplication.
-/
theorem startLaw_pos_iff (q : Q) :
    0 < 𝒜.startLaw s P g q ↔ q ∈ 𝒜.accepting ∧
      (replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask ⟨s, q⟩ := by
  constructor
  · intro h
    obtain ⟨hq, he⟩ := 𝒜.evalProb_pos_of_startLaw_pos s h
    refine ⟨hq, ?_⟩
    by_contra hg'
    rw [𝒜.evalProb_eq_zero_of_not_isMaskProductive hP hsub hg'] at he
    exact lt_irrefl _ he
  · rintro ⟨hq, hgen⟩
    rw [𝒜.startLaw_apply, if_pos hq]
    exact div_pos (mul_pos (𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos hgen) (hg q))
      (𝒜.sum_evalProb_mul_accepting_pos hP hsub hpos hrefuse fun q _ => hg q)

end Law

end Automaton

end TreeAutomaton

end Skeleton

end PricedGrammars
