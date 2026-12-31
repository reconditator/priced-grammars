/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The conditional law given acceptance, read on the constrained grammar

Let `P` be a proper, strictly positive, subcritical law of a grammar `G`, and `𝒜` a tree
automaton whose constraint is not refused. The conditional rows given acceptance,
`Q_𝒜((p, c) | (R, q)) = P(p|R)·Π_i β(S_i, c_i) / β(R, q)` with start row `∝ β(s, q)`, read on the
preconditioned constrained grammar, form a proper, strictly positive, subcritical law. Hence, at
every positive charge, it is the pricing output of exactly one share vector, the chart's read-off
of it.
The conditional law names a target; the chart's read-off of it, the conditional share vector, is
reported, and may be installed as a chart-defined share operation; never an estimate.

## Main results

* `TreeAutomaton.isProperLaw_conditionalRows`, `isPositiveLaw_conditionalRows`,
  `isSubcriticalLaw_conditionalRows` — the chart's three entry conditions of the conditional rows on
  the preconditioned constrained grammar.
* `TreeAutomaton.conditional_law_theory` — at the pricing of an admissible grammar at a share
  vector, with the constraint not refused: the evaluation probabilities as probabilities and least
  fixed point, the conditional law of a derivation, the chart's entry conditions, and the unique
  share vector realising the conditional rows at every positive charge.
* `TreeAutomaton.ofReal_evalProb_eq_treeTotal` — at a proper law `P`, at a copy of the
  constrained grammar `G_𝒜`, `ofReal (β(R, q))` is the tree total on `G_𝒜` of the table carrying
  `P(p|R)` to every replicated production `(p, c)`.
* `TreeAutomaton.evalProb_eq_zero_of_not_isMaskProductive_productStart` — at every production
  function `P`, `β(R, q) = 0` at a copy that does not derive within the transitions.
* Supporting facts at a proper law, with no subcriticality:
  `TreeAutomaton.iterate_evalOp_zero_nonneg`, `TreeAutomaton.sum_iterate_evalOp_le_one` (the
  iterates of the evaluation operator are nonnegative and sum to at most one over the states),
  `TreeAutomaton.iterate_evalOp_eq_zero_of_not_isMaskProductive`,
  `TreeAutomaton.prod_pow_productStart_mult`,
  `TreeAutomaton.iterate_evalOp_succ_eq_sum_constrainedGrammar` and
  `TreeAutomaton.iterate_treeStep_constrainedGrammar_eq` (the iterates of the tree operator on
  `G_𝒜` follow those of the evaluation operator at the copies of `G_𝒜`).

## Modeling decisions

* **The preconditioned constrained grammar** is `𝒜.constrainedGrammar s hs`, the restriction of
  the product skeleton with a fresh start `productStart G Q s` along the transitions (the kept
  family `𝒜.constraintKept s`) at the fresh start `none`, formed under the proof
  `hs : ¬ 𝒜.IsConstrainRefused s` that the constraint is not refused.
* **Subcriticality by an explicit certificate.** The evaluation-restricted expected sizes `g` are
  the limit of the iterates of the size operator from zero, solve its linear recursion and are
  bounded by the expected size under `P`; `g / β` is a certificate `1 + M x ≤ x` for the conditional
  mean matrix.
* **Pricing coordinates.** The conditional share vector is the chart's read-off of the conditional
  rows, the chart being a bijection between share vectors and safe laws; it is reported, and
  installing it is a share operation, not a row edit.
* **Evaluation probabilities as a tree total.** `G_𝒜` is `𝒜.constrainedGrammar s hs`, the
  copies reached from the fresh start along transitions all of whose referenced copies derive
  within the transitions, with those transitions; a copy
  `(R, q)` of `G_𝒜` is its rule `⟨some ⟨R, q⟩, h⟩`. The carried table is
  `𝒜.constrainedProdFun s hs P f₀` through `ofReal`; the value `f₀` at the fresh start's productions
  is never read. The evaluation probabilities `𝒜.evalProb P` are the real supremum of the iterates
  of the evaluation operator from `0`, the tree total the supremum of the iterates of the tree
  operator from `0` (`TreeSystem.treeTotal_eq_iSup_iterate`); the two families agree at the copies
  of `G_𝒜` at every step, and the bound `Σ_q ≤ 1` on the iterates makes the real supremum the one
  read in `[0, ∞]`.

## Scope

Proper strictly positive subcritical laws, unrefused constraints, and
automata with a state (the product skeleton with a fresh start is formed over a nonempty state
type; an automaton with no state is outside). The
bijection of derivations behind the conditional law is not proved here.

The identification `ofReal (β(R, q)) = Z_w(R, q)`, with `Z_w` the tree total of the carried table,
is stated at the copies of `G_𝒜` (a formed constraint, `hs`); it needs a proper law (without the
bound on the iterates the real supremum is a junk value) but no subcriticality. The vanishing at
copies that do not derive within the transitions holds for every production function; those copies
are not rules of `G_𝒜`, nor is a deriving copy the fresh start does not reach, and no tree total is
stated there.

## Tags

tree automaton, conditional law, Doob transform, subcritical, chart, read-off, evaluation
probabilities, tree total
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

section Formed

variable [Nonempty Q]

/-- A sum over the transitions into a copy is a sum over the productions of the rule and the
state tuples the transition sends to the copy's state. -/
theorem sum_stateGraph_production (x : Σ _ : V, Q)
    (F : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x → ℝ) :
    ∑ e ∈ 𝒜.transitionMask x, F e =
      ∑ p : G.Production x.1, ∑ c ∈ Finset.univ.filter
        (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step x.1 p c = x.2),
          F ⟨p, c⟩ := by
  rw [transitionMask, Finset.sum_filter]
  change (∑ a : Σ p : G.Production x.1, ReplicatingDuplication.ValueTuple G (fun _ => Q) p,
    if 𝒜.step x.1 a.1 a.2 = x.2 then F a else 0) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_filter]

/-- In the product skeleton with a fresh start, a replicated production with state tuple `c` at a
copy references the copy `⟨S, c⟨S, i⟩⟩` of each child occurrence `⟨S, i⟩`. -/
theorem productStart_mult_ne_zero (s : V) {x : Σ _ : V, Q}
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x)
    (z : Σ S, Fin (G.mult x.1 e.1 S)) :
    (productStart G Q s).mult (some x) e (some ⟨z.1, e.2 z⟩) ≠ 0 := by
  obtain ⟨S, i⟩ := z
  change (Finset.univ.filter fun k : Fin (G.mult x.1 e.1 S) => e.2 ⟨S, k⟩ = e.2 ⟨S, i⟩).card ≠ 0
  exact Finset.card_ne_zero.2 ⟨i, by simp⟩

/-- In the product skeleton with a fresh start, a copy referenced by a replicated production is
the copy of a child occurrence. -/
theorem exists_of_productStart_mult_ne_zero (s : V) {x : Σ _ : V, Q}
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x)
    {y : Option (Σ _ : V, Q)} (hy : (productStart G Q s).mult (some x) e y ≠ 0) :
    ∃ z : Σ S, Fin (G.mult x.1 e.1 S), y = some ⟨z.1, e.2 z⟩ := by
  cases y with
  | none => exact absurd rfl hy
  | some y =>
    obtain ⟨S, v⟩ := y
    change (Finset.univ.filter fun k : Fin (G.mult x.1 e.1 S) => e.2 ⟨S, k⟩ = v).card ≠ 0 at hy
    obtain ⟨k, hk⟩ := Finset.card_ne_zero.1 hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨S, k⟩, by rw [hk]⟩

end Formed

/-- **The size operator of the evaluation-restricted expected size**: at rows `P`, a vector `β` and
a vector `h`,
`(R, q) ↦ β(R, q) + Σ_p P(p|R) Σ_{c : step R p c = q} Σ_i h(S_i, c_i)·Π_{j ≠ i} β(S_j, c_j)`. At the
evaluation probabilities `β` of `P`, its iterates from zero define the evaluation-restricted
expected sizes (`condSize`).
-/
noncomputable def sizeOp (P : G.ProdFun) (β h : V → Q → ℝ) : V → Q → ℝ :=
  fun R q => β R q + ∑ p : G.Production R, P R p *
    ∑ c ∈ Finset.univ.filter
        (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
      ∑ z : Σ S, Fin (G.mult R p S), h z.1 (c z) * ∏ z' ∈ Finset.univ.erase z, β z'.1 (c z')

/-- Unfolding the size operator. -/
theorem sizeOp_apply (P : G.ProdFun) (β h : V → Q → ℝ) (R : V) (q : Q) :
    𝒜.sizeOp P β h R q = β R q + ∑ p : G.Production R, P R p *
      ∑ c ∈ Finset.univ.filter
          (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
        ∑ z : Σ S, Fin (G.mult R p S), h z.1 (c z) * ∏ z' ∈ Finset.univ.erase z, β z'.1 (c z') :=
  rfl

/-- The size operator is continuous. -/
theorem continuous_sizeOp (P : G.ProdFun) (β : V → Q → ℝ) : Continuous (𝒜.sizeOp P β) := by
  unfold sizeOp
  fun_prop

/-- The size operator is monotone, at nonnegative rows and a nonnegative `β`. -/
theorem sizeOp_mono {P : G.ProdFun} {β : V → Q → ℝ} (hP0 : ∀ R p, 0 ≤ P R p)
    (hβ0 : ∀ R q, 0 ≤ β R q) {h h' : V → Q → ℝ} (hh : ∀ R q, h R q ≤ h' R q) (R : V) (q : Q) :
    𝒜.sizeOp P β h R q ≤ 𝒜.sizeOp P β h' R q := by
  unfold sizeOp
  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hP0 R p))
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun z _ => ?_
  exact mul_le_mul_of_nonneg_right (hh _ _) (Finset.prod_nonneg fun _ _ => hβ0 _ _)

omit [DecidableEq Q] in
/-- Summing a product over all state tuples: the tuple sum of `h(S_i, c_i)·Π_{j ≠ i} β(S_j, c_j)`
is `(Σ_v h(S_i, v))·Π_{j ≠ i} Σ_v β(S_j, v)`. -/
theorem sum_valueTuple_mul_prod_erase {R : V} (p : G.Production R) (h β : V → Q → ℝ)
    (z : Σ S, Fin (G.mult R p S)) :
    ∑ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p,
        h z.1 (c z) * ∏ z' ∈ Finset.univ.erase z, β z'.1 (c z') =
      (∑ v : Q, h z.1 v) * ∏ z' ∈ Finset.univ.erase z, ∑ v : Q, β z'.1 v := by
  classical
  have key : ∀ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p,
      h z.1 (c z) * ∏ z' ∈ Finset.univ.erase z, β z'.1 (c z') =
        ∏ z', (if z' = z then h z'.1 (c z') else β z'.1 (c z')) := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z), if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun z' hz' => (if_neg (Finset.ne_of_mem_erase hz')).symm
  rw [Finset.sum_congr rfl fun c _ => key c]
  rw [← Fintype.prod_sum (fun z' v => if z' = z then h z'.1 v else β z'.1 v)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
  simp only
  congr 1
  exact Finset.prod_congr rfl fun z' hz' => Finset.sum_congr rfl fun v _ =>
    if_neg (Finset.ne_of_mem_erase hz')

section RestrictedReferences

variable [Nonempty Q]

/-- A multiplicity-weighted sum over the copies referenced by a replicated production is the sum
over its child occurrences. -/
theorem sum_replicateGraph_mult_mul (x : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x) (F : (Σ _ : V, Q) → ℝ) :
    ∑ w, ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult x e w : ℝ) * F w =
      ∑ z : Σ S, Fin (G.mult x.1 e.1 S), F ⟨z.1, e.2 z⟩ := by
  classical
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  change ∑ v : Q, ((Finset.univ.filter fun i : Fin (G.mult x.1 e.1 S) => e.2 ⟨S, i⟩ = v).card : ℝ) *
    F ⟨S, v⟩ = _
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, one_mul]
  rw [← Finset.sum_fiberwise Finset.univ (fun i => e.2 ⟨S, i⟩) (fun i => F ⟨S, e.2 ⟨S, i⟩⟩)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The preconditioned constrained grammar: a multiplicity-weighted sum over its rules is the sum
over all rules of the product skeleton with a fresh start. Here the constraint of the tree automaton
`𝒜` is not refused at the start `s`. -/
theorem sum_constrainedGrammar_mult_mul (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs) (e : (𝒜.constrainedGrammar s hs).Production R)
    (F : Option (Σ _ : V, Q) → ℝ) :
    ∑ S, ((𝒜.constrainedGrammar s hs).mult R e S : ℝ) * F S.1 =
      ∑ y, ((productStart G Q s).mult R.1 e.1 y : ℝ) * F y := by
  have hk := 𝒜.isMaskProductive_of_not_isConstrainRefused hs
  change ∑ S : 𝒜.ConstrainedRule s hs, ((productStart G Q s).mult R.1 e.1 S.1 : ℝ) * F S.1 = _
  rw [Finset.sum_coe_sort ((productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk)
    (fun y => ((productStart G Q s).mult R.1 e.1 y : ℝ) * F y)]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hm : (productStart G Q s).mult R.1 e.1 y = 0
  · simp [hm]
  · exact absurd (((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s) hk).2
      (CountFlow.UsedReaches.step (((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s)
        hk).1 R.2) e.1 e.2 hm)) hy

/-- A sum over the productions of a rule of the preconditioned constrained grammar is the sum over
the rule's transitions (at the fresh start, the productions of the accepting states), for a summand
vanishing at the transitions the constrained grammar drops. Here the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem sum_constrainedGrammar_production (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs) (f : (productStart G Q s).Production R.1 → ℝ)
    (h0 : ∀ e ∈ 𝒜.constraintKept s R.1,
      e ∉ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) R.1 → f e = 0) :
    ∑ e : (𝒜.constrainedGrammar s hs).Production R, f e.1 =
      ∑ e ∈ 𝒜.constraintKept s R.1, f e := by
  change ∑ e : {e // e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) R.1},
    f e.1 = _
  rw [Finset.sum_coe_sort]
  exact Finset.sum_subset (fun e he => ((mem_keptProductiveMask _ _).1 he).1) h0

/-- A sum of a nonnegative summand over the productions of a rule of the preconditioned constrained
grammar is at most the sum over the rule's transitions (at the fresh start, the productions of the
accepting states). Here the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem sum_constrainedGrammar_production_le (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs) (f : (productStart G Q s).Production R.1 → ℝ)
    (h0 : ∀ e, 0 ≤ f e) :
    ∑ e : (𝒜.constrainedGrammar s hs).Production R, f e.1 ≤
      ∑ e ∈ 𝒜.constraintKept s R.1, f e := by
  change ∑ e : {e // e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) R.1},
    f e.1 ≤ _
  rw [Finset.sum_coe_sort]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ((mem_keptProductiveMask _ _).1 he).1)
    fun e _ _ => h0 e

end RestrictedReferences

/-- **The evaluation-restricted expected sizes** `g(R, q)`: the supremum of the iterates of the
size operator from zero, at the evaluation probabilities of `P`. JUNK VALUE: `0` at a coordinate
whose iterates are unbounded above. -/
noncomputable def condSize (P : G.ProdFun) : V → Q → ℝ :=
  fun R q => ⨆ k : ℕ, ((𝒜.sizeOp P (𝒜.evalProb P))^[k] 0) R q

/-- **The subcriticality certificate** of the conditional rows: with `g` the evaluation-restricted
expected sizes and `β` the evaluation probabilities, `g(R, q) / β(R, q)` at a copy, and
`1 + Σ_{q accepting} g(s, q) / β(s, q)` at the fresh start. JUNK VALUE: a quotient by `β(R, q) = 0`
enters as `0`. -/
noncomputable def sizeCertificate (s : V) (P : G.ProdFun) : Option (Σ _ : V, Q) → ℝ
  | none => 1 + ∑ q : {q : Q // q ∈ 𝒜.accepting}, 𝒜.condSize P s q.1 / 𝒜.evalProb P s q.1
  | some x => 𝒜.condSize P x.1 x.2 / 𝒜.evalProb P x.1 x.2

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

omit hsub in
/-- The size operator sends nonnegative vectors to nonnegative vectors. Here the operator is taken
at a proper law `P` and its evaluation probabilities. -/
theorem sizeOp_nonneg {h : V → Q → ℝ} (hh : ∀ R q, 0 ≤ h R q) (R : V) (q : Q) :
    0 ≤ 𝒜.sizeOp P (𝒜.evalProb P) h R q := by
  unfold sizeOp
  refine add_nonneg (𝒜.zero_le_evalProb _ R q) (Finset.sum_nonneg fun p _ =>
    mul_nonneg (hP.1 R p) (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hh _ _) (Finset.prod_nonneg fun _ _ => 𝒜.zero_le_evalProb _ _ _)))

omit hsub in
/-- The iterates of the size operator from zero are nonnegative. Here the operator is taken at a
proper law `P` and its evaluation probabilities. -/
theorem sizeIter_nonneg (k : ℕ) (R : V) (q : Q) :
    0 ≤ ((𝒜.sizeOp P (𝒜.evalProb P))^[k] 0) R q := by
  induction k generalizing R q with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact 𝒜.sizeOp_nonneg hP ih R q

omit hsub in
/-- The iterates of the size operator from zero are nondecreasing. Here the operator is taken at a
proper law `P` and its evaluation probabilities. -/
theorem sizeIter_le_succ (k : ℕ) (R : V) (q : Q) :
    ((𝒜.sizeOp P (𝒜.evalProb P))^[k] 0) R q ≤ ((𝒜.sizeOp P (𝒜.evalProb P))^[k + 1] 0) R q := by
  induction k generalizing R q with
  | zero => exact 𝒜.sizeIter_nonneg hP 1 R q
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
    exact 𝒜.sizeOp_mono hP.1 (𝒜.zero_le_evalProb _) ih R q

/-- **The iterates of the size operator are bounded by the expected size**: at any `E ≥ 0` with `1 +
M_P E ≤ E`, `Σ_q g_k(R, q) ≤ E(R)`. Here `P` is proper and subcritical. -/
theorem sum_sizeIter_le {E : V → ℝ} (hE0 : 0 ≤ E) (hE : ∀ R, 1 + (G.meanMatrix P).mulVec E R ≤ E R)
    (k : ℕ) (R : V) : ∑ q : Q, ((𝒜.sizeOp P (𝒜.evalProb P))^[k] 0) R q ≤ E R := by
  induction k generalizing R with
  | zero => simpa using hE0 R
  | succ k ih =>
    have hnn := 𝒜.sizeIter_nonneg hP k
    rw [Function.iterate_succ_apply']
    generalize (𝒜.sizeOp P (𝒜.evalProb P))^[k] 0 = h at ih hnn ⊢
    simp only [sizeOp_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine le_trans (add_le_add (𝒜.sum_evalProb_le_one hP hsub R) (le_refl _)) ?_
    refine le_trans ?_ (hE R)
    refine add_le_add le_rfl ?_
    have hmv : (G.meanMatrix P).mulVec E R =
        ∑ p : G.Production R, P R p * ∑ z : Σ S, Fin (G.mult R p S), E z.1 := by
      simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, Fintype.sum_sigma,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    rw [hmv]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hP.1 R p)
    rw [Finset.sum_fiberwise (Finset.univ) (fun c => 𝒜.step R p c)
      (fun c => ∑ z : Σ S, Fin (G.mult R p S), h z.1 (c z) *
        ∏ z' ∈ Finset.univ.erase z, 𝒜.evalProb P z'.1 (c z')), Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [sum_valueTuple_mul_prod_erase]
    have h1 : ∏ z' ∈ Finset.univ.erase z, ∑ v : Q, 𝒜.evalProb P z'.1 v ≤ 1 :=
      Finset.prod_le_one (fun z' _ => Finset.sum_nonneg fun v _ =>
        𝒜.zero_le_evalProb _ _ _) fun z' _ => 𝒜.sum_evalProb_le_one hP hsub _
    calc (∑ v : Q, h z.1 v) * ∏ z' ∈ Finset.univ.erase z, ∑ v : Q, 𝒜.evalProb P z'.1 v
        ≤ (∑ v : Q, h z.1 v) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Finset.sum_nonneg fun v _ => hnn _ _)
      _ ≤ E z.1 := by rw [mul_one]; exact ih z.1

/-- The iterates of the size operator converge to the evaluation-restricted expected sizes. Here the
operator is taken at a proper subcritical law `P` and its evaluation probabilities. -/
theorem tendsto_sizeIter :
    Tendsto (fun k => (𝒜.sizeOp P (𝒜.evalProb P))^[k] 0) atTop (𝓝 (𝒜.condSize P)) := by
  obtain ⟨E, hE0, hE⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hP.1).1 hsub
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun q => ?_
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k => 𝒜.sizeIter_le_succ hP k R q)
    ⟨E R, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact le_trans (Finset.single_le_sum (fun q _ => 𝒜.sizeIter_nonneg hP k R q)
    (Finset.mem_univ q)) (𝒜.sum_sizeIter_le hP hsub hE0 hE k R)

/-- The evaluation-restricted expected sizes solve the size equations. Here the sizes are those of a
proper subcritical law `P`. -/
theorem sizeOp_condSize : 𝒜.sizeOp P (𝒜.evalProb P) (𝒜.condSize P) = 𝒜.condSize P := by
  have h1 := ((𝒜.continuous_sizeOp P (𝒜.evalProb P)).tendsto _).comp
    (𝒜.tendsto_sizeIter hP hsub)
  have h2 : Tendsto (fun k => (𝒜.sizeOp P (𝒜.evalProb P))^[k + 1] 0) atTop
      (𝓝 (𝒜.condSize P)) :=
    (𝒜.tendsto_sizeIter hP hsub).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique ?_ h2
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, Function.iterate_succ_apply']

/-- The evaluation-restricted expected sizes are nonnegative. Here the sizes are those of a proper
subcritical law `P`. -/
theorem condSize_nonneg (R : V) (q : Q) : 0 ≤ 𝒜.condSize P R q :=
  ge_of_tendsto' ((tendsto_pi_nhds.1 ((tendsto_pi_nhds.1 (𝒜.tendsto_sizeIter hP hsub)) R)) q)
    fun k => 𝒜.sizeIter_nonneg hP k R q

variable [Nonempty Q]

/-- At a transition the constrained grammar drops, a replicated production references a copy of
evaluation probability zero. Here the evaluation probabilities are those of a proper subcritical law
`P`. -/
theorem exists_evalProb_eq_zero_of_not_mem (s : V) {x : Σ _ : V, Q}
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x)
    (ht : e ∈ 𝒜.transitionMask x)
    (he : e ∉ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) (some x)) :
    ∃ z : Σ S, Fin (G.mult x.1 e.1 S), 𝒜.evalProb P z.1 (e.2 z) = 0 := by
  by_contra hall
  simp only [not_exists] at hall
  refine he ((mem_keptProductiveMask _ _).2 ⟨ht, fun y hy => ?_⟩)
  obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s e hy
  refine (𝒜.isMaskProductive_productStart_some_iff s).2 (by_contra fun h => hall z ?_)
  exact 𝒜.evalProb_eq_zero_of_not_isMaskProductive hP hsub h

/-- At a transition the constrained grammar keeps, every copy referenced by the replicated
production has positive evaluation probability. Here the evaluation probabilities are those of a
proper, strictly positive, subcritical law `P`. -/
theorem evalProb_pos_of_mem (hpos : G.IsPositiveLaw P) (s : V) {x : Σ _ : V, Q}
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x)
    (he : e ∈ (productStart G Q s).keptProductiveMask (𝒜.constraintKept s) (some x))
    (z : Σ S, Fin (G.mult x.1 e.1 S)) :
    0 < 𝒜.evalProb P z.1 (e.2 z) := by
  have hg := ((mem_keptProductiveMask _ _).1 he).2 _ (productStart_mult_ne_zero s e z)
  exact 𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos
    ((𝒜.isMaskProductive_productStart_some_iff s).1 hg)

section Unrefused

variable {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s) (hpos : G.IsPositiveLaw P)
include hrefuse hpos

omit hP hsub hpos in
/-- Every rule of the preconditioned constrained grammar derives within the transitions. Here the
constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem isMaskProductive_constrainedRule (R : 𝒜.ConstrainedRule s hrefuse) :
    (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) R.1 :=
  (productStart G Q s).isMaskProductive_of_mem_keptReachSet (𝒜.constraintKept s) _ R.2

/-- The evaluation probability of a copy of the preconditioned constrained grammar is positive. Here
the law `P` read by the automaton is proper, strictly positive and subcritical, and the constraint
of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem evalProb_pos_of_mem_keptReachSet {x : Σ _ : V, Q}
    (hx : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse)) :
    0 < 𝒜.evalProb P x.1 x.2 :=
  𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos
    ((𝒜.isMaskProductive_productStart_some_iff s).1
      (𝒜.isMaskProductive_constrainedRule hrefuse ⟨_, hx⟩))

/-- The acceptance probability is positive. Here the law `P` read by the automaton is proper,
strictly positive and subcritical, and the constraint of the tree automaton `𝒜` is not refused at
the start `s`. -/
theorem sum_evalProb_accepting_pos : 0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q := by
  obtain ⟨q, hq⟩ := (𝒜.isMaskProductive_productStart_none_iff s).1
    (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse)
  exact lt_of_lt_of_le (𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos hq)
    (Finset.single_le_sum (fun q _ => 𝒜.zero_le_evalProb _ s q) q.2)

/-- **The conditional rows are a proper law** on the preconditioned constrained grammar. Here the
law `P` conditioned is proper, strictly positive and subcritical, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem isProperLaw_conditionalRows :
    (𝒜.constrainedGrammar s hrefuse).IsProperLaw (𝒜.conditionalRows s hrefuse P) := by
  have hZ := 𝒜.sum_evalProb_accepting_pos hP hsub hrefuse hpos
  have hβ0 := 𝒜.zero_le_evalProb P
  refine ⟨fun R e => ?_, fun R => ?_⟩
  · obtain ⟨y, hy⟩ := R
    cases y with
    | none => exact div_nonneg (hβ0 _ _) hZ.le
    | some x =>
      exact div_nonneg (mul_nonneg (hP.1 _ _) (Finset.prod_nonneg fun _ _ => hβ0 _ _)) (hβ0 _ _)
  · obtain ⟨y, hy⟩ := R
    cases y with
    | none =>
      change ∑ e : (𝒜.constrainedGrammar s hrefuse).Production ⟨none, hy⟩,
        𝒜.conditionalRawRows s P none e.1 = 1
      rw [𝒜.sum_constrainedGrammar_production s hrefuse ⟨none, hy⟩ _ fun e hek he => ?_]
      · change ∑ q ∈ 𝒜.accepting,
          𝒜.evalProb P s q / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' = 1
        rw [← Finset.sum_div]
        exact div_self hZ.ne'
      · change 𝒜.evalProb P s e / _ = 0
        have hng : ¬ ∀ S, (productStart G Q s).mult none e S ≠ 0 →
            (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) S :=
          fun hall => he ((mem_keptProductiveMask _ _).2 ⟨hek, hall⟩)
        simp only [not_forall] at hng
        obtain ⟨S, hS, hng⟩ := hng
        have hS' : S = some ⟨s, e⟩ := by
          by_contra hne
          exact hS ((Skeleton.addStart_mult_none (ι := Q) _ _ e S).trans (if_neg hne))
        subst hS'
        rw [𝒜.evalProb_eq_zero_of_not_isMaskProductive hP hsub fun h =>
          hng ((𝒜.isMaskProductive_productStart_some_iff s).2 h), zero_div]
    | some x =>
      change ∑ e : (𝒜.constrainedGrammar s hrefuse).Production ⟨some x, hy⟩,
        𝒜.conditionalRawRows s P (some x) e.1 = 1
      rw [𝒜.sum_constrainedGrammar_production s hrefuse ⟨some x, hy⟩ _ fun e ht he => ?_]
      · have hx := 𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hrefuse hpos hy
        refine (𝒜.sum_stateGraph_production x (fun e' => P x.1 e'.1 *
          (∏ y : Σ S, Fin (G.mult x.1 e'.1 S), 𝒜.evalProb P y.1 (e'.2 y)) /
            𝒜.evalProb P x.1 x.2)).trans ?_
        have hfix := congrFun (congrFun (𝒜.evalOp_evalProb hP hsub) x.1) x.2
        unfold evalOp at hfix
        rw [← div_self hx.ne']
        nth_rewrite 2 [← hfix]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      · obtain ⟨z, hz⟩ := 𝒜.exists_evalProb_eq_zero_of_not_mem hP hsub s e ht he
        change P x.1 _ * (∏ y : Σ S, Fin (G.mult x.1 _ S), _) / _ = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ z) hz, mul_zero, zero_div]

/-- **The conditional rows are strictly positive** on the preconditioned constrained grammar. Here
the law `P` conditioned is proper, strictly positive and subcritical, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem isPositiveLaw_conditionalRows :
    (𝒜.constrainedGrammar s hrefuse).IsPositiveLaw (𝒜.conditionalRows s hrefuse P) := by
  have hZ := 𝒜.sum_evalProb_accepting_pos hP hsub hrefuse hpos
  intro R e
  obtain ⟨y, hy⟩ := R
  cases y with
  | none =>
    change 0 < 𝒜.evalProb P s e.1 / _
    refine div_pos ?_ hZ
    have hg := ((mem_keptProductiveMask _ _).1 e.2).2 (some ⟨s, e.1⟩) (by
      exact ne_of_eq_of_ne
        ((Skeleton.addStart_mult_none (ι := Q) _ _ e.1 _).trans (if_pos rfl))
        one_ne_zero)
    exact 𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos
      ((𝒜.isMaskProductive_productStart_some_iff s).1 hg)
  | some x =>
    change 0 < P x.1 _ * (∏ y : Σ S, Fin (G.mult x.1 _ S), _) / _
    exact div_pos (mul_pos (hpos _ _) (Finset.prod_pos fun z _ =>
      𝒜.evalProb_pos_of_mem hP hsub hpos s e.1 e.2 z))
      (𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hrefuse hpos hy)

/-- **The conditional rows are subcritical** on the preconditioned constrained grammar: the
evaluation-restricted expected sizes divided by the evaluation probabilities certify it. Here the
law `P` conditioned is proper, strictly positive and subcritical, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem isSubcriticalLaw_conditionalRows :
    (𝒜.constrainedGrammar s hrefuse).IsSubcriticalLaw (𝒜.conditionalRows s hrefuse P) := by
  have hprop := 𝒜.isProperLaw_conditionalRows hP hsub hrefuse hpos
  have hZ := 𝒜.sum_evalProb_accepting_pos hP hsub hrefuse hpos
  have hβ0 := 𝒜.zero_le_evalProb P
  have hg0 := 𝒜.condSize_nonneg hP hsub
  have hc0 : ∀ y, 0 ≤ 𝒜.sizeCertificate s P y := by
    intro y
    cases y with
    | none => exact add_nonneg zero_le_one (Finset.sum_nonneg fun q _ =>
        div_nonneg (hg0 _ _) (hβ0 _ _))
    | some x => exact div_nonneg (hg0 _ _) (hβ0 _ _)
  rw [isSubcriticalLaw_iff_exists_one_add_mulVec_le _ hprop.1]
  refine ⟨fun R => 𝒜.sizeCertificate s P R.1, fun R => hc0 R.1, fun R => ?_⟩
  have hmv : ((𝒜.constrainedGrammar s hrefuse).meanMatrix (𝒜.conditionalRows s hrefuse P)).mulVec
          (fun R => 𝒜.sizeCertificate s P R.1) R =
      ∑ e, 𝒜.conditionalRows s hrefuse P R e *
        ∑ S, ((𝒜.constrainedGrammar s hrefuse).mult R e S : ℝ) * 𝒜.sizeCertificate s P S.1 := by
    rw [Matrix.mulVec, dotProduct]
    simp only [meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ => by ring
  rw [hmv]
  have hsum : ∀ e,
      ∑ S, ((𝒜.constrainedGrammar s hrefuse).mult R e S : ℝ) * 𝒜.sizeCertificate s P S.1 =
        ∑ y', ((productStart G Q s).mult R.1 e.1 y' : ℝ) * 𝒜.sizeCertificate s P y' :=
    fun e => 𝒜.sum_constrainedGrammar_mult_mul s hrefuse R e (𝒜.sizeCertificate s P)
  simp only [hsum]
  obtain ⟨y, hy⟩ := R
  cases y with
  | none =>
    have hterm :
        ∀ e : (𝒜.constrainedGrammar s hrefuse).Production ⟨none, hy⟩,
        ∑ y', ((productStart G Q s).mult none e.1 y' : ℝ) * 𝒜.sizeCertificate s P y' =
          𝒜.sizeCertificate s P (some ⟨s, e.1⟩) := by
      intro e
      rw [Finset.sum_eq_single (some ⟨s, e.1⟩)]
      · have h1 : (productStart G Q s).mult none e.1 (some ⟨s, e.1⟩) = 1 :=
          (Skeleton.addStart_mult_none (ι := Q) _ _ e.1 _).trans (if_pos rfl)
        rw [h1, Nat.cast_one, one_mul]
      · intro y' _ hne
        have h0 : (productStart G Q s).mult none e.1 y' = 0 :=
          (Skeleton.addStart_mult_none (ι := Q) _ _ e.1 _).trans (if_neg hne)
        rw [h0, Nat.cast_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [hterm]
    change 1 + _ ≤ 1 + ∑ q : {q : Q // q ∈ 𝒜.accepting}, 𝒜.sizeCertificate s P (some ⟨s, q.1⟩)
    refine add_le_add le_rfl (le_trans (Finset.sum_le_sum fun e _ => ?_)
      (le_trans (𝒜.sum_constrainedGrammar_production_le s hrefuse ⟨none, hy⟩
        (fun q => 𝒜.sizeCertificate s P (some ⟨s, q⟩)) fun q => hc0 _)
        (le_of_eq (Finset.sum_coe_sort 𝒜.accepting
          (fun q => 𝒜.sizeCertificate s P (some ⟨s, q⟩))).symm)))
    have hle : 𝒜.evalProb P s e.1 / ∑ q' ∈ 𝒜.accepting, 𝒜.evalProb P s q' ≤ 1 :=
      (div_le_one hZ).2 (Finset.single_le_sum (fun q _ => hβ0 s q)
        ((mem_keptProductiveMask _ _).1 e.2).1)
    calc 𝒜.conditionalRows s hrefuse P ⟨none, hy⟩ e * 𝒜.sizeCertificate s P (some ⟨s, e.1⟩)
        ≤ 1 * 𝒜.sizeCertificate s P (some ⟨s, e.1⟩) :=
          mul_le_mul_of_nonneg_right hle (hc0 _)
      _ = 𝒜.sizeCertificate s P (some ⟨s, e.1⟩) := one_mul _
  | some x =>
    have hx := 𝒜.evalProb_pos_of_mem_keptReachSet hP hsub hrefuse hpos hy
    let T : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x → ℝ := fun e' =>
      P x.1 e'.1 *
        (∑ z : Σ S, Fin (G.mult x.1 e'.1 S),
          𝒜.condSize P z.1 (e'.2 z) *
            ∏ z' ∈ Finset.univ.erase z,
              𝒜.evalProb P z'.1 (e'.2 z')) / 𝒜.evalProb P x.1 x.2
    have hT0 : ∀ e', 0 ≤ T e' := fun e' => div_nonneg (mul_nonneg (hP.1 _ _)
      (Finset.sum_nonneg fun z _ => mul_nonneg (hg0 _ _)
        (Finset.prod_nonneg fun _ _ => hβ0 _ _))) (hβ0 _ _)
    have hterm :
        ∀ e : (𝒜.constrainedGrammar s hrefuse).Production ⟨some x, hy⟩,
        𝒜.conditionalRows s hrefuse P ⟨some x, hy⟩ e *
          ∑ y', ((productStart G Q s).mult (some x) e.1 y' : ℝ) * 𝒜.sizeCertificate s P y' =
        T e.1 := by
      intro e
      rw [Fintype.sum_option]
      change _ * ((0 : ℕ) * _ + ∑ w, ((ReplicatingDuplication.replicateGraph G fun _ => Q).mult
        x e.1 w : ℝ) * 𝒜.sizeCertificate s P (some w)) = _
      rw [Nat.cast_zero, zero_mul, zero_add, sum_replicateGraph_mult_mul x e.1]
      change P x.1 _ * (∏ y : Σ S, Fin (G.mult x.1 _ S), _) / _ *
        ∑ z : Σ S, Fin (G.mult x.1 _ S), 𝒜.condSize P _ _ / 𝒜.evalProb P _ _ = _
      have key : ∀ z : Σ S, Fin (G.mult x.1 e.1.1 S),
          (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
            𝒜.evalProb P y.1 (e.1.2 y)) *
            (𝒜.condSize P z.1 (e.1.2 z) /
              𝒜.evalProb P z.1 (e.1.2 z)) =
          𝒜.condSize P z.1 (e.1.2 z) *
            ∏ z' ∈ Finset.univ.erase z,
              𝒜.evalProb P z'.1 (e.1.2 z') := by
        intro z
        have hz := 𝒜.evalProb_pos_of_mem hP hsub hpos s e.1 e.2 z
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
        field_simp
      calc _ = P x.1 e.1.1 / 𝒜.evalProb P x.1 x.2 *
            ∑ z : Σ S, Fin (G.mult x.1 e.1.1 S),
              (∏ y : Σ S, Fin (G.mult x.1 e.1.1 S),
                𝒜.evalProb P y.1 (e.1.2 y)) *
              (𝒜.condSize P z.1 (e.1.2 z) /
                𝒜.evalProb P z.1 (e.1.2 z)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ = T e.1 := by
            rw [Finset.sum_congr rfl fun z _ => key z]
            simp only [T]
            ring
    simp only [hterm]
    refine le_trans (add_le_add le_rfl
        (𝒜.sum_constrainedGrammar_production_le s hrefuse ⟨some x, hy⟩ T hT0))
      (le_of_eq ?_)
    change 1 + ∑ e ∈ 𝒜.transitionMask x, (fun e' => P x.1 e'.1 *
        (∑ z : Σ S, Fin (G.mult x.1 e'.1 S), 𝒜.condSize P z.1 (e'.2 z) *
          ∏ z' ∈ Finset.univ.erase z, 𝒜.evalProb P z'.1 (e'.2 z')) / 𝒜.evalProb P x.1 x.2) e =
      𝒜.condSize P x.1 x.2 / 𝒜.evalProb P x.1 x.2
    rw [𝒜.sum_stateGraph_production x (fun e' => P x.1 e'.1 *
        (∑ z : Σ S, Fin (G.mult x.1 e'.1 S), 𝒜.condSize P z.1 (e'.2 z) *
          ∏ z' ∈ Finset.univ.erase z, 𝒜.evalProb P z'.1 (e'.2 z')) / 𝒜.evalProb P x.1 x.2)]
    have hfix := congrFun (congrFun (𝒜.sizeOp_condSize hP hsub) x.1) x.2
    rw [sizeOp_apply] at hfix
    rw [← hfix]
    rw [add_div, div_self hx.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]

end Unrefused

section FactorNormaliser

variable (hpos : G.IsPositiveLaw P) {s : V} (hrefuse : ¬ 𝒜.IsConstrainRefused s)
  {f : Q → ℝ} (hf : ∀ q ∈ 𝒜.accepting, 0 < f q)
include hpos hrefuse hf

/-- **The normaliser of a factor positive on the accepting states is positive**: `Σ_{q accepting}
β(s, q)·f(q) > 0` when the constraint is not refused. Here `P` is proper, strictly positive and
subcritical. -/
theorem sum_evalProb_mul_accepting_pos :
    0 < ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q * f q := by
  obtain ⟨q, hq⟩ := (𝒜.isMaskProductive_productStart_none_iff s).1
    (𝒜.isMaskProductive_of_not_isConstrainRefused hrefuse)
  refine lt_of_lt_of_le (mul_pos (𝒜.evalProb_pos_of_isMaskProductive hP hsub hpos hq)
    (hf q.1 q.2)) ?_
  exact Finset.single_le_sum (f := fun q => 𝒜.evalProb P s q * f q)
    (fun q' hq' => mul_nonneg (𝒜.zero_le_evalProb _ s q') (hf q' hq').le) q.2

end FactorNormaliser

omit hP hsub in
/-- **The conditional law given acceptance and its share vector.** With `P` the pricing of an
admissible `G` at a share vector, and the constraint not refused at `s`, `β = evalProb` is the
probability that a derivation evaluates to a state and the least nonnegative solution of the
evaluation equations; the conditional rows give every derivation of the constrained grammar the
conditional probability of its forgotten derivation; on the preconditioned constrained grammar they
are a proper, strictly positive, subcritical law, the pricing output of exactly one share vector at
every positive charge (the chart's read-off of it). -/
theorem conditional_law_theory (s : V) (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hrefuse : ¬ 𝒜.IsConstrainRefused s) :
    ∃ hP : G.IsProperLaw (G.chart γ m),
      (∀ (R : V) (q : Q), 𝒜.evalProb (G.chart γ m) R q =
        (G.derivationMeasure (G.chart γ m) hP R {τ | 𝒜.evalState τ = some q}).toReal) ∧
      (𝒜.evalOp (G.chart γ m) (𝒜.evalProb (G.chart γ m)) = 𝒜.evalProb (G.chart γ m) ∧
        (∀ R q, 0 ≤ 𝒜.evalProb (G.chart γ m) R q) ∧
        ∀ β : V → Q → ℝ, (∀ R q, 0 ≤ β R q) → 𝒜.evalOp (G.chart γ m) β = β →
          ∀ R q, 𝒜.evalProb (G.chart γ m) R q ≤ β R q) ∧
      (∀ (τ' : (𝒜.constrainedGrammar s hrefuse).Derivation (𝒜.constrainedStart s hrefuse))
          (τ : G.Derivation s),
        𝒜.constrainedForget s hrefuse τ' = some τ →
          τ'.prob (𝒜.conditionalRows s hrefuse (G.chart γ m)) =
            τ.prob (G.chart γ m) / ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q) ∧
      (𝒜.constrainedGrammar s hrefuse).IsProperLaw (𝒜.conditionalRows s hrefuse (G.chart γ m)) ∧
      (𝒜.constrainedGrammar s hrefuse).IsPositiveLaw (𝒜.conditionalRows s hrefuse (G.chart γ m)) ∧
      (𝒜.constrainedGrammar s hrefuse).IsSubcriticalLaw
          (𝒜.conditionalRows s hrefuse (G.chart γ m)) ∧
      ∀ γ' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
        (𝒜.constrainedGrammar s hrefuse).IsPositiveCharge γ' →
          (𝒜.constrainedGrammar s hrefuse).IsShareVector
              ((𝒜.constrainedGrammar s hrefuse).chartInv γ'
                (𝒜.conditionalRows s hrefuse (G.chart γ m))) ∧
          (𝒜.constrainedGrammar s hrefuse).chart γ'
              ((𝒜.constrainedGrammar s hrefuse).chartInv γ'
                (𝒜.conditionalRows s hrefuse (G.chart γ m))) =
            𝒜.conditionalRows s hrefuse (G.chart γ m) ∧
          ∀ m' : (𝒜.constrainedGrammar s hrefuse).ProdFun,
            (𝒜.constrainedGrammar s hrefuse).IsShareVector m' →
            (𝒜.constrainedGrammar s hrefuse).chart γ' m' =
              𝒜.conditionalRows s hrefuse (G.chart γ m) →
            m' = (𝒜.constrainedGrammar s hrefuse).chartInv γ'
              (𝒜.conditionalRows s hrefuse (G.chart γ m)) := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hprop := 𝒜.isProperLaw_conditionalRows hPr hPsub hrefuse hPpos
  have hposl := 𝒜.isPositiveLaw_conditionalRows hPr hPsub hrefuse hPpos
  have hsubl := 𝒜.isSubcriticalLaw_conditionalRows hPr hPsub hrefuse hPpos
  refine ⟨hPr, fun R q => 𝒜.evalProb_eq_derivationMeasure hPr hPsub R q,
    ⟨𝒜.evalOp_evalProb hPr hPsub, 𝒜.zero_le_evalProb _,
      fun β h0 hβ R q => 𝒜.evalProb_le_of_isFixedPoint hPr hPsub h0 hβ R q⟩,
    fun τ' τ h => 𝒜.prob_conditionalRows_of_constrainedForget hPr hPsub hPpos s hrefuse h,
    hprop, hposl, hsubl, fun γ' hγ' => ?_⟩
  exact ⟨ChargedChartBijection.isShareVector_chartInv hγ' hprop hposl hsubl,
    ChargedChartBijection.chart_chartInv hγ' hprop hposl hsubl,
    fun _ hm' hchart => ImportedLaw.eq_chartInv_of_chart_eq
      (ImportedLaw.productive_of_importable hγ' hprop hposl hsubl) hγ' hm' hchart⟩

end TreeAutomaton

/-! ### Iterates of the evaluation operator on the constrained grammar -/

namespace TreeAutomaton

open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

/-- The iterates of the evaluation operator from zero are nonnegative at nonnegative rows. -/
theorem iterate_evalOp_zero_nonneg {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    (k : ℕ) (R : V) (q : Q) : 0 ≤ (𝒜.evalOp P)^[k] 0 R q := by
  induction k generalizing R q with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hP R p)
      (Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun z _ => ih _ _)

variable [Nonempty Q]

/-- **The iterates of the evaluation operator vanish at a copy that does not derive within the
transitions**: a copy `(R, q)` that does not derive within the transitions in the product skeleton
with a fresh start has every iterate `0`. -/
theorem iterate_evalOp_eq_zero_of_not_isMaskProductive (s : V) (P : G.ProdFun) (k : ℕ) :
    ∀ (R : V) (q : Q),
      ¬ (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) (some ⟨R, q⟩) →
        (𝒜.evalOp P)^[k] 0 R q = 0 := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro R q hR
    rw [Function.iterate_succ_apply']
    refine Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c hc => ?_)
    have hc' : 𝒜.step R p c = q := (Finset.mem_filter.1 hc).2
    let e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production ⟨R, q⟩ := ⟨p, c⟩
    have he : e ∈ 𝒜.transitionMask ⟨R, q⟩ := (𝒜.mem_transitionMask R q p c).2 hc'
    have hne : ¬ ∀ T, (productStart G Q s).mult (some ⟨R, q⟩) e T ≠ 0 →
        (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) T :=
      fun h => hR (.step e he h)
    push Not at hne
    obtain ⟨T, hT, hTg⟩ := hne
    obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s e hT
    exact Finset.prod_eq_zero (Finset.mem_univ z) (ih _ _ hTg)

omit [Nonempty Q] in
/-- **The iterates of the evaluation operator sum to at most one over the states** at a proper
law. -/
theorem sum_iterate_evalOp_le_one {P : G.ProdFun} (hP : G.IsProperLaw P) (k : ℕ) (R : V) :
    ∑ q : Q, (𝒜.evalOp P)^[k] 0 R q ≤ 1 := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    change ∑ q : Q, ∑ p : G.Production R, P R p * ∑ c ∈ Finset.univ.filter
      (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
        ∏ x : Σ S, Fin (G.mult R p S), (𝒜.evalOp P)^[k] 0 x.1 (c x) ≤ 1
    rw [Finset.sum_comm]
    have hrow : ∀ p : G.Production R, (∑ q : Q, P R p * ∑ c ∈ Finset.univ.filter
        (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
          ∏ x : Σ S, Fin (G.mult R p S), (𝒜.evalOp P)^[k] 0 x.1 (c x)) ≤ P R p := by
      intro p
      rw [← Finset.mul_sum, Finset.sum_fiberwise, ← Fintype.prod_sum]
      refine mul_le_of_le_one_right (hP.1 R p) (Finset.prod_le_one ?_ fun x _ => ih x.1)
      exact fun x _ => Finset.sum_nonneg fun q _ => 𝒜.iterate_evalOp_zero_nonneg hP.1 k _ _
    refine (Finset.sum_le_sum fun p _ => hrow p).trans ?_
    exact (hP.2 R).le

/-- In the product skeleton with a fresh start, over the copies a replicated production
references, the product of a function raised to the reference multiplicities is the product over
the child occurrences. -/
theorem prod_pow_productStart_mult (s : V) (x : Σ _ : V, Q)
    (e : (ReplicatingDuplication.replicateGraph G fun _ => Q).Production x)
    (Y : Option (Σ _ : V, Q) → ℝ≥0∞) :
    ∏ T, Y T ^ (productStart G Q s).mult (some x) e T =
      ∏ z : Σ S, Fin (G.mult x.1 e.1 S), Y (some ⟨z.1, e.2 z⟩) := by
  rw [Fintype.prod_option]
  change Y none ^ 0 * ∏ y : Σ _ : V, Q, Y (some y) ^ (Finset.univ.filter fun i : Fin (G.mult x.1
    e.1 y.1) => e.2 ⟨y.1, i⟩ = y.2).card = _
  rw [pow_zero, one_mul, Fintype.prod_sigma, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [← Finset.prod_fiberwise Finset.univ (fun i => e.2 ⟨S, i⟩)
    (fun i => Y (some ⟨S, e.2 ⟨S, i⟩⟩))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- **One step of the evaluation operator as a sum over the constrained grammar**: at every copy of
the constrained grammar, the next iterate from zero, at any production function `P`, is the sum,
over the productions the constrained grammar keeps at the copy, of `P(p|R)` times the product of the
current iterates at the child copies. Here the constraint of the tree automaton `𝒜` is not refused
at the start `s`. -/
theorem iterate_evalOp_succ_eq_sum_constrainedGrammar (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (P : G.ProdFun) (k : ℕ) (x : Σ _ : V, Q)
    (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) :
    (𝒜.evalOp P)^[k + 1] 0 x.1 x.2 =
      ∑ e : (𝒜.constrainedGrammar s hs).Production ⟨some x, h⟩, P x.1 e.1.1 *
        ∏ z : Σ S, Fin (G.mult x.1 e.1.1 S), (𝒜.evalOp P)^[k] 0 z.1 (e.1.2 z) := by
  classical
  rw [Function.iterate_succ_apply']
  change ∑ p : G.Production x.1, P x.1 p * ∑ c ∈ Finset.univ.filter
    (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step x.1 p c = x.2),
      ∏ z : Σ S, Fin (G.mult x.1 p S), (𝒜.evalOp P)^[k] 0 z.1 (c z) = _
  simp_rw [Finset.mul_sum]
  rw [← 𝒜.sum_stateGraph_production x (fun e => P x.1 e.1 *
    ∏ z : Σ S, Fin (G.mult x.1 e.1 S), (𝒜.evalOp P)^[k] 0 z.1 (e.2 z))]
  refine (𝒜.sum_constrainedGrammar_production s hs ⟨some x, h⟩ (fun e => P x.1 e.1 *
    ∏ z : Σ S, Fin (G.mult x.1 e.1 S), (𝒜.evalOp P)^[k] 0 z.1 (e.2 z))
      fun e he hne => ?_).symm
  have hng : ¬ ∀ T, (productStart G Q s).mult (some x) e T ≠ 0 →
      (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) T :=
    fun hall => hne ((mem_keptProductiveMask _ _).2 ⟨he, hall⟩)
  push Not at hng
  obtain ⟨T, hT, hTg⟩ := hng
  obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s e hT
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ z)
    (𝒜.iterate_evalOp_eq_zero_of_not_isMaskProductive s P k _ _ hTg))

/-- Over the rules of the constrained grammar, the product of a function raised to the reference
multiplicities is the product over all copies of the product skeleton with a fresh start. Here the
constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
private theorem prod_pow_constrainedGrammar_mult (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (R : 𝒜.ConstrainedRule s hs) (e : (𝒜.constrainedGrammar s hs).Production R)
    (Y : Option (Σ _ : V, Q) → ℝ≥0∞) :
    ∏ S, Y S.1 ^ (𝒜.constrainedGrammar s hs).mult R e S =
      ∏ y, Y y ^ (productStart G Q s).mult R.1 e.1 y := by
  have hk := 𝒜.isMaskProductive_of_not_isConstrainRefused hs
  change ∏ S : 𝒜.ConstrainedRule s hs, Y S.1 ^ (productStart G Q s).mult R.1 e.1 S.1 = _
  rw [Finset.prod_coe_sort ((productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk)
    (fun y => Y y ^ (productStart G Q s).mult R.1 e.1 y)]
  refine Finset.prod_subset (Finset.subset_univ _) fun y _ hy => ?_
  by_cases hm : (productStart G Q s).mult R.1 e.1 y = 0
  · simp [hm]
  · exact absurd (((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s) hk).2
      (CountFlow.UsedReaches.step (((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s)
        hk).1 R.2) e.1 e.2 hm)) hy

/-- **The tree operator on the constrained grammar follows the evaluation operator** at every copy
of the constrained grammar: at the carried table `w((p, c)) = P(p|R)`, the `k`-th iterate of the
tree operator from zero at a copy `(R, q)` of `G_𝒜` is the `k`-th iterate of the evaluation operator
there. The table takes any values `f₀` at the fresh start's productions, and no kept production
reads those off the accepting states. Here `P` is nonnegative, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem iterate_treeStep_constrainedGrammar_eq {P : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (f₀ : Q → ℝ)
    (k : ℕ) :
    ∀ (x : Σ _ : V, Q) (h : some x ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)),
      (TreeSystem.treeStep (G := 𝒜.constrainedGrammar s hs)
          (fun y e => ENNReal.ofReal (𝒜.constrainedProdFun s hs P f₀ y e)))^[k] 0
          ⟨some x, h⟩ =
        ENNReal.ofReal ((𝒜.evalOp P)^[k] 0 x.1 x.2) := by
  classical
  have hk := 𝒜.isMaskProductive_of_not_isConstrainRefused hs
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x h
    rw [Function.iterate_succ_apply', 𝒜.iterate_evalOp_succ_eq_sum_constrainedGrammar s hs P k x h]
    rw [TreeSystem.treeStep_apply _ _, ENNReal.ofReal_sum_of_nonneg fun e _ =>
      mul_nonneg (hP _ _) (Finset.prod_nonneg fun z _ => 𝒜.iterate_evalOp_zero_nonneg hP k _ _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.ofReal_mul (hP _ _), ENNReal.ofReal_prod_of_nonneg fun z _ =>
      𝒜.iterate_evalOp_zero_nonneg hP k _ _]
    congr 1
    set Y := (TreeSystem.treeStep (G := 𝒜.constrainedGrammar s hs)
      (fun y e => ENNReal.ofReal (𝒜.constrainedProdFun s hs P f₀ y e)))^[k] 0 with hY
    let F : Option (Σ _ : V, Q) → ℝ≥0∞ := fun y =>
      if hy : y ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk then Y ⟨y, hy⟩
      else 0
    refine (Finset.prod_congr rfl fun S _ => ?_).trans
      ((prod_pow_constrainedGrammar_mult 𝒜 s hs _ e F).trans
        ((prod_pow_productStart_mult s x e.1 F).trans
          (Finset.prod_congr rfl fun z _ => ?_)))
    · simp only [F, dif_pos S.2]
    · have hmem : some ⟨z.1, e.1.2 z⟩ ∈
          (productStart G Q s).keptReachSet (𝒜.constraintKept s) none hk :=
        ((productStart G Q s).mem_keptReachSet (𝒜.constraintKept s) hk).2
          (CountFlow.UsedReaches.step (((productStart G Q s).mem_keptReachSet
            (𝒜.constraintKept s) hk).1 h) e.1 e.2 (productStart_mult_ne_zero s e.1 z))
      simp only [F, dif_pos hmem]
      exact ih _ hmem

/-- **The evaluation probabilities are the tree total on the constrained grammar**: at a proper law
`P`, at a copy `(R, q)` of the constrained grammar `G_𝒜`, `β(R, q)` is the tree total, on `G_𝒜`, of
the carried table `w((p, c)) = P(p|R)` (any value `f₀` at the fresh start's productions). Both are
the suprema of matching iterates; the iterates are bounded by one at a proper law, which the
identification of the real supremum needs. No kept production reads the values of `f₀` off the
accepting states. Here the constraint of the tree automaton `𝒜` is not refused at the start `s`. -/
theorem ofReal_evalProb_eq_treeTotal {P : G.ProdFun} (hP : G.IsProperLaw P) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (f₀ : Q → ℝ)
    {R : V} {q : Q} (h : some ⟨R, q⟩ ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) :
    ENNReal.ofReal (𝒜.evalProb P R q) =
      TreeSystem.treeTotal (G := 𝒜.constrainedGrammar s hs)
        (fun x e => ENNReal.ofReal (𝒜.constrainedProdFun s hs P f₀ x e)) ⟨some ⟨R, q⟩, h⟩ := by
  rw [TreeSystem.treeTotal_eq_iSup_iterate, evalProb_apply]
  have hbdd : BddAbove (Set.range fun k : ℕ => (𝒜.evalOp P)^[k] 0 R q) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (Finset.single_le_sum (fun q' _ => 𝒜.iterate_evalOp_zero_nonneg hP.1 k R q')
      (Finset.mem_univ q)).trans (𝒜.sum_iterate_evalOp_le_one hP k R)
  rw [Monotone.map_ciSup_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    ENNReal.ofReal_mono hbdd]
  exact iSup_congr fun k =>
    (𝒜.iterate_treeStep_constrainedGrammar_eq hP.1 s hs f₀ k ⟨R, q⟩ h).symm

/-- **The evaluation probabilities vanish at a copy that does not derive within the transitions**
in the product skeleton with a fresh start, at every production function `P`. -/
theorem evalProb_eq_zero_of_not_isMaskProductive_productStart (s : V) (P : G.ProdFun) {R : V}
    {q : Q} (hx : ¬ (productStart G Q s).IsMaskProductive (𝒜.constraintKept s) (some ⟨R, q⟩)) :
    𝒜.evalProb P R q = 0 := by
  rw [evalProb_apply]
  simp_rw [𝒜.iterate_evalOp_eq_zero_of_not_isMaskProductive s P _ R q hx]
  exact ciSup_const

end TreeAutomaton

end Skeleton

end PricedGrammars
