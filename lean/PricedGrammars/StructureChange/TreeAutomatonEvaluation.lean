/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringMeasureDecomposition
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.ConstrainRefusal

/-!
# The evaluation probabilities of a tree automaton

A deterministic bottom-up tree automaton gives every derivation of a grammar `G` a state. Under a
law `P` of `G` (proper, subcritical rows on a skeleton) the probability `P_𝒜(R, q)`
that a derivation from `R` evaluates to `q` is the least nonnegative solution of the evaluation
equations `P_𝒜(R, q) = Σ_p P(p|R) Σ_{c : step R p c = q} Π_i P_𝒜(S_i, c_i)`. This file proves that
the `evalProb` (the supremum of the iterates of the evaluation operator from zero) is
exactly that probability, and that it is the least nonnegative fixed point.

## Main definitions

* `TreeAutomaton.evalEvent R q k` — the derivations from `R` of height at most `k` evaluating to
  `q`.

## Main results

* `TreeAutomaton.derivationMeasure_evalEvent_succ` — the root split of the probability of
  `evalEvent`.
* `TreeAutomaton.iterate_evalOp_eq` — the `k`-th iterate from zero is the probability of
  `evalEvent R q k`.
* `TreeAutomaton.evalProb_eq_derivationMeasure` — `P_𝒜(R, q)` is the probability that a derivation
  from `R` evaluates to `q`.
* `TreeAutomaton.prob_le_evalProb` — for proper subcritical rows on a skeleton, a
  derivation from `R` evaluating to `q` has probability at most `P_𝒜(R, q)`.
* `TreeAutomaton.evalOp_evalProb`, `TreeAutomaton.evalProb_le_of_isFixedPoint` — `P_𝒜` is the
  least nonnegative fixed point of the evaluation operator.
* `TreeAutomaton.zero_le_evalProb` — the evaluation probabilities are nonnegative for every
  production function, with no hypothesis on the law or the skeleton.
* `TreeAutomaton.sum_evalProb_le_one`, `evalProb_pos_of_isMaskProductive`,
  `evalProb_eq_zero_of_not_isMaskProductive` — `Σ_q P_𝒜(R, q) ≤ 1`; `P_𝒜` is positive at a copy
  mask-productive along the transitions in the replicated grammar (under a strictly positive law)
  and zero at one that is not.

## Modeling decisions

* **The law is read, never built.** The rows `P` are any proper subcritical assignment; the
  derivation law is the `derivationMeasure`, split at the root by the
  `derivationMeasure_eq_sum_map`.
* **Height exhaustion.** The iterates are matched with the probabilities of height-bounded events;
  the monotone limit is the probability of the whole event.

## Scope

The probability results assume proper subcritical rows; positivity at a mask-productive copy also
assumes a strictly positive law. The event lemmas, the continuity of the evaluation operator and
`zero_le_evalProb` assume nothing of the rows; its monotonicity (`TreeAutomaton.evalOp_mono`)
assumes nonnegative rows and holds on nonnegative vectors. The two statements about a copy
mask-productive in the replicated grammar take the automaton to have a state (`[Nonempty Q]`), which
that grammar's formation needs. The conditional law given acceptance is not treated here.

## Tags

tree automaton, evaluation probability, least fixed point, branching process, derivation law
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

section Events

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type} (𝒜 : G.TreeAutomaton Q)

/-- **The height-bounded evaluation event**: the derivations from `R` evaluating to `q` whose
height is at most `k`. -/
def evalEvent (R : V) (q : Q) (k : ℕ) : Set (G.Derivation R) :=
  {τ | 𝒜.evalState τ = some q ∧ DerivationLaw.height τ ≤ k}

/-- The state of a node from the states of its children. -/
theorem evalState_node_eq_some_iff {R : V} (p : G.Production R)
    (ch : (x : Σ S, Fin (G.mult R p S)) → G.Derivation x.1) (q : Q) :
    𝒜.evalState (assembleNode p ch) = some q ↔
      ∃ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p, 𝒜.step R p c = q ∧
        ∀ x, 𝒜.evalState (ch x) = some (c x) := by
  constructor
  · intro he
    simp only [assembleNode, evalState] at he
    split_ifs at he with hs
    exact ⟨fun x => (𝒜.evalState (ch x)).get (hs x), Option.some_injective _ he,
      fun x => (Option.some_get _).symm⟩
  · rintro ⟨c, hc, hch⟩
    have hs : ∀ x : Σ S, Fin (G.mult R p S), (𝒜.evalState (ch ⟨x.1, x.2⟩)).isSome :=
      fun x => by rw [hch]; rfl
    simp only [assembleNode, evalState, dif_pos hs]
    rw [← hc]
    congr 2
    funext x
    simp [hch]

/-- Different state tuples give disjoint product events. -/
theorem pairwiseDisjoint_pi_evalEvent {R : V} (p : G.Production R) (k : ℕ)
    (s : Finset (ReplicatingDuplication.ValueTuple G (fun _ => Q) p)) :
    (s : Set (ReplicatingDuplication.ValueTuple G (fun _ => Q) p)).PairwiseDisjoint
      fun c => Set.pi Set.univ fun x : Σ S, Fin (G.mult R p S) => 𝒜.evalEvent x.1 (c x) k := by
  intro c _ c' _ hne
  refine Set.disjoint_left.2 fun ch h h' => hne ?_
  funext x
  have h1 := (h x (Set.mem_univ _)).1
  have h2 := (h' x (Set.mem_univ _)).1
  exact Option.some_injective _ (h1.symm.trans h2)

/-- The height-zero evaluation events are empty. -/
theorem evalEvent_zero (R : V) (q : Q) : 𝒜.evalEvent R q 0 = ∅ := by
  ext τ
  simp only [evalEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  cases τ with
  | node p ch => exact DerivationLaw.height_node_ne_zero p ch

/-- The evaluation events increase with the height bound. -/
theorem evalEvent_mono (R : V) (q : Q) : Monotone (𝒜.evalEvent R q) :=
  fun _ _ hk _ h => ⟨h.1, h.2.trans hk⟩

/-- The evaluation events exhaust the derivations evaluating to a state `q`. -/
theorem iUnion_evalEvent (R : V) (q : Q) :
    ⋃ k, 𝒜.evalEvent R q k = {τ : G.Derivation R | 𝒜.evalState τ = some q} := by
  ext τ
  simp only [Set.mem_iUnion, evalEvent, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, h, le_rfl⟩⟩

end Events

/-- The evaluation probabilities are nonnegative, for every production function: the iterates
start at zero, and the supremum of an unbounded sequence is `0`. -/
theorem zero_le_evalProb {W : Type} [Fintype W] [DecidableEq W] {H : Skeleton W} {Q : Type}
    [Fintype Q] [DecidableEq Q] (𝒟 : H.TreeAutomaton Q) (P : H.ProdFun) (R : W) (q : Q) :
    0 ≤ 𝒟.evalProb P R q := by
  rw [evalProb_apply]
  by_cases h : BddAbove (Set.range fun k : ℕ => ((𝒟.evalOp P)^[k] 0) R q)
  · exact le_ciSup_of_le h 0 le_rfl
  · rw [Real.iSup_of_not_bddAbove h]

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] (𝒜 : G.TreeAutomaton Q)

/-- The derivations of a node assembled from children in the evaluation events, split by the
children's states. -/
theorem assembleNode_preimage_evalEvent {R : V} (p : G.Production R) (q : Q) (k : ℕ) :
    assembleNode p ⁻¹' 𝒜.evalEvent R q (k + 1) =
      ⋃ c ∈ Finset.univ.filter
          (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
        Set.pi Set.univ fun x : Σ S, Fin (G.mult R p S) => 𝒜.evalEvent x.1 (c x) k := by
  ext ch
  simp only [Set.mem_preimage, evalEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi,
    Set.mem_univ, true_implies, exists_prop, 𝒜.evalState_node_eq_some_iff]
  rw [show assembleNode p ch = Derivation.node p fun S i => ch ⟨S, i⟩ from rfl,
    DerivationLaw.height_node_le_succ]
  constructor
  · rintro ⟨⟨c, hc, hch⟩, hh⟩
    exact ⟨c, by simpa using hc, fun x => ⟨hch x, hh x⟩⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨⟨c, by simpa using hc, fun x => (h x).1⟩, fun x => (h x).2⟩

/-- The evaluation operator is continuous. -/
theorem continuous_evalOp (P : G.ProdFun) : Continuous (𝒜.evalOp P) := by
  unfold evalOp
  fun_prop

/-- The evaluation operator of a nonnegative production function is monotone on nonnegative vectors.
-/
theorem evalOp_mono {P : G.ProdFun} {β β' : V → Q → ℝ} (hP0 : ∀ R p, 0 ≤ P R p)
    (h0 : ∀ R q, 0 ≤ β R q) (h : ∀ R q, β R q ≤ β' R q) (R : V) (q : Q) :
    𝒜.evalOp P β R q ≤ 𝒜.evalOp P β' R q := by
  unfold evalOp
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hP0 R p)
  refine Finset.sum_le_sum fun c _ => ?_
  exact Finset.prod_le_prod (fun x _ => h0 _ _) fun x _ => h _ _

variable {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
include hP hsub

/-- **The root split of the evaluation events.** Here `P` is proper and subcritical. -/
theorem derivationMeasure_evalEvent_succ (R : V) (q : Q) (k : ℕ) :
    G.derivationMeasure P hP R (𝒜.evalEvent R q (k + 1)) =
      ∑ p : G.Production R, ENNReal.ofReal (P R p) *
        ∑ c ∈ Finset.univ.filter
            (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p => 𝒜.step R p c = q),
          ∏ x : Σ S, Fin (G.mult R p S),
            G.derivationMeasure P hP x.1 (𝒜.evalEvent x.1 (c x) k) := by
  have : ∀ S, IsProbabilityMeasure (G.derivationMeasure P hP S) :=
    fun S => isProbabilityMeasure_derivationMeasure hP hsub S
  rw [derivationMeasure_eq_sum_map hP hsub, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete), 𝒜.assembleNode_preimage_evalEvent,
    measure_biUnion_finset (𝒜.pairwiseDisjoint_pi_evalEvent p k _)
      fun c _ => MeasurableSet.of_discrete]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [offspringMeasure_eq, Measure.pi_pi]

omit hsub [Fintype Q] [DecidableEq Q] in
/-- Every set of derivations from a rule has finite measure under the derivation measure of proper
rows `P` (off subcriticality that measure is zero). -/
theorem derivationMeasure_ne_top (R : V) (s : Set (G.Derivation R)) :
    G.derivationMeasure P hP R s ≠ ∞ := by
  by_cases h : DerivationLaw.IsSubcritical (G.rowsLaw P hP)
  · rw [G.derivationMeasure_of_isSubcritical P hP R h]
    exact measure_ne_top _ _
  · rw [G.derivationMeasure_of_not_isSubcritical P hP R h]
    simp

/-- **The iterates of the evaluation operator from zero are the probabilities of the height-bounded
evaluation events.** Here `P` is proper and subcritical. -/
theorem iterate_evalOp_eq (k : ℕ) (R : V) (q : Q) :
    ((𝒜.evalOp P)^[k] 0) R q = (G.derivationMeasure P hP R (𝒜.evalEvent R q k)).toReal := by
  induction k generalizing R q with
  | zero => simp [𝒜.evalEvent_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', 𝒜.derivationMeasure_evalEvent_succ hP hsub,
      ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sum_ne_top.2 fun c _ => ENNReal.prod_ne_top fun x _ =>
          derivationMeasure_ne_top hP _ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.1 R p),
      ENNReal.toReal_sum fun c _ => ENNReal.prod_ne_top fun x _ =>
        derivationMeasure_ne_top hP _ _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun x _ => ih _ _

/-- The iterates of the evaluation operator from zero are at most one. Here `P` is proper and
subcritical. -/
theorem iterate_evalOp_le_one (k : ℕ) (R : V) (q : Q) :
    ((𝒜.evalOp P)^[k] 0) R q ≤ 1 := by
  rw [𝒜.iterate_evalOp_eq hP hsub]
  have := isProbabilityMeasure_derivationMeasure hP hsub R
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- The iterates of the evaluation operator from zero are nonnegative. Here `P` is proper and
subcritical. -/
theorem iterate_evalOp_nonneg (k : ℕ) (R : V) (q : Q) :
    0 ≤ ((𝒜.evalOp P)^[k] 0) R q := by
  rw [𝒜.iterate_evalOp_eq hP hsub]
  exact ENNReal.toReal_nonneg

/-- The iterates of the evaluation operator from zero increase. Here `P` is proper and subcritical.
-/
theorem monotone_iterate_evalOp (R : V) (q : Q) :
    Monotone fun k => ((𝒜.evalOp P)^[k] 0) R q := by
  intro k k' hk
  simp only [𝒜.iterate_evalOp_eq hP hsub]
  exact ENNReal.toReal_mono (derivationMeasure_ne_top hP _ _)
    (measure_mono (𝒜.evalEvent_mono R q hk))

/-- The iterates of the evaluation operator from zero converge to the probability that a derivation
evaluates to the state `q`. Here `P` is proper and subcritical. -/
theorem tendsto_iterate_evalOp (R : V) (q : Q) :
    Tendsto (fun k => ((𝒜.evalOp P)^[k] 0) R q) atTop
      (𝓝 (G.derivationMeasure P hP R {τ | 𝒜.evalState τ = some q}).toReal) := by
  simp only [𝒜.iterate_evalOp_eq hP hsub]
  rw [← 𝒜.iUnion_evalEvent]
  exact (ENNReal.tendsto_toReal (derivationMeasure_ne_top hP _ _)).comp
    (tendsto_measure_iUnion_atTop (𝒜.evalEvent_mono R q))

/-- **The evaluation probability is the probability that a derivation evaluates to `q`.** Here `P`
is proper and subcritical. -/
theorem evalProb_eq_derivationMeasure (R : V) (q : Q) :
    𝒜.evalProb P R q = (G.derivationMeasure P hP R {τ | 𝒜.evalState τ = some q}).toReal := by
  rw [evalProb_apply]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup (𝒜.monotone_iterate_evalOp hP hsub R q)
    ⟨1, by rintro _ ⟨k, rfl⟩; exact 𝒜.iterate_evalOp_le_one hP hsub k R q⟩)
    (𝒜.tendsto_iterate_evalOp hP hsub R q)

/-- The iterates of the evaluation operator from zero converge to the evaluation probabilities. Here
`P` is proper and subcritical. -/
theorem tendsto_iterate_evalOp_evalProb :
    Tendsto (fun k => (𝒜.evalOp P)^[k] 0) atTop (𝓝 (𝒜.evalProb P)) := by
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun q => ?_
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub]
  exact 𝒜.tendsto_iterate_evalOp hP hsub R q

/-- **The evaluation probabilities solve the evaluation equations.** Here `P` is proper and
subcritical. -/
theorem evalOp_evalProb : 𝒜.evalOp P (𝒜.evalProb P) = 𝒜.evalProb P := by
  have h1 := ((𝒜.continuous_evalOp P).tendsto _).comp
    (𝒜.tendsto_iterate_evalOp_evalProb hP hsub)
  have h2 : Tendsto (fun k => (𝒜.evalOp P)^[k + 1] 0) atTop (𝓝 (𝒜.evalProb P)) :=
    (𝒜.tendsto_iterate_evalOp_evalProb hP hsub).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique ?_ h2
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, Function.iterate_succ_apply']

/-- **The evaluation probabilities are at most every nonnegative fixed point of the evaluation
operator.** Here `P` is proper and subcritical. -/
theorem evalProb_le_of_isFixedPoint {β : V → Q → ℝ} (h0 : ∀ R q, 0 ≤ β R q)
    (hβ : 𝒜.evalOp P β = β) (R : V) (q : Q) : 𝒜.evalProb P R q ≤ β R q := by
  have hk : ∀ k R q, ((𝒜.evalOp P)^[k] 0) R q ≤ β R q := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro R q
      rw [Function.iterate_succ_apply', ← hβ]
      exact 𝒜.evalOp_mono hP.1 (𝒜.iterate_evalOp_nonneg hP hsub k) ih R q
  rw [evalProb_apply]
  exact ciSup_le fun k => hk k R q

/-- **The evaluation probabilities at a rule sum to at most one.** Here `P` is proper and
subcritical. -/
theorem sum_evalProb_le_one (R : V) : ∑ q : Q, 𝒜.evalProb P R q ≤ 1 := by
  simp only [𝒜.evalProb_eq_derivationMeasure hP hsub]
  have := isProbabilityMeasure_derivationMeasure hP hsub R
  rw [← ENNReal.toReal_sum fun q _ => derivationMeasure_ne_top hP _ _,
    ← measure_biUnion_finset (fun q _ q' _ hne => Set.disjoint_left.2 fun τ h h' =>
      hne (Option.some_injective _ (h.symm.trans h'))) fun q _ => MeasurableSet.of_discrete]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- **The evaluation probability vanishes at a copy that is not mask-productive** along the
transitions in the replicated grammar: no derivation evaluates to its state. Here `P` is proper and
subcritical. -/
theorem evalProb_eq_zero_of_not_isMaskProductive [Nonempty Q] {R : V} {q : Q}
    (h : ¬ (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask
      ⟨R, q⟩) : 𝒜.evalProb P R q = 0 := by
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub]
  have : {τ : G.Derivation R | 𝒜.evalState τ = some q} = ∅ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hτ => h ((𝒜.isMaskProductive_stateGraph_iff).2 ⟨τ, hτ⟩)
  rw [this, measure_empty, ENNReal.toReal_zero]

/-- **The evaluation probability is positive at a copy mask-productive along the transitions** in
the replicated grammar, under a strictly positive law. Here `P` is proper and subcritical. -/
theorem evalProb_pos_of_isMaskProductive [Nonempty Q] (hpos : G.IsPositiveLaw P)
    {R : V} {q : Q}
    (h : (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒜.transitionMask
      ⟨R, q⟩) : 0 < 𝒜.evalProb P R q := by
  obtain ⟨τ, hτ⟩ := (𝒜.isMaskProductive_stateGraph_iff).1 h
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub]
  have hle : G.derivationMeasure P hP R {τ} ≤
      G.derivationMeasure P hP R {τ | 𝒜.evalState τ = some q} :=
    measure_mono (Set.singleton_subset_iff.2 hτ)
  rw [RootConditioning.derivationMeasure_singleton G hP hsub] at hle
  have hprob : 0 < τ.prob P := by
    rw [Derivation.prob_eq]
    exact Multiset.prod_pos fun a ha => by
      obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 ha
      exact hpos _ _
  refine ENNReal.toReal_pos ?_ (derivationMeasure_ne_top hP _ _)
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hprob) hle).ne'

/-- A derivation evaluating to `q` has probability at most the evaluation probability `P_𝒜(R, q)`.
Here `P` is proper and subcritical. -/
theorem prob_le_evalProb {R : V} {τ : G.Derivation R} {q : Q}
    (hτ : 𝒜.evalState τ = some q) : τ.prob P ≤ 𝒜.evalProb P R q := by
  rw [𝒜.evalProb_eq_derivationMeasure hP hsub, ← ENNReal.ofReal_le_iff_le_toReal
    (derivationMeasure_ne_top hP R _),
    ← RootConditioning.derivationMeasure_singleton G hP hsub]
  exact measure_mono (Set.singleton_subset_iff.2 hτ)

end TreeAutomaton

end Skeleton

end PricedGrammars
