/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChain
public import PricedGrammars.Countable.TableConditionedLaw
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# The outcome probabilities of a recursive Markov chain and the outcome law

On the outcome skeleton of a recursive Markov chain the tree system of the outcome table is the
chain's system of equations in its (vertex, outcome) variables. Its least solution is the tree
total `Z_{ω^oc}`: on the outlet part it is the outcome probability `ot(v, x)` of returning by `x`,
the sum over the finished derivations from `(v, x)` of the products of their weights; at every
no-return pair it is zero. For every vertex the outlet probabilities sum to at most one, so the
no-return probability `ot(v, nr) = 1 − Σ_x ot(v, x)` lies in `[0, 1]`, and `ot` is a fixed point
of the tree system of the whole table, other than its least where `ot(v, nr) > 0`. The *outcome
law* is the conditioned law of the outcome table at `ot`, on the pairs where `ot > 0`.

## Main definitions

* `RecursiveMarkovChain.outcomeLaw` — the outcome law `Q^oc`.
* `RecursiveMarkovChain.outletConditionedLaw` — the chain conditioned on its outlet: the outcome
  table conditioned at its least solution, on the pairs of the outlet part with `ot > 0`.

## Main results

* `RecursiveMarkovChain.generatingMap_outcomeTable_ordinary`,
  `RecursiveMarkovChain.generatingMap_outcomeTable_outlet`,
  `RecursiveMarkovChain.generatingMap_outcomeTable_call` — the tree system of the outcome table is
  the chain's system of equations; any vector.
* `RecursiveMarkovChain.tsum_outcomeTotal_le_one` — for every vertex, `Σ_x ot(v, x) ≤ 1`.
* `RecursiveMarkovChain.outcomeTotal_noReturn` — the least solution is zero at every no-return
  pair.
* `RecursiveMarkovChain.outcomeProb_noReturn_ordinary`,
  `RecursiveMarkovChain.outcomeProb_noReturn_call`,
  `RecursiveMarkovChain.outcomeProb_noReturn_outlet` — the no-return probabilities satisfy the
  chain's equations;
  `RecursiveMarkovChain.generatingMap_outcomeProb` — `ot` is a fixed point of the tree system of
  the outcome table.
* `RecursiveMarkovChain.generatingMap_outcomeTable_eq_equations`,
  `RecursiveMarkovChain.outcomeProb_equations` — the outcome probabilities, all facts together.
* `RecursiveMarkovChain.outletConditionedLaw_spec` — the chain conditioned on its outlet: positive
  exactly where the weight read there is, masses `Π ω^oc/ot(v, x)` summing to one, finishing, the
  named law of the outcome table read on that sub-skeleton.
* `RecursiveMarkovChain.outletConditionedLaw_expectedCharge` — its expected charge (any charge) and
  expected size: the weighted accumulated charge and size over the finished derivations divided by
  `ot(v, x)`.
* `RecursiveMarkovChain.tsum_outcomeProduction_eq` — a series over the productions of a pair of
  the outcome skeleton against the outcome weight is the term at `none` plus the series over the
  vertices.

## Modeling decisions

* **Proper rows.** The rows of the ordinary vertices are probability rows (`PMF`); the no-return
  identities use that they sum to one.
* **No return is a remainder.** `ot(v, nr)` is defined as one minus the outlet probabilities, in
  `[0, ∞]` with truncated subtraction; `RecursiveMarkovChain.tsum_outcomeTotal_le_one` shows the
  truncation never acts.
* **Read, never installed.** The outcome law is the table's conditioned law
  (`CountableSkeleton.tableConditionedLawOn`) at `ot`, named by a formula on the chain's rows.

## Scope

* The outcome law is a law on the outcome skeleton. That the outlet probabilities are the return
  probabilities of the run on stack configurations is
  `PricedGrammars.RecursiveMarkovChain.stackRun_returnPathsBy`.
* No criterion for `ot(·, nr) ≡ 0` at several outlets is stated.
* The least solution is stated as the whole table's (below every supersolution on all pairs),
  with its value on the outlet part and at no return; the outlet part's own system is not formed.
* On the sub-skeleton of the chain conditioned on its outlet the weights are the outcome table read
  there (`CountableSkeleton.cutTable`), zero on a production leaving it.

## References

* K. Etessami, M. Yannakakis, Recursive Markov chains, stochastic grammars, and monotone systems
  of nonlinear equations, J. ACM 56(1), 2009.
* K. Etessami, M. Yannakakis, Model checking of recursive probabilistic systems, ACM Trans.
  Comput. Log. 13(2), Article 12, 2012.

## Tags

recursive Markov chain, outcome probabilities, tree system, least solution, fixed point,
conditioned law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### The tree system of the outcome table -/

/-- The tree system of the outcome table summed over every `Option V`, the weights vanishing off
the productions. -/
theorem generatingMap_outcomeTable_apply (s : 𝔠.OutcomePair → ℝ≥0∞) (R : 𝔠.OutcomePair) :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
      (𝔠.outcomeWeight R.1.1 R.1.2 none *
        (𝔠.outcomeMult R.1.1 R.1.2 none).prod fun S k => s S ^ k) +
      ∑' w : V, 𝔠.outcomeWeight R.1.1 R.1.2 (some w) *
        (𝔠.outcomeMult R.1.1 R.1.2 (some w)).prod fun S k => s S ^ k := by
  set f : Option V → ℝ≥0∞ := fun t => 𝔠.outcomeWeight R.1.1 R.1.2 t *
    (𝔠.outcomeMult R.1.1 R.1.2 t).prod fun S k => s S ^ k with hf
  have h1 : 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R = ∑' t, f t := by
    rw [generatingMap_apply]
    refine tsum_subtype_eq_of_support_subset (f := f) (s := {t | 𝔠.IsOutcomeStep R.1.1 R.1.2 t}) ?_
    intro t ht
    by_contra h
    exact ht (by simp [hf, outcomeWeight_eq_zero_of_not_isOutcomeStep h])
  have h2 : ∑' t, f t = f none + ∑' w, f (some w) := by
    classical
    rw [ENNReal.tsum_eq_add_tsum_ite none]
    congr 1
    have key := (Option.some_injective V).tsum_eq (f := fun t => if t = none then 0 else f t)
      (by
        intro t ht
        cases t with
        | none => simp at ht
        | some w => exact ⟨w, rfl⟩)
    simp only [reduceCtorEq, if_false] at key
    convert key.symm
  rw [h1, h2]

/-- The product of a vector over a reference multiset of one reference. -/
theorem prod_single_one {α : Type*} (a : α) (s : α → ℝ≥0∞) :
    (Finsupp.single a 1).prod (fun S k => s S ^ k) = s a := by
  rw [Finsupp.prod_single_index (by simp), pow_one]

/-- The product of a vector over a reference multiset of two references (possibly to one rule). -/
theorem prod_single_add_single {α : Type*} (a b : α) (s : α → ℝ≥0∞) :
    (Finsupp.single a 1 + Finsupp.single b 1).prod (fun S k => s S ^ k) = s a * s b := by
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), prod_single_one,
    prod_single_one]

/-- **The tree system at an ordinary vertex**: `T(s)(v, ℴ) = Σ_{v′} tr(v, v′)·s(v′, ℴ)`. -/
theorem generatingMap_outcomeTable_ordinary {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .ordinary)
    (s : 𝔠.OutcomePair → ℝ≥0∞) :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
      ∑' w : V, 𝔠.transition R.1.1 w * s (𝔠.pair w R.1.2) := by
  rw [generatingMap_outcomeTable_apply]
  simp [outcomeWeight, outcomeMult, h]

open scoped Classical in
/-- **The tree system at an outlet**: `T(s)(x, x) = 1` and `T(s)(x, ℴ) = 0` for `ℴ ≠ x`. -/
theorem generatingMap_outcomeTable_outlet {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .outlet)
    (s : 𝔠.OutcomePair → ℝ≥0∞) :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R = if R.1.2 = some R.1.1 then 1 else 0 := by
  rw [generatingMap_outcomeTable_apply]
  simp [outcomeWeight, outcomeMult, h]

open scoped Classical in
/-- **The tree system at a call vertex** `c`, with `𝔯` the routine of `il(c)`:
`T(s)(c, ℴ) = [ℴ = nr]·s(il(c), nr) + Σ_{x′ ∈ ol(𝔯)} s(il(c), x′)·s(rv(c, x′), ℴ)`. -/
theorem generatingMap_outcomeTable_call {R : 𝔠.OutcomePair} (h : 𝔠.kind R.1.1 = .call)
    (s : 𝔠.OutcomePair → ℝ≥0∞) :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
      (if R.1.2 = none then s (𝔠.pair (𝔠.inlet R.1.1) none) else 0) +
        ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)),
          s (𝔠.pair (𝔠.inlet R.1.1) (some x.1)) * s (𝔠.pair (𝔠.returnVertex R.1.1 x.1) R.1.2) := by
  rw [generatingMap_outcomeTable_apply, tsum_subtype (𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)))
    (fun w => s (𝔠.pair (𝔠.inlet R.1.1) (some w)) * s (𝔠.pair (𝔠.returnVertex R.1.1 w) R.1.2))]
  congr 1
  · by_cases ho : R.1.2 = none
    · simp [outcomeWeight, outcomeMult, h, ho]
    · simp [outcomeWeight, outcomeMult, h, ho]
  · refine tsum_congr fun w => ?_
    simp only [outcomeWeight, outcomeMult, h, prod_single_add_single, Set.indicator]
    split_ifs <;> simp

/-! ### The outlet probabilities sum to at most one -/

/-- The outlet sums of a vector are at most one: `Σ_{x ∈ ol(ro(v))} s(v, x) ≤ 1` at every
vertex. -/
def OutletSumsLeOne (s : 𝔠.OutcomePair → ℝ≥0∞) : Prop :=
  ∀ v, ∑' x : 𝔠.outlets (𝔠.routine v), s (𝔠.pair v (some x.1)) ≤ 1

omit [Countable V] in
theorem tsum_outlets_congr_routine {v w : V} (h : 𝔠.routine w = 𝔠.routine v)
    (s : 𝔠.OutcomePair → ℝ≥0∞) :
    ∑' x : 𝔠.outlets (𝔠.routine v), s (𝔠.pair w (some x.1)) =
      ∑' x : 𝔠.outlets (𝔠.routine w), s (𝔠.pair w (some x.1)) := by
  rw [h]

/-- **One step of the tree system keeps the outlet sums at most one.** -/
theorem outletSumsLeOne_generatingMap {s : 𝔠.OutcomePair → ℝ≥0∞} (hs : OutletSumsLeOne s) :
    OutletSumsLeOne (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s) := by
  classical
  intro v
  rcases hk : 𝔠.kind v
  · -- an outlet
    have hv : v ∈ 𝔠.outlets (𝔠.routine v) := ⟨hk, rfl⟩
    have hT : ∀ x : 𝔠.outlets (𝔠.routine v),
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s (𝔠.pair v (some x.1)) =
          if x = ⟨v, hv⟩ then 1 else 0 := fun x => by
      rw [generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some x.2]
      simp [Subtype.ext_iff]
    rw [tsum_congr hT, tsum_ite_eq]
  · -- an ordinary vertex
    have hT : ∀ x : 𝔠.outlets (𝔠.routine v),
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s (𝔠.pair v (some x.1)) =
          ∑' w, 𝔠.transition v w * s (𝔠.pair w (some x.1)) := fun x => by
      rw [generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some x.2]
    rw [tsum_congr hT, ENNReal.tsum_comm]
    calc ∑' w, ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.transition v w * s (𝔠.pair w (some x.1))
        ≤ ∑' w, 𝔠.transition v w * 1 := ENNReal.tsum_le_tsum fun w => by
          rw [ENNReal.tsum_mul_left]
          by_cases hw : 𝔠.transition v w = 0
          · simp [hw]
          · gcongr
            rw [tsum_outlets_congr_routine (𝔠.transition_routine v hk w hw)]
            exact hs w
      _ = 1 := by simp
  · -- a call vertex
    have hT : ∀ x : 𝔠.outlets (𝔠.routine v),
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s (𝔠.pair v (some x.1)) =
          ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet v)),
            s (𝔠.pair (𝔠.inlet v) (some x'.1)) *
              s (𝔠.pair (𝔠.returnVertex v x'.1) (some x.1)) := fun x => by
      classical
      rw [generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some x.2]
      simp
    rw [tsum_congr hT, ENNReal.tsum_comm]
    calc ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet v)), ∑' x : 𝔠.outlets (𝔠.routine v),
          s (𝔠.pair (𝔠.inlet v) (some x'.1)) * s (𝔠.pair (𝔠.returnVertex v x'.1) (some x.1))
        ≤ ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet v)), s (𝔠.pair (𝔠.inlet v) (some x'.1)) * 1 :=
          ENNReal.tsum_le_tsum fun x' => by
            rw [ENNReal.tsum_mul_left]
            gcongr
            rw [tsum_outlets_congr_routine (routine_returnVertex hk x'.2)]
            exact hs _
      _ ≤ 1 := by simpa using hs (𝔠.inlet v)

/-- The iterates of the tree system from zero keep the outlet sums at most one. -/
theorem outletSumsLeOne_iterate (n : ℕ) :
    OutletSumsLeOne ((𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0) := by
  induction n with
  | zero => intro v; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact outletSumsLeOne_generatingMap ih

/-- **The outlet probabilities of a vertex sum to at most one**: `Σ_{x ∈ ol(ro(v))} ot(v, x) ≤ 1`
for every vertex `v`, so `ot(v, nr) ∈ [0, 1]`. -/
theorem tsum_outcomeTotal_le_one (v : V) :
    ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) ≤ 1 := by
  have hmono : Monotone fun n : ℕ => (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 :=
    Monotone.monotone_iterate_of_le_map (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable).monotone
      zero_le
  simp_rw [outcomeTotal, extinctionVector_apply_eq_iSup]
  rw [ENNReal.tsum_iSup_of_monotone (f := fun (x : 𝔠.outlets (𝔠.routine v)) (n : ℕ) =>
    (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 (𝔠.pair v (some x.1)))
    fun x => fun m n hmn => hmono hmn _]
  exact iSup_le fun n => outletSumsLeOne_iterate n v

/-- Every outlet probability is at most one. -/
theorem outcomeTotal_pair_le_one {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.outcomeTotal (𝔠.pair v (some x)) ≤ 1 :=
  (ENNReal.le_tsum (⟨x, hx⟩ : 𝔠.outlets (𝔠.routine v))).trans (tsum_outcomeTotal_le_one v)

/-- At a pair of the outlet part the outcome probability is the tree total. -/
theorem outcomeProb_pair_some {v x : V} (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.outcomeProb (𝔠.pair v (some x)) = 𝔠.outcomeTotal (𝔠.pair v (some x)) :=
  outcomeProb_some (pair_snd_some hx)

/-- At a no-return pair the outcome probability is one minus the outlet probabilities. -/
theorem outcomeProb_pair_none (v : V) :
    𝔠.outcomeProb (𝔠.pair v none) =
      1 - ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) := by
  rw [outcomeProb_none (by simp), pair_fst]

/-- **The outcome probabilities are at most one.** -/
theorem outcomeProb_le_one (R : 𝔠.OutcomePair) : 𝔠.outcomeProb R ≤ 1 := by
  cases hR : R.1.2 with
  | none => rw [outcomeProb_none hR]; exact tsub_le_self
  | some x =>
    rw [outcomeProb_some hR, ← pair_val R, hR]
    have hx : x ∈ 𝔠.outlets (𝔠.routine R.1.1) := by
      have := R.2; rw [hR] at this; exact this
    exact outcomeTotal_pair_le_one hx

theorem outcomeProb_ne_top (R : 𝔠.OutcomePair) : 𝔠.outcomeProb R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outcomeProb_le_one R)

/-! ### The least solution vanishes at no return -/

/-- **Every production of positive weight at a no-return pair references a no-return pair.** -/
theorem exists_noReturn_mem_mult {R : 𝔠.OutcomePair} (hR : R.1.2 = none)
    (p : 𝔠.outcomeSkeleton.Production R) (hp : 𝔠.outcomeTable R p ≠ 0) :
    ∃ S : 𝔠.OutcomePair, S.1.2 = none ∧ 𝔠.outcomeSkeleton.mult R p S ≠ 0 := by
  rcases hk : 𝔠.kind R.1.1
  · rw [(outcomeTable_outlet hk p).2.2, hR] at hp
    simp at hp
  · obtain ⟨w, -, -, -, hb⟩ := outcomeTable_ordinary hk p
    rw [hR] at hb
    exact ⟨𝔠.pair w none, by simp, by rw [hb]; simp⟩
  · cases hpc : p.1 with
    | none =>
      rcases outcomeTable_call_none hk p hpc with h | h
      · exact ⟨𝔠.pair (𝔠.inlet R.1.1) none, by simp, by rw [h.2.2]; simp⟩
      · exact absurd h.2.2.1 hp
    | some x =>
      obtain ⟨-, -, hb⟩ := outcomeTable_call_some hk p hpc
      rw [hR] at hb
      refine ⟨𝔠.pair (𝔠.returnVertex R.1.1 x) none, by simp, ?_⟩
      rw [hb, Finsupp.add_apply, Finsupp.single_eq_same]
      exact Nat.add_one_ne_zero _

/-- Every finished derivation from a no-return pair has weight zero. -/
theorem derivMass_outcomeTable_noReturn {R : 𝔠.OutcomePair}
    (τ : 𝔠.outcomeSkeleton.Derivation R) (hR : R.1.2 = none) :
    𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ = 0 := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node]
    by_cases hp : 𝔠.outcomeTable R p = 0
    · rw [hp, zero_mul]
    · obtain ⟨S, hS, hb⟩ := exists_noReturn_mem_mult hR p hp
      rw [Finset.prod_eq_zero (i := S) (Finsupp.mem_support_iff.2 hb)
        (Finset.prod_eq_zero (i := ⟨0, Nat.pos_of_ne_zero hb⟩) (Finset.mem_univ _)
          (ih S _ hS)), mul_zero]

/-- **The least solution of the outcome table is zero at every no-return pair.** -/
theorem outcomeTotal_noReturn {R : 𝔠.OutcomePair} (hR : R.1.2 = none) :
    𝔠.outcomeTotal R = 0 := by
  rw [outcomeTotal, ← tsum_derivMass]
  simp [derivMass_outcomeTable_noReturn _ hR]

/-! ### The equations at the least solution -/

theorem outcomeTotal_eq_generatingMap (R : 𝔠.OutcomePair) :
    𝔠.outcomeTotal R = 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal R :=
  (congrFun (generatingMap_extinctionVector (G := 𝔠.outcomeSkeleton) 𝔠.outcomeTable) R).symm

/-- At an ordinary vertex `v`, for an outlet `x` of its routine:
`ot(v, x) = Σ_{v′} tr(v, v′)·ot(v′, x)`. -/
theorem outcomeTotal_pair_ordinary {v x : V} (hk : 𝔠.kind v = .ordinary)
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.outcomeTotal (𝔠.pair v (some x)) =
      ∑' w, 𝔠.transition v w * 𝔠.outcomeTotal (𝔠.pair w (some x)) := by
  rw [outcomeTotal_eq_generatingMap,
    generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk),
    pair_fst, pair_snd_some hx]

/-- At an outlet: `ot(x, x) = 1`. -/
theorem outcomeTotal_pair_self {x : V} (hk : 𝔠.kind x = .outlet) :
    𝔠.outcomeTotal (𝔠.pair x (some x)) = 1 := by
  classical
  have hx : x ∈ 𝔠.outlets (𝔠.routine x) := ⟨hk, rfl⟩
  rw [outcomeTotal_eq_generatingMap, generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk),
    pair_fst, pair_snd_some hx, if_pos rfl]

/-- At a call vertex `c`, for an outlet `x` of its routine:
`ot(c, x) = Σ_{x′} ot(il(c), x′)·ot(rv(c, x′), x)`. -/
theorem outcomeTotal_pair_call {c x : V} (hk : 𝔠.kind c = .call)
    (hx : x ∈ 𝔠.outlets (𝔠.routine c)) :
    𝔠.outcomeTotal (𝔠.pair c (some x)) =
      ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
        𝔠.outcomeTotal (𝔠.pair (𝔠.inlet c) (some x'.1)) *
          𝔠.outcomeTotal (𝔠.pair (𝔠.returnVertex c x'.1) (some x)) := by
  classical
  rw [outcomeTotal_eq_generatingMap, generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk),
    pair_fst, pair_snd_some hx]
  simp

/-! ### The no-return probabilities -/

/-- **The no-return probability and the outlet probabilities of a vertex sum to one**:
`ot(v, nr) + Σ_{x ∈ ol(ro(v))} ot(v, x) = 1`. -/
theorem outcomeProb_pair_none_add_tsum_eq_one (v : V) :
    𝔠.outcomeProb (𝔠.pair v none) +
      ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) = 1 := by
  rw [outcomeProb_pair_none, tsub_add_cancel_of_le (tsum_outcomeTotal_le_one v)]

/-- **No return at an ordinary vertex**: `ot(v, nr) = Σ_{v′} tr(v, v′)·ot(v′, nr)`. -/
theorem outcomeProb_noReturn_ordinary {v : V} (hk : 𝔠.kind v = .ordinary) :
    𝔠.outcomeProb (𝔠.pair v none) =
      ∑' w, 𝔠.transition v w * 𝔠.outcomeProb (𝔠.pair w none) := by
  set a : V → ℝ≥0∞ := fun w =>
    ∑' x : 𝔠.outlets (𝔠.routine w), 𝔠.outcomeTotal (𝔠.pair w (some x.1)) with ha
  have ha1 : ∀ w, a w ≤ 1 := fun w => tsum_outcomeTotal_le_one w
  have hsum : a v = ∑' w, 𝔠.transition v w * a w := by
    simp only [ha]
    rw [tsum_congr fun x : 𝔠.outlets (𝔠.routine v) => outcomeTotal_pair_ordinary hk x.2,
      ENNReal.tsum_comm]
    refine tsum_congr fun w => ?_
    rw [ENNReal.tsum_mul_left]
    by_cases hw : 𝔠.transition v w = 0
    · simp [hw]
    · rw [tsum_outlets_congr_routine (𝔠.transition_routine v hk w hw)]
  have hle : ∑' w, 𝔠.transition v w * a w ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' w, 𝔠.transition v w * a w ≤ ∑' w, 𝔠.transition v w :=
          ENNReal.tsum_le_tsum fun w => mul_le_of_le_one_right' (ha1 w)
      _ = 1 := (𝔠.transition v).tsum_coe
  have hadd : ∑' w, 𝔠.transition v w * (1 - a w) + ∑' w, 𝔠.transition v w * a w = 1 := by
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add, tsub_add_cancel_of_le (ha1 _), mul_one]
    exact (𝔠.transition v).tsum_coe
  rw [outcomeProb_pair_none]
  simp_rw [outcomeProb_pair_none]
  change 1 - a v = _
  rw [hsum, ENNReal.eq_sub_of_add_eq hle hadd]

/-- **No return at an outlet**: `ot(x, nr) = 0`. -/
theorem outcomeProb_noReturn_outlet {x : V} (hk : 𝔠.kind x = .outlet) :
    𝔠.outcomeProb (𝔠.pair x none) = 0 := by
  have hx : x ∈ 𝔠.outlets (𝔠.routine x) := ⟨hk, rfl⟩
  rw [outcomeProb_pair_none, tsum_eq_single (⟨x, hx⟩ : 𝔠.outlets (𝔠.routine x)),
    outcomeTotal_pair_self hk, tsub_self]
  intro y hy
  have hyx : y.1 ≠ x := fun h => hy (Subtype.ext h)
  refine outcomeTotal_outlet_of_ne (by rw [pair_fst]; exact hk) ?_
  rw [pair_fst, pair_snd_some y.2]
  exact fun h => hyx (Option.some_injective _ h)

/-- **No return at a call vertex**:
`ot(c, nr) = ot(il(c), nr) + Σ_{x′} ot(il(c), x′)·ot(rv(c, x′), nr)`. -/
theorem outcomeProb_noReturn_call {c : V} (hk : 𝔠.kind c = .call) :
    𝔠.outcomeProb (𝔠.pair c none) =
      𝔠.outcomeProb (𝔠.pair (𝔠.inlet c) none) +
        ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
          𝔠.outcomeProb (𝔠.pair (𝔠.inlet c) (some x'.1)) *
            𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex c x'.1) none) := by
  set z : 𝔠.outlets (𝔠.routine (𝔠.inlet c)) → ℝ≥0∞ := fun x' =>
    𝔠.outcomeTotal (𝔠.pair (𝔠.inlet c) (some x'.1)) with hz
  set b : 𝔠.outlets (𝔠.routine (𝔠.inlet c)) → ℝ≥0∞ := fun x' =>
    ∑' x : 𝔠.outlets (𝔠.routine (𝔠.returnVertex c x'.1)),
      𝔠.outcomeTotal (𝔠.pair (𝔠.returnVertex c x'.1) (some x.1)) with hb
  have hb1 : ∀ x', b x' ≤ 1 := fun x' => tsum_outcomeTotal_le_one _
  have hA : ∑' x', z x' ≤ 1 := tsum_outcomeTotal_le_one (𝔠.inlet c)
  have hsum : ∑' x : 𝔠.outlets (𝔠.routine c), 𝔠.outcomeTotal (𝔠.pair c (some x.1)) =
      ∑' x', z x' * b x' := by
    rw [tsum_congr fun x : 𝔠.outlets (𝔠.routine c) => outcomeTotal_pair_call hk x.2,
      ENNReal.tsum_comm]
    refine tsum_congr fun x' => ?_
    rw [ENNReal.tsum_mul_left, hb, tsum_outlets_congr_routine (routine_returnVertex hk x'.2)]
  have hBA : ∑' x', z x' * b x' ≤ ∑' x', z x' :=
    ENNReal.tsum_le_tsum fun x' => mul_le_of_le_one_right' (hb1 x')
  have hBtop : ∑' x', z x' * b x' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hBA.trans hA)
  have hadd : ∑' x', z x' * (1 - b x') + ∑' x', z x' * b x' = ∑' x', z x' := by
    rw [← ENNReal.tsum_add]
    simp_rw [← mul_add, tsub_add_cancel_of_le (hb1 _), mul_one]
  have hterm : ∀ x' : 𝔠.outlets (𝔠.routine (𝔠.inlet c)),
      𝔠.outcomeProb (𝔠.pair (𝔠.inlet c) (some x'.1)) *
        𝔠.outcomeProb (𝔠.pair (𝔠.returnVertex c x'.1) none) = z x' * (1 - b x') := fun x' => by
    rw [outcomeProb_pair_some x'.2, outcomeProb_pair_none]
  rw [tsum_congr hterm, ENNReal.eq_sub_of_add_eq hBtop hadd, outcomeProb_pair_none,
    outcomeProb_pair_none, hsum, tsub_add_tsub_cancel hA hBA]

/-- **The outcome probabilities are a fixed point of the tree system of the outcome table.** -/
theorem generatingMap_outcomeProb :
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeProb = 𝔠.outcomeProb := by
  classical
  funext R
  rw [← pair_val R]
  set v := R.1.1
  cases hR : R.1.2 with
  | none =>
    rcases hk : 𝔠.kind v
    · rw [generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_of_isOutcome (𝔠 := 𝔠) (o := none) trivial, outcomeProb_noReturn_outlet hk]
      simp
    · rw [generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_of_isOutcome (𝔠 := 𝔠) (o := none) trivial, outcomeProb_noReturn_ordinary hk]
    · rw [generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_of_isOutcome (𝔠 := 𝔠) (o := none) trivial, outcomeProb_noReturn_call hk,
        if_pos rfl]
  | some x =>
    have hx : x ∈ 𝔠.outlets (𝔠.routine v) := by
      have := R.2; rw [hR] at this; exact this
    rw [outcomeProb_pair_some hx, outcomeTotal_eq_generatingMap]
    rcases hk : 𝔠.kind v
    · rw [generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk),
        generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk)]
    · rw [generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk),
        generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hx]
      refine tsum_congr fun w => ?_
      by_cases hw : 𝔠.transition v w = 0
      · simp [hw]
      · rw [outcomeProb_pair_some (by rw [𝔠.transition_routine v hk w hw]; exact hx)]
    · rw [generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk),
        generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hx]
      simp only [reduceCtorEq, if_false, zero_add]
      refine tsum_congr fun x' => ?_
      rw [outcomeProb_pair_some x'.2,
        outcomeProb_pair_some (by rw [routine_returnVertex hk x'.2]; exact hx)]

/-! ### The outcome law -/

variable (𝔠) in
/-- **The outcome law** `Q^oc` of a chain: the conditioned law of the outcome table at the outcome
probabilities, `ω^oc(p)·Π_S ot(S)^{c_p(S)}/ot(R)`, on the system of the pairs with `ot > 0`; read,
never installed. -/
def outcomeLaw :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeProb R}).ProperLaw :=
  𝔠.outcomeSkeleton.tableConditionedLawOn 𝔠.outcomeTable 𝔠.outcomeProb generatingMap_outcomeProb
    outcomeProb_ne_top

/-- The rows of the outcome law are the rows of the outcome table conditioned by `ot`. -/
theorem outcomeLaw_rows (R : {R | 0 < 𝔠.outcomeProb R}) (p : 𝔠.outcomeSkeleton.Production R.1) :
    𝔠.outcomeLaw.rows R p =
      𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable 𝔠.outcomeProb R.1 p :=
  rfl

/-! ### Several outlets: the outcome probabilities together -/

/-- **The outcome table's tree system is the chain's system of equations**, at any vector: at an
ordinary vertex `s(v, ℴ) = Σ_{v′} tr(v, v′)·s(v′, ℴ)`; at an outlet `s(x, x) = 1` and
`s(x, ℴ) = 0` for `ℴ ≠ x`; at a call vertex
`s(c, ℴ) = [ℴ = nr]·s(il(c), nr) + Σ_{x′} s(il(c), x′)·s(rv(c, x′), ℴ)`. -/
theorem generatingMap_outcomeTable_eq_equations (s : 𝔠.OutcomePair → ℝ≥0∞) :
    (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .ordinary →
      𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
        ∑' w : V, 𝔠.transition R.1.1 w * s (𝔠.pair w R.1.2)) ∧
    (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .outlet →
      𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
        open scoped Classical in if R.1.2 = some R.1.1 then 1 else 0) ∧
    (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .call →
      𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
        (open scoped Classical in
          if R.1.2 = none then s (𝔠.pair (𝔠.inlet R.1.1) none) else 0) +
          ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)),
            s (𝔠.pair (𝔠.inlet R.1.1) (some x.1)) *
              s (𝔠.pair (𝔠.returnVertex R.1.1 x.1) R.1.2)) :=
  ⟨fun _ h => generatingMap_outcomeTable_ordinary h s,
    fun _ h => generatingMap_outcomeTable_outlet h s,
    fun _ h => generatingMap_outcomeTable_call h s⟩

/-- **The outcome probabilities**, all facts together: the tree system of the outcome table is the
chain's system of equations; its least solution `Z_{ω^oc}` (below every supersolution in
`[0, ∞]`) is the limit of the iterates from zero and the sum over the finished derivations from a
pair of the products of their weights, the `n`-th iterate summing over those of height at most
`n`; it is the outcome probability on the outlet part and zero at every no-return pair; the
outlet probabilities of every vertex sum to at most one, so every outcome probability lies in
`[0, 1]`. -/
theorem outcomeProb_equations :
    (∀ s : 𝔠.OutcomePair → ℝ≥0∞,
      (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .ordinary →
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
          ∑' w : V, 𝔠.transition R.1.1 w * s (𝔠.pair w R.1.2)) ∧
      (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .outlet →
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
          open scoped Classical in if R.1.2 = some R.1.1 then 1 else 0) ∧
      (∀ R : 𝔠.OutcomePair, 𝔠.kind R.1.1 = .call →
        𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s R =
          (open scoped Classical in
            if R.1.2 = none then s (𝔠.pair (𝔠.inlet R.1.1) none) else 0) +
            ∑' x : 𝔠.outlets (𝔠.routine (𝔠.inlet R.1.1)),
              s (𝔠.pair (𝔠.inlet R.1.1) (some x.1)) *
                s (𝔠.pair (𝔠.returnVertex R.1.1 x.1) R.1.2))) ∧
    𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable 𝔠.outcomeTotal = 𝔠.outcomeTotal ∧
    (∀ s, 𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable s ≤ s → 𝔠.outcomeTotal ≤ s) ∧
    (∀ R, Tendsto (fun n => (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 R) atTop
      (𝓝 (𝔠.outcomeTotal R))) ∧
    (∀ R, ∑' τ : 𝔠.outcomeSkeleton.Derivation R, 𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ =
      𝔠.outcomeTotal R) ∧
    (∀ n R, ∑' τ : 𝔠.outcomeSkeleton.Derivation R,
      (if τ.height ≤ n then 𝔠.outcomeSkeleton.derivMass 𝔠.outcomeTable τ else 0) =
        (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 R) ∧
    (∀ R x, R.1.2 = some x → 𝔠.outcomeProb R = 𝔠.outcomeTotal R) ∧
    (∀ R : 𝔠.OutcomePair, R.1.2 = none → 𝔠.outcomeTotal R = 0) ∧
    (∀ v, ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) ≤ 1) ∧
    ∀ R, 𝔠.outcomeProb R ≤ 1 := by
  refine ⟨generatingMap_outcomeTable_eq_equations,
    generatingMap_extinctionVector _, fun s hs => extinctionVector_le_of_generatingMap_le hs,
    fun R => ?_, tsum_derivMass _, tsum_ite_height_le_derivMass _,
    fun R x h => outcomeProb_some h, fun R h => outcomeTotal_noReturn h,
    tsum_outcomeTotal_le_one, outcomeProb_le_one⟩
  rw [outcomeTotal, extinctionVector_apply_eq_iSup]
  exact tendsto_atTop_iSup fun m n hmn => Monotone.monotone_iterate_of_le_map
    (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable).monotone zero_le hmn R

/-! ### Several outlets: the chain conditioned on its outlet -/

/-- A pair has positive tree total exactly when it is in the outlet part and its outcome
probability is positive. -/
theorem outcomeTotal_pos_iff (R : 𝔠.OutcomePair) :
    0 < 𝔠.outcomeTotal R ↔ R.1.2 ≠ none ∧ 0 < 𝔠.outcomeProb R := by
  cases hR : R.1.2 with
  | none => simp [outcomeTotal_noReturn hR]
  | some x => simp [outcomeProb_some hR]

variable (𝔠) in
/-- **The chain conditioned on its outlet**: the conditioned law of the outcome table at its least
solution `Z_{ω^oc}`, on the pairs of the outlet part with `ot > 0`; read, never installed. -/
def outletConditionedLaw :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).ProperLaw :=
  𝔠.outcomeSkeleton.tableConditionedLawOn 𝔠.outcomeTable 𝔠.outcomeTotal
    (generatingMap_extinctionVector _) fun R => ne_top_of_le_ne_top ENNReal.one_ne_top
      (by
        cases hR : R.1.2 with
        | none => rw [outcomeTotal_noReturn hR]; exact zero_le
        | some x => rw [← outcomeProb_some hR]; exact outcomeProb_le_one R)

theorem outletConditionedLaw_rows (R : {R | 0 < 𝔠.outcomeTotal R})
    (p : 𝔠.outcomeSkeleton.Production R.1) :
    𝔠.outletConditionedLaw.rows R p =
      𝔠.outcomeSkeleton.fixedPointDualRows 𝔠.outcomeTable 𝔠.outcomeTotal R.1 p := rfl

/-- **Conditioned on its outlet**, all facts together: on the pairs of the outlet part with
`ot > 0`, the conditioned rows of the outcome table at `ot` are a law, positive exactly where the
weight read there is; a finished derivation from `(v, x)` has mass `Π_{u∈τ} ω^oc(p_u)/ot(v, x)`;
these masses sum to one; the law finishes; and it is the named law of the outcome table read on
that sub-skeleton. -/
theorem outletConditionedLaw_spec :
    (∀ R : 𝔠.OutcomePair, 0 < 𝔠.outcomeTotal R ↔ R.1.2 ≠ none ∧ 0 < 𝔠.outcomeProb R) ∧
    (∀ R p, 0 < 𝔠.outletConditionedLaw.rows R p ↔
      𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R} R p ≠ 0) ∧
    (∀ R (τ : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).Derivation R),
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).derivMass
          𝔠.outletConditionedLaw.rows τ =
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).derivMass
          (𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R}) τ /
          𝔠.outcomeProb R.1) ∧
    (∀ R, ∑' τ : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).Derivation R,
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).derivMass
        𝔠.outletConditionedLaw.rows τ = 1) ∧
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).IsFinishing
      𝔠.outletConditionedLaw.rows ∧
    ∃ h0 htop, 𝔠.outletConditionedLaw =
      (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).namedLaw
        (𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R}) h0 htop := by
  have hot : ∀ R : {R | 0 < 𝔠.outcomeTotal R}, 𝔠.outcomeProb R.1 = 𝔠.outcomeTotal R.1 := by
    intro R
    obtain ⟨hne, -⟩ := (outcomeTotal_pos_iff R.1).1 R.2
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    exact outcomeProb_some hx
  refine ⟨outcomeTotal_pos_iff, fun R p =>
    tableConditionedLawOn_rows_pos_iff (G := 𝔠.outcomeSkeleton) (ω := 𝔠.outcomeTable) _ _ R p,
    fun R τ => ?_, fun R => ?_, isFinishing_tableConditionedLawOn_extinctionVector _,
    _, _, tableConditionedLawOn_extinctionVector_eq_namedLaw _⟩
  · rw [hot]; exact derivMass_tableConditionedLawOn _ _ τ
  · refine (tsum_derivMass_tableConditionedLawOn (G := 𝔠.outcomeSkeleton)
      (ω := 𝔠.outcomeTable) _ _ R).trans ?_
    rw [extinctionVector_cutTable_extinctionVector, ENNReal.div_self R.2.ne']
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hot]; exact outcomeProb_le_one _)

/-- **Time and reward conditioned on the outlet**: under the chain conditioned on its outlet, from
`(v, x)` the expected charge at any charge `γ` is the weighted accumulated charge over the finished
derivations divided by `ot(v, x)`, and the expected size is the weighted size divided by
`ot(v, x)`, finite or not. -/
theorem outletConditionedLaw_expectedCharge
    (γ : ∀ R, (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).Production R →
      ℝ≥0) (R : {R | 0 < 𝔠.outcomeTotal R}) :
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedCharge γ
        𝔠.outletConditionedLaw.rows R =
      (∑' τ : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).Derivation R,
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).derivMass
          (𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R}) τ *
            τ.accumulatedCharge γ) / 𝔠.outcomeProb R.1 ∧
    (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).expectedSize
        𝔠.outletConditionedLaw.rows R =
      (∑' τ : (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).Derivation R,
        (𝔠.outcomeSkeleton.componentSkeleton {R | 0 < 𝔠.outcomeTotal R}).derivMass
          (𝔠.outcomeSkeleton.cutTable 𝔠.outcomeTable {R | 0 < 𝔠.outcomeTotal R}) τ *
            τ.nodeCount) / 𝔠.outcomeProb R.1 := by
  have hot : 𝔠.outcomeProb R.1 = 𝔠.outcomeTotal R.1 := by
    obtain ⟨hne, -⟩ := (outcomeTotal_pos_iff R.1).1 R.2
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    exact outcomeProb_some hx
  rw [hot]
  exact ⟨expectedCharge_tableConditionedLawOn_extinctionVector γ _ R,
    expectedSize_tableConditionedLawOn_extinctionVector _ R⟩

section OutcomeStep

variable {𝔡 : RecursiveMarkovChain V Rt}

/-- A series over the productions of a pair of the outcome skeleton of the weight times a function
of the production's name is the term at `none` plus the series over `some w`. -/
theorem tsum_outcomeProduction_eq (R : 𝔡.OutcomePair) (F : Option V → ℝ≥0∞) :
    ∑' p : 𝔡.outcomeSkeleton.Production R, 𝔡.outcomeWeight R.1.1 R.1.2 p.1 * F p.1 =
      𝔡.outcomeWeight R.1.1 R.1.2 none * F none +
        ∑' w : V, 𝔡.outcomeWeight R.1.1 R.1.2 (some w) * F (some w) := by
  classical
  set f : Option V → ℝ≥0∞ := fun t => 𝔡.outcomeWeight R.1.1 R.1.2 t * F t with hf
  have h1 : ∑' p : 𝔡.outcomeSkeleton.Production R, f p.1 = ∑' t, f t := by
    refine tsum_subtype_eq_of_support_subset (f := f)
      (s := {t | 𝔡.IsOutcomeStep R.1.1 R.1.2 t}) ?_
    intro t ht
    by_contra h
    exact ht (by simp [hf, outcomeWeight_eq_zero_of_not_isOutcomeStep h])
  have h2 : ∑' t, f t = f none + ∑' w, f (some w) := by
    rw [ENNReal.tsum_eq_add_tsum_ite none]
    congr 1
    have key := (Option.some_injective V).tsum_eq (f := fun t => if t = none then 0 else f t)
      (by
        intro t ht
        cases t with
        | none => simp at ht
        | some w => exact ⟨w, rfl⟩)
    simp only [reduceCtorEq, if_false] at key
    convert key.symm
  exact h1.trans h2

end OutcomeStep

end RecursiveMarkovChain

end PricedGrammars
