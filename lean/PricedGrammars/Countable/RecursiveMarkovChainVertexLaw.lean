/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.TreeTransform
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.FixedPointConditionedLawOn
public import PricedGrammars.Countable.RecursiveMarkovChain
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.FixedPointTreeLaw
import PricedGrammars.Countable.RecursiveMarkovChainOutcomes

/-!
# A recursive Markov chain with at most one outlet per routine is a law on a skeleton

Let every routine of a recursive Markov chain have at most one outlet. Its vertex law `Q^𝔠` is a
proper, strictly positive law on the vertex skeleton, and its tree system is the chain's system of
equations: `s(v) = Σ_{v′} tr(v, v′)·s(v′)` at an ordinary vertex, `s(x) = 1` at an outlet,
`s(c) = s(il(c))·s(rv(c, x))` at a call vertex (`s(il(c))` when the called routine has no outlet).
Its finishing probabilities `q` are the least solution in `[0, 1]^V`, the limit of the iterates from
zero, the `n`-th iterate at `v` being the probability that the tree from `v` has height at most `n`;
the tree from `v` is finite with probability `q(v)`; the expected charge and size are those of the
tree finished or not; the conditioned law at `q` is the law of the tree conditioned on finishing;
and `q(v)` is the probability `ot(v, x)` of returning by the outlet `x` of the routine of `v` in the
outcome table (zero when the routine has no outlet).

## Main results

* `RecursiveMarkovChain.generatingMap_vertexLaw_ordinary`,
  `RecursiveMarkovChain.generatingMap_vertexLaw_outlet`,
  `RecursiveMarkovChain.generatingMap_vertexLaw_call`,
  `RecursiveMarkovChain.generatingMap_vertexLaw_call_of_empty` — the tree system of the vertex law
  is the chain's system of equations (at most one outlet per routine for the call vertex).
* `RecursiveMarkovChain.generatingMap_vertexLaw_eq_equations` — the four equations together.
* `RecursiveMarkovChain.meanMatrix_vertexLaw_ordinary`,
  `RecursiveMarkovChain.meanMatrix_vertexLaw_of_not_ordinary` — the means of the vertex law.
* `RecursiveMarkovChain.vertexLaw_equations` — the least solution: the least solution in `[0, 1]^V`,
  the limit of the iterates, and the iterates as the probabilities of height at most `n`.
* `RecursiveMarkovChain.vertexLaw_expectedCharge` — the expected charge (any charge) and the
  expected size of the vertex law are the expected total charge and number of nodes of its tree,
  finished or not; `[Countable V]`.
* `RecursiveMarkovChain.vertexLaw_conditioned` — at a vertex with `q > 0` the conditioned law at
  `q` has the tree law of the vertex law conditioned on a finite tree.
* `RecursiveMarkovChain.vertexLaw_extinct` — the tree from `v` is finite with probability `q(v)`.
* `RecursiveMarkovChain.extinctionVector_vertexLaw_eq_tsum_outcomeTotal`,
  `RecursiveMarkovChain.extinctionVector_vertexLaw_eq_outcomeProb`,
  `RecursiveMarkovChain.extinctionVector_vertexLaw_eq_zero` — at most one outlet per routine,
  `q(v) = ot(v, x)` for the outlet `x` of the routine of `v`, and `q(v) = 0` when it has none.

## Modeling decisions

* **At most one outlet per routine** is the hypothesis `RecursiveMarkovChain.AtMostOneOutlet`,
  carried where the references of the call vertex's production are read.
* **The run as the tree.** The run of the chain is read as the derivation tree of the vertex law
  visited depth first. What is proved here is the law of the tree: its finiteness, heights, sizes
  and charges.
* **Height** counts nodes along a branch (a single node has height one), as the tree law does.

## Scope

* The criterion for `q(v) = 1` by the spectral radius of the mean matrix at finitely many vertices
  (`RecursiveMarkovChain.vertexLaw_returns_iff`) and its failure at countably many
  (`RecursiveMarkovChain.PassStopChainWitness.criterion_breaks`) are proved in other modules.
* No stack appears here. With at most one outlet per routine, that the tree read depth first is the
  run on stack configurations is `PricedGrammars.RecursiveMarkovChain.map_depthFirstRun_callTree`.

## References

* K. Etessami, M. Yannakakis, Recursive Markov chains, stochastic grammars, and monotone systems
  of nonlinear equations, J. ACM 56(1), 2009.

## Tags

recursive Markov chain, vertex law, tree system, finishing probabilities, tree law, outcome
probabilities
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory Filter Topology MarkedGaltonWatson

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton
open scoped CountableSkeleton.ProductionSpace

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### The tree system of the vertex law -/

/-- At an outlet or a call vertex the tree system of the vertex law reads the single production's
references. -/
theorem generatingMap_vertexLaw_of_not_ordinary {v : V} (hk : 𝔠.kind v ≠ .ordinary)
    (s : V → ℝ≥0∞) :
    𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s v =
      (𝔠.vertexMult v v).prod fun S k => s S ^ k := by
  rw [generatingMap_apply]
  change ∑' p : {v' // 𝔠.IsVertexStep v v'},
    𝔠.vertexRow v p * (𝔠.vertexMult v p.1).prod (fun S k => s S ^ k) = _
  rw [tsum_eq_single (⟨v, Or.inr ⟨hk, rfl⟩⟩ : {v' // 𝔠.IsVertexStep v v'})]
  · simp [vertexRow, hk]
  · rintro ⟨w, hw⟩ hne
    rcases hw with hw | ⟨_, rfl⟩
    · exact absurd hw.1 hk
    · exact absurd rfl hne

/-- **At an ordinary vertex** the tree system of the vertex law is `s(v) = Σ_{v′} tr(v, v′)·s(v′)`.
-/
theorem generatingMap_vertexLaw_ordinary {v : V} (hk : 𝔠.kind v = .ordinary) (s : V → ℝ≥0∞) :
    𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s v = ∑' w, 𝔠.transition v w * s w := by
  rw [generatingMap_apply]
  have h : ∀ p : 𝔠.vertexSkeleton.Production v,
      𝔠.vertexLaw.rows v p * (𝔠.vertexSkeleton.mult v p).prod (fun S k => s S ^ k) =
        𝔠.transition v p.1 * s p.1 := fun p => by
    rw [vertexLaw_rows_ordinary hk, vertexSkeleton_mult_ordinary hk, prod_single_one]
  rw [tsum_congr h]
  exact tsum_subtype_eq_of_support_subset (f := fun w => 𝔠.transition v w * s w)
    (s := {w | 𝔠.IsVertexStep v w}) fun w hw => Or.inl ⟨hk, left_ne_zero_of_mul hw⟩

/-- **At an outlet** the tree system of the vertex law is `s(x) = 1`. -/
theorem generatingMap_vertexLaw_outlet {x : V} (hk : 𝔠.kind x = .outlet) (s : V → ℝ≥0∞) :
    𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s x = 1 := by
  rw [generatingMap_vertexLaw_of_not_ordinary (by rw [hk]; decide), vertexMult]
  simp [hk]

/-- **At a call vertex** whose called routine has the outlet `x`, under at most one outlet per
routine, the tree system of the vertex law is `s(c) = s(il(c))·s(rv(c, x))`. -/
theorem generatingMap_vertexLaw_call (h1 : 𝔠.AtMostOneOutlet) {c x : V} (hk : 𝔠.kind c = .call)
    (hx : x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c))) (s : V → ℝ≥0∞) :
    𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c =
      s (𝔠.inlet c) * s (𝔠.returnVertex c x) := by
  rw [generatingMap_vertexLaw_of_not_ordinary (by rw [hk]; decide), vertexMult]
  simp only [hk]
  rw [callReturnMult_eq_of_mem h1 hx, prod_single_add_single]

/-- **At a call vertex whose called routine has no outlet** the tree system of the vertex law is
`s(c) = s(il(c))`. -/
theorem generatingMap_vertexLaw_call_of_empty {c : V} (hk : 𝔠.kind c = .call)
    (he : 𝔠.outlets (𝔠.routine (𝔠.inlet c)) = ∅) (s : V → ℝ≥0∞) :
    𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c = s (𝔠.inlet c) := by
  rw [generatingMap_vertexLaw_of_not_ordinary (by rw [hk]; decide), vertexMult]
  simp only [hk]
  rw [callReturnMult_eq_zero he, add_zero, prod_single_one]

/-- **The tree system of the vertex law is the chain's system of equations** (at most one outlet
per routine), at any vector: `s(v) = Σ_{v′} tr(v, v′)·s(v′)` at an ordinary vertex, `s(x) = 1` at
an outlet, `s(c) = s(il(c))·s(rv(c, x))` at a call vertex whose called routine has the outlet `x`,
and `s(c) = s(il(c))` when it has none. -/
theorem generatingMap_vertexLaw_eq_equations (h1 : 𝔠.AtMostOneOutlet) (s : V → ℝ≥0∞) :
    (∀ v, 𝔠.kind v = .ordinary →
      𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s v = ∑' w, 𝔠.transition v w * s w) ∧
    (∀ x, 𝔠.kind x = .outlet → 𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s x = 1) ∧
    (∀ c x, 𝔠.kind c = .call → x ∈ 𝔠.outlets (𝔠.routine (𝔠.inlet c)) →
      𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c =
        s (𝔠.inlet c) * s (𝔠.returnVertex c x)) ∧
    (∀ c, 𝔠.kind c = .call → 𝔠.outlets (𝔠.routine (𝔠.inlet c)) = ∅ →
      𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s c = s (𝔠.inlet c)) :=
  ⟨fun _ hk => generatingMap_vertexLaw_ordinary hk s,
    fun _ hk => generatingMap_vertexLaw_outlet hk s,
    fun _ _ hk hx => generatingMap_vertexLaw_call h1 hk hx s,
    fun _ hk he => generatingMap_vertexLaw_call_of_empty hk he s⟩

/-! ### The mean matrix of the vertex law -/

/-- **The means of the vertex law at an ordinary vertex** are the chain's row:
`M(v, v′) = tr(v, v′)`. -/
theorem meanMatrix_vertexLaw_ordinary {v : V} (hk : 𝔠.kind v = .ordinary) (w : V) :
    𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows v w = 𝔠.transition v w := by
  classical
  rw [meanMatrix_apply]
  have h : ∀ p : 𝔠.vertexSkeleton.Production v,
      𝔠.vertexLaw.rows v p * (𝔠.vertexSkeleton.mult v p w : ℝ≥0∞) =
        𝔠.transition v p.1 * ((Finsupp.single p.1 1 : V →₀ ℕ) w : ℝ≥0∞) := fun p => by
    rw [vertexLaw_rows_ordinary hk, vertexSkeleton_mult_ordinary hk]
  rw [tsum_congr h]
  refine (tsum_subtype_eq_of_support_subset
    (f := fun u => 𝔠.transition v u * ((Finsupp.single u 1 : V →₀ ℕ) w : ℝ≥0∞))
    (s := {u | 𝔠.IsVertexStep v u}) fun u hu => Or.inl ⟨hk, left_ne_zero_of_mul hu⟩).trans ?_
  rw [tsum_eq_single w fun u hu => by simp [hu]]
  simp

/-- **The means of the vertex law at an outlet or a call vertex** are the multiplicities of the
single reference multiset. -/
theorem meanMatrix_vertexLaw_of_not_ordinary {v : V} (hk : 𝔠.kind v ≠ .ordinary) (w : V) :
    𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows v w = 𝔠.vertexMult v v w := by
  rw [meanMatrix_apply]
  change ∑' p : {v' // 𝔠.IsVertexStep v v'},
    𝔠.vertexRow v p * (𝔠.vertexMult v p.1 w : ℝ≥0∞) = _
  rw [tsum_eq_single (⟨v, Or.inr ⟨hk, rfl⟩⟩ : {v' // 𝔠.IsVertexStep v v'})]
  · simp [vertexRow, hk]
  · rintro ⟨u, hu⟩ hne
    rcases hu with hu | ⟨_, rfl⟩
    · exact absurd hu.1 hk
    · exact absurd rfl hne

/-! ### The finishing probabilities, their iterates and heights -/

/-- **The chain's equations and their least solution**: the finishing probabilities `q` of the
vertex law are the least solution of its tree system in `[0, 1]^V`, the limit of the iterates from
zero, and the `n`-th iterate at `v` is the probability that the tree from `v` has height at most
`n`. -/
theorem vertexLaw_equations :
    IsLeast {s | s ≤ 1 ∧ 𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows s = s}
        (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows) ∧
      (∀ v, Tendsto (fun n => (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0 v) atTop
        (𝓝 (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v))) ∧
      ∀ n v, 𝔠.vertexLaw.productionArrayLaw {ω | generation 𝔠.vertexSkeleton.mult n v ω = ∅} =
        (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0 v := by
  refine ⟨isLeast_extinctionVector _, fun v => ?_, fun n v => ?_⟩
  · rw [extinctionVector_apply_eq_iSup]
    refine tendsto_atTop_iSup fun m n hmn => ?_
    exact Monotone.monotone_iterate_of_le_map
      (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows).monotone zero_le hmn v
  · rw [productionArrayLaw_generation_eq_empty, heightMass_eq_iterate]

/-! ### Time and reward; the tree conditioned on finishing; finishing -/

/-- **Time and reward**: for a charge `γ`, the expected charge of the vertex law at `v` is the
expected charge summed over the tree from `v`, finished or not; at the unit charge, the expected
size is the expected number of nodes of the tree. -/
theorem vertexLaw_expectedCharge (γ : ∀ v, 𝔠.vertexSkeleton.Production v → ℝ≥0) (v : V) :
    ∫⁻ ω, ∑' n : ℕ, ∑ u ∈ generation 𝔠.vertexSkeleton.mult n v ω,
        (γ (typeAt v u) (markAt v ω u) : ℝ≥0∞) ∂𝔠.vertexLaw.productionArrayLaw =
      𝔠.vertexSkeleton.expectedCharge γ 𝔠.vertexLaw.rows v ∧
    ∫⁻ ω, ∑' n : ℕ, ((generation 𝔠.vertexSkeleton.mult n v ω).card : ℝ≥0∞)
        ∂𝔠.vertexLaw.productionArrayLaw =
      𝔠.vertexSkeleton.expectedSize 𝔠.vertexLaw.rows v :=
  ⟨lintegral_tsum_sum_generation_charge _ γ v, lintegral_tsum_card_generation _ v⟩

/-- **Conditioned on returning**: at a vertex `v` where the finishing probability `q(v)` of the
vertex law is positive, the conditioned law of the vertex law at `q`, on the vertices with `q > 0`,
has the tree law of the vertex law conditioned on a finite tree. -/
theorem vertexLaw_conditioned
    (v : {v | 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v}) :
    ((𝔠.vertexLaw.fixedPointConditionedLawOn (𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows)
      (isTreeSystemFixedPoint_extinctionVector 𝔠.vertexLaw)).treeLaw v).map
        (extendTree {v | 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v}) =
      (ProbabilityTheory.cond 𝔠.vertexLaw.productionArrayLaw
        (Extinct 𝔠.vertexSkeleton.mult v.1)).map (tree 𝔠.vertexSkeleton.mult v.1) :=
  𝔠.vertexLaw.map_extendTree_treeLaw_extinctionVector_eq_cond v

/-- **The tree of the vertex law from `v` is finite with probability `q(v)`**, the finishing
probability of the vertex law at `v`. On this event the depth-first reading of the tree of calls
returns (`PricedGrammars.RecursiveMarkovChain.depthFirstRun_callTree_mem_returnPaths_iff`,
`PricedGrammars.RecursiveMarkovChain.callTree_mem_range_iff`). -/
theorem vertexLaw_extinct (v : V) :
    𝔠.vertexLaw.productionArrayLaw (Extinct 𝔠.vertexSkeleton.mult v) =
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v :=
  productionArrayLaw_extinct _ v

/-! ### One outlet in the outcome table -/

omit [Countable V] in
theorem tsum_outlets_eq_single (h1 : 𝔠.AtMostOneOutlet) {r : Rt} {x : V}
    (hx : x ∈ 𝔠.outlets r) (f : 𝔠.outlets r → ℝ≥0∞) : ∑' y, f y = f ⟨x, hx⟩ :=
  tsum_eq_single _ fun y hy => absurd (Subtype.ext (h1 r y.2 hx)) hy

omit [Countable V] in
theorem tsum_outlets_eq_zero {r : Rt} (he : 𝔠.outlets r = ∅) (f : 𝔠.outlets r → ℝ≥0∞) :
    ∑' y, f y = 0 := by
  have : IsEmpty (𝔠.outlets r) := by rw [he]; infer_instance
  exact tsum_empty

/-- **The iterates agree**: at most one outlet per routine, the `n`-th iterate from zero of the
vertex law's tree system at `v` is the sum over the outlets `x` of the routine of `v` of the `n`-th
iterate from zero of the outcome table's tree system at `(v, x)`. -/
theorem iterate_vertexLaw_eq_tsum (h1 : 𝔠.AtMostOneOutlet) (n : ℕ) (v : V) :
    (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0 v =
      ∑' x : 𝔠.outlets (𝔠.routine v),
        (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 (𝔠.pair v (some x.1)) := by
  classical
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    set T := (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0
    set S := (𝔠.vertexSkeleton.generatingMap 𝔠.vertexLaw.rows)^[n] 0
    rcases hk : 𝔠.kind v
    · -- an outlet: both sides are one
      have hv : v ∈ 𝔠.outlets (𝔠.routine v) := ⟨hk, rfl⟩
      rw [generatingMap_vertexLaw_outlet hk, tsum_outlets_eq_single h1 hv,
        generatingMap_outcomeTable_outlet (by rw [pair_fst]; exact hk), pair_fst,
        pair_snd_some hv, if_pos rfl]
    · -- an ordinary vertex
      rw [generatingMap_vertexLaw_ordinary hk]
      simp_rw [ih]
      have hT : ∀ x : 𝔠.outlets (𝔠.routine v),
          𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable T (𝔠.pair v (some x.1)) =
            ∑' w, 𝔠.transition v w * T (𝔠.pair w (some x.1)) := fun x => by
        rw [generatingMap_outcomeTable_ordinary (by rw [pair_fst]; exact hk), pair_fst,
          pair_snd_some x.2]
      rw [tsum_congr hT, ENNReal.tsum_comm]
      refine tsum_congr fun w => ?_
      rw [ENNReal.tsum_mul_left]
      by_cases hw : 𝔠.transition v w = 0
      · simp [hw]
      · rw [tsum_outlets_congr_routine (𝔠.transition_routine v hk w hw)]
    · -- a call vertex
      have hT : ∀ x : 𝔠.outlets (𝔠.routine v),
          𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable T (𝔠.pair v (some x.1)) =
            ∑' x' : 𝔠.outlets (𝔠.routine (𝔠.inlet v)),
              T (𝔠.pair (𝔠.inlet v) (some x'.1)) *
                T (𝔠.pair (𝔠.returnVertex v x'.1) (some x.1)) := fun x => by
        rw [generatingMap_outcomeTable_call (by rw [pair_fst]; exact hk), pair_fst,
          pair_snd_some x.2]
        simp
      rw [tsum_congr hT]
      by_cases he : 𝔠.outlets (𝔠.routine (𝔠.inlet v)) = ∅
      · rw [generatingMap_vertexLaw_call_of_empty hk he, ih, tsum_outlets_eq_zero he]
        simp [tsum_outlets_eq_zero he]
      · obtain ⟨x', hx'⟩ := Set.nonempty_iff_ne_empty.2 he
        rw [generatingMap_vertexLaw_call h1 hk hx', ih, ih]
        simp_rw [tsum_outlets_eq_single h1 hx']
        rw [← tsum_outlets_congr_routine (routine_returnVertex hk hx'), ENNReal.tsum_mul_left]

/-- **The finishing probability of the vertex law at `v` is the sum of the outlet probabilities**:
at most one outlet per routine, `q(v) = Σ_{x ∈ ol(ro(v))} ot(v, x)`. -/
theorem extinctionVector_vertexLaw_eq_tsum_outcomeTotal (h1 : 𝔠.AtMostOneOutlet) (v : V) :
    𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v =
      ∑' x : 𝔠.outlets (𝔠.routine v), 𝔠.outcomeTotal (𝔠.pair v (some x.1)) := by
  have hmono : Monotone fun n : ℕ => (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 :=
    Monotone.monotone_iterate_of_le_map (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable).monotone
      zero_le
  simp_rw [outcomeTotal, extinctionVector_apply_eq_iSup, iterate_vertexLaw_eq_tsum h1]
  rw [ENNReal.tsum_iSup_of_monotone (f := fun (x : 𝔠.outlets (𝔠.routine v)) (n : ℕ) =>
    (𝔠.outcomeSkeleton.generatingMap 𝔠.outcomeTable)^[n] 0 (𝔠.pair v (some x.1)))
    fun x => fun m n hmn => hmono hmn _]

/-- **One outlet in the outcome table**: at most one outlet per routine, the finishing probability
`q(v)` of the vertex law is `ot(v, x)` when the routine of `v` has the outlet `x`. -/
theorem extinctionVector_vertexLaw_eq_outcomeProb (h1 : 𝔠.AtMostOneOutlet) {v x : V}
    (hx : x ∈ 𝔠.outlets (𝔠.routine v)) :
    𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v = 𝔠.outcomeProb (𝔠.pair v (some x)) := by
  rw [extinctionVector_vertexLaw_eq_tsum_outcomeTotal h1, tsum_outlets_eq_single h1 hx,
    outcomeProb_pair_some hx]

/-- **No outlet**: with at most one outlet in every routine, the finishing probability `q(v)` of the
vertex law is `0` when the routine of `v` has no outlet. -/
theorem extinctionVector_vertexLaw_eq_zero (h1 : 𝔠.AtMostOneOutlet) {v : V}
    (he : 𝔠.outlets (𝔠.routine v) = ∅) :
    𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v = 0 := by
  rw [extinctionVector_vertexLaw_eq_tsum_outcomeTotal h1, tsum_outlets_eq_zero he]

end RecursiveMarkovChain

end PricedGrammars
