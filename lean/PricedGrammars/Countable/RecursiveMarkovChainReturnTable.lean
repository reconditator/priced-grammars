/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
import PricedGrammars.Countable.TableConditionedLaw

/-!
# The return tables of a recursive Markov chain

The return probabilities `ot(v, x)` are the least solution of the chain's system of equations. This
module recognises them among the solutions. A *return table* is a solution that vanishes off the
returnable pairs. When its entries are finite it defines a law on the skeleton of returnable pairs,
and it is the table of the return probabilities exactly when that law finishes from every returnable
pair.

## Main definitions

* `RecursiveMarkovChain.IsReturnTable` — a solution of the system, zero at the pairs that are not
  returnable.
* `RecursiveMarkovChain.IsReturnTable.tableLaw` — the law on the returnable pairs it defines.
* `RecursiveMarkovChain.visitKernel` — the matrix of the visits `M_t` of a table `t`, on the
  vertices.

## Main results

* `RecursiveMarkovChain.IsReturnTable.isFinishing_tableLaw_iff` — the law of a return table with
  finite entries finishes iff the table is the table of the return probabilities.
* `RecursiveMarkovChain.IsReturnTable.extinctionVector_tableLaw` — the probability that the law
  finishes from `(v, x)` is `ot(v, x) / t(v, x)`.

## Modeling decisions

* That a return table vanishes off the returnable pairs is part of its definition: a solution of the
  system may be positive at a pair that is not returnable
  (`RecursiveMarkovChain.SupportClauseWitness.exists_solution_of_rate_one`).
* The matrix of the visits is defined at every table, with values in `[0, ∞]`.

## Scope

The vertices are countable, and a law is formed only from a table with finite entries. When a chain
returns with probability one is not treated here.

## Tags

recursive Markov chain, return table, return probability, returnable pair, matrix of the visits
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### Solutions of the chain's equations -/

variable (𝔠) in
/-- A **return table**: a table on the pairs of vertices that solves the chain's system of equations
and is zero at every pair that is not returnable. The least one is the table of the return
probabilities (`RecursiveMarkovChain.isReturnTable_returnProb`,
`RecursiveMarkovChain.IsReturnTable.returnProb_le`). -/
structure IsReturnTable (t : V → V → ℝ≥0∞) : Prop where
  /-- The table solves the system of equations of the chain. -/
  isReturnSolution : 𝔠.IsReturnSolution t
  /-- The table is zero off the returnable pairs. -/
  canReturnBy : ∀ v x, t v x ≠ 0 → 𝔠.CanReturnBy v x

namespace IsReturnTable

variable {t : V → V → ℝ≥0∞}

omit [Countable V] in
theorem eq_zero (ht : 𝔠.IsReturnTable t) {v x : V} (h : ¬𝔠.CanReturnBy v x) : t v x = 0 := by
  by_contra h0; exact h (ht.canReturnBy v x h0)

omit [Countable V] in
theorem ordinary (ht : 𝔠.IsReturnTable t) {v : V} (hv : 𝔠.kind v = .ordinary) (x : V) :
    t v x = ∑' w, 𝔠.transition v w * t w x := by
  by_cases h : 𝔠.CanReturnBy v x
  · exact ht.isReturnSolution.ordinary v hv x (mem_outlets_of_canReturnBy h)
  · rw [ht.eq_zero h, eq_comm, ENNReal.tsum_eq_zero]
    intro w
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    exact h (.ordinary hv h1.1 (ht.canReturnBy _ _ h1.2))

omit [Countable V] in
open scoped Classical in
theorem outlet (ht : 𝔠.IsReturnTable t) {v : V} (hv : 𝔠.kind v = .outlet) (x : V) :
    t v x = if x = v then 1 else 0 := by
  split_ifs with h
  · subst h; exact ht.isReturnSolution.outlet_self x hv
  · exact ht.eq_zero fun h' => h ((canReturnBy_outlet_iff hv).1 h')

omit [Countable V] in
theorem call (ht : 𝔠.IsReturnTable t) {c : V} (hc : 𝔠.kind c = .call) (x : V) :
    t c x = ∑' y, t (𝔠.inlet c) y * t (𝔠.returnVertex c y) x := by
  by_cases h : 𝔠.CanReturnBy c x
  · rw [ht.isReturnSolution.call c hc x (mem_outlets_of_canReturnBy h)]
    exact tsum_subtype_eq_of_support_subset
      (f := fun y => t (𝔠.inlet c) y * t (𝔠.returnVertex c y) x) fun y hy =>
      mem_outlets_of_canReturnBy (ht.canReturnBy _ _ (mul_ne_zero_iff.1 hy).1)
  · rw [ht.eq_zero h, eq_comm, ENNReal.tsum_eq_zero]
    intro y
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    have h2 := ht.canReturnBy _ _ h1.1
    exact h (.call hc (mem_outlets_of_canReturnBy h2) h2 (ht.canReturnBy _ _ h1.2))

/-- The return probabilities are at most every return table. -/
theorem returnProb_le (ht : 𝔠.IsReturnTable t) (v x : V) : 𝔠.returnProb v x ≤ t v x := by
  by_cases h : 𝔠.CanReturnBy v x
  · have hm := mem_outlets_of_canReturnBy h
    rw [returnProb_of_mem hm]
    exact ht.isReturnSolution.outcomeTotal_le hm
  · rw [returnProb_eq_zero h]; exact zero_le

/-- A return table is positive exactly at the returnable pairs. -/
theorem ne_zero_iff (ht : 𝔠.IsReturnTable t) {v x : V} : t v x ≠ 0 ↔ 𝔠.CanReturnBy v x :=
  ⟨ht.canReturnBy v x, fun h h0 => returnProb_ne_zero_iff.2 h
    (le_antisymm ((ht.returnProb_le v x).trans_eq h0) zero_le)⟩

theorem generatingMap_eq (ht : 𝔠.IsReturnTable t) :
    𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable (fun q => t q.1.1 q.1.2) =
      fun q => t q.1.1 q.1.2 := by
  classical
  have h0 : ∀ v x, ¬𝔠.CanReturnBy v x → t v x = 0 := fun _ _ => ht.eq_zero
  funext q
  rcases hk : 𝔠.kind q.1.1 with _ | _ | _
  · rw [generatingMap_returnWeightTable_outlet hk, ht.outlet hk,
      if_pos ((canReturnBy_outlet_iff hk).1 q.2)]
  · rw [generatingMap_returnWeightTable_ordinary h0 hk, ← ht.ordinary hk]
  · rw [generatingMap_returnWeightTable_call h0 hk, ← ht.call hk]

/-- **The law of a return table** `t`, finite at every pair: the law on the skeleton of returnable
pairs that gives a production at `(v, x)` its weight times the product of `t` over its references,
divided by `t v x`. At the return probabilities its rows are those of the pair law
(`RecursiveMarkovChain.tableLaw_returnProb_rows`). -/
def tableLaw (ht : 𝔠.IsReturnTable t) (hfin : ∀ v x, t v x ≠ ⊤) :
    𝔠.returnPairSkeleton.ProperLaw where
  productionLaw r := ⟨𝔠.returnPairSkeleton.fixedPointDualRows 𝔠.returnWeightTable
    (fun q => t q.1.1 q.1.2) r, ENNReal.summable.hasSum_iff.mpr
      (tsum_fixedPointDualRows ht.generatingMap_eq (ht.ne_zero_iff.2 r.2) (hfin _ _))⟩

theorem tableLaw_rows (ht : 𝔠.IsReturnTable t) (hfin : ∀ v x, t v x ≠ ⊤) :
    (ht.tableLaw hfin).rows = 𝔠.returnPairSkeleton.fixedPointDualRows 𝔠.returnWeightTable
      fun q => t q.1.1 q.1.2 := rfl

theorem isPositiveLaw_tableLaw (ht : 𝔠.IsReturnTable t) (hfin : ∀ v x, t v x ≠ ⊤) :
    IsPositiveLaw (ht.tableLaw hfin) := by
  intro r p
  change 0 < (ht.tableLaw hfin).rows r p
  rw [tableLaw_rows, fixedPointDualRows_apply]
  refine ENNReal.div_pos (mul_ne_zero (returnWeightTable_ne_zero r p) ?_) (hfin _ _)
  exact Finset.prod_ne_zero_iff.2 fun S _ => pow_ne_zero _ (ht.ne_zero_iff.2 S.2)

/-- **The law of a return table finishes from `(v, x)` with probability `ot(v, x)/t(v, x)`.** -/
theorem extinctionVector_tableLaw (ht : 𝔠.IsReturnTable t) (hfin : ∀ v x, t v x ≠ ⊤)
    (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.extinctionVector (ht.tableLaw hfin).rows r =
      𝔠.returnProb r.1.1 r.1.2 / t r.1.1 r.1.2 := by
  rw [← tsum_derivMass, tableLaw_rows]
  simp only [derivMass_fixedPointDualRows 𝔠.returnWeightTable (fun q : 𝔠.ReturnPair => t q.1.1
      q.1.2)
    (fun q => ht.ne_zero_iff.2 q.2) (fun q => hfin _ _), div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_derivMass, extinctionVector_returnWeightTable]

/-- **The law of a return table with finite entries finishes from every returnable pair exactly when
the table is the table of the return probabilities.** -/
theorem isFinishing_tableLaw_iff (ht : 𝔠.IsReturnTable t) (hfin : ∀ v x, t v x ≠ ⊤) :
    𝔠.returnPairSkeleton.IsFinishing (ht.tableLaw hfin).rows ↔ t = 𝔠.returnProb := by
  constructor
  · intro h
    funext v x
    by_cases hx : 𝔠.CanReturnBy v x
    · have h1 := congrFun h ⟨(v, x), hx⟩
      rw [extinctionVector_tableLaw, Pi.one_apply,
        ENNReal.div_eq_one_iff (ht.ne_zero_iff.2 hx) (hfin _ _)] at h1
      exact h1.symm
    · rw [ht.eq_zero hx, returnProb_eq_zero hx]
  · intro h
    funext r
    rw [extinctionVector_tableLaw, Pi.one_apply,
      ENNReal.div_eq_one_iff (ht.ne_zero_iff.2 r.2) (hfin _ _), h]

end IsReturnTable

variable (𝔠) in
/-- The return probabilities are a return table. -/
theorem isReturnTable_returnProb : 𝔠.IsReturnTable 𝔠.returnProb := by
  classical
  refine ⟨⟨fun v hv x _ => returnProb_ordinary hv x, fun x hx => ?_, fun x hx y _ hne => ?_,
    fun c hc x _ => ?_⟩, fun v x h => returnProb_ne_zero_iff.1 h⟩
  · rw [returnProb_outlet hx, if_pos rfl]
  · rw [returnProb_outlet hx, if_neg hne]
  · rw [returnProb_call hc]
    exact (tsum_subtype_eq_of_support_subset
      (f := fun y => 𝔠.returnProb (𝔠.inlet c) y * 𝔠.returnProb (𝔠.returnVertex c y) x) fun y hy =>
      mem_outlets_of_canReturnBy (returnProb_ne_zero_iff.1 (mul_ne_zero_iff.1 hy).1)).symm

/-! ### The matrix of the visits -/

variable (𝔠) in
open scoped Classical in
/-- **The matrix of the visits** `M_t` of a table `t`, on the vertices: at an ordinary vertex the
row `tr(v, ·)`; at an outlet zero; at a call vertex `c` one at the inlet `il(c)`, and `t(il(c), y)`
at the return vertex `rv(c, y)`, summed over the vertices `y`. At the return probabilities its entry
`(v, w)` is the expected number of visits to `w` that the start of the run at `v` leads to directly
(`RecursiveMarkovChain.lintegral_directVisits`). -/
def visitKernel (t : V → V → ℝ≥0∞) : NonnegKernel V := fun v w =>
  match 𝔠.kind v with
  | .ordinary => 𝔠.transition v w
  | .outlet => 0
  | .call => (if w = 𝔠.inlet v then 1 else 0) +
      ∑' y, if 𝔠.returnVertex v y = w then t (𝔠.inlet v) y else 0

omit [Countable V] in
theorem visitKernel_mono {t u : V → V → ℝ≥0∞} (h : ∀ v x, t v x ≤ u v x) :
    𝔠.visitKernel t ≤ 𝔠.visitKernel u := by
  classical
  intro v w
  unfold visitKernel
  cases 𝔠.kind v with
  | ordinary => exact le_rfl
  | outlet => exact le_rfl
  | call =>
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun y => ?_)
    split_ifs
    · exact h _ _
    · exact le_rfl

omit [Countable V] in
theorem visitKernel_smul_ordinary {t : V → V → ℝ≥0∞} {v : V} (hv : 𝔠.kind v = .ordinary)
    (f : V → ℝ≥0∞) : (𝔠.visitKernel t • f) v = ∑' w, 𝔠.transition v w * f w := by
  rw [NonnegKernel.smul_apply]; simp only [visitKernel, hv]

omit [Countable V] in
theorem visitKernel_smul_outlet {t : V → V → ℝ≥0∞} {v : V} (hv : 𝔠.kind v = .outlet)
    (f : V → ℝ≥0∞) : (𝔠.visitKernel t • f) v = 0 := by
  rw [NonnegKernel.smul_apply]; simp only [visitKernel, hv, zero_mul, tsum_zero]

omit [Countable V] in
theorem visitKernel_smul_call {t : V → V → ℝ≥0∞} {c : V} (hc : 𝔠.kind c = .call)
    (f : V → ℝ≥0∞) : (𝔠.visitKernel t • f) c =
      f (𝔠.inlet c) + ∑' y, t (𝔠.inlet c) y * f (𝔠.returnVertex c y) := by
  classical
  rw [NonnegKernel.smul_apply]
  simp only [visitKernel, hc, add_mul, ite_mul, one_mul, zero_mul]
  rw [ENNReal.tsum_add, tsum_ite_eq]
  congr 1
  simp only [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_ite_eq' _ _

end RecursiveMarkovChain

end PricedGrammars
