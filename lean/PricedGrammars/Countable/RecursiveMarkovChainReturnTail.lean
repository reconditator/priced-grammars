/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Analysis.PSeries
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteSkeletonCensus
import PricedGrammars.Countable.RecursiveMarkovChainReturnTime
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Estimation.CriticalChargeTail

/-!
# The tail of the return time of a finite recursive Markov chain

At finitely many vertices the size law of the skeleton of returnable pairs is the law of the return
time given the outlet. This module carries the tail over. The *critical height* of a returnable pair
is the critical height of the pair under the pair law; at a vertex the greatest over the outlets is
read. Where the critical height `k` is at least one, the probability of returning at step `n` or
later is asymptotically a positive constant times `n ^ (-2 ^ (-k))`; where it is zero, that
probability is at most a constant times the `n`-th power of a number below one.

## Main definitions

* `RecursiveMarkovChain.lateReturnPathsBy`, `RecursiveMarkovChain.lateReturnPaths` — the paths that
  return at step `n` or later, by an outlet and by any.
* `RecursiveMarkovChain.returnHeight`, `RecursiveMarkovChain.topReturnHeight` — the critical
  height of a returnable pair, and the greatest over the outlets at a vertex.
* `RecursiveMarkovChain.returnTailConstant`, `RecursiveMarkovChain.topReturnTailConstant` — the
  limit constants of the two tails.

## Main results

* `RecursiveMarkovChain.tendsto_rpow_mul_stackRun_lateReturnPathsBy`,
  `RecursiveMarkovChain.tendsto_rpow_mul_stackRun_lateReturnPaths` — the tail at critical
  height at least one, with its constant.
* `RecursiveMarkovChain.exists_geometric_stackRun_lateReturnPathsBy`,
  `RecursiveMarkovChain.exists_geometric_stackRun_lateReturnPaths` — the geometric bound at critical
  height zero.
* `RecursiveMarkovChain.tsum_unitCharge_eq_stackRun` — on countably many vertices, at the charge
  one, the probability of returning by `x` at a total charge above `n` is that of returning by `x`
  at step `n` or later.
* `RecursiveMarkovChain.tsum_stackRun_lateReturnPaths_ne_top_iff` — the expected return time over
  the returning runs is finite iff the critical height at the vertex is zero.
* `RecursiveMarkovChain.isGreatest_returnHeight` — the critical height of a returnable pair is the
  greatest number of critical classes that finish surely on one downward path of a derivation from
  it.

## Modeling decisions

* The return time is unconditioned: the runs that never return are left out of the event, so the
  statements hold at chains that do not return with probability one.
* The constant is that of the size law, multiplied by the return probability of the outlet and
  divided by a value of the Gamma function; it is positive at critical height at least one.
* The critical height and the constant are zero at a pair that is not returnable.

## Scope

The tails are stated at finitely many vertices, with any number of outlets, and for the number of
steps. The tail of a general charge is not stated.

## Tags

recursive Markov chain, return time, tail, critical height, critical class, returnable pair
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

/-! ### The tail of the run is a tail of the powers of the kernel -/

section Countable

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-- The paths that come to the vertex `x` with no call pending at step `n` or later. -/
def lateReturnPathsBy (x : V) (n : ℕ) : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ m, n ≤ m ∧ ω m = some ([], x)}

theorem tsum_stackKernel_pow {v x : V} (h : 𝔠.CanReturnBy v x) :
    ∑' m, (𝔠.stackKernel ^ m) ([], v) ([], x) = 𝔠.returnProb v x := by
  have h1 := stackDiscount_nil 1 h
  rw [stackDiscount_apply] at h1
  simp only [one_pow, one_mul] at h1
  rw [h1, show 𝔠.discountTable 1 = 𝔠.returnWeightTable from by
    funext r p; exact one_mul _, extinctionVector_returnWeightTable]

/-- **The run returns by `x` at step `n` or later** with probability the tail of the powers of the
kernel on stack configurations. Here `(v, x)` is a returnable pair. -/
theorem stackRun_lateReturnPathsBy {v x : V} (h : 𝔠.CanReturnBy v x) (n : ℕ) :
    𝔠.stackRun v (lateReturnPathsBy x n) =
      ∑' m, (𝔠.stackKernel ^ (m + n)) ([], v) ([], x) := by
  have hU : ∀ n, 𝔠.stackRun v (lateReturnPathsBy x n) ≤
      ∑' m, (𝔠.stackKernel ^ (m + n)) ([], v) ([], x) := by
    intro n
    have hs : (lateReturnPathsBy x n : Set (ℕ → Option (List V × V))) ⊆
        ⋃ m, {ω | ω (m + n) = some ([], x)} := by
      rintro ω ⟨m, hm, hω⟩
      exact Set.mem_iUnion.2 ⟨m - n, by simpa [Nat.sub_add_cancel hm] using hω⟩
    refine (measure_mono hs).trans ((measure_iUnion_le _).trans_eq (tsum_congr fun m => ?_))
    exact stackRun_eval_eq v x (m + n)
  refine le_antisymm (hU n) ?_
  have hF : ∑ m ∈ Finset.range n, (𝔠.stackKernel ^ m) ([], v) ([], x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (returnProb_ne_top (𝔠 := 𝔠) v x) ?_
    rw [← tsum_stackKernel_pow h]
    exact ENNReal.sum_le_tsum _
  refine (ENNReal.add_le_add_iff_left hF).1 ?_
  rw [ENNReal.summable.sum_add_tsum_nat_add', tsum_stackKernel_pow h,
    ← stackRun_returnPathsBy_eq_returnProb (mem_outlets_of_canReturnBy h)]
  have hs : (returnPathsBy x : Set (ℕ → Option (List V × V))) ⊆
      (⋃ m ∈ Finset.range n, {ω | ω m = some ([], x)}) ∪ lateReturnPathsBy x n := by
    rintro ω ⟨m, hm⟩
    by_cases hmn : m < n
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmn, hm⟩)
    · exact Or.inr ⟨m, not_lt.1 hmn, hm⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  refine (measure_biUnion_finset_le _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  exact stackRun_eval_eq v x m

theorem stackRun_lateReturnPathsBy_eq_zero {v x : V} (h : ¬𝔠.CanReturnBy v x)
    (hx : 𝔠.kind x = .outlet) (n : ℕ) : 𝔠.stackRun v (lateReturnPathsBy x n) = 0 := by
  refine measure_mono_null (t := returnPathsBy x) (fun ω ⟨m, _, hm⟩ => ⟨m, hm⟩) ?_
  rw [stackRun_returnPathsBy_of_kind hx, returnProb_eq_zero h]

variable (𝔠) in
/-- The paths that return at step `n` or later. -/
def lateReturnPaths (n : ℕ) : Set (ℕ → Option (List V × V)) :=
  {ω | ∃ x, 𝔠.kind x = .outlet ∧ ω ∈ lateReturnPathsBy x n}

/-- **The run returns at step `n` or later** with probability the sum, over the outlets `x`, of the
probabilities of returning by `x` at step `n` or later. -/
theorem stackRun_lateReturnPaths (v : V) (n : ℕ) :
    𝔠.stackRun v (𝔠.lateReturnPaths n) =
      ∑' x : {x // 𝔠.kind x = .outlet}, 𝔠.stackRun v (lateReturnPathsBy x.1 n) := by
  have hsplit : ∀ x : {x // 𝔠.kind x = .outlet}, 𝔠.returnProb v x.1 =
      ∑ m ∈ Finset.range n, 𝔠.stackRun v {ω | ω m = some ([], x.1)} +
        𝔠.stackRun v (lateReturnPathsBy x.1 n) := by
    intro x
    by_cases h : 𝔠.CanReturnBy v x.1
    · rw [stackRun_lateReturnPathsBy h, ← tsum_stackKernel_pow h,
        ← ENNReal.summable.sum_add_tsum_nat_add' (k := n)]
      congr 1
      exact Finset.sum_congr rfl fun m _ => (stackRun_eval_eq v x.1 m).symm
    · rw [returnProb_eq_zero h, stackRun_lateReturnPathsBy_eq_zero h x.2, add_zero, eq_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      refine measure_mono_null (t := returnPathsBy x.1) (fun ω hm => ⟨m, hm⟩) ?_
      rw [stackRun_returnPathsBy_of_kind x.2, returnProb_eq_zero h]
  have htot : 𝔠.stackRun v 𝔠.returnPaths = ∑' x : {x // 𝔠.kind x = .outlet},
      𝔠.returnProb v x.1 := by
    rw [stackRun_returnPaths_eq_tsum_returnProb]
    refine (tsum_subtype_eq_of_support_subset (s := {x | 𝔠.kind x = .outlet}) fun x hx => ?_).symm
    exact (returnProb_ne_zero_iff.1 hx).kind
  have hset : 𝔠.lateReturnPaths n =
      ⋃ x : {x // 𝔠.kind x = .outlet}, lateReturnPathsBy x.1 n := by
    ext ω; simp [lateReturnPaths]
  refine le_antisymm (hset ▸ measure_iUnion_le _) ?_
  set F := ∑' x : {x // 𝔠.kind x = .outlet},
    ∑ m ∈ Finset.range n, 𝔠.stackRun v {ω | ω m = some ([], x.1)} with hF
  have hsum : F + ∑' x : {x // 𝔠.kind x = .outlet}, 𝔠.stackRun v (lateReturnPathsBy x.1 n) =
      𝔠.stackRun v 𝔠.returnPaths := by
    rw [hF, ← ENNReal.tsum_add, htot]
    exact tsum_congr fun x => (hsplit x).symm
  have hFt : F ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top (𝔠.stackRun v) 𝔠.returnPaths)
    (le_self_add.trans_eq hsum)
  refine (ENNReal.add_le_add_iff_left hFt).1 (hsum.le.trans ?_)
  have hs : 𝔠.returnPaths ⊆ (⋃ x : {x // 𝔠.kind x = .outlet}, ⋃ m ∈ Finset.range n,
      {ω | ω m = some ([], x.1)}) ∪ 𝔠.lateReturnPaths n := by
    rintro ω ⟨x, hx, m, hm⟩
    by_cases hmn : m < n
    · exact Or.inl (Set.mem_iUnion.2 ⟨⟨x, hx⟩,
        Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmn, hm⟩⟩)
    · exact Or.inr ⟨x, hx, m, not_lt.1 hmn, hm⟩
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  exact (measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum fun x => measure_biUnion_finset_le _ _)

theorem strataSum_returnWeightTable {r : 𝔠.ReturnPair} (n : ℕ) :
    𝔠.returnPairSkeleton.strataSum 𝔠.returnWeightTable r n 1 =
      𝔠.returnProb r.1.1 r.1.2 * 𝔠.returnPairSkeleton.strataSum 𝔠.pairLaw.rows r n 1 := by
  rw [strataSum, strataSum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  split_ifs
  · rw [ENNReal.rpow_one, ENNReal.rpow_one, derivMass_pairLaw,
      ENNReal.mul_div_cancel (returnProb_ne_zero_iff.2 r.2) (returnProb_ne_top _ _)]
  · rw [mul_zero]

/-- **At the charge one the total charge is the return time**: the probability of returning by `x`
at a total charge above `n`, read on the derivations from `(v, x)`, is that of returning by `x` at
step `n` or later. -/
theorem tsum_unitCharge_eq_stackRun {V Rt : Type*} [Countable V] {𝔠 : RecursiveMarkovChain V Rt}
    {v x : V} (h : 𝔠.CanReturnBy v x) (n : ℕ) :
    ∑' τ : 𝔠.returnPairSkeleton.Derivation ⟨(v, x), h⟩,
      (if (n : ℝ≥0∞) < τ.accumulatedCharge 𝔠.returnPairSkeleton.unitCharge then
        𝔠.returnPairSkeleton.derivMass 𝔠.returnWeightTable τ else 0) =
      𝔠.stackRun v (lateReturnPathsBy x n) := by
  simp_rw [stackRun_lateReturnPathsBy h, stackKernel_pow_eq_strataSum h, strataSum,
    ENNReal.rpow_one, Derivation.accumulatedCharge_unitCharge, Nat.cast_lt]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  split_ifs with h3
  · rw [tsum_eq_single (τ.nodeCount - (n + 1)) fun m hm => if_neg fun h' => hm (by omega),
      if_pos (by omega)]
  · exact (ENNReal.tsum_eq_zero.2 fun m => if_neg (by omega)).symm

end Countable

/-! ### The finite skeleton of returnable pairs -/

variable {V : Type} {Rt : Type*} (𝔠 : RecursiveMarkovChain V Rt) [Fintype V]

open scoped Classical in
/-- The returnable pairs of a chain on finitely many vertices form a finite type. -/
instance : Fintype 𝔠.ReturnPair := inferInstanceAs (Fintype {q : V × V // 𝔠.CanReturnBy q.1 q.2})

open scoped Classical in
/-- **The finite skeleton of returnable pairs** of a chain on finitely many vertices, with the
cost zero at every production. -/
def finiteReturnPairSkeleton : Skeleton 𝔠.ReturnPair where
  Production r := {s : Option V // 𝔠.IsReturnStep r.1.1 r.1.2 s}
  eFin _ := inferInstance
  nonempty r := let ⟨s, h⟩ := exists_isReturnStep r.2; ⟨⟨s, h⟩⟩
  mult r p := (𝔠.returnMult r.1.1 r.1.2 p.1).subtypeDomain fun q => 𝔠.CanReturnBy q.1 q.2
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The pair law read in `ℝ` on the finite skeleton of returnable pairs. -/
def finitePairLaw : 𝔠.finiteReturnPairSkeleton.ProdFun := fun r p => (𝔠.pairLaw.rows r p).toReal

variable {𝔠}

theorem toCountableSkeleton_finiteReturnPairSkeleton :
    𝔠.finiteReturnPairSkeleton.toCountableSkeleton = 𝔠.returnPairSkeleton := by
  simp only [Skeleton.toCountableSkeleton, returnPairSkeleton, finiteReturnPairSkeleton]
  congr
  funext v p
  exact Finsupp.equivFunOnFinite_symm_coe _

theorem isProperLaw_finitePairLaw : 𝔠.finiteReturnPairSkeleton.IsProperLaw 𝔠.finitePairLaw := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, fun r => ?_⟩
  let _ : Fintype (𝔠.returnPairSkeleton.Production r) :=
    𝔠.finiteReturnPairSkeleton.instFintypeProduction r
  have h := 𝔠.pairLaw.tsum_rows r
  rw [tsum_fintype] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum fun p _ => pairLaw_rows_ne_top r p, ENNReal.toReal_one] at h2
  exact h2

theorem isPositiveLaw_finitePairLaw :
    𝔠.finiteReturnPairSkeleton.IsPositiveLaw 𝔠.finitePairLaw := fun r p =>
  ENNReal.toReal_pos (isPositiveLaw_pairLaw r p).ne' (pairLaw_rows_ne_top r p)

theorem strataSum_finitePairLaw (r : 𝔠.ReturnPair) (n : ℕ) (β : ℝ) :
    𝔠.finiteReturnPairSkeleton.strataSum 𝔠.finitePairLaw r n β =
      𝔠.returnPairSkeleton.strataSum 𝔠.pairLaw.rows r n β := by
  rw [← Skeleton.strataSum_toCountableSkeleton isProperLaw_finitePairLaw.1]
  have key : ∀ (G : CountableSkeleton 𝔠.ReturnPair) (hG : G = 𝔠.returnPairSkeleton)
      (P : ∀ R, G.Production R → ℝ≥0∞) (P' : ∀ R, 𝔠.returnPairSkeleton.Production R → ℝ≥0∞),
      HEq P P' → G.strataSum P r n β = 𝔠.returnPairSkeleton.strataSum P' r n β := by
    rintro G rfl P P' h; rw [eq_of_heq h]
  refine key _ toCountableSkeleton_finiteReturnPairSkeleton _ _ (heq_of_eq ?_)
  funext r p
  exact ENNReal.ofReal_toReal (pairLaw_rows_ne_top r p)

/-- **The powers of the kernel are strata of the finite pair law**: at a returnable pair `(v, x)`,
the entry from `([], v)` to `([], x)` of the `n`-th power of the kernel is `ot(v, x)` times the
stratum of size `n + 1` of the pair law from `(v, x)`. -/
theorem stackKernel_pow_eq_finiteStrataSum {v x : V} (h : 𝔠.CanReturnBy v x) (n : ℕ) :
    (𝔠.stackKernel ^ n) ([], v) ([], x) = 𝔠.returnProb v x *
      𝔠.finiteReturnPairSkeleton.strataSum 𝔠.finitePairLaw ⟨(v, x), h⟩ (n + 1) 1 := by
  rw [stackKernel_pow_eq_strataSum h, strataSum_returnWeightTable, strataSum_finitePairLaw]

theorem extinctionVector_finitePairLaw (r : 𝔠.ReturnPair) :
    𝔠.finiteReturnPairSkeleton.extinctionVector 𝔠.finitePairLaw r = 1 := by
  have h1 := congrFun (Skeleton.extinctionVector_toCountableSkeleton
    (isProperLaw_finitePairLaw (𝔠 := 𝔠))) r
  have key : ∀ (G : CountableSkeleton 𝔠.ReturnPair) (hG : G = 𝔠.returnPairSkeleton)
      (P : ∀ R, G.Production R → ℝ≥0∞) (P' : ∀ R, 𝔠.returnPairSkeleton.Production R → ℝ≥0∞),
      HEq P P' → G.extinctionVector P r = 𝔠.returnPairSkeleton.extinctionVector P' r := by
    rintro G rfl P P' h; rw [eq_of_heq h]
  rw [key _ toCountableSkeleton_finiteReturnPairSkeleton _ 𝔠.pairLaw.rows (heq_of_eq (by
    funext r p; exact ENNReal.ofReal_toReal (pairLaw_rows_ne_top r p))),
    show 𝔠.returnPairSkeleton.extinctionVector 𝔠.pairLaw.rows r = 1 from
      congrFun isFinishing_pairLaw r] at h1
  exact ENNReal.ofReal_eq_one.1 h1.symm

/-! ### The critical height of a returnable pair and the tail -/

open scoped Classical in
variable (𝔠) in
/-- The **critical height of the pair `(v, x)`** under the pair law, `0` where the pair is not
returnable. -/
def returnHeight (v x : V) : ℕ :=
  if h : 𝔠.CanReturnBy v x then
    𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ else 0

open scoped Classical in
variable (𝔠) in
/-- The **constant of the return tail** at the pair `(v, x)`: the probability of returning by `x`
times the size constant of the pair, over `Γ(1 - 2 ^ (-k))` with `k` its critical height; `0` where
the pair is not returnable. At `k = 0` the formula also gives `0`, `Γ(0)` being `0` here. -/
def returnTailConstant (v x : V) : ℝ :=
  if h : 𝔠.CanReturnBy v x then (𝔠.returnProb v x).toReal *
    (𝔠.finiteReturnPairSkeleton.sizeConstant 𝔠.finitePairLaw isProperLaw_finitePairLaw
      ⟨(v, x), h⟩ / Real.Gamma (1 - ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹)) else 0

theorem canReturnBy_of_one_le_returnHeight {v x : V} (hk : 1 ≤ 𝔠.returnHeight v x) :
    𝔠.CanReturnBy v x := by
  by_contra h
  rw [returnHeight, dif_neg h] at hk
  omega

theorem returnTailConstant_pos {v x : V} (hk : 1 ≤ 𝔠.returnHeight v x) :
    0 < 𝔠.returnTailConstant v x := by
  classical
  have h := canReturnBy_of_one_le_returnHeight hk
  rw [returnTailConstant, dif_pos h]
  refine mul_pos (ENNReal.toReal_pos (returnProb_ne_zero_iff.2 h) (returnProb_ne_top _ _))
    (div_pos (Skeleton.sizeConstant_pos _ _) (Real.Gamma_pos_of_pos ?_))
  have : ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
  linarith

theorem stackRun_lateReturnPathsBy_eq_mul {v x : V} (h : 𝔠.CanReturnBy v x) (n : ℕ) :
    𝔠.stackRun v (lateReturnPathsBy x n) = 𝔠.returnProb v x *
      ∑' τ : 𝔠.finiteReturnPairSkeleton.Derivation ⟨(v, x), h⟩,
        if n < DerivationLaw.nodeCount τ then ENNReal.ofReal (τ.prob 𝔠.finitePairLaw) else 0 := by
  rw [stackRun_lateReturnPathsBy h, Skeleton.tsum_ite_lt_nodeCount_eq, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => stackKernel_pow_eq_finiteStrataSum h (m + n)

/-- **The tail of the return time at an outlet**, at its exact exponent: where the critical height
`k` of the pair `(v, x)` is at least one, the probability that the run from `v` returns by `x` after
`n` steps or more is asymptotically a positive constant times `n^{−2^{−k}}` (positivity:
`RecursiveMarkovChain.returnTailConstant_pos`). -/
theorem tendsto_rpow_mul_stackRun_lateReturnPathsBy {v x : V} (hk : 1 ≤ 𝔠.returnHeight v x) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹ *
      (𝔠.stackRun v (lateReturnPathsBy x n)).toReal) atTop (𝓝 (𝔠.returnTailConstant v x)) := by
  classical
  have h := canReturnBy_of_one_le_returnHeight hk
  have hh : 𝔠.returnHeight v x =
    𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := dif_pos h
  have key := (Skeleton.tendsto_rpow_mul_tail_nodeCount (isProperLaw_finitePairLaw (𝔠 := 𝔠))
    (hh ▸ hk)).const_mul (𝔠.returnProb v x).toReal
  rw [extinctionVector_finitePairLaw, one_mul, ← hh] at key
  rw [returnTailConstant, dif_pos h]
  refine key.congr fun n => ?_
  rw [stackRun_lateReturnPathsBy_eq_mul h, ENNReal.toReal_mul]
  ring

/-- **Where the critical height is zero the tail is at most geometric**, with one ratio `r < 1` and
one constant for all such pairs. -/
theorem exists_geometric_stackRun_lateReturnPathsBy :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ v x, 𝔠.kind x = .outlet → 𝔠.returnHeight v x = 0 →
      ∀ n, (𝔠.stackRun v (lateReturnPathsBy x n)).toReal ≤ K * r ^ n := by
  classical
  obtain ⟨r, hr0, hr1, K, hK⟩ := Skeleton.exists_geometric_strataSum_of_criticalHeight_eq_zero
    (isProperLaw_finitePairLaw (𝔠 := 𝔠))
  refine ⟨r, hr0, hr1, |K| * (r * (1 - r)⁻¹), fun v x hx hk n => ?_⟩
  have hsum : HasSum (fun m => |K| * r ^ (m + n + 1)) (|K| * (r * (1 - r)⁻¹) * r ^ n) := by
    have h1 := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left (|K| * r ^ (n + 1))
    rw [show |K| * (r * (1 - r)⁻¹) * r ^ n = |K| * r ^ (n + 1) * (1 - r)⁻¹ by ring]
    exact h1.congr_fun fun m => by ring
  by_cases h : 𝔠.CanReturnBy v x
  · have hh : 𝔠.returnHeight v x =
      𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := dif_pos h
    rw [stackRun_lateReturnPathsBy h]
    refine ENNReal.toReal_le_of_le_ofReal (hsum.nonneg fun m => by positivity) ?_
    rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum.summable]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [stackKernel_pow_eq_finiteStrataSum h]
    have hle : 𝔠.returnProb v x ≤ 1 := (ENNReal.le_tsum x).trans (tsum_returnProb_le_one v)
    refine (mul_le_mul_left hle _).trans ?_
    rw [one_mul]
    have hfin : 𝔠.finiteReturnPairSkeleton.strataSum 𝔠.finitePairLaw ⟨(v, x), h⟩ (m + n + 1) 1
        ≠ ⊤ := by
      intro ht
      have h2 := stackKernel_pow_eq_finiteStrataSum h (m + n)
      rw [ht, ENNReal.mul_top (returnProb_ne_zero_iff.2 h)] at h2
      have h3 := (ENNReal.le_tsum (m + n)).trans_eq (tsum_stackKernel_pow h)
      rw [h2] at h3
      exact returnProb_ne_top _ _ (top_le_iff.1 h3)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((hK ⟨(v, x), h⟩ (hh ▸ hk) _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))
  · rw [stackRun_lateReturnPathsBy_eq_zero h hx, ENNReal.toReal_zero]
    exact hsum.nonneg fun m => by positivity

/-! ### The return time over all outlets -/

variable (𝔠) in
/-- The **critical height of the return** from a vertex `v`: the greatest critical height of a pair
`(v, x)`. -/
def topReturnHeight (v : V) : ℕ := Finset.univ.sup (𝔠.returnHeight v)

theorem returnHeight_eq_zero_of_kind {v x : V} (hx : 𝔠.kind x ≠ .outlet) :
    𝔠.returnHeight v x = 0 := dif_neg fun h => hx h.kind

open scoped Classical in
variable (𝔠) in
/-- The **constant of the tail of the return time** at `v`: the sum of the constants of the pairs
`(v, x)` of greatest critical height. -/
def topReturnTailConstant (v : V) : ℝ :=
  ∑ x, if 𝔠.returnHeight v x = 𝔠.topReturnHeight v then 𝔠.returnTailConstant v x else 0

theorem returnTailConstant_pos_of_eq {v x : V} (hv : 1 ≤ 𝔠.topReturnHeight v)
    (h : 𝔠.returnHeight v x = 𝔠.topReturnHeight v) : 0 < 𝔠.returnTailConstant v x :=
  returnTailConstant_pos (h ▸ hv)

theorem topReturnTailConstant_pos {v : V} (hv : 1 ≤ 𝔠.topReturnHeight v) :
    0 < 𝔠.topReturnTailConstant v := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨v, Finset.mem_univ v⟩
    (𝔠.returnHeight v)
  refine Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩
  · split_ifs with h
    · exact (returnTailConstant_pos_of_eq hv h).le
    · exact le_rfl
  · have hx' : 𝔠.returnHeight v x = 𝔠.topReturnHeight v := hx.symm
    rw [if_pos hx']
    exact returnTailConstant_pos_of_eq hv hx'

/-- **The tail of the return time, at its exact exponent**: where the critical height `k` of the
return from `v` is at least one, the probability that the run from `v` returns after `n` steps or
more is asymptotically a positive constant times `n^{−2^{−k}}` (positivity:
`RecursiveMarkovChain.topReturnTailConstant_pos`). -/
theorem tendsto_rpow_mul_stackRun_lateReturnPaths {v : V} (hv : 1 ≤ 𝔠.topReturnHeight v) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ *
      (𝔠.stackRun v (𝔠.lateReturnPaths n)).toReal) atTop (𝓝 (𝔠.topReturnTailConstant v)) := by
  classical
  have key : ∀ x : V, Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ *
      (if 𝔠.kind x = .outlet then (𝔠.stackRun v (lateReturnPathsBy x n)).toReal else 0)) atTop
      (𝓝 (if 𝔠.returnHeight v x = 𝔠.topReturnHeight v then 𝔠.returnTailConstant v x else 0)) := by
    intro x
    by_cases hx : 𝔠.kind x = .outlet
    · simp only [if_pos hx]
      split_ifs with h
      · rw [← h]
        exact tendsto_rpow_mul_stackRun_lateReturnPathsBy (h ▸ hv)
      · have hlt : 𝔠.returnHeight v x < 𝔠.topReturnHeight v :=
          lt_of_le_of_ne (Finset.le_sup (Finset.mem_univ x)) h
        by_cases h0 : 𝔠.returnHeight v x = 0
        · obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_stackRun_lateReturnPathsBy (𝔠 := 𝔠)
          have hz := (tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0.le hr1).const_mul K
          rw [mul_zero] at hz
          refine squeeze_zero (fun n => by positivity) (fun n => ?_) hz
          have h2 : (0 : ℝ) < ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ := by positivity
          have h3 : (n : ℝ) ^ ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ ≤ (n : ℝ) ^ 1 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · rw [Nat.cast_zero, Real.zero_rpow h2.ne']; positivity
            · rw [pow_one]
              refine (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn)
                (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans_eq (Real.rpow_one _)
          have h4 := hK v x hx h0 n
          have h5 : 0 ≤ K * r ^ n := ENNReal.toReal_nonneg.trans h4
          rw [mul_left_comm]
          exact mul_le_mul h3 h4 ENNReal.toReal_nonneg (by positivity)
        · have h1 := tendsto_rpow_mul_stackRun_lateReturnPathsBy
            (𝔠 := 𝔠) (Nat.one_le_iff_ne_zero.2 h0)
          have hexp : 0 < ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹ -
              ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ :=
            sub_pos.2 (inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ one_lt_two hlt))
          have h2 := ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).mul h1
          rw [zero_mul] at h2
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with n hn
          have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
          rw [Function.comp_apply, ← mul_assoc, ← Real.rpow_add hn']
          congr 2
          ring
    · have h0 : 𝔠.returnHeight v x ≠ 𝔠.topReturnHeight v := by
        rw [returnHeight_eq_zero_of_kind hx]; omega
      simp only [if_neg hx, if_neg h0, mul_zero]
      exact tendsto_const_nhds
  refine (tendsto_finsetSum Finset.univ fun x _ => key x).congr fun n => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [stackRun_lateReturnPaths, tsum_fintype,
    ENNReal.toReal_sum fun x _ => measure_ne_top _ _, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) fun x => (𝔠.stackRun v (lateReturnPathsBy x n)).toReal)

/-- **Where the critical height of the return is zero the tail of the return time is at most
geometric**, with one ratio `r < 1` and one constant for all such vertices. -/
theorem exists_geometric_stackRun_lateReturnPaths :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ K : ℝ, ∀ v, 𝔠.topReturnHeight v = 0 →
      ∀ n, (𝔠.stackRun v (𝔠.lateReturnPaths n)).toReal ≤ K * r ^ n := by
  classical
  obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_stackRun_lateReturnPathsBy (𝔠 := 𝔠)
  refine ⟨r, hr0, hr1, Fintype.card {x // 𝔠.kind x = .outlet} * K, fun v hv n => ?_⟩
  rw [stackRun_lateReturnPaths, tsum_fintype, ENNReal.toReal_sum fun x _ => measure_ne_top _ _]
  refine (Finset.sum_le_card_nsmul _ _ (K * r ^ n) fun x _ => hK v x.1 x.2 ?_ n).trans_eq ?_
  · exact Nat.le_zero.1 (hv ▸ Finset.le_sup (f := 𝔠.returnHeight v) (Finset.mem_univ x.1))
  · rw [nsmul_eq_mul, Finset.card_univ, mul_assoc]

/-- **The return time has a finite mean exactly where the critical height is zero**: the expected
number of visits of the returning runs from `v`, read as the sum of its tails
(`RecursiveMarkovChain.tsum_stackRun_lateReturnPaths`), is finite iff every pair `(v, x)`
has critical height zero. -/
theorem tsum_stackRun_lateReturnPaths_ne_top_iff (v : V) :
    ∑' n, 𝔠.stackRun v (𝔠.lateReturnPaths n) ≠ ⊤ ↔ 𝔠.topReturnHeight v = 0 := by
  constructor
  · intro h
    by_contra h0
    have hv := Nat.one_le_iff_ne_zero.2 h0
    have hs : Summable fun n => (𝔠.stackRun v (𝔠.lateReturnPaths n)).toReal :=
      ENNReal.summable_toReal h
    have hc := topReturnTailConstant_pos hv
    have hev := (tendsto_rpow_mul_stackRun_lateReturnPaths hv).eventually
      (lt_mem_nhds (half_lt_self hc))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
    have hharm : ¬Summable fun n : ℕ => ((n : ℝ))⁻¹ := Real.not_summable_natCast_inv
    refine hharm ((summable_nat_add_iff N).1 ?_)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (((summable_nat_add_iff N).2 hs).mul_left (𝔠.topReturnTailConstant v / 2)⁻¹)
    obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
    have hpos : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.2 h2
    have hle : ((n + N : ℕ) : ℝ) ^ ((2 : ℝ) ^ 𝔠.topReturnHeight v)⁻¹ ≤ (n + N : ℕ) :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 h2)
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans_eq (Real.rpow_one _)
    have h3 := h1.le.trans (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg)
    rw [inv_le_iff_one_le_mul₀ hpos, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (half_pos hc),
      one_mul, mul_comm]
    exact h3
  · intro h
    obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_stackRun_lateReturnPaths (𝔠 := 𝔠)
    have hs : Summable fun n => (𝔠.stackRun v (𝔠.lateReturnPaths n)).toReal :=
      Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (hK v h)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left K)
    have h1 := hs.tsum_ofReal_ne_top
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h1

/-- **The critical height of a returnable pair counts critical classes on one path**: it is the
greatest number of critical classes of the pair law that finish surely met on a downward path of a
derivation from the pair. -/
theorem isGreatest_returnHeight [DecidableEq 𝔠.ReturnPair] {v x : V} (h : 𝔠.CanReturnBy v x) :
    IsGreatest {ℓ : ℕ | ∃ τ : 𝔠.finiteReturnPairSkeleton.Derivation ⟨(v, x), h⟩,
      ∃ ν : DerivationNodes.Node τ,
        (Skeleton.finishingCriticalClassesOnPath 𝔠.finitePairLaw ν).ncard = ℓ} (𝔠.returnHeight v x)
            := by
  have key := Skeleton.isGreatest_criticalHeight (isProperLaw_finitePairLaw (𝔠 := 𝔠))
    (R := ⟨(v, x), h⟩) (by rw [extinctionVector_finitePairLaw]; exact one_pos)
  have hh : 𝔠.returnHeight v x =
      𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := by
    rw [returnHeight, dif_pos h]
    congr!
  rw [hh]
  refine (congrArg (IsGreatest · _) (Set.ext fun ℓ => exists_congr fun τ => ?_)).mp key
  exact and_iff_right (RootConditioning.prob_pos isPositiveLaw_finitePairLaw τ)

end RecursiveMarkovChain

end PricedGrammars
