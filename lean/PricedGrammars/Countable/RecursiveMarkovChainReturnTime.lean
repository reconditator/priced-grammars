/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.RecursiveMarkovChainReturnPairSkeleton
import PricedGrammars.Classical.NonnegKernel.ChainLastExitReversal
import PricedGrammars.Countable.SizeStrataCoefficients

/-!
# The visits of a returning run and the size of a derivation

The number of visits of a run that returns by an outlet is the size of the derivation that describes
it. For an outlet `x` returnable from `v`, the probability that the run from `v` is at `x` with no
call pending after `n` steps is the total weight of the derivations from `(v, x)` with `n + 1` nodes
on the skeleton of returnable pairs.

## Main definitions

* `RecursiveMarkovChain.discountTable` — the weight table of the returnable pairs with a factor `a`
  at every production.
* `RecursiveMarkovChain.stackDiscount` — the probabilities of being at `x` with no call pending
  after `n` steps, summed over `n` with the factors `a ^ (n + 1)`.

## Main results

* `RecursiveMarkovChain.stackKernel_pow_eq_strataSum` — the powers of the kernel of the
  configurations are the size strata of the skeleton of returnable pairs, the total weights of the
  derivations of one size.
* `RecursiveMarkovChain.stackRun_eval_eq` — the same powers as probabilities of the run.
* `RecursiveMarkovChain.stackDiscount_nil` — the discounted probabilities of being at `x` with no
  call pending sum to the total weight of the derivations at the discounted table.

## Modeling decisions

* A configuration is a list of pending calls and a vertex; a step is a step of the configuration, so
  a call and the outlet of its callee are visits of their own.
* A discount is a factor `a` in `[0, ∞]` at every visit, not only one below one.

## Scope

The vertices are countable; a routine may have any number of outlets, and the chain need not return
with probability one. How fast these probabilities decrease in `n` is not treated here.

## Tags

recursive Markov chain, return time, size of a derivation, size stratum, returnable pair
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

open CountableSkeleton NonnegKernel

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-! ### The discounted totals -/

variable (𝔠) in
/-- The table of the returnable pairs with a factor `a` at every production. -/
def discountTable (a : ℝ≥0∞) (r : 𝔠.ReturnPair) (p : 𝔠.returnPairSkeleton.Production r) : ℝ≥0∞ :=
  a * 𝔠.returnWeightTable r p

theorem generatingMap_discountTable (a : ℝ≥0∞) (f : 𝔠.ReturnPair → ℝ≥0∞) (r : 𝔠.ReturnPair) :
    𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a) f r =
      a * 𝔠.returnPairSkeleton.generatingMap 𝔠.returnWeightTable f r := by
  rw [generatingMap_apply, generatingMap_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => mul_assoc _ _ _

open scoped Classical in
/-- A function on the returnable pairs, extended by zero to all pairs of vertices. -/
def extendPair (f : 𝔠.ReturnPair → ℝ≥0∞) (v x : V) : ℝ≥0∞ :=
  if h : 𝔠.CanReturnBy v x then f ⟨(v, x), h⟩ else 0

omit [Countable V] in
theorem extendPair_eq_zero (f : 𝔠.ReturnPair → ℝ≥0∞) {v x : V} (h : ¬𝔠.CanReturnBy v x) :
    extendPair f v x = 0 := dif_neg h

omit [Countable V] in
theorem extendPair_coe (f : 𝔠.ReturnPair → ℝ≥0∞) :
    (fun q : 𝔠.ReturnPair => extendPair f q.1.1 q.1.2) = f := funext fun q => dif_pos q.2

theorem extendPair_generatingMap_ordinary (a : ℝ≥0∞) (f : 𝔠.ReturnPair → ℝ≥0∞) {v : V}
    (hv : 𝔠.kind v = .ordinary) (x : V) :
    extendPair (𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a) f) v x =
      a * ∑' w, 𝔠.transition v w * extendPair f w x := by
  by_cases h : 𝔠.CanReturnBy v x
  · rw [extendPair, dif_pos h, generatingMap_discountTable]
    conv_lhs => rw [← extendPair_coe f]
    rw [generatingMap_returnWeightTable_ordinary (fun _ _ => extendPair_eq_zero f) hv]
  · rw [extendPair_eq_zero _ h, eq_comm]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun w => ?_)
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    exact h (.ordinary hv h1.1 (by by_contra h'; exact h1.2 (extendPair_eq_zero f h')))

open scoped Classical in
theorem extendPair_generatingMap_outlet (a : ℝ≥0∞) (f : 𝔠.ReturnPair → ℝ≥0∞) {v : V}
    (hv : 𝔠.kind v = .outlet) (x : V) :
    extendPair (𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a) f) v x =
      if x = v then a else 0 := by
  by_cases h : 𝔠.CanReturnBy v x
  · rw [extendPair, dif_pos h, generatingMap_discountTable]
    conv_lhs => rw [← extendPair_coe f]
    rw [generatingMap_returnWeightTable_outlet hv, mul_one, if_pos ((canReturnBy_outlet_iff hv).1
        h)]
  · rw [extendPair_eq_zero _ h, if_neg fun h' => h ((canReturnBy_outlet_iff hv).2 h')]

theorem extendPair_generatingMap_call (a : ℝ≥0∞) (f : 𝔠.ReturnPair → ℝ≥0∞) {c : V}
    (hc : 𝔠.kind c = .call) (x : V) :
    extendPair (𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a) f) c x =
      a * ∑' y, extendPair f (𝔠.inlet c) y * extendPair f (𝔠.returnVertex c y) x := by
  by_cases h : 𝔠.CanReturnBy c x
  · rw [extendPair, dif_pos h, generatingMap_discountTable]
    conv_lhs => rw [← extendPair_coe f]
    rw [generatingMap_returnWeightTable_call (fun _ _ => extendPair_eq_zero f) hc]
  · rw [extendPair_eq_zero _ h, eq_comm]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun y => ?_)
    by_contra h0
    have h1 := mul_ne_zero_iff.1 h0
    have h2 : 𝔠.CanReturnBy (𝔠.inlet c) y := by
      by_contra h'; exact h1.1 (extendPair_eq_zero f h')
    exact h (.call hc (mem_outlets_of_canReturnBy h2) h2
      (by by_contra h'; exact h1.2 (extendPair_eq_zero f h')))

/-! ### The runs on stack configurations with a discount at every visit -/

open scoped Classical in
variable (𝔠) in
/-- The discounted probability `Σ_n a^{n+1}·P(the run is at x with no call pending after n steps)`,
from the configuration `(σ, v)`. -/
def stackDiscount (a : ℝ≥0∞) (x : V) : List V × V → ℝ≥0∞ :=
  (a • 𝔠.stackKernel).potential fun b => if b = ([], x) then a else 0

omit [Countable V] in
open scoped Classical in
theorem stackDiscount_eq (a : ℝ≥0∞) (x : V) (b : List V × V) :
    𝔠.stackDiscount a x b =
      (if b = ([], x) then a else 0) + a * (𝔠.stackKernel • 𝔠.stackDiscount a x) b := by
  have h := congrFun (NonnegKernel.potential_eq (a • 𝔠.stackKernel)
    fun b : List V × V => if b = ([], x) then a else 0) b
  rw [Pi.add_apply, smul_assoc] at h
  exact h

omit [Countable V] in
theorem stackDiscount_apply (a : ℝ≥0∞) (x : V) (b : List V × V) :
    𝔠.stackDiscount a x b = ∑' n, a ^ (n + 1) * (𝔠.stackKernel ^ n) b ([], x) := by
  classical
  unfold stackDiscount
  rw [potential_apply]
  refine tsum_congr fun n => ?_
  rw [smul_pow, smul_assoc, Pi.smul_apply, NonnegKernel.smul_apply, smul_eq_mul]
  simp only [mul_ite, mul_zero, tsum_ite_eq]
  rw [pow_succ, mul_assoc, mul_comm a]

/-- What is left of the run after it comes to the outlet `y` of the running routine: with no call
pending, `1` at `y = x` and `0` otherwise; with a call pending, the discounted probability
`RecursiveMarkovChain.stackDiscount` from the return vertex of the last call at `y`. -/
def afterOutlet (a : ℝ≥0∞) (x : V) (σ : List V) (y : V) : ℝ≥0∞ :=
  open scoped Classical in
  match σ with
  | [] => if y = x then 1 else 0
  | c :: σ => 𝔠.stackDiscount a x (σ, 𝔠.returnVertex c y)

omit [Countable V] in
theorem mul_afterOutlet_le (a : ℝ≥0∞) (x : V) (σ : List V) {y : V} (hy : 𝔠.kind y = .outlet) :
    a * afterOutlet (𝔠 := 𝔠) a x σ y ≤ 𝔠.stackDiscount a x (σ, y) := by
  classical
  rw [stackDiscount_eq]
  cases σ with
  | nil =>
    unfold afterOutlet
    split_ifs with h h' h'
    · rw [mul_one]; exact le_self_add
    · exact absurd (by rw [h]) h'
    · rw [mul_zero]; exact zero_le
    · rw [mul_zero]; exact zero_le
  | cons c σ => rw [stackKernel_smul_outlet_cons hy]; exact le_add_self

theorem tsum_iterate_mul_afterOutlet_le (a : ℝ≥0∞) (x : V) (n : ℕ) : ∀ (σ : List V) (v : V),
    ∑' y, extendPair ((𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a))^[n] 0) v y *
        afterOutlet (𝔠 := 𝔠) a x σ y ≤ 𝔠.stackDiscount a x (σ, v) := by
  classical
  induction n with
  | zero =>
    intro σ v
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun y => ?_) zero_le
    have : extendPair (0 : 𝔠.ReturnPair → ℝ≥0∞) v y = 0 := by unfold extendPair; split_ifs <;> rfl
    rw [Function.iterate_zero, id, this, zero_mul]
  | succ n ih =>
    intro σ v
    rw [Function.iterate_succ_apply']
    set f := (𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a))^[n] 0
    have hstep : a * (𝔠.stackKernel • 𝔠.stackDiscount a x) (σ, v) ≤ 𝔠.stackDiscount a x (σ, v) := by
      conv_rhs => rw [stackDiscount_eq]
      exact le_add_self
    rcases h : 𝔠.kind v with _ | _ | _
    · simp_rw [extendPair_generatingMap_outlet a f h, ite_mul, zero_mul, tsum_ite_eq]
      exact mul_afterOutlet_le a x σ h
    · refine le_trans ?_ hstep
      rw [stackKernel_smul_ordinary h]
      simp_rw [extendPair_generatingMap_ordinary a f h, mul_assoc]
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ a
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun w => ?_
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (ih σ w) _
    · refine le_trans ?_ hstep
      rw [stackKernel_smul_call h]
      simp_rw [extendPair_generatingMap_call a f h, mul_assoc]
      rw [ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ a
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (ih (v :: σ) (𝔠.inlet v))
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (ih σ (𝔠.returnVertex v y)) _

variable (𝔠) in
/-- A table `T` on the pairs of vertices composed along the pending calls: with none, `T v x`; with
the call `c` on top, the sum over `y` of `T v y` times the value from the return vertex of `c` at
`y`. -/
def stackTotal (T : V → V → ℝ≥0∞) (x : V) : List V → V → ℝ≥0∞
  | [], v => T v x
  | c :: σ, v => ∑' y, T v y * stackTotal T x σ (𝔠.returnVertex c y)

/-- **The discounted runs are at most the discounted totals**, composed along the pending calls.
Here `x` is an outlet. -/
theorem stackDiscount_le (a : ℝ≥0∞) (x : V) (hx : 𝔠.kind x = .outlet) (b : List V × V) :
    𝔠.stackDiscount a x b ≤ 𝔠.stackTotal
      (extendPair (𝔠.returnPairSkeleton.extinctionVector (𝔠.discountTable a))) x b.1 b.2 := by
  classical
  set e := 𝔠.returnPairSkeleton.extinctionVector (𝔠.discountTable a) with he
  have hfix : 𝔠.returnPairSkeleton.generatingMap (𝔠.discountTable a) e = e :=
    generatingMap_extinctionVector _
  refine potential_le_of_le (a • 𝔠.stackKernel)
    (y := fun b => 𝔠.stackTotal (extendPair e) x b.1 b.2) (fun b => ?_) b
  obtain ⟨σ, v⟩ := b
  rw [Pi.add_apply, smul_assoc, Pi.smul_apply, smul_eq_mul]
  rcases h : 𝔠.kind v with _ | _ | _
  · have hT := fun y => extendPair_generatingMap_outlet (𝔠 := 𝔠) a e h y
    rw [hfix] at hT
    cases σ with
    | nil =>
      rw [stackKernel_smul_outlet_nil h, mul_zero, add_zero]
      simp only [stackTotal]
      split_ifs with hv
      · obtain rfl : v = x := congrArg Prod.snd hv
        rw [hT, if_pos rfl]
      · exact zero_le
    | cons c σ =>
      rw [stackKernel_smul_outlet_cons h, if_neg (by simp), zero_add]
      simp only [stackTotal]
      simp_rw [hT, ite_mul, zero_mul, tsum_ite_eq]
      exact le_rfl
  · have hT := fun y => extendPair_generatingMap_ordinary (𝔠 := 𝔠) a e h y
    rw [hfix] at hT
    have hne : ¬((σ, v) : List V × V) = ([], x) := by
      intro he'
      obtain rfl : v = x := congrArg Prod.snd he'
      rw [hx] at h; cases h
    rw [stackKernel_smul_ordinary h, if_neg hne, zero_add]
    refine le_of_eq ?_
    cases σ with
    | nil => exact (hT x).symm
    | cons c σ =>
      simp only [stackTotal]
      simp_rw [hT, mul_assoc]
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc]
  · have hT := fun y => extendPair_generatingMap_call (𝔠 := 𝔠) a e h y
    rw [hfix] at hT
    have hne : ¬((σ, v) : List V × V) = ([], x) := by
      intro he'
      obtain rfl : v = x := congrArg Prod.snd he'
      rw [hx] at h; cases h
    rw [stackKernel_smul_call h, if_neg hne, zero_add]
    refine le_of_eq ?_
    cases σ with
    | nil => exact (hT x).symm
    | cons c σ =>
      simp only [stackTotal]
      simp_rw [hT, mul_assoc]
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      simp_rw [mul_assoc]

/-- **The discounted runs are the discounted totals**: with a factor `a` at every visit, the runs
from `v` that return by `x` have the tree total of the table of the returnable pairs with a factor
`a` at every production. -/
theorem stackDiscount_nil (a : ℝ≥0∞) {v x : V} (h : 𝔠.CanReturnBy v x) :
    𝔠.stackDiscount a x ([], v) =
      𝔠.returnPairSkeleton.extinctionVector (𝔠.discountTable a) ⟨(v, x), h⟩ := by
  classical
  refine le_antisymm ((stackDiscount_le a x h.kind ([], v)).trans_eq (dif_pos h)) ?_
  rw [extinctionVector_apply_eq_iSup]
  refine iSup_le fun n => le_trans ?_ (tsum_iterate_mul_afterOutlet_le a x n [] v)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum x)
  rw [extendPair, dif_pos h]
  simp [afterOutlet]

/-! ### The number of visits is the size of the derivation -/

/-- **A run with `n + 1` visits is a derivation of size `n + 1`**: the probability that the run on
stack configurations from `v` is at the outlet `x` with no call pending after `n` steps is the
sum, over the derivations of size `n + 1` from `(v, x)` on the skeleton of returnable pairs, of the
products of the probabilities of their steps. -/
theorem stackKernel_pow_eq_strataSum {v x : V} (h : 𝔠.CanReturnBy v x) (n : ℕ) :
    (𝔠.stackKernel ^ n) ([], v) ([], x) =
      𝔠.returnPairSkeleton.strataSum 𝔠.returnWeightTable ⟨(v, x), h⟩ (n + 1) 1 := by
  have hdisc : ∀ a : ℝ≥0∞, ∑' n, a ^ (n + 1) * (𝔠.stackKernel ^ n) ([], v) ([], x) =
      ∑' n, a ^ n * 𝔠.returnPairSkeleton.strataSum 𝔠.returnWeightTable ⟨(v, x), h⟩ n 1 := by
    intro a
    rw [← stackDiscount_apply, stackDiscount_nil a h, ← tsum_derivMass_const_mul, tsum_derivMass]
    rfl
  let b : ℕ → ℝ≥0∞ := fun n => n.casesOn 0 fun n => (𝔠.stackKernel ^ n) ([], v) ([], x)
  have hb : ∀ a : ℝ≥0∞, ∑' n, a ^ n * b n =
      ∑' n, a ^ (n + 1) * (𝔠.stackKernel ^ n) ([], v) ([], x) := by
    intro a
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp [b]
  have hfin : ∑' n, 𝔠.returnPairSkeleton.strataSum 𝔠.returnWeightTable ⟨(v, x), h⟩ n 1 ≠ ⊤ := by
    have h1 := tsum_derivMass_const_mul 1 𝔠.returnWeightTable (⟨(v, x), h⟩ : 𝔠.ReturnPair)
    simp only [one_pow, one_mul] at h1
    rw [← h1, tsum_derivMass, extinctionVector_returnWeightTable]
    exact returnProb_ne_top _ _
  have hfin' : ∑' n, b n ≠ ⊤ := by
    have h1 := (hb 1).trans (hdisc 1)
    simp only [one_pow, one_mul] at h1
    rw [h1]; exact hfin
  have key := ENNReal.eq_of_tsum_mul_pow_eq hfin' hfin fun a _ _ => (hb _).trans (hdisc _)
  exact congrFun key (n + 1)

/-- The probability that the run on stack configurations from `v` is at the vertex `x` with no call
pending after `n` steps is an entry of the `n`-th power of the kernel. -/
theorem stackRun_eval_eq (v x : V) (n : ℕ) :
    𝔠.stackRun v {ω | ω n = some ([], x)} = (𝔠.stackKernel ^ n) ([], v) ([], x) := by
  classical
  unfold stackRun
  rw [pathLaw_eval_eq_some, tsum_eq_single (([], v) : List V × V)]
  · simp
  · intro i hi
    rw [MeasureTheory.Measure.dirac_apply]
    simp [hi.symm]

end RecursiveMarkovChain

end PricedGrammars
