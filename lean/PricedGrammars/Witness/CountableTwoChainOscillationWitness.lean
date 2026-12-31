/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Classical.NonnegKernel.GenerationMeans
import PricedGrammars.Countable.BoundedRefsExhaustion
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.OneClassShareScaleReadOff

/-!
# Two chains with a log-periodic tail

The grammar `S → ⟨A_0⟩ | ⟨B_0⟩ | a` at `(1/3, 1/3, 1/3)`, `A_k → ⟨A_{k+1}⟩ | a` and
`B_k → ⟨B_{k+1}⟩ | b` (`k ≥ 0`) with pass probabilities `f_±(k+2)/f_±(k+1)`, where
`f_±(t) = t^{−1/2}·(1 ± (1/5)·sin(ln t))`. Each tail is strictly decreasing, so every row is
strictly positive, and a chain from `A_0` (or `B_0`) reaches depth `n` with probability
`f_±(n+1)`. The skeleton is acyclic under the law (no rule returns to itself) and the law is
reducible. The law finishes, at infinite expected size; the global rate is one at every rule and
is not attained. At every chain rule the read-off at share scale `𝔰` converges, as `𝔰 ↓ 1` at the
unit charge, to pass share one.

## Main definitions

* `CountableSkeleton.TwoChainOscillationWitness.tail` — `f_±(t)`.
* `CountableSkeleton.TwoChainOscillationWitness.passProb` — `f_±(k+2)/f_±(k+1)`.
* `CountableSkeleton.TwoChainOscillationWitness.twoChains` — the skeleton on
  `Option (Bool × ℕ)` (`none` for `S`, `some (true, k)` for `A_k`, `some (false, k)` for `B_k`).
* `CountableSkeleton.TwoChainOscillationWitness.law` — the law.

## Main results

* `CountableSkeleton.TwoChainOscillationWitness.tail_strictAntiOn`,
  `CountableSkeleton.TwoChainOscillationWitness.isPositiveLaw_law` — each tail is strictly
  decreasing on `(0, ∞)`; the law is strictly positive.
* `CountableSkeleton.TwoChainOscillationWitness.one_sub_heightMass_chain` — from `A_0` (`B_0`) a
  node at depth `n` has probability `f_±(n+1)`.
* `CountableSkeleton.TwoChainOscillationWitness.pow_apply_self_eq_zero`,
  `CountableSkeleton.TwoChainOscillationWitness.not_isIrreducible` — no rule returns to itself;
  the mean matrix is reducible.
* `CountableSkeleton.TwoChainOscillationWitness.isFinishing_law`,
  `CountableSkeleton.TwoChainOscillationWitness.expectedSize_law` — the law finishes, at infinite
  expected size from every rule.
* `CountableSkeleton.TwoChainOscillationWitness.globalRate_law` — the global rate is one at every
  rule and is not attained.
* `CountableSkeleton.TwoChainOscillationWitness.tendsto_shareScaleReadOff_pass` — at every chain
  rule the read-off of the pass production tends to one as `𝔰 ↓ 1`, at the unit charge.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is assembled by
  `PMF.ofFintype`.
* "A node at depth `n`" is the complement of the derivations of height at most `n`, read through
  `CountableSkeleton.heightMass`.
* The amplitude is `1/5`.

## Scope

* A witness: one law on one skeleton. The behaviour of the read-off at `S` as `𝔰 ↓ 1` (the ratio of
  the two chains' discounted charges oscillates and the read-off does not converge) is
  `CountableSkeleton.TwoChainOscillationWitness.not_tendsto_shareScaleReadOff_start`, in
  `PricedGrammars.Witness.CountableTwoChainOscillationLimitSetWitness`.

## Tags

witness, countable skeleton, chain grammar, acyclic, log-periodic tail, read-off, share scale,
global rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoChainOscillationWitness

/-! ### The tails -/

/-- The sign `+1` on the `A`-chain (`true`) and `−1` on the `B`-chain (`false`). -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- **The tail** `f_±(t) = t^{−1/2}·(1 ± (1/5)·sin(ln t))`. The formula reads `0` at `t ≤ 0`. -/
def tail (b : Bool) (t : ℝ) : ℝ :=
  t ^ (-(1 / 2 : ℝ)) * (1 + sgn b * (1 / 5) * Real.sin (Real.log t))

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem factor_mem (b : Bool) (x : ℝ) :
    4 / 5 ≤ 1 + sgn b * (1 / 5) * Real.sin x ∧ 1 + sgn b * (1 / 5) * Real.sin x ≤ 6 / 5 := by
  have h1 := Real.neg_one_le_sin x
  have h2 := Real.sin_le_one x
  cases b <;> simp only [sgn, if_true, Bool.false_eq_true, if_false] <;> constructor <;> linarith

theorem tail_one (b : Bool) : tail b 1 = 1 := by simp [tail]

theorem tail_pos (b : Bool) {t : ℝ} (ht : 0 < t) : 0 < tail b t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (by linarith [(factor_mem b (Real.log t)).1])

theorem tail_le (b : Bool) {t : ℝ} (ht : 0 < t) : tail b t ≤ 6 / 5 * t ^ (-(1 / 2 : ℝ)) := by
  rw [tail, mul_comm]
  exact mul_le_mul_of_nonneg_right (factor_mem b _).2 (Real.rpow_nonneg ht.le _)

theorem le_tail (b : Bool) {t : ℝ} (ht : 0 < t) : 4 / 5 * t ^ (-(1 / 2 : ℝ)) ≤ tail b t := by
  rw [tail, mul_comm (t ^ _)]
  exact mul_le_mul_of_nonneg_right (factor_mem b _).1 (Real.rpow_nonneg ht.le _)

/-- **Each tail is strictly decreasing** on `(0, ∞)`: its derivative is
`t^{−3/2}·(−(1 ± (1/5) sin ln t)/2 ± (1/5) cos ln t) < 0`. -/
theorem tail_strictAntiOn (b : Bool) : StrictAntiOn (tail b) (Set.Ioi 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (tail b)
      (-(1 / 2) * x ^ (-(1 / 2 : ℝ) - 1) * (1 + sgn b * (1 / 5) * Real.sin (Real.log x)) +
        x ^ (-(1 / 2 : ℝ)) * (sgn b * (1 / 5) * (Real.cos (Real.log x) * x⁻¹))) x := by
    intro x hx
    have hx0 : x ≠ 0 := (Set.mem_Ioi.1 hx).ne'
    have h1 := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx0)
    have h2 := (((Real.hasDerivAt_log hx0).sin).const_mul (sgn b * (1 / 5))).const_add 1
    exact h1.mul h2
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt
    |>.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  have hx0 : 0 < x := hx
  rw [(hd x hx).deriv]
  have hp : x ^ (-(1 / 2 : ℝ)) * x⁻¹ = x ^ (-(1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub hx0, Real.rpow_one, ← div_eq_mul_inv]
  have hq : 0 < x ^ (-(1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hx0 _
  have hs1 := Real.neg_one_le_sin (Real.log x)
  have hs2 := Real.sin_le_one (Real.log x)
  have hc1 := Real.neg_one_le_cos (Real.log x)
  have hc2 := Real.cos_le_one (Real.log x)
  have key : x ^ (-(1 / 2 : ℝ)) * (sgn b * (1 / 5) * (Real.cos (Real.log x) * x⁻¹)) =
      x ^ (-(1 / 2 : ℝ) - 1) * (sgn b * (1 / 5) * Real.cos (Real.log x)) := by
    rw [← hp]; ring
  rw [key, show -(1 / 2) * x ^ (-(1 / 2 : ℝ) - 1) *
      (1 + sgn b * (1 / 5) * Real.sin (Real.log x)) + x ^ (-(1 / 2 : ℝ) - 1) *
      (sgn b * (1 / 5) * Real.cos (Real.log x)) = x ^ (-(1 / 2 : ℝ) - 1) *
      (-(1 / 2) * (1 + sgn b * (1 / 5) * Real.sin (Real.log x)) +
        sgn b * (1 / 5) * Real.cos (Real.log x)) by ring]
  refine mul_neg_of_pos_of_neg hq ?_
  cases b <;> simp only [sgn, if_true, Bool.false_eq_true, if_false] <;> linarith

/-- **The tails tend to zero.** -/
theorem tendsto_tail (b : Bool) : Tendsto (tail b) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (6 / 5)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (tail_pos b ht).le
  · filter_upwards [eventually_gt_atTop 0] with t ht using tail_le b ht

/-- The pass probability `f(k+2)/f(k+1)` at level `k`. -/
def passProb (b : Bool) (k : ℕ) : ℝ := tail b (k + 2) / tail b (k + 1)

theorem passProb_pos (b : Bool) (k : ℕ) : 0 < passProb b k :=
  div_pos (tail_pos b (by positivity)) (tail_pos b (by positivity))

theorem passProb_lt_one (b : Bool) (k : ℕ) : passProb b k < 1 := by
  rw [passProb, div_lt_one (tail_pos b (by positivity))]
  exact tail_strictAntiOn b (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    (by linarith)

/-! ### The skeleton and the law -/

/-- The productions: three at the start `S` (`none`), two at each chain rule. -/
abbrev ChainProduction : Option (Bool × ℕ) → Type
  | none => Fin 3
  | some _ => Fin 2

/-- Finitely many productions at every rule. -/
instance instFintypeChainProduction (R : Option (Bool × ℕ)) : Fintype (ChainProduction R) := by
  cases R <;> exact inferInstanceAs (Fintype (Fin _))

/-- Productions are compared by their index. -/
instance instDecidableEqChainProduction (R : Option (Bool × ℕ)) :
    DecidableEq (ChainProduction R) := by
  cases R <;> exact inferInstanceAs (DecidableEq (Fin _))

/-- Every rule has a production. -/
instance instNonemptyChainProduction (R : Option (Bool × ℕ)) : Nonempty (ChainProduction R) := by
  cases R <;> exact inferInstanceAs (Nonempty (Fin _))

/-- The references of the productions: `S → ⟨A_0⟩ | ⟨B_0⟩ | a`, and at the chain rule `(b, k)`
(`A_k` for `b = true`, `B_k` for `b = false`) the pass production `⟨(b, k+1)⟩` and a terminal
one. -/
def mult : ∀ R, ChainProduction R → Option (Bool × ℕ) →₀ ℕ
  | none, p => ![Finsupp.single (some (true, 0)) 1, Finsupp.single (some (false, 0)) 1, 0] p
  | some (b, k), p => if p = 0 then Finsupp.single (some (b, k + 1)) 1 else 0

/-- **The two chains** `S → ⟨A_0⟩ | ⟨B_0⟩ | a`, `A_k → ⟨A_{k+1}⟩ | a`, `B_k → ⟨B_{k+1}⟩ | b`, on
the rules `Option (Bool × ℕ)` (`none` for `S`, `some (true, k)` for `A_k`, `some (false, k)` for
`B_k`). -/
abbrev twoChains : CountableSkeleton (Option (Bool × ℕ)) where
  Production := ChainProduction
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult := mult

/-- The rows as real numbers: `(1/3, 1/3, 1/3)` at `S`, `(f(k+2)/f(k+1), rest)` at a chain
rule. -/
def realRow : ∀ R, ChainProduction R → ℝ
  | none, _ => 1 / 3
  | some (b, k), p => if p = 0 then passProb b k else 1 - passProb b k

theorem realRow_nonneg : ∀ R (p : ChainProduction R), 0 ≤ realRow R p
  | none, _ => by simp [realRow]
  | some (b, k), p => by
    simp only [realRow]
    split_ifs
    · exact (passProb_pos b k).le
    · linarith [passProb_lt_one b k]

theorem realRow_pos : ∀ R (p : ChainProduction R), 0 < realRow R p
  | none, _ => by simp [realRow]
  | some (b, k), p => by
    simp only [realRow]
    split_ifs
    · exact passProb_pos b k
    · linarith [passProb_lt_one b k]

theorem sum_realRow : ∀ R, ∑ p : ChainProduction R, realRow R p = 1
  | none => by
    change ∑ p : Fin 3, realRow none p = 1
    simp [realRow]
  | some (b, k) => by
    change ∑ p : Fin 2, realRow (some (b, k)) p = 1
    simp [realRow, Fin.sum_univ_two]

/-- **The law** of the two chains: `(1/3, 1/3, 1/3)` at `S`, `(f_±(k+2)/f_±(k+1), rest)` at the
chain rules, read in `[0, ∞]`. -/
def law : twoChains.ProperLaw where
  productionLaw R := PMF.ofFintype (fun p => ENNReal.ofReal (realRow R p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => realRow_nonneg R p, sum_realRow,
      ENNReal.ofReal_one])

theorem law_rows (R : Option (Bool × ℕ)) (p : ChainProduction R) :
    law.rows R p = ENNReal.ofReal (realRow R p) := rfl

/-- **The law of the two chains is strictly positive**: each tail is strictly decreasing, so every
pass probability lies strictly between zero and one. -/
theorem isPositiveLaw_law : IsPositiveLaw law := fun R p => by
  change 0 < law.rows R p
  rw [law_rows]
  exact ENNReal.ofReal_pos.2 (realRow_pos R p)

/-! ### The mean matrix and the tree system -/

/-- The mean matrix at a chain rule: `(M y)(b, k) = (f(k+2)/f(k+1))·y(b, k+1)`. Here the law is the
law of the two chains. -/
theorem meanMatrix_smul_some (y : Option (Bool × ℕ) → ℝ≥0∞) (b : Bool) (k : ℕ) :
    (twoChains.meanMatrix law.rows • y) (some (b, k)) =
      ENNReal.ofReal (passProb b k) * y (some (b, k + 1)) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 2, ENNReal.ofReal (realRow (some (b, k)) p) *
    ∑ S ∈ (mult (some (b, k)) p).support, ((mult (some (b, k)) p S : ℕ) : ℝ≥0∞) * y S = _
  simp [Fin.sum_univ_two, realRow, mult]

/-- The mean matrix at the start: `(M y)(S) = y(A_0)/3 + y(B_0)/3`. Here the law is the law of the
two chains. -/
theorem meanMatrix_smul_none (y : Option (Bool × ℕ) → ℝ≥0∞) :
    (twoChains.meanMatrix law.rows • y) none =
      ENNReal.ofReal (1 / 3) * y (some (true, 0)) +
        ENNReal.ofReal (1 / 3) * y (some (false, 0)) := by
  rw [meanMatrix_smul_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (realRow none p) *
    ∑ S ∈ (mult none p).support, ((mult none p S : ℕ) : ℝ≥0∞) * y S = _
  simp [Fin.sum_univ_three, realRow, mult]

/-- The tree system at a chain rule: `T(s)(b, k) = p_k·s(b, k+1) + (1 − p_k)`. Here `p_k` is the
pass probability `f(k+2)/f(k+1)` and the law is the law of the two chains. -/
theorem generatingMap_some (s : Option (Bool × ℕ) → ℝ≥0∞) (b : Bool) (k : ℕ) :
    twoChains.generatingMap law.rows s (some (b, k)) =
      ENNReal.ofReal (passProb b k) * s (some (b, k + 1)) + ENNReal.ofReal (1 - passProb b k) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 2, ENNReal.ofReal (realRow (some (b, k)) p) *
    ((mult (some (b, k)) p).prod fun S k => s S ^ k) = _
  simp [Fin.sum_univ_two, realRow, mult]

/-- The tree system at the start: `T(s)(S) = (s(A_0) + s(B_0) + 1)/3`. Here the law is the law of
the two chains. -/
theorem generatingMap_none (s : Option (Bool × ℕ) → ℝ≥0∞) :
    twoChains.generatingMap law.rows s none =
      ENNReal.ofReal (1 / 3) * s (some (true, 0)) + ENNReal.ofReal (1 / 3) * s (some (false, 0)) +
        ENNReal.ofReal (1 / 3) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 3, ENNReal.ofReal (realRow none p) *
    ((mult none p).prod fun S k => s S ^ k) = _
  simp [Fin.sum_univ_three, realRow, mult]

theorem tail_ratio_nonneg (b : Bool) (k n : ℕ) :
    0 ≤ tail b (k + n + 1) / tail b (k + 1) :=
  div_nonneg (tail_pos b (by positivity)).le (tail_pos b (by positivity)).le

theorem tail_ratio_le_one (b : Bool) (k n : ℕ) : tail b (k + n + 1) / tail b (k + 1) ≤ 1 := by
  rw [div_le_one (tail_pos b (by positivity))]
  exact (tail_strictAntiOn b).antitoneOn (Set.mem_Ioi.2 (by positivity))
    (Set.mem_Ioi.2 (by positivity)) (by linarith)

theorem passProb_mul_ratio (b : Bool) (k n : ℕ) :
    passProb b k * (tail b ((k + 1 : ℕ) + n + 1) / tail b ((k + 1 : ℕ) + 1)) =
      tail b (k + (n + 1) + 1) / tail b (k + 1) := by
  have h2 := (tail_pos b (show (0 : ℝ) < (k : ℝ) + 2 by positivity)).ne'
  rw [passProb]
  push_cast
  rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, show (k : ℝ) + 1 + n + 1 = k + (n + 1) + 1 by ring]
  field_simp

/-- **The generation means along a chain**: `(M^n 𝟙)(b, k) = f(k+n+1)/f(k+1)`. Here the law is the
law of the two chains. -/
theorem meanMatrix_pow_smul_one_some (n : ℕ) (b : Bool) (k : ℕ) :
    (twoChains.meanMatrix law.rows ^ n • fun _ => (1 : ℝ≥0∞)) (some (b, k)) =
      ENNReal.ofReal (tail b (k + n + 1) / tail b (k + 1)) := by
  induction n generalizing k with
  | zero => simp [div_self (tail_pos b (show (0 : ℝ) < k + 1 by positivity)).ne']
  | succ n ih =>
    rw [pow_succ', mul_smul, meanMatrix_smul_some, ih, ← ENNReal.ofReal_mul (passProb_pos b k).le,
      passProb_mul_ratio]
    push_cast
    ring_nf

/-- **The tree system along a chain**: `T^n(0)(b, k) = 1 − f(k+n+1)/f(k+1)`. Here the law is the law
of the two chains. -/
theorem iterate_generatingMap_some (n : ℕ) (b : Bool) (k : ℕ) :
    (twoChains.generatingMap law.rows)^[n] 0 (some (b, k)) =
      ENNReal.ofReal (1 - tail b (k + n + 1) / tail b (k + 1)) := by
  induction n generalizing k with
  | zero => simp [div_self (tail_pos b (show (0 : ℝ) < k + 1 by positivity)).ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply', generatingMap_some, ih,
      ← ENNReal.ofReal_mul (passProb_pos b k).le,
      ← ENNReal.ofReal_add (mul_nonneg (passProb_pos b k).le
        (sub_nonneg.2 (tail_ratio_le_one b (k + 1) n))) (by linarith [passProb_lt_one b k])]
    congr 1
    have h := passProb_mul_ratio b k n
    push_cast at h ⊢
    linear_combination -h

/-- **A chain from `A_0` (or `B_0`) reaches depth `n` with probability `f_±(n+1)`**: the mass of the
derivations with a node at depth `n` is `1 − Q(height ≤ n) = f_±(n+1)`. Here the law is the law of
the two chains. -/
theorem one_sub_heightMass_chain (b : Bool) (n : ℕ) :
    1 - twoChains.heightMass law.rows n (some (b, 0)) = ENNReal.ofReal (tail b (n + 1)) := by
  rw [heightMass_eq_iterate, iterate_generatingMap_some]
  have h1 : tail b ((0 : ℕ) + 1) = 1 := by simpa using tail_one b
  have hle := tail_ratio_le_one b 0 n
  have hnn := tail_ratio_nonneg b 0 n
  rw [h1, div_one] at hle hnn ⊢
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith), sub_sub_cancel]
  congr 1
  push_cast
  ring_nf

/-! ### Finishing, the expected size and the global rate -/

/-- The finishing probabilities are one along every chain. Here the law is the law of the two
chains. -/
theorem extinctionVector_some (b : Bool) (k : ℕ) :
    twoChains.extinctionVector law.rows (some (b, k)) = 1 := by
  set T := twoChains.generatingMap law.rows
  have hmono : Monotone fun n => (T^[n] 0) (some (b, k)) := fun a c h =>
    Monotone.monotone_iterate_of_le_map T.monotone zero_le h _
  have hlim : Tendsto (fun n => (T^[n] 0) (some (b, k))) atTop (𝓝 1) := by
    simp only [T, iterate_generatingMap_some]
    have hn : Tendsto (fun n : ℕ => (k : ℝ) + n + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_atTop_add_const_left _ (k : ℝ)
        tendsto_natCast_atTop_atTop)
    have h := ENNReal.tendsto_ofReal ((((tendsto_tail b).comp hn).div_const
      (tail b (k + 1))).const_sub 1)
    simpa using h
  rw [extinctionVector_apply_eq_iSup]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) hlim

/-- **The law of the two chains finishes** from every rule. -/
theorem isFinishing_law : twoChains.IsFinishing law.rows := by
  funext R
  rcases R with _ | ⟨b, k⟩
  · rw [← generatingMap_extinctionVector, generatingMap_none, extinctionVector_some,
      extinctionVector_some]
    simp only [mul_one, Pi.one_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · exact extinctionVector_some b k

/-- A lower bound on the generation means along a chain: `f(k+n+1)/f(k+1) ≥ (2/3)/(k+n+1)`. -/
theorem le_tail_ratio (b : Bool) (k n : ℕ) :
    2 / 3 / ((k : ℝ) + n + 1) ≤ tail b (k + n + 1) / tail b (k + 1) := by
  have ht : (1 : ℝ) ≤ k + n + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k),
    (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have ht1 : (1 : ℝ) ≤ k + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h1 : ((k : ℝ) + n + 1)⁻¹ ≤ ((k : ℝ) + n + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h2 : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hlo := le_tail b (show (0 : ℝ) < k + n + 1 by linarith)
  have hhi := tail_le b (show (0 : ℝ) < k + 1 by linarith)
  have hpos := tail_pos b (show (0 : ℝ) < k + 1 by linarith)
  rw [div_le_div_iff₀ (by linarith) hpos]
  calc 2 / 3 * tail b (k + 1) ≤ 2 / 3 * (6 / 5) := by nlinarith
    _ = 4 / 5 * 1 := by norm_num
    _ ≤ 4 / 5 * (((k : ℝ) + n + 1) ^ (-(1 / 2 : ℝ)) * ((k : ℝ) + n + 1)) := by
        gcongr
        rw [← inv_le_iff_one_le_mul₀ (by linarith)] at *
        exact h1
    _ ≤ tail b (k + n + 1) * ((k : ℝ) + n + 1) := by nlinarith

/-- **The law of the two chains has infinite expected size along every chain.** -/
theorem expectedSize_some (b : Bool) (k : ℕ) :
    twoChains.expectedSize law.rows (some (b, k)) = ⊤ := by
  rw [expectedSize, NonnegKernel.potential_apply]
  refine top_le_iff.1 ((ENNReal.tsum_inv_add_mul_eq_top (a := 3 / 2 * (k + 1)) (b := 3 / 2)
    (by finiteness) (by finiteness)).symm.le.trans (ENNReal.tsum_le_tsum fun n => ?_))
  rw [show (1 : Option (Bool × ℕ) → ℝ≥0∞) = fun _ => 1 from rfl, meanMatrix_pow_smul_one_some]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (le_tail_ratio b k n))
  have hne : (3 / 2 * ((k : ℝ≥0∞) + 1) + 3 / 2 * n) ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ le_self_add)
    exact ENNReal.mul_pos (by norm_num) (by simp)
  rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hne), ENNReal.toReal_inv,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  congr 1
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  field_simp
  ring

/-- **The law of the two chains has infinite expected size from the start** as well. -/
theorem expectedSize_none : twoChains.expectedSize law.rows none = ⊤ := by
  have h := congrFun (NonnegKernel.potential_eq (twoChains.meanMatrix law.rows) 1) none
  rw [Pi.add_apply, meanMatrix_smul_none] at h
  rw [expectedSize, h]
  refine top_le_iff.1 (le_trans ?_ (le_add_left (le_self_add)))
  rw [← expectedSize, expectedSize_some, ENNReal.mul_top (by norm_num)]

/-- **The law of the two chains has infinite expected size at every rule.** -/
theorem expectedSize_law (R : Option (Bool × ℕ)) : twoChains.expectedSize law.rows R = ⊤ := by
  rcases R with _ | ⟨b, k⟩
  · exact expectedSize_none
  · exact expectedSize_some b k

/-- The generation means from the start: `(M^{n+1} 𝟙)(S) = (f_+(n+1) + f_−(n+1))/3`. Here the law is
the law of the two chains. -/
theorem meanMatrix_pow_succ_smul_one_none (n : ℕ) :
    (twoChains.meanMatrix law.rows ^ (n + 1) • fun _ : Option (Bool × ℕ) => (1 : ℝ≥0∞)) none =
      ENNReal.ofReal (1 / 3) * ENNReal.ofReal (tail true (n + 1)) +
        ENNReal.ofReal (1 / 3) * ENNReal.ofReal (tail false (n + 1)) := by
  rw [pow_succ', mul_smul, meanMatrix_smul_none, meanMatrix_pow_smul_one_some,
    meanMatrix_pow_smul_one_some]
  have h1 : ∀ b, tail b ((0 : ℕ) + 1) = 1 := fun b => by simpa using tail_one b
  simp only [h1, div_one]
  push_cast
  ring_nf

/-- At a rule where the global rate of the law of the two chains is one, that rate is not attained,
the expected size being infinite. -/
theorem not_isGlobalRateAttained_of {R : Option (Bool × ℕ)}
    (h1 : twoChains.globalRate law.rows R = 1) :
    ¬ twoChains.IsGlobalRateAttained law.rows R := by
  rw [isGlobalRateAttained_iff, isRowGrowthRateAttained_iff, ← globalRate_eq, h1, inv_one,
    not_not, PowerSeries.evalENNReal_apply]
  simp only [one_pow, mul_one, coeff_rowSumSeries]
  rw [← NonnegKernel.potential_apply]
  exact expectedSize_law R

/-- **The global rate of the law of the two chains is one along every chain.** -/
theorem globalRate_some (b : Bool) (k : ℕ) :
    twoChains.globalRate law.rows (some (b, k)) = 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  simp only [meanMatrix_pow_smul_one_some]
  refine le_antisymm (ENNReal.limsup_rpow_one_div_le_one fun j =>
    ENNReal.ofReal_le_one.2 (tail_ratio_le_one b k j)) ?_
  refine ENNReal.one_le_limsup_rpow_one_div (c := 2 / 3) (by norm_num) k fun j => ?_
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ ((le_tail_ratio b k j).trans_eq (by ring_nf)))
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  have : (1 : ℝ) ≤ k + j + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k),
    (j.cast_nonneg : (0 : ℝ) ≤ j)]
  nlinarith

theorem one_smul_apply (y : Option (Bool × ℕ) → ℝ≥0∞) (R : Option (Bool × ℕ)) :
    ((1 : NonnegKernel (Option (Bool × ℕ))) • y) R = y R := by
  rw [NonnegKernel.smul_apply]
  simp [NonnegKernel.one_apply]

/-- **The global rate of the law of the two chains is one at the start.** -/
theorem globalRate_none : twoChains.globalRate law.rows none = 1 := by
  rw [globalRate_eq, NonnegKernel.rowGrowthRate]
  have hx : ∀ j : ℕ, ENNReal.ofReal (2 / 9 / ((j : ℝ) + (0 : ℕ) + 1) ^ 2) ≤
      (twoChains.meanMatrix law.rows ^ j • fun _ => (1 : ℝ≥0∞)) none := fun j => by
    rcases j with _ | j
    · simp only [CharP.cast_eq_zero, add_zero, zero_add, one_pow, div_one]
      refine le_trans (ENNReal.ofReal_le_one.2 (by norm_num)) (le_of_eq ?_)
      rw [pow_zero, one_smul_apply]
    · rw [meanMatrix_pow_succ_smul_one_none, ← ENNReal.ofReal_mul (by norm_num)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      have h := le_tail_ratio true 0 j
      have h1 : tail true ((0 : ℕ) + 1) = 1 := by simpa using tail_one true
      rw [h1, div_one] at h
      push_cast at h ⊢
      simp only [zero_add] at h
      have hj : (1 : ℝ) ≤ j + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      calc 2 / 9 / ((j : ℝ) + 1 + 0 + 1) ^ 2 ≤ 1 / 3 * (2 / 3 / ((0 : ℝ) + j + 1)) := by
            rw [div_le_iff₀ (by positivity)]
            field_simp
            nlinarith
        _ ≤ _ := by gcongr; simpa using h
  have hle : ∀ j : ℕ, (twoChains.meanMatrix law.rows ^ j • fun _ => (1 : ℝ≥0∞)) none ≤ 1 :=
    fun j => by
      rcases j with _ | j
      · rw [pow_zero, one_smul_apply]
      · rw [meanMatrix_pow_succ_smul_one_none]
        calc _ ≤ ENNReal.ofReal (1 / 3) * 1 + ENNReal.ofReal (1 / 3) * 1 := by
              gcongr
              · have := tail_ratio_le_one true 0 j
                rw [show tail true ((0 : ℕ) + 1) = 1 by simpa using tail_one true, div_one] at this
                exact ENNReal.ofReal_le_one.2 (by push_cast at this ⊢; simpa using this)
              · have := tail_ratio_le_one false 0 j
                rw [show tail false ((0 : ℕ) + 1) = 1 by simpa using tail_one false,
                  div_one] at this
                exact ENNReal.ofReal_le_one.2 (by push_cast at this ⊢; simpa using this)
          _ ≤ 1 := by
              simp only [mul_one]
              rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
              exact ENNReal.ofReal_le_one.2 (by norm_num)
  exact le_antisymm (ENNReal.limsup_rpow_one_div_le_one hle)
    (ENNReal.one_le_limsup_rpow_one_div (by norm_num) 0 hx)

/-- **The global rate of the law of the two chains is one at every rule, and it is not attained.**
-/
theorem globalRate_law (R : Option (Bool × ℕ)) :
    twoChains.globalRate law.rows R = 1 ∧ ¬ twoChains.IsGlobalRateAttained law.rows R := by
  have h : twoChains.globalRate law.rows R = 1 := by
    rcases R with _ | ⟨b, k⟩
    · exact globalRate_none
    · exact globalRate_some b k
  exact ⟨h, not_isGlobalRateAttained_of h⟩

/-! ### Acyclic and reducible -/

/-- The mean matrix from a chain rule: one entry, `M((b, k), (b, k+1)) = f(k+2)/f(k+1)`. Here the
law is the law of the two chains. -/
theorem meanMatrix_some_apply (b : Bool) (k : ℕ) (l : Option (Bool × ℕ)) :
    twoChains.meanMatrix law.rows (some (b, k)) l =
      if l = some (b, k + 1) then ENNReal.ofReal (passProb b k) else 0 := by
  rw [meanMatrix_apply, tsum_fintype]
  change ∑ p : Fin 2, ENNReal.ofReal (realRow (some (b, k)) p) *
    ((mult (some (b, k)) p l : ℕ) : ℝ≥0∞) = _
  by_cases hl : l = some (b, k + 1)
  · subst hl; simp [Fin.sum_univ_two, realRow, mult]
  · simp [Fin.sum_univ_two, realRow, mult, hl]

/-- **No path leaves a chain**: `M^n((b, k), j) = 0` unless `j = (b, k+n)`. Here the law is the law
of the two chains. -/
theorem pow_apply_some_eq_zero (n : ℕ) (b : Bool) (k : ℕ) {j : Option (Bool × ℕ)}
    (hj : j ≠ some (b, k + n)) : (twoChains.meanMatrix law.rows ^ n) (some (b, k)) j = 0 := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, NonnegKernel.one_apply, if_neg (fun h => hj (by rw [← h]; rfl))]
  | succ n ih =>
    rw [pow_succ', NonnegKernel.mul_apply, tsum_eq_single (some (b, k + 1)) fun l hl => by
      rw [meanMatrix_some_apply, if_neg hl, zero_mul], ih (k + 1) (by
        rw [show k + 1 + n = k + (n + 1) by ring]; exact hj), mul_zero]

/-- **The skeleton is acyclic under the law of the two chains**: no rule returns to itself,
`M^n(R, R) = 0` for `n > 0`. -/
theorem pow_apply_self_eq_zero (R : Option (Bool × ℕ)) {n : ℕ} (hn : 0 < n) :
    (twoChains.meanMatrix law.rows ^ n) R R = 0 := by
  rcases R with _ | ⟨b, k⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add, pow_succ', NonnegKernel.mul_apply]
    refine ENNReal.tsum_eq_zero.2 fun l => ?_
    rcases l with _ | ⟨b, k⟩
    · rw [meanMatrix_apply, tsum_fintype]
      change (∑ p : Fin 3, ENNReal.ofReal (realRow none p) *
        ((mult none p none : ℕ) : ℝ≥0∞)) * _ = 0
      simp [Fin.sum_univ_three, mult]
    · rw [pow_apply_some_eq_zero m b k (by simp), mul_zero]
  · exact pow_apply_some_eq_zero n b k (by simp; omega)

/-- **The law of the two chains is reducible**: no rule of a chain reaches the start. -/
theorem not_isIrreducible : ¬ (twoChains.meanMatrix law.rows).IsIrreducible := by
  intro h
  have key : ∀ x y, Relation.TransGen (fun a c => twoChains.meanMatrix law.rows a c ≠ 0) x y →
      (∃ b k, x = some (b, k)) → ∃ b k, y = some (b, k) := by
    intro x y hxy
    induction hxy with
    | single hac =>
      rintro ⟨b, k, rfl⟩
      rw [meanMatrix_some_apply] at hac
      split_ifs at hac with h'
      · exact ⟨b, k + 1, h'⟩
      · exact absurd rfl hac
    | tail _ hbc ih =>
      intro hx
      obtain ⟨b, k, rfl⟩ := ih hx
      rw [meanMatrix_some_apply] at hbc
      split_ifs at hbc with h'
      · exact ⟨b, k + 1, h'⟩
      · exact absurd rfl hbc
  obtain ⟨b, k, hk⟩ := key _ _ (h (some (true, 0)) none) ⟨true, 0, rfl⟩
  simp at hk

/-! ### The read-off converges along every chain -/

theorem refsBoundedBy_one : twoChains.RefsBoundedBy 1 := by
  rintro (_ | ⟨b, k⟩) p
  · change (mult none p).degree ≤ 1
    fin_cases p <;> simp [mult]
  · change (mult (some (b, k)) p).degree ≤ 1
    fin_cases p <;> simp [mult]

/-- The series `s ↦ Σ_n (M^n 𝟙)(R)·s⁻ⁿ` tends to `∞` as `s ↓ 1`, the expected size being infinite.
Here the law is the law of the two chains. -/
theorem tendsto_evalENNReal_rowSumSeries (R : Option (Bool × ℕ)) :
    Tendsto (fun s : ℝ≥0∞ =>
      ((twoChains.meanMatrix law.rows).rowSumSeries R).evalENNReal s⁻¹) (𝓝[>] 1) (𝓝 ⊤) := by
  set F := (twoChains.meanMatrix law.rows).rowSumSeries R
  have hF1 : F.evalENNReal 1 = ⊤ := by
    rw [PowerSeries.evalENNReal_apply]
    simp only [one_pow, mul_one, F, coeff_rowSumSeries]
    rw [← NonnegKernel.potential_apply]
    exact expectedSize_law R
  set z : ℕ → ℝ≥0∞ := fun k => 1 - ((k : ℝ≥0∞) + 1)⁻¹
  have hz : Monotone z := fun a b hab => by
    simp only [z]
    gcongr
  have hzlim : Tendsto z atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    have h' : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      refine h.congr fun k => ?_
      simp
    simpa [z] using ENNReal.Tendsto.sub tendsto_const_nhds h' (Or.inl ENNReal.one_ne_top)
  have hsup : (⨆ k, z k) = 1 := tendsto_nhds_unique (tendsto_atTop_iSup hz) hzlim
  have hF : F.evalENNReal (⨆ k, z k) = ⨆ k, F.evalENNReal (z k) := PowerSeries.evalENNReal_iSup F hz
  rw [hsup, hF1] at hF
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun x => ?_
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 (hF ▸ ENNReal.coe_lt_top : (x : ℝ≥0∞) < ⨆ k, F.evalENNReal (z k))
  have hzk : z k < 1 := by
    simp only [z]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
  have hnhds : ∀ᶠ s in 𝓝[>] (1 : ℝ≥0∞), s < (z k)⁻¹ :=
    nhdsWithin_le_nhds (gt_mem_nhds (ENNReal.one_lt_inv.2 hzk))
  filter_upwards [hnhds] with s hs
  refine hk.trans_le (PowerSeries.evalENNReal_mono_right F ?_)
  exact ENNReal.le_inv_iff_le_inv.2 hs.le

/-- **At every chain rule the read-off at share scale `𝔰` converges to pass share one** as `𝔰 ↓ 1`,
at the unit charge: the read-off of the pass production `⟨(b, k+1)⟩` tends to `1`. Here the law is
the law of the two chains. -/
theorem tendsto_shareScaleReadOff_pass (b : Bool) (k : ℕ) :
    Tendsto (fun s => twoChains.shareScaleReadOff twoChains.unitCharge s law (some (b, k))
      (0 : Fin 2)) (𝓝[>] 1) (𝓝 1) := by
  set p := ENNReal.ofReal (passProb b k) with hpdef
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 (passProb_pos b k)).ne'
  have hp1 : p ≤ 1 := ENNReal.ofReal_le_one.2 (passProb_lt_one b k).le
  have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  set y := fun s => twoChains.discountedExpectedCharge twoChains.unitCharge law.rows s
  -- the charge one rule further tends to `∞`
  have hY : Tendsto (fun s => y s (some (b, k + 1))) (𝓝[>] 1) (𝓝 ⊤) := by
    have h := (tendsto_evalENNReal_rowSumSeries (some (b, k + 1)))
    have h' := ENNReal.Tendsto.const_mul (a := 2⁻¹) h (Or.inl ENNReal.top_ne_zero)
    rw [ENNReal.mul_top (by norm_num)] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => le_top)
    have h2 : ∀ᶠ s in 𝓝[>] (1 : ℝ≥0∞), s < 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [h2] with s hs
    simp only [y, discountedExpectedCharge_unitCharge_apply]
    gcongr
  have hZ : Tendsto (fun s => p * y s (some (b, k + 1))) (𝓝[>] 1) (𝓝 ⊤) := by
    have h := ENNReal.Tendsto.const_mul (a := p) hY (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.mul_top hp0] at h
  have hL : Tendsto (fun s => (1 + (p * y s (some (b, k + 1)))⁻¹)⁻¹) (𝓝[>] 1) (𝓝 1) := by
    have h := (tendsto_inv_iff.2 hZ).const_add 1
    rw [ENNReal.inv_top, add_zero] at h
    simpa using tendsto_inv_iff.2 h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))] with s hs hs2
  all_goals
    have hs1 : (1 : ℝ≥0∞) < s := hs
    have hs0 : s ≠ 0 := (zero_lt_one.trans hs1).ne'
    have hst : s ≠ ⊤ := (hs2.trans (by norm_num : (2 : ℝ≥0∞) < ⊤)).ne
    have hyt : ∀ R, y s R ≠ ⊤ := fun R => by
      have h := (discountedExpectedCharge_le_of_refsBoundedBy refsBoundedBy_one law
        (γ := twoChains.unitCharge) (C := 1) (fun _ _ => le_rfl) (s := s)
        (by simpa using hs1)).2
      exact ne_top_of_le_ne_top h ((discountedExpectedCharge_le_of_refsBoundedBy
        refsBoundedBy_one law (fun _ _ => le_rfl) (by simpa using hs1)).1 R)
    have hy0 : ∀ R, y s R ≠ 0 := fun R =>
      (discountedExpectedCharge_pos (fun _ _ => one_pos) law hst R).ne'
    have heq := congrFun (smul_discountedExpectedCharge_eq twoChains.unitCharge law.rows hs0 hst)
      (some (b, k))
    rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, chargePerNode_unitCharge, Pi.one_apply,
      meanMatrix_smul_some] at heq
    have hro : twoChains.shareScaleReadOff twoChains.unitCharge s law (some (b, k)) (0 : Fin 2) =
        p * (1 + y s (some (b, k + 1))) / (1 + p * y s (some (b, k + 1))) := by
      rw [shareScaleReadOff, lawFamily_apply, ← ProperLaw.rows_apply, law_rows]
      have hpc : twoChains.prodCharge twoChains.unitCharge (y s) (R := some (b, k)) (0 : Fin 2) =
          1 + y s (some (b, k + 1)) := by
        rw [prodCharge]
        change ((1 : ℝ≥0) : ℝ≥0∞) + ∑ S ∈ (mult (some (b, k)) 0).support,
          ((mult (some (b, k)) 0 S : ℕ) : ℝ≥0∞) * y s S = _
        simp [mult]
      rw [hpc, ← heq, mul_comm s, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (hy0 _)) (Or.inl (hyt _)), mul_assoc]
      simp only [realRow]
      rfl
  · rw [hro]
    set Z := p * y s (some (b, k + 1))
    have hZ0 : Z ≠ 0 := mul_ne_zero hp0 (hy0 _)
    have hZt : Z ≠ ⊤ := ENNReal.mul_ne_top hpt (hyt _)
    have hinv : (1 + Z⁻¹)⁻¹ = Z / (1 + Z) := by
      rw [show 1 + Z⁻¹ = (Z + 1) * Z⁻¹ by
        rw [add_mul, ENNReal.mul_inv_cancel hZ0 hZt, one_mul, add_comm],
        ENNReal.mul_inv (Or.inl (by simp))
          (Or.inl (ENNReal.add_ne_top.2 ⟨hZt, ENNReal.one_ne_top⟩)),
        inv_inv, mul_comm, ← div_eq_mul_inv, add_comm]
    rw [hinv]
    gcongr
    calc Z = p * y s (some (b, k + 1)) := rfl
      _ ≤ p * (1 + y s (some (b, k + 1))) := by gcongr; exact le_add_self
  · rw [hro]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, mul_add, mul_one]
    gcongr

end TwoChainOscillationWitness

end CountableSkeleton

end PricedGrammars
