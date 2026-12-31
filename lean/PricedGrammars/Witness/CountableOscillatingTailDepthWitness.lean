/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Witness.CountableOscillatingTailWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PricedGrammars.Classical.Analysis.DefectiveRenewal
import PricedGrammars.Classical.Probability.DiracLimit
import PricedGrammars.Classical.Topology.SequenceLimits
import PricedGrammars.Countable.GenerationEvents
import PricedGrammars.Witness.CountableOscillatingTailRatesWitness

/-!
# The oscillating tail: the depth tail and the deep generations

The irreducible law of `PricedGrammars.Witness.CountableOscillatingTailWitness`
(`R_0 → ⟨R_1⟩⟨R_1⟩ | ⟨R_1⟩ | a` at `(1/4, 1/2, 1/4)`, `R_n → ⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at
`(p_n − rt_n, rt_n, 1 − p_n)`, `p_n = Tl_{n+1}/Tl_n`, `rt_n = 2^{−(n+3)}`,
`Tl_n = (1 + (1/5)·sin(2π·ln(n+1)/ln 4))/(n+1)`), read on its derivation tree from `R_0`.

Every node has at most one child except at `R_0`, so the depth tail `u_k(R) = 1 − T^k(0)(R)` and
the generation means `e_k(R) = (M^k 𝟙)(R)` obey the same climbing rule
`X_{k+1}(R_{n+1}) = mean_{n+1}·X_k(R_{n+2}) + rt_{n+1}·X_k(R_0)`, and differ at `R_0` only by the
square `u_k(R_1)²/4` of the two-child production. Unrolled along the climb, both are solutions of
a defective renewal equation at `R_0` whose kernel is the first return (total mass at most `1/2`)
and whose forcing is the climb `Π_{j ≤ k} mean_j = 2·Tl_{k+1}·Π_{1 ≤ j ≤ k}(1 − rt_j/p_j)`. The
oscillating tail changes slowly, so both are `~ c·Tl_k` with one constant `c > 0`
(`tendsto_div_of_defectiveRenewal`). Hence, from `R_0`:

* `k·Q(a node at depth k)` does not converge: along `k = 4^m − 1` it tends to `c`, along
  `k = 3·4^m − 1` to `c·(1 + (1/5)·sin(2π·ln 3/ln 4)) < c` (`not_tendsto_mul_depthTail`);
* the mean size of generation `k` given that it is nonempty tends to one
  (`tendsto_setLIntegral_card_generation_div`), the probability of two or more nodes given one tends
  to zero (`tendsto_two_le_card_generation_div`), for every normalisation `a_k` and bounded `φ` the
  conditioned mean of `φ(|Z_k|/a_k)` is asymptotically `φ(1/a_k)`
  (`tendsto_setIntegral_comp_card_generation_div_sub`), and every weak limit of the conditioned
  laws, along any sequence of depths tending to infinity, is a point mass
  (`exists_eq_dirac_of_tendsto_setIntegral_comp_card_generation`).

## Main definitions

* `depthTail` — `u_k(R_n) = 1 − T^k(0)(R_n)`, the mass of the derivations from `R_n` with a node at
  depth `k`, as a real number.
* `generationMean` — `e_k(R_n) = (M^k 𝟙)(R_n)`, the expected size of generation `k` from `R_n`,
  as a real number.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.OscillatingTailWitness`.

* `exists_tendsto_depthTail_div_tail` — one `c > 0` with `u_k(R_0)/Tl_k → c` and
  `e_k(R_0)/Tl_k → c`.
* `exists_tendsto_mul_depthTail_subseq`, `not_tendsto_mul_depthTail` — the two subsequence limits
  of `k·u_k(R_0)`; it does not converge.
* `not_tendsto_mul_productionArrayLaw_generation_ne_empty` — the same on the tree law:
  `k·Q(generation k ≠ ∅)` does not converge.
* `tendsto_setLIntegral_card_generation_div` — `𝔼[|Z_k| ; Z_k ≠ 0]/Q(Z_k ≠ 0) → 1`.
* `tendsto_two_le_card_generation_div` — `Q(|Z_k| ≥ 2)/Q(Z_k ≠ 0) → 0`.
* `tendsto_setIntegral_comp_card_generation_div_sub` — for every `a_k` and every `|φ| ≤ M`,
  `𝔼[φ(|Z_k|/a_k) ; Z_k ≠ 0]/Q(Z_k ≠ 0) − φ(1/a_k) → 0`.
* `exists_eq_dirac_of_tendsto_setIntegral_comp_card_generation` — for every normalisation `a_k`
  and every sequence of depths `σ_k → ∞`, a weak limit `μ` of the conditioned laws of
  `|Z_{σ_k}|/a_{σ_k}` (against bounded continuous test functions) is a point mass.

## Modeling decisions

* "A node at depth `k`" is "generation `k` nonempty" (height counted in nodes;
  `PricedGrammars.CountableSkeleton.productionArrayLaw_generation_ne_empty`), and `|Z_k|` is the
  number of nodes at depth `k` of the derivation tree under the production array of the law
  (`PricedGrammars.CountableSkeleton.ProperLaw.productionArrayLaw`). The start rule is `R_0`.
* The conditioned quantities are written as ratios of an expectation (or a probability) on the
  event `Z_k ≠ 0` to the probability of that event; both are finite real numbers.
* The constant `c` is stated to exist and be positive; it is not computed.

## Scope

A witness: one law on one skeleton, from the start rule `R_0`. The constant `c` is not evaluated and
the set of limit points of `k·Q(a node at depth k)` is not identified: only two subsequences with
different limits are exhibited. Every normalisation `a_k` is covered, with no hypothesis; the
point-mass statement speaks only where a probability measure on `ℝ` is a weak limit. The
type-resolved limit (a limit direction of the generations given survival) is not treated here.

## Tags

witness, countable skeleton, oscillating tail, depth tail, Kolmogorov constant, Yaglom limit,
renewal, derivation tree
-/

@[expose] public section

noncomputable section

open Finset Real Filter Topology MeasureTheory MarkedGaltonWatson

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace OscillatingTailWitness

/-! ### The tree system and the mean matrix, rule by rule -/

/-- The tree system at `R_0`: `T(s)(R_0) = s(R_1)²/4 + s(R_1)/2 + 1/4`. Here the law is the
oscillating-tail law. -/
theorem generatingMap_oscLaw_zero (s : ℕ → ℝ≥0∞) :
    oscillating.generatingMap oscLaw.rows s 0 =
      ENNReal.ofReal 4⁻¹ * s 1 ^ 2 + ENNReal.ofReal 2⁻¹ * s 1 + ENNReal.ofReal 4⁻¹ := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three, oscLaw_rows, oscLaw_rows,
    oscLaw_rows]
  simp [oscRow, Finsupp.prod_single_index]

/-- The tree system at `R_{n+1}`:
`T(s)(R_{n+1}) = mean_{n+1}·s(R_{n+2}) + rt_{n+1}·s(R_0) + (1 − p_{n+1})`. Here the law is the
oscillating-tail law. -/
theorem generatingMap_oscLaw_succ (s : ℕ → ℝ≥0∞) (n : ℕ) :
    oscillating.generatingMap oscLaw.rows s (n + 1) =
      ENNReal.ofReal (oscMean (n + 1)) * s (n + 2) + ENNReal.ofReal (ret (n + 1)) * s 0 +
        ENNReal.ofReal (1 - pass (n + 1)) := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three, oscLaw_rows, oscLaw_rows,
    oscLaw_rows]
  simp [oscRow, oscMean, Finsupp.prod_single_index]

/-! ### The depth tail and the generation means as real sequences -/

/-- **The depth tail** from `R_n`: the mass of the derivations from `R_n` with a node at depth `k`,
`1 − T^k(0)(R_n)`, as a real number. Here the law is the oscillating-tail law. -/
def depthTail (k n : ℕ) : ℝ := 1 - ((oscillating.generatingMap oscLaw.rows)^[k] 0 n).toReal

/-- **The generation means** from `R_n`: the expected number of nodes at depth `k`, the row sum
`(M^k 𝟙)(R_n)` of the `k`-th power of the mean matrix, as a real number. Here the law is the
oscillating-tail law. -/
def generationMean (k n : ℕ) : ℝ :=
  ((oscillating.meanMatrix oscLaw.rows ^ k • fun _ => (1 : ℝ≥0∞)) n).toReal

theorem iterate_oscLaw_le_one (k n : ℕ) :
    (oscillating.generatingMap oscLaw.rows)^[k] 0 n ≤ 1 :=
  (iterate_generatingMap_zero_le _ k n).trans (extinctionVector_le_one oscLaw n)

theorem depthTail_nonneg (k n : ℕ) : 0 ≤ depthTail k n := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (iterate_oscLaw_le_one k n)
  rw [ENNReal.toReal_one] at this
  unfold depthTail
  linarith

theorem depthTail_le_one (k n : ℕ) : depthTail k n ≤ 1 := by
  unfold depthTail
  linarith [ENNReal.toReal_nonneg (a := (oscillating.generatingMap oscLaw.rows)^[k] 0 n)]

theorem depthTail_zero (n : ℕ) : depthTail 0 n = 1 := by simp [depthTail]

/-- The depth tail at `R_0`, one generation down: `u_{k+1}(R_0) = u_k(R_1) − u_k(R_1)²/4`. Here the
law is the oscillating-tail law. -/
theorem depthTail_succ_zero (k : ℕ) :
    depthTail (k + 1) 0 = depthTail k 1 - depthTail k 1 ^ 2 / 4 := by
  unfold depthTail
  rw [Function.iterate_succ_apply', generatingMap_oscLaw_zero]
  have hx := iterate_oscLaw_le_one k 1
  generalize (oscillating.generatingMap oscLaw.rows)^[k] 0 1 = x at hx ⊢
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  ring

/-- The depth tail at `R_{n+1}`, one generation down:
`u_{k+1}(R_{n+1}) = mean_{n+1}·u_k(R_{n+2}) + rt_{n+1}·u_k(R_0)`. Here the law is the
oscillating-tail law. -/
theorem depthTail_succ_succ (k n : ℕ) :
    depthTail (k + 1) (n + 1) =
      oscMean (n + 1) * depthTail k (n + 1 + 1) + ret (n + 1) * depthTail k 0 := by
  unfold depthTail
  rw [Function.iterate_succ_apply', generatingMap_oscLaw_succ]
  have hx := iterate_oscLaw_le_one k (n + 2)
  have hy := iterate_oscLaw_le_one k 0
  generalize (oscillating.generatingMap oscLaw.rows)^[k] 0 (n + 2) = x at hx ⊢
  generalize (oscillating.generatingMap oscLaw.rows)^[k] 0 0 = y at hy ⊢
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
  have hm := mean_pos (n + 1)
  have hr := ret_pos (n + 1)
  have hp := pass_le_one (n + 1)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm.le,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by linarith)]
  have hmean : oscMean (n + 1) = pass (n + 1) - ret (n + 1) := by
    simp [oscMean]
  rw [hmean]
  ring

theorem meanMatrix_pow_smul_one_le_one (k n : ℕ) :
    (oscillating.meanMatrix oscLaw.rows ^ k • fun _ => (1 : ℝ≥0∞)) n ≤ 1 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [if_true, add_zero]
      calc ENNReal.ofReal (oscMean 0) * _ ≤ ENNReal.ofReal (oscMean 0) * 1 := by gcongr; exact ih _
        _ ≤ 1 := by simp [oscMean]
    · rw [if_neg hn]
      calc _ ≤ ENNReal.ofReal (oscMean n) * 1 + ENNReal.ofReal (ret n) * 1 := by
            gcongr <;> exact ih _
        _ = ENNReal.ofReal (pass n) := by
            rw [mul_one, mul_one, ← ENNReal.ofReal_add (mean_pos n).le (ret_pos n).le]
            simp [oscMean, hn]
        _ ≤ 1 := ENNReal.ofReal_le_one.2 (pass_le_one n)

theorem generationMean_nonneg (k n : ℕ) : 0 ≤ generationMean k n := ENNReal.toReal_nonneg

theorem generationMean_zero (n : ℕ) : generationMean 0 n = 1 := by simp [generationMean]

/-- The generation means at `R_0`, one generation down: `e_{k+1}(R_0) = e_k(R_1)`. Here the law is
the oscillating-tail law. -/
theorem generationMean_succ_zero (k : ℕ) : generationMean (k + 1) 0 = generationMean k 1 := by
  unfold generationMean
  rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply]
  simp [oscMean]

/-- The generation means at `R_{n+1}`, one generation down:
`e_{k+1}(R_{n+1}) = mean_{n+1}·e_k(R_{n+2}) + rt_{n+1}·e_k(R_0)`. Here the law is the
oscillating-tail law. -/
theorem generationMean_succ_succ (k n : ℕ) :
    generationMean (k + 1) (n + 1) =
      oscMean (n + 1) * generationMean k (n + 1 + 1) + ret (n + 1) * generationMean k 0 := by
  unfold generationMean
  rw [pow_succ', mul_smul, meanMatrix_oscLaw_smul_apply, if_neg (Nat.succ_ne_zero n)]
  have hx := meanMatrix_pow_smul_one_le_one k (n + 1 + 1)
  have hy := meanMatrix_pow_smul_one_le_one k 0
  generalize (oscillating.meanMatrix oscLaw.rows ^ k • fun _ => (1 : ℝ≥0∞)) (n + 1 + 1) = x
    at hx ⊢
  generalize (oscillating.meanMatrix oscLaw.rows ^ k • fun _ => (1 : ℝ≥0∞)) 0 = y at hy ⊢
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have hyt : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mean_pos _).le, ENNReal.toReal_ofReal (ret_pos _).le]

/-- **The depth tail is at most the generation mean** at every depth and rule. Here the law is the
oscillating-tail law. -/
theorem depthTail_le_generationMean (k n : ℕ) : depthTail k n ≤ generationMean k n := by
  induction k generalizing n with
  | zero => rw [depthTail_zero, generationMean_zero]
  | succ k ih =>
    rcases n with _ | n
    · rw [depthTail_succ_zero, generationMean_succ_zero]
      have := sq_nonneg (depthTail k 1)
      linarith [ih 1]
    · rw [depthTail_succ_succ, generationMean_succ_succ]
      have := mul_le_mul_of_nonneg_left (ih (n + 1 + 1)) (mean_pos (n + 1)).le
      have := mul_le_mul_of_nonneg_left (ih 0) (ret_pos (n + 1)).le
      linarith

/-! ### Unrolling the climb -/

/-- **The climb unrolled**: a sequence obeying the one-step rule at the climbing rules,
`X_{k+1}(R_{n+1}) = mean_{n+1}·X_k(R_{n+2}) + rt_{n+1}·X_k(R_0)`, has `X_k(R_{n+1})` equal to the
sum of `(Π_{j<k} mean_{n+1+j})·X_0(R_{n+1+k})` and
`Σ_{i<k} (Π_{j<i} mean_{n+1+j})·rt_{n+1+i}·X_{k−1−i}(R_0)`: climb `i` rules, return to `R_0`, and go
on from there. Here the law is the oscillating-tail law. -/
theorem climb_unroll {X : ℕ → ℕ → ℝ}
    (hs : ∀ k n, X (k + 1) (n + 1) = oscMean (n + 1) * X k (n + 1 + 1) + ret (n + 1) * X k 0)
    (k n : ℕ) :
    X k (n + 1) = (∏ j ∈ range k, oscMean (n + 1 + j)) * X 0 (n + 1 + k) +
      ∑ i ∈ range k, (∏ j ∈ range i, oscMean (n + 1 + j)) * ret (n + 1 + i) * X (k - 1 - i) 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [hs, ih (n + 1), prod_range_succ', sum_range_succ']
    have e1 : ∀ j, n + 1 + 1 + j = n + 1 + (j + 1) := fun j => by omega
    simp only [e1, add_zero, prod_range_zero, one_mul, prod_range_succ',
      show ∀ i, k + 1 - 1 - (i + 1) = k - 1 - i from fun i => by omega,
      show k + 1 - 1 - 0 = k by omega]
    rw [mul_add, mul_sum]
    have e2 : ∀ i ∈ range k, oscMean (n + 1) * ((∏ j ∈ range i, oscMean (n + 1 + (j + 1))) *
        ret (n + 1 + (i + 1)) * X (k - 1 - i) 0) =
        (∏ j ∈ range i, oscMean (n + 1 + (j + 1))) * oscMean (n + 1) *
          ret (n + 1 + (i + 1)) * X (k - 1 - i) 0 := fun i _ => by ring
    rw [sum_congr rfl e2]
    ring

/-! ### The climb against the tail -/

theorem pass_pos (n : ℕ) : 0 < pass n := lt_of_lt_of_le (by norm_num) (one_third_le_pass n)

/-- **The climb against the tail**: `Π_{j ≤ n} mean_j = 2·Tl_{n+1}·Π_{j ≤ n} (1 − δ_j)`, with
`δ_0 = 0` and `δ_j = rt_j/p_j`: each climbing step passes with `p_j` and loses a return
fraction. -/
theorem prod_oscMean_eq (n : ℕ) :
    ∏ j ∈ range (n + 1), oscMean j =
      2 * tail (n + 1) * ∏ j ∈ range (n + 1), (1 - if j = 0 then 0 else ret j / pass j) := by
  induction n with
  | zero => simp [oscMean, tail_one]
  | succ n ih =>
    rw [prod_range_succ, ih]
    rw [prod_range_succ (fun j => 1 - if j = 0 then 0 else ret j / pass j) (n + 1),
      if_neg (Nat.succ_ne_zero n)]
    have hp := pass_pos (n + 1)
    have hm : oscMean (n + 1) = pass (n + 1) - ret (n + 1) := by simp [oscMean]
    rw [hm, ← pass_mul_tail (n + 1)]
    field_simp

/-- **The return fractions have a positive infinite product**: `Π_j (1 − δ_j)` converges to a
positive limit, where `δ_0 = 0` and `δ_j = rt_j/p_j`. Here the law is the oscillating-tail law. -/
theorem exists_tendsto_prod_one_sub_returnFraction :
    ∃ π₀ : ℝ, 0 < π₀ ∧ Tendsto (fun n => ∏ j ∈ range n, (1 - if j = 0 then 0 else ret j / pass j))
      atTop (𝓝 π₀) := by
  set δ : ℕ → ℝ := fun j => if j = 0 then 0 else ret j / pass j with hδ
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    simp only [hδ]; split_ifs
    · exact le_rfl
    · exact div_nonneg (ret_pos j).le (pass_pos j).le
  have hδle : ∀ j, δ j ≤ 3 * ret j := fun j => by
    simp only [hδ]; split_ifs
    · exact mul_nonneg (by norm_num) (ret_pos j).le
    · rw [div_le_iff₀ (pass_pos j)]
      have := one_third_le_pass j
      nlinarith [ret_pos j]
  have hδ1 : ∀ j, δ j < 1 := fun j => (hδle j).trans_lt (by linarith [ret_le j])
  have hsum : Summable δ := by
    refine Summable.of_nonneg_of_le hδ0 hδle (Summable.mul_left 3 ?_)
    have : ret = fun j => (8 : ℝ)⁻¹ * (1 / 2) ^ j := funext fun j => by
      rw [ret, pow_add, mul_inv, one_div, inv_pow]
      norm_num
      ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hpos := (Real.iInf_prod_range_one_sub_pos_iff hδ0 hδ1).2 hsum
  refine ⟨_, hpos, tendsto_atTop_ciInf ?_ ⟨0, ?_⟩⟩
  · exact antitone_nat_of_succ_le fun n => by
      rw [prod_range_succ]
      exact mul_le_of_le_one_right (prod_nonneg fun j _ => by linarith [hδ1 j])
        (by linarith [hδ0 n])
  · rintro _ ⟨n, rfl⟩
    exact prod_nonneg fun j _ => by linarith [hδ1 j]

/-- The climb from `R_1` over `k` rules: `Π_{j<k} mean_{1+j} = Π_{j ≤ k} mean_j`. -/
theorem prod_oscMean_climb (k : ℕ) :
    ∏ j ∈ range k, oscMean (1 + j) = ∏ j ∈ range (k + 1), oscMean j := by
  rw [prod_range_succ']
  simp [oscMean, add_comm]

/-! ### The oscillating tail changes slowly -/

theorem tail_le (n : ℕ) : tail n ≤ 6 / 5 / ((n : ℝ) + 1) := (tail_mem n).2

theorem tendsto_tail : Tendsto tail atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (tail_pos n).le) tail_le ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (6 / 5 : ℝ)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  ring

/-- **A domination of the tail ratios**: `Tl_{k−j} ≤ (3/2)(j+1)·Tl_k` for `j ≤ k`. -/
theorem tail_sub_le (j k : ℕ) (hjk : j ≤ k) : tail (k - j) ≤ 3 / 2 * (j + 1) * tail k := by
  have h1 := tail_le (k - j)
  have h2 := (tail_mem k).1
  rw [Nat.cast_sub hjk] at h1
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hkj : (0 : ℝ) < k - j + 1 := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [div_le_iff₀ hkj]
  have key : (k : ℝ) + 1 ≤ (j + 1) * (k - j + 1) := by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  calc (6 : ℝ) / 5 = 6 / 5 * (k + 1) / (k + 1) := by field_simp
    _ ≤ 6 / 5 * ((j + 1) * (k - j + 1)) / (k + 1) := by gcongr
    _ = 3 / 2 * (j + 1) * (4 / 5 / (k + 1)) * (k - j + 1) := by ring

/-- **The oscillating tail changes slowly**: `Tl_{k−j}/Tl_k → 1` for every fixed `j`. -/
theorem tendsto_tail_sub_div (j : ℕ) :
    Tendsto (fun k => tail (k - j) / tail k) atTop (𝓝 1) := by
  set c := 2 * π / Real.log 4 with hc
  set φ : ℝ → ℝ := fun x => 1 + 5⁻¹ * Real.sin (c * Real.log x) with hφ
  have htail : ∀ n : ℕ, tail n = φ ((n : ℝ) + 1) / ((n : ℝ) + 1) := fun n => by
    simp only [tail, tailFun, hφ, hc]
    congr 2
    ring_nf
  have hφ45 : ∀ x, 4 / 5 ≤ φ x := fun x => by
    simp only [hφ]; linarith [Real.neg_one_le_sin (c * Real.log x)]
  -- the ratio of the positions
  set r : ℕ → ℝ := fun k => ((k : ℝ) + 1) / (((k - j : ℕ) : ℝ) + 1) with hr
  have hsub : Tendsto (fun k : ℕ => (((k - j : ℕ) : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat j))
  have hr1 : Tendsto r atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (j : ℝ))).div_atTop hsub
    have h' := h.const_add 1
    rw [add_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    simp only [hr]
    rw [Nat.cast_sub hk]
    have : (0 : ℝ) < k - j + 1 := by
      have : (j : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp
    ring
  -- the phases
  have hlog : Tendsto (fun k => Real.log (r k)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr1
    rwa [Real.log_one] at this
  have hdiff : Tendsto (fun k : ℕ => φ (((k - j : ℕ) : ℝ) + 1) - φ ((k : ℝ) + 1)) atTop
      (𝓝 0) := by
    have hb : Tendsto (fun k => 5⁻¹ * |c| * |Real.log (r k)|) atTop (𝓝 0) := by
      have := (hlog.abs.const_mul (5⁻¹ * |c|))
      simpa using this
    refine squeeze_zero_norm (fun k => ?_) hb
    simp only [hφ, Real.norm_eq_abs]
    have e : 1 + 5⁻¹ * Real.sin (c * Real.log (((k - j : ℕ) : ℝ) + 1)) -
        (1 + 5⁻¹ * Real.sin (c * Real.log ((k : ℝ) + 1))) =
        5⁻¹ * (Real.sin (c * Real.log (((k - j : ℕ) : ℝ) + 1)) -
          Real.sin (c * Real.log ((k : ℝ) + 1))) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans (le_of_eq ?_))
      (by norm_num)
    rw [← mul_sub, abs_mul, hr, Real.log_div (by positivity) (by positivity), abs_sub_comm]
  have hphase : Tendsto (fun k : ℕ => φ (((k - j : ℕ) : ℝ) + 1) / φ ((k : ℝ) + 1)) atTop
      (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (φ (((k - j : ℕ) : ℝ) + 1) - φ ((k : ℝ) + 1)) /
        φ ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h5 : Tendsto (fun k : ℕ => 5 / 4 * |φ (((k - j : ℕ) : ℝ) + 1) - φ ((k : ℝ) + 1)|)
          atTop (𝓝 0) := by simpa using hdiff.abs.const_mul (5 / 4)
      refine squeeze_zero_norm (fun k => ?_) h5
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) (hφ45 _)),
        div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hφ45 _))]
      have := hφ45 ((k : ℝ) + 1)
      have := abs_nonneg (φ (((k - j : ℕ) : ℝ) + 1) - φ ((k : ℝ) + 1))
      nlinarith
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr fun k => ?_
    have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (hφ45 ((k : ℝ) + 1))
    field_simp
    ring
  have := hphase.mul hr1
  rw [mul_one] at this
  refine this.congr fun k => ?_
  rw [htail, htail]
  simp only [hr]
  have h1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (hφ45 ((k : ℝ) + 1))
  have h2 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) (hφ45 (((k - j : ℕ) : ℝ) + 1))
  field_simp

/-! ### The renewal at `R_0` -/

/-- `Σ_j (j + 1)·2^{−j} < ∞`. -/
theorem summable_succ_mul_half_pow : Summable fun j : ℕ => ((j : ℝ) + 1) * (1 / 2) ^ j := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  simpa [add_mul] using h1.add h2

/-- **The renewal at `R_0`, for every reading obeying the climb.** There is one constant `c > 0`
such that every `X` with `X_0(R_{n+1}) → x₀`, the climbing rule
`X_{k+1}(R_{n+1}) = mean_{n+1}·X_k(R_{n+2}) + rt_{n+1}·X_k(R_0)` and `X_{k+1}(R_0) = X_k(R_1) − q_k`
with `q_k = o(Tl_k)` has `X_k(R_0)/Tl_k → c·x₀`: the first return to `R_0` is a defective renewal
kernel of total mass at most `1/2`, and the climb is `2·Tl_{k+1}` times a convergent product. Here
the law is the oscillating-tail law. -/
theorem exists_climb_constant : ∃ c : ℝ, 0 < c ∧ ∀ (X : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (x₀ : ℝ),
    Tendsto (fun n => X 0 (n + 1)) atTop (𝓝 x₀) →
    (∀ k n, X (k + 1) (n + 1) = oscMean (n + 1) * X k (n + 1 + 1) + ret (n + 1) * X k 0) →
    (∀ k, X (k + 1) 0 = X k 1 - q k) →
    Tendsto (fun k => q k / tail (k + 1)) atTop (𝓝 0) →
    Tendsto (fun k => X k 0 / tail k) atTop (𝓝 (c * x₀)) := by
  obtain ⟨π₀, hπ₀, hπlim⟩ := exists_tendsto_prod_one_sub_returnFraction
  set f : ℕ → ℝ := fun j => if j < 2 then 0 else
    (∏ i ∈ range (j - 2), oscMean (1 + i)) * ret (1 + (j - 2)) with hf_def
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    simp only [hf_def]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (prod_nonneg fun i _ => (mean_pos _).le) (ret_pos _).le
  have hfle : ∀ j, f j ≤ (1 / 2) ^ (j + 2) := fun j => by
    simp only [hf_def]
    split_ifs with hj
    · positivity
    · have hp : ∏ i ∈ range (j - 2), oscMean (1 + i) ≤ 1 :=
        prod_le_one (fun i _ => (mean_pos _).le) fun i _ => mean_le_one _
      have hr : ret (1 + (j - 2)) = (1 / 2) ^ (j + 2) := by
        rw [ret, show 1 + (j - 2) + 3 = j + 2 by omega, one_div, inv_pow]
      rw [hr]
      exact mul_le_of_le_one_left (by positivity) hp
  have hgeo : Summable fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 2) :=
    (summable_nat_add_iff 2).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hfs : Summable f := Summable.of_nonneg_of_le hf0 hfle hgeo
  have hF : ∑' j, f j ≤ 1 / 2 := by
    refine (hfs.tsum_le_tsum hfle hgeo).trans (le_of_eq ?_)
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hfD : Summable fun j => f j * (3 / 2 * ((j : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hf0 j) (by positivity))
      (fun j => mul_le_mul_of_nonneg_right (hfle j) (by positivity)) ?_
    have := summable_succ_mul_half_pow.mul_left (3 / 8 : ℝ)
    refine this.congr fun j => ?_
    rw [pow_add]
    ring
  refine ⟨2 * π₀ / (1 - ∑' j, f j), div_pos (by positivity) (by linarith), ?_⟩
  intro X q x₀ h0 hs hq hqlim
  set x : ℕ → ℝ := fun k => X k 0 with hx_def
  set b : ℕ → ℝ := fun k => x k - ∑ j ∈ range (k + 1), f j * x (k - j) with hb_def
  have hbk : ∀ k, b (k + 1) = (∏ j ∈ range (k + 1), oscMean j) * X 0 (1 + k) - q k := fun k => by
    have hu := climb_unroll hs k 0
    simp only [zero_add] at hu
    simp only [hb_def, hx_def]
    rw [hq, hu, sum_range_succ', sum_range_succ', ← prod_oscMean_climb]
    have e : ∀ i ∈ range k, f (i + 1 + 1) * X (k + 1 - (i + 1 + 1)) 0 =
        (∏ j ∈ range i, oscMean (1 + j)) * ret (1 + i) * X (k - 1 - i) 0 := fun i _ => by
      simp only [hf_def, show ¬ i + 1 + 1 < 2 by omega, if_false,
        show i + 1 + 1 - 2 = i by omega, show k + 1 - (i + 1 + 1) = k - 1 - i by omega]
    rw [sum_congr rfl e]
    simp [hf_def]
    ring
  have hb : Tendsto (fun k => b k / tail k) atTop (𝓝 (2 * π₀ * x₀)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h1 : Tendsto (fun k => 2 * (∏ j ∈ range (k + 1),
        (1 - if j = 0 then 0 else ret j / pass j)) * X 0 (1 + k)) atTop (𝓝 (2 * π₀ * x₀)) :=
      ((hπlim.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul
        (h0.congr fun k => by rw [add_comm])
    have h2 := h1.sub hqlim
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    rw [hbk, prod_oscMean_eq, sub_div]
    have := tail_pos (k + 1)
    field_simp
  have := tendsto_div_of_defectiveRenewal (D := fun j => 3 / 2 * ((j : ℝ) + 1)) (by simp [hf_def])
    hf0 (by linarith) tail_pos (fun j k hjk => tail_sub_le j k hjk) hfD tendsto_tail_sub_div hb
    (fun k => by simp only [hb_def]; ring)
  rwa [show 2 * π₀ * x₀ / (1 - ∑' j, f j) = 2 * π₀ / (1 - ∑' j, f j) * x₀ by ring] at this

/-- **The depth tail and the generation means at `R_0` are both `~ c·Tl_k`**, with the same constant
`c > 0`. Here the law is the oscillating-tail law. -/
theorem exists_tendsto_depthTail_div_tail : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun k => depthTail k 0 / tail k) atTop (𝓝 c) ∧
    Tendsto (fun k => generationMean k 0 / tail k) atTop (𝓝 c) := by
  obtain ⟨c, hc, hclimb⟩ := exists_climb_constant
  have hE := hclimb generationMean (fun _ => 0) 1 (by simp [generationMean_zero])
    generationMean_succ_succ (fun k => by rw [generationMean_succ_zero, sub_zero]) (by simp)
  rw [mul_one] at hE
  refine ⟨c, hc, ?_, hE⟩
  rw [← mul_one c]
  refine hclimb depthTail (fun k => depthTail k 1 ^ 2 / 4) 1 (by simp [depthTail_zero])
    depthTail_succ_succ depthTail_succ_zero ?_
  -- `u_k(R_1)² ≤ e_{k+1}(R_0)²`, and `e_{k+1}(R_0)²/Tl_{k+1} = (e/Tl)²·Tl → 0`
  have hE1 := hE.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k => (generationMean (k + 1) 0 / tail (k + 1)) ^ 2 *
      tail (k + 1) / 4) atTop (𝓝 0) := by
    have := ((hE1.pow 2).mul (tendsto_tail.comp (tendsto_add_atTop_nat 1))).div_const 4
    simpa using this
  refine squeeze_zero (fun k => div_nonneg (by positivity) (tail_pos _).le) (fun k => ?_) hlim
  have h1 := depthTail_nonneg k 1
  have h2 := depthTail_le_generationMean k 1
  rw [← generationMean_succ_zero] at h2
  have ht := tail_pos (k + 1)
  have h3 : depthTail k 1 ^ 2 ≤ generationMean (k + 1) 0 ^ 2 := pow_le_pow_left₀ h1 h2 2
  have e : (generationMean (k + 1) 0 / tail (k + 1)) ^ 2 * tail (k + 1) / 4 =
      generationMean (k + 1) 0 ^ 2 / 4 / tail (k + 1) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h3 (by norm_num)) ht.le

/-! ### No Kolmogorov constant -/

/-- The tail at `4^m − 1`: `Tl = 4^{−m}` (the phase is a whole number of periods). -/
theorem tail_four_pow_sub_one (m : ℕ) : tail (4 ^ m - 1) = 1 / 4 ^ m := by
  have h1 : (((4 ^ m - 1 : ℕ) : ℝ) + 1) = 4 ^ m := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    ring
  have hl : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [tail, tailFun, h1, Real.log_pow]
  rw [show 2 * π * (m * Real.log 4) / Real.log 4 = ((2 * m : ℕ) : ℝ) * π by
    push_cast; field_simp, Real.sin_nat_mul_pi]
  simp

/-- The tail at `3·4^m − 1`: `Tl = (1 + (1/5)·sin θ)/(3·4^m)` with `θ = 2π·ln 3/ln 4`. -/
theorem tail_three_mul_four_pow_sub_one (m : ℕ) :
    tail (3 * 4 ^ m - 1) =
      (1 + 5⁻¹ * Real.sin (2 * π * Real.log 3 / Real.log 4)) / (3 * 4 ^ m) := by
  have h1 : (((3 * 4 ^ m - 1 : ℕ) : ℝ) + 1) = 3 * 4 ^ m := by
    rw [Nat.cast_sub (by have := Nat.one_le_pow m 4 (by norm_num); omega)]
    push_cast
    ring
  have hl : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [tail, tailFun, h1]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    show 2 * π * (Real.log 3 + m * Real.log 4) / Real.log 4 =
      2 * π * Real.log 3 / Real.log 4 + (m : ℝ) * (2 * π) by field_simp,
    Real.sin_add_nat_mul_two_pi]

/-- `sin(2π·ln 3/ln 4) < 0`: the angle is `π·log₂ 3`, strictly between `π` and `2π`. -/
theorem sin_two_pi_log_three_div_log_four_neg :
    Real.sin (2 * π * Real.log 3 / Real.log 4) < 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  set x := 2 * π * Real.log 3 / Real.log 4 with hx
  have hx1 : π < x := by
    rw [hx, lt_div_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hx2 : x < 2 * π := by
    rw [hx, div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have := Real.sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

theorem tendsto_four_pow_sub_one : Tendsto (fun m : ℕ => 4 ^ m - 1) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem tendsto_three_mul_four_pow_sub_one : Tendsto (fun m : ℕ => 3 * 4 ^ m - 1) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop' (by norm_num))

/-- `(4^m − 1)·Tl_{4^m − 1} → 1`. -/
theorem tendsto_mul_tail_four_pow :
    Tendsto (fun m : ℕ => ((4 ^ m - 1 : ℕ) : ℝ) * tail (4 ^ m - 1)) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 4))).const_sub 1
  rw [sub_zero] at h
  refine h.congr fun m => ?_
  rw [tail_four_pow_sub_one, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  simp only [Function.comp]
  push_cast
  field_simp

/-- `(3·4^m − 1)·Tl_{3·4^m − 1} → 1 + (1/5)·sin θ`. -/
theorem tendsto_mul_tail_three_mul_four_pow :
    Tendsto (fun m : ℕ => ((3 * 4 ^ m - 1 : ℕ) : ℝ) * tail (3 * 4 ^ m - 1)) atTop
      (𝓝 (1 + 5⁻¹ * Real.sin (2 * π * Real.log 3 / Real.log 4))) := by
  set A := 1 + 5⁻¹ * Real.sin (2 * π * Real.log 3 / Real.log 4)
  have h := ((tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 4)).const_mul_atTop (by norm_num : (0 : ℝ) < 3))).const_sub
      1).mul_const A
  rw [sub_zero, one_mul] at h
  refine h.congr fun m => ?_
  rw [tail_three_mul_four_pow_sub_one,
    Nat.cast_sub (by have := Nat.one_le_pow m 4 (by norm_num); omega)]
  simp only [Function.comp, A]
  push_cast
  field_simp

/-- **No Kolmogorov constant, the two subsequences**: there is `c > 0` with
`k·Q(a node at depth k) → c` along `k = 4^m − 1` and `→ c·(1 + (1/5)·sin θ)` along `k = 3·4^m − 1`,
where `θ = 2π·ln 3/ln 4` has `sin θ < 0`
(`OscillatingTailWitness.sin_two_pi_log_three_div_log_four_neg`). Here the law is the
oscillating-tail law. -/
theorem exists_tendsto_mul_depthTail_subseq : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun m : ℕ => ((4 ^ m - 1 : ℕ) : ℝ) * depthTail (4 ^ m - 1) 0) atTop (𝓝 c) ∧
    Tendsto (fun m : ℕ => ((3 * 4 ^ m - 1 : ℕ) : ℝ) * depthTail (3 * 4 ^ m - 1) 0) atTop
      (𝓝 (c * (1 + 5⁻¹ * Real.sin (2 * π * Real.log 3 / Real.log 4)))) := by
  obtain ⟨c, hc, hu, -⟩ := exists_tendsto_depthTail_div_tail
  refine ⟨c, hc, ?_, ?_⟩
  · have := (hu.comp tendsto_four_pow_sub_one).mul tendsto_mul_tail_four_pow
    rw [mul_one] at this
    refine this.congr fun m => ?_
    have := tail_pos (4 ^ m - 1)
    simp only [Function.comp]
    field_simp
  · have := (hu.comp tendsto_three_mul_four_pow_sub_one).mul tendsto_mul_tail_three_mul_four_pow
    refine this.congr fun m => ?_
    have := tail_pos (3 * 4 ^ m - 1)
    simp only [Function.comp]
    field_simp

/-- **No Kolmogorov constant**: `k·Q(a node at depth k)`, from `R_0`, does not converge. Here the
law is the oscillating-tail law. -/
theorem not_tendsto_mul_depthTail : ¬ ∃ L : ℝ, Tendsto (fun k : ℕ => (k : ℝ) * depthTail k 0)
    atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨c, hc, h1, h2⟩ := exists_tendsto_mul_depthTail_subseq
  have e1 := tendsto_nhds_unique (hL.comp tendsto_four_pow_sub_one) h1
  have e2 := tendsto_nhds_unique (hL.comp tendsto_three_mul_four_pow_sub_one) h2
  have hs := sin_two_pi_log_three_div_log_four_neg
  have : c * (1 + 5⁻¹ * Real.sin (2 * π * Real.log 3 / Real.log 4)) < c := by nlinarith
  linarith

/-! ### The tree law: the depth of the derivation and the size of a deep generation -/

open scoped ProductionSpace

/-- **The depth tail as an event**: from `R_0`, the derivation has a node at depth `k` with
probability `depthTail k 0`. Here the law is the oscillating-tail law. -/
theorem toReal_productionArrayLaw_generation_ne_empty (k : ℕ) :
    (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal =
      depthTail k 0 := by
  rw [productionArrayLaw_generation_ne_empty, heightMass_eq_iterate,
    ENNReal.toReal_sub_of_le (iterate_oscLaw_le_one k 0) ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

/-- **The generation means as expectations**: from `R_0`, the expected number of nodes at depth `k`
is `generationMean k 0`. Here the law is the oscillating-tail law. -/
theorem toReal_lintegral_card_generation (k : ℕ) :
    (∫⁻ ω, ((generation oscillating.mult k 0 ω).card : ℝ≥0∞) ∂oscLaw.productionArrayLaw).toReal =
      generationMean k 0 := by
  rw [lintegral_card_generation]
  rfl

/-- **No Kolmogorov constant**, on the tree law: `k·Q(a node at depth k)`, from `R_0`, does not
converge. Here the law is the oscillating-tail law. -/
theorem not_tendsto_mul_productionArrayLaw_generation_ne_empty :
    ¬ ∃ L : ℝ, Tendsto (fun k : ℕ => (k : ℝ) *
      (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal)
      atTop (𝓝 L) := by
  simp_rw [toReal_productionArrayLaw_generation_ne_empty]
  exact not_tendsto_mul_depthTail

/-- **The deep generation given survival has mean tending to one**: from `R_0`,
`𝔼[|Z_k| ; Z_k ≠ 0]/Q(Z_k ≠ 0) → 1`, with `Z_k` generation `k` of the derivation tree (both numbers
are finite). Here the law is the oscillating-tail law. -/
theorem tendsto_setLIntegral_card_generation_div :
    Tendsto (fun k : ℕ =>
      (∫⁻ ω in {ω | generation oscillating.mult k 0 ω ≠ ∅},
          ((generation oscillating.mult k 0 ω).card : ℝ≥0∞) ∂oscLaw.productionArrayLaw).toReal /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal)
      atTop (𝓝 1) := by
  obtain ⟨c, hc, hu, he⟩ := exists_tendsto_depthTail_div_tail
  have h := he.div hu hc.ne'
  rw [div_self hc.ne'] at h
  refine h.congr fun k => ?_
  rw [setLIntegral_eq_of_support_subset, toReal_lintegral_card_generation,
    toReal_productionArrayLaw_generation_ne_empty]
  · have := tail_pos k
    simp only [Pi.div_apply]
    field_simp
  · intro ω hω
    simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero] at hω
    exact hω

/-- **The deep generation given survival is a single node**: from `R_0`,
`Q(|Z_k| ≥ 2)/Q(Z_k ≠ 0) → 0`, so the law of `|Z_k|` given `Z_k ≠ 0` tends to the point mass at one.
Here the law is the oscillating-tail law. -/
theorem tendsto_two_le_card_generation_div :
    Tendsto (fun k : ℕ =>
      (oscLaw.productionArrayLaw {ω | 2 ≤ (generation oscillating.mult k 0 ω).card}).toReal /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨c, hc, hu, he⟩ := exists_tendsto_depthTail_div_tail
  have h := (he.div hu hc.ne').sub_const 1
  rw [div_self hc.ne', sub_self] at h
  have hpos : ∀ᶠ k in atTop, 0 < depthTail k 0 := by
    filter_upwards [hu.eventually (lt_mem_nhds hc)] with k hk
    exact (div_pos_iff_of_pos_right (tail_pos k)).1 hk
  refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg) ?_ h
  filter_upwards [hpos] with k hk
  have hle := productionArrayLaw_two_le_card_generation_add_le oscLaw k 0
  have hfin : ∫⁻ ω, ((generation oscillating.mult k 0 ω).card : ℝ≥0∞)
      ∂oscLaw.productionArrayLaw ≠ ⊤ := by
    rw [lintegral_card_generation]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (meanMatrix_pow_smul_one_le_one k 0)
  have hreal := ENNReal.toReal_mono hfin hle
  have hsum := ne_top_of_le_ne_top hfin hle
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hsum).1 (ENNReal.add_ne_top.1 hsum).2,
    toReal_productionArrayLaw_generation_ne_empty, toReal_lintegral_card_generation] at hreal
  rw [toReal_productionArrayLaw_generation_ne_empty]
  have ht := tail_pos k
  have key : generationMean k 0 / tail k / (depthTail k 0 / tail k) - 1 =
      (generationMean k 0 - depthTail k 0) / depthTail k 0 := by
    field_simp
  simp only [Pi.div_apply]
  rw [key]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- **The conditioned deep generation against a test function**: from `R_0`, for every normalisation
`a_k` and every `φ` with `|φ| ≤ M`, `𝔼[φ(|Z_k|/a_k) ; Z_k ≠ 0]/Q(Z_k ≠ 0) − φ(1/a_k) → 0`. The
statement that every weak limit is a point mass is
`exists_eq_dirac_of_tendsto_setIntegral_comp_card_generation`. Here the law is the oscillating-tail
law. -/
theorem tendsto_setIntegral_comp_card_generation_div_sub (a : ℕ → ℝ) {φ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun k : ℕ =>
      (∫ ω in {ω | generation oscillating.mult k 0 ω ≠ ∅},
          φ ((generation oscillating.mult k 0 ω).card / a k) ∂oscLaw.productionArrayLaw) /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult k 0 ω ≠ ∅}).toReal -
        φ (1 / a k)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hu, -⟩ := exists_tendsto_depthTail_div_tail
  have hpos : ∀ᶠ k in atTop, 0 < depthTail k 0 := by
    filter_upwards [hu.eventually (lt_mem_nhds hc)] with k hk
    exact (div_pos_iff_of_pos_right (tail_pos k)).1 hk
  have h2 := tendsto_two_le_card_generation_div.const_mul (2 * M)
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hpos] with k hk
  have hb := abs_setIntegral_comp_card_generation_sub_le oscLaw k 0 (a k) hM
  rw [toReal_productionArrayLaw_generation_ne_empty] at hb ⊢
  rw [Real.norm_eq_abs, div_sub' hk.ne', abs_div, abs_of_pos hk, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hb hk.le

/-- **Every weak limit of the conditioned deep generations is a point mass**: from `R_0`, for every
normalisation `a_k`, every sequence of depths `σ_k → ∞` and every probability measure `μ` on `ℝ`, if
the conditioned laws of `|Z_{σ_k}|/a_{σ_k}` given `Z_{σ_k} ≠ 0` converge to `μ` against every
bounded continuous test function, then `μ` is a point mass: no Yaglom limit, under any
normalisation, is nondegenerate. Here the law is the oscillating-tail law. -/
theorem exists_eq_dirac_of_tendsto_setIntegral_comp_card_generation (a : ℕ → ℝ) {σ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) (μ : ProbabilityMeasure ℝ)
    (h : ∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun k : ℕ =>
      (∫ ω in {ω | generation oscillating.mult (σ k) 0 ω ≠ ∅},
          φ ((generation oscillating.mult (σ k) 0 ω).card / a (σ k)) ∂oscLaw.productionArrayLaw) /
        (oscLaw.productionArrayLaw {ω | generation oscillating.mult (σ k) 0 ω ≠ ∅}).toReal)
      atTop (𝓝 (∫ y, φ y ∂(μ : Measure ℝ)))) :
    ∃ x₀ : ℝ, (μ : Measure ℝ) = Measure.dirac x₀ := by
  refine ProbabilityMeasure.exists_eq_dirac_of_tendsto_apply μ (x := fun k => 1 / a (σ k))
    fun φ => ?_
  have hd := (tendsto_setIntegral_comp_card_generation_div_sub a (φ := φ) (M := ‖φ‖)
    fun x => by rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x).comp hσ
  have := (h φ).sub hd
  rw [sub_zero] at this
  refine this.congr fun k => ?_
  simp only [Function.comp]
  ring

end OscillatingTailWitness

end CountableSkeleton

end PricedGrammars
