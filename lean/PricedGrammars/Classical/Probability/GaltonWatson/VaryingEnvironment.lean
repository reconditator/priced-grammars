/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.CharP.Defs
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real
import PricedGrammars.Classical.Analysis.DelayedSurvival

/-!
# Galton–Watson processes in a varying environment: the extinction criterion by the means

A Galton–Watson process in a varying environment lets an individual of generation `n` have `j`
children with probability `p n j`, the law depending on the generation. Its generation-`n`
generating function is `f_n(s) = Σ_j p n j·s^j`, its generation mean `m_n = Σ_j j·p n j`, and the
extinction probability `q_n` of the line of one individual of generation `n` is the least solution
of `q_n = f_n(q_{n+1})`. With bounded offspring numbers and a uniform floor on the probability of
no child, the process dies out from generation `n` almost surely iff the series of inverse mean
products diverges: `q_n = 1 ↔ Σ_k (m_n⋯m_{n+k−1})⁻¹ = ∞` (Agresti, Kersting).

## Main definitions

* `VaryingGaltonWatson.genFun` — the generating function `f_n(s) = Σ_j p n j·s^j` of generation `n`.
* `VaryingGaltonWatson.mean` — the generation mean `m_n = Σ_j j·p n j`.
* `VaryingGaltonWatson.generatingMap` — the monotone map `x ↦ (n ↦ f_n(x(n+1)))` on `[0, ∞]^ℕ`.
* `VaryingGaltonWatson.extinctionVector` — its least fixed point `q`.

## Main results

* `VaryingGaltonWatson.extinctionVector_eq_one_iff` — **the extinction criterion by the means**:
  for laws `p n` (`Σ_j p n j = 1`) with offspring at most `bd` and `p n 0 ≥ c > 0` at every
  generation, `q_n = 1` iff `Σ_k (Π_{i<k} m_{n+i})⁻¹ = ∞`.
* `VaryingGaltonWatson.extinctionVector_lt_one_of_tsum_ne_top` — the half that needs no floor:
  for laws with offspring at most `bd`, a finite series gives `q_n < 1`.
* `VaryingGaltonWatson.extinctionVector_eq_one_of_tsum_eq_top` — the other half, for the same laws
  under the floor.
* `VaryingGaltonWatson.toReal_mean_mul_le`, `VaryingGaltonWatson.one_sub_toReal_genFun_le` — the two
  generating-function bounds behind it, for laws with offspring at most `bd`:
  `m y ≤ (1 − f(1 − y))(1 + bd² y)` and `1 − f(1 − y) ≤ m y − (m − 1 + p 0) y²` for `y ∈ [0, 1]`.
* `VaryingGaltonWatson.extinctionVector_shift` — the process started at generation `n` is the
  process of the shifted environment.

## Modeling decisions

* **Values in `[0, ∞]`.** The environment, the generating functions, the means and the extinction
  vector live in `ℝ≥0∞`, so a mean product that vanishes contributes `0⁻¹ = ∞` to the series: a
  generation in which no individual has a child makes the series diverge, as extinction requires.
* **The extinction vector is a least fixed point** (`OrderHom.lfp`), the analytic form of the
  extinction probabilities; no random process is constructed. The vector is indexed by the
  generation of the founding individual: the generations play the part of the types of a
  multitype system.
* **Bounded offspring** is the hypothesis `p n j = 0` for `j > bd`; **the floor** is
  `c ≤ p n 0` with `0 < c`, at every generation.
* **The route** is by generating-function bounds alone: a supersolution built from the tails of
  the series for the first half, and a telescoping lower bound on `1/(m_0⋯m_{k−1}(1 − q_k))` for the
  second.

## Scope

* The floor is needed for the divergent half: without it a process with one child or none
  (`f_n(s) = 1 − m_n + m_n s`) survives with positive probability whenever `Π m_n` stays positive,
  although every term of the series is then at least one (not proved here). The finite half needs
  bounded offspring only; replacing bounded offspring by a bound on the second moments (Kersting's
  condition) is not covered.
* Only the extinction criterion is stated: the asymptotics of the survival probabilities, the
  growth of the generation sizes and limit laws are not treated.

## References

* A. Agresti, *On the extinction times of varying and random environment branching processes*,
  J. Appl. Probab. 12 (1975).
* G. Kersting, *A unifying approach to branching processes in a varying environment*,
  J. Appl. Probab. 57 (2020).
* G. Kersting and V. Vatutin, *Discrete Time Branching Processes in Random Environment* (2017).

## Tags

Galton–Watson process, varying environment, extinction, generating function, branching process
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

namespace VaryingGaltonWatson

variable (p : ℕ → ℕ → ℝ≥0∞)

/-- **The generating function of generation `n`**: `f_n(s) = Σ_j p n j·s^j`, where `p n j` is the
probability that an individual of generation `n` has `j` children. -/
def genFun (n : ℕ) (s : ℝ≥0∞) : ℝ≥0∞ := ∑' j, p n j * s ^ j

/-- **The generation mean** `m_n = Σ_j j·p n j`: the expected number of children of an individual
of generation `n`. -/
def mean (n : ℕ) : ℝ≥0∞ := ∑' j : ℕ, (j : ℝ≥0∞) * p n j

theorem genFun_mono (n : ℕ) : Monotone (genFun p n) := fun _ _ h =>
  ENNReal.tsum_le_tsum fun j => mul_le_mul' le_rfl (pow_le_pow_left' h j)

/-- **The generating map of the environment**: `x ↦ (n ↦ f_n(x(n+1)))`, the generating map of the
multitype system whose types are the generations. -/
def generatingMap : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞) where
  toFun x n := genFun p n (x (n + 1))
  monotone' := fun _ _ h n => genFun_mono p n (h (n + 1))

theorem generatingMap_apply (x : ℕ → ℝ≥0∞) (n : ℕ) :
    generatingMap p x n = genFun p n (x (n + 1)) := rfl

/-- **The extinction vector**: `q_n`, the extinction probability of the line of one individual of
generation `n`, as the least fixed point of the generating map in `[0, ∞]^ℕ`. -/
def extinctionVector : ℕ → ℝ≥0∞ := OrderHom.lfp (generatingMap p)

/-- The extinction vector solves `q_n = f_n(q_{n+1})`. -/
theorem genFun_extinctionVector (n : ℕ) :
    genFun p n (extinctionVector p (n + 1)) = extinctionVector p n :=
  congrFun (OrderHom.map_lfp (generatingMap p)) n

/-- The extinction vector lies below every supersolution of the generating map. -/
theorem extinctionVector_le_of_generatingMap_le {x : ℕ → ℝ≥0∞} (h : generatingMap p x ≤ x) :
    extinctionVector p ≤ x :=
  OrderHom.lfp_le _ h

/-- **Shifting the environment**: the process founded in generation `n` is the process of the
environment `k ↦ p (n + k)` founded in generation `0`. -/
theorem extinctionVector_shift (n : ℕ) :
    extinctionVector (fun k => p (n + k)) = fun k => extinctionVector p (n + k) := by
  have hle : extinctionVector (fun k => p (n + k)) ≤ fun k => extinctionVector p (n + k) :=
    extinctionVector_le_of_generatingMap_le _ fun k => by
      rw [generatingMap_apply, show n + (k + 1) = n + k + 1 by omega]
      exact (genFun_extinctionVector p (n + k)).le
  refine le_antisymm hle fun k => ?_
  set q' := extinctionVector (fun k => p (n + k))
  let y : ℕ → ℝ≥0∞ := fun m => if n ≤ m then q' (m - n) else extinctionVector p m
  have hy : generatingMap p y ≤ y := fun m => by
    rw [generatingMap_apply]
    by_cases hm : n ≤ m
    · have h1 : y (m + 1) = q' (m - n + 1) := by
        simp only [y, if_pos (hm.trans (Nat.le_succ m))]
        congr 1
        omega
      have h2 : genFun p m = genFun (fun k => p (n + k)) (m - n) := by
        funext s
        simp only [genFun, Nat.add_sub_cancel' hm]
      have h3 : y m = q' (m - n) := if_pos hm
      rw [h1, h2, h3]
      exact (genFun_extinctionVector _ (m - n)).le
    · have h1 : y (m + 1) ≤ extinctionVector p (m + 1) := by
        by_cases hm1 : n ≤ m + 1
        · have hn : m + 1 = n := by omega
          simp only [y, hn, le_refl, if_true, Nat.sub_self]
          simpa using hle 0
        · simp only [y, if_neg hm1, le_refl]
      have h3 : y m = extinctionVector p m := if_neg hm
      rw [h3]
      exact (genFun_mono p m h1).trans (genFun_extinctionVector p m).le
  have := extinctionVector_le_of_generatingMap_le p hy (n + k)
  simpa [y] using this

variable {p}

/-- For laws, `f_n(1) = 1`. -/
theorem genFun_one (hp : ∀ n, ∑' j, p n j = 1) (n : ℕ) : genFun p n 1 = 1 := by
  simp [genFun, hp]

/-- For laws, the extinction vector is at most one. -/
theorem extinctionVector_le_one (hp : ∀ n, ∑' j, p n j = 1) : extinctionVector p ≤ 1 :=
  extinctionVector_le_of_generatingMap_le p fun n => by
    simp [generatingMap_apply, genFun_one hp]

/-! ### Bounded offspring: the real forms -/

section Bounded

variable {bd : ℕ}

theorem le_one_of_tsum (hp : ∀ n, ∑' j, p n j = 1) (n j : ℕ) : p n j ≤ 1 :=
  by simpa [hp n] using ENNReal.le_tsum (f := p n) j

theorem ne_top_of_tsum (hp : ∀ n, ∑' j, p n j = 1) (n j : ℕ) : p n j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (le_one_of_tsum hp n j)

theorem sum_toReal_eq_one (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) : ∑ j ∈ range (bd + 1), (p n j).toReal = 1 := by
  have h : ∑' j, p n j = ∑ j ∈ range (bd + 1), p n j :=
    tsum_eq_sum fun j hj => hbd n j (by simpa using hj)
  rw [← ENNReal.toReal_sum fun j _ => ne_top_of_tsum hp n j, ← h, hp n, ENNReal.toReal_one]

theorem genFun_ofReal (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    genFun p n (ENNReal.ofReal s) =
      ENNReal.ofReal (∑ j ∈ range (bd + 1), (p n j).toReal * s ^ j) := by
  rw [genFun, tsum_eq_sum (s := range (bd + 1)) fun j hj => by
      rw [hbd n j (by simpa using hj), zero_mul],
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ne_top_of_tsum hp n j),
    ENNReal.ofReal_pow hs]

theorem toReal_genFun_ofReal (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (genFun p n (ENNReal.ofReal s)).toReal = ∑ j ∈ range (bd + 1), (p n j).toReal * s ^ j := by
  rw [genFun_ofReal hp hbd n hs, ENNReal.toReal_ofReal (sum_nonneg fun j _ => by positivity)]

theorem mean_eq_ofReal (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    mean p n = ENNReal.ofReal (∑ j ∈ range (bd + 1), (j : ℝ) * (p n j).toReal) := by
  rw [mean, tsum_eq_sum (s := range (bd + 1)) fun j hj => by
      rw [hbd n j (by simpa using hj), mul_zero],
    ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
  refine sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_toReal (ne_top_of_tsum hp n j),
    ENNReal.ofReal_natCast]

theorem toReal_mean (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    (mean p n).toReal = ∑ j ∈ range (bd + 1), (j : ℝ) * (p n j).toReal := by
  rw [mean_eq_ofReal hp hbd n, ENNReal.toReal_ofReal (sum_nonneg fun j _ => by positivity)]

theorem mean_ne_top (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    mean p n ≠ ⊤ := by
  rw [mean_eq_ofReal hp hbd n]
  exact ENNReal.ofReal_ne_top

/-- With offspring at most `bd`, the generation mean is at most `bd`. Here every `p n` is a
probability law. -/
theorem toReal_mean_le (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ) :
    (mean p n).toReal ≤ bd := by
  rw [toReal_mean hp hbd n]
  calc ∑ j ∈ range (bd + 1), (j : ℝ) * (p n j).toReal
      ≤ ∑ j ∈ range (bd + 1), (bd : ℝ) * (p n j).toReal :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)) ENNReal.toReal_nonneg
    _ = bd := by rw [← mul_sum, sum_toReal_eq_one hp hbd n, mul_one]

/-- The mean plus the probability of no child is at least one: `m_n − 1 + p n 0 ≥ 0`. Here every
`p n` is a probability law with offspring at most `bd`. -/
theorem one_le_toReal_mean_add (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) : 1 ≤ (mean p n).toReal + (p n 0).toReal := by
  rw [toReal_mean hp hbd n, ← sum_toReal_eq_one hp hbd n, sum_range_succ' _ bd,
    sum_range_succ' (fun j => (j : ℝ) * (p n j).toReal) bd]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  have : ∀ j ∈ range bd, (p n (j + 1)).toReal ≤ ((j : ℝ) + 1) * (p n (j + 1)).toReal :=
    fun j _ => le_mul_of_one_le_left ENNReal.toReal_nonneg (by linarith [j.cast_nonneg (α := ℝ)])
  linarith [sum_le_sum this]

/-- `1 − j y + (j−1)₊ y² ≤ (1 − y)^j` for `y ≤ 1`. -/
theorem quadratic_le_one_sub_pow {y : ℝ} (hy1 : y ≤ 1) (j : ℕ) :
    1 - j * y + ((j - 1 : ℕ) : ℝ) * y ^ 2 ≤ (1 - y) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · have hj : ((j + 1 - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.add_sub_cancel, Nat.cast_sub h]; push_cast; ring
      have hj' : ((j - 1 : ℕ) : ℝ) = j - 1 := by rw [Nat.cast_sub h]; simp
      rw [hj]
      calc 1 - ((j + 1 : ℕ) : ℝ) * y + (((j - 1 : ℕ) : ℝ) + 1) * y ^ 2
          ≤ (1 - j * y + ((j - 1 : ℕ) : ℝ) * y ^ 2) * (1 - y) := by
            rw [hj']; push_cast
            nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ j by
              exact_mod_cast h)) (sq_nonneg y)) (sub_nonneg.mpr hy1)]
        _ ≤ (1 - y) ^ j * (1 - y) := mul_le_mul_of_nonneg_right ih (by linarith)

/-- **The upper generating-function bound**: with offspring at most `bd`, for `y ∈ [0, 1]`,
`m_n y ≤ (1 − f_n(1 − y))(1 + bd² y)`. Here every `p n` is a probability law, with generating
function `f_n` and mean `m_n`. -/
theorem toReal_mean_mul_le (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (mean p n).toReal * y ≤
      (1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal) * (1 + bd ^ 2 * y) := by
  rw [toReal_genFun_ofReal hp hbd n (by linarith), toReal_mean hp hbd n]
  have hs : (1 : ℝ) - ∑ j ∈ range (bd + 1), (p n j).toReal * (1 - y) ^ j =
      ∑ j ∈ range (bd + 1), ((p n j).toReal - (p n j).toReal * (1 - y) ^ j) := by
    rw [sum_sub_distrib, sum_toReal_eq_one hp hbd n]
  rw [hs, sum_mul, sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hjb : (j : ℝ) ≤ bd := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  rw [show (p n j).toReal - (p n j).toReal * (1 - y) ^ j = (p n j).toReal * (1 - (1 - y) ^ j) by
    ring, mul_assoc, mul_comm (j : ℝ), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpj
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · have h1 : (1 - y) ^ j ≤ 1 - y := pow_le_of_le_one (by linarith) (by linarith) h.ne'
    have h2 := DelayedSurvival.one_sub_pow_le hy0 hy1 j
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have hA : (j : ℝ) * (j - 1) / 2 ≤ bd ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show y ≤ 1 - (1 - y) ^ j by linarith)
      (mul_nonneg (sq_nonneg (bd : ℝ)) hy0), mul_le_mul_of_nonneg_right hA (sq_nonneg y)]

/-- **The lower generating-function bound**: with offspring at most `bd`,
`1 − f_n(1 − y) ≤ m_n y − (m_n − 1 + p n 0) y²` (for every `y ≤ 1`). Here every `p n` is a
probability law, with generating function `f_n` and mean `m_n`. -/
theorem one_sub_toReal_genFun_le (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (n : ℕ) {y : ℝ} (hy1 : y ≤ 1) :
    1 - (genFun p n (ENNReal.ofReal (1 - y))).toReal ≤
      (mean p n).toReal * y - ((mean p n).toReal - 1 + (p n 0).toReal) * y ^ 2 := by
  have hterm : ∀ j : ℕ, (p n j).toReal * ((j - 1 : ℕ) : ℝ) =
      (j : ℝ) * (p n j).toReal - (p n j).toReal + if j = 0 then (p n j).toReal else 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · rw [if_neg h.ne', Nat.cast_sub h]; push_cast; ring
  have hcount : ∑ j ∈ range (bd + 1), (p n j).toReal * ((j - 1 : ℕ) : ℝ) =
      (mean p n).toReal - 1 + (p n 0).toReal := by
    simp_rw [hterm]
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' (range (bd + 1)) 0, if_pos (by simp),
      toReal_mean hp hbd n, sum_toReal_eq_one hp hbd n]
  rw [← hcount, toReal_genFun_ofReal hp hbd n (by linarith), toReal_mean hp hbd n]
  have hs : (1 : ℝ) - ∑ j ∈ range (bd + 1), (p n j).toReal * (1 - y) ^ j =
      ∑ j ∈ range (bd + 1), ((p n j).toReal - (p n j).toReal * (1 - y) ^ j) := by
    rw [sum_sub_distrib, sum_toReal_eq_one hp hbd n]
  rw [hs, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hpj : 0 ≤ (p n j).toReal := ENNReal.toReal_nonneg
  have := mul_le_mul_of_nonneg_left (quadratic_le_one_sub_pow hy1 j) hpj
  nlinarith

/-- With offspring at most `bd`, the mean products are the real products of the generation means.
Here every `p n` is a probability law. -/
theorem prod_mean_eq_ofReal (hp : ∀ n, ∑' j, p n j = 1) (hbd : ∀ n j, bd < j → p n j = 0)
    (k : ℕ) :
    ∏ i ∈ range k, mean p i = ENNReal.ofReal (∏ i ∈ range k, (mean p i).toReal) := by
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => ENNReal.toReal_nonneg]
  exact prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (mean_ne_top hp hbd i)).symm

/-- The extinction probability of the initial generation of the environment shifted by `n` is
that of generation `n`. -/
private theorem extinctionVector_shift_apply_zero (p : ℕ → ℕ → ℝ≥0∞) (n : ℕ) :
    extinctionVector (fun k => p (n + k)) 0 = extinctionVector p n := by
  simp [extinctionVector_shift]

/-- **A finite series of inverse mean products gives survival**: for laws with offspring at most
`bd`, if `Σ_k (m_n⋯m_{n+k−1})⁻¹ < ∞` then `q_n < 1`. Here `m_n` is the mean of `p n` and `q_n` the
extinction probability from generation `n`. No floor is needed. -/
theorem extinctionVector_lt_one_of_tsum_ne_top (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) (n : ℕ)
    (hS : ∑' k, (∏ i ∈ range k, mean p (n + i))⁻¹ ≠ ⊤) : extinctionVector p n < 1 := by
  suffices key : ∀ p : ℕ → ℕ → ℝ≥0∞, (∀ n, ∑' j, p n j = 1) → (∀ n j, bd < j → p n j = 0) →
      ∑' k, (∏ i ∈ range k, mean p i)⁻¹ ≠ ⊤ → extinctionVector p 0 < 1 by
    rw [← extinctionVector_shift_apply_zero]
    exact key _ (fun k => hp _) (fun k j h => hbd _ j h) hS
  intro p hp hbd hS
  set C : ℝ := (bd : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := sq_nonneg _
  set μ : ℕ → ℝ := fun k => ∏ i ∈ range k, (mean p i).toReal with hμ
  have hμpos : ∀ k, 0 < μ k := fun k => by
    have hne : (∏ i ∈ range k, mean p i)⁻¹ ≠ ⊤ :=
      ne_top_of_le_ne_top hS (ENNReal.le_tsum k)
    rw [prod_mean_eq_ofReal hp hbd, ENNReal.inv_ne_top] at hne
    exact not_le.mp fun h => hne (ENNReal.ofReal_eq_zero.mpr h)
  have hμsucc : ∀ k, μ (k + 1) = μ k * (mean p k).toReal := fun k => by
    simp only [hμ, prod_range_succ]
  have hm : ∀ k, 0 < (mean p k).toReal := fun k => by
    have h1 := hμpos (k + 1)
    rw [hμsucc] at h1
    exact pos_of_mul_pos_right h1 (hμpos k).le
  set f : ℕ → ℝ := fun k => 1 / μ k with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => (one_div_pos.mpr (hμpos k)).le
  have hterm : ∀ k, (∏ i ∈ range k, mean p i)⁻¹ = ENNReal.ofReal (f k) := fun k => by
    rw [prod_mean_eq_ofReal hp hbd]
    change _ = ENNReal.ofReal (1 / μ k)
    rw [one_div, ENNReal.ofReal_inv_of_pos (hμpos k)]
  have hfs : Summable f := by
    have := ENNReal.summable_toReal hS
    simp_rw [hterm, ENNReal.toReal_ofReal (hf0 _)] at this
    exact this
  set T : ℕ → ℝ := fun k => ∑' j, f (k + j) with hTdef
  have hT : ∀ k, T k = f k + T (k + 1) := fun k => by
    have hs : Summable fun j => f (k + j) := hfs.comp_injective (add_right_injective k)
    simp only [hTdef]
    rw [hs.tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    exact tsum_congr fun j => by rw [add_assoc, add_comm 1 j]
  have hT0 : ∀ k, 0 ≤ T k := fun k => tsum_nonneg fun j => hf0 _
  set Z : ℕ → ℝ := fun k => T k + C * T (k + 1) with hZ
  have hZf : ∀ k, f k ≤ Z k := fun k => by
    simp only [hZ]; rw [hT k]; nlinarith [hT0 (k + 1)]
  have hZpos : ∀ k, 0 < Z k := fun k => (one_div_pos.mpr (hμpos k)).trans_le (hZf k)
  set y : ℕ → ℝ := fun k => 1 / (μ k * Z k) with hy
  have hy0 : ∀ k, 0 < y k := fun k => one_div_pos.mpr (mul_pos (hμpos k) (hZpos k))
  have hy1 : ∀ k, y k ≤ 1 := fun k => by
    have : 1 ≤ μ k * Z k := by
      have := mul_le_mul_of_nonneg_left (hZf k) (hμpos k).le
      rwa [hf, mul_one_div_cancel (hμpos k).ne'] at this
    exact (div_le_one (by linarith)).mpr this
  have hkey : ∀ k, y k * (1 + C * y (k + 1)) ≤ (mean p k).toReal * y (k + 1) := fun k => by
    have hA := hμpos k
    have hm' := hm k
    have hB := hZpos k
    have hB' := hZpos (k + 1)
    have hgap : Z (k + 1) + C * f (k + 1) ≤ Z k := by
      simp only [hZ]; rw [hT k, hT (k + 1)]; nlinarith [hf0 k]
    simp only [hy, hf, hμsucc] at hgap ⊢
    rw [show 1 / (μ k * Z k) * (1 + C * (1 / (μ k * (mean p k).toReal * Z (k + 1)))) =
        (Z (k + 1) + C * (1 / (μ k * (mean p k).toReal))) / (μ k * Z k * Z (k + 1)) by
          field_simp,
      show (mean p k).toReal * (1 / (μ k * (mean p k).toReal * Z (k + 1))) =
        Z k / (μ k * Z k * Z (k + 1)) by field_simp]
    exact div_le_div_of_nonneg_right hgap (by positivity)
  set x : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 - y k) with hx
  have hsup : generatingMap p x ≤ x := fun k => by
    rw [generatingMap_apply]
    have hg := toReal_mean_mul_le hp hbd k (hy0 (k + 1)).le (hy1 (k + 1))
    have hne : genFun p k (ENNReal.ofReal (1 - y (k + 1))) ≠ ⊤ := by
      rw [genFun_ofReal hp hbd k (by linarith [hy1 (k + 1)])]
      exact ENNReal.ofReal_ne_top
    simp only [hx]
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < 1 + C * y (k + 1) := by nlinarith [hy0 (k + 1)]
    have := le_of_mul_le_mul_right ((hkey k).trans hg) hpos
    linarith
  calc extinctionVector p 0 ≤ x 0 := extinctionVector_le_of_generatingMap_le p hsup 0
    _ < 1 := by
      simp only [hx]
      rw [ENNReal.ofReal_lt_one]
      linarith [hy0 0]

/-- One step of a quadratic recursion in reciprocals: if `0 < y ≤ m y' − a y'²` with `y' > 0`
and `a ≥ 0`, then `1/(m y') + a/m² ≤ 1/y`. -/
private theorem one_div_add_le_of_quadratic_recursion {y y' m a : ℝ} (hy : 0 < y) (hy' : 0 < y')
    (ha : 0 ≤ a) (hrec : y ≤ m * y' - a * y' ^ 2) : 1 / (m * y') + a / m ^ 2 ≤ 1 / y := by
  have hmk : 0 < m := by
    have : 0 < m * y' := by nlinarith [mul_nonneg ha (sq_nonneg y')]
    exact pos_of_mul_pos_left this hy'.le
  have hd : 0 < m - a * y' := by
    by_contra hd
    nlinarith
  have h1 : 1 / (y' * (m - a * y')) ≤ 1 / y := by
    apply one_div_le_one_div_of_le hy
    nlinarith
  have h2 : 1 / (m * y') + a / m ^ 2 ≤ 1 / (y' * (m - a * y')) := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos hmk hy', sq_nonneg (a * y'), mul_nonneg ha hy'.le]
  exact h2.trans h1

/-- **A quadratic recursion makes the inverse products summable**: let `0 < y_k ≤ 1`,
`y_k ≤ m_k y_{k+1} − a_k y_{k+1}²`, `a_k ≥ 0`, `a_k ≥ m_k − 1 + c` with `c > 0` and `m_k ≤ b`.
Then `Σ_k 1/(m_0⋯m_{k−1})` converges. -/
private theorem summable_one_div_prod_of_quadratic_recursion {m a y : ℕ → ℝ} {b c : ℝ}
    (hc : 0 < c) (hypos : ∀ k, 0 < y k) (hy1 : ∀ k, y k ≤ 1) (ha0 : ∀ k, 0 ≤ a k)
    (hac : ∀ k, m k - 1 + c ≤ a k) (hmb : ∀ k, m k ≤ b)
    (hyrec : ∀ k, y k ≤ m k * y (k + 1) - a k * y (k + 1) ^ 2) :
    Summable fun k => 1 / ∏ i ∈ range k, m i := by
  have hmpos : ∀ k, 0 < m k := fun k => by
    have hmy : 0 < m k * y (k + 1) := by
      nlinarith [hyrec k, hypos k, mul_nonneg (ha0 k) (sq_nonneg (y (k + 1)))]
    exact pos_of_mul_pos_left hmy (hypos (k + 1)).le
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hac' : ∀ k, m k - 1 + c' ≤ a k := fun k =>
    le_trans (by linarith [min_le_left c 1]) (hac k)
  set B : ℝ := max b 1 with hB
  have hB1 : (1 : ℝ) ≤ B := le_max_right _ _
  have hmle : ∀ k, m k ≤ B := fun k => (hmb k).trans (le_max_left _ _)
  set μ : ℕ → ℝ := fun k => ∏ i ∈ range k, m i with hμ
  have hμpos : ∀ k, 0 < μ k := fun k => prod_pos fun i _ => hmpos i
  have hμsucc : ∀ k, μ (k + 1) = μ k * m k := fun k => by simp only [hμ, prod_range_succ]
  have hμ0 : μ 0 = 1 := by simp [hμ]
  set z : ℕ → ℝ := fun k => 1 / (μ k * y k) with hz
  set e : ℕ → ℝ := fun k => a k / (m k ^ 2 * μ k) with he
  have he0 : ∀ k, 0 ≤ e k := fun k =>
    div_nonneg (ha0 k) (mul_nonneg (sq_nonneg _) (hμpos k).le)
  have hzstep : ∀ k, z (k + 1) + e k ≤ z k := fun k => by
    have hyk := hypos k
    have hy' := hypos (k + 1)
    have hmk := hmpos k
    have hμk := hμpos k
    have e1 : z (k + 1) + e k = (1 / (m k * y (k + 1)) + a k / m k ^ 2) / μ k := by
      simp only [hz, he, hμsucc]
      field_simp
    have e2 : z k = (1 / y k) / μ k := by
      simp only [hz]
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right
      (one_div_add_le_of_quadratic_recursion hyk hy' (ha0 k) (hyrec k)) hμk.le
  have htel : ∀ N, z N + ∑ k ∈ range N, e k ≤ z 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      linarith [hzstep N]
  have hzN : ∀ N, 1 / μ N ≤ z N := fun N => by
    simp only [hz]
    apply one_div_le_one_div_of_le (mul_pos (hμpos N) (hypos N))
    nlinarith [hμpos N, hy1 N]
  set θ : ℝ := 1 - c' / 2 with hθ
  set D : ℝ := 2 * B ^ 2 / c' with hD
  have hDθ : θ ≤ D := by
    simp only [hθ, hD]
    rw [le_div_iff₀ hc'0]
    nlinarith
  have hstep : ∀ k, 1 / μ k ≤ D * e k + θ / μ (k + 1) := fun k => by
    have hμk := hμpos k
    have hmk := hmpos k
    by_cases hmθ : θ ≤ m k
    · have hak : c' / 2 ≤ a k := by linarith [hac' k]
      have hDe : 1 / μ k ≤ D * e k := by
        simp only [hD, he]
        rw [show 2 * B ^ 2 / c' * (a k / (m k ^ 2 * μ k)) =
            (2 * B ^ 2 * a k) / (c' * m k ^ 2 * μ k) by field_simp,
          div_le_div_iff₀ hμk (by positivity)]
        have hm2 : m k ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hmk.le (hmle k) 2
        nlinarith [mul_le_mul_of_nonneg_left hak (sq_nonneg B),
          mul_le_mul_of_nonneg_left hm2 hc'0.le]
      have : 0 ≤ θ / μ (k + 1) := div_nonneg (by linarith) (hμpos _).le
      linarith
    · have hθm : 1 / μ k ≤ θ / μ (k + 1) := by
        rw [hμsucc, div_le_div_iff₀ hμk (mul_pos hμk hmk)]
        nlinarith
      nlinarith [he0 k, mul_nonneg (show (0 : ℝ) ≤ D by linarith [hDθ, hc'1]) (he0 k)]
  have hA : ∀ N, ∑ k ∈ range N, 1 / μ k ≤ 2 * D * z 0 / c' := by
    intro N
    have hsum := sum_le_sum fun k (_ : k ∈ range N) => hstep k
    rw [sum_add_distrib, ← mul_sum] at hsum
    have hshift : ∑ k ∈ range N, 1 / μ (k + 1) =
        ∑ k ∈ range N, 1 / μ k + 1 / μ N - 1 := by
      have h1 := sum_range_succ' (fun k => 1 / μ k) N
      have h2 := sum_range_succ (fun k => 1 / μ k) N
      rw [hμ0] at h1
      simp only [div_one] at h1
      linarith
    have hθsum : ∑ k ∈ range N, θ / μ (k + 1) = θ * ∑ k ∈ range N, 1 / μ (k + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [mul_one_div]
    have hD0 : 0 ≤ D := by positivity
    have hzN0 : 0 ≤ z N := le_trans (one_div_pos.mpr (hμpos N)).le (hzN N)
    rw [le_div_iff₀ hc'0]
    have hθ0 : 0 ≤ θ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (show ∑ k ∈ range N, e k ≤ z 0 - z N by
      linarith [htel N]) hD0
    have h2 : θ * ∑ k ∈ range N, 1 / μ (k + 1) =
        θ * ∑ k ∈ range N, 1 / μ k + θ * (1 / μ N) - θ := by rw [hshift]; ring
    have h3 := mul_le_mul_of_nonneg_left (hzN N) hθ0
    have h4 := mul_le_mul_of_nonneg_right hDθ hzN0
    rw [hθsum] at hsum
    rw [mul_sub] at h1
    have h7 : ∑ k ∈ range N, 1 / μ k - θ * ∑ k ∈ range N, 1 / μ k =
        (∑ k ∈ range N, 1 / μ k) * c' / 2 := by rw [hθ]; ring
    linarith
  exact summable_of_sum_range_le (fun k => (one_div_pos.mpr (hμpos k)).le) hA

/-- **A divergent series of inverse mean products gives extinction**: for laws with offspring at
most `bd` and a floor `c > 0` on the probability of no child at every generation, if
`Σ_k (m_n⋯m_{n+k−1})⁻¹ = ∞` then `q_n = 1`. Here `m_n` is the mean of `p n` and `q_n` the extinction
probability from generation `n`. -/
theorem extinctionVector_eq_one_of_tsum_eq_top (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {c : ℝ≥0∞} (hc : 0 < c) (hstop : ∀ n, c ≤ p n 0)
    (n : ℕ) (hS : ∑' k, (∏ i ∈ range k, mean p (n + i))⁻¹ = ⊤) : extinctionVector p n = 1 := by
  suffices key : ∀ p : ℕ → ℕ → ℝ≥0∞, (∀ n, ∑' j, p n j = 1) → (∀ n j, bd < j → p n j = 0) →
      (∀ n, c ≤ p n 0) → ∑' k, (∏ i ∈ range k, mean p i)⁻¹ = ⊤ →
      extinctionVector p 0 = 1 by
    rw [← extinctionVector_shift_apply_zero]
    exact key _ (fun k => hp _) (fun k j h => hbd _ j h) (fun k => hstop _) hS
  intro p hp hbd hstop hS
  by_contra hne
  have hq1 := extinctionVector_le_one hp
  have hlt : extinctionVector p 0 < 1 := lt_of_le_of_ne (hq1 0) hne
  refine absurd hS ?_
  have hqtop : ∀ k, extinctionVector p k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 k)
  set m : ℕ → ℝ := fun k => (mean p k).toReal with hmdef
  set a : ℕ → ℝ := fun k => m k - 1 + (p k 0).toReal with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    simp only [hadef, hmdef]; linarith [one_le_toReal_mean_add hp hbd k]
  set y : ℕ → ℝ := fun k => 1 - (extinctionVector p k).toReal with hydef
  have hy1 : ∀ k, y k ≤ 1 := fun k => by
    simp only [hydef]; linarith [ENNReal.toReal_nonneg (a := extinctionVector p k)]
  have hyrec : ∀ k, y k ≤ m k * y (k + 1) - a k * y (k + 1) ^ 2 := fun k => by
    have h := one_sub_toReal_genFun_le hp hbd k (hy1 (k + 1))
    have e : ENNReal.ofReal (1 - y (k + 1)) = extinctionVector p (k + 1) := by
      simp only [hydef, sub_sub_cancel, ENNReal.ofReal_toReal (hqtop (k + 1))]
    rwa [e, genFun_extinctionVector] at h
  have hy00 : 0 < y 0 := by
    have := ENNReal.toReal_lt_of_lt_ofReal (b := 1) (by simpa using hlt)
    simp only [hydef]; linarith
  have hypos : ∀ k, 0 < y k := by
    intro k
    induction k with
    | zero => exact hy00
    | succ k ih =>
      have h := hyrec k
      have hmy : 0 < m k * y (k + 1) := by nlinarith [ha0 k, sq_nonneg (y (k + 1))]
      exact pos_of_mul_pos_right hmy ENNReal.toReal_nonneg
  have hmpos : ∀ k, 0 < m k := fun k => by
    have h := hyrec k
    have hmy : 0 < m k * y (k + 1) := by nlinarith [ha0 k, sq_nonneg (y (k + 1)), hypos k]
    exact pos_of_mul_pos_left hmy (hypos (k + 1)).le
  have hc1 : c ≤ 1 := (hstop 0).trans (le_one_of_tsum hp 0 0)
  have hc'0 : 0 < c.toReal :=
    ENNReal.toReal_pos hc.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hc1)
  have hac : ∀ k, m k - 1 + c.toReal ≤ a k := fun k =>
    add_le_add_right (ENNReal.toReal_mono (ne_top_of_tsum hp k 0) (hstop k)) _
  have hsumm : Summable fun k => 1 / ∏ i ∈ range k, m i :=
    summable_one_div_prod_of_quadratic_recursion hc'0 hypos hy1 ha0 hac
      (fun k => toReal_mean_le hp hbd k) hyrec
  have hμpos : ∀ k, 0 < ∏ i ∈ range k, m i := fun k => prod_pos fun i _ => hmpos i
  have hterm : ∀ k, (∏ i ∈ range k, mean p i)⁻¹ = ENNReal.ofReal (1 / ∏ i ∈ range k, m i) :=
    fun k => by
      rw [prod_mean_eq_ofReal hp hbd, one_div, ENNReal.ofReal_inv_of_pos (hμpos k)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (one_div_pos.mpr (hμpos k)).le) hsumm]
  exact ENNReal.ofReal_ne_top

/-- **The extinction criterion by the means** (Agresti; Kersting): for laws with offspring at most
`bd` and a floor `c > 0` on the probability of no child at every generation, the line of an
individual of generation `n` dies out almost surely iff `Σ_k (m_n⋯m_{n+k−1})⁻¹ = ∞`, `m_n` the mean
of `p n`. -/
theorem extinctionVector_eq_one_iff (hp : ∀ n, ∑' j, p n j = 1)
    (hbd : ∀ n j, bd < j → p n j = 0) {c : ℝ≥0∞} (hc : 0 < c) (hstop : ∀ n, c ≤ p n 0)
    (n : ℕ) : extinctionVector p n = 1 ↔ ∑' k, (∏ i ∈ range k, mean p (n + i))⁻¹ = ⊤ :=
  ⟨fun h => by_contra fun hS => (extinctionVector_lt_one_of_tsum_ne_top hp hbd n hS).ne h,
    extinctionVector_eq_one_of_tsum_eq_top hp hbd hc hstop n⟩

end Bounded

end VaryingGaltonWatson
