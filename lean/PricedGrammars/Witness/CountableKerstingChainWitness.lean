/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.Probability.GaltonWatson.VaryingEnvironmentSurvival
public import PricedGrammars.Countable.ChainFinishing
public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableChainWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainSurvivalBound
import PricedGrammars.Countable.Finishing
import PricedGrammars.Witness.CountableClassTHypothesesWitness
import PricedGrammars.Witness.CountableInexactChainReadingsWitness

/-!
# Witnesses: two chains outside Kersting's critical case

Kersting's critical-case asymptotic `Q(a node at depth n) ~ 2/K_n`, with
`K_n = Σ_{k=1}^{n} kv_k/mn_{<k−1}` (`VaryingGaltonWatson.kerstingSum` of the number-of-references
environment, `kv_k = f''_k(1)/mn_k²`), needs an extra hypothesis. Two chains that finish with at
most two references per production show it.

* **Linear.** `R_n → ⟨R_{n+1}⟩ | a` at `(1/2, 1/2)`: every `kv_k = 0`, so `K_n = 0` and `2/K_n`
  reads `2/0 = ∞`, while `Q(a node at depth n) = 2^{−n}`. The two exact sides of Kersting's
  bound (`CountableSkeleton.chain_le_inv_one_sub_heightMass`,
  `CountableSkeleton.chain_inv_one_sub_heightMass_le`) are both equalities here.
* **Branching.** `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(3/4, 1/4)`: `mn_n = 1/2`, `kv_k = 2`,
  `K_n = 2(2^n − 1)`. The ratio `Q(a node at depth n)·K_n/2` converges to a limit `L` with
  `1/3 ≤ L ≤ 847/2048`; in particular `L < 1`, so the asymptotic fails.

## Main definitions

* `CountableSkeleton.KerstingChainWitness.binaryChain` — the chain `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩`.
* `CountableSkeleton.KerstingChainWitness.quarterLaw` — its law `(3/4, 1/4)` at every level.
* `CountableSkeleton.KerstingChainWitness.nodeProb` — the real sequence `a_0 = 1`,
  `a_{n+1} = a_n(2 − a_n)/4`, the probability of a node at depth `n`.

## Main results

* `CountableSkeleton.KerstingChainWitness.linearChain_outside_criticalCase` — on
  `passStop` at `InexactChainWitness.halfLaw`: the law finishes, every
  second factorial moment and every Kersting sum vanish, `2/K_n = ∞`, the probability of a node at
  depth `n` below any `R_m` is `2^{−n}`, and the ratio to `2/K_n` is `0` at every `n`.
* `CountableSkeleton.KerstingChainWitness.inv_one_sub_heightMass_halfLaw` — both exact sides of
  Kersting's bound (at most one reference per production) are equalities on the linear chain.
* `CountableSkeleton.KerstingChainWitness.binaryChain_outside_criticalCase` — on `binaryChain` at
  `quarterLaw`: the law finishes, every chain mean is `1/2`, every `kv_k` is `2`,
  `K_n = 2(2^n − 1)`, and `Q(a node at depth n)·K_n/2` tends to some `L` with
  `1/3 ≤ L ≤ 847/2048`.

## Modeling decisions

* "A node at depth `n`" below `R_m` is `1 − heightMass n R_m` (`CountableSkeleton.heightMass`);
  Kersting's sum is `VaryingGaltonWatson.kerstingSum` of `CountableSkeleton.chainRefCountLaw`,
  read from the start `R_0` (`m = 0`), and `kv_k = f''_k(1)/mn_k²`.
* The laws are read, not formed; the branching law's rows are `ENNReal.ofReal` of reals so that
  the depth probabilities are computed in `ℝ`.

## Scope

* Two witnesses. The decimal value of the limit `L` (`0.3929`, numerically) is not stated: only
  the proved bracket `[1/3, 847/2048]`. The existence of a limit of the ratio outside these two
  chains is not claimed.

## Tags

witness, countable skeleton, chain grammar, Kersting, varying environment, depth law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace KerstingChainWitness

open InexactChainWitness

/-! ### The linear chain `R_n → ⟨R_{n+1}⟩ | a` at `(1/2, 1/2)` -/

/-- Every second factorial moment of the number of references on the linear chain at `(1/2, 1/2)`
vanishes: every production has at most one reference. -/
theorem secondFactorialMoment_halfLaw (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment
      (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) n = 0 := by
  rw [secondFactorialMoment_chainRefCountLaw, tsum_bool]
  simp

/-- **Kersting's sum vanishes** on the linear chain, from every level and over every horizon. -/
theorem kerstingSum_halfLaw (m n : ℕ) :
    VaryingGaltonWatson.kerstingSum
      (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) m n = 0 := by
  rw [VaryingGaltonWatson.kerstingSum]
  exact Finset.sum_eq_zero fun k _ => by rw [secondFactorialMoment_halfLaw, ENNReal.zero_div]

/-- The mean products on the linear chain at `(1/2, 1/2)` are `2^{−n}`. -/
theorem prod_chainMean_halfLaw (m n : ℕ) :
    ∏ i ∈ range n, chainMean (fun _ (b : Bool) => b.toNat) halfLaw.rows (m + i) = 2⁻¹ ^ n := by
  simp [chainMean_halfLaw]

/-- **Both exact sides of Kersting's bound are equalities** on the linear chain: with at most
one reference per production, `1/μ + K/(2·1) = (1 − Q_{R_m}(height ≤ n))⁻¹ = 1/μ + (1/2)·K`, where
`μ` is the mean product and `K = 0` Kersting's sum. -/
theorem inv_one_sub_heightMass_halfLaw (m n : ℕ) :
    (∏ i ∈ range n, chainMean (fun _ (b : Bool) => b.toNat) halfLaw.rows (m + i))⁻¹ +
        VaryingGaltonWatson.kerstingSum
          (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) m n / (2 * (1 : ℕ)) =
        (1 - passStop.heightMass halfLaw.rows n m)⁻¹ ∧
      (1 - passStop.heightMass halfLaw.rows n m)⁻¹ =
        (∏ i ∈ range n, chainMean (fun _ (b : Bool) => b.toNat) halfLaw.rows (m + i))⁻¹ +
          ((1 : ℕ) : ℝ≥0∞) / 2 * VaryingGaltonWatson.kerstingSum
            (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) m n := by
  have hlo := chain_le_inv_one_sub_heightMass halfLaw PassStopChainsWitness.refsBoundedBy_one m n
  have hhi := chain_inv_one_sub_heightMass_le halfLaw PassStopChainsWitness.refsBoundedBy_one m n
  rw [kerstingSum_halfLaw] at hlo hhi ⊢
  simp only [ENNReal.zero_div, mul_zero, add_zero] at hlo hhi ⊢
  exact ⟨le_antisymm hlo hhi, le_antisymm hhi hlo⟩

/-- **The depth law of the linear chain**: below every `R_m`, a node at depth `n` has
probability `2^{−n}`. -/
theorem one_sub_heightMass_halfLaw (m n : ℕ) :
    1 - passStop.heightMass halfLaw.rows n m = 2⁻¹ ^ n := by
  have h := (inv_one_sub_heightMass_halfLaw m n).2
  rw [kerstingSum_halfLaw, mul_zero, add_zero, prod_chainMean_halfLaw] at h
  exact inv_injective h

/-- **The linear chain lies outside Kersting's critical case.** On `R_n → ⟨R_{n+1}⟩ | a` at
`(1/2, 1/2)`: the law finishes; every production has at most one reference; every second factorial
moment of the number of references, hence every `kv_k`, is zero, so Kersting's sum `K_n` from `R_0`
is zero and `2/K_n = ∞`; a node at depth `n` below any `R_m` has probability `2^{−n}`; and the ratio
of that probability to `2/K_n`, `Q(a node at depth n)·K_n/2`, is `0` at every `n`, not tending to
one. -/
theorem linearChain_outside_criticalCase :
    passStop.IsFinishing halfLaw.rows ∧ passStop.RefsBoundedBy 1 ∧
      (∀ n, VaryingGaltonWatson.secondFactorialMoment
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) n = 0) ∧
      (∀ n, 2 / VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) 0 n = ⊤) ∧
      (∀ m n, 1 - passStop.heightMass halfLaw.rows n m = 2⁻¹ ^ n) ∧
      ∀ n, (1 - passStop.heightMass halfLaw.rows n 0) * VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => b.toNat) halfLaw.rows) 0 n / 2 = 0 := by
  refine ⟨funext extinctionVector_halfLaw, PassStopChainsWitness.refsBoundedBy_one,
    secondFactorialMoment_halfLaw, fun n => ?_, one_sub_heightMass_halfLaw, fun n => ?_⟩
  · rw [kerstingSum_halfLaw]; exact ENNReal.div_zero two_ne_zero
  · rw [kerstingSum_halfLaw, mul_zero, ENNReal.zero_div]

/-! ### The branching chain `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(3/4, 1/4)` -/

/-- **The branching chain** `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩`: production `true` has two references
to the next level, `false` none. -/
abbrev binaryChain : CountableSkeleton ℕ := chain (fun _ => Bool) fun _ b => 2 * b.toNat

/-- The rows `(3/4, 1/4)` as reals: `1/4` at the branching production. -/
def quarterRow (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

theorem quarterRow_nonneg (b : Bool) : 0 ≤ quarterRow b := by
  cases b <;> norm_num [quarterRow]

/-- **The law** `(3/4, 1/4)` at every level of the branching chain. -/
def quarterLaw : binaryChain.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun b => ENNReal.ofReal (quarterRow b)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (quarterRow_nonneg _) (quarterRow_nonneg _)]
    norm_num [quarterRow])

theorem quarterLaw_rows (n : ℕ) (b : Bool) :
    quarterLaw.rows n b = ENNReal.ofReal (quarterRow b) := rfl

theorem refsBoundedBy_two : binaryChain.RefsBoundedBy 2 :=
  chain_refsBoundedBy_iff.2 fun _ b => by cases b <;> simp

/-- **Every chain mean is `1/2`** on the branching chain at `(3/4, 1/4)`. -/
theorem chainMean_quarterLaw (n : ℕ) :
    chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n = ENNReal.ofReal (1 / 2) := by
  rw [chainMean, tsum_bool]
  simp only [quarterLaw_rows, quarterRow]
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The second factorial moment of the number of references is `1/2` at every level of the branching
chain at `(3/4, 1/4)`. -/
theorem secondFactorialMoment_quarterLaw (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment
      (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) n =
        ENNReal.ofReal (1 / 2) := by
  rw [secondFactorialMoment_chainRefCountLaw, tsum_bool]
  simp only [quarterLaw_rows, quarterRow]
  norm_num
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **Every `kv_k` is `2`**: `f''_k(1)/mn_k² = (1/2)/(1/2)² = 2`. Here the chain is the branching
chain at `(3/4, 1/4)`. -/
theorem kv_quarterLaw (n : ℕ) :
    VaryingGaltonWatson.secondFactorialMoment
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) n /
      chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n ^ 2 = 2 := by
  rw [secondFactorialMoment_quarterLaw, chainMean_quarterLaw, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **Kersting's sum from `R_0`** is `K_n = 2(2^n − 1)`. Here the chain is the branching chain at
`(3/4, 1/4)`. -/
theorem kerstingSum_quarterLaw (n : ℕ) :
    VaryingGaltonWatson.kerstingSum
      (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n =
        ENNReal.ofReal (2 * (2 ^ n - 1)) := by
  rw [VaryingGaltonWatson.kerstingSum]
  simp_rw [mean_chainRefCountLaw, secondFactorialMoment_quarterLaw, chainMean_quarterLaw,
    prod_const, card_range]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (1 / 2) /
      (ENNReal.ofReal (1 / 2) ^ 2 * ENNReal.ofReal (1 / 2) ^ k) = ENNReal.ofReal (2 * 2 ^ k) := by
    intro k
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
    rw [← mul_pow]
    norm_num
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← mul_sum]
  congr 1
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  ring

/-- The probability of a node at depth `n`: `a_0 = 1`, `a_{n+1} = a_n(2 − a_n)/4`. -/
def nodeProb : ℕ → ℝ
  | 0 => 1
  | n + 1 => nodeProb n * (2 - nodeProb n) / 4

theorem nodeProb_succ (n : ℕ) : nodeProb (n + 1) = nodeProb n * (2 - nodeProb n) / 4 := rfl

theorem nodeProb_mem (n : ℕ) : 0 < nodeProb n ∧ nodeProb n ≤ 1 := by
  induction n with
  | zero => norm_num [nodeProb]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    rw [nodeProb_succ]
    constructor
    · have : 0 < 2 - nodeProb n := by linarith
      positivity
    · rw [div_le_one (by norm_num)]
      nlinarith

/-- **The depth law of the branching chain**: below every `R_m`, the derivations of height at
most `n` carry mass `1 − a_n`. -/
theorem heightMass_quarterLaw (n m : ℕ) :
    binaryChain.heightMass quarterLaw.rows n m = ENNReal.ofReal (1 - nodeProb n) := by
  induction n generalizing m with
  | zero => simp [heightMass_eq_iterate, nodeProb]
  | succ n ih =>
    rw [heightMass_eq_iterate, Function.iterate_succ_apply', chain_generatingMap_apply, tsum_bool,
      ← heightMass_eq_iterate, ih]
    simp only [quarterLaw_rows, quarterRow]
    have h1 := (nodeProb_mem n).2
    have h0 := (nodeProb_mem n).1
    simp only [Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, pow_zero, Bool.false_eq_true,
      if_false, if_true]
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by positivity), nodeProb_succ]
    congr 1
    ring

/-- At the law `(3/4, 1/4)` on the branching chain, a node at depth `n` below `R_m` has probability
`a_n`. -/
theorem one_sub_heightMass_quarterLaw (n m : ℕ) :
    1 - binaryChain.heightMass quarterLaw.rows n m = ENNReal.ofReal (nodeProb n) := by
  have h1 := (nodeProb_mem n).2
  rw [heightMass_quarterLaw, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

/-- `2^n·a_n` decreases. -/
theorem antitone_pow_mul_nodeProb : Antitone fun n => (2 : ℝ) ^ n * nodeProb n := by
  refine antitone_nat_of_succ_le fun n => ?_
  obtain ⟨h0, h1⟩ := nodeProb_mem n
  rw [nodeProb_succ, pow_succ]
  have : (2 : ℝ) ^ n * 2 * (nodeProb n * (2 - nodeProb n) / 4) =
      2 ^ n * nodeProb n * ((2 - nodeProb n) / 2) := by ring
  rw [this]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (by norm_num)]
  linarith

/-- `1/a_n ≤ 3·2^n − 2`. -/
theorem inv_nodeProb_le (n : ℕ) : (nodeProb n)⁻¹ ≤ 3 * 2 ^ n - 2 := by
  induction n with
  | zero => norm_num [nodeProb]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := nodeProb_mem n
    have hstep : (nodeProb (n + 1))⁻¹ ≤ 2 * (nodeProb n)⁻¹ + 2 := by
      rw [nodeProb_succ]
      have h2 : 0 < 2 - nodeProb n := by linarith
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      field_simp
      nlinarith
    calc _ ≤ 2 * (nodeProb n)⁻¹ + 2 := hstep
      _ ≤ 2 * (3 * 2 ^ n - 2) + 2 := by linarith
      _ = 3 * 2 ^ (n + 1) - 2 := by ring

/-- `2^n·a_n ≥ 1/3`. -/
theorem one_third_le_pow_mul_nodeProb (n : ℕ) : 1 / 3 ≤ (2 : ℝ) ^ n * nodeProb n := by
  have h0 := (nodeProb_mem n).1
  have h := inv_nodeProb_le n
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [inv_le_iff_one_le_mul₀ h0] at h
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- `2^3·a_3 = 847/2048`. -/
theorem pow_mul_nodeProb_three : (2 : ℝ) ^ 3 * nodeProb 3 = 847 / 2048 := by
  norm_num [nodeProb]

/-- **The ratio converges, with a bracket below one**: `a_n(2^n − 1)` tends to a limit `L` with
`1/3 ≤ L ≤ 847/2048`. -/
theorem exists_tendsto_nodeProb_mul :
    ∃ L : ℝ, Tendsto (fun n => nodeProb n * (2 ^ n - 1)) atTop (𝓝 L) ∧ 1 / 3 ≤ L ∧
      L ≤ 847 / 2048 := by
  set b := fun n => (2 : ℝ) ^ n * nodeProb n
  have hbdd : BddBelow (Set.range b) := ⟨1 / 3, by
    rintro _ ⟨n, rfl⟩; exact one_third_le_pow_mul_nodeProb n⟩
  have hb := tendsto_atTop_ciInf antitone_pow_mul_nodeProb hbdd
  have ha : Tendsto nodeProb atTop (𝓝 0) := by
    have hle : ∀ n, nodeProb n ≤ (1 / 2) ^ n := fun n => by
      have h : (2 : ℝ) ^ n * nodeProb n ≤ 2 ^ 0 * nodeProb 0 :=
        antitone_pow_mul_nodeProb (Nat.zero_le n)
      norm_num [nodeProb] at h
      rw [one_div_pow, le_div_iff₀ (by positivity), mul_comm]
      exact h
    exact squeeze_zero (fun n => (nodeProb_mem n).1.le) hle
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine ⟨⨅ n, b n, ?_, le_ciInf one_third_le_pow_mul_nodeProb, ?_⟩
  · have h := hb.sub ha
    rw [sub_zero] at h
    exact h.congr fun n => by ring
  · exact (ciInf_le hbdd 3).trans_eq pow_mul_nodeProb_three

/-- **The branching chain lies outside Kersting's critical case.** On
`R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(3/4, 1/4)`: every production has at most two references and the
law finishes; every chain mean is `1/2` and every `kv_k` is `2`; Kersting's sum from `R_0` is
`K_n = 2(2^n − 1)`; and the ratio of the probability of a node at depth `n` to `2/K_n`,
`Q(a node at depth n)·K_n/2`, tends to a limit `L` with `1/3 ≤ L ≤ 847/2048`, so not to one. -/
theorem binaryChain_outside_criticalCase :
    binaryChain.RefsBoundedBy 2 ∧ binaryChain.IsFinishing quarterLaw.rows ∧
      (∀ n, chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n =
        ENNReal.ofReal (1 / 2)) ∧
      (∀ n, VaryingGaltonWatson.secondFactorialMoment
          (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) n /
        chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows n ^ 2 = 2) ∧
      (∀ n, VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n =
          ENNReal.ofReal (2 * (2 ^ n - 1))) ∧
      ∃ L : ℝ, Tendsto (fun n => (1 - binaryChain.heightMass quarterLaw.rows n 0) *
          VaryingGaltonWatson.kerstingSum
            (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n / 2)
        atTop (𝓝 (ENNReal.ofReal L)) ∧ 1 / 3 ≤ L ∧ L ≤ 847 / 2048 := by
  obtain ⟨L, hL, hlo, hhi⟩ := exists_tendsto_nodeProb_mul
  have hfin : binaryChain.IsFinishing quarterLaw.rows := by
    refine isFinishing_of_hasFiniteExpectedSize quarterLaw
      (chain_hasFiniteExpectedSize_of_tendsto_lt_one quarterLaw.rows
        (fun n => by rw [chainMean_quarterLaw]; exact ENNReal.ofReal_ne_top)
        (L := ENNReal.ofReal (1 / 2)) ?_ ?_)
    · rw [show chainMean (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows =
        fun _ => ENNReal.ofReal (1 / 2) from funext chainMean_quarterLaw]
      exact tendsto_const_nhds
    · rw [ENNReal.ofReal_lt_one]; norm_num
  refine ⟨refsBoundedBy_two, hfin, chainMean_quarterLaw, kv_quarterLaw, kerstingSum_quarterLaw,
    L, ?_, hlo, hhi⟩
  have heq : ∀ n, (1 - binaryChain.heightMass quarterLaw.rows n 0) *
      VaryingGaltonWatson.kerstingSum
        (chainRefCountLaw (fun _ (b : Bool) => 2 * b.toNat) quarterLaw.rows) 0 n / 2 =
      ENNReal.ofReal (nodeProb n * (2 ^ n - 1)) := fun n => by
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [one_sub_heightMass_quarterLaw, kerstingSum_quarterLaw,
      ← ENNReal.ofReal_mul (nodeProb_mem n).1.le, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    ring
  simp_rw [heq]
  exact ENNReal.tendsto_ofReal hL

end KerstingChainWitness

end CountableSkeleton

end PricedGrammars
