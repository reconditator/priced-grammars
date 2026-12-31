/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Countable.CoreRuleSet
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GenerationMeans

/-!
# Climbs with returns at chosen block sizes

Rules `R_n` (`n ≥ 0`) with three productions: `R_n → ⟨R_{n+1}⟩^{u_n} | ⟨R_0⟩^{b_n} | a`, at the
probabilities `(p_n, e_n, 1 − p_n − e_n)`. The mean matrix has the entries
`M(R_n, R_{n+1}) = p_n u_n` and `M(R_n, R_0) = e_n b_n` and no other. With the climb means
`g_n = Π_{k<n} p_k u_k`, the paths from `R_0` that avoid `R_0` have total mean `g_n` at length `n`,
and the first-return coefficient at length `n + 1` is `g_n e_n b_n`. So the return coefficients can
be chosen freely once the climb is chosen: the Vere-Jones class and the local rate are read from
the returns alone, the block growth rate from the climb alone, and the open-block bit at `{R_0}`
from the tree system of the climb killed at `R_0`.

## Main definitions

* `CountableSkeleton.ReturnClimbFamily.Data` — the two block sizes and the two probabilities at
  each rule.
* `CountableSkeleton.ReturnClimbFamily.Data.skeleton`,
  `CountableSkeleton.ReturnClimbFamily.Data.law` — the skeleton and the law.
* `CountableSkeleton.ReturnClimbFamily.quadShare` — the numbers `1/((n+1)(n+2))`, of sum one and
  infinite mean.

## Main results

* `CountableSkeleton.ReturnClimbFamily.Data.isIrreducible_meanMatrix`,
  `CountableSkeleton.ReturnClimbFamily.Data.productive`,
  `CountableSkeleton.ReturnClimbFamily.Data.isPositiveLaw_law`.
* `CountableSkeleton.ReturnClimbFamily.Data.coeff_firstReturnSeries`,
  `CountableSkeleton.ReturnClimbFamily.Data.coeff_tabooRowSumSeries` — the two series at `R_0`.
* `CountableSkeleton.ReturnClimbFamily.isRTransient_of_lt_one`,
  `CountableSkeleton.ReturnClimbFamily.isRNull_of_eq_one`,
  `CountableSkeleton.ReturnClimbFamily.isRPositive_of_one_lt` — for a kernel with the first-return
  coefficients `θ t^{n+1}/((n+1)(n+2))`, `θ, t > 0`: R-transient at `θ < 1`, R-null at `θ = 1`,
  R-positive at `θ > 1`.
* `CountableSkeleton.ReturnClimbFamily.Data.not_hasOpenBlock`,
  `CountableSkeleton.ReturnClimbFamily.Data.hasOpenBlock` — no open block at `{R_0}` where the climb
  killed at `R_0` dies almost surely; an open block, for a climb that is a line (`u_n = 1`), under a
  lower bound on the killed climb's survival numbers and an upper bound on the probabilities of a
  return, each given by a one-step inequality, with the second below the first at `R_0`.

## Modeling decisions

* The probabilities are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; the law is
  assembled by `PMF.ofFintype`.
* The stop production has positive probability at every rule, so every rule can finish.

## Scope

A family of witnesses, one rule per level and no reference downwards except to `R_0`. The second
criterion on the open block is a sufficient condition.

## Tags

witness, countable skeleton, climb, first return, R-transient, R-null, R-positive, open block
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReturnClimbFamily

/-! ### The kernels with quadratically decaying return coefficients -/

/-- The numbers `1/((n+1)(n+2))`. -/
def quadShare (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

theorem quadShare_pos (n : ℕ) : 0 < quadShare n := by unfold quadShare; positivity

theorem quadShare_le (n : ℕ) : quadShare n ≤ 1 / 2 := by
  unfold quadShare
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem hasSum_quadShare : HasSum quadShare 1 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, quadShare k = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, quadShare]
      push_cast
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => (quadShare_pos n).le]
  simp_rw [h]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_sub 1

theorem tsum_ofReal_quadShare : ∑' n, ENNReal.ofReal (quadShare n) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (quadShare_pos n).le) hasSum_quadShare.summable,
    hasSum_quadShare.tsum_eq, ENNReal.ofReal_one]

/-- The mean of the numbers `1/((n+1)(n+2))` at `n + 1` is infinite. -/
theorem tsum_mul_ofReal_quadShare :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (quadShare n) = ⊤ := by
  by_contra hne
  have hterm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (quadShare n) =
      ENNReal.ofReal (1 / ((n + 2 : ℕ) : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), quadShare]
    congr 1
    push_cast
    field_simp
  simp_rw [hterm] at hne
  have hs := ENNReal.summable_toReal hne
  have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n + 2 : ℕ) : ℝ) := fun n => by positivity
  simp_rw [ENNReal.toReal_ofReal (hnn _)] at hs
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).1 hs)

section Kernel

variable {ι : Type*} {K : NonnegKernel ι} {o : ι} {θ t : ℝ}

/-- The value of the first-return series, at the coefficients `θ t^{n+1}/((n+1)(n+2))`. Here
`θ, t > 0`. -/
theorem eval_firstReturnSeries (hθ : 0 < θ) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) (z : ℝ≥0∞) :
    evalENNReal (K.firstReturnSeries o) z =
      ENNReal.ofReal θ * ∑' n, ENNReal.ofReal (quadShare n) * (ENNReal.ofReal t * z) ^ (n + 1) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left,
    NonnegKernel.firstReturnSeries, NonnegKernel.coeff_zero_firstPassageSeries, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  rw [← NonnegKernel.firstReturnSeries, hF,
    ENNReal.ofReal_mul (mul_nonneg hθ.le (quadShare_pos n).le), ENNReal.ofReal_mul hθ.le,
    ENNReal.ofReal_pow ht.le, mul_pow]
  ring

theorem eval_firstReturnSeries_inv (hθ : 0 < θ) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) :
    evalENNReal (K.firstReturnSeries o) (ENNReal.ofReal t)⁻¹ = ENNReal.ofReal θ := by
  rw [eval_firstReturnSeries hθ ht hF, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne'
    ENNReal.ofReal_ne_top]
  simp only [one_pow, mul_one, tsum_ofReal_quadShare]

theorem eval_firstReturnSeries_le (hθ : 0 < θ) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) {z : ℝ≥0∞} (hz : ENNReal.ofReal t * z ≤ 1) :
    evalENNReal (K.firstReturnSeries o) z ≤ ENNReal.ofReal θ * (ENNReal.ofReal t * z) := by
  rw [eval_firstReturnSeries hθ ht hF]
  gcongr
  calc ∑' n, ENNReal.ofReal (quadShare n) * (ENNReal.ofReal t * z) ^ (n + 1)
      ≤ ∑' n, ENNReal.ofReal (quadShare n) * (ENNReal.ofReal t * z) :=
        ENNReal.tsum_le_tsum fun n => by
          gcongr
          rw [pow_succ]
          exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hz)
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_ofReal_quadShare, one_mul]

/-- The first-return series with the coefficients `θ t^{n+1}/((n+1)(n+2))`, `θ, t > 0`, is infinite
beyond `1/t`. -/
theorem eval_firstReturnSeries_eq_top (hθ : 0 < θ) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) {z : ℝ≥0∞} (hz : 1 < ENNReal.ofReal t * z) :
    evalENNReal (K.firstReturnSeries o) z = ⊤ := by
  have hrad : radiusENNReal (PowerSeries.mk fun n => ENNReal.ofReal (quadShare n)) ≤ 1 := by
    rw [radiusENNReal, coeffGrowthRate, ENNReal.inv_le_one]
    refine ENNReal.one_le_limsup_rpow_one_div one_pos 1 fun j => ?_
    rw [coeff_mk]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold quadShare
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htop := evalENNReal_eq_top_of_radiusENNReal_lt (hrad.trans_lt hz)
  rw [evalENNReal_apply] at htop
  simp only [coeff_mk] at htop
  rw [eval_firstReturnSeries hθ ht hF]
  have : ∑' n, ENNReal.ofReal (quadShare n) * (ENNReal.ofReal t * z) ^ (n + 1) = ⊤ := by
    simp_rw [pow_succ, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, htop]
    rw [mul_assoc, ENNReal.top_mul (zero_lt_one.trans hz).ne']
  rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 hθ).ne']

/-- Return coefficients `θ t^{n+1}/((n+1)(n+2))` with `0 < θ < 1` and `t > 0`: R-transient. -/
theorem isRTransient_of_lt_one (hθ : 0 < θ) (hθ1 : θ < 1) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) : K.IsRTransient o := by
  rw [NonnegKernel.isRTransient_iff]
  have hle : (K.convergenceNorm o)⁻¹ ≤ (ENNReal.ofReal t)⁻¹ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : 1 < ENNReal.ofReal t * (K.convergenceNorm o)⁻¹ := by
      calc (1 : ℝ≥0∞) = ENNReal.ofReal t * (ENNReal.ofReal t)⁻¹ :=
            (ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).symm
        _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top hlt
    have h2 := K.evalENNReal_firstReturnSeries_le_one o
    rw [eval_firstReturnSeries_eq_top hθ ht hF h1] at h2
    exact absurd h2 (by simp)
  refine (evalENNReal_mono_right _ hle).trans_lt ?_
  rw [eval_firstReturnSeries_inv hθ ht hF]
  exact ENNReal.ofReal_lt_one.2 hθ1

/-- Return coefficients `t^{n+1}/((n+1)(n+2))` with `t > 0`: R-null. -/
theorem isRNull_of_eq_one (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (1 * quadShare n * t ^ (n + 1))) : K.IsRNull o := by
  have h1 : evalENNReal (K.firstReturnSeries o) (ENNReal.ofReal t)⁻¹ = 1 := by
    rw [eval_firstReturnSeries_inv one_pos ht hF, ENNReal.ofReal_one]
  refine ⟨NonnegKernel.isRRecurrent_of_evalENNReal_firstReturnSeries_eq_one h1, ?_⟩
  rw [NonnegKernel.meanReturnTime,
    NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one h1, inv_inv,
    tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, zero_mul, zero_mul, zero_add,
    ← tsum_mul_ofReal_quadShare]
  refine tsum_congr fun n => ?_
  rw [hF, one_mul, ENNReal.ofReal_mul (quadShare_pos n).le, ENNReal.ofReal_pow ht.le, mul_assoc,
    mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 ht).ne'
      ENNReal.ofReal_ne_top, one_pow, mul_one]

/-- Return coefficients `θ t^{n+1}/((n+1)(n+2))` with `θ > 1` and `t > 0`: R-positive. -/
theorem isRPositive_of_one_lt (hθ : 1 < θ) (ht : 0 < t)
    (hF : ∀ n, coeff (n + 1) (K.firstReturnSeries o) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1))) : K.IsRPositive o := by
  have h := eval_firstReturnSeries_inv (zero_lt_one.trans hθ) ht hF
  refine NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries
    (r := (ENNReal.ofReal t)⁻¹) (fun z hz => ?_) ?_
  · exact ne_top_of_le_ne_top (h ▸ ENNReal.ofReal_ne_top) (evalENNReal_mono_right _ hz.le)
  · rw [h]; exact ENNReal.one_lt_ofReal.2 hθ

/-- A first-return value below one at `z` puts the convergence norm at or below `1/z`. -/
theorem convergenceNorm_le_inv_of_eval_lt_one {z : ℝ≥0∞}
    (h : evalENNReal (K.firstReturnSeries o) z < 1) : K.convergenceNorm o ≤ z⁻¹ := by
  have h1 : evalENNReal (K.transitionSeries o o) z ≠ ⊤ := by
    rw [NonnegKernel.evalENNReal_transitionSeries_self, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt h).ne'
  have h2 := le_radiusENNReal_of_evalENNReal_ne_top h1
  rw [NonnegKernel.radiusENNReal_transitionSeries] at h2
  exact ENNReal.le_inv_iff_le_inv.1 h2

end Kernel

/-! ### The skeletons and the laws -/

/-- The data of a climb with returns: at each rule the two block sizes, positive, and the
probabilities of the climbing and the returning production, positive and of sum below one. -/
structure Data where
  /-- The number of references of the climbing production. -/
  up : ℕ → ℕ
  /-- The number of references of the returning production. -/
  back : ℕ → ℕ
  /-- The probability of the climbing production. -/
  pUp : ℕ → ℝ
  /-- The probability of the returning production. -/
  pBack : ℕ → ℝ
  up_pos : ∀ n, 0 < up n
  back_pos : ∀ n, 0 < back n
  pUp_pos : ∀ n, 0 < pUp n
  pBack_pos : ∀ n, 0 < pBack n
  add_lt_one : ∀ n, pUp n + pBack n < 1

namespace Data

variable (D : Data)

/-- The skeleton: at `R_n` the productions `⟨R_{n+1}⟩^{u_n}`, `⟨R_0⟩^{b_n}`, `a`. -/
abbrev skeleton : CountableSkeleton ℕ where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![Finsupp.single (n + 1) (D.up n), Finsupp.single 0 (D.back n), 0]

/-- The rows of the law at `R_n`: `(p_n, e_n, 1 − p_n − e_n)`, the probabilities of the climbing,
the returning and the stop production. -/
def row (n : ℕ) : Fin 3 → ℝ := ![D.pUp n, D.pBack n, 1 - D.pUp n - D.pBack n]

theorem row_pos (n : ℕ) (p : Fin 3) : 0 < D.row n p := by
  fin_cases p
  · exact D.pUp_pos n
  · exact D.pBack_pos n
  · have := D.add_lt_one n
    change 0 < 1 - D.pUp n - D.pBack n
    linarith

theorem sum_row (n : ℕ) : ∑ p, D.row n p = 1 := by
  rw [Fin.sum_univ_three]
  change D.pUp n + D.pBack n + (1 - D.pUp n - D.pBack n) = 1
  ring

/-- **The law of a climb with returns**, with the rows `row`. -/
def law : D.skeleton.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (D.row n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (D.row_pos n p).le, D.sum_row n,
      ENNReal.ofReal_one])

theorem law_rows (n : ℕ) (p : Fin 3) : D.law.rows n p = ENNReal.ofReal (D.row n p) := rfl

/-- **The law of a climb with returns is strictly positive**: every production has positive
probability. -/
theorem isPositiveLaw_law : IsPositiveLaw D.law := fun n p => ENNReal.ofReal_pos.2 (D.row_pos n p)

theorem hasFiniteProductions : D.skeleton.HasFiniteProductions := fun _ =>
  inferInstanceAs (Finite (Fin 3))

/-- **Every rule of the skeleton of a climb with returns is productive.** -/
theorem productive : D.skeleton.Productive := fun n =>
  .step (2 : Fin 3) fun S hS => absurd (by simp) hS

theorem refs_zero (n : ℕ) : D.skeleton.Refs n 0 :=
  ⟨(1 : Fin 3), by simpa using (D.back_pos n).ne'⟩

theorem refs_succ (n : ℕ) : D.skeleton.Refs n (n + 1) :=
  ⟨(0 : Fin 3), by simpa using (D.up_pos n).ne'⟩

theorem reach_zero (S : ℕ) : D.skeleton.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail (D.refs_succ k)

/-- **The mean matrix of a climb with returns is irreducible.** -/
theorem isIrreducible_meanMatrix : (D.skeleton.meanMatrix D.law.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff D.isPositiveLaw_law).2 fun R S =>
    Relation.TransGen.head' (D.refs_zero R) (D.reach_zero S)

/-- Bounded block sizes bound the references per production. -/
theorem refsBoundedBy {bd : ℕ} (hu : ∀ n, D.up n ≤ bd) (hb : ∀ n, D.back n ≤ bd) :
    D.skeleton.RefsBoundedBy bd := by
  intro n p
  rw [refCount]
  fin_cases p
  · change (Finsupp.single (n + 1) (D.up n)).degree ≤ bd
    simpa using hu n
  · change (Finsupp.single 0 (D.back n)).degree ≤ bd
    simpa using hb n
  · change (0 : ℕ →₀ ℕ).degree ≤ bd
    simp

theorem meanMatrix_apply' (n S : ℕ) :
    D.skeleton.meanMatrix D.law.rows n S =
      ENNReal.ofReal (D.pUp n) * (Finsupp.single (n + 1) (D.up n) S : ℕ) +
        ENNReal.ofReal (D.pBack n) * (Finsupp.single 0 (D.back n) S : ℕ) := by
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_three]
  change _ + _ + _ * (((0 : ℕ →₀ ℕ) S : ℕ) : ℝ≥0∞) = _
  rw [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
  rfl

theorem meanMatrix_succ (n : ℕ) :
    D.skeleton.meanMatrix D.law.rows n (n + 1) = ENNReal.ofReal (D.pUp n * D.up n) := by
  have hne : (0 : ℕ) ≠ n + 1 := (Nat.succ_ne_zero n).symm
  rw [meanMatrix_apply', Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne, Nat.cast_zero,
    mul_zero, add_zero, ENNReal.ofReal_mul (D.pUp_pos n).le, ENNReal.ofReal_natCast]

theorem meanMatrix_zero (n : ℕ) :
    D.skeleton.meanMatrix D.law.rows n 0 = ENNReal.ofReal (D.pBack n * D.back n) := by
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [meanMatrix_apply', Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne, Nat.cast_zero,
    mul_zero, zero_add, ENNReal.ofReal_mul (D.pBack_pos n).le, ENNReal.ofReal_natCast]

theorem meanMatrix_of_ne {n S : ℕ} (h1 : S ≠ n + 1) (h0 : S ≠ 0) :
    D.skeleton.meanMatrix D.law.rows n S = 0 := by
  rw [meanMatrix_apply']
  simp [Ne.symm h1, Ne.symm h0]

/-- **The climb means** `g_n = Π_{k<n} p_k u_k`. -/
def climbMean (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (D.pUp k * D.up k)

theorem climbMean_succ (n : ℕ) : D.climbMean (n + 1) = D.climbMean n * (D.pUp n * D.up n) :=
  Finset.prod_range_succ _ _

theorem climbMean_pos (n : ℕ) : 0 < D.climbMean n :=
  Finset.prod_pos fun k _ => mul_pos (D.pUp_pos k) (Nat.cast_pos.2 (D.up_pos k))

theorem climbMean_eq {g : ℕ → ℝ} (h0 : g 0 = 1) (h : ∀ n, g (n + 1) = g n * (D.pUp n * D.up n))
    (n : ℕ) : D.climbMean n = g n := by
  induction n with
  | zero => simp [climbMean, h0]
  | succ n ih => rw [climbMean_succ, ih, h]

/-- The paths from `R_0` avoiding `R_0`: after `n` steps they sit at `R_n`, with mean
`g_n = Π_{k<n} p_k u_k`. Here the mean matrix is that of a climb with returns. -/
theorem taboo_pow_apply (n j : ℕ) :
    ((D.skeleton.meanMatrix D.law.rows).taboo {0} ^ n) 0 j =
      if j = n then ENNReal.ofReal (D.climbMean n) else 0 := by
  induction n generalizing j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_zero, NonnegKernel.one_apply_self, if_pos rfl, climbMean, Finset.prod_range_zero,
        ENNReal.ofReal_one]
    · rw [pow_zero, NonnegKernel.one_apply_of_ne (Ne.symm hj), if_neg hj]
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single n fun k hk => by
      rw [ih, if_neg hk, zero_mul], ih, if_pos rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
    rcases eq_or_ne j (n + 1) with rfl | hj
    · rw [if_pos rfl, meanMatrix_succ, ← ENNReal.ofReal_mul (D.climbMean_pos n).le,
        climbMean_succ]
    · rw [meanMatrix_of_ne D hj hj0, mul_zero, if_neg hj]

/-- **The first-return coefficients at `R_0`**: `g_n e_n b_n` at length `n + 1`, `g_n` the climb
mean. Here the mean matrix is that of a climb with returns. -/
theorem coeff_firstReturnSeries (n : ℕ) :
    coeff (n + 1) ((D.skeleton.meanMatrix D.law.rows).firstReturnSeries 0) =
      ENNReal.ofReal (D.climbMean n * (D.pBack n * D.back n)) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single n fun j hj => by
      rw [taboo_pow_apply, if_neg hj, zero_mul],
    taboo_pow_apply, if_pos rfl, meanMatrix_zero, ← ENNReal.ofReal_mul (D.climbMean_pos n).le]

/-- **The block means at `R_0`**: `g_n` at length `n`, `g_n` the climb mean. Here the mean matrix is
that of a climb with returns. -/
theorem coeff_tabooRowSumSeries (n : ℕ) :
    coeff n ((D.skeleton.meanMatrix D.law.rows).tabooRowSumSeries 0) =
      ENNReal.ofReal (D.climbMean n) := by
  rw [NonnegKernel.coeff_tabooRowSumSeries, NonnegKernel.smul_apply,
    tsum_eq_single n fun j hj => by rw [taboo_pow_apply, if_neg hj, zero_mul],
    taboo_pow_apply, if_pos rfl, mul_one]

/-! ### The open block at `{R_0}` -/

theorem generatingMap_killedRegion (Q : ∀ n, D.skeleton.Production n → ℝ≥0∞) (s : ℕ → ℝ≥0∞)
    (n : ℕ) : (D.skeleton.killedRegion {0}).generatingMap Q s n =
      Q n (0 : Fin 3) * s (n + 1) ^ D.up n + Q n (1 : Fin 3) + Q n (2 : Fin 3) := by
  have h0 : (D.skeleton.killedRegion {0}).mult n (0 : Fin 3) =
      Finsupp.single (n + 1) (D.up n) := by
    ext S
    rw [killedRegion_mult_apply]
    by_cases hS : S = 0
    · subst hS; simp
    · rw [if_neg (by simpa using hS)]; rfl
  have h1 : (D.skeleton.killedRegion {0}).mult n (1 : Fin 3) = 0 := by
    ext S
    rw [killedRegion_mult_apply]
    by_cases hS : S = 0
    · subst hS; simp
    · rw [if_neg (by simpa using hS)]
      exact Finsupp.single_eq_of_ne hS
  have h2 : (D.skeleton.killedRegion {0}).mult n (2 : Fin 3) = 0 := by
    ext S
    rw [killedRegion_mult_apply]
    exact ite_self _
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three]
  rw [h0, h1, h2, Finsupp.prod_single_index (h := fun S k => s S ^ k) (pow_zero _),
    Finsupp.prod_zero_index,
    mul_one, mul_one]

/-- A production with no reference to `R_0` carries the factor one. -/
theorem mul_pow_degree_filter {a : ℝ≥0∞} {f : ℕ →₀ ℕ} {i : DecidablePred (· ∈ ({0} : Set ℕ))}
    (hf : f 0 = 0) :
    a * (0 : ℝ≥0∞) ^ (@Finsupp.filter _ _ _ (· ∈ ({0} : Set ℕ)) i f).degree = a := by
  have h : @Finsupp.filter _ _ _ (· ∈ ({0} : Set ℕ)) i f = 0 := by
    ext S
    rw [Finsupp.filter_apply]
    split_ifs with hS
    · rw [Set.mem_singleton_iff.1 hS, hf]; rfl
    · rfl
  rw [h, map_zero, pow_zero, mul_one]

/-- The survival numbers of the climb killed at `R_0`: `1 − rm(R_n)`, with `rm` the row mass. -/
def killedSurvival (n : ℕ) : ℝ := 1 - (D.skeleton.rowMass D.law.rows {0} n).toReal

theorem rowMass_le_one (n : ℕ) : D.skeleton.rowMass D.law.rows {0} n ≤ 1 :=
  (rowMass_le_finiteLeafMass _ _ _).trans (finiteLeafMass_le_one _ _ _)

theorem killedSurvival_mem (n : ℕ) : 0 ≤ D.killedSurvival n ∧ D.killedSurvival n ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (D.rowMass_le_one n)
  have h0 : 0 ≤ (D.skeleton.rowMass D.law.rows {0} n).toReal := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_one] at h
  unfold killedSurvival
  constructor <;> linarith

/-- The killed climb's system: `y_n = p_n (1 − (1 − y_{n+1})^{u_n})`. -/
theorem killedSurvival_eq (n : ℕ) :
    D.killedSurvival n = D.pUp n * (1 - (1 - D.killedSurvival (n + 1)) ^ D.up n) := by
  have hfix := congrFun (generatingMap_extinctionVector (G := D.skeleton.killedRegion {0})
    D.law.rows) n
  rw [generatingMap_killedRegion, ← rowMass_eq_extinctionVector, law_rows, law_rows, law_rows]
    at hfix
  have hne := ne_top_of_le_ne_top ENNReal.one_ne_top (D.rowMass_le_one (n + 1))
  have h0 := (D.row_pos n 0).le
  have h1 := (D.row_pos n 1).le
  have h2 := (D.row_pos n 2).le
  have hr := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hne), ENNReal.ofReal_ne_top⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hne))
      ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at hr
  change D.pUp n * _ + D.pBack n + (1 - D.pUp n - D.pBack n) = _ at hr
  unfold killedSurvival
  rw [sub_sub_cancel, ← hr]
  ring

/-- **No open block at `{R_0}`** of a climb with returns where the climb killed at `R_0` dies almost
surely from `R_0`. -/
theorem not_hasOpenBlock (h : D.killedSurvival 0 = 0) :
    ¬ D.skeleton.HasOpenBlock D.law.rows {0} := by
  rintro ⟨R, hR, hne⟩
  rw [Set.mem_singleton_iff] at hR
  subst hR
  refine hne ?_
  have h1 : D.skeleton.rowMass D.law.rows {0} 0 = 1 := by
    rw [killedSurvival, sub_eq_zero] at h
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (D.rowMass_le_one 0)),
      ← h, ENNReal.ofReal_one]
  rw [finiteLeafUnfinishedMass, h1]
  exact tsub_eq_zero_of_le (finiteLeafMass_le_one _ _ _)

/-- **An open block at `{R_0}`** of a climb with returns where a real sequence `y ≤ 1` satisfies
`y_n ≤ p_n y_{n+1}`, a sequence `r` with values in `[0, 1]` satisfies `e_n + p_n r_{n+1} ≤ r_n`, and
`r_0 < y_0`. Here `p_n` and `e_n` are the probabilities of the climbing and the returning production
at `R_n`, and the climb is a line: each climbing production has one reference (`u_n = 1`). -/
theorem hasOpenBlock (hu : ∀ n, D.up n = 1) {y r : ℕ → ℝ} (hy1 : ∀ n, y n ≤ 1)
    (hy : ∀ n, y n ≤ D.pUp n * y (n + 1)) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ 1)
    (hr : ∀ n, D.pBack n + D.pUp n * r (n + 1) ≤ r n) (h : r 0 < y 0) :
    D.skeleton.HasOpenBlock D.law.rows {0} := by
  classical
  refine ⟨0, Set.mem_singleton 0, ?_⟩
  have hrow : D.skeleton.rowMass D.law.rows {0} 0 ≤ ENNReal.ofReal (1 - y 0) := by
    rw [rowMass_eq_extinctionVector]
    refine extinctionVector_le_of_generatingMap_le (s := fun n => ENNReal.ofReal (1 - y n))
      (fun n => ?_) 0
    rw [generatingMap_killedRegion, hu, pow_one, law_rows, law_rows, law_rows,
      ← ENNReal.ofReal_mul (D.row_pos n 0).le,
      ← ENNReal.ofReal_add (mul_nonneg (D.row_pos n 0).le (by linarith [hy1 (n + 1)]))
        (D.row_pos n 1).le,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (D.row_pos n 0).le (by linarith [hy1 (n + 1)]))
        (D.row_pos n 1).le) (D.row_pos n 2).le]
    refine ENNReal.ofReal_le_ofReal ?_
    change D.pUp n * (1 - y (n + 1)) + D.pBack n + (1 - D.pUp n - D.pBack n) ≤ 1 - y n
    linarith [hy n]
  have hleaf : ENNReal.ofReal (1 - r 0) ≤ D.skeleton.finiteLeafMass D.law.rows {0} 0 := by
    have key : ∀ W : ∀ n, D.skeleton.Production n → ℝ≥0∞,
        (∀ n, W n (0 : Fin 3) = D.law.rows n (0 : Fin 3)) →
        (∀ n, W n (2 : Fin 3) = D.law.rows n (2 : Fin 3)) → ∀ N : ℕ,
        (fun n => ENNReal.ofReal (1 - r n)) ≤
          ((D.skeleton.killedRegion {0}).generatingMap W)^[N] 1 := by
      intro W hW0 hW2 N
      induction N with
      | zero => exact fun n => ENNReal.ofReal_le_one.2 (by linarith [hr0 n])
      | succ N ih =>
        rw [Function.iterate_succ_apply']
        refine le_trans (fun n => ?_) (OrderHom.monotone _ ih)
        rw [generatingMap_killedRegion, hu, pow_one, hW0, hW2, law_rows, law_rows,
          ← ENNReal.ofReal_mul (D.row_pos n 0).le]
        refine le_trans ?_ (add_le_add_left (le_add_right le_rfl) _)
        rw [← ENNReal.ofReal_add (mul_nonneg (D.row_pos n 0).le (by linarith [hr1 (n + 1)]))
          (D.row_pos n 2).le]
        refine ENNReal.ofReal_le_ofReal ?_
        change 1 - r n ≤ D.pUp n * (1 - r (n + 1)) + (1 - D.pUp n - D.pBack n)
        linarith [hr n]
    rw [finiteLeafMass]
    refine le_iSup_of_le ⟨0, Set.mem_Iio.2 one_pos⟩ (le_iInf fun N => ?_)
    refine key _ (fun n => ?_) (fun n => ?_) N 0
    · exact mul_pow_degree_filter (by simp)
    · exact mul_pow_degree_filter rfl
  rw [finiteLeafUnfinishedMass]
  refine (tsub_pos_of_lt (hrow.trans_lt (lt_of_lt_of_le ?_ hleaf))).ne'
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hy1 0])).2 (by linarith)

end Data

end ReturnClimbFamily

end CountableSkeleton

end PricedGrammars
