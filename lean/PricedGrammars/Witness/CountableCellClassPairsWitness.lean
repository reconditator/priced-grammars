/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableReturnClimbFamilyWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GenerationMeans
import PricedGrammars.Classical.NonnegKernel.RPositivity
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.GlobalRateFactorization
import PricedGrammars.Countable.OpenBlockZeroOne
import PricedGrammars.Countable.PhaseCells

/-!
# Every phase cell holds every Vere-Jones class

For each of the eight phase cells of a countable skeleton and each of Vere-Jones' three classes
(R-transient, R-null, R-positive) there is a strictly positive law on a productive skeleton with
finitely many productions at every rule, with an irreducible mean matrix, in that cell and in that
class at every rule. All of them are climbs with returns: the shape of the climb decides the cell,
the returns decide the class. In the cells of global rate at most one, and in the cell of pure
global survival, two references per production suffice.

## Main definitions

* `CountableSkeleton.ReturnClimbFamily.returnProb` — the probability of the returning production
  that gives the first-return coefficients `θ·16^{−(n+1)}/((n+1)(n+2))` over a climb of given means.
* `CountableSkeleton.ReturnClimbFamily.halfClimb`,
  `CountableSkeleton.ReturnClimbFamily.thinClimb`,
  `CountableSkeleton.ReturnClimbFamily.criticalClimb`,
  `CountableSkeleton.ReturnClimbFamily.lineClimb`,
  `CountableSkeleton.ReturnClimbFamily.wideClimb`,
  `CountableSkeleton.ReturnClimbFamily.doublingClimb`
  — the six climbs.

## Main results

* `CountableSkeleton.ReturnClimbFamily.exists_law_of_cell_of_class` — each of the twenty-four pairs
  of a cell and a class has a law.
* `CountableSkeleton.ReturnClimbFamily.exists_law_of_cell_of_class_refsBoundedBy_two` — with at most
  two references per production in the cells 1, 2, 3, 4 and 6.

## Modeling decisions

* The cells and the classes are quantified as members of explicit lists of predicates.
* A climb has the means `g_n = 2^{−n}` (cell 1), `2/((n+1)(n+2))` (cell 2), `1` by critical
  doubling (cells 3 and 7s), `(n+2)/(2(n+1))` by single references (cells 4 and 7n), `2^n` by ever
  larger and ever rarer productions (cell 5), `(3/2)^n` by doubling (cell 6). In the cells 7s and 7n
  the returning production of `R_n` has `32^{n+1}` references, which multiplies the return
  coefficients by `32^{n+1}` and leaves the probabilities as they are.
* The class is set by one number `θ`: the first-return series at its radius has the value `θ`, and
  an infinite derivative there; `θ = 1/2, 1, 2` gives R-transient, R-null, R-positive.

## Scope

The laws of the cells 5, 7s and 7n used here have unboundedly many references per production; which
pairs of these cells occur with boundedly many is not treated here.

## Tags

witness, countable skeleton, phase cell, R-transient, R-null, R-positive, global rate, local rate
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReturnClimbFamily

/-- The probability of the returning production over a climb of means `g`. It is zero where `g n` is
zero. -/
def returnProb (θ : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ := θ * quadShare n * (1 / 16) ^ (n + 1) / g n

theorem returnProb_pos {θ : ℝ} (hθ : 0 < θ) {g : ℕ → ℝ} (hg : ∀ n, 0 < g n) (n : ℕ) :
    0 < returnProb θ g n := by
  have := quadShare_pos n
  have := hg n
  unfold returnProb
  positivity

/-- Over climb means at least `2^{−n}` a return has probability at most `1/16`. Here `θ` is in
`(0, 2]`. -/
theorem returnProb_le {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 2) {g : ℕ → ℝ}
    (hg : ∀ n, (1 / 2) ^ n ≤ g n) (n : ℕ) : returnProb θ g n ≤ 1 / 16 := by
  have h1 := quadShare_pos n
  have h2 := quadShare_le n
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  unfold returnProb
  rw [div_le_iff₀ (hp.trans_le (hg n))]
  have h3 : θ * quadShare n ≤ 1 := by nlinarith
  have h4 : ((1 : ℝ) / 16) ^ (n + 1) ≤ 1 / 16 * (1 / 2) ^ n := by
    rw [pow_succ, mul_comm]
    gcongr
    norm_num
  calc θ * quadShare n * (1 / 16) ^ (n + 1) ≤ 1 * (1 / 16 * (1 / 2) ^ n) := by gcongr
    _ ≤ 1 / 16 * g n := by rw [one_mul]; gcongr; exact hg n

/-! ### Reading the rates and the class from the series -/

namespace Data

variable {D : Data} {g : ℕ → ℝ} {θ t : ℝ}

/-- The data have climb means `g`, and the first-return coefficients `θ t^{n+1}/((n+1)(n+2))`, with
`θ` in `(0, 2]` and `t` positive. -/
structure HasSeries (D : Data) (g : ℕ → ℝ) (θ t : ℝ) : Prop where
  theta_pos : 0 < θ
  theta_le : θ ≤ 2
  t_pos : 0 < t
  climb : ∀ n, D.climbMean n = g n
  returns : ∀ n, g n * (D.pBack n * D.back n) = θ * quadShare n * t ^ (n + 1)

theorem HasSeries.coeff_eq (h : D.HasSeries g θ t) (n : ℕ) :
    coeff (n + 1) ((D.skeleton.meanMatrix D.law.rows).firstReturnSeries 0) =
      ENNReal.ofReal (θ * quadShare n * t ^ (n + 1)) := by
  rw [D.coeff_firstReturnSeries, h.climb, h.returns]

/-- At `t = 1/16` the first-return series is below one at `2`. Here the data have climb means `g`
and first-return coefficients `θ t^{n+1}/((n+1)(n+2))` with `θ` in `(0, 2]`. -/
theorem HasSeries.eval_two_lt (h : D.HasSeries g θ (1 / 16)) :
    evalENNReal ((D.skeleton.meanMatrix D.law.rows).firstReturnSeries 0) 2 < 1 := by
  have h2 : ENNReal.ofReal (1 / 16) * 2 = ENNReal.ofReal (1 / 8) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine (eval_firstReturnSeries_le h.theta_pos h.t_pos h.coeff_eq (z := 2) ?_).trans_lt ?_
  · rw [h2]; exact ENNReal.ofReal_le_one.2 (by norm_num)
  · rw [h2, ← ENNReal.ofReal_mul h.theta_pos.le]
    refine ENNReal.ofReal_lt_one.2 ?_
    linarith [h.theta_le]

theorem HasSeries.eval_one_lt (h : D.HasSeries g θ (1 / 16)) :
    evalENNReal ((D.skeleton.meanMatrix D.law.rows).firstReturnSeries 0) 1 < 1 :=
  (evalENNReal_mono_right _ one_le_two).trans_lt h.eval_two_lt

/-- At `t = 1/16` the local rate at `R_0` is at most `1/2`. Here the data have climb means `g` and a
first-return series with coefficients `θ t^{n+1}/((n+1)(n+2))` with `θ` in `(0, 2]`. -/
theorem HasSeries.localRate_le (h : D.HasSeries g θ (1 / 16)) :
    D.skeleton.localRate D.law.rows 0 ≤ 2⁻¹ :=
  convergenceNorm_le_inv_of_eval_lt_one h.eval_two_lt

theorem HasSeries.localRate_lt_one (h : D.HasSeries g θ (1 / 16)) :
    D.skeleton.localRate D.law.rows 0 < 1 :=
  h.localRate_le.trans_lt (ENNReal.inv_lt_one.2 (by norm_num))

/-- At `t = 2` the local rate exceeds one. Here the data have climb means `g` and a first-return
series with coefficients `θ t^{n+1}/((n+1)(n+2))` with `θ` in `(0, 2]`. -/
theorem HasSeries.isCell7 (h : D.HasSeries g θ 2) : D.skeleton.IsCell7 D.law.rows := by
  refine (isCell_iff_of_isIrreducible D.isIrreducible_meanMatrix 0).2.2.2.2.2.2.2 ?_
  rw [← not_le, ← firstReturnMass_le_one_iff_localRate_le_one, firstReturnMass_eq,
    eval_firstReturnSeries_eq_top h.theta_pos h.t_pos h.coeff_eq (by simp)]
  simp

theorem coeff_tabooRowSumSeries_ne_top (D : Data) (m : ℕ) :
    coeff m ((D.skeleton.meanMatrix D.law.rows).tabooRowSumSeries 0) ≠ ⊤ := by
  rw [D.coeff_tabooRowSumSeries]
  exact ENNReal.ofReal_ne_top

theorem globalRate_zero (D : Data) : D.skeleton.globalRate D.law.rows 0 =
    max (D.skeleton.localRate D.law.rows 0) (D.skeleton.blockGrowthRate D.law.rows 0) :=
  globalRate_eq_max _ 0 D.coeff_tabooRowSumSeries_ne_top

theorem blockGrowthRate_le (hg : ∀ n, D.climbMean n = g n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n, g n ≤ r ^ n) : D.skeleton.blockGrowthRate D.law.rows 0 ≤ ENNReal.ofReal r := by
  rw [blockGrowthRate_eq]
  refine coeffGrowthRate_le_of_coeff_le_mul_pow ENNReal.one_ne_top fun m => ?_
  rw [D.coeff_tabooRowSumSeries, hg, one_mul, ← ENNReal.ofReal_pow hr]
  exact ENNReal.ofReal_le_ofReal (h m)

theorem one_le_blockGrowthRate (hg : ∀ n, D.climbMean n = g n) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, c / ((n : ℝ) + 1 + 1) ^ 2 ≤ g n) :
    1 ≤ D.skeleton.blockGrowthRate D.law.rows 0 := by
  rw [blockGrowthRate_eq]
  refine ENNReal.one_le_limsup_rpow_one_div hc 1 fun j => ?_
  rw [D.coeff_tabooRowSumSeries, hg, Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal (h j)

theorem le_blockGrowthRate (hg : ∀ n, D.climbMean n = g n) {r : ℝ} (hr : 0 < r)
    (h : ∀ n, r ^ n ≤ g n) : ENNReal.ofReal r ≤ D.skeleton.blockGrowthRate D.law.rows 0 := by
  have h1 : evalENNReal ((D.skeleton.meanMatrix D.law.rows).tabooRowSumSeries 0)
      (ENNReal.ofReal r)⁻¹ = ⊤ := by
    rw [evalENNReal_apply]
    refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.le.trans
      (ENNReal.tsum_le_tsum fun n => ?_))
    rw [D.coeff_tabooRowSumSeries, hg]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal r * (ENNReal.ofReal r)⁻¹) ^ n := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top, one_pow]
      _ = ENNReal.ofReal (r ^ n) * (ENNReal.ofReal r)⁻¹ ^ n := by
          rw [mul_pow, ENNReal.ofReal_pow hr.le]
      _ ≤ _ := by gcongr; exact h n
  have h2 := radiusENNReal_le_of_evalENNReal_eq_top D.coeff_tabooRowSumSeries_ne_top h1
  rw [blockGrowthRate_eq]
  exact ENNReal.inv_le_inv.1 h2

/-- The global rate at `R_0` is one at `t = 1/16` where the climb means `g` lie between a positive
multiple of `(n+2)^{−2}` and one. Here the coefficients of the first-return series are
`θ t^{n+1}/((n+1)(n+2))` with `θ` in `(0, 2]`. -/
theorem HasSeries.globalRate_eq_one (h : D.HasSeries g θ (1 / 16)) {c : ℝ} (hc : 0 < c)
    (h1 : ∀ n : ℕ, c / ((n : ℝ) + 1 + 1) ^ 2 ≤ g n) (h2 : ∀ n, g n ≤ 1) :
    D.skeleton.globalRate D.law.rows 0 = 1 := by
  rw [D.globalRate_zero]
  refine le_antisymm (max_le h.localRate_lt_one.le ?_)
    ((one_le_blockGrowthRate h.climb hc h1).trans (le_max_right _ _))
  have := blockGrowthRate_le h.climb zero_le_one (fun n => (h2 n).trans_eq (one_pow n).symm)
  rwa [ENNReal.ofReal_one] at this

theorem HasSeries.one_lt_globalRate (h : D.HasSeries g θ t) {r : ℝ} (hr : 1 < r)
    (h1 : ∀ n, r ^ n ≤ g n) : 1 < D.skeleton.globalRate D.law.rows 0 := by
  rw [D.globalRate_zero]
  exact lt_max_of_lt_right ((ENNReal.one_lt_ofReal.2 hr).trans_le
    (le_blockGrowthRate h.climb (zero_lt_one.trans hr) h1))

theorem isFinishing_iff (h : D.HasSeries g θ (1 / 16)) :
    D.skeleton.IsFinishing D.law.rows ↔ ¬ D.skeleton.HasOpenBlock D.law.rows {0} :=
  isFinishing_iff_not_hasOpenBlock_singleton D.productive D.isPositiveLaw_law
    D.isIrreducible_meanMatrix h.localRate_lt_one.le

theorem extinctionVector_pos (D : Data) (R : ℕ) : 0 < D.skeleton.extinctionVector D.law.rows R :=
  D.isPositiveLaw_law.extinctionVector_pos (D.productive R)

end Data

/-- **The class of a climb with returns**: for each of Vere-Jones' classes there is a `θ` in
`(0, 2]` at which every data with the first-return coefficients `θ t^{n+1}/((n+1)(n+2))`, `t > 0`,
has that class at every rule. -/
theorem exists_theta_of_class
    (K : NonnegKernel ℕ → ℕ → Prop) (hK : K ∈ ([NonnegKernel.IsRTransient, NonnegKernel.IsRNull,
      NonnegKernel.IsRPositive] : List (NonnegKernel ℕ → ℕ → Prop))) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 2 ∧ ∀ (D : Data) (g : ℕ → ℝ) (t : ℝ), D.HasSeries g θ t →
      ∀ R, K (D.skeleton.meanMatrix D.law.rows) R := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl
  · exact ⟨1 / 2, by norm_num, by norm_num, fun D g t h R =>
      (D.isIrreducible_meanMatrix.isRTransient_iff R 0).2
        (isRTransient_of_lt_one h.theta_pos (by norm_num) h.t_pos h.coeff_eq)⟩
  · exact ⟨1, by norm_num, by norm_num, fun D g t h R =>
      (D.isIrreducible_meanMatrix.isRNull_iff R 0).2 (isRNull_of_eq_one h.t_pos h.coeff_eq)⟩
  · exact ⟨2, by norm_num, le_rfl, fun D g t h R =>
      (D.isIrreducible_meanMatrix.isRPositive_iff R 0).2
        (isRPositive_of_one_lt (by norm_num) h.t_pos h.coeff_eq)⟩

/-! ### The six climbs -/

/-- The data with climbing block sizes `u` and probabilities `p`, block sizes `b` of the returning
production, and returning probabilities `returnProb θ g`. The means `g` are meant as those of `u`
and `p`, which the definition does not require. -/
def ofClimb (θ : ℝ) (u b : ℕ → ℕ) (hu : ∀ n, 0 < u n) (hb : ∀ n, 0 < b n) (p g : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hg : ∀ n, 0 < g n) (hθ : 0 < θ)
    (h : ∀ n, p n + returnProb θ g n < 1) : Data where
  up := u
  back := b
  pUp := p
  pBack := returnProb θ g
  up_pos := hu
  back_pos := hb
  pUp_pos := hp
  pBack_pos := returnProb_pos hθ hg
  add_lt_one := h

section Climbs

variable {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 2)

theorem hasSeries_of {D : Data} {g : ℕ → ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 2) (hg : ∀ n, 0 < g n)
    (hpb : D.pBack = returnProb θ g) (h0 : g 0 = 1)
    (hs : ∀ n, g (n + 1) = g n * (D.pUp n * D.up n)) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ n, (1 / 16) ^ (n + 1) * (D.back n : ℝ) = t ^ (n + 1)) : D.HasSeries g θ t where
  theta_pos := hθ
  theta_le := hθ2
  t_pos := ht
  climb := D.climbMean_eq h0 hs
  returns n := by
    have := (hg n).ne'
    rw [← hbt, hpb, returnProb]
    field_simp

theorem light_back (n : ℕ) : ((1 : ℝ) / 16) ^ (n + 1) * ((1 : ℕ) : ℝ) = (1 / 16) ^ (n + 1) := by
  simp

theorem heavy_back (n : ℕ) : ((1 : ℝ) / 16) ^ (n + 1) * ((32 ^ (n + 1) : ℕ) : ℝ) = 2 ^ (n + 1) := by
  push_cast
  rw [← mul_pow]
  norm_num

/-- The climb of means `2^{−n}`: `⟨R_{n+1}⟩⟨R_{n+1}⟩` with probability `1/4`. The returning
production of `R_n` has one reference and the probability `returnProb θ g n` at these means `g`.
Here `θ` is in `(0, 2]`. -/
def halfClimb : Data :=
  ofClimb θ (fun _ => 2) (fun _ => 1) (fun _ => two_pos) (fun _ => one_pos) (fun _ => 1 / 4)
    (fun n => (1 / 2) ^ n) (fun _ => by norm_num) (fun _ => by positivity) hθ
    (fun n => by have := returnProb_le hθ hθ2 (fun _ => le_rfl) n; linarith)

theorem hasSeries_halfClimb : (halfClimb hθ hθ2).HasSeries (fun n => (1 / 2) ^ n) θ (1 / 16) :=
  hasSeries_of hθ hθ2 (fun _ => by positivity) rfl (pow_zero _)
    (fun n => by change _ = _ * (1 / 4 * ((2 : ℕ) : ℝ)); rw [pow_succ]; norm_num)
    (by norm_num) light_back

theorem isCell1_halfClimb : (halfClimb hθ hθ2).skeleton.IsCell1 (halfClimb hθ hθ2).law.rows := by
  refine (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).1.2 ?_
  have h := hasSeries_halfClimb hθ hθ2
  rw [Data.globalRate_zero]
  exact max_lt h.localRate_lt_one ((Data.blockGrowthRate_le h.climb (by norm_num)
    fun n => le_rfl).trans_lt (ENNReal.ofReal_lt_one.2 (by norm_num)))

/-- The climb of means `2/((n+1)(n+2))`: `⟨R_{n+1}⟩` with probability `(n+1)/(n+3)`. The returning
production of `R_n` has one reference and the probability `returnProb θ g n` at these means `g`.
Here `θ` is positive. -/
def thinClimb : Data :=
  ofClimb θ (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
    (fun n => ((n : ℝ) + 1) / ((n : ℝ) + 3)) (fun n => 2 * quadShare n) (fun _ => by positivity)
    (fun n => mul_pos two_pos (quadShare_pos n)) hθ (fun n => by
      have hq := quadShare_pos n
      have h1 : returnProb θ (fun n => 2 * quadShare n) n ≤ (1 / 16) ^ (n + 1) := by
        unfold returnProb
        rw [div_le_iff₀ (by positivity)]
        have : (0 : ℝ) < (1 / 16) ^ (n + 1) * quadShare n := by positivity
        nlinarith
      have h2 : ((1 : ℝ) / 16) ^ (n + 1) < 1 / ((n : ℝ) + 3) := by
        rw [one_div_pow]
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 15 by norm_num) (n + 1)
        push_cast at this
        norm_num at this
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h3 : ((n : ℝ) + 1) / ((n : ℝ) + 3) = 1 - 2 * (1 / ((n : ℝ) + 3)) := by
        field_simp
        ring
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      rw [h3]
      linarith)

theorem hasSeries_thinClimb :
    (thinClimb hθ hθ2).HasSeries (fun n => 2 * quadShare n) θ (1 / 16) :=
  hasSeries_of hθ hθ2 (fun n => mul_pos two_pos (quadShare_pos n)) rfl
    (by norm_num [quadShare]) (fun n => by
    change _ = _ * (((n : ℝ) + 1) / ((n : ℝ) + 3) * ((1 : ℕ) : ℝ))
    unfold quadShare
    push_cast
    field_simp
    ring) (by norm_num) light_back

theorem isCell2_thinClimb : (thinClimb hθ hθ2).skeleton.IsCell2 (thinClimb hθ hθ2).law.rows := by
  have h := hasSeries_thinClimb hθ hθ2
  have h1 : (thinClimb hθ hθ2).skeleton.globalRate (thinClimb hθ hθ2).law.rows 0 = 1 :=
    h.globalRate_eq_one (c := 1) one_pos (fun n => by
      unfold quadShare
      rw [mul_one_div]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith) (fun n => by linarith [quadShare_le n])
  refine (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).2.1.2 ⟨h1, ?_⟩
  rw [isGlobalRateAttained_iff_lt_one_and_ne_top, h1, inv_one]
  refine ⟨h.eval_one_lt, ?_⟩
  rw [evalENNReal_apply]
  simp_rw [Data.coeff_tabooRowSumSeries, h.climb, one_pow, mul_one,
    ENNReal.ofReal_mul (zero_le_two (α := ℝ))]
  rw [ENNReal.tsum_mul_left, tsum_ofReal_quadShare, mul_one]
  exact ENNReal.ofReal_ne_top

/-- The climb by critical doubling, of means one: `⟨R_{n+1}⟩⟨R_{n+1}⟩` with probability `1/2`. The
returning production of `R_n` has `b n` references and the probability `returnProb θ g n` at these
means `g`. Here `θ` is in `(0, 2]` and every `b n` is positive. -/
def criticalClimb (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) : Data :=
  ofClimb θ (fun _ => 2) b (fun _ => two_pos) hb (fun _ => 1 / 2) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => one_pos) hθ (fun n => by
      have := returnProb_le hθ hθ2 (fun n => pow_le_one₀ (by norm_num) (by norm_num) :
        ∀ n, ((1 : ℝ) / 2) ^ n ≤ 1) n
      linarith)

theorem hasSeries_criticalClimb {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ n, (1 / 16) ^ (n + 1) * (b n : ℝ) = t ^ (n + 1)) :
    (criticalClimb hθ hθ2 b hb).HasSeries (fun _ => 1) θ t :=
  hasSeries_of hθ hθ2 (fun _ => one_pos) rfl rfl
    (fun n => by change _ = _ * (1 / 2 * ((2 : ℕ) : ℝ)); norm_num) ht hbt

/-- The critical doubling climb dies almost surely: no open block at `{R_0}`. -/
theorem not_hasOpenBlock_criticalClimb {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) :
    ¬ (criticalClimb hθ hθ2 b hb).skeleton.HasOpenBlock (criticalClimb hθ hθ2 b hb).law.rows
      {0} := by
  set D := criticalClimb hθ hθ2 b hb
  refine D.not_hasOpenBlock ?_
  set y := D.killedSurvival
  have hy : ∀ n, y n = y (n + 1) - y (n + 1) ^ 2 / 2 := fun n => by
    have h : y n = 1 / 2 * (1 - (1 - y (n + 1)) ^ 2) := D.killedSurvival_eq n
    rw [h]; ring
  have h01 := D.killedSurvival_mem
  have hstep : ∀ n : ℕ, y 0 + n * (y 0 ^ 2 / 2) ≤ y n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 := (h01 0).1
      have hn : y 0 ≤ y n := le_trans (le_add_of_nonneg_right (by positivity)) ih
      have hle : y n ≤ y (n + 1) := by
        have := hy n
        nlinarith [sq_nonneg (y (n + 1))]
      have hsq : y 0 ^ 2 ≤ y (n + 1) ^ 2 := pow_le_pow_left₀ h0 (hn.trans hle) 2
      have := hy n
      push_cast
      linarith
  by_contra hne
  have hpos : 0 < y 0 := lt_of_le_of_ne (h01 0).1 (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (y 0 ^ 2 / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith [hstep n, (h01 n).2]

theorem isCell3_criticalClimb :
    (criticalClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).skeleton.IsCell3
      (criticalClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).law.rows := by
  have h := hasSeries_criticalClimb hθ hθ2 (b := fun _ => 1) (fun _ => one_pos)
    (by norm_num : (0 : ℝ) < 1 / 16) light_back
  have h1 := h.globalRate_eq_one (c := 1) one_pos (fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_one (by positivity)]
    nlinarith) (fun _ => le_rfl)
  refine (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).2.2.1.2
    ⟨⟨h1, ?_⟩, (Data.isFinishing_iff h).2 (not_hasOpenBlock_criticalClimb hθ hθ2 _)⟩
  rw [isGlobalRateAttained_iff_lt_one_and_ne_top, h1, inv_one, not_and_not_right]
  intro _
  rw [evalENNReal_apply]
  simp_rw [Data.coeff_tabooRowSumSeries, h.climb, one_pow, mul_one, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem isCell7s_criticalClimb :
    (criticalClimb hθ hθ2 (fun n => 32 ^ (n + 1)) fun _ => by positivity).skeleton.IsCell7s
      (criticalClimb hθ hθ2 (fun n => 32 ^ (n + 1)) fun _ => by positivity).law.rows := by
  have h := hasSeries_criticalClimb hθ hθ2 (b := fun n => 32 ^ (n + 1)) (fun _ => by positivity)
    two_pos heavy_back
  exact (isCell7s_iff_not_hasOpenBlock (Data.isIrreducible_meanMatrix _)
    (Data.extinctionVector_pos _) ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩ h.isCell7).2
      (not_hasOpenBlock_criticalClimb hθ hθ2 _)

/-- The means `(n+2)/(2(n+1))` of the surviving line. -/
def lineMean (n : ℕ) : ℝ := ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))

theorem returnProb_lineMean_le (hθ : 0 < θ) (hθ2 : θ ≤ 2) (n : ℕ) :
    returnProb θ lineMean n ≤ 4 * (1 / 16) ^ (n + 1) * (1 / ((n : ℝ) + 2) ^ 2) := by
  have h : returnProb θ lineMean n =
      θ * (2 * (1 / 16) ^ (n + 1) * (1 / ((n : ℝ) + 2) ^ 2)) := by
    unfold returnProb lineMean quadShare
    field_simp
  rw [h]
  have : (0 : ℝ) < 2 * (1 / 16) ^ (n + 1) * (1 / ((n : ℝ) + 2) ^ 2) := by positivity
  nlinarith

/-- The climb by single references that survives: `⟨R_{n+1}⟩` with probability `1 − 1/(n+2)²`. The
returning production of `R_n` has `b n` references and the probability `returnProb θ g n` at the
means `g = lineMean`. Here `θ` is in `(0, 2]` and every `b n` is positive. -/
def lineClimb (b : ℕ → ℕ) (hb : ∀ n, 0 < b n) : Data :=
  ofClimb θ (fun _ => 1) b (fun _ => one_pos) hb (fun n => 1 - 1 / ((n : ℝ) + 2) ^ 2) lineMean
    (fun n => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith) (fun n => by unfold lineMean; positivity) hθ (fun n => by
      have h := returnProb_lineMean_le hθ hθ2 n
      have h1 : ((1 : ℝ) / 16) ^ (n + 1) ≤ 1 / 16 := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
      nlinarith)

theorem hasSeries_lineClimb {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ n, (1 / 16) ^ (n + 1) * (b n : ℝ) = t ^ (n + 1)) :
    (lineClimb hθ hθ2 b hb).HasSeries lineMean θ t :=
  hasSeries_of hθ hθ2 (fun n => by unfold lineMean; positivity) rfl
    (by norm_num [lineMean]) (fun n => by
    change _ = _ * ((1 - 1 / ((n : ℝ) + 2) ^ 2) * ((1 : ℕ) : ℝ))
    unfold lineMean
    push_cast
    field_simp
    ring) ht hbt

/-- The line survives its returns: an open block at `{R_0}`. -/
theorem hasOpenBlock_lineClimb {b : ℕ → ℕ} (hb : ∀ n, 0 < b n) :
    (lineClimb hθ hθ2 b hb).skeleton.HasOpenBlock (lineClimb hθ hθ2 b hb).law.rows {0} := by
  refine Data.hasOpenBlock _ (fun _ => rfl) (y := fun n => ((n : ℝ) + 1) / ((n : ℝ) + 2))
    (r := fun n => 1 / 4 * (1 / 2) ^ n) (fun n => ?_) (fun n => ?_) (fun n => by positivity)
    (fun n => ?_) (fun n => ?_) (by norm_num)
  · rw [div_le_one (by positivity)]; linarith
  · refine le_of_eq ?_
    change _ = (1 - 1 / ((n : ℝ) + 2) ^ 2) * _
    push_cast
    field_simp
    ring
  · have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · change returnProb θ lineMean n + (1 - 1 / ((n : ℝ) + 2) ^ 2) * _ ≤ _
    have h := returnProb_lineMean_le hθ hθ2 n
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) ^ 2 := by positivity
    have h3 : ((1 : ℝ) / 16) ^ (n + 1) ≤ 1 / 16 * (1 / 2) ^ n := by
      rw [pow_succ, mul_comm]; gcongr; norm_num
    have h4 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h5 : (0 : ℝ) < (1 / 16) ^ (n + 1) := by positivity
    rw [show ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) from pow_succ _ _]
    nlinarith [mul_le_mul h3 h1 h2.le (by positivity), mul_pos h2 h4]

theorem isCell4_lineClimb :
    (lineClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).skeleton.IsCell4
      (lineClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).law.rows := by
  have h := hasSeries_lineClimb hθ hθ2 (b := fun _ => 1) (fun _ => one_pos)
    (by norm_num : (0 : ℝ) < 1 / 16) light_back
  have h1 := h.globalRate_eq_one (c := 1) one_pos (fun n => by
    unfold lineMean
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg this this, mul_nonneg (mul_nonneg this this) this]) (fun n => by
    unfold lineMean
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_one (by positivity)]
    linarith)
  exact (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).2.2.2.1.2
    ⟨h1, fun hf => (Data.isFinishing_iff h).1 hf (hasOpenBlock_lineClimb hθ hθ2 _)⟩

theorem isCell7n_lineClimb :
    (lineClimb hθ hθ2 (fun n => 32 ^ (n + 1)) fun _ => by positivity).skeleton.IsCell7n
      (lineClimb hθ hθ2 (fun n => 32 ^ (n + 1)) fun _ => by positivity).law.rows := by
  have h := hasSeries_lineClimb hθ hθ2 (b := fun n => 32 ^ (n + 1)) (fun _ => by positivity)
    two_pos heavy_back
  exact (isCell7n_iff_hasOpenBlock (Data.isIrreducible_meanMatrix _)
    (Data.extinctionVector_pos _) ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩ h.isCell7).2
      (hasOpenBlock_lineClimb hθ hθ2 _)

/-- The climb of means `2^n` that dies: `⟨R_{n+1}⟩^{4^{n+1}}` with probability `4^{−n}/2`. The
returning production of `R_n` has one reference and the probability `returnProb θ g n` at these
means `g`. Here `θ` is in `(0, 2]`. -/
def wideClimb : Data :=
  ofClimb θ (fun n => 4 ^ (n + 1)) (fun _ => 1) (fun _ => by positivity) (fun _ => one_pos)
    (fun n => 1 / 2 * (1 / 4) ^ n) (fun n => 2 ^ n) (fun _ => by positivity)
    (fun _ => by positivity) hθ (fun n => by
      have h1 := returnProb_le hθ hθ2 (g := fun n => 2 ^ n)
        (fun n => pow_le_pow_left₀ (by norm_num) (by norm_num) n) n
      have h2 : ((1 : ℝ) / 4) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)

theorem hasSeries_wideClimb : (wideClimb hθ hθ2).HasSeries (fun n => 2 ^ n) θ (1 / 16) :=
  hasSeries_of hθ hθ2 (fun _ => by positivity) rfl (pow_zero _) (fun n => by
    change _ = _ * (1 / 2 * (1 / 4) ^ n * ((4 ^ (n + 1) : ℕ) : ℝ))
    push_cast
    rw [pow_succ 4 n, show (1 : ℝ) / 2 * (1 / 4) ^ n * (4 ^ n * 4) = 2 * ((1 / 4) ^ n * 4 ^ n) by
      ring, ← mul_pow, pow_succ]
    norm_num) (by norm_num) light_back

theorem isCell5_wideClimb : (wideClimb hθ hθ2).skeleton.IsCell5 (wideClimb hθ hθ2).law.rows := by
  have h := hasSeries_wideClimb hθ hθ2
  refine (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).2.2.2.2.1.2
    ⟨h.one_lt_globalRate one_lt_two fun _ => le_rfl,
      (Data.isFinishing_iff h).2 (Data.not_hasOpenBlock _ ?_)⟩
  set D := wideClimb hθ hθ2
  set y := D.killedSurvival
  have h01 := D.killedSurvival_mem
  have hy : ∀ n, y n = 1 / 2 * (1 / 4) ^ n * (1 - (1 - y (n + 1)) ^ 4 ^ (n + 1)) :=
    D.killedSurvival_eq
  have hp : ∀ n, y n ≤ 1 / 2 * (1 / 4) ^ n := fun n => by
    rw [hy n]
    have : 0 ≤ (1 - y (n + 1)) ^ 4 ^ (n + 1) := pow_nonneg (by linarith [(h01 (n + 1)).2]) _
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hb : ∀ n, y n ≤ 2 * y (n + 1) := fun n => by
    have h1 := one_add_mul_le_pow (a := -y (n + 1)) (by linarith [(h01 (n + 1)).2]) (4 ^ (n + 1))
    push_cast at h1
    have h2 : 1 - (1 - y (n + 1)) ^ 4 ^ (n + 1) ≤ 4 ^ (n + 1) * y (n + 1) := by
      rw [show 1 - y (n + 1) = 1 + -y (n + 1) by ring]
      linarith
    calc y n ≤ 1 / 2 * (1 / 4) ^ n * (4 ^ (n + 1) * y (n + 1)) := by
          rw [hy n]; gcongr
      _ = 2 * ((1 / 4) ^ n * 4 ^ n) * y (n + 1) := by rw [pow_succ]; ring
      _ = 2 * y (n + 1) := by rw [← mul_pow]; norm_num
  have hc : ∀ n : ℕ, y 0 ≤ 2 ^ n * y n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      gcongr
      exact hb n
  have hlim : Tendsto (fun n : ℕ => 1 / 2 * ((1 : ℝ) / 2) ^ n) atTop (𝓝 (1 / 2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at hlim
  refine le_antisymm (ge_of_tendsto' hlim fun n => (hc n).trans ?_) (h01 0).1
  calc (2 : ℝ) ^ n * y n ≤ 2 ^ n * (1 / 2 * (1 / 4) ^ n) := by gcongr; exact hp n
    _ = 1 / 2 * (2 * (1 / 4)) ^ n := by rw [mul_pow]; ring
    _ = _ := by norm_num

/-- The climb by supercritical doubling: `⟨R_{n+1}⟩⟨R_{n+1}⟩` with probability `3/4`. The returning
production of `R_n` has one reference and the probability `returnProb θ g n` at the means
`g n = (3/2)^n`. Here `θ` is in `(0, 2]`. -/
def doublingClimb : Data :=
  ofClimb θ (fun _ => 2) (fun _ => 1) (fun _ => two_pos) (fun _ => one_pos) (fun _ => 3 / 4)
    (fun n => (3 / 2) ^ n) (fun _ => by norm_num) (fun _ => by positivity) hθ (fun n => by
      have := returnProb_le hθ hθ2 (g := fun n => (3 / 2) ^ n)
        (fun n => pow_le_pow_left₀ (by norm_num) (by norm_num) n) n
      linarith)

theorem hasSeries_doublingClimb :
    (doublingClimb hθ hθ2).HasSeries (fun n => (3 / 2) ^ n) θ (1 / 16) :=
  hasSeries_of hθ hθ2 (fun _ => by positivity) rfl (pow_zero _)
    (fun n => by change _ = _ * (3 / 4 * ((2 : ℕ) : ℝ)); rw [pow_succ]; norm_num)
    (by norm_num) light_back

theorem isCell6_doublingClimb :
    (doublingClimb hθ hθ2).skeleton.IsCell6 (doublingClimb hθ hθ2).law.rows := by
  have h := hasSeries_doublingClimb hθ hθ2
  refine (isCell_iff_of_isIrreducible (Data.isIrreducible_meanMatrix _) 0).2.2.2.2.2.1.2
    ⟨h.one_lt_globalRate (by norm_num : (1 : ℝ) < 3 / 2) fun _ => le_rfl, fun hf => ?_,
      h.localRate_lt_one.le⟩
  set D := doublingClimb hθ hθ2
  have hle : D.skeleton.extinctionVector D.law.rows ≤ fun _ => ENNReal.ofReal (1 / 3) := by
    refine extinctionVector_le_of_generatingMap_le fun n => ?_
    rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_three, D.law_rows, D.law_rows, D.law_rows]
    change ENNReal.ofReal (3 / 4) * (Finsupp.single (n + 1) 2).prod
        (fun _ k => ENNReal.ofReal (1 / 3) ^ k) +
      ENNReal.ofReal (D.pBack n) * (Finsupp.single 0 1).prod
        (fun _ k => ENNReal.ofReal (1 / 3) ^ k) +
      ENNReal.ofReal (1 - 3 / 4 - D.pBack n) * (0 : ℕ →₀ ℕ).prod
        (fun _ k => ENNReal.ofReal (1 / 3) ^ k) ≤ _
    have h1 := D.pBack_pos n
    have h2 : 3 / 4 + D.pBack n < 1 := D.add_lt_one n
    rw [Finsupp.prod_single_index (h := fun _ k => ENNReal.ofReal (1 / 3) ^ k) (pow_zero _),
      Finsupp.prod_single_index (h := fun _ k => ENNReal.ofReal (1 / 3) ^ k) (pow_zero _),
      Finsupp.prod_zero_index, pow_one, mul_one, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul h1.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h0 := hle 0
  rw [congrFun hf 0] at h0
  exact absurd h0 (not_le.2 (ENNReal.ofReal_lt_one.2 (by norm_num)))

end Climbs

/-! ### The twenty-four pairs -/

/-- **With at most two references per production**: each of the cells 1, 2, 3, 4 and 6 holds each
of Vere-Jones' classes, at a strictly positive law with an irreducible mean matrix on a productive
skeleton with finitely many productions at every rule. -/
theorem exists_law_of_cell_of_class_refsBoundedBy_two :
    ∀ C ∈ ([fun G Q => G.IsCell1 Q, fun G Q => G.IsCell2 Q, fun G Q => G.IsCell3 Q,
        fun G Q => G.IsCell4 Q, fun G Q => G.IsCell6 Q] :
        List (∀ G : CountableSkeleton.{0, 0} ℕ, (∀ R, G.Production R → ℝ≥0∞) → Prop)),
    ∀ K ∈ ([NonnegKernel.IsRTransient, NonnegKernel.IsRNull, NonnegKernel.IsRPositive] :
        List (NonnegKernel ℕ → ℕ → Prop)),
      ∃ (G : CountableSkeleton.{0, 0} ℕ) (Q : G.ProperLaw), G.HasFiniteProductions ∧
        G.RefsBoundedBy 2 ∧ G.Productive ∧ IsPositiveLaw Q ∧
        (G.meanMatrix Q.rows).IsIrreducible ∧ C G Q.rows ∧ ∀ R, K (G.meanMatrix Q.rows) R := by
  intro C hC K hK
  obtain ⟨θ, hθ, hθ2, hcl⟩ := exists_theta_of_class K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, (halfClimb hθ hθ2).hasFiniteProductions,
      Data.refsBoundedBy _ (fun _ => le_rfl) (fun _ => one_le_two), Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell1_halfClimb hθ hθ2,
      hcl _ _ _ (hasSeries_halfClimb hθ hθ2)⟩
  · exact ⟨_, _, (thinClimb hθ hθ2).hasFiniteProductions,
      Data.refsBoundedBy _ (fun _ => one_le_two) (fun _ => one_le_two), Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell2_thinClimb hθ hθ2,
      hcl _ _ _ (hasSeries_thinClimb hθ hθ2)⟩
  · exact ⟨_, _, (criticalClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).hasFiniteProductions,
      Data.refsBoundedBy _ (fun _ => le_rfl) (fun _ => one_le_two), Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell3_criticalClimb hθ hθ2,
      hcl _ _ _ (hasSeries_criticalClimb hθ hθ2 _ (by norm_num) light_back)⟩
  · exact ⟨_, _, (lineClimb hθ hθ2 (fun _ => 1) fun _ => one_pos).hasFiniteProductions,
      Data.refsBoundedBy _ (fun _ => one_le_two) (fun _ => one_le_two), Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell4_lineClimb hθ hθ2,
      hcl _ _ _ (hasSeries_lineClimb hθ hθ2 _ (by norm_num) light_back)⟩
  · exact ⟨_, _, (doublingClimb hθ hθ2).hasFiniteProductions,
      Data.refsBoundedBy _ (fun _ => le_rfl) (fun _ => one_le_two), Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell6_doublingClimb hθ hθ2,
      hcl _ _ _ (hasSeries_doublingClimb hθ hθ2)⟩

/-- **Every phase cell holds every Vere-Jones class**: for each of the eight cells and each of the
three classes there is a strictly positive law with an irreducible mean matrix on a productive
skeleton with finitely many productions at every rule, in that cell and of that class at every
rule. -/
theorem exists_law_of_cell_of_class :
    ∀ C ∈ ([fun G Q => G.IsCell1 Q, fun G Q => G.IsCell2 Q, fun G Q => G.IsCell3 Q,
        fun G Q => G.IsCell4 Q, fun G Q => G.IsCell5 Q, fun G Q => G.IsCell6 Q,
        fun G Q => G.IsCell7s Q, fun G Q => G.IsCell7n Q] :
        List (∀ G : CountableSkeleton.{0, 0} ℕ, (∀ R, G.Production R → ℝ≥0∞) → Prop)),
    ∀ K ∈ ([NonnegKernel.IsRTransient, NonnegKernel.IsRNull, NonnegKernel.IsRPositive] :
        List (NonnegKernel ℕ → ℕ → Prop)),
      ∃ (G : CountableSkeleton.{0, 0} ℕ) (Q : G.ProperLaw), G.HasFiniteProductions ∧
        G.Productive ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧ C G Q.rows ∧
        ∀ R, K (G.meanMatrix Q.rows) R := by
  intro C hC K hK
  by_cases h2 : C ∈ ([fun G Q => G.IsCell1 Q, fun G Q => G.IsCell2 Q, fun G Q => G.IsCell3 Q,
        fun G Q => G.IsCell4 Q, fun G Q => G.IsCell6 Q] :
        List (∀ G : CountableSkeleton.{0, 0} ℕ, (∀ R, G.Production R → ℝ≥0∞) → Prop))
  · obtain ⟨G, Q, h1, -, h⟩ := exists_law_of_cell_of_class_refsBoundedBy_two C h2 K hK
    exact ⟨G, Q, h1, h⟩
  obtain ⟨θ, hθ, hθ2, hcl⟩ := exists_theta_of_class K hK
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hC h2
  obtain ⟨n1, n2, n3, n4, n6⟩ := h2
  rcases hC with h | h | h | h | rfl | h | rfl | rfl
  · exact absurd h n1
  · exact absurd h n2
  · exact absurd h n3
  · exact absurd h n4
  · exact ⟨_, _, (wideClimb hθ hθ2).hasFiniteProductions, Data.productive _,
      Data.isPositiveLaw_law _, Data.isIrreducible_meanMatrix _, isCell5_wideClimb hθ hθ2,
      hcl _ _ _ (hasSeries_wideClimb hθ hθ2)⟩
  · exact absurd h n6
  · exact ⟨_, _, Data.hasFiniteProductions _, Data.productive _, Data.isPositiveLaw_law _,
      Data.isIrreducible_meanMatrix _, isCell7s_criticalClimb hθ hθ2,
      hcl _ _ _ (hasSeries_criticalClimb hθ hθ2 _ two_pos heavy_back)⟩
  · exact ⟨_, _, Data.hasFiniteProductions _, Data.productive _, Data.isPositiveLaw_law _,
      Data.isIrreducible_meanMatrix _, isCell7n_lineClimb hθ hθ2,
      hcl _ _ _ (hasSeries_lineClimb hθ hθ2 _ two_pos heavy_back)⟩

end ReturnClimbFamily

end CountableSkeleton

end PricedGrammars
