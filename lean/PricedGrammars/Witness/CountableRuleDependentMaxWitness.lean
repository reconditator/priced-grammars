/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.Finishing

/-!
# A witness: the larger of the local rate and the block growth rate depends on the rule

Rules `o`, `a`, `s` and `d j` (`j : ℕ`), with productions `o → ε | ⟨a⟩ | ⟨s⟩`, `a → ε | ⟨o⟩`,
`s → ⟨d_k⟩^{2^k}` (`k ≥ 0`, countably many productions) and `d_j → ε | ⟨o⟩`, under the strictly
positive law `Q(· | o) = 1/3`, `Q(· | a) = 1/2`, `Q(⟨d_k⟩^{2^k} | s) = 2^{-(k+1)}`,
`Q(⟨o⟩ | d_j) = 2^{-(j+1)}`. The skeleton is productive and the mean matrix is irreducible, with
`M(o, a) = M(o, s) = 1/3`, `M(a, o) = 1/2`, `M(s, d_k) = 1/2` (every entry finite, the row at `s`
of infinite sum) and `M(d_j, o) = 2^{-(j+1)}`. The local rate is at most `1` at every rule. Paths
from `o` that avoid `o` die after two steps, so the block growth rate at `o` is `0`; paths from `a`
that avoid `a` run around the cycle `o → s → d_k → o` and cross the infinite row at `s` at every
third depth, so the block growth rate at `a` is `∞`. Hence the larger of the local rate and the
block growth rate is at most `1` at `o` and `∞` at `a`: the irreducible form
`CountableSkeleton.globalRate_eq_max_of_isIrreducible` needs its hypothesis of finite generation
means.

## Main definitions

* `CountableSkeleton.RuleDependentMaxWitness.Rule`,
  `CountableSkeleton.RuleDependentMaxWitness.skeleton`,
  `CountableSkeleton.RuleDependentMaxWitness.law` — the rules, the skeleton and the law.

## Main results

* `CountableSkeleton.RuleDependentMaxWitness.productive_skeleton`,
  `CountableSkeleton.RuleDependentMaxWitness.isPositiveLaw_law`,
  `CountableSkeleton.RuleDependentMaxWitness.isIrreducible_meanMatrix` — the frame.
* `CountableSkeleton.RuleDependentMaxWitness.localRate_law_le` — the local rate is at most `1`.
* `CountableSkeleton.RuleDependentMaxWitness.blockGrowthRate_law_o`,
  `CountableSkeleton.RuleDependentMaxWitness.blockGrowthRate_law_a` — `0` at `o`, `∞` at `a`.
* `CountableSkeleton.RuleDependentMaxWitness.max_ne_max` — the larger of the two rates is at most
  `1` at `o` and `∞` at `a`.

## Modeling decisions

* The rows are written as the law's own rows; nothing is priced here (a read law).

## Scope

* Only the stated values and bounds are proved.

## Tags

witness, countable skeleton, local rate, block growth rate, irreducible, infinite row
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries Filter NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

namespace RuleDependentMaxWitness

/-- The rules: `o`, `a`, `s` and the countably many `d j`. -/
inductive Rule
  | o
  | a
  | s
  | d (j : ℕ)
  deriving DecidableEq

open Rule

/-- The productions: three at `o` (`ε`, `⟨a⟩`, `⟨s⟩`), two at `a` (`false` is `ε`, `true` is
`⟨o⟩`), one per `k : ℕ` at `s` (the production `⟨d_k⟩^{2^k}`), two at `d j` (`false` is `ε`, `true`
is `⟨o⟩`). -/
def Prod : Rule → Type
  | o => Fin 3
  | a => Bool
  | s => ℕ
  | d _ => Bool

/-- Each rule has countably many productions. -/
instance (R : Rule) : Countable (Prod R) := by cases R <;> (unfold Prod; infer_instance)

/-- Each rule has a production. -/
instance (R : Rule) : Nonempty (Prod R) := by cases R <;> (unfold Prod; infer_instance)

/-- The reference multisets. -/
def mult : ∀ R, Prod R → Rule →₀ ℕ
  | o, (i : Fin 3) => ![0, Finsupp.single a 1, Finsupp.single s 1] i
  | a, (b : Bool) => if b then Finsupp.single o 1 else 0
  | s, (k : ℕ) => Finsupp.single (d k) (2 ^ k)
  | d _, (b : Bool) => if b then Finsupp.single o 1 else 0

/-- **The skeleton** `o → ε | ⟨a⟩ | ⟨s⟩`, `a → ε | ⟨o⟩`, `s → ⟨d_k⟩^{2^k}`, `d_j → ε | ⟨o⟩`. -/
def skeleton : CountableSkeleton Rule where
  Production := Prod
  countable := inferInstance
  nonempty := inferInstance
  mult := mult

/-- The rows of the law. -/
def rows : ∀ R, Prod R → ℝ≥0∞
  | o, _ => 3⁻¹
  | a, _ => 2⁻¹
  | s, (k : ℕ) => 2⁻¹ ^ (k + 1)
  | d j, (b : Bool) => if b then 2⁻¹ ^ (j + 1) else 1 - 2⁻¹ ^ (j + 1)

theorem half_pow_lt_one (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (j + 1) < 1 :=
  pow_lt_one₀ zero_le (by norm_num) (Nat.succ_ne_zero j)

theorem tsum_rows (R : Rule) : ∑' p, rows R p = 1 := by
  cases R with
  | o =>
    change ∑' _ : Fin 3, (3⁻¹ : ℝ≥0∞) = 1
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  | a =>
    change ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.inv_two_add_inv_two]
  | s => exact ENNReal.tsum_inv_two_pow_add_one
  | d j =>
    change ∑' b : Bool, (if b then (2⁻¹ : ℝ≥0∞) ^ (j + 1) else 1 - 2⁻¹ ^ (j + 1)) = 1
    rw [tsum_fintype, Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true,
      add_tsub_cancel_of_le (half_pow_lt_one j).le]

/-- **The law**: `1/3` on each production of `o`, `1/2` on each production of `a`,
`2^{-(k+1)}` on `⟨d_k⟩^{2^k}`, `2^{-(j+1)}` on `d_j → ⟨o⟩`. -/
def law : skeleton.ProperLaw :=
  ⟨fun R => ⟨rows R, ENNReal.summable.hasSum_iff.mpr (tsum_rows R)⟩⟩

/-- The law is strictly positive. -/
theorem isPositiveLaw_law : IsPositiveLaw law := fun R p => by
  change 0 < rows R p
  cases R with
  | o => simp [rows]
  | a => simp [rows]
  | s => exact ENNReal.pow_pos (by simp) _
  | d j =>
    cases (p : Bool)
    · exact tsub_pos_of_lt (half_pow_lt_one j)
    · exact ENNReal.pow_pos (by simp) _

/-- The skeleton is productive. -/
theorem productive_skeleton : skeleton.Productive := by
  have hd : ∀ j, skeleton.IsProductive (d j) := fun j =>
    .step (show Prod (d j) from false) fun S h => (h (by simp [skeleton, mult])).elim
  have ho : skeleton.IsProductive o :=
    .step (show Prod o from (0 : Fin 3)) fun S h => (h (by simp [skeleton, mult])).elim
  have ha : skeleton.IsProductive a :=
    .step (show Prod a from false) fun S h => (h (by simp [skeleton, mult])).elim
  have hs : skeleton.IsProductive s := .step (show Prod s from (0 : ℕ)) fun S h => by
    have : S = d 0 := by
      by_contra hS
      exact h (by simp [skeleton, mult, Ne.symm hS])
    exact this ▸ hd 0
  intro R
  cases R with
  | o => exact ho
  | a => exact ha
  | s => exact hs
  | d j => exact hd j

theorem smul_apply_o (w : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • w) o = 3⁻¹ * w a + 3⁻¹ * w s := by
  rw [meanMatrix_smul_apply]
  change ∑' i : Fin 3, (3⁻¹ : ℝ≥0∞) * ∑ S ∈ (mult o i).support, ((mult o i S : ℕ) : ℝ≥0∞) * w S = _
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [mult]

theorem smul_apply_a (w : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • w) a = 2⁻¹ * w o := by
  rw [meanMatrix_smul_apply]
  change ∑' b : Bool, (2⁻¹ : ℝ≥0∞) * ∑ S ∈ (mult a b).support, ((mult a b S : ℕ) : ℝ≥0∞) * w S = _
  rw [tsum_fintype, Fintype.sum_bool]
  simp [mult]

theorem smul_apply_s (w : Rule → ℝ≥0∞) :
    (skeleton.meanMatrix law.rows • w) s = ∑' k, 2⁻¹ * w (d k) := by
  rw [meanMatrix_smul_apply]
  change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) *
    ∑ S ∈ (mult s k).support, ((mult s k S : ℕ) : ℝ≥0∞) * w S = _
  refine tsum_congr fun k => ?_
  simp only [mult, Finsupp.support_single _ (pow_ne_zero k two_ne_zero),
    Finset.sum_singleton, Finsupp.single_eq_same, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ, ← mul_assoc, mul_right_comm _ _ ((2 : ℝ≥0∞) ^ k), ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

theorem smul_apply_d (w : Rule → ℝ≥0∞) (j : ℕ) :
    (skeleton.meanMatrix law.rows • w) (d j) = 2⁻¹ ^ (j + 1) * w o := by
  rw [meanMatrix_smul_apply]
  change ∑' b : Bool, rows (d j) b *
    ∑ S ∈ (mult (d j) b).support, ((mult (d j) b S : ℕ) : ℝ≥0∞) * w S = _
  rw [tsum_fintype, Fintype.sum_bool]
  simp [mult, rows]

theorem meanMatrix_apply_ne_zero {R S : Rule}
    (h : (skeleton.meanMatrix law.rows • fun T : Rule => if T = S then (1 : ℝ≥0∞) else 0) R ≠ 0) :
    skeleton.meanMatrix law.rows R S ≠ 0 := by
  rwa [NonnegKernel.smul_apply, tsum_eq_single S fun T hT => by rw [if_neg hT, mul_zero],
    if_pos rfl, mul_one] at h

/-- **The mean matrix is irreducible.** -/
theorem isIrreducible_meanMatrix : (skeleton.meanMatrix law.rows).IsIrreducible := by
  have r : ∀ R S, skeleton.meanMatrix law.rows R S ≠ 0 →
      Relation.TransGen (fun x y => skeleton.meanMatrix law.rows x y ≠ 0) R S :=
    fun _ _ h => Relation.TransGen.single h
  have hoa : skeleton.meanMatrix law.rows o a ≠ 0 :=
    meanMatrix_apply_ne_zero (by rw [smul_apply_o]; simp)
  have hos : skeleton.meanMatrix law.rows o s ≠ 0 :=
    meanMatrix_apply_ne_zero (by rw [smul_apply_o]; simp)
  have hao : skeleton.meanMatrix law.rows a o ≠ 0 :=
    meanMatrix_apply_ne_zero (by rw [smul_apply_a]; simp)
  have hsd : ∀ j, skeleton.meanMatrix law.rows s (d j) ≠ 0 := fun j =>
    meanMatrix_apply_ne_zero (by
      rw [smul_apply_s]
      refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum j))
      simp)
  have hdo : ∀ j, skeleton.meanMatrix law.rows (d j) o ≠ 0 := fun j =>
    meanMatrix_apply_ne_zero (by rw [smul_apply_d]; simp)
  have hto : ∀ R, Relation.TransGen (fun x y => skeleton.meanMatrix law.rows x y ≠ 0) R o :=
    fun R => by
      cases R with
      | o => exact (r _ _ hoa).tail hao
      | a => exact r _ _ hao
      | s => exact (r _ _ (hsd 0)).tail (hdo 0)
      | d j => exact r _ _ (hdo j)
  have hfrom : ∀ S, Relation.TransGen (fun x y => skeleton.meanMatrix law.rows x y ≠ 0) o S :=
    fun S => by
      cases S with
      | o => exact (r _ _ hoa).tail hao
      | a => exact r _ _ hoa
      | s => exact r _ _ hos
      | d j => exact (r _ _ hos).tail (hsd j)
  exact fun R S => (hto R).trans (hfrom S)

/-- **The local rate is at most `1` at every rule.** -/
theorem localRate_law_le (R : Rule) : skeleton.localRate law.rows R ≤ 1 := by
  rw [localRate_eq]
  let x : Rule → ℝ≥0∞ := fun T => match T with
    | d j => 2⁻¹ ^ (j + 1)
    | _ => 1
  have hx0 : x R ≠ 0 := by cases R <;> simp [x]
  have hxt : x R ≠ ⊤ := by
    cases R <;> simp [x, ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)]
  refine convergenceNorm_le_of_smul_le (fun T => ?_) hx0 hxt
  simp only [Pi.smul_apply, smul_eq_mul, one_mul]
  cases T with
  | o =>
    rw [smul_apply_o]
    simp only [x, mul_one]
    rw [← two_mul]
    calc 2 * (3 : ℝ≥0∞)⁻¹ ≤ 3 * 3⁻¹ := by gcongr; norm_num
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  | a =>
    rw [smul_apply_a]
    simp only [x, mul_one]
    norm_num
  | s =>
    rw [smul_apply_s]
    simp only [x]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_inv_two_pow_add_one, mul_one]
    norm_num
  | d j =>
    rw [smul_apply_d]
    simp [x]

theorem taboo_o_smul_apply_o (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) o = 3⁻¹ * w a + 3⁻¹ * w s := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_o, Set.indicator_of_mem (by simp),
    Set.indicator_of_mem (by simp)]

theorem taboo_o_smul_apply_a (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) a = 0 := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_a, Set.indicator_of_notMem (by simp),
    mul_zero]

theorem taboo_o_smul_apply_s (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) s = ∑' k, 2⁻¹ * w (d k) := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_s]
  exact tsum_congr fun k => by rw [Set.indicator_of_mem (by simp)]

theorem taboo_o_smul_apply_d (w : Rule → ℝ≥0∞) (j : ℕ) :
    (taboo (skeleton.meanMatrix law.rows) {o} • w) (d j) = 0 := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_d, Set.indicator_of_notMem (by simp),
    mul_zero]

theorem taboo_o_pow_three_smul_apply_o (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {o} ^ 3 • w) o = 0 := by
  rw [(pow_succ_smul _ 2 w).2, (pow_succ_smul _ 1 w).2, pow_one, taboo_o_smul_apply_o,
    taboo_o_smul_apply_a, taboo_o_smul_apply_s]
  simp [taboo_o_smul_apply_d]

/-- **The block growth rate at `o` is `0`.** -/
theorem blockGrowthRate_law_o : skeleton.blockGrowthRate law.rows o = 0 := by
  rw [blockGrowthRate_eq, coeffGrowthRate]
  refine (limsup_congr ((eventually_ge_atTop 3).mono fun n hn => ?_)).trans (limsup_const 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [coeff_tabooRowSumSeries, pow_add, mul_smul, taboo_o_pow_three_smul_apply_o]
  exact ENNReal.zero_rpow_of_pos (by positivity)

theorem taboo_a_smul_apply_a (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {a} • w) a = 2⁻¹ * w o := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_a, Set.indicator_of_mem (by simp)]

theorem taboo_a_smul_apply_o (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {a} • w) o = 3⁻¹ * w s := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_o, Set.indicator_of_notMem (by simp),
    Set.indicator_of_mem (by simp), mul_zero, zero_add]

theorem taboo_a_smul_apply_s (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {a} • w) s = ∑' k, 2⁻¹ * w (d k) := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_s]
  exact tsum_congr fun k => by rw [Set.indicator_of_mem (by simp)]

theorem taboo_a_smul_apply_d (w : Rule → ℝ≥0∞) (j : ℕ) :
    (taboo (skeleton.meanMatrix law.rows) {a} • w) (d j) = 2⁻¹ ^ (j + 1) * w o := by
  rw [taboo_smul_eq_smul_indicator_compl, smul_apply_d, Set.indicator_of_mem (by simp)]

theorem taboo_a_pow_three_smul_apply_s (w : Rule → ℝ≥0∞) :
    (taboo (skeleton.meanMatrix law.rows) {a} ^ 3 • w) s = 6⁻¹ * w s := by
  rw [(pow_succ_smul _ 2 w).2, (pow_succ_smul _ 1 w).2, pow_one, taboo_a_smul_apply_s]
  simp_rw [taboo_a_smul_apply_d, taboo_a_smul_apply_o]
  have h : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ ^ (k + 1) * (3⁻¹ * w s)) =
      2⁻¹ ^ (k + 1) * (2⁻¹ * 3⁻¹ * w s) := fun k => by ring
  rw [tsum_congr h, ENNReal.tsum_mul_right,
    ENNReal.tsum_inv_two_pow_add_one, one_mul, ← ENNReal.mul_inv
    (by norm_num) (by norm_num)]
  norm_num

theorem taboo_a_pow_smul_one_apply_s (k : ℕ) :
    (taboo (skeleton.meanMatrix law.rows) {a} ^ (3 * k + 1) • fun _ => (1 : ℝ≥0∞)) s = ⊤ := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, taboo_a_smul_apply_s, mul_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  | succ k ih =>
    rw [show 3 * (k + 1) + 1 = 3 + (3 * k + 1) by ring, pow_add, mul_smul,
      taboo_a_pow_three_smul_apply_s, ih, ENNReal.mul_top (by norm_num)]

theorem coeff_tabooRowSumSeries_a (k : ℕ) :
    coeff (3 * k + 3) (tabooRowSumSeries (skeleton.meanMatrix law.rows) a) = ⊤ := by
  rw [coeff_tabooRowSumSeries, show 3 * k + 3 = (3 * k + 1) + 1 + 1 by ring,
    (pow_succ_smul _ _ _).2, taboo_a_smul_apply_a, (pow_succ_smul _ _ _).2, taboo_a_smul_apply_o,
    taboo_a_pow_smul_one_apply_s, ENNReal.mul_top (by norm_num), ENNReal.mul_top (by norm_num)]

/-- **The block growth rate at `a` is `∞`.** -/
theorem blockGrowthRate_law_a : skeleton.blockGrowthRate law.rows a = ⊤ := by
  rw [blockGrowthRate_eq]
  refine top_le_iff.1 (le_limsup_of_frequently_le ?_ (by isBoundedDefault))
  refine frequently_atTop.2 fun N => ⟨3 * N + 3, by omega, ?_⟩
  rw [coeff_tabooRowSumSeries_a]
  exact (ENNReal.top_rpow_of_pos (by positivity)).ge

/-- **The larger of the local rate and the block growth rate depends on the rule**: on a
productive skeleton under a strictly positive law with an irreducible mean matrix, it is at most
`1` at `o` and `∞` at `a`. -/
theorem max_ne_max :
    skeleton.Productive ∧ IsPositiveLaw law ∧ (skeleton.meanMatrix law.rows).IsIrreducible ∧
      max (skeleton.localRate law.rows o) (skeleton.blockGrowthRate law.rows o) ≤ 1 ∧
      max (skeleton.localRate law.rows a) (skeleton.blockGrowthRate law.rows a) = ⊤ := by
  refine ⟨productive_skeleton, isPositiveLaw_law, isIrreducible_meanMatrix, ?_, ?_⟩
  · rw [blockGrowthRate_law_o]
    exact max_le (localRate_law_le o) zero_le
  · rw [blockGrowthRate_law_a]
    exact max_eq_right le_top

end RuleDependentMaxWitness

end CountableSkeleton

end PricedGrammars
