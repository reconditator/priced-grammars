/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterLevelRows
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FiniteSupportSubharmonic
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.EveryRuleCanFinish
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.OneCounterFirstOrderFinishing
import PricedGrammars.Countable.OneCounterStripKernel
import PricedGrammars.Countable.SuperharmonicFinishing

/-!
# Witness: two one-counter laws with the same first-order rows and different fates

One pattern, one rule per level, boundary `n_∂ = 1`: the interior is
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩ | a` and the boundary rule is `R_0 → ⟨R_1⟩ | a`. The interior
row at the level `n` is `(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)` and the boundary row `(1/4, 3/4)`.
At `e = 0` the law finishes; at `e_n = 4/(n + 8)²` it does not, and some local rate exceeds one.
Both laws are strictly positive on the same productive skeleton, and in both the interior rows are
`q + o(1/n)` with `q = (1/4, 1/2, 1/4)`, whose mean `𝔷/4 + 1/𝔷` has its critical point at `𝔷 = 2`
with value one.

## Main definitions

* `OneCounterPattern.OneCounterSecondOrderWitness.pattern`,
  `OneCounterPattern.OneCounterSecondOrderWitness.law` — the pattern and the family of laws.
* `OneCounterPattern.OneCounterSecondOrderWitness.bump` — the numbers `4/(n + 8)²`.

## Main results

* `OneCounterPattern.OneCounterSecondOrderWitness.secondOrder_witness` — the two laws.

## Modeling decisions

* At `e = 0` the function `2^n (n + 1)` is a fixed point of the mean matrix.
* At `e_n = 4/(n + 8)²` a quartic times `2^n` on the levels below `200` is increased by the mean
  matrix.

## Scope

* Two laws only; the local rate of the second is not computed.

## Tags

one-counter pattern, finishing, critical, second-order correction, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterSecondOrderWitness

open CountableSkeleton

/-- The references of the interior productions, by shift. -/
def interiorRefsOf : Fin 3 → (ℤ × Unit) →₀ ℕ :=
  ![Finsupp.single (1, ()) 1, Finsupp.single (-1, ()) 2, 0]

/-- The references of the boundary productions. -/
def boundaryRefsOf : Fin 2 → (ℕ × Unit) →₀ ℕ := ![Finsupp.single (1, ()) 1, 0]

/-- **The pattern** `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩ | a`, `R_0 → ⟨R_1⟩ | a`. -/
abbrev pattern : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Fin 2
  InteriorProduction _ := Fin 3
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ p := boundaryRefsOf p
  interiorMult _ p := interiorRefsOf p
  neg_nBd_le_shift _ p y hy := by
    fin_cases p
    · have : y = (1, ()) := by
        by_contra h
        exact hy (Finsupp.single_eq_of_ne h)
      simp [this]
    · have : y = (-1, ()) := by
        by_contra h
        exact hy (Finsupp.single_eq_of_ne h)
      simp [this]
    · exact absurd rfl hy

/-- The interior row with the parameter `e`. -/
def interiorRowOf (e : ℝ) : Fin 3 → ℝ := ![1 / 4 + e / 2, 1 / 2 + e, 1 / 4 - 3 * e / 2]

/-- The boundary row. -/
def boundaryRowOf : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- The interior row is positive for `0 ≤ e < 1/6`. -/
theorem interiorRowOf_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 6) (p : Fin 3) :
    0 < interiorRowOf e p := by
  fin_cases p <;> simp [interiorRowOf] <;> linarith

/-- The boundary row is positive. -/
theorem boundaryRowOf_pos (p : Fin 2) : 0 < boundaryRowOf p := by
  fin_cases p <;> simp [boundaryRowOf]

/-- The rows of the laws. -/
def lawRows (e : ℕ → ℝ) : ∀ R, (oneCounter pattern).Production R → ℝ≥0∞ :=
  fun R s => Sum.elim (fun b : Fin 2 => ENNReal.ofReal (boundaryRowOf b))
    (fun p : Fin 3 => ENNReal.ofReal (interiorRowOf (e R.1) p)) s.1

variable {e : ℕ → ℝ} (h0 : ∀ n, 0 ≤ e n) (h1 : ∀ n, e n < 1 / 6)

include h0 h1 in
/-- Every row of the law sums to one. Here the interior rows are
`(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)` with `0 ≤ e_n < 1/6` at every `n`. -/
theorem tsum_lawRows (R : ℕ × Unit) : ∑' s, lawRows e R s = 1 := by
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases hn : n < 1
  · rw [← (pattern.boundaryEquiv hn ()).tsum_eq, tsum_fintype]
    change ∑ b : Fin 2, ENNReal.ofReal (boundaryRowOf b) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => (boundaryRowOf_pos b).le, Fin.sum_univ_two]
    norm_num [boundaryRowOf]
  · rw [← (pattern.interiorEquiv (not_lt.1 hn) ()).tsum_eq, tsum_fintype]
    change ∑ p : Fin 3, ENNReal.ofReal (interiorRowOf (e n) p) = 1
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (interiorRowOf_pos (h0 n) (h1 n) p).le,
      Fin.sum_univ_three, ← ENNReal.ofReal_one]
    congr 1
    simp only [interiorRowOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- **The law** with interior rows `(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)`. Here `0 ≤ e_n < 1/6` at
every `n`. -/
def law (e : ℕ → ℝ) (h0 : ∀ n, 0 ≤ e n) (h1 : ∀ n, e n < 1 / 6) :
    (oneCounter pattern).ProperLaw where
  productionLaw R := ⟨lawRows e R, ENNReal.summable.hasSum_iff.mpr (tsum_lawRows h0 h1 R)⟩

/-- The laws with interior rows `(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)`, `0 ≤ e_n < 1/6` at every
`n`, are strictly positive. -/
theorem isPositiveLaw_law : IsPositiveLaw (law e h0 h1) := by
  rintro R ⟨s, hs⟩
  change 0 < lawRows e R ⟨s, hs⟩
  rcases s with b | p
  · exact ENNReal.ofReal_pos.2 (boundaryRowOf_pos b)
  · exact ENNReal.ofReal_pos.2 (interiorRowOf_pos (h0 _) (h1 _) p)

/-- The pattern `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩ | a`, `R_0 → ⟨R_1⟩ | a` is productive. -/
theorem productive_pattern : (oneCounter pattern).Productive := by
  have hp := isPositiveLaw_law (e := fun _ => 0) (fun _ => le_rfl) fun _ => by norm_num
  refine productive_of_forall_extinctionVector_ne_zero
    (Q := (law (fun _ => 0) (fun _ => le_rfl) fun _ => by norm_num).rows) fun R => ?_
  have key : ∃ p : (oneCounter pattern).Production R, (oneCounter pattern).mult R p = 0 := by
    obtain ⟨n, ⟨⟩⟩ := R
    by_cases hn : n < 1
    · exact ⟨pattern.boundaryEquiv hn () (1 : Fin 2), rfl⟩
    · refine ⟨pattern.interiorEquiv (not_lt.1 hn) () (2 : Fin 3), ?_⟩
      ext S
      rfl
  obtain ⟨p, hp0⟩ := key
  rw [← generatingMap_extinctionVector, generatingMap_apply]
  refine ((hp R p).trans_le ((le_of_eq ?_).trans (ENNReal.le_tsum p))).ne'
  rw [hp0, Finsupp.prod_zero_index, mul_one]
  rfl

/-- The level probabilities of the law are its interior row. Here the interior rows are
`(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)` with `0 ≤ e_n < 1/6` at every `n`, and `n ≥ 1`. -/
theorem levelProb_law {n : ℕ} (hn : 1 ≤ n) (p : Fin 3) :
    pattern.levelProb (law e h0 h1) n () p = interiorRowOf (e n) p := by
  have h := rows_interiorProd_eq (O := pattern) (Q := law e h0 h1) hn () p
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (levelProb_nonneg _ _ _)] at h2
  rw [← h2]
  exact ENNReal.toReal_ofReal (interiorRowOf_pos (h0 n) (h1 n) p).le

/-- **The mean matrix at an interior rule**: `(1/4 + e_n/2) g(n+1) + (1 + 2e_n) g(n−1)`. Here the
interior rows are `(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)` with `0 ≤ e_n < 1/6` at every `n`,
`n ≥ 1` and `g` is nonnegative. -/
theorem meanMatrix_smul_law {g : ℤ → ℝ} (hg : ∀ a, 0 ≤ g a) {n : ℕ} (hn : 1 ≤ n) :
    ((oneCounter pattern).meanMatrix (law e h0 h1).rows • fun R : ℕ × Unit =>
      ENNReal.ofReal (g R.1)) (n, ()) =
      ENNReal.ofReal ((1 / 4 + e n / 2) * g (n + 1) + (1 + 2 * e n) * g (n - 1)) := by
  rw [meanMatrix_smul_ofReal (O := pattern) (g := fun a => g a.1) (fun a => hg _) hn]
  congr 1
  simp only [levelProb_law h0 h1 hn]
  change ∑ p : Fin 3, interiorRowOf (e n) p * ∑ y ∈ (interiorRefsOf p).support,
    (interiorRefsOf p y : ℝ) * g (n + y.1) = _
  rw [Fin.sum_univ_three]
  simp only [interiorRowOf, interiorRefsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero]
  rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ two_ne_zero,
    Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]
  push_cast
  rw [← sub_eq_add_neg]
  ring

/-- The mean matrix at the boundary rule: `(M f)(R_0) = f(R_1)/4`. Here the interior rows are
`(1/4 + e_n/2, 1/2 + e_n, 1/4 − 3e_n/2)` with `0 ≤ e_n < 1/6` at every `n`. -/
theorem meanMatrix_smul_law_zero (f : ℕ × Unit → ℝ≥0∞) :
    ((oneCounter pattern).meanMatrix (law e h0 h1).rows • f) (0, ()) =
      ENNReal.ofReal (1 / 4) * f (1, ()) := by
  rw [meanMatrix_smul_apply, ← (pattern.boundaryEquiv (n := 0) zero_lt_one ()).tsum_eq,
    tsum_fintype]
  change ∑ b : Fin 2, ENNReal.ofReal (boundaryRowOf b) *
    ∑ S ∈ (boundaryRefsOf b).support, (boundaryRefsOf b S : ℝ≥0∞) * f S = _
  rw [Fin.sum_univ_two]
  simp only [boundaryRowOf, boundaryRefsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finsupp.support_zero, Finset.sum_empty, mul_zero, add_zero]
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Nat.cast_one, one_mul]

/-- **At `e = 0` the law finishes.** -/
theorem isFinishing_law_zero :
    (oneCounter pattern).IsFinishing
      (law (fun _ => 0) (fun _ => le_rfl) fun _ => by norm_num).rows := by
  set Q := law (fun _ => 0) (fun _ => le_rfl) fun _ => by norm_num with hQ
  let g : ℤ → ℝ := fun a => 2 ^ a * |(a : ℝ) + 1|
  have hg : ∀ a, 0 ≤ g a := fun a => by positivity
  have hstep : ∀ R, ((oneCounter pattern).meanMatrix Q.rows • fun R : ℕ × Unit =>
      ENNReal.ofReal (g R.1)) R ≤ ENNReal.ofReal (g R.1) := by
    rintro ⟨n, ⟨⟩⟩
    rcases n with _ | n
    · rw [hQ, meanMatrix_smul_law_zero, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      norm_num [g]
    · rw [hQ, meanMatrix_smul_law _ _ hg (Nat.le_add_left 1 n)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp only [g]
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [add_sub_cancel_right, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero]
      ring
  have hpos : ∀ R : ℕ × Unit, 0 < g R.1 := fun R => by
    have : (0 : ℝ) ≤ R.1 := Nat.cast_nonneg _
    simp only [g]
    push_cast
    positivity
  have : Finite {R : ℕ × Unit | R.1 < 1} := finite_setOf_fst_lt _
  refine (isFinishing_iff_localRate_of_superharmonic (fun _ => inferInstance) productive_pattern
    (isPositiveLaw_law _ _) {R : ℕ × Unit | R.1 < 1} (W := fun R => ENNReal.ofReal (g R.1))
    (fun R _ => (ENNReal.ofReal_pos.2 (hpos R)).ne') (fun R _ => ENNReal.ofReal_ne_top)
    (fun r hr => ?_) fun R _ => ?_).2 fun R _ => ?_
  · obtain ⟨M, hM⟩ := exists_nat_gt r.toReal
    refine (finite_setOf_fst_lt (Φ := Unit) M).subset ?_
    rintro ⟨m, ⟨⟩⟩ ⟨-, hle⟩
    rw [ENNReal.ofReal_le_iff_le_toReal hr] at hle
    have hm : (m : ℝ) ≤ g m := by
      simp only [g, zpow_natCast, Int.cast_natCast]
      have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    exact_mod_cast (hm.trans hle).trans_lt hM
  · exact (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) _ _).trans (hstep R)
  · rw [localRate_eq]
    exact NonnegKernel.convergenceNorm_le_one_of_isExcessive
      (x := fun R : ℕ × Unit => ENNReal.ofReal (g R.1)) hstep
      (ENNReal.ofReal_pos.2 (hpos R)).ne' ENNReal.ofReal_ne_top

/-- **The numbers** `4/(n + 8)²`. -/
def bump (n : ℕ) : ℝ := 4 / ((n : ℝ) + 8) ^ 2

/-- The correction is nonnegative. -/
theorem bump_nonneg (n : ℕ) : 0 ≤ bump n := by unfold bump; positivity

/-- The correction is below `1/6`. -/
theorem bump_lt (n : ℕ) : bump n < 1 / 6 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [bump, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **At `e_n = 4/(n + 8)²` some local rate exceeds one.** -/
theorem exists_one_lt_localRate_law_bump :
    ∃ R, 1 < (oneCounter pattern).localRate (law bump bump_nonneg bump_lt).rows R := by
  -- the quartic at the distance from the level `100`
  let G : ℝ → ℝ := fun y => (10000 - y ^ 2) * (50000 - y ^ 2)
  let g : ℤ → ℝ := fun a => if 0 < a ∧ a < 200 then 2 ^ a * G (a - 100) else 0
  have hG : ∀ a : ℤ, 0 ≤ a → a ≤ 200 → 0 ≤ G (a - 100) := fun a ha ha' => by
    have h2 : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have h3 : (a : ℝ) ≤ 200 := by exact_mod_cast ha'
    exact mul_nonneg (by nlinarith) (by nlinarith)
  have hg : ∀ a, 0 ≤ g a := fun a => by
    simp only [g]
    split_ifs with ha
    · exact mul_nonneg (by positivity) (hG a ha.1.le ha.2.le)
    · exact le_rfl
  have hgeq : ∀ a : ℤ, 0 ≤ a → a ≤ 200 → g a = 2 ^ a * G (a - 100) := fun a ha ha' => by
    simp only [g]
    split_ifs with h
    · rfl
    · rcases (show a = 0 ∨ a = 200 by omega) with rfl | rfl <;> norm_num [G]
  have hlt : ∀ n : ℕ, 0 < n → n < 200 → 0 < g n ∧
      g n < (1 / 4 + bump n / 2) * g (n + 1) + (1 + 2 * bump n) * g (n - 1) := fun n hn hn' => by
    rw [hgeq n (by omega) (by omega), hgeq (n + 1) (by omega) (by omega),
      hgeq (n - 1) (by omega) (by omega), zpow_add₀ two_ne_zero, zpow_sub₀ two_ne_zero]
    push_cast
    have a1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have a2 : (n : ℝ) ≤ 199 := by exact_mod_cast (show n ≤ 199 by omega)
    have hz : (0 : ℝ) < 2 ^ (n : ℤ) := by positivity
    set x := (n : ℝ) with hx
    set w := (10000 : ℝ) - (x - 100) ^ 2 with hw
    have hw0 : 0 < w := by nlinarith
    have hw1 : 40000 ≤ 50000 - (x - 100) ^ 2 := by nlinarith
    have hG0 : G (x - 100) = w * (50000 - (x - 100) ^ 2) := rfl
    have hb : 0 < bump n := by unfold bump; positivity
    have hb2 : 6 + 12 * bump n < 80000 * bump n := by
      have h5 : bump n * (x + 8) ^ 2 = 4 := by
        rw [bump, ← hx]
        field_simp
      nlinarith [mul_nonneg hb.le (show 0 ≤ 208 ^ 2 - (x + 8) ^ 2 by nlinarith)]
    have h2 : G (x + 1 - 100) + G (x - 1 - 100) = 2 * G (x - 100) - 12 * w + 2 := by
      simp only [G, hw]
      ring
    constructor
    · rw [hG0]
      exact mul_pos hz (mul_pos hw0 (by linarith))
    · have h3 : (1 / 4 + bump n / 2) * (2 ^ (n : ℤ) * 2 ^ (1 : ℤ) * G (x + 1 - 100)) +
          (1 + 2 * bump n) * (2 ^ (n : ℤ) / 2 ^ (1 : ℤ) * G (x - 1 - 100)) =
          2 ^ (n : ℤ) * ((1 / 2 + bump n) * (G (x + 1 - 100) + G (x - 1 - 100))) := by
        rw [zpow_one]
        ring
      rw [h3, h2]
      refine mul_lt_mul_of_pos_left ?_ hz
      rw [hG0]
      have h6 : w * 40000 ≤ w * (50000 - (x - 100) ^ 2) := mul_le_mul_of_nonneg_left hw1 hw0.le
      nlinarith [mul_le_mul_of_nonneg_left h6 hb.le, mul_lt_mul_of_pos_left hb2 hw0]
  obtain ⟨R, -, hR⟩ := NonnegKernel.exists_one_lt_convergenceNorm_of_lt_smul
    (K := (oneCounter pattern).meanMatrix (law bump bump_nonneg bump_lt).rows)
    (F := (Finset.Ioo 0 200).image fun n : ℕ => (n, ()))
    (v := fun R : ℕ × Unit => ENNReal.ofReal (g R.1)) ⟨(1, ()), by simp⟩
    (fun R hR => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 hn
      exact (ENNReal.ofReal_pos.2 (hlt n h2 h3).1).ne')
    (fun _ _ => ENNReal.ofReal_ne_top)
    (fun R hR => by
      obtain ⟨n, ⟨⟩⟩ := R
      have : ¬ (0 < (n : ℤ) ∧ (n : ℤ) < 200) := fun h =>
        hR (Finset.mem_image.2 ⟨n, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, rfl⟩)
      simp only [g, if_neg this, ENNReal.ofReal_zero])
    fun R hR => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hR
      obtain ⟨h2, h3⟩ := Finset.mem_Ioo.1 hn
      rw [meanMatrix_smul_law _ _ hg h2]
      exact (ENNReal.ofReal_lt_ofReal_iff ((hlt n h2 h3).1.trans (hlt n h2 h3).2)).2
        (hlt n h2 h3).2
  exact ⟨R, hR⟩

/-- `n e_n → 0` for the numbers `4/(n + 8)²`. -/
theorem tendsto_mul_bump : Tendsto (fun i : ℕ => (i : ℝ) * bump (i + 1)) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => mul_nonneg (Nat.cast_nonneg _) (bump_nonneg _)) (fun i => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat 4)
  rcases i.eq_zero_or_pos with rfl | hi
  · simp
  · have h2 : (0 : ℝ) < i := by exact_mod_cast hi
    rw [bump, mul_div_assoc', div_le_div_iff₀ (by positivity) h2]
    push_cast
    nlinarith

/-- **The first-order rows do not decide at zero first-order term**: one productive one-counter
pattern with one rule per level and two strictly positive laws on it. In both the interior row at
the level `i + n_∂`, `n_∂` the boundary of the pattern, is `q + o(1/i)` with the same `q`; the mean
of `q` is one at its critical point `𝔷 = 2`; the first law finishes, the second has a local rate
above one and does not finish. -/
theorem secondOrder_witness :
    ∃ (O : OneCounterPattern.{0} Unit) (Q Q' : (oneCounter O).ProperLaw)
      (q : ∀ φ, O.InteriorProduction φ → ℝ),
      (oneCounter O).Productive ∧ IsPositiveLaw Q ∧ IsPositiveLaw Q' ∧
      (∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
        (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 0)) ∧
      (∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q'.rows (i + O.nBd, ())
        (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 0)) ∧
      expMean q O.interiorMult Set.univ 2 (fun _ => 1) () = 1 ∧
      ∑ p, q () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) *
        (y.1 * (2 : ℝ) ^ y.1) = 0 ∧
      (oneCounter O).IsFinishing Q.rows ∧
      (∃ R, 1 < (oneCounter O).localRate Q'.rows R) ∧
      ¬ (oneCounter O).IsFinishing Q'.rows := by
  have hrow : ∀ (e : ℕ → ℝ) (h0 : ∀ n, 0 ≤ e n) (h1 : ∀ n, e n < 1 / 6) (i : ℕ) (p : Fin 3),
      ((law e h0 h1).rows (i + pattern.nBd, ())
        (pattern.interiorProd (Nat.le_add_left _ _) p)).toReal = interiorRowOf (e (i + 1)) p :=
    fun e h0 h1 i p => ENNReal.toReal_ofReal (interiorRowOf_pos (h0 _) (h1 _) p).le
  refine ⟨pattern, law (fun _ => 0) (fun _ => le_rfl) fun _ => by norm_num,
    law bump bump_nonneg bump_lt, fun _ => interiorRowOf 0, productive_pattern,
    isPositiveLaw_law _ _, isPositiveLaw_law _ _, fun p => ?_, fun p => ?_, ?_, ?_,
    isFinishing_law_zero, exists_one_lt_localRate_law_bump, fun hfin => ?_⟩
  · simp only [hrow, sub_self, mul_zero]
    exact tendsto_const_nhds
  · simp only [hrow]
    have h2 : ∃ κ : ℝ, ∀ x : ℝ, interiorRowOf x p - interiorRowOf 0 p = κ * x := by
      fin_cases p
      · exact ⟨1 / 2, fun x => by simp [interiorRowOf]; ring⟩
      · exact ⟨1, fun x => by simp [interiorRowOf]⟩
      · exact ⟨-3 / 2, fun x => by simp [interiorRowOf]; ring⟩
    obtain ⟨κ, hκ⟩ := h2
    simp only [hκ]
    have h3 := tendsto_mul_bump.const_mul κ
    rw [mul_zero] at h3
    exact h3.congr fun i => by ring
  · refine (expMean_unit_one (O := pattern) (fun _ => interiorRowOf 0) 2).trans ?_
    change ∑ p : Fin 3, interiorRowOf 0 p * ∑ y ∈ (interiorRefsOf p).support,
      (interiorRefsOf p y : ℝ) * (2 : ℝ) ^ y.1 = 1
    rw [Fin.sum_univ_three]
    simp only [interiorRowOf, interiorRefsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finsupp.support_zero, Finset.sum_empty]
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ two_ne_zero,
      Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]
    norm_num
  · change ∑ p : Fin 3, interiorRowOf 0 p * ∑ y ∈ (interiorRefsOf p).support,
      (interiorRefsOf p y : ℝ) * (y.1 * (2 : ℝ) ^ y.1) = 0
    rw [Fin.sum_univ_three]
    simp only [interiorRowOf, interiorRefsOf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finsupp.support_zero, Finset.sum_empty]
    rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ two_ne_zero,
      Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]
    norm_num
  · obtain ⟨R, hR⟩ := exists_one_lt_localRate_law_bump
    exact absurd hR (not_lt.2 (localRate_le_one_of_extinctionVector_eq_one productive_pattern
      (isPositiveLaw_law _ _) (congrFun hfin R)))

end OneCounterSecondOrderWitness

end OneCounterPattern

end PricedGrammars

end
