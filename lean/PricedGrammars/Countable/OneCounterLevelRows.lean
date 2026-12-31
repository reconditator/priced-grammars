/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalk
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.CriticalWindowSubharmonic
import PricedGrammars.Classical.Data.FinsuppList
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.OneCounterSeveralRulesFinishing
import PricedGrammars.Countable.OneCounterStripKernel
import PricedGrammars.Countable.SuperharmonicFinishing

/-!
# One-counter laws whose rows depend on the level: survival functions

On a one-counter pattern a law may have a different interior row at each level. Its interior rows
are read here as real numbers, one row at every level. A function `f` with values in `[0, 1]`, zero
at low levels, that lies below the probability that some reference survives, the references being
marked with probability `f`, and that is not zero everywhere shows that the law does not finish. The
probability of never finishing without a visit to the low levels satisfies the same recursion.

## Main definitions

* `OneCounterPattern.levelProb` — the interior row at the level `n` as real numbers.
* `OneCounterPattern.interiorRefs`, `OneCounterPattern.refMean` — the relative positions of the
  references at an index, and the mean number of references at each.
* `OneCounterPattern.unfinishedAbove` — the probability, at a rule of level at least `N`, that the
  derivation cut at the levels below `N` does not finish.

## Main results

* `OneCounterPattern.meanMatrix_smul_ofReal` — the mean matrix at an interior rule in real numbers.
* `OneCounterPattern.isFinishing_iff_localRate_of_sum_refMean_le` — on a productive pattern at a
  strictly positive law, the finishing criterion from a nonnegative function of the level and the
  index, positive at high levels and tending to infinity, whose mean over the references does not
  exceed it there.
* `OneCounterPattern.not_isFinishing_of_le_someChild` — the lower bound: the law does not finish.
* `OneCounterPattern.not_isFinishing_of_add_sq_le` — the same with the mean numbers of references
  and a second-order term.
* `OneCounterPattern.unfinishedAbove_eq` — the recursion of the unfinished mass.
* `OneCounterPattern.isFinishing_iff_localRate_of_unfinishedAbove` — on a productive pattern at a
  strictly positive law, if the unfinished mass vanishes above some level, the law finishes iff
  `ρ_loc ≤ 1` at every rule.
* `OneCounterPattern.unfinishedAbove_le_of_strict` — comparison with a strict supersolution that is
  one at high levels.

## Modeling decisions

* The levels are integers in the functions compared, so that the reference at the shift `j` is read
  at `n + j`; no reference falls below zero.
* Below the level `n_∂` the row `levelProb` is that of the level `n_∂`; it is read at the levels
  `n ≥ n_∂` only.

## Scope

* No function is constructed here.
* Finitely many rules per level.

## Tags

one-counter pattern, finishing, survival probability, supersolution, comparison
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace KilledStripWalk

variable {Φ : Type*} {P : Φ → Type*} {c : ∀ φ, P φ → (ℤ × Φ) →₀ ℕ}

/-- **The probability of a marked child is at least the mean number of marks minus its square**, for
marks `x` with values in `[0, 1]`. -/
theorem sub_sq_le_someChild {x : ℤ × Φ → ℝ} (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1)
    (a : ℤ × Φ) (p : P a.2) :
    (∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2)) -
      (∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2)) ^ 2 ≤
        someChild c x a p := by
  set S := ∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)
  have h2 : ∏ y ∈ (c a.2 p).support, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤ Real.exp (-S) := by
    rw [hS, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun y _ => pow_nonneg (sub_nonneg.2 (h1 _)) _) fun y _ => ?_
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 (h1 _)) (Real.one_sub_le_exp_neg _) _
  have h3 : Real.exp (-S) ≤ 1 - S + S ^ 2 := by
    by_cases h : S ≤ 1
    · have := Real.abs_exp_sub_one_sub_id_le (x := -S) (by rwa [abs_neg, abs_of_nonneg hS0])
      have := (abs_le.1 this).2
      nlinarith
    · have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith
  rw [someChild]
  linarith

/-- With at most one child the probability of a marked child is the mean number of marks. -/
theorem someChild_eq_of_degree_le_one (x : ℤ × Φ → ℝ) (a : ℤ × Φ) (p : P a.2)
    (h : (c a.2 p).degree ≤ 1) :
    someChild c x a p = ∑ y ∈ (c a.2 p).support, (c a.2 p y : ℝ) * x (a.1 + y.1, y.2) := by
  by_cases h0 : c a.2 p = 0
  · simp [someChild, h0]
  · obtain ⟨y, hy⟩ := Finsupp.ne_iff.1 h0
    have hs := Finsupp.eq_single_of_degree_le_one h hy
    simp only [someChild]
    rw [hs, Finsupp.support_single _ one_ne_zero]
    simp

/-- **The probability of a marked child is concave along rays**: for `κ ≥ 1` and marks `x`, `x'`
with values in `[0, 1]` and `x ≤ κ x'`, the marks `x` give at most `κ` times those of `x'`. -/
theorem someChild_le_mul {x x' : ℤ × Φ → ℝ} {κ : ℝ} (hκ : 1 ≤ κ) (h0 : ∀ a, 0 ≤ x' a)
    (hx0 : ∀ a, 0 ≤ x a) (hx1 : ∀ a, x a ≤ 1) (h1' : ∀ a, x' a ≤ 1) (h : ∀ a, x a ≤ κ * x' a)
    (a : ℤ × Φ) (p : P a.2) : someChild c x a p ≤ κ * someChild c x' a p := by
  -- by weights: the product at `x` dominates the interpolation between `x'` and zero
  have key : ∀ (s : Finset (ℤ × Φ)), 1 - ∏ y ∈ s, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤
      κ * (1 - ∏ y ∈ s, (1 - x' (a.1 + y.1, y.2)) ^ c a.2 p y) := fun s => by
    have hpow : ∀ (u u' : ℝ), 0 ≤ u → u ≤ 1 → 0 ≤ u' → u' ≤ 1 → u ≤ κ * u' → ∀ k : ℕ,
        ∀ A A' : ℝ, 0 ≤ A → A ≤ 1 → 0 ≤ A' → A' ≤ 1 → 1 - A ≤ κ * (1 - A') →
        0 ≤ (1 - u) ^ k * A ∧ (1 - u) ^ k * A ≤ 1 ∧ 0 ≤ (1 - u') ^ k * A' ∧
          (1 - u') ^ k * A' ≤ 1 ∧ 1 - (1 - u) ^ k * A ≤ κ * (1 - (1 - u') ^ k * A') := by
      intro u u' hu0 hu1 hu0' hu1' hu k A A' hA0 hA1 hA0' hA1' hA
      induction k with
      | zero => simpa only [pow_zero, one_mul] using ⟨hA0, hA1, hA0', hA1', hA⟩
      | succ k ih =>
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih
        set B := (1 - u) ^ k * A
        set B' := (1 - u') ^ k * A'
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
        change 0 ≤ (1 - u) * B ∧ (1 - u) * B ≤ 1 ∧ 0 ≤ (1 - u') * B' ∧ (1 - u') * B' ≤ 1 ∧
          1 - (1 - u) * B ≤ κ * (1 - (1 - u') * B')
        refine ⟨mul_nonneg (by linarith) i1, by nlinarith, mul_nonneg (by linarith) i3,
          by nlinarith, ?_⟩
        by_cases hB : B ≤ B'
        · nlinarith [mul_nonneg hu0 (sub_nonneg.2 hB), mul_nonneg i1 (sub_nonneg.2 hu),
            mul_nonneg (mul_nonneg (zero_le_one.trans hκ) hu0') (sub_nonneg.2 hB)]
        · push Not at hB
          have e1 : u * B ≤ κ * (u' * B') + u * (B - B') := by
            nlinarith [mul_nonneg i3 (sub_nonneg.2 hu)]
          nlinarith [mul_nonneg hu0 (sub_nonneg.2 hB.le), mul_nonneg i3 (sub_nonneg.2 hu)]
    suffices h' : (0 ≤ ∏ y ∈ s, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ∧
        ∏ y ∈ s, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤ 1 ∧
        0 ≤ ∏ y ∈ s, (1 - x' (a.1 + y.1, y.2)) ^ c a.2 p y ∧
        ∏ y ∈ s, (1 - x' (a.1 + y.1, y.2)) ^ c a.2 p y ≤ 1 ∧
        1 - ∏ y ∈ s, (1 - x (a.1 + y.1, y.2)) ^ c a.2 p y ≤
          κ * (1 - ∏ y ∈ s, (1 - x' (a.1 + y.1, y.2)) ^ c a.2 p y)) from h'.2.2.2.2
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert y s hy ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      rw [Finset.prod_insert hy, Finset.prod_insert hy]
      exact hpow _ _ (hx0 _) (hx1 _) (h0 _) (h1' _) (h _) _ _ _ i1 i2 i3 i4 i5
  exact key _

end KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The interior row at a level** as real numbers; below `n_∂` that of the level `n_∂`. -/
def levelProb (Q : (oneCounter O).ProperLaw) (n : ℕ) (φ : Φ) (p : O.InteriorProduction φ) : ℝ :=
  (Q.rows (n - O.nBd + O.nBd, φ) (O.interiorProd (Nat.le_add_left _ _) p)).toReal

variable {Q : (oneCounter O).ProperLaw}

/-- Level probabilities are nonnegative. -/
theorem levelProb_nonneg (n : ℕ) (φ : Φ) (p : O.InteriorProduction φ) :
    0 ≤ O.levelProb Q n φ p := ENNReal.toReal_nonneg

/-- The interior row at a level, read off the law. -/
theorem rows_interiorProd_eq {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) (p : O.InteriorProduction φ) :
    Q.rows (n, φ) (O.interiorProd hn p) = ENNReal.ofReal (O.levelProb Q n φ p) := by
  have h4 : ∀ (m m' : ℕ) (hm : O.nBd ≤ m) (hm' : O.nBd ≤ m'), m = m' →
      Q.rows (m, φ) (O.interiorProd hm p) = Q.rows (m', φ) (O.interiorProd hm' p) := by
    rintro m _ hm hm' rfl
    rfl
  exact (h4 _ _ _ _ (Nat.sub_add_cancel hn).symm).trans
    (ENNReal.ofReal_toReal ((Q.productionLaw _).apply_ne_top _)).symm

/-- At the level `i + n_∂` the level probability is the row of the law. -/
theorem levelProb_add (i : ℕ) (φ : Φ) (p : O.InteriorProduction φ) :
    O.levelProb Q (i + O.nBd) φ p =
      (Q.rows (i + O.nBd, φ) (O.interiorProd (Nat.le_add_left _ _) p)).toReal := by
  rw [rows_interiorProd_eq (Nat.le_add_left _ _), ENNReal.toReal_ofReal (levelProb_nonneg _ _ _)]

/-- The level probabilities of a rule sum to one. -/
theorem sum_levelProb (n : ℕ) (φ : Φ) : ∑ p, O.levelProb Q n φ p = 1 := by
  have h := Q.tsum_rows (n - O.nBd + O.nBd, φ)
  rw [← (O.interiorEquiv (Nat.le_add_left _ _) φ).tsum_eq, tsum_fintype] at h
  have hT : ∀ p ∈ Finset.univ, Q.rows (n - O.nBd + O.nBd, φ)
      (O.interiorEquiv (Nat.le_add_left _ _) φ p) ≠ ⊤ := fun p _ =>
    (Q.productionLaw _).apply_ne_top _
  exact (ENNReal.toReal_sum hT).symm.trans ((congrArg ENNReal.toReal h).trans ENNReal.toReal_one)

/-- **The mean matrix at an interior rule in real numbers**: on a nonnegative function of the level
and the index it is the sum over the interior productions and their references. -/
theorem meanMatrix_smul_ofReal {g : ℤ × Φ → ℝ} (hg : ∀ a, 0 ≤ g a) {n : ℕ} (hn : O.nBd ≤ n)
    (φ : Φ) :
    ((oneCounter O).meanMatrix Q.rows • fun R : ℕ × Φ => ENNReal.ofReal (g (R.1, R.2))) (n, φ) =
      ENNReal.ofReal (∑ p, O.levelProb Q n φ p *
        ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * g (n + y.1, y.2)) := by
  have hin : ∀ (p : O.InteriorProduction φ), ∀ y ∈ (O.interiorMult φ p).support,
      (0 : ℝ) ≤ (O.interiorMult φ p y : ℝ) * g (n + y.1, y.2) := fun p y _ =>
    mul_nonneg (Nat.cast_nonneg _) (hg _)
  rw [meanMatrix_smul_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (levelProb_nonneg _ _ _)
      (Finset.sum_nonneg (hin p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [interiorEquiv_apply, mult_interiorProd, O.sum_interiorMultAt hn, rows_interiorProd_eq hn,
    ENNReal.ofReal_mul (levelProb_nonneg _ _ _), ENNReal.ofReal_sum_of_nonneg (hin p)]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp only
  rw [O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)]

/-- **The tree system at an interior rule in real numbers**: at one minus a function with values at
most one it is one minus the probability of a marked reference. -/
theorem generatingMap_one_sub_ofReal {f : ℤ × Φ → ℝ} (h1 : ∀ a, f a ≤ 1)
    {n : ℕ} (hn : O.nBd ≤ n) (φ : Φ) :
    (oneCounter O).generatingMap Q.rows
        (fun R : ℕ × Φ => ENNReal.ofReal (1 - f (R.1, R.2))) (n, φ) =
      ENNReal.ofReal (1 - ∑ p, O.levelProb Q n φ p * someChild O.interiorMult f (n, φ) p) := by
  have h2 : 1 - ∑ p, O.levelProb Q n φ p * someChild O.interiorMult f (n, φ) p =
      ∑ p, O.levelProb Q n φ p * (1 - someChild O.interiorMult f (n, φ) p) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [sum_levelProb]
  have h3 : ∀ p, 0 ≤ 1 - someChild O.interiorMult f (n, φ) p := fun p => by
    rw [someChild, sub_sub_cancel]
    exact Finset.prod_nonneg fun y _ => pow_nonneg (sub_nonneg.2 (h1 _)) _
  rw [h2, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (levelProb_nonneg _ _ _) (h3 p),
    generatingMap_apply, ← (O.interiorEquiv hn φ).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (levelProb_nonneg _ _ _), interiorEquiv_apply, rows_interiorProd_eq hn,
    mult_interiorProd, prod_interiorMultAt_eq hn, someChild, sub_sub_cancel,
    ENNReal.ofReal_prod_of_nonneg fun y _ => pow_nonneg (sub_nonneg.2 (h1 _)) _]
  congr 1
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [ENNReal.ofReal_pow (sub_nonneg.2 (h1 _))]
  simp only
  rw [O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)]

/-- **A lower bound of the probability of not finishing**: `f` with values in `[0, 1]`, zero below a
level `N ≥ n_∂`, and at every level `n ≥ N` at most the probability that some reference is marked,
the references being marked with probability `f`. If `f` is not zero at some rule, the law does not
finish. -/
theorem not_isFinishing_of_le_someChild {f : ℤ × Φ → ℝ} (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, f a ≤ 1) {N : ℕ} (hN : O.nBd ≤ N) (hlow : ∀ (n : ℕ) φ, n < N → f (n, φ) = 0)
    (h : ∀ (n : ℕ) φ, N ≤ n →
      f (n, φ) ≤ ∑ p, O.levelProb Q n φ p * someChild O.interiorMult f (n, φ) p)
    (hne : ∃ (n : ℕ) (φ : Φ), f (n, φ) ≠ 0) : ¬ (oneCounter O).IsFinishing Q.rows := by
  intro hfin
  have hle : (oneCounter O).extinctionVector Q.rows ≤
      fun R : ℕ × Φ => ENNReal.ofReal (1 - f (R.1, R.2)) := by
    refine extinctionVector_le_of_generatingMap_le fun R => ?_
    obtain ⟨n, φ⟩ := R
    by_cases hn : N ≤ n
    · rw [generatingMap_one_sub_ofReal h1 (hN.trans hn)]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h n φ hn) _)
    · simp only [hlow n φ (not_le.1 hn), sub_zero, ENNReal.ofReal_one]
      have hle1 : (fun R : ℕ × Φ => ENNReal.ofReal (1 - f (R.1, R.2))) ≤ 1 := fun R => by
        rw [Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (sub_le_self _ (h0 _))
      exact (((oneCounter O).generatingMap Q.rows).monotone hle1 (n, φ)).trans
        (generatingMap_eq_one_of_forall Q (s := 1) fun _ _ _ => rfl).le
  obtain ⟨n, φ, hnφ⟩ := hne
  have h2 := hle (n, φ)
  rw [show (oneCounter O).extinctionVector Q.rows (n, φ) = 1 from congrFun hfin (n, φ),
    ENNReal.one_le_ofReal] at h2
  exact hnφ (le_antisymm (by linarith) (h0 _))

/-- The references of the interior productions at an index, with multiplicity forgotten. -/
def interiorRefs (O : OneCounterPattern.{u} Φ) (φ : Φ) : Finset (ℤ × Φ) := by
  classical exact Finset.univ.biUnion fun p => (O.interiorMult φ p).support

/-- The relative references of an index are those some interior production has. -/
theorem mem_interiorRefs {φ : Φ} {y : ℤ × Φ} :
    y ∈ O.interiorRefs φ ↔ ∃ p, O.interiorMult φ p y ≠ 0 := by
  classical
  simp [interiorRefs]

/-- **The mean number of references** `Σ_p r(p) c_p(y)` of a family of interior weights, at a
relative position `y`. -/
def refMean (O : OneCounterPattern.{u} Φ) (r : ∀ φ, O.InteriorProduction φ → ℝ) (φ : Φ)
    (y : ℤ × Φ) : ℝ := ∑ p, r φ p * (O.interiorMult φ p y : ℝ)

/-- A weighted sum over the interior productions and their references, by relative positions. -/
theorem sum_mul_sum_support_eq_refMean (r : ∀ φ, O.InteriorProduction φ → ℝ) (φ : Φ)
    (F : ℤ × Φ → ℝ) :
    ∑ p, r φ p * ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * F y =
      ∑ y ∈ O.interiorRefs φ, O.refMean r φ y * F y := by
  classical
  have h1 : ∀ p : O.InteriorProduction φ,
      ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * F y =
        ∑ y ∈ O.interiorRefs φ, (O.interiorMult φ p y : ℝ) * F y := fun p =>
    Finset.sum_subset (fun y hy => mem_interiorRefs.2 ⟨p, Finsupp.mem_support_iff.1 hy⟩)
      fun y _ hy => by rw [Finsupp.notMem_support_iff.1 hy, Nat.cast_zero, zero_mul]
  simp only [h1, refMean, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The mean of an exponential over the references in `C`, by relative positions. -/
theorem expMean_eq_sum_refMean (r : ∀ φ, O.InteriorProduction φ → ℝ) (C : Set Φ)
    [DecidablePred (· ∈ C)] (z : ℝ) (v : Φ → ℝ) (φ : Φ) :
    expMean r O.interiorMult C z v φ =
      ∑ y ∈ O.interiorRefs φ, O.refMean r φ y * if y.2 ∈ C then z ^ y.1 * v y.2 else 0 := by
  rw [← sum_mul_sum_support_eq_refMean, expMean]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Interior rows that converge from the boundary on, read at the levels. -/
theorem tendsto_levelProb {q : ∀ φ, O.InteriorProduction φ → ℝ}
    {φ : Φ} {p : O.InteriorProduction φ}
    (hlim : Tendsto (fun i : ℕ => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q φ p))) :
    Tendsto (fun n => O.levelProb Q n φ p) atTop (𝓝 (q φ p)) :=
  hlim.comp (tendsto_sub_atTop_nat O.nBd)

/-- Interior rows with a first-order term from the boundary on, read at the levels: the first-order
term is the same. -/
theorem tendsto_mul_levelProb_sub {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    {φ : Φ} {p : O.InteriorProduction φ}
    (hlim : Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p))) :
    Tendsto (fun n => O.levelProb Q n φ p) atTop (𝓝 (q φ p)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (O.levelProb Q n φ p - q φ p)) atTop (𝓝 (d φ p)) := by
  have h4 : Tendsto (fun n => O.levelProb Q n φ p) atTop (𝓝 (q φ p)) :=
    tendsto_levelProb
      (Subharmonic.tendsto_of_tendsto_mul_sub_of_atTop tendsto_natCast_atTop_atTop hlim)
  refine ⟨h4, ?_⟩
  have h5 := (hlim.comp (tendsto_sub_atTop_nat O.nBd)).add
    ((h4.sub_const (q φ p)).const_mul (O.nBd : ℝ))
  rw [sub_self, mul_zero, add_zero] at h5
  refine h5.congr' ((eventually_ge_atTop O.nBd).mono fun n hn => ?_)
  simp only [Function.comp_apply, levelProb]
  rw [Nat.cast_sub hn]
  ring

/-- One number bounds the numbers of references of the interior productions. -/
theorem exists_degree_interiorMult_le [Finite Φ] (O : OneCounterPattern.{u} Φ) :
    ∃ bd : ℕ, ∀ φ (p : O.InteriorProduction φ), (O.interiorMult φ p).degree ≤ bd := by
  have : Fintype Φ := Fintype.ofFinite Φ
  refine ⟨∑ φ, ∑ p, (O.interiorMult φ p).degree, fun φ p => ?_⟩
  exact (Finset.single_le_sum (f := fun p => (O.interiorMult φ p).degree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
    (Finset.single_le_sum (f := fun φ => ∑ p, (O.interiorMult φ p).degree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ))

/-- The mean numbers of references are nonnegative at nonnegative weights. -/
theorem refMean_nonneg {r : ∀ φ, O.InteriorProduction φ → ℝ} (hr : ∀ φ p, 0 ≤ r φ p) (φ : Φ)
    (y : ℤ × Φ) : 0 ≤ O.refMean r φ y :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hr φ p) (Nat.cast_nonneg _)

/-- **Finishing from a superharmonic function of the level, in real numbers**: finitely many rules
per level, productive pattern, strictly positive law. If `W ≥ 0` is positive at the levels
`n ≥ N ≥ n_∂`, tends to infinity with the level, and the mean of `W` over the references is at most
`W` at every level `n ≥ N`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_sum_refMean_le [Finite Φ] (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {W : ℤ × Φ → ℝ} (hW : ∀ a, 0 ≤ W a) {N : ℕ} (hN : O.nBd ≤ N)
    (hW0 : ∀ (n : ℕ) φ, N ≤ n → 0 < W (n, φ))
    (hWT : ∀ r : ℝ, ∃ M : ℕ, ∀ (n : ℕ) φ, M ≤ n → r < W (n, φ))
    (h : ∀ (n : ℕ) φ, N ≤ n →
      ∑ y ∈ O.interiorRefs φ, O.refMean (O.levelProb Q n) φ y * W (n + y.1, y.2) ≤ W (n, φ)) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  refine ⟨fun hfin R => localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R),
    fun hloc => ?_⟩
  have : Finite {R : ℕ × Φ | R.1 < N} := finite_setOf_fst_lt _
  refine (isFinishing_iff_localRate_of_superharmonic (fun _ => inferInstance) hG hpos
    {R : ℕ × Φ | R.1 < N} (W := fun R => ENNReal.ofReal (W (R.1, R.2)))
    (fun R hR => (ENNReal.ofReal_pos.2 (hW0 _ _ (not_lt.1 hR))).ne')
    (fun R _ => ENNReal.ofReal_ne_top) (fun r hr => ?_) fun R hR => ?_).2 fun R _ => hloc R
  · obtain ⟨M, hM⟩ := hWT r.toReal
    refine (finite_setOf_fst_lt (Φ := Φ) M).subset ?_
    rintro ⟨m, ψ⟩ ⟨-, hle⟩
    rw [ENNReal.ofReal_le_iff_le_toReal hr] at hle
    by_contra hm
    exact absurd (hM m ψ (not_lt.1 hm)) (not_lt.2 hle)
  · obtain ⟨n, φ⟩ := R
    have hn : N ≤ n := not_lt.1 hR
    refine (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) _ _).trans ?_
    rw [meanMatrix_smul_ofReal hW (hN.trans hn)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h n φ hn))
    exact sum_mul_sum_support_eq_refMean (O.levelProb Q n) φ fun y => W (n + y.1, y.2)

/-- **A lower bound of the probability of not finishing, by means**: `f` with values in `[0, 1]`,
zero below a level `N ≥ n_∂`, every interior production of at most `bd` references. At every level
`n ≥ N` where `f(n, φ) > 0` let `β` bound the probability of the productions of two or more
references, let `f ≤ m` at the references, and let
`f(n, φ) + β (bd m)² ≤ Σ_y E(c(y)) f(n + y)`. If `f` is not zero, the law does not finish. -/
theorem not_isFinishing_of_add_sq_le {f : ℤ × Φ → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1)
    {N : ℕ} (hN : O.nBd ≤ N) (hlow : ∀ (n : ℕ) φ, n < N → f (n, φ) = 0) {bd : ℕ}
    (hbd : ∀ φ (p : O.InteriorProduction φ), (O.interiorMult φ p).degree ≤ bd)
    (h : ∀ (n : ℕ) φ, N ≤ n → 0 < f (n, φ) → ∃ β m : ℝ,
      ∑ p with 1 < (O.interiorMult φ p).degree, O.levelProb Q n φ p ≤ β ∧
      (∀ y ∈ O.interiorRefs φ, f (n + y.1, y.2) ≤ m) ∧
      f (n, φ) + β * (bd * m) ^ 2 ≤
        ∑ y ∈ O.interiorRefs φ, O.refMean (O.levelProb Q n) φ y * f (n + y.1, y.2))
    (hne : ∃ (n : ℕ) (φ : Φ), f (n, φ) ≠ 0) : ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  refine not_isFinishing_of_le_someChild h0 h1 hN hlow (fun n φ hn => ?_) hne
  rcases (h0 (n, φ)).eq_or_lt with hz | hz
  · rw [← hz]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (levelProb_nonneg _ _ _)
      (someChild_mem (fun a => ⟨h0 a, h1 a⟩) _ _).1
  obtain ⟨β, m, hβ, hm, hle⟩ := h n φ hn hz
  let T : O.InteriorProduction φ → ℝ := fun p =>
    ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * f (n + y.1, y.2)
  have hT0 : ∀ p, 0 ≤ T p := fun p => Finset.sum_nonneg fun y _ =>
    mul_nonneg (Nat.cast_nonneg _) (h0 _)
  have hTm : ∀ p, 1 < (O.interiorMult φ p).degree → T p ≤ bd * m := fun p hp => by
    have hm0 : 0 ≤ m := by
      obtain ⟨y, hy⟩ : ∃ y, O.interiorMult φ p y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : O.interiorMult φ p = 0 := Finsupp.ext hcon
        simp [this] at hp
      exact (h0 _).trans (hm y (mem_interiorRefs.2 ⟨p, hy⟩))
    calc T p ≤ ∑ y ∈ (O.interiorMult φ p).support, (O.interiorMult φ p y : ℝ) * m := by
          refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hm y ?_)
            (Nat.cast_nonneg _)
          exact mem_interiorRefs.2 ⟨p, Finsupp.mem_support_iff.1 hy⟩
      _ = ((O.interiorMult φ p).degree : ℝ) * m := by
          rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]
      _ ≤ bd * m := by gcongr; exact hbd φ p
  have hsum : ∑ p, O.levelProb Q n φ p * T p =
      ∑ y ∈ O.interiorRefs φ, O.refMean (O.levelProb Q n) φ y * f (n + y.1, y.2) :=
    sum_mul_sum_support_eq_refMean (O.levelProb Q n) φ fun y => f (n + y.1, y.2)
  have hsq : ∑ p with 1 < (O.interiorMult φ p).degree, O.levelProb Q n φ p * T p ^ 2 ≤
      β * (bd * m) ^ 2 := by
    calc _ ≤ ∑ p with 1 < (O.interiorMult φ p).degree, O.levelProb Q n φ p * (bd * m) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
            (levelProb_nonneg _ _ _)
          exact pow_le_pow_left₀ (hT0 p) (hTm p (Finset.mem_filter.1 hp).2) 2
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hβ (sq_nonneg _)
  have hpt : ∀ p, O.levelProb Q n φ p * T p -
      (if 1 < (O.interiorMult φ p).degree then O.levelProb Q n φ p * T p ^ 2 else 0) ≤
        O.levelProb Q n φ p * someChild O.interiorMult f (n, φ) p := fun p => by
    split_ifs with hp
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (sub_sq_le_someChild h0 h1 ((n : ℤ), φ) p)
        (levelProb_nonneg _ _ _)
    · rw [sub_zero, someChild_eq_of_degree_le_one f ((n : ℤ), φ) p (not_lt.1 hp)]
  have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hsum] at this
  linarith

/-- **The unfinished mass above a level**: at a rule of level at least `N`, the probability
that the derivation cut at the levels below `N` does not finish; zero below `N`. -/
def unfinishedAbove (Q : (oneCounter O).ProperLaw) (N : ℕ) (a : ℤ × Φ) : ℝ :=
  if a.1 < N then 0
  else 1 - ((oneCounter O).rowMass Q.rows {R | R.1 < N} (a.1.toNat, a.2)).toReal

/-- The unfinished mass above a level lies in `[0, 1]`. -/
theorem unfinishedAbove_mem (N : ℕ) (a : ℤ × Φ) :
    0 ≤ O.unfinishedAbove Q N a ∧ O.unfinishedAbove Q N a ≤ 1 := by
  rw [unfinishedAbove]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using rowMass_le_one Q _ _)), sub_le_self _ ENNReal.toReal_nonneg⟩

/-- **The recursion of the unfinished mass**: at a level `n ≥ N ≥ n_∂` it is the probability
that some reference is unfinished. -/
theorem unfinishedAbove_eq {N : ℕ} (hN : O.nBd ≤ N) {n : ℕ} (hn : N ≤ n) (φ : Φ) :
    O.unfinishedAbove Q N (n, φ) = ∑ p, O.levelProb Q n φ p *
      someChild O.interiorMult (O.unfinishedAbove Q N) (n, φ) p := by
  classical
  have h1 : (oneCounter O).rowMass Q.rows {R | R.1 < N} (n, φ) =
      ENNReal.ofReal (1 - ∑ p, O.levelProb Q n φ p *
        someChild O.interiorMult (O.unfinishedAbove Q N) (n, φ) p) := by
    rw [← generatingMap_one_sub_ofReal (fun a => (unfinishedAbove_mem N a).2)
      (hN.trans hn), rowMass_eq_extinctionVector,
      ← generatingMap_extinctionVector, generatingMap_killedRegion_eq]
    refine congrFun (congrArg _ (funext fun T => ?_)) _
    simp only [unfinishedAbove, Set.mem_ofPred_eq, Nat.cast_lt, Int.toNat_natCast]
    split_ifs with hT
    · simp
    · rw [sub_sub_cancel, ENNReal.ofReal_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (rowMass_le_one Q _ _)),
        rowMass_eq_extinctionVector]
  have h2 : ∑ p, O.levelProb Q n φ p *
      someChild O.interiorMult (O.unfinishedAbove Q N) (n, φ) p ≤ 1 := by
    rw [← sum_levelProb (Q := Q) n φ]
    refine Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (levelProb_nonneg _ _ _) ?_
    rw [someChild]
    exact sub_le_self _ (Finset.prod_nonneg fun y _ =>
      pow_nonneg (sub_nonneg.2 (unfinishedAbove_mem N _).2) _)
  conv_lhs => rw [unfinishedAbove]
  rw [if_neg (by simpa using hn)]
  simp only [Int.toNat_natCast]
  rw [h1, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- **Finishing where the unfinished mass vanishes**: finitely many rules per level,
productive pattern, strictly positive law. If the unfinished mass above some level
`N ≥ n_∂` is zero, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_unfinishedAbove [Finite Φ] (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {N : ℕ}
    (h : ∀ (n : ℕ) φ, N ≤ n → O.unfinishedAbove Q N (n, φ) = 0) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  refine ⟨fun hfin R => localRate_le_one_of_extinctionVector_eq_one hG hpos (congrFun hfin R),
    fun hloc => ?_⟩
  have : Finite {R : ℕ × Φ | R.1 < N} := finite_setOf_fst_lt _
  refine (isFinishing_iff_rowMass_and_localRate hG hpos {R : ℕ × Φ | R.1 < N}).2
    ⟨fun R => rowMass_eq_one_of_forall Q _ fun p T _ hT => ?_, fun R _ => hloc R⟩
  obtain ⟨n, φ⟩ := T
  have hn : N ≤ n := not_lt.1 hT
  have h1 := h n φ hn
  rw [unfinishedAbove, if_neg (by simpa using hn)] at h1
  exact (ENNReal.toReal_eq_one_iff _).1 (by simpa using (sub_eq_zero.1 h1).symm)

/-- **Comparison with a strict supersolution**: finitely many rules per level. If `0 < g ≤ 1`, `g`
is one from the level `L` on, and at every level `N ≤ n < L` where `g < 1` the probability that some
reference is marked, the references being marked with probability `g`, is below `g`, then the
unfinished mass above `N ≥ n_∂` is at most `g`. -/
theorem unfinishedAbove_le_of_strict [Finite Φ] {N : ℕ} (hN : O.nBd ≤ N) {g : ℤ × Φ → ℝ}
    (hg0 : ∀ a, 0 < g a) (hg1 : ∀ a, g a ≤ 1) {L : ℕ} (hL : ∀ (n : ℕ) φ, L ≤ n → g (n, φ) = 1)
    (h : ∀ (n : ℕ) φ, N ≤ n → n < L → g (n, φ) < 1 →
      ∑ p, O.levelProb Q n φ p * someChild O.interiorMult g (n, φ) p < g (n, φ))
    (n : ℕ) (φ : Φ) : O.unfinishedAbove Q N (n, φ) ≤ g (n, φ) := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  set t := O.unfinishedAbove Q N with ht
  by_contra hcon
  push Not at hcon
  have ht0 : ∀ a : ℤ × Φ, a.1 < N → t a = 0 := fun a ha => if_pos ha
  have hmem : ∀ (n : ℕ) φ, g (n, φ) < t (n, φ) → N ≤ n ∧ n < L := fun n φ hlt => by
    constructor
    · by_contra hn
      rw [ht0 _ (by simpa using hn)] at hlt
      exact absurd hlt (not_lt.2 (hg0 _).le)
    · by_contra hn
      rw [hL n φ (not_lt.1 hn)] at hlt
      exact absurd hlt (not_lt.2 (unfinishedAbove_mem N _).2)
  let F : Finset (ℕ × Φ) := Finset.range L ×ˢ Finset.univ
  have hF : (n, φ) ∈ F := by simpa [F] using (hmem n φ hcon).2
  obtain ⟨⟨n₀, φ₀⟩, -, hmax⟩ := F.exists_max_image
    (fun R => t (R.1, R.2) / g (R.1, R.2)) ⟨_, hF⟩
  set κ := t (n₀, φ₀) / g (n₀, φ₀) with hκ
  have hκ1 : 1 < κ := ((one_lt_div (hg0 _)).2 hcon).trans_le (hmax _ hF)
  have hle : ∀ a, t a ≤ κ * g a := fun a => by
    obtain ⟨m, ψ⟩ := a
    by_cases hm : m < N
    · rw [ht0 _ hm]
      exact mul_nonneg (zero_le_one.trans hκ1.le) (hg0 _).le
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ m by omega)
    by_cases hk : k < L
    · exact (div_le_iff₀ (hg0 _)).1 (hmax (k, ψ) (by simpa [F] using hk))
    · have hk1 : g ((k : ℤ), ψ) = 1 := hL k ψ (not_lt.1 hk)
      change t ((k : ℤ), ψ) ≤ κ * g ((k : ℤ), ψ)
      rw [hk1, mul_one]
      exact (unfinishedAbove_mem N _).2.trans hκ1.le
  have hgt : g (n₀, φ₀) < t (n₀, φ₀) := (one_lt_div (hg0 _)).1 hκ1
  obtain ⟨hn1, hn2⟩ := hmem n₀ φ₀ hgt
  have e1 : t (n₀, φ₀) ≤ κ * ∑ p, O.levelProb Q n₀ φ₀ p *
      someChild O.interiorMult g (n₀, φ₀) p := by
    rw [ht, unfinishedAbove_eq hN hn1, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (levelProb_nonneg _ _ _)
    exact someChild_le_mul (x := O.unfinishedAbove Q N) hκ1.le (fun a => (hg0 a).le)
      (fun a => (unfinishedAbove_mem N a).1) (fun a => (unfinishedAbove_mem N a).2) hg1 hle
      ((n₀ : ℤ), φ₀) p
  have e2 : t (n₀, φ₀) = κ * g (n₀, φ₀) := (div_mul_cancel₀ _ (hg0 _).ne').symm
  have e3 := mul_lt_mul_of_pos_left
    (h n₀ φ₀ hn1 hn2 (hgt.trans_le (unfinishedAbove_mem N _).2)) (zero_lt_one.trans hκ1)
  linarith

end OneCounterPattern

end PricedGrammars

end
