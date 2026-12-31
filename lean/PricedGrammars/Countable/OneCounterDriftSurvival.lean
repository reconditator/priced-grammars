/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterLevelRows
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# One-counter laws with a drift to high levels and corrections of order one over the level

On a one-counter pattern with one rule per level let the interior row at the level `n` be
`q + d/n + o(1/n)`, production by production, and let the limiting row `q` have mean number of
references one. Write `v` for its drift, the mean total shift of the references, and `D` for the
first-order term `Σ_p d(p)|p|` of the mean number of references. The mean step sends the power `n^r`
to `n^r (1 + (D + r v)/n + o(1/n))`. With `v > 0` the law does not finish where `D > v`; nor where
`D > 0` and the productions of two or more references have probability of order `1/n`. Where
`D + r v < 0` for some `r > 0`, the power `n^r` is superharmonic at high levels, and on a productive
pattern a strictly positive law finishes iff `ρ_loc ≤ 1`.

## Main definitions

* `OneCounterPattern.driftOf` — the drift of a family of interior weights.
* `OneCounterPattern.refsOf` — the mean number of references of a family of interior weights.

## Main results

* `OneCounterPattern.tendsto_mul_sum_refMean_rpow` — the mean step on a power of the level.
* `OneCounterPattern.not_isFinishing_of_drift_lt_firstOrder` — `v > 0` and `D > v`.
* `OneCounterPattern.not_isFinishing_of_firstOrder_pos_of_branching_le` — `v > 0`, `D > 0` and
  branching of probability of order `1/n`.
* `OneCounterPattern.isFinishing_iff_localRate_of_firstOrder_add_drift_neg` — `D + r v < 0` for some
  `r > 0`.

## Modeling decisions

* The first-order terms `d` are real numbers, one for each interior production.
* The lower bounds of the probability of not finishing are `a n^{−s}(1 − N/n)⁺` with `s = 1` and
  `s = 0`.

## Scope

* One rule per level.
* The case `0 ≤ D ≤ v` at a limiting row that branches is not treated here.

## Tags

one-counter pattern, finishing, survival, drift, first-order correction
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- **The mean number of references** `Σ_p r(p)|p|` of a family of interior weights. -/
def refsOf (O : OneCounterPattern.{u} Unit) (r : ∀ φ, O.InteriorProduction φ → ℝ) : ℝ :=
  ∑ p, r () p * ((O.interiorMult () p).degree : ℝ)

/-- **The drift** `Σ_p r(p) Σ_j c_p(j) j` of a family of interior weights. -/
def driftOf (O : OneCounterPattern.{u} Unit) (r : ∀ φ, O.InteriorProduction φ → ℝ) : ℝ :=
  ∑ p, r () p * ∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * y.1

/-- The mean number of references, summed over relative positions. -/
theorem refsOf_eq (r : ∀ φ, O.InteriorProduction φ → ℝ) :
    O.refsOf r = ∑ y ∈ O.interiorRefs (), O.refMean r () y := by
  have h := sum_mul_sum_support_eq_refMean (O := O) r () fun _ => 1
  simp only [mul_one] at h
  rw [← h, refsOf]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.degree_apply, Nat.cast_sum]

/-- The drift, summed over relative positions. -/
theorem driftOf_eq (r : ∀ φ, O.InteriorProduction φ → ℝ) :
    O.driftOf r = ∑ y ∈ O.interiorRefs (), O.refMean r () y * y.1 :=
  sum_mul_sum_support_eq_refMean r () fun y => (y.1 : ℝ)

/-- The mean numbers of references converge with their first-order terms. Here the interior row of
the index `φ` at the level `i + n_∂` is `q + d/i + o(1/i)`. -/
theorem tendsto_mul_refMean_sub {Φ : Type*} {O : OneCounterPattern.{u} Φ}
    {Q : (oneCounter O).ProperLaw} {q d : ∀ φ, O.InteriorProduction φ → ℝ} {φ : Φ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q φ p)) atTop (𝓝 (d φ p)))
    (y : ℤ × Φ) :
    Tendsto (fun n => O.refMean (O.levelProb Q n) φ y) atTop (𝓝 (O.refMean q φ y)) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (O.refMean (O.levelProb Q n) φ y - O.refMean q φ y)) atTop
        (𝓝 (O.refMean d φ y)) := by
  refine ⟨tendsto_finsetSum _ fun p _ => (tendsto_mul_levelProb_sub (hlim p)).1.mul_const _, ?_⟩
  refine (tendsto_finsetSum Finset.univ fun p _ => (tendsto_mul_levelProb_sub (hlim p)).2.mul_const
    (O.interiorMult φ p y : ℝ)).congr fun n => ?_
  simp only [refMean]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `n((1 + j/n)^r − 1) → r j`. -/
theorem tendsto_mul_one_add_div_rpow_sub (j r : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((1 + j / n) ^ r - 1)) atTop (𝓝 (r * j)) := by
  have h1 : HasDerivAt (fun s : ℝ => (1 + j * s) ^ r) (r * j) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => 1 + j * s) j 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul j).const_add 1
    refine (h2.rpow_const (p := r) (Or.inl (by simp))).congr_deriv ?_
    simp [mul_comm]
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h5 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat,
      (eventually_gt_atTop 0).mono fun n hn => by
        have : (n : ℝ) ≠ 0 := by positivity
        exact inv_ne_zero this⟩
  refine (h4.comp h5).congr fun n => ?_
  simp [div_eq_mul_inv]

/-- **The mean step on a power of the level**: with limiting mean number of references one,
`n (Σ_y E_n(c(y)) (1 + j/n)^r − 1) → D + r v`, with `D = Σ_p d(p)|p|` and `v` the drift of `q`. Here
there is one rule per level and the interior row at the level `i + n_∂` is `q + d/i + o(1/i)`. -/
theorem tendsto_mul_sum_refMean_rpow {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (r : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑ y ∈ O.interiorRefs (),
      O.refMean (O.levelProb Q n) () y * (1 + (y.1 : ℝ) / n) ^ r - 1)) atTop
      (𝓝 (O.refsOf d + r * O.driftOf q)) := by
  have hpow : ∀ j : ℝ, Tendsto (fun n : ℕ => (1 + j / n) ^ r) atTop (𝓝 1) := fun j => by
    have h2 : Tendsto (fun n : ℕ => 1 + j / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat j).const_add 1
    simpa using h2.rpow_const (p := r) (Or.inl one_ne_zero)
  have h2 := tendsto_finsetSum (O.interiorRefs ()) fun y _ =>
    ((tendsto_mul_refMean_sub hlim y).2.mul (hpow y.1)).add
      ((tendsto_mul_one_add_div_rpow_sub y.1 r).const_mul (O.refMean q () y))
  have h3 : ∑ y ∈ O.interiorRefs (), (O.refMean d () y * 1 + O.refMean q () y * (r * y.1)) =
      O.refsOf d + r * O.driftOf q := by
    rw [refsOf_eq, driftOf_eq, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3] at h2
  refine h2.congr fun n => ?_
  have h4 : ∑ y ∈ O.interiorRefs (), O.refMean q () y = 1 := by rw [← refsOf_eq, h1]
  calc _ = (n : ℝ) * (∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y *
        (1 + (y.1 : ℝ) / n) ^ r - ∑ y ∈ O.interiorRefs (), O.refMean q () y) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h4]

/-- One number bounds the shifts of the interior references. -/
theorem exists_abs_shift_le (O : OneCounterPattern.{u} Unit) :
    ∃ J : ℕ, 0 < J ∧ ∀ y ∈ O.interiorRefs (), |y.1| ≤ J := by
  obtain ⟨J, hJ⟩ := exists_abs_displacement_le O.interiorMult
  refine ⟨J + 1, Nat.succ_pos _, fun y hy => ?_⟩
  obtain ⟨p, hp⟩ := mem_interiorRefs.1 hy
  have := hJ () p y hp
  push_cast
  omega

/-- **A test function cut off at a level**: for real numbers `a ≥ 0` and `s` and a natural number
`N`, there is a function `F` on the integers, zero up to `N` and equal to `a(n^{-s} - N n^{-s-1})`
above `N`, with `F ≥ 0`, with `a(n^{-s} - N n^{-s-1}) ≤ F(n) ≤ a n^{-s}` at every positive `n`,
and positive above `N` when `a > 0`. -/
private theorem exists_eq_zero_below_and_eq_rpow_sub_above {a : ℝ} (ha : 0 ≤ a) (s : ℝ) (N : ℕ) :
    ∃ F : ℤ → ℝ, (∀ n, 0 ≤ F n) ∧ (∀ n : ℤ, 0 < (n : ℝ) → F n ≤ a * (n : ℝ) ^ (-s)) ∧
      (∀ n : ℤ, 0 < (n : ℝ) → a * ((n : ℝ) ^ (-s) - N * (n : ℝ) ^ (-s - 1)) ≤ F n) ∧
      (∀ n : ℤ, n ≤ N → F n = 0) ∧
      ∀ n : ℤ, (N : ℤ) < n →
        F n = a * ((n : ℝ) ^ (-s) - N * (n : ℝ) ^ (-s - 1)) ∧ (0 < a → 0 < F n) := by
  let g : ℝ → ℝ := fun x => x ^ (-s) - N * x ^ (-s - 1)
  let F : ℤ → ℝ := fun n => if n ≤ N then 0 else a * g n
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hg : ∀ x : ℝ, 0 < x → g x = x ^ (-s) * (1 - N / x) := fun x hx => by
    simp only [g]
    rw [Real.rpow_sub_one hx.ne']
    ring
  have hgpos : ∀ x : ℝ, N < x → 0 < g x := fun x hx => by
    have hx0 := hNr.trans_lt hx
    rw [hg x hx0]
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (sub_pos.2 ((div_lt_one hx0).2 hx))
  have hgle : ∀ x : ℝ, 0 < x → g x ≤ x ^ (-s) := fun x hx => by
    rw [hg x hx]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _)
      (sub_le_self _ (div_nonneg hNr hx.le))
  have hF : ∀ n : ℤ, (N : ℤ) < n → F n = a * g n := fun n hn => if_neg (not_le.2 hn)
  refine ⟨F, fun n => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => if_pos hn,
    fun n hn => ⟨hF n hn, fun ha0 => ?_⟩⟩
  · simp only [F]
    split_ifs with hb
    · exact le_rfl
    · exact mul_nonneg ha (hgpos _ (by exact_mod_cast not_le.1 hb)).le
  · simp only [F]
    split_ifs
    · exact mul_nonneg ha (Real.rpow_nonneg hn.le _)
    · exact mul_le_mul_of_nonneg_left (hgle _ hn) ha
  · change a * g n ≤ F n
    simp only [F]
    split_ifs with h
    · refine mul_nonpos_of_nonneg_of_nonpos ha ?_
      rw [hg _ hn]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hn.le _) ?_
      rw [sub_nonpos, one_le_div hn]
      exact_mod_cast h
    · exact le_rfl
  · rw [hF n hn]
    exact mul_pos ha0 (hgpos _ (by exact_mod_cast hn))

/-- **Survival against a drift, a power of the level as size**: limiting mean number of references
one, drift `v > 0`, `s ≥ 0` with `D > s v`, and the productions of two or more references of
probability at most `B n^{s−1}` at high levels. The law does not finish. Here there is one rule per
level, the interior row at the level `i + n_∂` is `q + d/i + o(1/i)` and `D = Σ_p d(p)|p|`. -/
theorem not_isFinishing_of_mul_drift_lt_firstOrder {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) {s : ℝ} (hs : 0 ≤ s)
    (hD : s * O.driftOf q < O.refsOf d) {B : ℝ}
    (hB : ∀ᶠ n : ℕ in atTop, ∑ p with 1 < (O.interiorMult () p).degree, O.levelProb Q n () p ≤
      B * (n : ℝ) ^ (s - 1)) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  obtain ⟨bd, hbd⟩ := exists_degree_interiorMult_le O
  obtain ⟨J, hJ0, hJ⟩ := exists_abs_shift_le O
  set D := O.refsOf d with hDdef
  set v := O.driftOf q with hvdef
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < D - s * v ∧ δ < v := by
    obtain ⟨δ, h2, h3⟩ := exists_between (lt_min (sub_pos.2 hD) hv)
    exact ⟨δ, h2, h3.trans_le (min_le_left _ _), h3.trans_le (min_le_right _ _)⟩
  -- the two powers
  let E : ℝ → ℕ → ℝ := fun r n => ∑ y ∈ O.interiorRefs (),
    O.refMean (O.levelProb Q n) () y * (1 + (y.1 : ℝ) / n) ^ r
  have e1 : Tendsto (fun n : ℕ => (n : ℝ) * (E (-s) n - 1)) atTop (𝓝 (D + -s * v)) :=
    tendsto_mul_sum_refMean_rpow hlim h1 (-s)
  have e2 : Tendsto (fun n : ℕ => (n : ℝ) * (E (-s - 1) n - 1)) atTop (𝓝 (D + (-s - 1) * v)) :=
    tendsto_mul_sum_refMean_rpow hlim h1 (-s - 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hB.and
    ((e1.eventually_const_lt (show δ < D + -s * v by linarith)).and
      ((e1.sub e2).eventually_const_lt (show δ < D + -s * v - (D + (-s - 1) * v) by linarith))))
  set N := max (max N₀ O.nBd) (2 * J) with hN
  have hNJ : 2 * J ≤ N := le_max_right _ _
  have hN1 : 1 ≤ N := by omega
  set B' := |B| * (bd * 2 ^ s) ^ 2 + 1 with hB'
  have hB'0 : 0 < B' := by positivity
  obtain ⟨a, ha0, ha1, haδ⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a * B' ≤ δ :=
    ⟨min 1 (δ / B'), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hB'0.le).trans (by
        rw [div_mul_cancel₀ _ hB'0.ne'])⟩
  -- the function
  obtain ⟨F, hF0, hFle, hFge, hFzero, hFhigh⟩ :=
    exists_eq_zero_below_and_eq_rpow_sub_above ha0.le s N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  let f : ℤ × Unit → ℝ := fun b => F b.1
  refine not_isFinishing_of_add_sq_le (f := f) (fun b => hF0 b.1) (fun b => ?_) (N := N)
    ((le_max_right _ _).trans (le_max_left _ _)) (fun n φ hn => hFzero _ (by
      simp only; exact_mod_cast hn.le)) hbd (fun n φ hn hpos => ?_) ⟨N + 1, (), ?_⟩
  · by_cases hb : b.1 ≤ N
    · rw [show f b = 0 from hFzero _ hb]
      exact zero_le_one
    · have hb1 : (1 : ℝ) ≤ b.1 := by
        have : (1 : ℤ) ≤ b.1 := by omega
        exact_mod_cast this
      refine (hFle b.1 (by linarith)).trans ?_
      have := Real.rpow_le_one_of_one_le_of_nonpos hb1 (neg_nonpos.2 hs)
      nlinarith [Real.rpow_nonneg (zero_le_one.trans hb1) (-s)]
  · obtain ⟨⟩ := φ
    obtain ⟨c0, c1, c2⟩ := hN₀ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    have hNn : N < n := by
      by_contra h
      have : f ((n : ℤ), ()) = 0 := hFzero _ (by omega)
      rw [this] at hpos
      exact lt_irrefl _ hpos
    have hn0 : (0 : ℝ) < n := hNr.trans (by exact_mod_cast hNn)
    -- the references stay above half the level
    have hhalf : ∀ y ∈ O.interiorRefs (), (n : ℝ) / 2 ≤ ((n : ℤ) + y.1 : ℤ) := fun y hy => by
      have h2 := (abs_le.1 (hJ y hy)).1
      have h3 : (n : ℤ) ≤ 2 * ((n : ℤ) + y.1) := by omega
      have h4 : (n : ℝ) ≤ 2 * (((n : ℤ) + y.1 : ℤ) : ℝ) := by exact_mod_cast h3
      linarith
    refine ⟨B * (n : ℝ) ^ (s - 1), a * (2 ^ s * (n : ℝ) ^ (-s)), c0, fun y hy => ?_, ?_⟩
    · have h2 := hhalf y hy
      refine (hFle _ (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ ha0.le)
      calc (((n : ℤ) + y.1 : ℤ) : ℝ) ^ (-s) ≤ ((n : ℝ) / 2) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.2 hs)
        _ = 2 ^ s * (n : ℝ) ^ (-s) := by
            rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            field_simp
    · -- the mean of the function over the references
      set t := (N : ℝ) / n with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hNn.le)
      have hns : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos hn0 _
      have hsum : a * ((n : ℝ) ^ (-s) * (E (-s) n - t * E (-s - 1) n)) ≤
          ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y * f (n + y.1, y.2) := by
        simp only [E]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        have h2 := hhalf y hy
        have h3 : 0 < (((n : ℤ) + y.1 : ℤ) : ℝ) := by linarith
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hFge _ h3)
          (refMean_nonneg (levelProb_nonneg (Q := Q) n) () y))
        have h4 : (((n : ℤ) + y.1 : ℤ) : ℝ) = n * (1 + (y.1 : ℝ) / n) := by
          push_cast
          field_simp
        have h5 : 0 ≤ 1 + (y.1 : ℝ) / n := by
          rw [h4] at h3
          exact (pos_of_mul_pos_right h3 hn0.le).le
        rw [h4, Real.mul_rpow hn0.le h5, Real.mul_rpow hn0.le h5, Real.rpow_sub_one hn0.ne']
        ring
      refine le_trans ?_ hsum
      have hfn : f (n, ()) = a * ((n : ℝ) ^ (-s) * (1 - t)) := by
        rw [show f ((n : ℤ), ()) = _ from (hFhigh _ (by omega)).1, Int.cast_natCast,
          Real.rpow_sub_one hn0.ne', ht]
        ring
      have hE : δ / n ≤ (E (-s) n - 1) - t * (E (-s - 1) n - 1) := by
        rw [div_le_iff₀ hn0]
        nlinarith
      have hquad : B * (n : ℝ) ^ (s - 1) * (bd * (a * (2 ^ s * (n : ℝ) ^ (-s)))) ^ 2 ≤
          a * ((n : ℝ) ^ (-s) * (δ / n)) := by
        have h6 : (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-s)) = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_add hn0, show s - 1 + -s = -1 by ring, Real.rpow_neg_one]
        calc B * (n : ℝ) ^ (s - 1) * (bd * (a * (2 ^ s * (n : ℝ) ^ (-s)))) ^ 2 =
            a * (n : ℝ) ^ (-s) * ((n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-s))) *
              (a * (B * (bd * 2 ^ s) ^ 2)) := by ring
          _ ≤ a * (n : ℝ) ^ (-s) * (n : ℝ)⁻¹ * δ := by
              rw [h6]
              refine mul_le_mul_of_nonneg_left (le_trans ?_ haδ) (by positivity)
              refine mul_le_mul_of_nonneg_left ?_ ha0.le
              rw [hB']
              nlinarith [le_abs_self B, sq_nonneg (bd * (2 : ℝ) ^ s)]
          _ = _ := by ring
      rw [hfn]
      have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hns.le) ha0.le
      nlinarith
  · exact ((hFhigh _ (by omega)).2 ha0).ne'

/-- **A first-order term above the drift: the law does not finish.** One rule per level, any law
whose interior row at the level `i + n_∂` is `q + d/i + o(1/i)`, with `Σ_p q(p)|p| = 1`, drift
`v = Σ_p q(p) Σ_j c_p(j) j > 0` and `Σ_p d(p)|p| > v`. -/
theorem not_isFinishing_of_drift_lt_firstOrder {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) (hD : O.driftOf q < O.refsOf d) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  refine not_isFinishing_of_mul_drift_lt_firstOrder hlim h1 hv zero_le_one (by rwa [one_mul])
    (B := 1) (Eventually.of_forall fun n => ?_)
  rw [sub_self, Real.rpow_zero, mul_one, ← sum_levelProb (Q := Q) n ()]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => levelProb_nonneg _ _ _

/-- **A positive first-order term at a limiting row that does not branch: the law does not
finish.** One rule per level, interior rows `q + d/i + o(1/i)`, `Σ_p q(p)|p| = 1`, drift `v > 0`,
every production of two or more references of limiting probability zero, and `Σ_p d(p)|p| > 0`. -/
theorem not_isFinishing_of_firstOrder_pos_of_branching_le
    {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q)
    (hq : ∀ p, 1 < (O.interiorMult () p).degree → q () p = 0) (hD : 0 < O.refsOf d) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  set b := ∑ p with 1 < (O.interiorMult () p).degree, d () p with hb
  refine not_isFinishing_of_mul_drift_lt_firstOrder hlim h1 hv le_rfl (by rwa [zero_mul])
    (B := b + 1) ?_
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ∑ p with 1 < (O.interiorMult () p).degree,
      O.levelProb Q n () p) atTop (𝓝 b) := by
    refine (tendsto_finsetSum _ fun p _ => (tendsto_mul_levelProb_sub (hlim p)).2).congr
      fun n => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [hq p (Finset.mem_filter.1 hp).2, sub_zero]
  filter_upwards [h2.eventually_lt_const (lt_add_one b), eventually_gt_atTop 0] with n hn hn0
  have : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ this, mul_comm]
  exact hn.le

/-- **A superharmonic power of the level**: one rule per level, productive pattern, strictly
positive law with interior rows `q + d/i + o(1/i)`, `Σ_p q(p)|p| = 1`. If `Σ_p d(p)|p| + r v < 0`
for some `r > 0`, `v` the drift of `q`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_firstOrder_add_drift_neg (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) {r : ℝ} (hr : 0 < r) (hD : O.refsOf d + r * O.driftOf q < 0) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  obtain ⟨J, hJ0, hJ⟩ := exists_abs_shift_le O
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_mul_sum_refMean_rpow hlim h1 r).eventually_lt_const hD)
  set N := max (max N₀ O.nBd) (2 * J) with hN
  have hNJ : 2 * J ≤ N := le_max_right _ _
  refine isFinishing_iff_localRate_of_sum_refMean_le hG hpos
    (W := fun b => |(b.1 : ℝ)| ^ r) (fun b => Real.rpow_nonneg (abs_nonneg _) _) (N := N)
    ((le_max_right _ _).trans (le_max_left _ _)) (fun n φ hn => ?_) (fun x => ?_)
    fun n φ hn => ?_
  · have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact Real.rpow_pos_of_pos this _
  · obtain ⟨M, hM⟩ := eventually_atTop.1
      (((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop x)
    exact ⟨M, fun n φ hn => by simpa using hM n hn⟩
  · obtain ⟨⟩ := φ
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h2 := hN₀ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    have h3 : ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y *
        (1 + (y.1 : ℝ) / n) ^ r ≤ 1 := by
      have := neg_of_mul_neg_right h2 hn0.le
      linarith
    simp only [Int.cast_natCast, Nat.abs_cast]
    calc _ = (n : ℝ) ^ r * ∑ y ∈ O.interiorRefs (), O.refMean (O.levelProb Q n) () y *
          (1 + (y.1 : ℝ) / n) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have h4 := (abs_le.1 (hJ y hy)).1
          have h5 : (0 : ℝ) < ((n : ℤ) + y.1 : ℤ) := by
            exact_mod_cast (show (0 : ℤ) < (n : ℤ) + y.1 by omega)
          have h6 : (((n : ℤ) + y.1 : ℤ) : ℝ) = n * (1 + (y.1 : ℝ) / n) := by
            push_cast
            field_simp
          rw [abs_of_pos h5]
          rw [h6] at h5 ⊢
          rw [Real.mul_rpow hn0.le (pos_of_mul_pos_right h5 hn0.le).le]
          ring
      _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hn0.le _) h3

end OneCounterPattern

end PricedGrammars

end
