/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledStripWalk
public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Countable.TreeSystem
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity.Finset -- shake: keep (tactic)
import PricedGrammars.Countable.OneCounterLevelRows

/-!
# One-counter laws that survive by climbing

On a one-counter pattern with finitely many rules per level let the interior rows converge as the
level grows, at any rate. If on a nonempty set `C` of indices the limiting mean number of references
in `C` increases some positive `v` strictly, and an exponential `𝔷^n u(φ)`, `𝔷 < 1`, `u ≥ v`, is
increased by less than `v` is, then the law does not finish: `ε (v(φ) − 𝔷^{n−N} u(φ))⁺` is a lower
bound of the probability of not finishing from high levels.

## Main results

* `OneCounterPattern.not_isFinishing_of_tendsto_of_climb` — the statement.

## Modeling decisions

* The means over `C` are `KilledStripWalk.expMean`, at `𝔷 = 1` for `v`; references outside `C` are
  dropped.
* The increase of `𝔷^n u` may be negative: an exponential below one that the mean step decreases is
  the case of a drift to high levels.

## Scope

* A sufficient condition. No positive probability is asked of a production, and the skeleton need
  not be productive.

## Tags

one-counter pattern, finishing, survival, asymptotically homogeneous, drift
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology KilledStripWalk

namespace PricedGrammars

universe u v

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **Survival by climbing**: finitely many rules per level, interior rows converging to `q`. If
`0 < v ≤ u` on a nonempty set `C` of indices, and for some `0 < 𝔷 < 1` the limiting means over `C`
satisfy `E(1, v) > v` and `E(𝔷, u) − u < E(1, v) − v` on `C`, with
`E(𝔷, u)(φ) = Σ_p q(p) Σ_{ψ ∈ C} c_p(j, ψ) 𝔷^j u(ψ)`, the law does not finish. -/
theorem not_isFinishing_of_tendsto_of_climb [Finite Φ] {Q : (oneCounter O).ProperLaw}
    {q : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ φ p, Tendsto (fun i : ℕ => (Q.rows (i + O.nBd, φ)
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal) atTop (𝓝 (q φ p)))
    {C : Set Φ} (hC : C.Nonempty) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) {v u : Φ → ℝ}
    (hv : ∀ φ ∈ C, 0 < v φ) (hvu : ∀ φ ∈ C, v φ ≤ u φ)
    (h1 : ∀ φ ∈ C, v φ < expMean q O.interiorMult C 1 v φ)
    (h2 : ∀ φ ∈ C, expMean q O.interiorMult C z u φ - u φ <
      expMean q O.interiorMult C 1 v φ - v φ) :
    ¬ (oneCounter O).IsFinishing Q.rows := by
  classical
  have : Fintype Φ := Fintype.ofFinite Φ
  obtain ⟨bd, hbd⟩ := exists_degree_interiorMult_le O
  have hE : ∀ (y : ℝ) (x : Φ → ℝ) φ, Tendsto (fun n => expMean (O.levelProb Q n) O.interiorMult
      C y x φ) atTop (𝓝 (expMean q O.interiorMult C y x φ)) := fun y x φ =>
    tendsto_finsetSum _ fun p _ => (tendsto_levelProb (hlim φ p)).mul_const _
  -- one margin for all the indices
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ φ ∈ C, δ < expMean q O.interiorMult C 1 v φ - v φ) ∧
      ∀ φ ∈ C, δ < expMean q O.interiorMult C 1 v φ - v φ -
        (expMean q O.interiorMult C z u φ - u φ) := by
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ φ, φ ∈ C → δ < expMean q O.interiorMult C 1 v φ - v φ ∧
        δ < expMean q O.interiorMult C 1 v φ - v φ -
          (expMean q O.interiorMult C z u φ - u φ) := by
      refine eventually_all.2 fun φ => ?_
      by_cases hφ : φ ∈ C
      · have a1 := sub_pos.2 (h1 φ hφ)
        have a2 := sub_pos.2 (h2 φ hφ)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds a1),
          nhdsWithin_le_nhds (Iio_mem_nhds a2)] with δ b1 b2 _
        exact ⟨b1, b2⟩
      · exact Eventually.of_forall fun _ h => absurd h hφ
    obtain ⟨δ, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨δ, h5, fun φ hφ => (h4 φ hφ).1, fun φ hφ => (h4 φ hφ).2⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∀ φ, φ ∈ C →
      δ < expMean (O.levelProb Q n) O.interiorMult C 1 v φ - v φ ∧
      δ < expMean (O.levelProb Q n) O.interiorMult C 1 v φ - v φ -
        (expMean (O.levelProb Q n) O.interiorMult C z u φ - u φ) := by
    refine eventually_atTop.1 (eventually_all.2 fun φ => ?_)
    by_cases hφ : φ ∈ C
    · filter_upwards [((hE 1 v φ).sub_const (v φ)).eventually_const_lt (hδ1 φ hφ),
        (((hE 1 v φ).sub_const (v φ)).sub ((hE z u φ).sub_const (u φ))).eventually_const_lt
          (hδ2 φ hφ)] with n b1 b2 _
      exact ⟨b1, b2⟩
    · exact Eventually.of_forall fun _ h => absurd h hφ
  set N := max N₀ O.nBd with hN
  -- the size of the function
  set V := ∑ φ, |v φ| + 1 with hV
  have hV0 : 0 < V := by positivity
  have hvV : ∀ φ, v φ ≤ V := fun φ => by
    have := Finset.single_le_sum (f := fun φ => |v φ|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ φ)
    linarith [le_abs_self (v φ)]
  obtain ⟨ε, hε, hεV, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * V ≤ 1 ∧ ε * (bd * V) ^ 2 ≤ δ := by
    refine ⟨min (1 / V) (δ / ((bd * V) ^ 2 + 1)), by positivity, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hV0.le).trans
        (le_of_eq (by field_simp))
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (bd * V)]
  let f : ℤ × Φ → ℝ := fun a =>
    if a.2 ∈ C then ε * max (v a.2 - z ^ (a.1 - N) * u a.2) 0 else 0
  have hf0 : ∀ a, 0 ≤ f a := fun a => by
    simp only [f]
    split_ifs
    · positivity
    · exact le_rfl
  have hu0 : ∀ φ ∈ C, 0 < u φ := fun φ hφ => (hv φ hφ).trans_le (hvu φ hφ)
  have hfV : ∀ a, f a ≤ ε * V := fun a => by
    simp only [f]
    split_ifs with ha
    · refine mul_le_mul_of_nonneg_left (max_le ?_ hV0.le) hε.le
      have := mul_pos (zpow_pos hz0 (a.1 - N)) (hu0 _ ha)
      linarith [hvV a.2]
    · positivity
  have hfge : ∀ a : ℤ × Φ, (if a.2 ∈ C then ε * (v a.2 - z ^ (a.1 - N) * u a.2) else 0) ≤ f a :=
    fun a => by
      simp only [f]
      split_ifs
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
      · exact le_rfl
  refine not_isFinishing_of_add_sq_le (f := f) hf0 (fun a => (hfV a).trans hεV)
    (N := N) (le_max_right _ _) (fun n φ hn => ?_) hbd (fun n φ hn hpos => ?_) ?_
  · simp only [f]
    split_ifs with hφ
    · rw [max_eq_right, mul_zero]
      have h3 : 1 ≤ z ^ ((n : ℤ) - N) := by
        rw [← neg_sub, zpow_neg, ← inv_zpow]
        exact one_le_zpow₀ ((one_le_inv₀ hz0).2 hz1.le) (by omega)
      nlinarith [hvu φ hφ, hu0 φ hφ]
    · rfl
  · have hφ : φ ∈ C := by
      by_contra h
      simp only [f, if_neg h, lt_irrefl] at hpos
    refine ⟨1, ε * V, ?_, fun y _ => hfV _, ?_⟩
    · rw [← sum_levelProb (Q := Q) n φ]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => levelProb_nonneg _ _ _
    · obtain ⟨b1, b2⟩ := hN₀ n ((le_max_left _ _).trans hn) φ hφ
      set k := z ^ ((n : ℤ) - N) with hk
      have hk0 : 0 < k := zpow_pos hz0 _
      have hk1 : k ≤ 1 := by
        obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (n : ℤ) - N by omega)
        rw [hk, hi]
        exact (zpow_natCast z i).trans_le (pow_le_one₀ hz0.le hz1.le)
      have hfn : f (n, φ) = ε * (v φ - k * u φ) := by
        have h3 : 0 < max (v φ - k * u φ) 0 := by
          have : f (n, φ) = ε * max (v φ - k * u φ) 0 := if_pos hφ
          rw [this] at hpos
          exact (mul_pos_iff_of_pos_left hε).1 hpos
        have h4 : 0 < v φ - k * u φ := by
          by_contra h
          rw [max_eq_right (not_lt.1 h)] at h3
          exact lt_irrefl _ h3
        exact (if_pos hφ).trans (by rw [max_eq_left h4.le])
      have hsum : ε * (expMean (O.levelProb Q n) O.interiorMult C 1 v φ -
          k * expMean (O.levelProb Q n) O.interiorMult C z u φ) ≤
          ∑ y ∈ O.interiorRefs φ, O.refMean (O.levelProb Q n) φ y * f (n + y.1, y.2) := by
        rw [expMean_eq_sum_refMean, expMean_eq_sum_refMean, Finset.mul_sum,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hfge ((n : ℤ) + y.1, y.2))
          (refMean_nonneg (levelProb_nonneg (Q := Q) n) φ y))
        simp only
        split_ifs
        · rw [show (n : ℤ) + y.1 - N = (n : ℤ) - N + y.1 by ring, zpow_add₀ hz0.ne', one_zpow]
          ring
        · ring
      refine le_trans ?_ hsum
      rw [hfn]
      have hmain : δ ≤ (expMean (O.levelProb Q n) O.interiorMult C 1 v φ - v φ) -
          k * (expMean (O.levelProb Q n) O.interiorMult C z u φ - u φ) := by
        nlinarith
      have h5 : 1 * (bd * (ε * V)) ^ 2 = ε * (ε * (bd * V) ^ 2) := by ring
      rw [h5]
      nlinarith
  · -- the function is not zero far out
    obtain ⟨φ, hφ⟩ := hC
    have h3 : Tendsto (fun i : ℕ => z ^ i * u φ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz0.le hz1).mul_const (u φ)
    obtain ⟨i, hi⟩ := (h3.eventually_lt_const (hv φ hφ)).exists
    refine ⟨N + i, φ, ?_⟩
    simp only [f, if_pos hφ]
    rw [show ((N + i : ℕ) : ℤ) - N = i by push_cast; ring, zpow_natCast,
      max_eq_left (sub_pos.2 hi).le]
    exact (mul_pos hε (sub_pos.2 hi)).ne'

end OneCounterPattern

end PricedGrammars

end
