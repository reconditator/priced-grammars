/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterDriftSurvival
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PricedGrammars.Countable.OneCounterFirstOrderFinishing
import PricedGrammars.Countable.OneCounterReciprocalBound

/-!
# Finishing against a drift to high levels

On a productive one-counter pattern with one rule per level let the interior row at the level `n` of
a strictly positive law be `q + d/n + o(1/n)`, let `q` have mean number of references one, drift
`v > 0` and a production of two or more references. Let `D = Σ_p d(p)|p|`. If `D < v` the
probability of never coming down to the low levels is zero and the law finishes iff `ρ_loc ≤ 1`; if
`D > v` it does not finish. At `D = v`, with a power rate `d/n + O(n^{−1−s})`, the law finishes iff
`ρ_loc ≤ 1`.

## Main results

* `OneCounterPattern.exists_unfinishedAbove_eq_zero` — the unfinished mass vanishes when a
  family of functions `u_L`, growing with `L`, meets the conditions of the bound `1/u`.
* `OneCounterPattern.isFinishing_iff_localRate_of_firstOrder_lt_drift` — the criterion at `D < v`.
* `OneCounterPattern.isFinishing_iff_localRate_of_firstOrder_eq_drift` — the criterion at `D = v`
  with a power rate.
* `OneCounterPattern.isFinishing_iff_firstOrder_lt_drift` — at `D ≠ v` the law finishes iff `D < v`
  and `ρ_loc ≤ 1`.
* `OneCounterPattern.isFinishing_iff_firstOrder_le_drift` — with a power rate the law finishes iff
  `D ≤ v` and `ρ_loc ≤ 1`.
* `OneCounterPattern.isFinishing_iff_firstOrder_neg_of_not_branching` — at positive drift, a
  limiting row that does not branch and `D ≠ 0`, the law finishes iff `D < 0` and `ρ_loc ≤ 1`.
* `OneCounterPattern.isFinishing_iff_firstOrder_neg_of_drift_zero` — at drift zero, a limiting row
  with a reference at a shift other than zero and `D ≠ 0`, the law finishes iff `D < 0` and
  `ρ_loc ≤ 1`.

## Modeling decisions

* The bounds are `1/u_L(n)` with `u_L(n) = κ n ((L/n)^s − 1)` at `D < v`, and
  `u_L(n) = κ (n − M n^{1−s}) log(L/n)` at `D = v`; both tend to infinity with `L`.

## Scope

* One rule per level and drift at least zero.
* `D = 0` is not treated at drift zero, nor at a limiting row that does not branch.

## Tags

one-counter pattern, finishing, drift, first-order correction, branching, local rate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter Topology Asymptotics KilledStripWalk

/-- `(1 + σ)^r` is within `σ²` of `1 + rσ`, for `0 ≤ r ≤ 1` and `|σ| ≤ 1/2`. -/
theorem Real.abs_one_add_rpow_sub_le {r σ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hσ : |σ| ≤ 1 / 2) :
    |(1 + σ) ^ r - (1 + r * σ)| ≤ σ ^ 2 := by
  have h1 := abs_le.1 hσ
  have h2 : 0 < 1 + σ := by linarith
  have h3 : (1 + σ) ^ r ≤ 1 + r * σ :=
    rpow_one_add_le_one_add_mul_self (by linarith) hr0 hr1
  have h4 : (1 + σ) ^ (1 - r) ≤ 1 + (1 - r) * σ :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have h5 : (1 + σ) ^ r * (1 + σ) ^ (1 - r) = 1 + σ := by
    rw [← Real.rpow_add h2, add_sub_cancel, Real.rpow_one]
  have h6 : 0 ≤ (1 + σ) ^ r := Real.rpow_nonneg h2.le _
  have h7 : 1 + σ ≤ (1 + σ) ^ r * (1 + (1 - r) * σ) :=
    h5.symm.trans_le (mul_le_mul_of_nonneg_left h4 h6)
  have h8 : 0 < 1 + (1 - r) * σ := by nlinarith
  have h9 : 1 + r * σ - σ ^ 2 ≤ (1 + σ) ^ r := by
    refine le_of_mul_le_mul_right (le_trans ?_ h7) h8
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1), sq_nonneg σ,
      mul_nonneg (mul_nonneg hr0 (sq_nonneg σ)) (show 0 ≤ 1 + σ by linarith),
      mul_nonneg (sq_nonneg σ) (mul_nonneg (sub_nonneg.2 hr1) h2.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg σ)) (show 0 ≤ 1 + σ by linarith)]
  rw [abs_le]
  constructor <;> linarith

/-- `log(1 + σ)` is within `2σ²` of `σ`, for `|σ| ≤ 1/2`. -/
theorem Real.abs_log_one_add_sub_le {σ : ℝ} (hσ : |σ| ≤ 1 / 2) :
    |Real.log (1 + σ) - σ| ≤ 2 * σ ^ 2 := by
  have h1 := abs_le.1 hσ
  have h2 : 0 < 1 + σ := by linarith
  have h3 := Real.log_le_sub_one_of_pos h2
  have h4 := Real.one_sub_inv_le_log_of_pos h2
  have h5 : σ - 2 * σ ^ 2 ≤ 1 - (1 + σ)⁻¹ := by
    have : 1 - (1 + σ)⁻¹ = σ / (1 + σ) := by field_simp; ring
    rw [this, le_div_iff₀ h2]
    nlinarith [mul_nonneg (sq_nonneg σ) (show 0 ≤ 1 + 2 * σ by linarith)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg σ]

/-- The product `((1 + σ) − m(1 + σ)^r)(ℓ − log(1 + σ))` is within `5σ²(ℓ + 1)` of its linear part
in `σ`, for `0 ≤ r ≤ 1`, `0 ≤ m ≤ 1/2`, `ℓ ≥ 0` and `|σ| ≤ 1/2`. -/
theorem Real.abs_sub_mul_rpow_mul_log_sub_le {r m ℓ σ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hm : 0 ≤ m)
    (hm2' : m ≤ 1 / 2) (hℓ : 0 ≤ ℓ) (hσ1 : |σ| ≤ 1 / 2) :
    |((1 + σ) - m * (1 + σ) ^ r) * (ℓ - Real.log (1 + σ)) -
      ((1 - m) * ℓ + σ * ((1 - r * m) * ℓ - (1 - m)))| ≤ 5 * σ ^ 2 * (ℓ + 1) := by
  set A' := 1 - r * m with hA'
  have hA'0 : 0 ≤ A' := by nlinarith
  have hA'1 : A' ≤ 1 := by nlinarith
  set E₁ := (1 + σ) ^ r - (1 + r * σ) with hE₁
  set E₂ := Real.log (1 + σ) - σ with hE₂
  have h4 : |E₁| ≤ σ ^ 2 := Real.abs_one_add_rpow_sub_le hr0 hr1 hσ1
  have h5 : |E₂| ≤ 2 * σ ^ 2 := Real.abs_log_one_add_sub_le hσ1
  have h6 : ((1 + σ) - m * (1 + σ) ^ r) * (ℓ - Real.log (1 + σ)) -
      ((1 - m) * ℓ + σ * (A' * ℓ - (1 - m))) =
        -m * E₁ * ℓ + m * E₁ * σ + m * E₁ * E₂ - σ * A' * σ - σ * A' * E₂ - (1 - m) * E₂ := by
    simp only [hE₁, hE₂, hA']
    ring
  have hm1 : |m| ≤ 1 / 2 := by rwa [abs_of_nonneg hm]
  have hA'2 : |A'| ≤ 1 := by rwa [abs_of_nonneg hA'0]
  have hm2 : |1 - m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hq0 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hq1 : σ ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.1 hσ1).1 (abs_le.1 hσ1).2
    linarith
  have g0 : |m * E₁| ≤ 1 / 2 * σ ^ 2 := by
    rw [abs_mul]; exact mul_le_mul hm1 h4 (abs_nonneg _) (by norm_num)
  have g1 : |-m * E₁ * ℓ| ≤ 1 / 2 * σ ^ 2 * ℓ := by
    rw [abs_mul, neg_mul, abs_neg, abs_of_nonneg hℓ]
    exact mul_le_mul_of_nonneg_right g0 hℓ
  have g2 : |m * E₁ * σ| ≤ 1 / 2 * σ ^ 2 * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul g0 hσ1 (abs_nonneg _) (by positivity)
  have g3 : |m * E₁ * E₂| ≤ 1 / 2 * σ ^ 2 * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul g0 (h5.trans (by linarith)) (abs_nonneg _) (by positivity)
  have g4 : |σ * A' * σ| ≤ σ ^ 2 := by
    rw [show σ * A' * σ = A' * σ ^ 2 by ring, abs_mul, abs_of_nonneg hq0]
    exact mul_le_of_le_one_left hq0 hA'2
  have g5 : |σ * A' * E₂| ≤ 1 / 2 * 1 * (2 * σ ^ 2) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hσ1 hA'2 (abs_nonneg _) (by norm_num)) h5 (abs_nonneg _)
      (by norm_num)
  have g6 : |(1 - m) * E₂| ≤ 1 * (2 * σ ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hm2 h5 (abs_nonneg _) (by norm_num)
  have g7 : |-m * E₁ * ℓ + m * E₁ * σ + m * E₁ * E₂ - σ * A' * σ - σ * A' * E₂ -
        (1 - m) * E₂| ≤ 5 * σ ^ 2 * (ℓ + 1) := by
    have := mul_nonneg hq0 hℓ
    rw [abs_le] at *
    constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2, g4.1, g4.2, g5.1, g5.2,
      g6.1, g6.2]
  rw [h6]
  exact g7

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- **The unfinished mass vanishes**: one rule per level, a production `p₀` of two or more
references and of probability at least `ρ > 0` at high levels. Let `w_L`, `L ∈ ℕ`, be functions of
the level, not positive from `L` on, with `w_L(n) → ∞` as `L → ∞`. At every high level `n` with
`w_L(n) > 0` let `w_L(n + j)` be within `C R/n` of `w_L(n) + j w'` at the references, `|w'| ≤ R`,
`R ≥ 1`, with `n R ≤ 4 w_L(n)` where `R ≥ 2`, and `(S₀ − 1) w_L(n) − S₁ w' ≤ C − η_n R`,
`n η_n → ∞`, where `S₀` is the mean number of references and `S₁` the drift of the row at the level
`n`. Let also `C ≥ 0`, and `S₀ ≤ 2` at every high level. Then above some level the unfinished mass
is zero. -/
theorem exists_unfinishedAbove_eq_zero {p₀ : O.InteriorProduction ()}
    (hp₀ : 1 < (O.interiorMult () p₀).degree) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ∀ᶠ n : ℕ in atTop, ρ ≤ O.levelProb Q n () p₀)
    (hS2 : ∀ᶠ n : ℕ in atTop, O.refsOf (O.levelProb Q n) ≤ 2) {C : ℝ} (hC : 0 ≤ C)
    {η : ℕ → ℝ} (hη : Tendsto (fun n : ℕ => (n : ℝ) * η n) atTop atTop) (w : ℕ → ℤ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, Tendsto (fun L => w L n) atTop atTop ∧ (∀ L ≤ n, w L n ≤ 0) ∧
      ∀ L, 0 < w L n → ∃ w₁ R : ℝ, 1 ≤ R ∧ |w₁| ≤ R ∧
        (∀ y ∈ O.interiorRefs (), |w L (n + y.1) - (w L n + y.1 * w₁)| ≤ C * R / n) ∧
        (2 ≤ R → n * R ≤ 4 * w L n) ∧
        (O.refsOf (O.levelProb Q n) - 1) * w L n - O.driftOf (O.levelProb Q n) * w₁ ≤
          C - η n * R) :
    ∃ N : ℕ, O.nBd ≤ N ∧ ∀ (n : ℕ) φ, N ≤ n → O.unfinishedAbove Q N (n, φ) = 0 := by
  obtain ⟨J₀, -, hJ₀⟩ := exists_abs_shift_le O
  have hJ : ∀ y ∈ O.interiorRefs (), |(y.1 : ℝ)| ≤ (J₀ : ℝ) := fun y hy => by
    exact_mod_cast hJ₀ y hy
  have hJ0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  set A := (J₀ : ℝ) + C with hA
  have hA0 : 0 ≤ A := add_nonneg hJ0 hC
  obtain ⟨κ, hκ, hκ1, hκQ, hκρ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 4 * κ * A ≤ 1 ∧
      κ * (C + 16 * A ^ 2) < 4 / 9 * ρ := by
    have h1 : ∀ B : ℝ, Tendsto (fun κ : ℝ => κ * B) (𝓝[>] 0) (𝓝 0) := fun B => by
      have : Tendsto (fun κ : ℝ => κ * B) (𝓝 0) (𝓝 (0 * B)) := tendsto_id.mul_const B
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨κ, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := ((((h1 1).eventually_lt_const one_pos).and
      ((h1 (4 * A)).eventually_lt_const one_pos)).and
        ((h1 (C + 16 * A ^ 2)).eventually_lt_const
          (show (0 : ℝ) < 4 / 9 * ρ by positivity))).and self_mem_nhdsWithin |>.exists
    exact ⟨κ, a4, by linarith, by linarith, a3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((h.and (hρ'.and hS2)).and
    ((hη.eventually_ge_atTop (2 * C + 16 * A ^ 2)).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * A + 1))))
  set N := max N₀ O.nBd with hN
  refine ⟨N, le_max_right _ _, fun n φ hn => ?_⟩
  obtain ⟨⟩ := φ
  have hNN : ∀ m, N ≤ m → N₀ ≤ m := fun m hm => (le_max_left _ _).trans hm
  have hbound : ∀ L, 1 < κ * w L n → O.unfinishedAbove Q N (n, ()) ≤ (κ * w L n)⁻¹ := fun L => by
    refine unfinishedAbove_le_inv (u := fun y => κ * w L y) (L := max L N) (le_max_right _ _) hp₀ hJ
      (fun m hm => ?_) (fun m hm hu => ?_) n
    · have := ((hN₀ m (hNN m ((le_max_right _ _).trans hm))).1.1.2.1) L
        ((le_max_left _ _).trans hm)
      nlinarith
    · obtain ⟨⟨⟨-, -, h1⟩, h2, h3⟩, h4, h5⟩ := hN₀ m (hNN m hm)
      have hm0 : (0 : ℝ) < m := by linarith
      have hw : 0 < w L m := (mul_pos_iff_of_pos_left hκ).1 (zero_lt_one.trans hu)
      obtain ⟨w₁, R, c1, c2, c3, c4, c5⟩ := h1 L hw
      have hstep := step_bounds (n := m) (U := κ * w L m) (u₁ := κ * w₁)
        (e := κ * (C * R / m)) (R := R) (C := C) (J := J₀) (ητ := η m) (κ := κ)
        (S0 := O.refsOf (O.levelProb Q m))
        (I := (O.refsOf (O.levelProb Q m) - 1) * (κ * w L m) -
          O.driftOf (O.levelProb Q m) * (κ * w₁)) (ρ := 4 / 9 * ρ) hJ0 hC hκ hκ1 hu c1
        (by rw [abs_mul, abs_of_pos hκ]; exact mul_le_mul_of_nonneg_left c2 hκ.le)
        (by positivity) le_rfl (fun h => by nlinarith [c4 h]) h3
        (by nlinarith [mul_le_mul_of_nonneg_left c5 hκ.le]) h5
        (by rw [div_le_iff₀ hm0]; linarith) hκQ hκρ
      refine ⟨κ * w₁, κ * (C * R / m), ρ, by positivity, h2, fun y hy => ?_, hstep.1, hstep.2⟩
      rw [show κ * w L (m + y.1) - (κ * w L m + y.1 * (κ * w₁)) =
        κ * (w L (m + y.1) - (w L m + y.1 * w₁)) by ring, abs_mul, abs_of_pos hκ]
      exact mul_le_mul_of_nonneg_left (c3 y hy) hκ.le
  have hT : Tendsto (fun L => κ * w L n) atTop atTop :=
    (hN₀ n (hNN n hn)).1.1.1.const_mul_atTop hκ
  refine le_antisymm ?_ (unfinishedAbove_mem N _).1
  exact ge_of_tendsto hT.inv_tendsto_atTop
    ((hT.eventually_gt_atTop 1).mono fun L hL => hbound L hL)

/-- The mean number of references converges with its first-order term, and the drift converges. Here
there is one rule per level, `Σ_p q(p)|p| = 1` and the interior row at the level `i + n_∂` is
`q + d/i + o(1/i)`. -/
theorem tendsto_refsOf_driftOf {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) :
    Tendsto (fun n => O.refsOf (O.levelProb Q n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (O.refsOf (O.levelProb Q n) - 1)) atTop
        (𝓝 (O.refsOf d)) ∧
      Tendsto (fun n => O.driftOf (O.levelProb Q n)) atTop (𝓝 (O.driftOf q)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]
    exact tendsto_finsetSum _ fun p _ => (tendsto_mul_levelProb_sub (hlim p)).1.mul_const _
  · have := tendsto_mul_sum_refMean_rpow hlim h1 0
    simp only [Real.rpow_zero, mul_one, zero_mul, add_zero, ← refsOf_eq] at this
    exact this
  · exact tendsto_finsetSum _ fun p _ => (tendsto_mul_levelProb_sub (hlim p)).1.mul_const _

/-- **The finishing criterion at a first-order term below the drift**: one rule per level,
productive pattern, strictly positive law with interior rows `q + d/i + o(1/i)`,
`Σ_p q(p)|p| = 1`, drift `v > 0`, some production of two or more references with `q(p) > 0`. If
`Σ_p d(p)|p| < v`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_firstOrder_lt_drift (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) {p₀ : O.InteriorProduction ()}
    (hq : 0 < q () p₀) (hp₀ : 1 < (O.interiorMult () p₀).degree)
    (hD : O.refsOf d < O.driftOf q) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  set D := O.refsOf d with hDdef
  set v := O.driftOf q with hvdef
  obtain ⟨J₀, -, hJ₀⟩ := exists_abs_shift_le O
  have hJ : ∀ y ∈ O.interiorRefs (), |(y.1 : ℝ)| ≤ (J₀ : ℝ) := fun y hy => by
    exact_mod_cast hJ₀ y hy
  obtain ⟨t1, t2, t3⟩ := tendsto_refsOf_driftOf hlim h1
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt ((div_lt_one hv).2 hD) one_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have hrD : D < r * v := (div_lt_iff₀ hv).1 ((le_max_left _ _).trans_lt hr)
  set η := (r * v - D) / 2 with hη
  have hη0 : 0 < η := half_pos (sub_pos.2 hrD)
  refine Exists.elim (exists_unfinishedAbove_eq_zero (Q := Q) hp₀ (half_pos hq)
    ((tendsto_mul_levelProb_sub (hlim p₀)).1.eventually_const_le (half_lt_self hq))
    (t1.eventually_le_const one_lt_two) (C := v - D + 1 + (J₀ : ℝ) ^ 2)
    (by nlinarith [sq_nonneg (J₀ : ℝ)]) (η := fun _ => η)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hη0)
    (fun L y => (L : ℝ) ^ (1 - r) * (y : ℝ) ^ r - y) ?_) fun N hN =>
      isFinishing_iff_localRate_of_unfinishedAbove hG hpos hN.2
  filter_upwards [(t2.sub (t3.const_mul r)).eventually_lt_const
      (show D - r * v < -η by rw [hη]; linarith),
    (t3.sub t2).eventually_lt_const (show v - D < v - D + 1 by linarith),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (J₀ : ℝ) + 1)] with n a1 a2 hnJ
  have hJ00 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by linarith
  have hnr : 0 < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn0 _
  simp only [Int.cast_natCast]
  -- the ratio of the two scales
  have hP : ∀ L : ℕ, (L : ℝ) ^ (1 - r) * (n : ℝ) ^ r = n * ((L : ℝ) / n) ^ (1 - r) := fun L => by
    rw [Real.div_rpow (Nat.cast_nonneg _) hn0.le, Real.rpow_sub hn0, Real.rpow_one]
    field_simp
  refine ⟨?_, fun L hL => ?_, fun L hL => ?_⟩
  · refine tendsto_atTop_add_const_right _ (-(n : ℝ)) (Tendsto.atTop_mul_const hnr ?_)
    exact (tendsto_rpow_atTop (sub_pos.2 hr1)).comp tendsto_natCast_atTop_atTop
  · rw [hP, sub_nonpos]
    refine mul_le_of_le_one_right hn0.le (Real.rpow_le_one (by positivity) ?_ (by linarith))
    exact (div_le_one hn0).2 (by exact_mod_cast hL)
  · rw [hP] at hL ⊢
    set P := ((L : ℝ) / n) ^ (1 - r) with hPdef
    have hP1 : 1 < P := by
      by_contra hcon
      nlinarith [not_lt.1 hcon]
    refine ⟨r * P - 1, P, hP1.le, ?_, fun y hy => ?_, fun h2 => by nlinarith, ?_⟩
    · rw [abs_le]
      constructor <;> nlinarith
    · have hy1 := abs_le.1 (hJ y hy)
      set σ := (y.1 : ℝ) / n with hσ
      have hσ1 : |σ| ≤ 1 / 2 := by
        rw [hσ, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
        linarith [hJ y hy]
      have hy2 : (y.1 : ℝ) = n * σ := by rw [hσ]; field_simp
      have h3 : (((n : ℤ) + y.1 : ℤ) : ℝ) = n * (1 + σ) := by
        push_cast
        rw [hy2]
        ring
      have h4 := Real.abs_one_add_rpow_sub_le hr0.le hr1.le hσ1
      have hσ2 : 0 ≤ 1 + σ := by linarith [abs_le.1 hσ1]
      rw [h3, Real.mul_rpow hn0.le hσ2, ← mul_assoc, hP, hy2]
      rw [show n * P * (1 + σ) ^ r - n * (1 + σ) - (n * P - n + n * σ * (r * P - 1)) =
        n * P * ((1 + σ) ^ r - (1 + r * σ)) by ring, abs_mul,
        abs_of_pos (mul_pos hn0 (zero_lt_one.trans hP1))]
      calc n * P * |(1 + σ) ^ r - (1 + r * σ)| ≤ n * P * σ ^ 2 := by gcongr
        _ = (y.1 : ℝ) ^ 2 * P / n := by rw [hy2]; field_simp
        _ ≤ _ := by
            have h5 : (y.1 : ℝ) ^ 2 ≤ (J₀ : ℝ) ^ 2 := sq_le_sq' hy1.1 hy1.2
            gcongr
            linarith
    · have h6 : (O.refsOf (O.levelProb Q n) - 1) * (n * P - n) -
          O.driftOf (O.levelProb Q n) * (r * P - 1) =
          P * (n * (O.refsOf (O.levelProb Q n) - 1) - r * O.driftOf (O.levelProb Q n)) +
            (O.driftOf (O.levelProb Q n) - n * (O.refsOf (O.levelProb Q n) - 1)) := by ring
      rw [h6]
      nlinarith [mul_le_mul_of_nonneg_left a1.le (zero_le_one.trans hP1.le), sq_nonneg (J₀ : ℝ)]

/-- The function `(y − M y^{1−s})(Λ − log y)` at the references of a level `n`, against its linear
part there, with `n^{1−s} = n τ`: they differ by at most `(v + 2 + 5J²)(Λ − log n + 1)/n` at the
level `n + j`. Here `n > 0`, `0 ≤ s ≤ 1`, `0 ≤ Mτ ≤ 1/2`, `v ≥ 0`, `Λ ≥ log n`, `|j| ≤ J` and
`2J ≤ n`. -/
theorem abs_correctedLog_sub_le {n : ℕ} {τ M s v J Λ : ℝ} {j : ℤ} (hn0 : 0 < (n : ℝ))
    (hr : (n : ℝ) ^ (1 - s) = n * τ) (hr0 : 0 ≤ 1 - s) (hr1 : 1 - s ≤ 1) (hm : 0 ≤ M * τ)
    (hm2 : M * τ ≤ 1 / 2) (hv : 0 ≤ v) (hℓ : 0 ≤ Λ - Real.log n) (hj : |(j : ℝ)| ≤ J)
    (hnJ : 2 * J ≤ n) :
    |(((n : ℤ) + j : ℤ) - M * (((n : ℤ) + j : ℤ) : ℝ) ^ (1 - s)) *
        (Λ - Real.log ((n : ℤ) + j : ℤ)) -
      (n * (1 - M * τ) * (Λ - Real.log n) +
        j * ((1 - (1 - s) * (M * τ)) * (Λ - Real.log n) - (1 - M * τ)))| ≤
      (v + 2 + 5 * J ^ 2) * (Λ - Real.log n + 1) / n := by
  set ℓ := Λ - Real.log n with hℓdef
  set σ := (j : ℝ) / n with hσ
  have hσ1 : |σ| ≤ 1 / 2 := by
    rw [hσ, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith
  have hy2 : (j : ℝ) = n * σ := by rw [hσ]; field_simp
  have h3 : (((n : ℤ) + j : ℤ) : ℝ) = n * (1 + σ) := by
    push_cast
    rw [hy2]
    ring
  have hσ2 : 0 < 1 + σ := by linarith [abs_le.1 hσ1]
  have g7 := Real.abs_sub_mul_rpow_mul_log_sub_le hr0 hr1 hm hm2 hℓ hσ1
  rw [h3, Real.mul_rpow hn0.le hσ2.le, Real.log_mul hn0.ne' hσ2.ne', hr]
  have h6 : (n * (1 + σ) - M * (n * τ * (1 + σ) ^ (1 - s))) *
      (Λ - (Real.log n + Real.log (1 + σ))) -
        (n * (1 - M * τ) * ℓ + j * ((1 - (1 - s) * (M * τ)) * ℓ - (1 - M * τ))) =
      n * (((1 + σ) - M * τ * (1 + σ) ^ (1 - s)) * (ℓ - Real.log (1 + σ)) -
        ((1 - M * τ) * ℓ + σ * ((1 - (1 - s) * (M * τ)) * ℓ - (1 - M * τ)))) := by
    rw [hy2, hℓdef]
    ring
  rw [h6, abs_mul, abs_of_pos hn0]
  calc _ ≤ n * (5 * σ ^ 2 * (ℓ + 1)) := mul_le_mul_of_nonneg_left g7 hn0.le
    _ = 5 * (j : ℝ) ^ 2 * (ℓ + 1) / n := by rw [hy2]; field_simp
    _ ≤ _ := by
        have h7 : (j : ℝ) ^ 2 ≤ J ^ 2 := sq_le_sq' (abs_le.1 hj).1 (abs_le.1 hj).2
        have h8 : 0 ≤ ℓ + 1 := by linarith
        gcongr
        linarith

/-- The first-order part of the step at the function `(y − M y^{1−s})(Λ − log y)`, `ℓ` the value of
`Λ − log n` and `n^{1−s} = n τ`, is at most `v + 2 + 5J² − τ(ℓ + 1)`, `S₀` standing for the mean
number of references and `b` for the drift. Here `ℓ ≥ 0`, `0 ≤ τ ≤ 1`, `0 ≤ Mτ`, `0 ≤ b ≤ v + 1`,
`n(S₀ − 1) − b ≤ cτ` and `c + 1 ≤ M(n(S₀ − 1) − (1 − s)b)`. -/
theorem correctedLog_firstOrder_le {n S0 b c τ M s v J ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hm : 0 ≤ M * τ) (hb0 : 0 ≤ b) (hb : b ≤ v + 1)
    (hab : n * (S0 - 1) - b ≤ c * τ) (hM : c + 1 ≤ M * (n * (S0 - 1) - (1 - s) * b)) :
    (S0 - 1) * (n * (1 - M * τ) * ℓ) - b * ((1 - (1 - s) * (M * τ)) * ℓ - (1 - M * τ)) ≤
      v + 2 + 5 * J ^ 2 - τ * (ℓ + 1) := by
  set a := n * (S0 - 1) with ha
  have h6 : (S0 - 1) * (n * (1 - M * τ) * ℓ) -
      b * ((1 - (1 - s) * (M * τ)) * ℓ - (1 - M * τ)) =
      ℓ * ((a - b) - τ * (M * (a - (1 - s) * b))) + b * (1 - M * τ) := by
    rw [ha]
    ring
  rw [h6]
  have h8 : (a - b) - τ * (M * (a - (1 - s) * b)) ≤ -τ := by
    nlinarith [mul_le_mul_of_nonneg_left hM hτ0]
  nlinarith [mul_le_mul_of_nonneg_left h8 hℓ, sq_nonneg J, mul_nonneg hb0 hm]

/-- The conditions of `OneCounterPattern.exists_unfinishedAbove_eq_zero` at one level `n` for the
function `(y − M y^{1−s})(Λ − log y)`, with `n^{1−s} = n τ` and `Λ > log n`, can be met. Here
`n > 0`, `0 ≤ s ≤ 1`, `0 ≤ τ ≤ 1`, `0 ≤ Mτ ≤ 1/2`, `v ≥ 0`, the shifts are at most `J` in absolute
value with `2J ≤ n`, `0 ≤ b ≤ v + 1`, `n(S₀ − 1) − b ≤ cτ` and `c + 1 ≤ M(n(S₀ − 1) − (1 − s)b)`,
where `S₀` stands for the mean number of references and `b` for the drift. -/
theorem correctedLog_step {Y : Finset (ℤ × Unit)} {n : ℕ} {τ M s v J Λ S0 b c : ℝ}
    (hn0 : 0 < (n : ℝ)) (hr : (n : ℝ) ^ (1 - s) = n * τ) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hm : 0 ≤ M * τ) (hm2 : M * τ ≤ 1 / 2) (hv : 0 ≤ v)
    (hℓ : 0 < Λ - Real.log n) (hj : ∀ y ∈ Y, |(y.1 : ℝ)| ≤ J) (hnJ : 2 * J ≤ n)
    (hb0 : 0 ≤ b) (hb : b ≤ v + 1) (hab : n * (S0 - 1) - b ≤ c * τ)
    (hM : c + 1 ≤ M * (n * (S0 - 1) - (1 - s) * b)) :
    ∃ w₁ R : ℝ, 1 ≤ R ∧ |w₁| ≤ R ∧
      (∀ y ∈ Y, |(((n : ℤ) + y.1 : ℤ) - M * (((n : ℤ) + y.1 : ℤ) : ℝ) ^ (1 - s)) *
        (Λ - Real.log ((n : ℤ) + y.1 : ℤ)) -
          (n * (1 - M * τ) * (Λ - Real.log n) + y.1 * w₁)| ≤ (v + 2 + 5 * J ^ 2) * R / n) ∧
      (2 ≤ R → n * R ≤ 4 * (n * (1 - M * τ) * (Λ - Real.log n))) ∧
      (S0 - 1) * (n * (1 - M * τ) * (Λ - Real.log n)) - b * w₁ ≤
        v + 2 + 5 * J ^ 2 - τ * R := by
  have h1 : (1 - s) * (M * τ) ≤ 1 / 2 :=
    (mul_le_of_le_one_left hm (by linarith)).trans hm2
  have h2 : 0 ≤ (1 - s) * (M * τ) := mul_nonneg (by linarith) hm
  refine ⟨(1 - (1 - s) * (M * τ)) * (Λ - Real.log n) - (1 - M * τ), Λ - Real.log n + 1,
    by linarith, ?_, fun y hy => ?_, fun h => ?_, ?_⟩
  · have h3 : 0 ≤ (1 - (1 - s) * (M * τ)) * (Λ - Real.log n) := mul_nonneg (by linarith) hℓ.le
    have h4 : (1 - (1 - s) * (M * τ)) * (Λ - Real.log n) ≤ Λ - Real.log n :=
      mul_le_of_le_one_left hℓ.le (by linarith)
    rw [abs_le]
    constructor <;> linarith
  · exact abs_correctedLog_sub_le hn0 hr (by linarith) (by linarith) hm hm2 hv hℓ.le (hj y hy) hnJ
  · have h3 : 1 / 2 * (Λ - Real.log n) ≤ (1 - M * τ) * (Λ - Real.log n) :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ.le
    have h4 := mul_le_mul_of_nonneg_left h3 hn0.le
    have h5 := mul_le_mul_of_nonneg_left (show Λ - Real.log n + 1 ≤ 2 * (Λ - Real.log n) by
      linarith) hn0.le
    linarith
  · exact correctedLog_firstOrder_le hℓ.le hτ0 hτ1 hm hb0 hb hab hM

/-- Interior rows with a first-order term at a power rate from the boundary on: the mean number of
references and the drift, read at the levels, have the same rate. Here there is one rule per level,
`0 < s ≤ 1`, the interior row at the level `i + n_∂` is `q + d/i + O(i^{−1−s})` and
`Σ_p q(p)|p| = 1`. -/
theorem isBigO_refsOf_driftOf {q d : ∀ φ, O.InteriorProduction φ → ℝ} {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1)
    (hrate : ∀ p, (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p) - d () p) =O[atTop]
        fun i : ℕ => (i : ℝ) ^ (-s)) (h1 : O.refsOf q = 1) :
    (∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p))) ∧
    ((fun n : ℕ => (n : ℝ) * (O.refsOf (O.levelProb Q n) - 1) - O.refsOf d) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-s)) ∧
    (fun n => O.driftOf (O.levelProb Q n) - O.driftOf q) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-s) := by
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)) := fun p => by
    simpa using ((hrate p).trans_tendsto hz).add_const (d () p)
  -- the rows themselves
  have hrow : ∀ p, (fun n => O.levelProb Q n () p - q () p) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-s) := fun p => by
    have h2 := (tendsto_mul_levelProb_sub (hlim p)).2.isBigO_one ℝ
    have h3 : (fun n : ℕ => (n : ℝ)⁻¹) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-s) := by
      refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun n hn => ?_)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    refine ((h2.mul h3).congr' ?_ ?_)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    · exact Eventually.of_forall fun n => one_mul _
  have hrow2 : ∀ p, (fun n : ℕ => (n : ℝ) * (O.levelProb Q n () p - q () p) - d () p) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (-s) := fun p => by
    have h2 := (hrate p).comp_tendsto (tendsto_sub_atTop_nat O.nBd)
    have h3 : ((fun i : ℕ => (i : ℝ) ^ (-s)) ∘ fun n => n - O.nBd) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-s) := by
      refine IsBigO.of_bound (2 ^ s) ((eventually_ge_atTop (2 * O.nBd + 1)).mono fun n hn => ?_)
      have hn1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hn2 : (n : ℝ) / 2 ≤ ((n - O.nBd : ℕ) : ℝ) := by
        rw [div_le_iff₀ two_pos]
        exact_mod_cast (show n ≤ (n - O.nBd) * 2 by omega)
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hn2 (by linarith)).trans (le_of_eq ?_)
      rw [Real.div_rpow hn1.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    refine ((h2.trans h3).add ((hrow p).const_mul_left (O.nBd : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop O.nBd] with n hn
    simp only [Function.comp_apply, levelProb]
    rw [Nat.cast_sub hn]
    ring
  refine ⟨hlim, ?_, ?_⟩
  · refine (IsBigO.sum (s := Finset.univ) fun p _ =>
      (hrow2 p).const_mul_left ((O.interiorMult () p).degree : ℝ)).congr' ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun n => ?_
    simp only [refsOf, Finset.sum_apply]
    rw [refsOf] at h1
    calc _ = (n : ℝ) * (∑ p, O.levelProb Q n () p * ((O.interiorMult () p).degree : ℝ) -
          ∑ p, q () p * ((O.interiorMult () p).degree : ℝ)) -
            ∑ p, d () p * ((O.interiorMult () p).degree : ℝ) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1]
  · refine (IsBigO.sum (s := Finset.univ) fun p _ => (hrow p).const_mul_left
      (∑ y ∈ (O.interiorMult () p).support, (O.interiorMult () p y : ℝ) * y.1)).congr'
        ?_ EventuallyEq.rfl
    refine Eventually.of_forall fun n => ?_
    simp only [driftOf, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The finishing criterion at a first-order term equal to the drift, with a power rate**: one
rule per level, productive pattern, strictly positive law with interior rows
`q + d/i + O(i^{−1−s})`, `0 < s`, `Σ_p q(p)|p| = 1`, drift `v > 0`, some production of two or more
references with `q(p) > 0`. If `Σ_p d(p)|p| = v`, the law finishes iff `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_localRate_of_firstOrder_eq_drift (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ} {s : ℝ} (hs : 0 < s)
    (hrate : ∀ p, (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p) - d () p) =O[atTop]
        fun i : ℕ => (i : ℝ) ^ (-s))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) {p₀ : O.InteriorProduction ()}
    (hq : 0 < q () p₀) (hp₀ : 1 < (O.interiorMult () p₀).degree)
    (hD : O.refsOf d = O.driftOf q) :
    (oneCounter O).IsFinishing Q.rows ↔ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  -- a rate below one
  wlog hs1 : s < 1 generalizing s
  · refine this (s := 1 / 2) (by norm_num) (fun p => (hrate p).trans ?_) (by norm_num)
    refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun n hn => ?_)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [not_lt.1 hs1])
  obtain ⟨hlim, b1, b2⟩ := isBigO_refsOf_driftOf hs hs1.le hrate h1
  rw [hD] at b1
  set v := O.driftOf q with hvdef
  obtain ⟨J₀, -, hJ₀⟩ := exists_abs_shift_le O
  have hJ : ∀ y ∈ O.interiorRefs (), |(y.1 : ℝ)| ≤ (J₀ : ℝ) := fun y hy => by
    exact_mod_cast hJ₀ y hy
  obtain ⟨t1, t2, t3⟩ := tendsto_refsOf_driftOf hlim h1
  rw [hD] at t2
  obtain ⟨c, hc0, hc⟩ := (b1.sub b2).exists_pos
  rw [IsBigOWith] at hc
  have hJ00 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  -- the coefficient of the correction
  set M := (c + 1) * 2 / (s * v) with hM
  have hsv : 0 < s * v := mul_pos hs hv
  have hM0 : 0 < M := by positivity
  have hMs : M * (s * v / 2) = c + 1 := by rw [hM]; field_simp
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hzM : Tendsto (fun n : ℕ => M * (n : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa using hz.const_mul M
  refine Exists.elim (exists_unfinishedAbove_eq_zero (Q := Q) hp₀ (half_pos hq)
    ((tendsto_mul_levelProb_sub (hlim p₀)).1.eventually_const_le (half_lt_self hq))
    (t1.eventually_le_const one_lt_two) (C := v + 2 + 5 * (J₀ : ℝ) ^ 2) (by positivity)
    (η := fun n => (n : ℝ) ^ (-s)) ?_
    (fun L y => ((y : ℝ) - M * (y : ℝ) ^ (1 - s)) * (Real.log L - Real.log y)) ?_)
    fun N hN => isFinishing_iff_localRate_of_unfinishedAbove hG hpos hN.2
  · refine ((tendsto_rpow_atTop (sub_pos.2 hs1)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply, sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
  have hsub := t2.sub (t3.const_mul (1 - s))
  filter_upwards [hc, hsub.eventually_const_lt (show s * v / 2 < v - (1 - s) * v by nlinarith),
    t3.eventually_lt_const (lt_add_one v), t3.eventually_const_lt hv,
    hzM.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hz.eventually_le_const one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (J₀ : ℝ) + 1)]
    with n a1 a2 a3 a3' a4 a5 hnJ
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  set τ := (n : ℝ) ^ (-s) with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hn0 _
  set a := (n : ℝ) * (O.refsOf (O.levelProb Q n) - 1) with ha
  set b := O.driftOf (O.levelProb Q n) with hb
  have hab : a - b ≤ c * τ := by
    rw [Real.norm_of_nonneg hτ0.le] at a1
    have := (le_abs_self _).trans a1
    linarith
  have hr : (n : ℝ) ^ (1 - s) = n * τ := by
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
  have hMτ : 0 < M * τ := mul_pos hM0 hτ0
  simp only [Int.cast_natCast]
  have hA : (n : ℝ) - M * (n : ℝ) ^ (1 - s) = n * (1 - M * τ) := by rw [hr]; ring
  have hA0 : 0 < (n : ℝ) * (1 - M * τ) := mul_pos hn0 (by linarith)
  refine ⟨?_, fun L hL => ?_, fun L hL => ?_⟩
  · rw [hA]
    refine Tendsto.const_mul_atTop hA0 (tendsto_atTop_add_const_right _ _ ?_)
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  · rw [hA]
    refine mul_nonpos_of_nonneg_of_nonpos hA0.le (sub_nonpos.2 ?_)
    rcases L.eq_zero_or_pos with rfl | hL0
    · simpa using Real.log_nonneg hn1
    · exact Real.log_le_log (by exact_mod_cast hL0) (by exact_mod_cast hL)
  · rw [hA] at hL ⊢
    exact correctedLog_step hn0 hr hs.le hs1.le hτ0.le a5 hMτ.le a4 hv.le
      ((mul_pos_iff_of_pos_left hA0).1 hL) hJ (by linarith) a3'.le a3.le hab
      (hMs.symm.trans_le (mul_le_mul_of_nonneg_left a2.le hM0.le))

/-- **Two cases in one criterion**: if where `x` holds the law finishes iff `ρ_loc ≤ 1` at every
rule, and where `x` fails it does not finish, then it finishes iff `x` holds and `ρ_loc ≤ 1` at
every rule. -/
theorem isFinishing_iff_and_localRate {x : Prop} (h : x → ((oneCounter O).IsFinishing Q.rows ↔
    ∀ R, (oneCounter O).localRate Q.rows R ≤ 1)) (h' : ¬ x → ¬ (oneCounter O).IsFinishing Q.rows) :
    (oneCounter O).IsFinishing Q.rows ↔ x ∧ ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  by_cases hx : x
  · rw [h hx, and_iff_right hx]
  · exact ⟨fun hf => absurd hf (h' hx), fun hf => absurd hf.1 hx⟩

/-- **The threshold of the first-order term is the drift**: one rule per level, productive pattern,
strictly positive law with interior rows `q + d/i + o(1/i)`, `Σ_p q(p)|p| = 1`, drift `v > 0`, some
production of two or more references with `q(p) > 0`, and `D = Σ_p d(p)|p| ≠ v`. The law finishes
iff `D < v` and `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_firstOrder_lt_drift (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) {p₀ : O.InteriorProduction ()}
    (hq : 0 < q () p₀) (hp₀ : 1 < (O.interiorMult () p₀).degree)
    (hD : O.refsOf d ≠ O.driftOf q) :
    (oneCounter O).IsFinishing Q.rows ↔ O.refsOf d < O.driftOf q ∧
      ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 :=
  isFinishing_iff_and_localRate
    (fun h => isFinishing_iff_localRate_of_firstOrder_lt_drift hG hpos hlim h1 hv hq hp₀ h)
    fun h => not_isFinishing_of_drift_lt_firstOrder hlim h1 hv
      (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hD))

/-- **The threshold with a power rate, the borderline included**: the hypotheses of
`OneCounterPattern.isFinishing_iff_firstOrder_lt_drift` with interior rows `q + d/i + O(i^{−1−s})`,
`s > 0`, in place of `o(1/i)`, and no condition on `D`. So there is one rule per level, the pattern
is productive, the law is strictly positive, `Σ_p q(p)|p| = 1`, the drift `v` of `q` is positive,
some production of two or more references has `q(p) > 0`, and `D = Σ_p d(p)|p|`. The law finishes
iff `D ≤ v` and `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_firstOrder_le_drift (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ} {s : ℝ} (hs : 0 < s)
    (hrate : ∀ p, (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p) - d () p) =O[atTop]
        fun i : ℕ => (i : ℝ) ^ (-s))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q) {p₀ : O.InteriorProduction ()}
    (hq : 0 < q () p₀) (hp₀ : 1 < (O.interiorMult () p₀).degree) :
    (oneCounter O).IsFinishing Q.rows ↔ O.refsOf d ≤ O.driftOf q ∧
      ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)) := fun p => by
    simpa using ((hrate p).trans_tendsto hz).add_const (d () p)
  refine isFinishing_iff_and_localRate (fun h => ?_) fun h =>
    not_isFinishing_of_drift_lt_firstOrder hlim h1 hv (not_le.1 h)
  rcases h.lt_or_eq with h | h
  · exact isFinishing_iff_localRate_of_firstOrder_lt_drift hG hpos hlim h1 hv hq hp₀ h
  · exact isFinishing_iff_localRate_of_firstOrder_eq_drift hG hpos hs hrate h1 hv hq hp₀ h

/-- **The threshold at a limiting row that does not branch**: one rule per level, productive
pattern, strictly positive law with interior rows `q + d/i + o(1/i)`, `Σ_p q(p)|p| = 1`, drift
`v > 0`, every production of two or more references of limiting probability zero, and
`D = Σ_p d(p)|p| ≠ 0`. The law finishes iff `D < 0` and `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_firstOrder_neg_of_not_branching (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : 0 < O.driftOf q)
    (hq : ∀ p, 1 < (O.interiorMult () p).degree → q () p = 0) (hD : O.refsOf d ≠ 0) :
    (oneCounter O).IsFinishing Q.rows ↔ O.refsOf d < 0 ∧
      ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  refine isFinishing_iff_and_localRate (fun h => ?_) fun h =>
    not_isFinishing_of_firstOrder_pos_of_branching_le hlim h1 hv hq
      (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hD))
  refine isFinishing_iff_localRate_of_firstOrder_add_drift_neg hG hpos hlim h1
    (r := -O.refsOf d / (2 * O.driftOf q)) (div_pos (neg_pos.2 h) (by positivity)) ?_
  have : -O.refsOf d / (2 * O.driftOf q) * O.driftOf q = -O.refsOf d / 2 := by field_simp
  rw [this]
  linarith

/-- **The threshold at drift zero**: one rule per level, productive pattern, strictly positive law
with interior rows `q + d/i + o(1/i)`, `Σ_p q(p)|p| = 1`, drift zero, some production of positive
limiting probability with a reference at a shift other than zero, and `D = Σ_p d(p)|p| ≠ 0`. The law
finishes iff `D < 0` and `ρ_loc ≤ 1` at every rule. -/
theorem isFinishing_iff_firstOrder_neg_of_drift_zero (hG : (oneCounter O).Productive)
    (hpos : IsPositiveLaw Q) {q d : ∀ φ, O.InteriorProduction φ → ℝ}
    (hlim : ∀ p, Tendsto (fun i : ℕ => (i : ℝ) * ((Q.rows (i + O.nBd, ())
      (O.interiorProd (Nat.le_add_left _ _) p)).toReal - q () p)) atTop (𝓝 (d () p)))
    (h1 : O.refsOf q = 1) (hv : O.driftOf q = 0)
    (hne : ∃ p y, q () p ≠ 0 ∧ O.interiorMult () p y ≠ 0 ∧ y.1 ≠ 0) (hD : O.refsOf d ≠ 0) :
    (oneCounter O).IsFinishing Q.rows ↔ O.refsOf d < 0 ∧
      ∀ R, (oneCounter O).localRate Q.rows R ≤ 1 := by
  have hE : ∀ r : ∀ φ, O.InteriorProduction φ → ℝ,
      expMean r O.interiorMult Set.univ 1 (fun _ => 1) () = O.refsOf r := fun r => by
    rw [expMean_unit_one, refsOf]
    simp only [one_zpow, mul_one, Finsupp.degree_apply, Nat.cast_sum]
  refine isFinishing_iff_and_localRate (fun h => ?_) fun h => ?_
  · exact isFinishing_iff_localRate_of_firstOrder_add_drift_neg hG hpos hlim h1 one_pos
      (by rwa [hv, mul_zero, add_zero])
  · refine not_isFinishing_of_firstOrder hG hpos hlim one_pos ?_ hne (by rw [hE, h1]) fun _ => ?_
    · simp only [one_zpow, mul_one]
      exact hv
    · rw [hE]
      exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hD)

end OneCounterPattern

end PricedGrammars

end
