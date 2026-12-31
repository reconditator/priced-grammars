/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
public import PricedGrammars.DerivationLaw.DepthTail.DepthTailSubOrbit
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.Classical.NonnegMatrix.PowerAsymptotics
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.UnionBound
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth

/-!
# The depth tail along a shifted depth, and generation `n` given a node at depth `n`

For a probabilistic system this module follows the depth tail from `n` to `n + m n` with
`m n / n → c`, compares the shift of the index with the exponential start `exp(-t κ₀ / n)`, where
`κ₀` is the tail vector at critical height one, and deduces the limit of the Laplace transform of
`⟨Z_n, κ₀⟩ / n` given that generation `n` is not empty. That generation holds a rule of critical
height at least two with a probability that tends to zero.

## Main results

* `PricedGrammars.DepthTail.IsTailVector.tendsto_tail_ratio_shift` — given a node at depth `n`, at a
  rule of critical height `k + 1` the probability of a node at depth `n + m n` tends to
  `(1 + c) ^ (-(2 ^ (-k)))`.
* `PricedGrammars.DepthTail.IsTailVector.eventually_expStart_le_iterate_ceil` — the exponential
  start lies below the iterate at a later step, at every rule with `κ₀ > 0`.
* `PricedGrammars.DepthTail.IsTailVector.tendsto_one_sub_iterate_expStart` — the exponential
  start at the tail vector `κ₀`, at every critical height.
* `PricedGrammars.DepthTail.IsTailVector.tendsto_integral_cond_exp` — generation `n` given that it
  is not empty, in Laplace form.
* `PricedGrammars.DepthTail.tendsto_cond_exists_two_le_ruleHeight` — that generation holds no rule
  of critical height at least two, in the limit.
* `PricedGrammars.Skeleton.tendsto_laplace_cond_lt_height_tailVector`,
  `PricedGrammars.Skeleton.tendsto_cond_lt_height_two_le_ruleHeight`,
  `PricedGrammars.Skeleton.tendsto_depthMass_shift_ratio` — the three limits on a grammar whose
  derivations finish.

## Modeling decisions

* Generation `n`, paired with `κ₀`, is divided by `n` at every critical height of the start; the
  critical height enters through the exponent `2 ^ (-k)`.
* "Given a node at depth `n`" is conditioning on a nonempty generation `n`, on a grammar on height
  greater than `n`.

## Scope

* Finite probabilistic systems; the statements on generation `n` ask for spectral radius at most
  one and a branching production in every critical class.
* Convergence without rates.
-/

@[expose] public section

open Matrix Filter MonotonePolySystem MeasureTheory ProbabilityTheory MultitypeGaltonWatson
  PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

/-- **The depth tail along a shift at a linear rate.** At a rule of critical height at most `k + 1`,
`κ` the tail vector at critical height `k + 1`, when `m n / n → c ≥ 0`: the depth tail at `n + m n`
over `(n + 1) ^ (-(1/2)^k)` tends to `κ_R (1 + c) ^ (-(1/2)^k)`. -/
theorem IsTailVector.tendsto_tail_shift {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) {R : V}
    (hR : ruleHeight F.meanMatrix R ≤ k + 1) {c : ℝ} (hc : 0 ≤ c) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (1 - F.evalReal^[n + m n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n) atTop
      (𝓝 (κ R * (1 + c) ^ (-(1 / 2 : ℝ) ^ k))) := by
  have h1 : Tendsto (fun n => n + m n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (m n)) tendsto_id
  have h2 := ((hκ.tendsto R hR).comp h1).mul
    (Real.tendsto_decayScale_shift_div (α := (1 / 2 : ℝ) ^ k) hc hm)
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  have h3 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) (n + m n)).ne'
  have h4 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
  field_simp

/-- **The ratio of depth tails at every critical height.** At a rule with `κ_R > 0` (critical height
`k + 1`, `κ` the tail vector at that height), when `m n / n → c ≥ 0`: given a node at depth `n`, the
probability of a node at depth `n + m n` tends to `(1 + c) ^ (-(1/2)^k)`. -/
theorem IsTailVector.tendsto_tail_ratio_shift {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) {R : V}
    (hR : 0 < κ R) {c : ℝ} (hc : 0 ≤ c) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (1 - F.evalReal^[n + m n] 0 R) / (1 - F.evalReal^[n] 0 R)) atTop
      (𝓝 ((1 + c) ^ (-(1 / 2 : ℝ) ^ k))) := by
  have hR2 := ((hκ.pos_iff R).1 hR).2
  have h1 := (tendsto_tail_shift hκ hR2 hc hm).div (hκ.tendsto R hR2) hR.ne'
  rw [mul_div_cancel_left₀ _ hR.ne'] at h1
  refine h1.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne']

/-- **The time shift, from above.** For `c > 0` with `c t < 1`, eventually
`𝔉^[n + ⌊c n⌋](0) ≤ 𝔉^n(exp(-t κ₀ / n))` at every rule, `κ₀` the tail vector at critical height one.
Here the system is probabilistic. -/
theorem IsTailVector.iterate_shift_le_iterate_expStart (hF : F.IsProbabilistic) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector F 0 κ₀) {t c : ℝ} (hc : 0 < c) (hct : c * t < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ R, F.evalReal^[n + ⌊c * (n : ℝ)⌋₊] 0 R ≤
      F.evalReal^[n] (DepthTail.expStart t κ₀ n) R := by
  have hm : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hpt : ∀ S, ∀ᶠ n : ℕ in atTop,
      F.evalReal^[⌊c * (n : ℝ)⌋₊] 0 S ≤ DepthTail.expStart t κ₀ n S := by
    intro S
    by_cases hS : 0 < κ₀ S
    · have hS2 : ruleHeight F.meanMatrix S ≤ 0 + 1 := ((hκ₀.pos_iff S).1 hS).2
      have hlt : (1 + c * t) / 2 * κ₀ S < κ₀ S := by nlinarith [mul_pos hS (sub_pos.2 hct)]
      have h1 := ((hκ₀.tendsto S hS2).comp hm).eventually (lt_mem_nhds hlt)
      have h2 : ∀ᶠ n : ℕ in atTop, 2 * t / (1 - c * t) ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      simp only [Function.comp_apply, Real.decayScale_half_pow_zero, div_inv_eq_mul] at h1
      rw [div_le_iff₀ (by linarith)] at h2
      have hfl : ((⌊c * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ c * n := Nat.floor_le (by positivity)
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - F.evalReal^[⌊c * (n : ℝ)⌋₊] 0 S := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := by
        rw [hy]; exact sub_nonneg.2 (iterate_evalReal_le_one F hF _ S)
      rw [← hy] at h1
      have h3 : (1 + c * t) / 2 * κ₀ S ≤ y * (c * n + 1) :=
        h1.le.trans (mul_le_mul_of_nonneg_left (by linarith) hy0)
      have h4 : t * κ₀ S * (c * n + 1) ≤ (1 + c * t) / 2 * κ₀ S * n := by
        nlinarith [mul_nonneg hS.le (sub_nonneg.2 h2)]
      have h5 : t * κ₀ S / n ≤ y := by
        rw [div_le_iff₀ hn0]
        have h6 : (t * κ₀ S) * (c * n + 1) ≤ (y * n) * (c * n + 1) := by
          calc (t * κ₀ S) * (c * n + 1) ≤ (1 + c * t) / 2 * κ₀ S * n := h4
            _ ≤ y * (c * n + 1) * n := mul_le_mul_of_nonneg_right h3 hn0.le
            _ = (y * n) * (c * n + 1) := by ring
        exact le_of_mul_le_mul_right h6 (by positivity)
      have h7 := Real.add_one_le_exp (-(t * κ₀ S / n))
      change F.evalReal^[⌊c * (n : ℝ)⌋₊] 0 S ≤ Real.exp (-(t * κ₀ S) / n)
      have h8 : -(t * κ₀ S) / n = -(t * κ₀ S / n) := by ring
      rw [h8]
      linarith
    · have h0 : κ₀ S = 0 := le_antisymm (not_lt.1 hS) (hκ₀.nonneg S)
      refine Eventually.of_forall fun n => ?_
      change F.evalReal^[⌊c * (n : ℝ)⌋₊] 0 S ≤ Real.exp (-(t * κ₀ S) / n)
      rw [h0, mul_zero, neg_zero, zero_div, Real.exp_zero]
      exact iterate_evalReal_le_one F hF _ S
  filter_upwards [eventually_all.2 hpt] with n hn R
  rw [Function.iterate_add_apply]
  exact iterate_evalReal_le_iterate_evalReal (fun S => iterate_evalReal_nonneg F _ S) hn n R

/-- **The exponential start below a later iterate.** For `t > 0` with `c t > 1`, eventually
`exp(-t κ₀ / n) ≤ 𝔉^[⌈c n⌉](0)` at every rule with `κ₀ > 0`, `κ₀` the tail vector at critical
height one. -/
theorem IsTailVector.eventually_expStart_le_iterate_ceil {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector F 0 κ₀) {t c : ℝ} (ht : 0 < t) (hct : 1 < c * t) :
    ∀ᶠ n : ℕ in atTop, ∀ S, 0 < κ₀ S →
      DepthTail.expStart t κ₀ n S ≤ F.evalReal^[⌈c * (n : ℝ)⌉₊] 0 S := by
  have hc : 0 < c := pos_of_mul_pos_left (one_pos.trans hct) ht.le
  have hm : Tendsto (fun n : ℕ => ⌈c * (n : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hpt : ∀ S, 0 < κ₀ S → ∀ᶠ n : ℕ in atTop,
      DepthTail.expStart t κ₀ n S ≤ F.evalReal^[⌈c * (n : ℝ)⌉₊] 0 S := by
    intro S hS
    have hS2 : ruleHeight F.meanMatrix S ≤ 0 + 1 := ((hκ₀.pos_iff S).1 hS).2
    have hlt : κ₀ S < (1 + c * t) / 2 * κ₀ S := by linarith [mul_pos hS (sub_pos.2 hct)]
    have h1 := ((hκ₀.tendsto S hS2).comp hm).eventually (gt_mem_nhds hlt)
    have h2 : ∀ᶠ n : ℕ in atTop, (1 + c * t) * t * κ₀ S / (c * t - 1) ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, h2, eventually_gt_atTop 0] with n h1 h2 hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [Function.comp_apply, Real.decayScale_half_pow_zero, div_inv_eq_mul] at h1
    rw [div_le_iff₀ (by linarith)] at h2
    have hcl : c * n ≤ ((⌈c * (n : ℝ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - F.evalReal^[⌈c * (n : ℝ)⌉₊] 0 S := ⟨_, rfl⟩
    rcases le_or_gt y 0 with hy0 | hy0
    · have h3 : DepthTail.expStart t κ₀ n S ≤ 1 := Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_pos ht hS).le) hn0.le)
      linarith
    replace hy0 := hy0.le
    rw [← hy] at h1
    have h3 : y * (c * n) ≤ (1 + c * t) / 2 * κ₀ S :=
      (mul_le_mul_of_nonneg_left (by linarith) hy0).trans h1.le
    have h4 : (1 + c * t) / 2 * κ₀ S * (t * κ₀ S + n) ≤ t * κ₀ S * (c * n) := by
      linarith [mul_nonneg hS.le (sub_nonneg.2 h2)]
    have h5 : y * (t * κ₀ S + n) ≤ t * κ₀ S := by
      have h6 : (y * (t * κ₀ S + n)) * (c * n) ≤ (t * κ₀ S) * (c * n) := by
        calc (y * (t * κ₀ S + n)) * (c * n) = (y * (c * n)) * (t * κ₀ S + n) := by ring
          _ ≤ (1 + c * t) / 2 * κ₀ S * (t * κ₀ S + n) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
          _ ≤ t * κ₀ S * (c * n) := h4
      exact le_of_mul_le_mul_right h6 (by positivity)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = t * κ₀ S / n := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have h7 : y * (x + 1) ≤ x := by
      have e : y * (x + 1) = y * (t * κ₀ S + n) / n := by rw [hx]; field_simp
      rw [e, hx]
      exact div_le_div_of_nonneg_right h5 hn0.le
    have h8 : Real.exp (-x) ≤ (x + 1)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (Real.add_one_le_exp x)
    have h9 : (x + 1)⁻¹ ≤ 1 - y := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      linarith
    change Real.exp (-(t * κ₀ S) / n) ≤ F.evalReal^[⌈c * (n : ℝ)⌉₊] 0 S
    have h10 : -(t * κ₀ S) / n = -x := by rw [hx]; ring
    rw [h10]
    linarith
  refine eventually_all.2 fun S => ?_
  by_cases hS : 0 < κ₀ S
  · filter_upwards [hpt S hS] with n hn _ using hn
  · exact Eventually.of_forall fun n h => absurd h hS

open scoped Classical in
/-- **The time shift, from below.** For `t, c > 0` with `c t > 1`, the depth tail at `n + ⌈c n⌉` is
eventually at most the complement of the `n`-th iterate at the exponential start, plus a
geometrically small term and the probability that generation `n` holds a rule of critical height at
least two. Here the system is probabilistic, of spectral radius at most one, and the exponential
start is `exp(-t κ₀ / n)`, `κ₀` the tail vector at critical height one. -/
theorem IsTailVector.one_sub_iterate_shift_le (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector F 0 κ₀) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (hct : 1 < c * t) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ R,
      1 - F.evalReal^[n + ⌈c * (n : ℝ)⌉₊] 0 R ≤
        (1 - F.evalReal^[n] (DepthTail.expStart t κ₀ n) R) + K * q ^ n +
          (1 - F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R) := by
  have hMnn : ∀ i j, 0 ≤ F.meanMatrix i j := F.meanMatrix_nonneg
  obtain ⟨K₁, r, hK₁, hr0, hr1, hgeo⟩ := exists_one_sub_iterate_le_geometric hF hrad
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = r ^ c := ⟨_, rfl⟩
  have hr'0 : 0 < r' := by rw [hr']; exact Real.rpow_pos_of_pos hr0 c
  have hr'1 : r' < 1 := by rw [hr']; exact Real.rpow_lt_one hr0.le hr1 hc
  have hr'ne := hr'0.ne'
  have hρ : 1 < (1 + r') / (2 * r') := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC0, hCb⟩ := exists_pow_mulVec_le_mul_pow hMnn hrad hρ
  refine ⟨C * K₁, (1 + r') / 2, mul_nonneg hC0 hK₁, by positivity, by linarith, ?_⟩
  filter_upwards [hκ₀.eventually_expStart_le_iterate_ceil ht hct] with n hn R
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, m = ⌈c * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  rw [← hm'] at hn ⊢
  have hmc : c * n ≤ (m : ℝ) := by rw [hm']; exact Nat.le_ceil _
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, p = F.evalReal^[m] 0 := ⟨_, rfl⟩
  have hp0 : ∀ S, 0 ≤ p S := fun S => by rw [hp]; exact iterate_evalReal_nonneg F m S
  have hp1 : ∀ S, p S ≤ 1 := fun S => by rw [hp]; exact iterate_evalReal_le_one F hF m S
  obtain ⟨q1, hq1⟩ : ∃ q1 : V → ℝ, ∀ S, q1 S = if 0 < κ₀ S then p S else 1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q0, hq0⟩ : ∃ q0 : V → ℝ, ∀ S, q0 S = if 1 ≤ ruleHeight F.meanMatrix S then 1 else p S :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q2 : V → ℝ, ∀ S, q2 S = if 2 ≤ ruleHeight F.meanMatrix S then p S else 1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q10, hq10⟩ : ∃ q10 : V → ℝ, ∀ S, q10 S =
      if 0 < κ₀ S ∨ ruleHeight F.meanMatrix S ≤ 0 then p S else 1 := ⟨_, fun _ => rfl⟩
  have b1 : ∀ S, 0 ≤ q1 S ∧ q1 S ≤ 1 := fun S => by
    rw [hq1]; split_ifs <;> [exact ⟨hp0 S, hp1 S⟩; exact ⟨zero_le_one, le_rfl⟩]
  have b0 : ∀ S, 0 ≤ q0 S ∧ q0 S ≤ 1 := fun S => by
    rw [hq0]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨hp0 S, hp1 S⟩]
  have b2 : ∀ S, 0 ≤ q2 S ∧ q2 S ≤ 1 := fun S => by
    rw [hq2]; split_ifs <;> [exact ⟨hp0 S, hp1 S⟩; exact ⟨zero_le_one, le_rfl⟩]
  have b10 : ∀ S, 0 ≤ q10 S ∧ q10 S ≤ 1 := fun S => by
    rw [hq10]; split_ifs <;> [exact ⟨hp0 S, hp1 S⟩; exact ⟨zero_le_one, le_rfl⟩]
  have c1 : ∀ S, q10 S ≤ q1 S := fun S => by
    rw [hq10, hq1]
    by_cases h : 0 < κ₀ S
    · rw [if_pos (Or.inl h), if_pos h]
    · rw [if_neg h]; split_ifs <;> [exact hp1 S; exact le_rfl]
  have c2 : ∀ S, q1 S + q0 S - 1 ≤ q10 S := fun S => by
    rw [hq10, hq1, hq0]
    by_cases h : 0 < κ₀ S
    · have hd : 1 ≤ ruleHeight F.meanMatrix S := ((hκ₀.pos_iff S).1 h).1
      rw [if_pos h, if_pos hd, if_pos (Or.inl h)]; linarith
    · by_cases hd : 1 ≤ ruleHeight F.meanMatrix S
      · rw [if_neg h, if_pos hd, if_neg (not_or.2 ⟨h, by omega⟩)]; linarith
      · rw [if_neg h, if_neg hd, if_pos (Or.inr (by omega))]; linarith
  have c3 : ∀ S, p S ≤ q10 S := fun S => by
    rw [hq10]; split_ifs <;> [exact le_rfl; exact hp1 S]
  have c4 : ∀ S, q10 S + q2 S - 1 ≤ p S := fun S => by
    rw [hq10, hq2]
    by_cases h : 0 < κ₀ S ∨ ruleHeight F.meanMatrix S ≤ 0
    · rw [if_pos h]; split_ifs <;> linarith [hp1 S]
    · have hd1 : 1 ≤ ruleHeight F.meanMatrix S := by
        have := (not_or.1 h).2
        omega
      have hd2 : 2 ≤ ruleHeight F.meanMatrix S := by
        by_contra h2
        exact h (Or.inl ((hκ₀.pos_iff S).2 ⟨hd1, by omega⟩))
      rw [if_neg h, if_pos hd2]; linarith
  have u1 :=
    iterate_add_iterate_sub_one_le hF (fun S => (b1 S).1) (fun S => (b1 S).2) (fun S => (b0 S).1)
    (fun S => (b0 S).2) (fun S => (b10 S).1) c1 c2 n R
  have u2 :=
    iterate_add_iterate_sub_one_le hF (fun S => (b10 S).1) (fun S => (b10 S).2) (fun S => (b2 S).1)
    (fun S => (b2 S).2) hp0 c3 c4 n R
  -- the rules of chain depth one: the exponential start
  have t1 : F.evalReal^[n] (DepthTail.expStart t κ₀ n) R ≤ F.evalReal^[n] q1 R := by
    refine iterate_evalReal_le_iterate_evalReal (fun S => (Real.exp_pos _).le) (fun S => ?_) n R
    rw [hq1]
    by_cases h : 0 < κ₀ S
    · rw [if_pos h, hp]; exact hn S h
    · rw [if_neg h]
      have h0 : κ₀ S = 0 := le_antisymm (not_lt.1 h) (hκ₀.nonneg S)
      change Real.exp (-(t * κ₀ S) / n) ≤ 1
      rw [h0, mul_zero, neg_zero, zero_div, Real.exp_zero]
  -- the rules of chain depth zero: geometrically small
  have t0 : 1 - F.evalReal^[n] q0 R ≤ C * K₁ * ((1 + r') / 2) ^ n := by
    have h1 := one_sub_iterate_le_pow_mulVec hF (fun S => (b0 S).1) (fun S => (b0 S).2) n R
    have h2 : ∀ S, 1 - q0 S ≤ K₁ * r ^ m := fun S => by
      rw [hq0]
      split_ifs with hd
      · rw [sub_self]; exact mul_nonneg hK₁ (pow_nonneg hr0.le m)
      · rw [hp]; exact hgeo m S (by omega)
    have h3 := hCb n (fun S => 1 - q0 S) (K₁ * r ^ m) (mul_nonneg hK₁ (pow_nonneg hr0.le m))
      h2 R
    have h4 : r ^ m ≤ r' ^ n := by
      rw [hr', ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hmc
    have h5 : r' ^ n * ((1 + r') / (2 * r')) ^ n = ((1 + r') / 2) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    calc 1 - F.evalReal^[n] q0 R ≤ C * (K₁ * r ^ m) * ((1 + r') / (2 * r')) ^ n := h1.trans h3
      _ ≤ C * (K₁ * r' ^ n) * ((1 + r') / (2 * r')) ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 hK₁) hC0) (pow_nonneg (by positivity) n)
      _ = C * K₁ * (r' ^ n * ((1 + r') / (2 * r')) ^ n) := by ring
      _ = C * K₁ * ((1 + r') / 2) ^ n := by rw [h5]
  -- the rules of chain depth at least two
  have t2 : F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R ≤ F.evalReal^[n] q2 R := by
    refine iterate_evalReal_le_iterate_evalReal (heightLeOneIndicator_nonneg F.meanMatrix)
      (fun S => ?_) n R
    rw [hq2]
    unfold heightLeOneIndicator
    split_ifs
    · exact hp0 S
    · exact le_rfl
  rw [Function.iterate_add_apply, ← hp]
  linarith

open scoped Classical in
/-- **The exponential start at the tail vector of critical height one, at every critical height.**
`κ₀` is that vector and `κ` the tail vector at critical height `k + 1`. At a rule `R` of critical
height at most `k + 1` and `t ≥ 0`:
`(1 - 𝔉^n(exp(-t κ₀ / n))_R) / (n + 1) ^ (-(1/2)^k) → κ_R (t / (1 + t)) ^ ((1/2)^k)`. Here the
system is probabilistic, of spectral radius at most one, with a production with two references into
the class on every critical class. -/
theorem IsTailVector.tendsto_one_sub_iterate_expStart (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {κ₀ : V → ℝ} (hκ₀ : IsTailVector F 0 κ₀) {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ)
    {R : V} (hR : ruleHeight F.meanMatrix R ≤ k + 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (1 - F.evalReal^[n] (DepthTail.expStart t κ₀ n) R) /
      Real.decayScale ((1 / 2 : ℝ) ^ k) n) atTop (𝓝 (κ R * (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k))) := by
  have hshift0 := fun (c : ℝ) (hc : 0 ≤ c) (m : ℕ → ℕ)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) => tendsto_tail_shift hκ hR hc hm
  have hdeep0 := tendsto_one_sub_iterate_heightLeOneIndicator_div hF hrad hBR k R hR
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact pow_pos one_half_pos k
  have hα1 : α ≤ 1 := by rw [hα]; exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [← hα] at hshift0 hdeep0 ⊢
  rcases ht.eq_or_lt with rfl | ht
  · have h0 : ∀ n : ℕ, 1 - F.evalReal^[n] (DepthTail.expStart 0 κ₀ n) R = 0 := fun n => by
      have e : DepthTail.expStart 0 κ₀ n = fun _ => (1 : ℝ) := by
        funext S
        change Real.exp (-(0 * κ₀ S) / n) = 1
        rw [zero_mul, neg_zero, zero_div, Real.exp_zero]
      rw [e]
      have h1 := one_sub_iterate_le_pow_mulVec hF (s := fun _ => (1 : ℝ))
        (fun _ => zero_le_one) (fun _ => le_rfl) n R
      have h2 := (iterate_mem_Icc hF (x := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        (fun _ => le_rfl) n).2 R
      have h3 : ((F.meanMatrix ^ n) *ᵥ fun S => (1 : ℝ) - (fun _ => (1 : ℝ)) S) R = 0 := by
        simp [Matrix.mulVec, dotProduct]
      linarith
    have e : κ R * (0 / (1 + 0)) ^ α = 0 := by
      rw [zero_div, Real.zero_rpow hα0.ne', mul_zero]
    rw [e]
    exact tendsto_const_nhds.congr fun n => by rw [h0, zero_div]
  · obtain ⟨L, hL⟩ : ∃ L : ℝ, L = κ R * (t / (1 + t)) ^ α := ⟨_, rfl⟩
    rw [← hL]
    have h1t : (0 : ℝ) < 1 / t := one_div_pos.2 ht
    have hg : Tendsto (fun c : ℝ => κ R * (1 + c) ^ (-α)) (𝓝 (1 / t)) (𝓝 L) := by
      have h1 : Tendsto (fun c : ℝ => 1 + c) (𝓝 (1 / t)) (𝓝 (1 + 1 / t)) :=
        tendsto_const_nhds.add tendsto_id
      have h2 := (h1.rpow_const (p := -α) (Or.inl (by positivity))).const_mul (κ R)
      have e : (1 + 1 / t) ^ (-α) = (t / (1 + t)) ^ α := by
        have e1 : 1 + 1 / t = (t / (1 + t))⁻¹ := by
          rw [inv_div, add_div, div_self ht.ne', add_comm]
        rw [e1, Real.rpow_neg (inv_nonneg.2 (by positivity)), Real.inv_rpow (by positivity),
          inv_inv]
      rw [e, ← hL] at h2
      exact h2
    have hs0 : ∀ n, 0 < Real.decayScale α n := fun n => Real.decayScale_pos α n
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · -- from below: a shift at a rate `c > 1 / t`
      obtain ⟨c, hgc, hc1⟩ := (((hg.eventually (lt_mem_nhds ha)).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin :
          ∀ᶠ c in 𝓝[>] (1 / t), a < κ R * (1 + c) ^ (-α) ∧ c ∈ Set.Ioi (1 / t)).exists
      have hc1' : 1 / t < c := hc1
      have hc0 : 0 < c := h1t.trans hc1'
      have hct : 1 < c * t := by rw [div_lt_iff₀ ht] at hc1'; exact hc1'
      obtain ⟨K, q, hK, hq0, hq1, hlow⟩ := one_sub_iterate_shift_le hF hrad hκ₀ ht hc0 hct
      have hmc : Tendsto (fun n : ℕ => ((⌈c * (n : ℝ)⌉₊ : ℕ) : ℝ) / n) atTop (𝓝 c) :=
        (tendsto_nat_ceil_mul_div_atTop hc0.le).comp tendsto_natCast_atTop_atTop
      have hshift := hshift0 c hc0.le _ hmc
      have hlight : Tendsto (fun n => K * q ^ n / Real.decayScale α n) atTop (𝓝 0) :=
        Real.tendsto_div_decayScale_of_le_geometric (fun n => mul_nonneg hK (pow_nonneg hq0.le n))
          hq0 hq1 hα1 fun n => le_rfl
      have hall : Tendsto (fun n : ℕ => ((1 - F.evalReal^[n + ⌈c * (n : ℝ)⌉₊] 0 R) -
          K * q ^ n - (1 - F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R)) / Real.decayScale
            α n) atTop
          (𝓝 (κ R * (1 + c) ^ (-α))) := by
        have h := (hshift.sub hlight).sub hdeep0
        rw [sub_zero, sub_zero] at h
        refine h.congr fun n => ?_
        ring
      filter_upwards [hall.eventually (lt_mem_nhds hgc), hlow] with n h1 h2
      exact h1.trans_le (div_le_div_of_nonneg_right (by linarith [h2 R]) (hs0 n).le)
    · -- from above: a shift at a rate `c < 1 / t`
      obtain ⟨c, ⟨hgc, hc0⟩, hc1⟩ := ((((hg.eventually (gt_mem_nhds ha)).and
        (lt_mem_nhds h1t)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
          ∀ᶠ c in 𝓝[<] (1 / t), (κ R * (1 + c) ^ (-α) < a ∧ 0 < c) ∧
            c ∈ Set.Iio (1 / t)).exists
      have hc1' : c < 1 / t := hc1
      have hct : c * t < 1 := by rw [lt_div_iff₀ ht] at hc1'; exact hc1'
      have hup := iterate_shift_le_iterate_expStart hF hκ₀ hc0 hct
      have hmc : Tendsto (fun n : ℕ => ((⌊c * (n : ℝ)⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 c) :=
        (tendsto_nat_floor_mul_div_atTop hc0.le).comp tendsto_natCast_atTop_atTop
      have hshift := hshift0 c hc0.le _ hmc
      filter_upwards [hshift.eventually (gt_mem_nhds hgc), hup] with n h1 h2
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [h2 R]) (hs0 n).le) h1

open scoped Classical in
/-- **Generation `n` given that it is not empty, in Laplace form.** `κ₀` is the tail vector at
critical height one. At a rule `R` of critical height `k + 1` and `t ≥ 0`, the Laplace transform of
`⟨Z_n, κ₀⟩ / n`, given that generation `n` is not empty, tends to `1 - (t / (1 + t)) ^ ((1/2)^k)`.
Here the system is probabilistic, of spectral radius at most one, with a production with two
references into the class on every critical class. -/
theorem IsTailVector.tendsto_integral_cond_exp [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {κ₀ : V → ℝ} (hκ₀ : IsTailVector F 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight F.meanMatrix R = k + 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ κ₀ / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}]) atTop
      (𝓝 (1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k))) := by
  obtain ⟨κ, hκ⟩ := exists_isTailVector hF hrad hBR k
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  have hR2 := ((hκ.pos_iff R).1 hκR).2
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hs : ∀ n : ℕ, DepthTail.expStart t κ₀ n ∈ Set.Icc (0 : V → ℝ) 1 := fun n =>
    DepthTail.expStart_mem ht hκ₀.nonneg n
  have hz := tendsto_one_sub_iterate_expStart hF hrad hBR hκ₀ hκ hR2 ht
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub
    (hz.div (hκ.tendsto R hR2) hκR.ne')
  rw [mul_div_cancel_left₀ _ hκR.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [(hκ.tendsto R hR2).eventually (lt_mem_nhds hκR)] with n hnR
  have hy : 0 < 1 - F.evalReal^[n] 0 R := by
    by_contra hcon
    have : (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (Real.decayScale_pos _ n).le
    linarith
  have hint : ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ κ₀ / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}] =
      (F.evalReal^[n] (DepthTail.expStart t κ₀ n) R - F.evalReal^[n] 0 R) /
        (1 - F.evalReal^[n] 0 R) := by
    rw [← hg, ← integral_cond_prod_pow_generationVector_single _ R (hs n) n]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [DepthTail.expStart, ← Real.exp_nat_mul, ← Real.exp_sum, dotProduct,
      Finset.sum_div, Finset.mul_sum]
    refine (congrArg Real.exp (Finset.sum_congr rfl fun S _ ↦ ?_)).symm
    ring
  rw [hint]
  have hs0 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hs0, eq_div_iff hy.ne', sub_mul, one_mul,
    div_mul_cancel₀ _ hy.ne']
  ring

open scoped Classical in
/-- The probability that generation `n` of one individual at `R` holds a rule of critical height at
least two is `1 - 𝔉^n` at the start that marks those rules. Here every offspring measure is a
probability law. -/
theorem measureReal_exists_two_le_ruleHeight [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (R : V)
    (n : ℕ) :
    (offspringArrayLaw F.offspringMeasure).real
      {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ generationVector (Pi.single R 1) n ω S ≠ 0} =
    1 - F.evalReal^[n] (heightLeOneIndicator F.meanMatrix) R := by
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hA : MeasurableSet
      {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ generationVector (Pi.single R 1) n ω S ≠ 0} :=
    (measurable_generationVector (Pi.single R 1) n)
      ((Set.to_countable {j : V → ℕ | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ j S ≠ 0}).measurableSet)
  have hs : heightLeOneIndicator F.meanMatrix ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun S => heightLeOneIndicator_nonneg _ S, fun S => heightLeOneIndicator_le_one _ S⟩
  have h1 := integral_prod_pow_generationVector_single F.offspringMeasure R hs n
  rw [hg] at h1
  have h2 :
    (fun ω => ∏ S, heightLeOneIndicator F.meanMatrix S ^ generationVector (Pi.single R 1) n ω S) =
      {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}ᶜ.indicator 1 := by
    funext ω
    by_cases hω : ω ∈ {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}
    · obtain ⟨S, hS, hne⟩ := hω
      rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}ᶜ from fun h => h ⟨S, hS, hne⟩)]
      refine Finset.prod_eq_zero (Finset.mem_univ S) ?_
      simp only [heightLeOneIndicator, if_pos hS]
      exact zero_pow hne
    · rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧
        generationVector (Pi.single R 1) n ω S ≠ 0}ᶜ from hω), Pi.one_apply]
      refine Finset.prod_eq_one fun S _ => ?_
      by_cases hS : 2 ≤ ruleHeight F.meanMatrix S
      · have h0 : generationVector (Pi.single R 1) n ω S = 0 := by
          by_contra hne; exact hω ⟨S, hS, hne⟩
        rw [h0, pow_zero]
      · simp only [heightLeOneIndicator, if_neg hS, one_pow]
  rw [h2, integral_indicator_one hA.compl, probReal_compl_eq_one_sub hA] at h1
  linarith

open scoped Classical in
/-- **Generation `n` given that it is not empty holds rules of critical height at most one, in the
limit.** At a rule of critical height `k + 1`, given that generation `n` is not empty, the
probability that it holds a rule of critical height at least two tends to zero. Here the system is
probabilistic, of spectral radius at most one, with a production with two references into the class
on every critical class. -/
theorem tendsto_cond_exists_two_le_ruleHeight [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, DepthTail.IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {k : ℕ} {R : V} (hR : ruleHeight F.meanMatrix R = k + 1) :
    Tendsto (fun n => ((offspringArrayLaw F.offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ generationVector (Pi.single R 1) n ω S ≠ 0})
      atTop (𝓝 0) := by
  obtain ⟨κ, hκ⟩ := exists_isTailVector hF hrad hBR k
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  have hR2 := ((hκ.pos_iff R).1 hκR).2
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hlim := (tendsto_one_sub_iterate_heightLeOneIndicator_div hF hrad hBR k R hR2).div
    (hκ.tendsto R hR2) hκR.ne'
  rw [zero_div] at hlim
  refine hlim.congr fun n => ?_
  have hB : MeasurableSet {ω : ℕ → V × ℕ → V → ℕ | generationVector (Pi.single R 1) n ω ≠ 0} :=
    (measurable_generationVector (Pi.single R 1) n) (measurableSet_singleton (0 : V → ℕ)).compl
  have hsub : {ω : ℕ → V × ℕ → V → ℕ | generationVector (Pi.single R 1) n ω ≠ 0} ∩
      {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ generationVector (Pi.single R 1) n ω S ≠ 0} =
      {ω | ∃ S, 2 ≤ ruleHeight F.meanMatrix S ∧ generationVector (Pi.single R 1) n ω S ≠ 0} :=
    Set.inter_eq_right.2 fun ω ⟨S, _, hne⟩ h0 => hne (congrFun h0 S)
  symm
  rw [measureReal_def, cond_apply hB, hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, measureReal_exists_two_le_ruleHeight,
    measureReal_generationVector_ne_zero_single, hg]
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne', inv_mul_eq_div]

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **On the grammar: generation `n` given a node at depth `n`, at every critical height.** `Q`
is a proper law whose derivations all finish, `κ₀` the tail vector at critical height one, `R` a
rule of critical height `k + 1` and `t ≥ 0`: given a node at depth `n`, the Laplace transform of
`⟨gen_n, κ₀⟩ / n` tends to `1 - (t / (1 + t)) ^ ((1/2)^k)`. -/
theorem tendsto_laplace_cond_lt_height_tailVector {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    {κ₀ : V → ℝ} (hκ₀ : IsTailVector (G.offspringSystem Q hQ.1) 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ₀ / n)) atTop
      (𝓝 (1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k))) := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  exact (IsTailVector.tendsto_integral_cond_exp hF hrad hBR hκ₀ hR ht).congr fun n =>
    (MeasureTheory.integral_map (f := fun x : ℝ => Real.exp (-t * x))
      (φ := fun ω => (fun S => (MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω
        S : ℝ)) ⬝ᵥ κ₀ / n)
      (μ := (MultitypeGaltonWatson.offspringArrayLaw
        (G.offspringSystem Q hQ.1).offspringMeasure)[|
          {ω | MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}])
      (((Measurable.of_discrete
        (f := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ₀ / n)).comp
        (MultitypeGaltonWatson.measurable_generationVector _ n)).aemeasurable)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      ).symm.trans
      (congrArg (fun m => ∫ x, Real.exp (-t * x) ∂m)
        ((Measure.map_map (g := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ₀ / n)
            (f := fun τ : G.Derivation R => DerivationLaw.derivCensus τ n)
            Measurable.of_discrete Measurable.of_discrete).symm.trans
          ((congrArg (fun μ => μ.map (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ κ₀ / n))
            (Skeleton.map_derivCensus_cond_lt_height hQ hcons R n)).trans
            (Measure.map_map Measurable.of_discrete
              (MultitypeGaltonWatson.measurable_generationVector _ n))))).symm

open scoped Classical in
/-- **On the grammar: generation `n` given a node at depth `n` holds rules of critical height at
most one, in the limit.** At a rule of critical height `k + 1`, the probability that generation `n`
holds a rule of critical height at least two tends to zero. Here `Q` is a proper law whose
derivations all finish. -/
theorem tendsto_cond_lt_height_two_le_ruleHeight {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ}
    {R : V} (hR : ruleHeight (G.meanMatrix Q) R = k + 1) :
    Tendsto (fun n : ℕ =>
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).real
        {τ | ∃ S, 2 ≤ ruleHeight (G.meanMatrix Q) S ∧ DerivationLaw.derivCensus τ n S ≠ 0}) atTop
      (𝓝 0) := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  refine (tendsto_cond_exists_two_le_ruleHeight hF hrad hBR hR).congr fun n => ?_
  have h1 := congrArg (fun μ : Measure (V → ℕ) =>
      μ.real {j : V → ℕ | ∃ S, 2 ≤ ruleHeight (G.meanMatrix Q) S ∧ j S ≠ 0})
    (Skeleton.map_derivCensus_cond_lt_height hQ hcons R n)
  beta_reduce at h1
  rw [map_measureReal_apply Measurable.of_discrete (Set.to_countable _).measurableSet,
    map_measureReal_apply (measurable_generationVector _ n)
      (Set.to_countable _).measurableSet] at h1
  exact h1.symm

open scoped Classical in
/-- **On the grammar: the ratio of depth tails at every critical height.** At a rule of critical
height `k + 1`, when `m n / n → c ≥ 0`: the probability of a node at depth `n + m n` over that of a
node at depth `n` tends to `(1 + c) ^ (-(1/2)^k)`. Here `Q` is a proper law whose derivations all
finish. -/
theorem tendsto_depthMass_shift_ratio {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ}
    {R : V} (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {c : ℝ} (hc : 0 ≤ c) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
      (∑' τ : G.Derivation R, if n + m n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 ((1 + c) ^ (-(1 / 2 : ℝ) ^ k))) := by
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨κ, hκ⟩ := exists_isTailVector (Skeleton.isProbabilistic_offspringSystem hQ) hrad hBR k
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  refine (IsTailVector.tendsto_tail_ratio_shift hκ hκR hc hm).congr fun n => ?_
  rw [Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hcons (n + m n) R,
    Skeleton.toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hcons n R]

end PricedGrammars.Skeleton
