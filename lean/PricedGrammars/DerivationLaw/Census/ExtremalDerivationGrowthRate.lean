/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.FlowPolytopePressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.ExpGrowth
import PricedGrammars.DerivationLaw.Census.FlowPolytopeReadings

/-!
# The growth rate of the most and the least probable derivations

At a strictly positive proper law on a productive skeleton with infinitely many derivations from
`s`, the largest probability `max_{|τ|=n} Q(τ)` of a size and the reciprocal
`1/min_{|τ|=n} Q(τ)` of the least one grow exponentially at the rates `ℓ* = max L` and `−min L`
over the flow polytope.

## Main results

* `ExpGrowthRate.expGrowthSup_eq_of_sandwich` — sequences `W` with `W^γ ≤ S_γ ≤ N·W^γ`, `N` of
  finite growth rate and `γℓ ≤ rate(S_γ) ≤ γℓ + c` for every `γ > 0`, grow at the rate `ℓ`.
* `Skeleton.sizeProb_rates` — `limsup (1/n) ln max_{|τ|=n} Q(τ) = ℓ*` and
  `limsup (1/n) ln (1/min_{|τ|=n} Q(τ)) = −min L`, at flow tables where `L` is extremal.
* `Skeleton.maxSizeProb`, `Skeleton.leastSizeProbInv` — the two sequences.

## Modeling decisions

* The sequences are suprema over the derivations of size `n` in `ℝ≥0∞` (value `0` where there is no
  derivation of that size); the rate is Mathlib's `ExpGrowth.expGrowthSup`, which reads `ln 0 = −∞`.
* The proof is through the stratum sums of orders `γ` and `−γ`, sandwiched by `W^γ` and the
  census times `W^γ`.

## Scope

* The rate is a limsup; no limit along all sizes is claimed.
-/

@[expose] public section

open scoped BigOperators ENNReal

open Filter

namespace PricedGrammars

namespace ExpGrowthRate

lemma le_ofReal_exp_div {W : ℝ≥0∞} {γ x : ℝ} (hγ : 0 < γ)
    (h : W ^ γ ≤ ENNReal.ofReal (Real.exp x)) : W ≤ ENNReal.ofReal (Real.exp (x / γ)) := by
  have h1 := ENNReal.rpow_le_rpow h (inv_nonneg.2 hγ.le)
  rw [ENNReal.rpow_rpow_inv hγ.ne', ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
    (inv_nonneg.2 hγ.le), ← Real.exp_mul, ← div_eq_mul_inv] at h1
  exact h1

lemma ofReal_exp_div_le {W : ℝ≥0∞} {γ x : ℝ} (hγ : 0 < γ)
    (h : ENNReal.ofReal (Real.exp x) ≤ W ^ γ) : ENNReal.ofReal (Real.exp (x / γ)) ≤ W := by
  have h1 := ENNReal.rpow_le_rpow h (inv_nonneg.2 hγ.le)
  rw [ENNReal.rpow_rpow_inv hγ.ne', ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le
    (inv_nonneg.2 hγ.le), ← Real.exp_mul, ← div_eq_mul_inv] at h1
  exact h1

lemma le_of_ofReal_exp_mul_le {X Y : ℝ} {Z : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.exp X) ≤ ENNReal.ofReal (Real.exp Y) * Z) :
    ENNReal.ofReal (Real.exp (X - Y)) ≤ Z := by
  have hsplit : ENNReal.ofReal (Real.exp X)
      = ENNReal.ofReal (Real.exp Y) * ENNReal.ofReal (Real.exp (X - Y)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [hsplit] at h
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.exp_pos]) ENNReal.ofReal_ne_top).1 h

/-- **Sandwiched growth rate.** Sequences `W` and `N` and stratum-like sums `S γ` with
`W^γ ≤ S γ ≤ N · W^γ`, a finite growth rate `a` of `N`, and `γℓ ≤ rate(S γ) ≤ γℓ + c` for every
`γ > 0` have `W` growing at the rate `ℓ`. -/
theorem expGrowthSup_eq_of_sandwich (W N : ℕ → ℝ≥0∞) (S : ℝ → ℕ → ℝ≥0∞) (ℓ c a : ℝ)
    (hc : 0 ≤ c)
    (hS : ∀ γ : ℝ, 0 < γ → ∃ p : ℝ, ExpGrowth.expGrowthSup (S γ) = (p : EReal) ∧
      γ * ℓ ≤ p ∧ p ≤ γ * ℓ + c)
    (hN : ExpGrowth.expGrowthSup N = (a : EReal))
    (hlow : ∀ γ : ℝ, 0 < γ → ∀ n, W n ^ γ ≤ S γ n)
    (hup : ∀ γ : ℝ, 0 < γ → ∀ n, S γ n ≤ N n * W n ^ γ) :
    ExpGrowth.expGrowthSup W = (ℓ : EReal) := by
  apply le_antisymm
  · -- upper bound
    have hle : ∀ ε : ℝ, 0 < ε → ExpGrowth.expGrowthSup W ≤ ((ℓ + ε : ℝ) : EReal) := by
      intro ε hε
      set γ : ℝ := 2 * (c + 1) / ε with hγdef
      have hγ : 0 < γ := by positivity
      obtain ⟨p, hp, -, hpu⟩ := hS γ hγ
      have hlt : ExpGrowth.expGrowthSup (S γ) < ((p + γ * ε / 4 : ℝ) : EReal) := by
        rw [hp]; exact_mod_cast (by nlinarith : p < p + γ * ε / 4)
      have ev := ExpGrowth.eventually_le_exp hlt
      have ev2 : ∀ᶠ n : ℕ in atTop, W n ≤ EReal.exp (((p + γ * ε / 4) / γ : ℝ) * (n : EReal)) := by
        refine ev.mono fun n hn => ?_
        rw [ExpGrowth.exp_coe_mul_natCast] at hn ⊢
        have := le_ofReal_exp_div hγ ((hlow γ hγ n).trans hn)
        convert this using 3
        ring
      refine (Eventually.expGrowthSup_le ev2).trans ?_
      have hε' : (p + γ * ε / 4) / γ ≤ ℓ + ε := by
        rw [div_le_iff₀ hγ]
        have hγε : γ * ε = 2 * (c + 1) := by rw [hγdef]; field_simp
        linarith [hγε, hpu]
      exact_mod_cast hε'
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have hrl : ℓ < r := EReal.coe_lt_coe_iff.1 hr1
    have := hle (r - ℓ) (by linarith)
    have h2 : ((ℓ + (r - ℓ) : ℝ) : EReal) = (r : EReal) := by congr 1; ring
    rw [h2] at this
    exact absurd this (not_le.2 hr2)
  · -- lower bound
    have hge : ∀ ε : ℝ, 0 < ε → ((ℓ - ε : ℝ) : EReal) ≤ ExpGrowth.expGrowthSup W := by
      intro ε hε
      set γ : ℝ := (|a| + 2) / ε with hγdef
      have hγ : 0 < γ := by positivity
      obtain ⟨p, hp, hpl, -⟩ := hS γ hγ
      have hfr := ExpGrowth.frequently_exp_le (u := S γ) (a := ((p - 1 : ℝ) : EReal))
        (by rw [hp]; exact_mod_cast (by linarith : p - 1 < p))
      have hev := ExpGrowth.eventually_le_exp (u := N) (a := ((a + 1 : ℝ) : EReal))
        (by rw [hN]; exact_mod_cast (by linarith : a < a + 1))
      have hfr2 : ∃ᶠ n : ℕ in atTop,
          EReal.exp ((((p - 1) - (a + 1)) / γ : ℝ) * (n : EReal)) ≤ W n := by
        refine (hfr.and_eventually hev).mono fun n ⟨h1, h2⟩ => ?_
        rw [ExpGrowth.exp_coe_mul_natCast] at h1 h2 ⊢
        have h3 : ENNReal.ofReal (Real.exp ((p - 1) * n))
            ≤ ENNReal.ofReal (Real.exp ((a + 1) * n)) * W n ^ γ :=
          h1.trans ((hup γ hγ n).trans (mul_le_mul_left h2 _))
        have h4 := le_of_ofReal_exp_mul_le h3
        have := ofReal_exp_div_le hγ h4
        convert this using 3
        ring
      have := Frequently.le_expGrowthSup hfr2
      refine le_trans ?_ this
      have : ℓ - ε ≤ ((p - 1) - (a + 1)) / γ := by
        rw [le_div_iff₀ hγ]
        have : (|a| + 2) ≤ ε * γ := by rw [hγdef]; field_simp; rfl
        nlinarith [le_abs_self a, mul_comm ε γ]
      exact_mod_cast this
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hcon
    have hrl : r < ℓ := by exact_mod_cast hr2
    have := hge (ℓ - r) (by linarith)
    have h2 : ((ℓ - (ℓ - r) : ℝ) : EReal) = (r : EReal) := by congr 1; ring
    rw [h2] at this
    exact absurd this (not_le.2 hr1)

end ExpGrowthRate

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V}

/-- **The largest probability of a size**: `max_{|τ| = n} Q(τ)` over the derivations from `s` of
size `n` (`0` when there is none). -/
noncomputable def maxSizeProb (Q : G.ProdFun) (s : V) (n : ℕ) : ℝ≥0∞ :=
  ⨆ τ : G.Derivation s, if nodeCount τ = n then ENNReal.ofReal (τ.prob Q) else 0

/-- **The reciprocal of the least probability of a size**: `1 / min_{|τ| = n} Q(τ)` over the
derivations from `s` of size `n` (`0` when there is none). -/
noncomputable def leastSizeProbInv (Q : G.ProdFun) (s : V) (n : ℕ) : ℝ≥0∞ :=
  ⨆ τ : G.Derivation s, if nodeCount τ = n then (ENNReal.ofReal (τ.prob Q))⁻¹ else 0

/-- The supremum of the values of the derivations of size `n`, raised to a positive power, is
bounded by the sum of the powered values. -/
lemma iSup_rpow_le_tsum (w : G.Derivation s → ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    (⨆ τ : G.Derivation s, if nodeCount τ = n then w τ else 0) ^ γ
      ≤ ∑' τ : G.Derivation s, if nodeCount τ = n then w τ ^ γ else 0 := by
  have hmono : Monotone fun x : ℝ≥0∞ => x ^ γ := fun x y hxy => ENNReal.rpow_le_rpow hxy hγ.le
  have hcont : ContinuousAt (fun x : ℝ≥0∞ => x ^ γ)
      (⨆ τ : G.Derivation s, if nodeCount τ = n then w τ else 0) :=
    ENNReal.continuous_rpow_const.continuousAt
  rw [hmono.map_iSup_of_continuousAt hcont (by simp [hγ])]
  refine iSup_le fun τ => ?_
  refine le_trans ?_ (ENNReal.le_tsum τ)
  split_ifs <;> simp [hγ]

/-- The sum of the powered values of the derivations of size `n` is at most their number times
the power of the supremum. -/
lemma tsum_le_census_mul_iSup_rpow (w : G.Derivation s → ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∑' τ : G.Derivation s, (if nodeCount τ = n then w τ ^ γ else 0)
      ≤ (∑' τ : G.Derivation s, if nodeCount τ = n then (1 : ℝ≥0∞) else 0) *
        (⨆ τ : G.Derivation s, if nodeCount τ = n then w τ else 0) ^ γ := by
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs with h
  · rw [one_mul]
    exact ENNReal.rpow_le_rpow (le_iSup_of_le τ (by simp [h])) hγ.le
  · simp

variable {Q : G.ProdFun}

/-- **The most and the least probable derivations.** On a productive skeleton at a strictly positive
proper law with infinitely many derivations from `s`, at a flow table `μ` where `L` is maximal,
`limsup (1/n) ln max_{|τ|=n} Q(τ) = L(μ) = ℓ*`; at a flow table where `L` is minimal,
`limsup (1/n) ln (1/min_{|τ|=n} Q(τ)) = −L(μ)`. -/
theorem sizeProb_rates (hprod : G.Productive) (hQ : G.IsPositiveLaw Q) (hP : G.IsProperLaw Q)
    (hinf : Infinite (G.Derivation s)) :
    ∀ μM μm, IsFlowTable G s μM → (∀ ν, IsFlowTable G s ν → flowLogMean Q ν ≤ flowLogMean Q μM) →
      IsFlowTable G s μm → (∀ ν, IsFlowTable G s ν → flowLogMean Q μm ≤ flowLogMean Q ν) →
      ExpGrowth.expGrowthSup (fun n => maxSizeProb Q s n) = ((flowLogMean Q μM : ℝ) : EReal) ∧
      ExpGrowth.expGrowthSup (fun n => leastSizeProbInv Q s n)
        = ((-flowLogMean Q μm : ℝ) : EReal) := by
  intro μM μm hM hMmax hm hmmin
  obtain ⟨-, hc2, -⟩ := pressure_root hprod hQ hP hinf
  obtain ⟨-, -, hd⟩ := pressure_extremeRates hprod hQ hinf
  obtain ⟨hb1, -, hb2, -⟩ := hd μM μm hM hMmax hm hmmin
  have hlog : 0 ≤ Real.log (G.maxProductions s) := by
    have := flowEntropy_le_log_maxProductions hM
    linarith [flowEntropy_nonneg hM.1]
  have hN : ExpGrowth.expGrowthSup (fun n => G.strataSum Q s n 0)
      = ((G.realPressure Q s 0 : ℝ) : EReal) := hc2 0
  have hN' : ExpGrowth.expGrowthSup (fun n => ∑' τ : G.Derivation s,
      if nodeCount τ = n then (1 : ℝ≥0∞) else 0) = ((G.realPressure Q s 0 : ℝ) : EReal) := by
    simpa only [strataSum_order_zero] using hN
  refine ⟨?_, ?_⟩
  · refine ExpGrowthRate.expGrowthSup_eq_of_sandwich _ _
      (fun γ n => G.strataSum Q s n γ) (flowLogMean Q μM) (Real.log (G.maxProductions s))
      (G.realPressure Q s 0) hlog ?_ hN' ?_ ?_
    · intro γ hγ
      refine ⟨G.realPressure Q s γ, hc2 γ, ?_, ?_⟩
      · have := (hb1 γ hγ).1
        rwa [le_div_iff₀ hγ, mul_comm] at this
      · have := (hb1 γ hγ).2
        rw [div_le_iff₀ hγ, add_mul, div_mul_cancel₀ _ hγ.ne'] at this
        linarith [mul_comm γ (flowLogMean Q μM)]
    · intro γ hγ n
      rw [strataSum_eq]
      exact iSup_rpow_le_tsum (fun τ => ENNReal.ofReal (τ.prob Q)) hγ n
    · intro γ hγ n
      rw [strataSum_eq]
      exact tsum_le_census_mul_iSup_rpow (fun τ => ENNReal.ofReal (τ.prob Q)) hγ n
  · have hrew : ∀ γ : ℝ, 0 < γ → ∀ n, G.strataSum Q s n (-γ)
        = ∑' τ : G.Derivation s,
          if nodeCount τ = n then ((ENNReal.ofReal (τ.prob Q))⁻¹) ^ γ else 0 := by
      intro γ hγ n
      rw [strataSum_eq]
      refine tsum_congr fun τ => ?_
      split_ifs
      · rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
      · rfl
    refine ExpGrowthRate.expGrowthSup_eq_of_sandwich _ _
      (fun γ n => G.strataSum Q s n (-γ)) (-flowLogMean Q μm) (Real.log (G.maxProductions s))
      (G.realPressure Q s 0) hlog ?_ hN' ?_ ?_
    · intro γ hγ
      refine ⟨G.realPressure Q s (-γ), hc2 (-γ), ?_, ?_⟩
      · have := (hb2 (-γ) (by linarith)).1
        rw [neg_neg, le_div_iff₀ hγ] at this
        linarith [mul_comm γ (flowLogMean Q μm)]
      · have := (hb2 (-γ) (by linarith)).2
        rw [neg_neg, div_le_iff₀ hγ, add_mul, div_mul_cancel₀ _ hγ.ne'] at this
        linarith [mul_comm γ (flowLogMean Q μm)]
    · intro γ hγ n
      rw [hrew γ hγ n]
      exact iSup_rpow_le_tsum (fun τ => (ENNReal.ofReal (τ.prob Q))⁻¹) hγ n
    · intro γ hγ n
      rw [hrew γ hγ n]
      exact tsum_le_census_mul_iSup_rpow (fun τ => (ENNReal.ofReal (τ.prob Q))⁻¹) hγ n


end Skeleton

end PricedGrammars
