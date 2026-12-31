/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers

/-!
# The means of the generations and of their limit

What the means say about the limit vector of the generations at the order `n ^ j ρ ^ n`: the limit
of the means along residue classes, the case of a start that reaches no critical class, the start
rules for which the limit has positive mean, and the failure of the smaller order `ρ ^ n` when two
or more critical classes lie on one chain.

## Main results

* `tendsto_pow_apply_div_powerLimit`: the means at the order `n ^ j ρ ^ n`, by residues.
* `tendsto_div_pow_zero_of_ruleHeight_eq_zero`: a start that reaches no class of radius `ρ`.
* `sum_integral_growthLimit_pos_iff`: from a start with no rule of critical height `j + 2` or more,
  the total mean of the limit is positive exactly when the start holds a rule of critical height at
  least `j + 1`.
* `tendsto_div_pow_atTop_of_growthLimit_ne_zero`: at a positive order, a nonzero coordinate of the
  limit has a count that outgrows `ρ ^ n`.

## Modeling decisions

* Heights are critical heights for `ρ⁻¹ M`.

## Scope

* Means of the limit are treated; the events on which it vanishes are not treated here.

## Tags

multitype branching process, critical height, mean, growth
-/

@[expose] public section

open Matrix Filter MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The powers of `ρ⁻¹ M` have limits along residues modulo any common length `H ≥ 1` of closed
walks of the rules of the critical classes, when `M` has radius at most `ρ`. Here `M` is nonnegative
and `ρ > 0`. -/
theorem hasPowerLimitsMod_inv_smul_of_loop {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) (hrad : M.realRadius ≤ ρ) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass (ρ⁻¹ • M) C → ∀ c ∈ C, 0 < (M ^ H) c c) :
    HasPowerLimitsMod (ρ⁻¹ • M) H :=
  hasPowerLimitsMod_of_loop (inv_smul_apply_nonneg hMnn hρ)
    (spectralRadius_inv_smul_le_one hMnn hρ hrad) hH
    fun C hC c hc => by
      rw [inv_smul_pow_apply]
      exact div_pos (hloop C hC c hc) (pow_pos hρ H)

/-- **The means at the order `n ^ j ρ ^ n`, by residues.** At a rule `R` of critical height at most
`j + 1`, along `n = H m + r` the entry `(M ^ n) R S / (n ^ j ρ ^ n)` converges to
`powerLimit (ρ⁻¹ M) H j r R S`. Here `M` is nonnegative, `ρ > 0`, `H ≥ 1` is a period of the powers
of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights are those at the rate `ρ`. -/
theorem tendsto_pow_apply_div_powerLimit {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) {H : ℕ}
    (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j r : ℕ) {R : V}
    (hR : ruleHeight (ρ⁻¹ • M) R ≤ j + 1) (S : V) :
    Tendsto (fun m : ℕ => (M ^ (H * m + r)) R S /
      (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
      (𝓝 (powerLimit (ρ⁻¹ • M) H j r R S)) := by
  have h := (tendsto_powerLimit (inv_smul_apply_nonneg hMnn hρ) hOL j r hR S).mul
    (Real.tendsto_powScale_div_pow_residue j hH r)
  rw [mul_one] at h
  refine h.congr fun m => ?_
  rw [inv_smul_pow_apply, div_div, mul_comm (ρ ^ (H * m + r)),
    Real.div_mul_mul_div_eq_div_mul (Real.powScale_pos j _).ne']

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- **A start that reaches no class of radius `ρ`** (critical height zero), `ρ > 1` at least the
radius of `M`: the generation vector over `ρ ^ n` tends to zero almost surely and in mean square,
and the means are at most `K (q ρ) ^ n` with `q < 1`. Here the offspring laws are probability laws
with mean matrix `M` and finite second moments. -/
theorem tendsto_div_pow_zero_of_ruleHeight_eq_zero (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 1 < ρ) (hrad : M.realRadius ≤ ρ) (z₀ : V → ℕ)
    (hz : ∀ R, 1 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) :
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      Tendsto (fun n => (generationVector z₀ n ω S : ℝ) / ρ ^ n) atTop (𝓝 0)) ∧
    (∀ S, (∀ n : ℕ, Integrable (fun ω => ((generationVector z₀ n ω S : ℝ) / ρ ^ n) ^ 2)
        (offspringArrayLaw μ)) ∧
      Tendsto (fun n => ∫ ω, ((generationVector z₀ n ω S : ℝ) / ρ ^ n) ^ 2
        ∂offspringArrayLaw μ) atTop (𝓝 0)) ∧
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ q < 1 ∧ ∀ n S,
      ∫ ω, (generationVector z₀ n ω S : ℝ) ∂offspringArrayLaw μ ≤ K * (q * ρ) ^ n := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hA := inv_smul_apply_nonneg hMnn hρ0
  obtain ⟨K, q, hK, hq0, hq1, hgeo⟩ :=
    exists_pow_apply_le_geometric hA (spectralRadius_inv_smul_le_one hMnn hρ0 hrad)
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ R, R ∈ U ↔ ruleHeight (ρ⁻¹ • M) R ≤ 0 :=
    ⟨{R | ruleHeight (ρ⁻¹ • M) R ≤ 0}, fun _ => Iff.rfl⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ruleHeight_lt (k := 1) hMnn hρ0 (Nat.lt_succ_of_le ((hU R).1 hR))
      (by have := mt (hU S).2 hS; omega)
  have hzU : ∀ R, R ∉ U → z₀ R = 0 := fun R hR => hz R (by have := mt (hU R).2 hR; omega)
  have hpow : ∀ R ∈ U, ∀ S n, (M ^ n) R S ≤ K * q ^ n * ρ ^ n := fun R hR S n => by
    have h1 := hgeo R ((hU R).1 hR) S n
    rwa [inv_smul_pow_apply, div_le_iff₀ (pow_pos hρ0 n)] at h1
  obtain ⟨s, hsd⟩ : ∃ s : ℕ → ℝ, ∀ n, s n = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℕ → V → V → ℝ, ∀ i R S, Λ i R S = 0 :=
    ⟨fun _ _ _ => 0, fun _ _ _ => rfl⟩
  have hs : ∀ n, 0 < s n := fun n => by rw [hsd]; exact one_pos
  have hbound : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * s n * ρ ^ i :=
    fun R hR S i n _ => by
      rw [abs_of_nonneg (Matrix.pow_apply_nonneg hMnn i R S), hsd, mul_one]
      exact (hpow R hR S i).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hK (pow_le_one₀ hq0.le hq1.le)) (pow_pos hρ0 i).le)
  have hlim : ∀ i, ∀ R ∈ U, ∀ S,
      Tendsto (fun n => (M ^ (n - i)) R S / (s n * ρ ^ (n - i))) atTop (𝓝 (Λ i R S)) :=
    fun i R hR S => by
      rw [hΛd]
      have h1 : Tendsto (fun n : ℕ => K * q ^ (n - i)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
          (tendsto_sub_atTop_nat i)).const_mul K
        rwa [mul_zero] at this
      refine squeeze_zero (fun n => div_nonneg (Matrix.pow_apply_nonneg hMnn _ R S)
        (mul_pos (hs n) (pow_pos hρ0 _)).le) (fun n => ?_) h1
      rw [hsd, one_mul, div_le_iff₀ (pow_pos hρ0 _)]
      exact hpow R hR S (n - i)
  have hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => s k * σ ^ k := fun σ h0 h1 => by
    simp only [hsd, one_mul]
    exact summable_geometric_of_lt_one h0.le h1
  have hae := ae_tendsto_limitVector hM h2 hρ hcl z₀ hzU hs hss hK hbound le_rfl Λ hlim
  obtain ⟨-, hint, hL2, -, -, -⟩ :=
    tendsto_integral_sq_limitVector hM h2 hρ hcl z₀ hzU hs hss hK hbound le_rfl Λ hlim
  have hlv : ∀ ω S, limitVector M ρ z₀ Λ ω S = 0 := fun ω S => by simp [limitVector, hΛd]
  refine ⟨?_, fun S => ⟨fun n => ?_, ?_⟩, K * ∑ R, (z₀ R : ℝ), q,
    mul_nonneg hK (Finset.sum_nonneg fun R _ => Nat.cast_nonneg _), hq0, hq1, fun n S => ?_⟩
  · filter_upwards [hae] with ω h S
    have h1 := h.1 S
    simp only [hlv, hsd, one_mul] at h1
    exact h1
  · have h1 := hint n S
    simp only [hlv, hsd, one_mul, sub_zero] at h1
    exact h1
  · have h1 := hL2 S
    simp only [hlv, hsd, one_mul, sub_zero] at h1
    exact h1
  · rw [integral_generationVector hM z₀ n S]
    change ∑ R, (z₀ R : ℝ) * (M ^ n) R S ≤ _
    calc ∑ R, (z₀ R : ℝ) * (M ^ n) R S ≤ ∑ R, (z₀ R : ℝ) * (K * (q * ρ) ^ n) :=
          Finset.sum_le_sum fun R _ => by
            by_cases hR : R ∈ U
            · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [mul_pow, ← mul_assoc]
              exact hpow R hR S n
            · rw [hzU R hR, Nat.cast_zero, zero_mul, zero_mul]
      _ = K * (∑ R, (z₀ R : ℝ)) * (q * ρ) ^ n := by
          rw [← Finset.sum_mul]
          ring

/-- **The limit is not degenerate**: from a start with no rule of critical height `j + 2` or more,
its total mean is positive exactly when the start holds a rule of critical height at least `j + 1`.
Here the offspring laws are probability laws with mean matrix `M` and finite second moments,
`ρ > 1`, `H ≥ 1` is a period of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights
are those at the rate `ρ`. -/
theorem sum_integral_growthLimit_pos_iff (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) (r : ℕ) :
    0 < ∑ S, ∫ ω, growthLimit M ρ H j r z₀ ω S ∂offspringArrayLaw μ ↔
      ∃ R, z₀ R ≠ 0 ∧ j + 1 ≤ ruleHeight (ρ⁻¹ • M) R := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hA := inv_smul_apply_nonneg hMnn hρ0
  have hmean := (tendsto_div_pow_growthLimit hM h2 hMnn hρ hH hOL j z₀ hz r).2.2.1
  have e : ∑ S, ∫ ω, growthLimit M ρ H j r z₀ ω S ∂offspringArrayLaw μ =
      ∑ R, (z₀ R : ℝ) * ∑ S, powerLimit (ρ⁻¹ • M) H j r R S := by
    rw [Finset.sum_congr rfl fun S _ => (hmean S).2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun R _ => (Finset.mul_sum _ _ _).symm
  rw [e]
  constructor
  · intro h
    by_contra hne
    have h0 : ∀ R, (z₀ R : ℝ) * ∑ S, powerLimit (ρ⁻¹ • M) H j r R S = 0 := fun R => by
      by_cases hzR : z₀ R = 0
      · rw [hzR, Nat.cast_zero, zero_mul]
      · have hR2 : ruleHeight (ρ⁻¹ • M) R ≤ j + 1 := by
          by_contra h'
          exact hzR (hz R (by omega))
        have hR1 : ruleHeight (ρ⁻¹ • M) R ≤ j := by
          by_contra h'
          exact hne ⟨R, hzR, by omega⟩
        rw [le_antisymm (not_lt.1 ((sum_powerLimit_pos_iff hA hOL j r hR2).not.2 (by omega)))
          (Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j r R S), mul_zero]
    rw [Finset.sum_eq_zero fun R _ => h0 R] at h
    exact lt_irrefl _ h
  · rintro ⟨R, hzR, hR1⟩
    have hR2 : ruleHeight (ρ⁻¹ • M) R ≤ j + 1 := by
      by_contra h'
      exact hzR (hz R (by omega))
    exact Finset.sum_pos' (fun R' _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j r R' S))
      ⟨R, Finset.mem_univ R, mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hzR))
        ((sum_powerLimit_pos_iff hA hOL j r hR2).2 hR1)⟩

/-- **The order `ρ ^ n` is too small** at the order `j + 1`: almost surely, wherever a coordinate of
the limit vector at order `j + 1` is nonzero, the count of that rule over `ρ ^ n` tends to infinity
along `n = H m + r`. Here the offspring laws are probability laws with mean matrix `M` and finite
second moments, `ρ > 1`, `H ≥ 1` is a period of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and the
start has no rule of critical height `j + 3` or more at the rate `ρ`. -/
theorem tendsto_div_pow_atTop_of_growthLimit_ne_zero (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤) (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 1 + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) (r : ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, growthLimit M ρ H (j + 1) r z₀ ω S ≠ 0 →
      Tendsto (fun m : ℕ => (generationVector z₀ (H * m + r) ω S : ℝ) / ρ ^ (H * m + r))
        atTop atTop := by
  obtain ⟨hae, -, -, hnn⟩ := tendsto_div_pow_growthLimit hM h2 hMnn hρ hH hOL (j + 1) z₀ hz r
  have hρ0 : 0 < ρ := one_pos.trans hρ
  filter_upwards [hae, hnn] with ω h h0 S hS
  have hpos : 0 < growthLimit M ρ H (j + 1) r z₀ ω S := lt_of_le_of_ne (h0 S) (Ne.symm hS)
  have hn : Tendsto (fun m : ℕ => ((H * m + r : ℕ) : ℝ) ^ (j + 1)) atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero j)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_mul_add_const_atTop hH r))
  refine ((h S).pos_mul_atTop hpos hn).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hpos' : 0 < H * m + r := Nat.add_pos_left (Nat.mul_pos hH hm) r
  have hne : (((H * m + r : ℕ) : ℝ)) ^ (j + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 hpos'.ne')
  have := (pow_pos hρ0 (H * m + r)).ne'
  field_simp

end MultitypeGaltonWatson
