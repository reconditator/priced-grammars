/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ScaledIncrements
public import PricedGrammars.DerivationLaw.Growth.PowerLimits
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps

/-!
# The limit of the generations at the order `n ^ j ρ ^ n`

For a multitype branching process with mean matrix `M` and `ρ > 1`, the generations from rules of
critical height at most `j + 1` at the rate `ρ`, divided by `n ^ j ρ ^ n`, converge along the
residue classes modulo a period `H` of the powers of `ρ⁻¹ M`. The limit is an explicit series: the
start against the limit of the powers, plus every increment of the process against the limit of the
powers that follow it. The convergence is almost sure and in mean square.

## Main definitions

* `powerLimitTotal` — the row sums of the limits of the powers, summed over the residues.
* `shiftedPowerLimit` — the limits of the powers at the residue `r`, shifted back `i` steps.
* `growthLimit` — the limit vector, as a series in the increments.

## Main results

* `tendsto_sum_mul_generationVector_growthLimit`: generations paired with a bounded family turning
  with the generation converge, given summable increments.
* `tendsto_div_pow_growthLimit`: convergence along each residue class, almost surely and in mean
  square, with the mean of the limit.

## Modeling decisions

* The period `H` enters as `HasPowerLimitsMod (ρ⁻¹ • M) H`.
* Finite second moments of the offspring are assumed.

## Scope

* Which coordinates of the limit are nonzero is not treated here.

## Tags

multitype branching process, critical height, growth, mean square convergence
-/

@[expose] public section

open Matrix Filter MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The row sums of the limits of the powers, summed over the residues modulo `H`. -/
noncomputable def powerLimitTotal (A : Matrix V V ℝ) (H j : ℕ) (R : V) : ℝ :=
  ∑ q ∈ Finset.range H, ∑ S, powerLimit A H j q R S

/-- The total of the limits of the powers is zero at a rule of critical height at least `j + 2`. -/
theorem powerLimitTotal_eq_zero_of_lt_ruleHeight {A : Matrix V V ℝ} {H j : ℕ} {R : V}
    (hR : j + 2 ≤ ruleHeight A R) :
    powerLimitTotal A H j R = 0 :=
  Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun S _ => by rw [powerLimit, if_pos hR]

/-- A rule of critical height below `k` has no mean offspring at a rule of critical height at least
`k`. Here `M` is nonnegative, `ρ > 0`, and critical heights are those at the rate `ρ`. -/
theorem apply_eq_zero_of_ruleHeight_lt {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ)
    {k : ℕ} {R S : V} (hR : ruleHeight (ρ⁻¹ • M) R < k) (hS : k ≤ ruleHeight (ρ⁻¹ • M) S) :
    M R S = 0 := by
  by_contra h
  refine absurd hS (not_le.2 (ruleHeight_lt_of_apply_ne_zero (inv_smul_apply_nonneg hMnn hρ) hR ?_))
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (inv_pos.2 hρ).ne' h

/-- The limit of the powers of `ρ⁻¹ M` at scale `n ^ j` and at the residue of `r` shifted back
by `i` steps modulo `H`. -/
noncomputable def shiftedPowerLimit (M : Matrix V V ℝ) (ρ : ℝ) (H j r : ℕ) (i : ℕ) : V → V → ℝ :=
  powerLimit (ρ⁻¹ • M) H j (r + (H - 1) * i)

/-- On the rows of critical height at most `j + 1`, `M` applied to the shifted limit at `i + 1` is
`ρ` times the shifted limit at `i`. Here `M` is nonnegative, `ρ > 0`, `H ≥ 1` is a period of the
powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights are those at the rate `ρ`. -/
theorem sum_mul_shiftedPowerLimit {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ)
    {H : ℕ}
    (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j r i : ℕ) {R : V}
    (hR : ruleHeight (ρ⁻¹ • M) R ≤ j + 1) (S : V) :
    ∑ T, M R T * shiftedPowerLimit M ρ H j r (i + 1) T S = ρ * shiftedPowerLimit M ρ H j r i R S :=
      by
  have hA := inv_smul_apply_nonneg hMnn hρ
  have h1 := sum_mul_powerLimit hA hOL hH j (r + (H - 1) * (i + 1)) hR S
  have e : r + (H - 1) * (i + 1) + 1 = r + (H - 1) * i + H := by
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [e, powerLimit_add_period hA hOL] at h1
  unfold shiftedPowerLimit
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := hρ.ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- On the rows of critical height at most `j + 1`: the entries of `M ^ i`, `i ≤ n`, are at most a
constant times `(n + 1) ^ j ρ ^ i`, and along `n = H m + r` the entries of `M ^ (n - i)` over
`(n + 1) ^ j ρ ^ (n - i)` tend to the shifted limit at `i`. Here `M` is nonnegative, `ρ > 0`,
`H ≥ 1` is a period of the powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights are those
at the rate `ρ`. -/
theorem pow_bound_and_tendsto_shiftedPowerLimit {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) {H : ℕ}
    (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j r : ℕ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ R, ruleHeight (ρ⁻¹ • M) R ≤ j + 1 → ∀ S i n, i ≤ n →
      |(M ^ i) R S| ≤ K * Real.powScale j n * ρ ^ i) ∧
    (∀ i, ∀ R, ruleHeight (ρ⁻¹ • M) R ≤ j + 1 → ∀ S,
      Tendsto (fun n => (M ^ (n - i)) R S / (Real.powScale j n * ρ ^ (n - i)))
        (Filter.map (fun m : ℕ => H * m + r) atTop) (𝓝 (shiftedPowerLimit M ρ H j r i R S))) := by
  have hA := inv_smul_apply_nonneg hMnn hρ
  refine ⟨?_, fun i R hR S => ?_⟩
  · obtain ⟨K, hK, hb⟩ := exists_pow_apply_le_powScale hA hOL hH j
    refine ⟨K, hK, fun R hR S i n hin => ?_⟩
    have h1 := hb R hR S i
    rw [inv_smul_pow_apply, div_le_iff₀ (pow_pos hρ i)] at h1
    rw [abs_of_nonneg (Matrix.pow_apply_nonneg hMnn i R S)]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.powScale_mono j hin) hK) (pow_pos hρ i).le)
  · rw [tendsto_map'_iff]
    have h1 := (tendsto_powerLimit hA hOL j (r + (H - 1) * i) hR S).comp (tendsto_sub_atTop_nat i)
    have h2 := (Real.tendsto_powScale_sub_div j i).comp (tendsto_mul_add_const_atTop hH r)
    have h3 := h1.mul h2
    rw [mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop i] with m hm
    have e : H * (m - i) + (r + (H - 1) * i) = H * m + r - i := by
      obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, m = i + d := ⟨m - i, by omega⟩
      have e1 : i + d - i = d := by omega
      have e2 : H' + 1 - 1 = H' := by omega
      rw [e1, e2]
      have : (H' + 1) * (i + d) + r = (H' + 1) * d + (r + H' * i) + i := by ring
      omega
    simp only [Function.comp]
    rw [e, inv_smul_pow_apply]
    have := (Real.powScale_pos j (H * m + r - i)).ne'
    have := (Real.powScale_pos j (H * m + r)).ne'
    have := (pow_pos hρ (H * m + r - i)).ne'
    field_simp

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hOL : HasPowerLimitsMod A H)
include hA hOL

/-- The total of the limits of the powers is nonnegative. Here `A` is nonnegative and `H` is a
period of the powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimitTotal_nonneg (j : ℕ) (R : V) : 0 ≤ powerLimitTotal A H j R :=
  Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j q R S

/-- The row sum of the limit at one residue is at most the total over the residues. Here `A` is
nonnegative and `H ≥ 1` is a period of the powers of `A` (`HasPowerLimitsMod`). -/
theorem sum_powerLimit_le_total (hH : 0 < H) (j t : ℕ) (R : V) :
    ∑ S, powerLimit A H j t R S ≤ powerLimitTotal A H j R := by
  rw [powerLimit_mod hA hOL j t]
  exact Finset.single_le_sum (f := fun q => ∑ S, powerLimit A H j q R S)
    (fun q _ => Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j q R S)
    (Finset.mem_range.2 (Nat.mod_lt t hH))

/-- At a rule of critical height at most `j + 1`, the total of the limits of the powers is positive
exactly when the critical height is `j + 1`. Here `A` is nonnegative and `H ≥ 1` is a period of the
powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimitTotal_pos_iff (hH : 0 < H) (j : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) :
    0 < powerLimitTotal A H j R ↔ j + 1 ≤ ruleHeight A R := by
  constructor
  · intro h
    by_contra hd
    have : powerLimitTotal A H j R = 0 := Finset.sum_eq_zero fun q _ =>
      le_antisymm (not_lt.1 ((sum_powerLimit_pos_iff hA hOL j q hR).not.2 hd))
        (Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j q R S)
    rw [this] at h
    exact lt_irrefl _ h
  · intro hd
    exact lt_of_lt_of_le ((sum_powerLimit_pos_iff hA hOL j 0 hR).2 hd)
      (sum_powerLimit_le_total hA hOL hH j 0 R)

/-- The total of the limits of the powers is fixed by `A` on the rows of critical height at most
`j + 1`. Here `A` is nonnegative and `H ≥ 1` is a period of the powers of `A` (`HasPowerLimitsMod`).
-/
theorem sum_mul_powerLimitTotal (hH : 0 < H) (j : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) :
    ∑ T, A R T * powerLimitTotal A H j T = powerLimitTotal A H j R := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ q, f q = ∑ S, powerLimit A H j q R S := ⟨_, fun _ => rfl⟩
  have h1 : ∑ T, A R T * powerLimitTotal A H j T = ∑ q ∈ Finset.range H, f (q + 1) := by
    unfold powerLimitTotal
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm, hf]
    exact Finset.sum_congr rfl fun S _ => sum_mul_powerLimit hA hOL hH j q hR S
  have hper : f H = f 0 := by
    have := powerLimit_add_period hA hOL j 0
    rw [Nat.zero_add] at this
    rw [hf, hf, this]
  have e1 := Finset.sum_range_succ f H
  have e2 := Finset.sum_range_succ' f H
  have e3 : powerLimitTotal A H j R = ∑ q ∈ Finset.range H, f q :=
    Finset.sum_congr rfl fun q _ => (hf q).symm
  rw [h1, e3]
  linarith

/-- Every row sum of a limit at one residue is at least a fixed positive multiple of the total of
the limits of the powers. Here `A` is nonnegative and `H ≥ 1` is a period of the powers of `A`
(`HasPowerLimitsMod`). -/
theorem exists_mul_powerLimitTotal_le (hH : 0 < H) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t R, δ * powerLimitTotal A H j R ≤ ∑ S, powerLimit A H j t R S := by
  have hex : ∀ (R : V) (q : ℕ), ∃ d : ℝ, 0 < d ∧
      d * powerLimitTotal A H j R ≤ ∑ S, powerLimit A H j q R S := fun R q => by
    by_cases hk : powerLimitTotal A H j R = 0
    · exact ⟨1, one_pos, by
        rw [hk, mul_zero]
        exact Finset.sum_nonneg fun S _ => powerLimit_nonneg hA hOL j q R S⟩
    · have hkpos : 0 < powerLimitTotal A H j R :=
        lt_of_le_of_ne (powerLimitTotal_nonneg hA hOL j R) (Ne.symm hk)
      have hR : ruleHeight A R ≤ j + 1 := by
        by_contra h
        exact hk (powerLimitTotal_eq_zero_of_lt_ruleHeight (by omega))
      have hd := (powerLimitTotal_pos_iff hA hOL hH j hR).1 hkpos
      have hq := (sum_powerLimit_pos_iff hA hOL j q hR).2 hd
      exact ⟨(∑ S, powerLimit A H j q R S) / powerLimitTotal A H j R, div_pos hq hkpos,
        le_of_eq (div_mul_cancel₀ _ hk)⟩
  choose d hd0 hd using hex
  have hsum0 : 0 ≤ ∑ R, ∑ q ∈ Finset.range H, (d R q)⁻¹ :=
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun q _ => (inv_pos.2 (hd0 R q)).le
  have hpos : 0 < 1 + ∑ R, ∑ q ∈ Finset.range H, (d R q)⁻¹ := by linarith
  refine ⟨(1 + ∑ R, ∑ q ∈ Finset.range H, (d R q)⁻¹)⁻¹, inv_pos.2 hpos, fun t R => ?_⟩
  rw [powerLimit_mod hA hOL j t]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (powerLimitTotal_nonneg hA hOL j R)) (hd R (t % H))
  rw [inv_le_comm₀ hpos (hd0 R (t % H))]
  calc (d R (t % H))⁻¹ ≤ ∑ q ∈ Finset.range H, (d R q)⁻¹ :=
        Finset.single_le_sum (f := fun q => (d R q)⁻¹) (fun q _ => (inv_pos.2 (hd0 R q)).le)
          (Finset.mem_range.2 (Nat.mod_lt t hH))
    _ ≤ ∑ R', ∑ q ∈ Finset.range H, (d R' q)⁻¹ :=
        Finset.single_le_sum (f := fun R' => ∑ q ∈ Finset.range H, (d R' q)⁻¹)
          (fun R' _ => Finset.sum_nonneg fun q _ => (inv_pos.2 (hd0 R' q)).le) (Finset.mem_univ R)
    _ ≤ _ := by linarith

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a mean matrix `M`, on the rows of critical height at most `j + 1`, `M` applied to the total
of `ρ⁻¹ M` is `ρ` times the total. Here `M` is nonnegative, `ρ > 0`, `H ≥ 1` is a period of the
powers of `ρ⁻¹ M` (`HasPowerLimitsMod`), and critical heights are those at the rate `ρ`. -/
theorem sum_mul_powerLimitTotal_mean {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ}
    (hρ : 0 < ρ) {H : ℕ}
    (hH : 0 < H) (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) {R : V}
    (hR : ruleHeight (ρ⁻¹ • M) R ≤ j + 1) :
    ∑ T, M R T * powerLimitTotal (ρ⁻¹ • M) H j T = ρ * powerLimitTotal (ρ⁻¹ • M) H j R := by
  have h1 := sum_mul_powerLimitTotal (inv_smul_apply_nonneg hMnn hρ) hOL hH j hR
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := hρ.ne'
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp

end

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The limit vector** of the generations at the order `n ^ j ρ ^ n` along `n = H m + r`: the
start against the limit of the powers, plus every increment `Z (k + 1) - Z k M`, divided by
`ρ ^ (k + 1)`, against the limit of the powers that follow it. Where the series of increments does
not converge, its sum is read as zero. -/
noncomputable def growthLimit (M : Matrix V V ℝ) (ρ : ℝ) (H j r : ℕ) (z₀ : V → ℕ)
    (ω : ℕ → V × ℕ → V → ℕ) (S : V) : ℝ :=
  limitVector M ρ z₀ (shiftedPowerLimit M ρ H j r) ω S

/-- **Paired generations converge** on a path that stays on rules of critical height below `k` and
has summable increments: against a bounded family `Γ` with `M Γ (i + 1) = ρ Γ i` on those rows, the
sum of `Z_n R Γ n R / ρ ^ n` tends to the start against `Γ 0` plus the series of increments. Here
`M` is nonnegative, `ρ > 0`, and critical heights are those at the rate `ρ`. -/
theorem tendsto_sum_mul_generationVector_growthLimit {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    {ρ : ℝ} (hρ : 0 < ρ)
    {k : ℕ} {z₀ : V → ℕ} {ω : ℕ → V × ℕ → V → ℕ}
    (hsupp : ∀ n S, k ≤ ruleHeight (ρ⁻¹ • M) S → generationVector z₀ n ω S = 0)
    (hsum : ∀ R, Summable fun i => |incrementVector M z₀ i ω R| / ρ ^ (i + 1))
    {Γ : ℕ → V → ℝ}
    (hΓ : ∀ i R, ruleHeight (ρ⁻¹ • M) R < k → ∑ T, M R T * Γ (i + 1) T = ρ * Γ i R) {B : ℝ}
    (hB : ∀ i R, ruleHeight (ρ⁻¹ • M) R < k → |Γ i R| ≤ B) :
    Tendsto (fun n => ∑ R, (generationVector z₀ n ω R : ℝ) * Γ n R / ρ ^ n) atTop
      (𝓝 (∑ R, (z₀ R : ℝ) * Γ 0 R +
        ∑' i, ∑ R, incrementVector M z₀ i ω R / ρ ^ (i + 1) * Γ (i + 1) R)) := by
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ R, R ∈ U ↔ ruleHeight (ρ⁻¹ • M) R < k :=
    ⟨{R | ruleHeight (ρ⁻¹ • M) R < k}, fun _ => Iff.rfl⟩
  have h := tendsto_sum_linearRecursion (M := M) hρ (U := U)
    (fun R hR S hS => apply_eq_zero_of_ruleHeight_lt hMnn hρ ((hU R).1 hR)
      (not_lt.1 fun h => hS ((hU S).2 h)))
    (Zr := fun n R => (generationVector z₀ n ω R : ℝ))
    (fun n R hR => by
      simp only [hsupp n R (not_lt.1 fun h => hR ((hU R).2 h)), Nat.cast_zero])
    hsum (fun i R hR => hΓ i R ((hU R).1 hR)) (fun i R hR => hB i R ((hU R).1 hR))
  simp only [generationVector_zero] at h
  exact h

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)] {M : Matrix V V ℝ}

/-- Along `n = H m + r`, the generations over `(n + 1) ^ j ρ ^ n` converge to `growthLimit`, from a
start with no rule of critical height `j + 2` or more. The conclusion also gives the support of the
path, summable increments, measurability, convergence in mean square, the mean, nonnegativity and a
finite second moment of the limit. Here the offspring laws are probability laws with mean matrix `M`
and finite second moments, `ρ > 1`, `H ≥ 1` is a period of the powers of `ρ⁻¹ M`
(`HasPowerLimitsMod`), and critical heights are those at the rate `ρ`. -/
theorem tendsto_div_powScale_growthLimit (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤)
    (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) (r : ℕ) :
    (∀ᵐ ω ∂offspringArrayLaw μ,
      (∀ S, Tendsto (fun m : ℕ => (generationVector z₀ (H * m + r) ω S : ℝ) /
        (Real.powScale j (H * m + r) * ρ ^ (H * m + r))) atTop (𝓝 (growthLimit M ρ H j r z₀ ω S))) ∧
      (∀ n S, j + 2 ≤ ruleHeight (ρ⁻¹ • M) S → generationVector z₀ n ω S = 0) ∧
      (∀ R, Summable fun k => |incrementVector M z₀ k ω R| / ρ ^ (k + 1))) ∧
    (∀ S, AEStronglyMeasurable (fun ω => growthLimit M ρ H j r z₀ ω S) (offspringArrayLaw μ)) ∧
    (∀ m S, Integrable (fun ω => ((generationVector z₀ (H * m + r) ω S : ℝ) /
      (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2)
      (offspringArrayLaw μ)) ∧
    (∀ S, Tendsto (fun m : ℕ => ∫ ω, ((generationVector z₀ (H * m + r) ω S : ℝ) /
      (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2
      ∂offspringArrayLaw μ) atTop (𝓝 0)) ∧
    (∀ S, Integrable (fun ω => growthLimit M ρ H j r z₀ ω S) (offspringArrayLaw μ) ∧
      ∫ ω, growthLimit M ρ H j r z₀ ω S ∂offspringArrayLaw μ =
        ∑ R, (z₀ R : ℝ) * powerLimit (ρ⁻¹ • M) H j r R S) ∧
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, 0 ≤ growthLimit M ρ H j r z₀ ω S) ∧
    (∀ S, Integrable (fun ω => growthLimit M ρ H j r z₀ ω S ^ 2) (offspringArrayLaw μ)) := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  obtain ⟨U, hU⟩ : ∃ U : Set V, ∀ R, R ∈ U ↔ ruleHeight (ρ⁻¹ • M) R ≤ j + 1 :=
    ⟨{R | ruleHeight (ρ⁻¹ • M) R ≤ j + 1}, fun _ => Iff.rfl⟩
  have hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0 := fun R hR S hS =>
    apply_eq_zero_of_ruleHeight_lt (k := j + 2) hMnn hρ0 (Nat.lt_succ_of_le ((hU R).1 hR))
      (not_le.1 fun h => hS ((hU S).2 (Nat.le_of_lt_succ (Nat.lt_succ_of_le h))))
  have hzU : ∀ R, R ∉ U → z₀ R = 0 := fun R hR => hz R (not_le.1 fun h => hR ((hU R).2 h))
  obtain ⟨⟨K, hK, hbound⟩, hlim⟩ := pow_bound_and_tendsto_shiftedPowerLimit hMnn hρ0 hH hOL j r
  have hl : Filter.map (fun m : ℕ => H * m + r) atTop ≤ atTop := tendsto_mul_add_const_atTop hH r
  have hbU : ∀ R ∈ U, ∀ S i n, i ≤ n → |(M ^ i) R S| ≤ K * Real.powScale j n * ρ ^ i :=
    fun R hR => hbound R ((hU R).1 hR)
  have hlU : ∀ i, ∀ R ∈ U, ∀ S,
    Tendsto (fun n => (M ^ (n - i)) R S / (Real.powScale j n * ρ ^ (n - i)))
      (Filter.map (fun m : ℕ => H * m + r) atTop) (𝓝 (shiftedPowerLimit M ρ H j r i R S)) :=
    fun i R hR => hlim i R ((hU R).1 hR)
  have hss : ∀ σ : ℝ, 0 < σ → σ < 1 → Summable fun k => Real.powScale j k * σ ^ k :=
    fun σ h0 h1 => Real.summable_powScale_mul_pow j h0 h1
  have hae := ae_tendsto_limitVector hM h2 hρ hcl z₀ hzU (Real.powScale_pos j) hss hK hbU hl
    (shiftedPowerLimit M ρ H j r) hlU
  obtain ⟨hYm, hint, hL2, hmean, hnn, hY2⟩ :=
    tendsto_integral_sq_limitVector hM h2 hρ hcl z₀ hzU (Real.powScale_pos j) hss hK hbU hl
      (shiftedPowerLimit M ρ H j r) hlU
  refine ⟨?_, hYm, fun m S => hint (H * m + r) S, fun S => tendsto_map'_iff.1 (hL2 S),
    fun S => ⟨(hmean S).1, ?_⟩, hnn, hY2⟩
  · filter_upwards [hae] with ω h
    exact ⟨fun S => tendsto_map'_iff.1 (h.1 S),
      fun n S hS => h.2.2.1 n S fun hSU => by
        have := (hU S).1 hSU
        omega, h.2.2.2⟩
  · have h := (hmean S).2
    simp only [shiftedPowerLimit, Nat.mul_zero, Nat.add_zero] at h
    exact h

/-- **Convergence of the generations.** The offspring laws have finite second moments and mean
matrix `M`, `ρ > 1`, and `ρ⁻¹ M` has power limits along residues modulo `H`. From a start with
no rule of critical height `j + 2` or more, along `n = H m + r` the generation vector over `n ^
j ρ ^ n` converges to `growthLimit`, almost surely and in mean square; the limit is nonnegative
and its mean is the start against the limit of the powers. -/
theorem tendsto_div_pow_growthLimit (hM : HasMeanMatrix μ M)
    (h2 : ∀ R S, ∫⁻ x, (x S : ENNReal) ^ 2 ∂μ R ≠ ⊤)
    (hMnn : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • M) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • M) R → z₀ R = 0) (r : ℕ) :
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S,
      Tendsto (fun m : ℕ => (generationVector z₀ (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r))) atTop
        (𝓝 (growthLimit M ρ H j r z₀ ω S))) ∧
    (∀ S, (∀ m : ℕ, Integrable (fun ω => ((generationVector z₀ (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2)
        (offspringArrayLaw μ)) ∧
      Tendsto (fun m : ℕ => ∫ ω, ((generationVector z₀ (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2
        ∂offspringArrayLaw μ) atTop (𝓝 0)) ∧
    (∀ S, Integrable (fun ω => growthLimit M ρ H j r z₀ ω S) (offspringArrayLaw μ) ∧
      ∫ ω, growthLimit M ρ H j r z₀ ω S ∂offspringArrayLaw μ =
        ∑ R, (z₀ R : ℝ) * powerLimit (ρ⁻¹ • M) H j r R S) ∧
    (∀ᵐ ω ∂offspringArrayLaw μ, ∀ S, 0 ≤ growthLimit M ρ H j r z₀ ω S) := by
  obtain ⟨hae, hYm, hint, hL2, hmean, hnn, hY2⟩ :=
    tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH hOL j z₀ hz r
  have ha := Real.tendsto_powScale_div_pow_residue j hH r
  have hptI : ∀ (m : ℕ) (S : V) (ω : ℕ → V × ℕ → V → ℕ),
      ((generationVector z₀ (H * m + r) ω S : ℝ) /
      (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2 ≤
      2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j) ^ 2 *
        ((generationVector z₀ (H * m + r) ω S : ℝ) /
          (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2 +
      2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j - 1) ^ 2 *
        growthLimit M ρ H j r z₀ ω S ^ 2 := fun m S ω => by
    rw [← Real.div_mul_mul_div_eq_div_mul (a := (generationVector z₀ (H * m + r) ω S : ℝ))
      (c := ρ ^ (H * m + r))
      (d := ((H * m + r : ℕ) : ℝ) ^ j) (Real.powScale_pos j (H * m + r)).ne']
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (generationVector z₀ (H * m + r) ω S : ℝ) /
      (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) := ⟨_, rfl⟩
    obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j :=
      ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = growthLimit M ρ H j r z₀ ω S := ⟨_, rfl⟩
    rw [← hx, ← ha', ← hy]
    nlinarith [sq_nonneg (a * (x - y) - (a - 1) * y)]
  have hsqi : ∀ (S : V) (m : ℕ), Integrable (fun ω =>
      ((generationVector z₀ (H * m + r) ω S : ℝ) /
        (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2)
      (offspringArrayLaw μ) := fun S m =>
    (((hint m S).const_mul _).add ((hY2 S).const_mul _)).mono'
      ((((measurable_generationVector_real z₀ (H * m + r) S).div_const _).aemeasurable.sub
        (hYm S).aemeasurable).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hptI m S ω)
  refine ⟨?_, fun S => ⟨hsqi S, ?_⟩, hmean, hnn⟩
  · filter_upwards [hae] with ω h S
    have h3 := (h.1 S).mul ha
    rw [mul_one] at h3
    exact h3.congr fun m => Real.div_mul_mul_div_eq_div_mul (Real.powScale_pos j _).ne'
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ∫ ω, growthLimit M ρ H j r z₀ ω S ^ 2 ∂offspringArrayLaw μ :=
      ⟨_, rfl⟩
    have hlim0 : Tendsto (fun m : ℕ =>
        2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j) ^ 2 *
          (∫ ω, ((generationVector z₀ (H * m + r) ω S : ℝ) /
            (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2
            ∂offspringArrayLaw μ) +
        2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j - 1) ^ 2 * c) atTop (𝓝 0) := by
      have h1 := (((ha.pow 2).const_mul 2).mul (hL2 S)).add
        ((((ha.sub_const 1).pow 2).const_mul 2).mul_const c)
      simpa using h1
    refine squeeze_zero (fun m => integral_nonneg fun ω => sq_nonneg _) (fun m => ?_) hlim0
    have hpt := hptI m S
    calc ∫ ω, ((generationVector z₀ (H * m + r) ω S : ℝ) /
          (((H * m + r : ℕ) : ℝ) ^ j * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2
          ∂offspringArrayLaw μ
        ≤ ∫ ω, (2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j) ^ 2 *
          ((generationVector z₀ (H * m + r) ω S : ℝ) /
            (Real.powScale j (H * m + r) * ρ ^ (H * m + r)) - growthLimit M ρ H j r z₀ ω S) ^ 2 +
          2 * (Real.powScale j (H * m + r) / ((H * m + r : ℕ) : ℝ) ^ j - 1) ^ 2 *
            growthLimit M ρ H j r z₀ ω S ^ 2) ∂offspringArrayLaw μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
            (((hint m S).const_mul _).add ((hY2 S).const_mul _)) (ae_of_all _ hpt)
      _ = _ := by
          rw [integral_add ((hint m S).const_mul _) ((hY2 S).const_mul _), integral_const_mul,
            integral_const_mul, hc]

end

end MultitypeGaltonWatson
