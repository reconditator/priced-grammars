/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.PolynomialScale
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot
import PricedGrammars.Classical.NonnegMatrix.PrincipalBlockPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.NearLinearOrbitLimits
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# Limits of the powers of a nonnegative matrix

The limits of the powers of a nonnegative matrix of radius at most one, at the scale `(n + 1) ^ j`,
on the rows of critical height at most `j + 1`, along the residue classes modulo a number `H`. The
limits exist when `H` is a common length of closed walks of the rules of the critical classes, and
along all `n` when these classes are aperiodic. They turn with the residue: `A` times the limit at
`r` is the limit at `r + 1`.

## Main definitions

* `HasPowerLimitsMod` — `H` is a period of the powers of `A`.
* `powerLimit` — the limit of the powers.

## Main results

* `exists_tendsto_pow_mulVec_div_powScale`: the orbit of a nonnegative vector at the scale
  `(n + 1) ^ j`, from its limits at the binomial scales.
* `hasPowerLimitsMod_of_loop`, `hasPowerLimitsMod_one_of_aperiodic`: two sources of periods.
* `HasPowerLimitsMod.exists_tendsto_apply`: the entries of the powers at the scale.
* `sum_mul_powerLimit`: one step.
* `exists_pow_apply_le_geometric`, `exists_pow_apply_le_powScale`: bounds on the powers.

## Modeling decisions

* `powerLimit` is zero on the rows of critical height `j + 2` or more, where the scale does not
  serve; on the other rows it is the limit when `H` is a period.

## Scope

* Finitely many rules, radius at most one.

## Tags

nonnegative matrix, powers, critical height, period
-/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a critical class the orbit of a positive vector stays away from zero. Here `A` is
nonnegative. -/
theorem exists_pos_le_pow_mulVec_of_critical {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {x : V → ℝ}
    (hx : ∀ S, 0 < x S)
    {C : Set V} (hC : DepthTail.IsCriticalClass A C) {c : V} (hc : c ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ (A ^ n *ᵥ x) c := by
  classical
  have : Nonempty V := ⟨c⟩
  obtain ⟨u, v, rho, hrho, hu, hv, hu0, hv0, hum, hvm, huv⟩ :=
    Matrix.exists_class_perron_pair hA hC.1
  have h1 := Matrix.spectralRadius_blockOn_class hA hC.1.nonempty hrho hu hu0 hum
  rw [hC.2] at h1
  have hrho1 : rho = 1 := ENNReal.ofReal_eq_one.1 h1.symm
  subst hrho1
  rw [one_smul] at hvm
  have hvnn : ∀ S, 0 ≤ v S := fun S => by
    by_cases hS : S ∈ C
    · exact (hv S hS).le
    · rw [hv0 S hS]
  obtain ⟨S₀, hS₀⟩ := Finite.exists_min x
  obtain ⟨S₁, hS₁⟩ := Finite.exists_max v
  have hv1 : 0 < v S₁ := lt_of_lt_of_le (hv c hc) (hS₁ c)
  have hε : 0 < x S₀ / v S₁ := div_pos (hx S₀) hv1
  have hεx : ∀ S, x S₀ / v S₁ * v S ≤ x S := fun S =>
    calc x S₀ / v S₁ * v S ≤ x S₀ / v S₁ * v S₁ := mul_le_mul_of_nonneg_left (hS₁ S) hε.le
      _ = x S₀ := div_mul_cancel₀ _ hv1.ne'
      _ ≤ x S := hS₀ S
  have hpow : ∀ n, (A.blockOn C) ^ n *ᵥ v = v := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hvm, ih]
  refine ⟨x S₀ / v S₁ * v c, mul_pos hε (hv c hc), fun n => ?_⟩
  calc x S₀ / v S₁ * v c = x S₀ / v S₁ * ((A.blockOn C) ^ n *ᵥ v) c := by rw [hpow]
    _ = ∑ S, ((A.blockOn C) ^ n) c S * (x S₀ / v S₁ * v S) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ∑ S, (A ^ n) c S * x S := Finset.sum_le_sum fun S _ =>
        mul_le_mul (pow_blockOn_le_pow hA C n c S) (hεx S) (mul_nonneg hε.le (hvnn S))
          (Matrix.pow_apply_nonneg hA n c S)

/-- **The orbit of a nonnegative vector at the scale `(n + 1) ^ j`**, along a residue class, at a
rule of critical height at most `j + 1`: the limit exists and is positive exactly at height `j + 1`.
The hypothesis is geometric decay at height zero and positive limits at the binomial scales at
positive height. Here `A` is nonnegative and `H ≥ 1`. -/
theorem exists_tendsto_pow_mulVec_div_powScale {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ}
    (hH : 0 < H)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V}
    (hper : (ruleHeight A R = 0 → ∃ K₁ q : ℝ, 0 ≤ K₁ ∧ 0 < q ∧ q < 1 ∧
        ∀ n, (A ^ n *ᵥ x) R ≤ K₁ * q ^ n) ∧
      (∀ k, ruleHeight A R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
        Tendsto (fun m : ℕ => (A ^ (H * m + r) *ᵥ x) R / Real.binomScale k m) atTop (𝓝 c)))
    (j r : ℕ) (hR : ruleHeight A R ≤ j + 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧
      Tendsto (fun m : ℕ => (A ^ (H * m + r) *ᵥ x) R / Real.powScale j (H * m + r)) atTop (𝓝 κ) ∧
      (0 < κ ↔ j + 1 ≤ ruleHeight A R) := by
  have hD := isNearLinearOrbit_pow_mulVec hA hx
  have hw0 : ∀ n, 0 ≤ (A ^ n *ᵥ x) R := fun n => hD.w_nonneg n R
  obtain ⟨h0, hk⟩ := hper
  have hdeep : j + 1 ≤ ruleHeight A R ↔ ruleHeight A R = j + 1 := by omega
  rcases Nat.eq_zero_or_pos (ruleHeight A R) with h | h
  · obtain ⟨K₁, q, hK₁, hq0, hq1, hgeo⟩ := h0 h
    refine ⟨0, le_rfl, ?_, ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => by
      have := hdeep.1 h'; omega⟩⟩
    have h1 : Tendsto (fun m : ℕ => K₁ * q ^ (H * m + r)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
        (tendsto_mul_add_const_atTop hH r)).const_mul K₁
      rwa [mul_zero] at this
    refine squeeze_zero (fun m => div_nonneg (hw0 _) (Real.powScale_pos j _).le) (fun m => ?_) h1
    exact (div_le_self (hw0 _) (Real.one_le_powScale j _)).trans (hgeo _)
  · obtain ⟨k, hk'⟩ : ∃ k, ruleHeight A R = k + 1 := ⟨ruleHeight A R - 1, by omega⟩
    obtain ⟨c, hc, hlim⟩ := hk k hk' r
    by_cases hkj : k = j
    · subst hkj
      have hpos : 0 < c * (1 / (k.factorial : ℝ) * ((H : ℝ)⁻¹) ^ k) :=
        mul_pos hc (mul_pos (by positivity) (pow_pos (inv_pos.2 (Nat.cast_pos.2 hH)) k))
      refine ⟨_, hpos.le, ?_, iff_of_true hpos (hdeep.2 hk')⟩
      refine (hlim.mul (Real.tendsto_binomScale_div_powScale_residue k hH r)).congr fun m => ?_
      have := (Real.binomScale_pos k m).ne'
      field_simp
    · have hlt : k < j := by omega
      refine ⟨0, le_rfl, ?_, ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => by
        have := hdeep.1 h'; omega⟩⟩
      have h3 := hlim.mul (Real.tendsto_binomScale_div_powScale_zero hlt hH r)
      rw [mul_zero] at h3
      refine h3.congr fun m => ?_
      have := (Real.binomScale_pos k m).ne'
      field_simp

/-- **`H` is a period of the powers of `A`**: along every residue class modulo `H`, at every
rule of critical height at most `j + 1`, the orbit of each positive vector has a limit at the
scale `(n + 1) ^ j`, positive exactly at height `j + 1`. -/
def HasPowerLimitsMod (A : Matrix V V ℝ) (H : ℕ) : Prop :=
  ∀ x : V → ℝ, (∀ S, 0 < x S) → ∀ (j r : ℕ) (R : V), ruleHeight A R ≤ j + 1 → ∃ κ : ℝ, 0 ≤ κ ∧
    Tendsto (fun m : ℕ => (A ^ (H * m + r) *ᵥ x) R / Real.powScale j (H * m + r)) atTop (𝓝 κ) ∧
    (0 < κ ↔ j + 1 ≤ ruleHeight A R)

/-- A common length `H ≥ 1` of closed walks of the rules of the critical classes is a period, at
radius at most one. Here `A` is nonnegative. -/
theorem hasPowerLimitsMod_of_loop {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hloop : ∀ C, DepthTail.IsCriticalClass A C → ∀ c ∈ C, 0 < (A ^ H) c c) :
    HasPowerLimitsMod A H := fun _ hx j r R hR =>
  exists_tendsto_pow_mulVec_div_powScale hA hH (fun S => (hx S).le)
    (IsNearLinearOrbit.limit_residue_of_ruleHeight
      (isNearLinearOrbit_pow_mulVec hA fun S => (hx S).le) hrad
      (fun _ hC _ hc => exists_pos_le_pow_mulVec_of_critical hA hx hC hc) hH hloop R) j r hR

/-- With aperiodic critical classes, `1` is a period. Here `A` is nonnegative of spectral radius at
most one. -/
theorem hasPowerLimitsMod_one_of_aperiodic {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1)
    (hprim : ∀ C, DepthTail.IsCriticalClass A C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (A ^ k) a b) :
    HasPowerLimitsMod A 1 := fun x hx j r R hR => by
  obtain ⟨h0, hk⟩ := IsNearLinearOrbit.limit_of_ruleHeight
    (isNearLinearOrbit_pow_mulVec hA fun S => (hx S).le) hrad hprim
    (fun C hC c hc => exists_pos_le_pow_mulVec_of_critical hA hx hC hc) R
  refine exists_tendsto_pow_mulVec_div_powScale hA one_pos (fun S => (hx S).le)
    ⟨h0, fun k hk' r => ?_⟩ j r hR
  obtain ⟨c, hc, hlim⟩ := hk k hk'
  refine ⟨c, hc, ?_⟩
  have h := (hlim.comp (tendsto_add_atTop_nat r)).mul (Real.tendsto_binomScale_add_div k r)
  rw [mul_one] at h
  refine h.congr fun m => ?_
  have := (Real.binomScale_pos k (m + r)).ne'
  simp only [Function.comp, one_mul]
  rw [div_mul_div_cancel₀ this]

/-- **The entries of the powers at the scale `(n + 1) ^ j`** have limits along each residue class,
on a row of critical height at most `j + 1`. Here `A` is nonnegative and `H` is a period of the
powers of `A` (`HasPowerLimitsMod`). -/
theorem HasPowerLimitsMod.exists_tendsto_apply {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ}
    (hOL : HasPowerLimitsMod A H) (j r : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) (S : V) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun m : ℕ => (A ^ (H * m + r)) R S / Real.powScale j (H * m + r)) atTop (𝓝 L) := by
  obtain ⟨κ₁, -, h1, -⟩ := hOL (fun _ => (1 : ℝ)) (fun _ => one_pos) j r R hR
  obtain ⟨κ₂, -, h2, -⟩ := hOL (fun T => 1 + if T = S then (1 : ℝ) else 0)
    (fun T => by split_ifs <;> norm_num) j r R hR
  have h3 : Tendsto (fun m : ℕ => (A ^ (H * m + r)) R S / Real.powScale j (H * m + r)) atTop
      (𝓝 (κ₂ - κ₁)) := by
    refine (h2.sub h1).congr fun m => ?_
    rw [mulVec_one_add_single, ← sub_div, add_sub_cancel_left]
  exact ⟨_, ge_of_tendsto' h3 fun m =>
    div_nonneg (Matrix.pow_apply_nonneg hA _ R S) (Real.powScale_pos j _).le, h3⟩

open Classical in
/-- **The limit of the powers** at the scale `(n + 1) ^ j` along the residue class of `r` modulo
`H`, on the rows of critical height at most `j + 1`; zero on the other rows. It means nothing where
the entries have no limit; they have one when `A` is nonnegative and `H` is a period of its powers
(`tendsto_powerLimit`). -/
noncomputable def powerLimit (A : Matrix V V ℝ) (H j r : ℕ) (R S : V) : ℝ :=
  if j + 2 ≤ ruleHeight A R then 0
  else limUnder atTop fun m : ℕ => (A ^ (H * m + r)) R S / Real.powScale j (H * m + r)

/-- **Below every critical class** (critical height zero) the entries of the powers are
geometrically small. Here `A` is nonnegative of spectral radius at most one. -/
theorem exists_pow_apply_le_geometric {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧ q < 1 ∧
        ∀ R, ruleHeight A R ≤ 0 → ∀ S n, (A ^ n) R S ≤ K * q ^ n := by
  obtain ⟨K, q, hK, hq0, hq1, h⟩ :=
    IsNearLinearOrbit.exists_le_geometric (isNearLinearOrbit_pow_mulVec hA (x := fun _ => (1 : ℝ))
    fun _ => zero_le_one) hrad
  refine ⟨K, q, hK, hq0, hq1, fun R hR S n => le_trans ?_ (h n R hR)⟩
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact Finset.single_le_sum (f := fun S => (A ^ n) R S)
    (fun S _ => Matrix.pow_apply_nonneg hA n R S) (Finset.mem_univ S)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hOL : HasPowerLimitsMod A H)
include hA hOL

/-- When `H` is a period of the powers of `A` (`HasPowerLimitsMod`), the entries at the scale tend
to `powerLimit` on a row of critical height at most `j + 1`. Here `A` is nonnegative. -/
theorem tendsto_powerLimit (j r : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) (S : V) :
    Tendsto (fun m : ℕ => (A ^ (H * m + r)) R S / Real.powScale j (H * m + r)) atTop
      (𝓝 (powerLimit A H j r R S)) := by
  obtain ⟨L, -, hL⟩ := HasPowerLimitsMod.exists_tendsto_apply hA hOL j r hR S
  rw [powerLimit, if_neg (by omega), hL.limUnder_eq]
  exact hL

/-- The limit of the powers is nonnegative. Here `A` is nonnegative and `H` is a period of the
powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimit_nonneg (j r : ℕ) (R S : V) : 0 ≤ powerLimit A H j r R S := by
  by_cases hR : j + 2 ≤ ruleHeight A R
  · rw [powerLimit, if_pos hR]
  · exact ge_of_tendsto' (tendsto_powerLimit hA hOL j r (by omega) S) fun m =>
      div_nonneg (Matrix.pow_apply_nonneg hA _ R S) (Real.powScale_pos j _).le

/-- On a row of critical height at most `j + 1`, the row sum of the limit is positive exactly at
height `j + 1`. Here `A` is nonnegative and `H` is a period of the powers of `A`
(`HasPowerLimitsMod`). -/
theorem sum_powerLimit_pos_iff (j r : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) :
    0 < ∑ S, powerLimit A H j r R S ↔ j + 1 ≤ ruleHeight A R := by
  obtain ⟨κ, -, h1, hiff⟩ := hOL (fun _ => (1 : ℝ)) (fun _ => one_pos) j r R hR
  have h2 :
    Tendsto (fun m : ℕ => (A ^ (H * m + r) *ᵥ fun _ => (1 : ℝ)) R / Real.powScale j (H * m + r))
      atTop (𝓝 (∑ S, powerLimit A H j r R S)) := by
    refine (tendsto_finsetSum Finset.univ fun S _ =>
      tendsto_powerLimit hA hOL j r hR S).congr fun m => ?_
    simp only [Matrix.mulVec, dotProduct, mul_one, Finset.sum_div]
  rw [← tendsto_nhds_unique h1 h2]
  exact hiff

/-- The limit at residue `r + H` is the limit at `r`. Here `A` is nonnegative and `H` is a period of
the powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimit_add_period (j r : ℕ) : powerLimit A H j (r + H) = powerLimit A H j r := by
  funext R S
  by_cases hR : j + 2 ≤ ruleHeight A R
  · rw [powerLimit, powerLimit, if_pos hR, if_pos hR]
  · refine tendsto_nhds_unique (tendsto_powerLimit hA hOL j (r + H) (by omega) S) ?_
    refine ((tendsto_powerLimit hA hOL j r (by omega) S).comp (tendsto_add_atTop_nat 1)).congr
      fun m => ?_
    have e : H * (m + 1) + r = H * m + (r + H) := by ring
    simp only [Function.comp, e]

/-- The limit does not change when a multiple of `H` is added to the residue. Here `A` is
nonnegative and `H` is a period of the powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimit_add_mul (j r t : ℕ) : powerLimit A H j (r + H * t) = powerLimit A H j r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r + H * (t + 1) = r + H * t + H by ring, powerLimit_add_period hA hOL, ih]

/-- The limit depends on `r` modulo `H` only. Here `A` is nonnegative and `H` is a period of the
powers of `A` (`HasPowerLimitsMod`). -/
theorem powerLimit_mod (j r : ℕ) : powerLimit A H j r = powerLimit A H j (r % H) := by
  conv_lhs => rw [← Nat.mod_add_div r H]
  exact powerLimit_add_mul hA hOL j _ _

/-- **One step**: on a row of critical height at most `j + 1`, `A` times the limit at the residue
`r` is the limit at the residue `r + 1`. Here `A` is nonnegative and `H ≥ 1` is a period of the
powers of `A` (`HasPowerLimitsMod`). -/
theorem sum_mul_powerLimit (hH : 0 < H) (j r : ℕ) {R : V} (hR : ruleHeight A R ≤ j + 1) (S : V) :
    ∑ T, A R T * powerLimit A H j r T S = powerLimit A H j (r + 1) R S := by
  refine tendsto_nhds_unique ?_ (tendsto_powerLimit hA hOL j (r + 1) hR S)
  have h1 :
    Tendsto (fun m : ℕ => ∑ T, A R T * ((A ^ (H * m + r)) T S / Real.powScale j (H * m + r)) *
      (Real.powScale j (H * m + r) / Real.powScale j (H * m + r + 1))) atTop
      (𝓝 (∑ T, A R T * powerLimit A H j r T S * 1)) := by
    refine tendsto_finsetSum _ fun T _ => ?_
    have hr := (Real.tendsto_powScale_div_succ j).comp (tendsto_mul_add_const_atTop hH r)
    by_cases hT : A R T = 0
    · simp only [hT, zero_mul]
      exact tendsto_const_nhds
    · exact ((tendsto_powerLimit hA hOL j r
        (Nat.le_of_lt_succ (ruleHeight_lt_of_apply_ne_zero (k := j + 2) hA (by omega) hT))
            S).const_mul (A R T)).mul hr
  simp only [mul_one] at h1
  refine h1.congr fun m => ?_
  have e : H * m + (r + 1) = H * m + r + 1 := by ring
  rw [e, pow_succ', Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have := (Real.powScale_pos j (H * m + r)).ne'
  have := (Real.powScale_pos j (H * m + r + 1)).ne'
  field_simp

/-- **The bound**: on the rows of critical height at most `j + 1` the entries of `A ^ n` are at most
a constant times `(n + 1) ^ j`. Here `A` is nonnegative and `H ≥ 1` is a period of the powers of `A`
(`HasPowerLimitsMod`). -/
theorem exists_pow_apply_le_powScale (hH : 0 < H) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R, ruleHeight A R ≤ j + 1 → ∀ S n, (A ^ n) R S ≤ K * Real.powScale j n := by
  have hex : ∀ (R S : V) (r : ℕ), ∃ b : ℝ, 0 ≤ b ∧ (ruleHeight A R ≤ j + 1 →
      ∀ m : ℕ, (A ^ (H * m + r)) R S / Real.powScale j (H * m + r) ≤ b) := fun R S r => by
    by_cases hR : j + 2 ≤ ruleHeight A R
    · exact ⟨0, le_rfl, fun h => by omega⟩
    · obtain ⟨b, hb⟩ := (tendsto_powerLimit hA hOL j r (R := R) (by omega) S).bddAbove_range
      exact ⟨max b 0, le_max_right _ _, fun _ m =>
        (hb (Set.mem_range_self m)).trans (le_max_left _ _)⟩
  choose b hb0 hb using hex
  refine ⟨∑ R, ∑ S, ∑ r ∈ Finset.range H, b R S r,
    Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun r _ =>
      hb0 R S r, fun R hR S n => ?_⟩
  have h1 := hb R S (n % H) hR (n / H)
  rw [Nat.div_add_mod, div_le_iff₀ (Real.powScale_pos j n)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.powScale_pos j n).le)
  calc b R S (n % H) ≤ ∑ r ∈ Finset.range H, b R S r :=
        Finset.single_le_sum (f := fun r => b R S r) (fun r _ => hb0 R S r)
          (Finset.mem_range.2 (Nat.mod_lt n hH))
    _ ≤ ∑ S', ∑ r ∈ Finset.range H, b R S' r :=
        Finset.single_le_sum (f := fun S' => ∑ r ∈ Finset.range H, b R S' r)
          (fun S' _ => Finset.sum_nonneg fun r _ => hb0 R S' r) (Finset.mem_univ S)
    _ ≤ _ := Finset.single_le_sum (f := fun R' => ∑ S', ∑ r ∈ Finset.range H, b R' S' r)
          (fun R' _ => Finset.sum_nonneg fun S' _ => Finset.sum_nonneg fun r _ => hb0 R' S' r)
          (Finset.mem_univ R)

end

end PricedGrammars.DepthTail
