/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableFamilyOfALawWitness
public import PricedGrammars.Witness.CountableFiniteRuleWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleChart

/-!
# Witnesses for the chart on countable skeletons

One-rule witnesses with a rule with countably infinitely many productions, for the chart under a
charge floor and the chart with finitely many rules.

* **The region depends on the charge.** On `R → a_k` (`k ≥ 1`), the law `Q(a_k) = 2^{−k}` has
  expected charge `1` at the unit charge, where it is its own exact read-off, and an infinite charge
  per node at the charge `γ(a_k) = 2^k`: it is the output of a profile at the first charge and of
  none at the second, so the images of the two charts differ (both charges have a floor).
* **Both finiteness clauses are needed.** The same law at `γ(a_k) = 2^k` has mean matrix `0` and
  spectral radius `0` but an infinite charge per node; the law `Q(ε) = 1/2`, `Q(⟨R⟩^k) = 3/(π²k²)`
  on `R → ε | ⟨R⟩^k` at the unit charge has charge per node `1` and an infinite mean, whose real
  reading has spectral radius `0`. Neither is the output of any profile at the charge named.
* **Without the positive rule floor (RF) the least fixed point can vanish.** On `R → a | p_1 | p_2 |
  …` with every `p_k` the loop `⟨R⟩`, at the charges `γ(a) = 1`, `γ(p_k) = 4^{−k}` and the law
  `2^{−(k+1)}`, the least fixed point at the exact read-off is `0` while the law's expected charge
  is `8/7`; read at the least fixed point, pricing after read-off does not return the law.
* **One profile on a rule with countably many productions.** On `R → t_k` (`k ≥ 0`, all terminal) at
  the charge `γ(t_k) = k + 1`, the law `2^{−(k+1)}` has expected charge `2`, its exact read-off is
  `(k + 1)/2^{k+2}`, and it is the only profile pricing the law; it is exact.

## Main definitions

* `CountableSkeleton.ChartWitness.succCharge` — the charge `γ(t_k) = k + 1` on the one-rule
  terminal skeleton.

## Main results

* `CountableSkeleton.ChartWitness.chartInv_unitCharge_halvingLaw`,
  `CountableSkeleton.ChartWitness.halvingLaw_mem_unitCharge`,
  `CountableSkeleton.ChartWitness.halvingLaw_not_mem_doublingCharge`,
  `CountableSkeleton.ChartWitness.image_chart_unitCharge_ne_doublingCharge` — the region depends
  on the charge.
* `CountableSkeleton.ChartWitness.realRadius_meanMatrix_halvingLaw`,
  `CountableSkeleton.ChartWitness.halvingLaw_rows_not_mem_image_chart_doublingCharge` — a finite
  mean matrix of spectral radius `0` with an infinite charge per node is outside the image.
* `CountableSkeleton.ChartWitness.isPositiveLaw_inverseSquareLaw`,
  `CountableSkeleton.ChartWitness.realRadius_meanMatrix_inverseSquareLaw`,
  `CountableSkeleton.ChartWitness.inverseSquareLaw_rows_not_mem_image_chart` — a finite charge per
  node with an infinite mean (real reading of radius `0`) is outside the image.
* `CountableSkeleton.ChartWitness.chart_chartInv_halfLaw_ne` — without (RF), the chart at the exact
  read-off is not the law.
* `CountableSkeleton.ChartWitness.expectedCharge_succCharge_halvingLaw`,
  `CountableSkeleton.ChartWitness.chartInv_succCharge_halvingLaw`,
  `CountableSkeleton.ChartWitness.existsUnique_chart_eq_halvingLaw`,
  `CountableSkeleton.ChartWitness.isExactProfile_chartInv_succCharge` — one exact profile on a
  rule with countably many productions.

## Modeling decisions

* The skeletons and laws are those of `PricedGrammars/Witness/CountableLeastFixedPointWitness.lean`,
  `PricedGrammars/Witness/CountableFamilyOfALawWitness.lean` and
  `PricedGrammars/Witness/CountableFiniteRuleWitness.lean`; production `k` of the terminal skeleton
  is the `k`-th terminal production.

## Scope

* Every witness here has one rule. The witnesses with infinitely many rules (an inexact least fixed
  point on a chain, the same law at a one-parameter family of fixed points on a chain) are not in
  this module (`CountableSkeleton.InexactChainWitness.not_isExactProfile`,
  `CountableSkeleton.InexactChainWitness.fibre`).

## Tags

witness, countable skeleton, chart, infinitely many productions, finite expected charge
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChartWitness

open LeastFixedPointWitness FamilyOfALawWitness FiniteRuleWitness

/-! ### The skeletons and charges -/

/-- The one-rule terminal skeleton is productive. -/
theorem productive_terminalSkeleton : terminalSkeleton.Productive :=
  fun _ => .step (0 : ℕ) fun _ h => (h rfl).elim

/-- The one-rule skeleton `R → ε | ⟨R⟩^k` is productive. -/
theorem productive_powerSkeleton : powerSkeleton.Productive :=
  fun _ => .step (0 : ℕ) fun _ h => (h (by simp)).elim

/-- The charge `γ(a_{k+1}) = 2^{k+1}` has a floor. -/
theorem hasChargeFloor_doublingCharge : terminalSkeleton.HasChargeFloor doublingCharge :=
  ⟨2, two_pos, fun _ (k : ℕ) => by
    change (2 : ℝ≥0) ≤ 2 ^ (k + 1)
    exact le_self_pow₀ one_le_two (Nat.succ_ne_zero k)⟩

/-- **The charge** `γ(t_k) = k + 1` on the one-rule terminal skeleton. -/
def succCharge : ∀ R, terminalSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) => k + 1

/-- The charge `γ(t_k) = k + 1` has a floor. -/
theorem hasChargeFloor_succCharge : terminalSkeleton.HasChargeFloor succCharge :=
  ⟨1, one_pos, fun _ _ => le_add_self⟩

/-! ### The law `2^{−(k+1)}` on the terminal skeleton -/

/-- The law `2^{−(k+1)}` is strictly positive. -/
theorem isPositiveLaw_halvingLaw : IsPositiveLaw halvingLaw :=
  fun _ (k : ℕ) => ENNReal.pow_pos (by norm_num) (k + 1)

/-- On the terminal skeleton the expected charge of the law is its charge per node (the mean matrix
is `0`). -/
theorem expectedCharge_halvingLaw (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0) :
    terminalSkeleton.expectedCharge γ halvingLaw.rows = terminalSkeleton.chargePerNode γ
        halvingLaw.rows
    := by
  rw [expectedCharge_eq, meanMatrix_halvingLaw, zero_smul, add_zero]

/-- **At the unit charge the law has finite expected charge**: it lies in `Lfc`. -/
theorem halvingLaw_mem_unitCharge :
    halvingLaw ∈ terminalSkeleton.lawsOfFiniteExpectedCharge terminalSkeleton.unitCharge :=
  ⟨isPositiveLaw_halvingLaw, fun R => by
    rw [expectedCharge_halvingLaw, chargePerNode_unitCharge]
    exact ENNReal.one_ne_top⟩

/-- **At the unit charge the law is its own exact read-off.** -/
theorem chartInv_unitCharge_halvingLaw :
    terminalSkeleton.chartInv terminalSkeleton.unitCharge halvingLaw = halvingLaw.rows := by
  funext R k
  rw [chartInv_apply, prodChargeAtExpected, prodCharge_terminalSkeleton,
      expectedCharge_halvingLaw,
    chargePerNode_unitCharge]
  simp [unitCharge]

/-- **At the charge `2^{k+1}` the law has infinite expected charge**: it is not in `Lfc`. -/
theorem halvingLaw_not_mem_doublingCharge :
    halvingLaw ∉ terminalSkeleton.lawsOfFiniteExpectedCharge doublingCharge := fun h =>
  h.2 () (by rw [expectedCharge_halvingLaw, chargePerNode_halvingLaw])

/-- **The region depends on the charge**: the images of the charts at the unit charge and at
`2^{k+1}` differ, though both charges have a floor. -/
theorem image_chart_unitCharge_ne_doublingCharge :
    terminalSkeleton.chart terminalSkeleton.unitCharge '' {m | terminalSkeleton.IsShareProfile m} ≠
      terminalSkeleton.chart doublingCharge '' {m | terminalSkeleton.IsShareProfile m} := by
  rw [image_chart productive_terminalSkeleton hasChargeFloor_unitCharge,
    image_chart productive_terminalSkeleton hasChargeFloor_doublingCharge]
  intro h
  have hmem : halvingLaw.rows ∈ ProperLaw.rows '' terminalSkeleton.lawsOfFiniteExpectedCharge
      doublingCharge := h ▸ ⟨halvingLaw, halvingLaw_mem_unitCharge, rfl⟩
  obtain ⟨Q, hQ, hQr⟩ := hmem
  exact halvingLaw_not_mem_doublingCharge (ProperLaw.rows_injective hQr ▸ hQ)

/-- **The mean matrix of the law has spectral radius `0`.** -/
theorem realRadius_meanMatrix_halvingLaw :
    (NonnegKernel.toMatrix (terminalSkeleton.meanMatrix halvingLaw.rows)).realRadius = 0 := by
  rw [Matrix.realRadius_unit (NonnegKernel.toMatrix_nonneg _ _ _), meanMatrix_halvingLaw]
  rfl

/-- **An infinite charge per node keeps the law out of the image**: at the charge `2^{k+1}` (a
floor), the law, whose mean matrix is finite of spectral radius `0`, is the output of no profile. -/
theorem halvingLaw_rows_not_mem_image_chart_doublingCharge :
    halvingLaw.rows ∉ terminalSkeleton.chart doublingCharge '' {m | terminalSkeleton.IsShareProfile
        m} := by
  rw [image_chart productive_terminalSkeleton hasChargeFloor_doublingCharge]
  rintro ⟨Q, hQ, hQr⟩
  exact halvingLaw_not_mem_doublingCharge (ProperLaw.rows_injective hQr ▸ hQ)

/-! ### The law `3/(π²k²)` on `R → ε | ⟨R⟩^k` -/

/-- The law `Q(ε) = 1/2`, `Q(⟨R⟩^k) = 3/(π²k²)` is strictly positive. -/
theorem isPositiveLaw_inverseSquareLaw : IsPositiveLaw inverseSquareLaw := fun _ (k : ℕ) => by
  change 0 < inverseSquareRow k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [inverseSquareRow]
  · refine lt_of_lt_of_le ?_ le_self_add
    exact ENNReal.ofReal_pos.mpr (by positivity)

/-- **The real reading of the infinite mean matrix has spectral radius `0`.** -/
theorem realRadius_meanMatrix_inverseSquareLaw :
    (NonnegKernel.toMatrix (powerSkeleton.meanMatrix inverseSquareLaw.rows)).realRadius = 0 := by
  rw [Matrix.realRadius_unit (NonnegKernel.toMatrix_nonneg _ _ _)]
  change (powerSkeleton.meanMatrix inverseSquareLaw.rows () ()).toReal = 0
  rw [meanMatrix_inverseSquareLaw, ENNReal.toReal_top]

/-- **An infinite mean keeps the law out of the laws of finite expected charge** at the unit charge.
-/
theorem inverseSquareLaw_not_mem_unitCharge :
    inverseSquareLaw ∉ powerSkeleton.lawsOfFiniteExpectedCharge powerSkeleton.unitCharge := by
  intro h
  refine h.2 () (top_le_iff.mp ?_)
  have hpos := expectedCharge_pos (isPositiveCharge_unitCharge (G := powerSkeleton))
    inverseSquareLaw ()
  calc ⊤ = powerSkeleton.meanMatrix inverseSquareLaw.rows () () *
        powerSkeleton.expectedCharge powerSkeleton.unitCharge inverseSquareLaw.rows () := by
          rw [meanMatrix_inverseSquareLaw, ENNReal.top_mul hpos.ne']
    _ ≤ (powerSkeleton.meanMatrix inverseSquareLaw.rows •
        powerSkeleton.expectedCharge powerSkeleton.unitCharge inverseSquareLaw.rows) () := by
          rw [NonnegKernel.smul_apply]
          exact ENNReal.le_tsum (f := fun S => powerSkeleton.meanMatrix inverseSquareLaw.rows () S *
            powerSkeleton.expectedCharge powerSkeleton.unitCharge inverseSquareLaw.rows S) ()
    _ ≤ powerSkeleton.expectedCharge powerSkeleton.unitCharge inverseSquareLaw.rows () := by
          conv_rhs => rw [expectedCharge_eq powerSkeleton.unitCharge inverseSquareLaw.rows]
          exact le_add_self

/-- **An infinite mean keeps the law out of the image**: at the unit charge, the law, whose charge
per node is `1` and whose real mean reading has spectral radius `0`, is the output of no profile. -/
theorem inverseSquareLaw_rows_not_mem_image_chart :
    inverseSquareLaw.rows ∉
      powerSkeleton.chart powerSkeleton.unitCharge '' {m | powerSkeleton.IsShareProfile m} := by
  rw [image_chart productive_powerSkeleton hasChargeFloor_unitCharge]
  rintro ⟨Q, hQ, hQr⟩
  exact inverseSquareLaw_not_mem_unitCharge (ProperLaw.rows_injective hQr ▸ hQ)

/-! ### Without the positive rule floor (RF): pricing after read-off at the least fixed point -/

/-- **Without the positive rule floor (RF) pricing after read-off is not the identity** at the least
fixed point: on the one-rule skeleton with a terminal production `a` and infinitely many loops
`p_k`, at the charges `γ(a) = 1`, `γ(p_k) = 4^{−k}`, the chart at the exact read-off of the law
`2^{−(k+1)}` (expected charge `8/7`) is not the law; the least fixed point there is `0`
(`CountableSkeleton.FiniteRuleWitness.expectedCharge_halfLaw`,
`CountableSkeleton.FiniteRuleWitness.chargedLfp_chartInv_halfLaw`). -/
theorem chart_chartInv_halfLaw_ne :
    loopSkeleton.chart loopCharge (loopSkeleton.chartInv loopCharge halfLaw) ≠ halfLaw.rows := by
  intro h
  have h0 := congrFun (congrFun h ()) (0 : ℕ)
  rw [chart_apply, chargedLfp_chartInv_halfLaw, pricingOutput, Pi.zero_apply, mul_zero,
    ENNReal.zero_div, halfLaw_rows] at h0
  exact (ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) _).ne h0

/-! ### One exact profile on a rule with countably many productions -/

/-- The series `Σ_k 2^{−(k+1)}·(k + 1) = 2`. -/
theorem tsum_inv_two_pow_mul_succ :
    ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ((k : ℝ≥0∞) + 1) = 2 := by
  have hr : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
  have hs : Summable fun n : ℕ => (n : ℝ) * 2⁻¹ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 : ∑' n : ℕ, (n : ℝ) * 2⁻¹ ^ n = 2 := by
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr]; norm_num
  have hshift : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * ((k : ℝ) + 1) =
      ∑' n : ℕ, (n : ℝ) * 2⁻¹ ^ n := by
    rw [hs.tsum_eq_zero_add]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
    congr 1
    funext k
    ring
  have hreal := hshift.trans h2
  have hnn : ∀ k : ℕ, 0 ≤ (2⁻¹ : ℝ) ^ (k + 1) * ((k : ℝ) + 1) := fun k => by positivity
  have hsum : Summable fun k : ℕ => (2⁻¹ : ℝ) ^ (k + 1) * ((k : ℝ) + 1) := by
    by_contra hc
    rw [tsum_eq_zero_of_not_summable hc] at hreal
    norm_num at hreal
  have hE := ENNReal.ofReal_tsum_of_nonneg hnn hsum
  rw [hreal, ENNReal.ofReal_ofNat] at hE
  refine Eq.trans ?_ hE.symm
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_add (by positivity) zero_le_one]
  simp

/-- **The charge per node of `2^{−(k+1)}` at the charge `k + 1` is `2`.** -/
theorem chargePerNode_succCharge_halvingLaw (R : Unit) :
    terminalSkeleton.chargePerNode succCharge halvingLaw.rows R = 2 := by
  rw [chargePerNode_apply, ← tsum_inv_two_pow_mul_succ]
  refine tsum_congr fun k => ?_
  rw [halvingLaw_rows]
  simp [succCharge]

/-- **The expected charge of `2^{−(k+1)}` at the charge `k + 1` is `2`.** -/
theorem expectedCharge_succCharge_halvingLaw :
    terminalSkeleton.expectedCharge succCharge halvingLaw.rows = fun _ => 2 := by
  rw [expectedCharge_halvingLaw]
  funext R
  exact chargePerNode_succCharge_halvingLaw R

/-- The law `2^{−(k+1)}` lies in `Lfc` at the charge `k + 1`. -/
theorem halvingLaw_mem_succCharge :
    halvingLaw ∈ terminalSkeleton.lawsOfFiniteExpectedCharge succCharge :=
  ⟨isPositiveLaw_halvingLaw, fun R => by
    rw [expectedCharge_succCharge_halvingLaw]
    exact ENNReal.ofNat_ne_top⟩

/-- **The exact read-off** of `2^{−(k+1)}` at the charge `k + 1` is `(k + 1)/2^{k+2}`. -/
theorem chartInv_succCharge_halvingLaw (R : Unit) (k : ℕ) :
    terminalSkeleton.chartInv succCharge halvingLaw R k = 2⁻¹ ^ (k + 2) * ((k : ℝ≥0∞) + 1) := by
  rw [chartInv_apply, prodChargeAtExpected, prodCharge_terminalSkeleton,
    expectedCharge_succCharge_halvingLaw]
  change 2⁻¹ ^ (k + 1) * ((k + 1 : ℝ≥0) : ℝ≥0∞) / 2 = _
  rw [div_eq_mul_inv]
  push_cast
  ring

/-- **Exactly one profile prices the law** `2^{−(k+1)}` at the charge `k + 1`: its exact
read-off. -/
theorem existsUnique_chart_eq_halvingLaw :
    ∃! m, terminalSkeleton.IsShareProfile m ∧ terminalSkeleton.chart succCharge m = halvingLaw.rows
        := by
  have hfl := hasChargeFloor_succCharge
  refine ⟨terminalSkeleton.chartInv succCharge halvingLaw,
    ⟨isShareProfile_chartInv hfl.hasPerRuleChargeFloor.isPositiveCharge
      halvingLaw_mem_succCharge.1 halvingLaw_mem_succCharge.2,
    chart_chartInv hfl halvingLaw_mem_succCharge.2⟩, ?_⟩
  rintro m ⟨hm, hc⟩
  exact (chartInv_eq_of_chart_eq_of_finite productive_terminalSkeleton hfl.hasPerRuleChargeFloor hm
    hc).symm

/-- **The exact read-off of `2^{−(k+1)}` at the charge `k + 1` is an exact profile.** -/
theorem isExactProfile_chartInv_succCharge :
    terminalSkeleton.IsExactProfile succCharge (terminalSkeleton.chartInv succCharge halvingLaw) :=
  isExactProfile_chartInv hasChargeFloor_succCharge halvingLaw_mem_succCharge.2

end ChartWitness

end CountableSkeleton

end PricedGrammars

end
