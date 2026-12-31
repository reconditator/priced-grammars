/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.PartialEquiv
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.TangentCalculus

/-!
# One rule with infinitely many terminal productions: a zero least fixed point

The one-rule skeleton `R → a_1 | a_2 | …`, every production terminal, at the share profile
`sp(a_k) = 2^{−k}`. At the charge `γ(a_k) = 4^{−k}` the series over the rule's productions
`Σ_k sp(a_k)/γ(a_k) = Σ_k 2^k` diverges: (RF) fails, the charged operator is identically `0` at the
rule, the least fixed point is `0`, and its pricing output is the identically zero row. Every charge
is positive while the least charge `γ_min` is `0`, an infimum not attained. At the charge `γ(a_k) =
(2/3)^k` the least charge is again `0` but the series `Σ_k (3/4)^k` converges: (RF) holds and the
least fixed point is positive, so the rule floor carries the positivity that the least charge does
not.

## Main definitions

* `CountableSkeleton.LeastFixedPointWitness.terminalSkeleton` — one rule, productions `a_{k+1}` for
  `k : ℕ`, all terminal.
* `CountableSkeleton.LeastFixedPointWitness.halfShares` — the profile `sp(a_{k+1}) = 2^{−(k+1)}`.
* `CountableSkeleton.LeastFixedPointWitness.quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.twoThirdsCharge` — the charges `4^{−(k+1)}` and
  `(2/3)^{k+1}`.

## Main results

* `CountableSkeleton.LeastFixedPointWitness.refsBoundedBy_zero` — no production of the terminal rule
  has a reference.
* `CountableSkeleton.LeastFixedPointWitness.isShareProfile_halfShares`,
  `CountableSkeleton.LeastFixedPointWitness.isPositiveCharge_quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.isPositiveCharge_twoThirdsCharge` — the data are a
  share profile and positive charges.
* `CountableSkeleton.LeastFixedPointWitness.not_hasPositiveRuleFloor_quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.chargedPhiAtShares_quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.chargedLfp_quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.pricingOutput_quarterCharge` — at `4^{−k}`: no (RF),
  the charged operator is `0`, the least fixed point is `0`, its pricing output is the zero row.
* `CountableSkeleton.LeastFixedPointWitness.leastCharge_quarterCharge`,
  `CountableSkeleton.LeastFixedPointWitness.leastCharge_twoThirdsCharge` — the least charge is
  `0` at both charges.
* `CountableSkeleton.LeastFixedPointWitness.hasPositiveRuleFloor_twoThirdsCharge`,
  `CountableSkeleton.LeastFixedPointWitness.chargedLfp_twoThirdsCharge_pos` — at
  `(2/3)^k`: (RF) holds and the least fixed point is positive.
* `CountableSkeleton.LeastFixedPointWitness.tsum_sq_mul_div_quarterCharge_pos`,
  `CountableSkeleton.LeastFixedPointWitness.chargedPhiAtShares_quarterCharge_lt_tsum_sq_mul_div` —
  at `4^{−k}`, at every vector, every probability vector on the productions of the rule has positive
  energy and the charged operator lies strictly below it: Thomson's infimum `0` is not attained.

## Modeling decisions

* **Productions indexed by `ℕ`.** The production `k : ℕ` stands for `a_{k+1}`, so every exponent
  is `k + 1`; the rule type is `Unit`.
* **The energy** is `flw_p²·γ_x(p)/m_p` in `[0, ∞]`, as in Thomson's principle for the charged
  operator; a probability vector is a function on the productions of the rule into `[0, ∞]` summing
  to one.

## Scope

This module is a witness: one hand-built skeleton with one rule and a rule with infinitely many
productions; nothing here is a result about every admissible grammar. It shows that (RF) cannot be
dropped from the positivity of the least fixed point, and that a vanishing least charge does not
decide it. It also shows that the positivity of the charged operator at the rule cannot be dropped
from the attainment of Thomson's infimum; it says nothing about rows where the rule floor is
positive.

## Tags

witness, countable skeleton, rule with infinitely many productions, rule floor, least charge, least
fixed point
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointWitness

/-- **One rule with infinitely many terminal productions** `R → a_1 | a_2 | …`: the rule is
`()`, its production `k : ℕ` is `a_{k+1}`, and no production references a rule. -/
abbrev terminalSkeleton : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- **The share profile** `sp(a_{k+1}) = 2^{−(k+1)}`. -/
def halfShares : ∀ R, terminalSkeleton.Production R → ℝ≥0∞ := fun _ (k : ℕ) => 2⁻¹ ^ (k + 1)

/-- **The charge** `γ(a_{k+1}) = 4^{−(k+1)}`. -/
def quarterCharge : ∀ R, terminalSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) => 4⁻¹ ^ (k + 1)

/-- **The charge** `γ(a_{k+1}) = (2/3)^{k+1}`. -/
def twoThirdsCharge : ∀ R, terminalSkeleton.Production R → ℝ≥0 := fun _ (k : ℕ) => (2 / 3) ^ (k + 1)

/-- Every production of the one rule is terminal. -/
theorem isTerminal (R : Unit) (k : terminalSkeleton.Production R) : terminalSkeleton.IsTerminal k
    := rfl

/-- The production charge is its charge, at every vector. Here the skeleton is the one rule with
terminal productions only. -/
theorem prodCharge_terminalSkeleton (γ : ∀ R, terminalSkeleton.Production R → ℝ≥0) (x : Unit → ℝ≥0∞)
    {R : Unit} (k : terminalSkeleton.Production R) : terminalSkeleton.prodCharge γ x k = γ R k := by
  simp [prodCharge]

/-- **The shares `2^{−(k+1)}` are a share profile**: positive, finite, summing to one. -/
theorem isShareProfile_halfShares : terminalSkeleton.IsShareProfile halfShares := by
  refine ⟨fun _ k => ⟨ENNReal.pow_pos (by norm_num) _, by simp [halfShares]⟩, fun _ => ?_⟩
  change ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The charge `4^{−(k+1)}` is positive. -/
theorem isPositiveCharge_quarterCharge : terminalSkeleton.IsPositiveCharge quarterCharge :=
  fun _ _ => by simp [quarterCharge]

/-- The charge `(2/3)^{k+1}` is positive. -/
theorem isPositiveCharge_twoThirdsCharge : terminalSkeleton.IsPositiveCharge twoThirdsCharge :=
  fun _ _ => by simp [twoThirdsCharge]

/-- The infimum of `c^{k+1}` over `k` is `0` for `c < 1`. -/
theorem iInf_pow_succ_eq_zero {c : ℝ≥0} (hc : c < 1) :
    ⨅ k : ℕ, ((c ^ (k + 1) : ℝ≥0) : ℝ≥0∞) = 0 := by
  refine le_antisymm ?_ zero_le
  have h : Tendsto (fun k : ℕ => ((c ^ (k + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (c : ℝ≥0∞))
      (by exact_mod_cast hc)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact ge_of_tendsto' h fun k => iInf_le _ k

/-- **The least charge is `0`** at `4^{−(k+1)}`, though every charge is positive. -/
theorem leastCharge_quarterCharge : terminalSkeleton.leastCharge quarterCharge = 0 := by
  rw [leastCharge, iInf_unique]
  exact iInf_pow_succ_eq_zero (by norm_num)

/-- **The least charge is `0`** at `(2/3)^{k+1}`, though every charge is positive. -/
theorem leastCharge_twoThirdsCharge : terminalSkeleton.leastCharge twoThirdsCharge = 0 := by
  rw [leastCharge, iInf_unique]
  exact iInf_pow_succ_eq_zero (by norm_num)

/-- **The series over the rule's productions diverges** at the charge `γ(a_{k+1}) = 4^{−(k+1)}`:
`Σ_k sp(a_k)/γ(a_k) = ∞`. Here the skeleton is the one rule with terminal productions only and the
shares are `sp(a_{k+1}) = 2^{−(k+1)}`. -/
theorem tsum_halfShares_div_quarterCharge (R : Unit) :
    ∑' k : terminalSkeleton.Production R, halfShares R k / (quarterCharge R k : ℝ≥0∞) = ⊤ := by
  refine top_le_iff.mp ((ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
    (ENNReal.tsum_le_tsum fun (k : ℕ) => ?_))
  change 1 ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (((4⁻¹ : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
  push_cast
  gcongr
  norm_num

/-- **The positive rule floor (RF) fails** at the charge `4^{−(k+1)}`. Here the skeleton is the one
rule with terminal productions only and the shares are `sp(a_{k+1}) = 2^{−(k+1)}`. -/
theorem not_hasPositiveRuleFloor_quarterCharge :
    ¬ terminalSkeleton.HasPositiveRuleFloor quarterCharge halfShares :=
  fun h => h () (tsum_halfShares_div_quarterCharge ())

/-- **The charged operator is `0`** at the rule, at every vector, at the charge `4^{−(k+1)}`. Here
the skeleton is the one rule with terminal productions only and the shares are
`sp(a_{k+1}) = 2^{−(k+1)}`. -/
theorem chargedPhiAtShares_quarterCharge (x : Unit → ℝ≥0∞) :
    terminalSkeleton.chargedPhiAtShares quarterCharge halfShares x = 0 := by
  funext R
  rw [chargedPhiAtShares_apply]
  simp_rw [prodCharge_terminalSkeleton]
  rw [tsum_halfShares_div_quarterCharge, ENNReal.inv_top, Pi.zero_apply]

/-- **The least fixed point is `0`** at the charge `4^{−(k+1)}`. Here the skeleton is the one rule
with terminal productions only and the shares are `sp(a_{k+1}) = 2^{−(k+1)}`.
-/
theorem chargedLfp_quarterCharge :
    terminalSkeleton.chargedLfp quarterCharge halfShares = 0 :=
  le_antisymm (chargedLfp_le_of_isSupersolution
    (chargedPhiAtShares_quarterCharge 0).le) zero_le

/-- **The pricing output at the least fixed point is the identically zero row** at the charge
`4^{−(k+1)}`. Here the skeleton is the one rule with terminal productions only and the shares are
`sp(a_{k+1}) = 2^{−(k+1)}`. -/
theorem pricingOutput_quarterCharge (R : Unit) (k : terminalSkeleton.Production R) :
    terminalSkeleton.pricingOutput quarterCharge halfShares
      (terminalSkeleton.chargedLfp quarterCharge halfShares) R k = 0 := by
  rw [pricingOutput_apply, chargedLfp_quarterCharge]
  simp

/-- **The positive rule floor (RF) holds** at the charge `γ(a_{k+1}) = (2/3)^{k+1}`:
`Σ_k sp(a_k)/γ(a_k) = Σ_k (3/4)^k < ∞`. Here the skeleton is the one rule with terminal productions
only and the shares are `sp(a_{k+1}) = 2^{−(k+1)}`.
-/
theorem hasPositiveRuleFloor_twoThirdsCharge :
    terminalSkeleton.HasPositiveRuleFloor twoThirdsCharge halfShares := by
  intro R
  have h : ∀ k : terminalSkeleton.Production R,
      halfShares R k / (twoThirdsCharge R k : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ (k + 1) := by
    intro (k : ℕ)
    change (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (((2 / 3 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) = _
    rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_pow,
      ← ENNReal.coe_div (by positivity), ← ENNReal.coe_pow, ← div_pow]
    norm_num
  simp_rw [h]
  change ∑' k : ℕ, ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ (k + 1) ≠ ⊤
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ?_) ENNReal.coe_ne_top
  refine (tsub_pos_of_lt ?_).ne'
  exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) < 1)

/-- **The least fixed point is positive** at the charge `(2/3)^{k+1}`, though the least charge is
`0` (`CountableSkeleton.LeastFixedPointWitness.leastCharge_twoThirdsCharge`). Here the skeleton is
the one rule with terminal productions only and the shares are `sp(a_{k+1}) = 2^{−(k+1)}`. -/
theorem chargedLfp_twoThirdsCharge_pos :
    0 < terminalSkeleton.chargedLfp twoThirdsCharge halfShares () :=
  chargedLfp_pos hasPositiveRuleFloor_twoThirdsCharge ()

/-- **On the witness every probability vector has positive energy**: at the shares
`sp(a_{k+1}) = 2^{−(k+1)}` and the charge `γ(a_{k+1}) = 4^{−(k+1)}`, for every vector `x` and
probability vector `flw` on the productions of the rule, `0 < Σ_k flw_k²·γ(a_k)/sp(a_k)`. Here the
skeleton is the one rule with terminal productions only.
-/
theorem tsum_sq_mul_div_quarterCharge_pos (x : Unit → ℝ≥0∞)
    (flw : terminalSkeleton.Production () → ℝ≥0∞) (hflw : ∑' p, flw p = 1) :
    0 < ∑' p, flw p ^ 2 * terminalSkeleton.prodCharge quarterCharge x p / halfShares () p :=
  tsum_sq_mul_div_pos (fun p => isPositiveCharge_quarterCharge () p)
    (fun p => (isShareProfile_halfShares.1 () p).2) x hflw

/-- **Thomson's infimum is not attained on the witness**: at the shares `sp(a_{k+1}) = 2^{−(k+1)}`
and the charge `γ(a_{k+1}) = 4^{−(k+1)}`, for every vector `x` and probability vector `flw` on the
productions of the rule, the charged operator at the rule lies strictly below the energy of `flw`.
Here the skeleton is the one rule with terminal productions only. -/
theorem chargedPhiAtShares_quarterCharge_lt_tsum_sq_mul_div (x : Unit → ℝ≥0∞)
    (flw : terminalSkeleton.Production () → ℝ≥0∞) (hflw : ∑' p, flw p = 1) :
    terminalSkeleton.chargedPhiAtShares quarterCharge halfShares x () <
      ∑' p, flw p ^ 2 * terminalSkeleton.prodCharge quarterCharge x p / halfShares () p := by
  rw [chargedPhiAtShares_quarterCharge x]
  exact tsum_sq_mul_div_quarterCharge_pos x flw hflw

/-- No production of the terminal rule has a reference. -/
theorem refsBoundedBy_zero : terminalSkeleton.RefsBoundedBy 0 := fun _ _ => by
  simp [refCount]

end LeastFixedPointWitness

end CountableSkeleton

end PricedGrammars

end
