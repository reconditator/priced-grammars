/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedWellPosed
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSubcritical
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.NonnegFunPricing

/-!
# The chart at a charge that may be zero on referencing productions

A charge `γ ≥ 0` that is positive on every production referencing no rule (it may be zero on all
the others) on a productive skeleton, at a share vector, has exactly one strictly positive fixed
point `Γ̄`. The chart of a share vector is read at that fixed point, with no solve from zero.

## Main definitions

* `ZeroCharge.IsTerminalPositive` — `γ ≥ 0` and `γ > 0` on every production without references.
* `ZeroCharge.chartAtFixedPoint` — the pricing output at the strictly positive fixed point.

## Main results

* `ZeroCharge.chartAtFixedPoint_eq` — it is the pricing output at every strictly positive
  fixed point.
* `ZeroCharge.chartAtFixedPoint_eq_chart` — at a positive charge it is the library's chart
  `Skeleton.chart`.
* `ZeroCharge.expectedCharge_pos` — a proper, positive, subcritical law has a strictly positive
  expected charge at a terminal-positive charge.
* `ZeroCharge.chartInv_chartAtFixedPoint`, `ZeroCharge.chartAtFixedPoint_chartInv` — the read-off
  `m_p = n_R·Q(p|R)·Γ̄_Q(p)/Γ̄_Q(R)` and the chart are mutually inverse.
* `ZeroCharge.bijOn_chartAtFixedPoint` — the chart is a bijection from share vectors onto the
  proper, strictly positive, subcritical laws.

* `ZeroCharge.lstep_rate`, `ZeroCharge.spectralRadius_pow_le_one_sub_gap`,
  `ZeroCharge.spectralRadius_pow_eq_one_sub_gap` — `Γ̄ = s_L + M^L Γ̄`, `ρ^L ≤ 1 − δ_L`, and
  equality when `M^L Γ̄` is a multiple of `Γ̄` (`L ≥ 1`), with `s_L = Σ_{k<L} M^k d` and `δ_L` its
  relative floor.
* `ZeroCharge.tendsto_one_sub_gap_rpow`, `ZeroCharge.tendsto_one_sub_gap_rpow_real`,
  `ZeroCharge.lstep_rate_tendsto` — Gelfand: `(1 − δ_L)^{1/L} → ρ`.
* `ZeroCharge.lstepGap_succ_pos_iff`, `ZeroCharge.exists_reachWithin_card` — `δ_{L+1} > 0` iff every
  rule reaches a positively charged production within `L` reference steps, and that depth is below
  the number of rules.
* `ZeroCharge.tendsto_chargedIter_of_terminalPositive` — the fair iteration from a nonnegative
  start is eventually strictly positive and converges to the fixed point (positivity layers by
  reach depth, then a sandwich between the iterates from `t₁Γ̄` and `t₂Γ̄`);
  `ZeroCharge.tendsto_chargedIter_of_posState` is its strictly positive half.

## Modeling decisions

* Share vectors are the library's normalised ones (the shares at a rule sum to its production
  count); a family of positive shares "up to a positive factor per rule" is represented by its
  normalisation, which prices to the same law.
* `chartAtFixedPoint` picks the strictly positive fixed point by choice and is `0` where there is
  none; under the hypotheses of every theorem there is exactly one.
* A vanishing term of the harmonic sum reads as `0` (`0⁻¹ = 0`), as in the library's operator.
* Schedules read the current values.

## Scope

Finite skeletons only. Nothing here uses the solve from zero. Witnesses that the hypotheses are
needed are not given here, nor monotonicity of the operator at states with a zero entry.
The charge must be nonnegative and positive at the productions that reference no rule.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace ZeroCharge

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A charge is **terminal-positive** when it is nonnegative and strictly positive on every
production that references no rule; on the productions that reference a rule it may be zero. -/
def IsTerminalPositive (G : Skeleton V) (γ : G.ProdFun) : Prop :=
  (∀ R (p : G.Production R), 0 ≤ γ R p) ∧
    ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → 0 < γ R p

lemma IsTerminalPositive.noFreeDerivation {γ : G.ProdFun} (h : IsTerminalPositive G γ) :
    G.NoFreeDerivation γ :=
  (noFreeDerivation_iff γ).mpr fun R p hp => (h.2 R p hp).ne'

lemma isTerminalPositive_of_isPositiveCharge {γ : G.ProdFun} (h : G.IsPositiveCharge γ) :
    IsTerminalPositive G γ :=
  ⟨fun R p => (h R p).le, fun R p _ => h R p⟩

open Classical in
/-- **The chart read at the fixed point**: the pricing output at the strictly positive fixed point
of the operator at shares, with no solve from zero; `0` where there is none. -/
noncomputable def chartAtFixedPoint (γ m : G.ProdFun) : G.ProdFun :=
  if h : ∃ Γ : V → ℝ, (∀ R, 0 < Γ R) ∧ G.IsNonnegFixedPoint γ m Γ then
    G.pricingOutput γ m h.choose else fun _ _ => 0

/-- The chart is the pricing output at every strictly positive fixed point. Here `G` is productive,
`m` is a share vector and the charge `γ` is terminal-positive. -/
theorem chartAtFixedPoint_eq (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m) {Γ : V → ℝ} (hpos : ∀ R, 0 < Γ R)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : chartAtFixedPoint γ m = G.pricingOutput γ m Γ := by
  classical
  have hex : ∃ Γ : V → ℝ, (∀ R, 0 < Γ R) ∧ G.IsNonnegFixedPoint γ m Γ := ⟨Γ, hpos, hΓ⟩
  have h := (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).1
  obtain ⟨Γ₀, _, hu⟩ := h
  have h1 : hex.choose = Γ₀ := hu _ hex.choose_spec
  have h2 : Γ = Γ₀ := hu _ ⟨hpos, hΓ⟩
  simp only [chartAtFixedPoint, dif_pos hex, h1, h2]

/-- At a positive charge the chart read at the fixed point is `Skeleton.chart`. Here `G` is
productive and `m` a share vector. -/
theorem chartAtFixedPoint_eq_chart (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    chartAtFixedPoint γ m = G.chart γ m := by
  classical
  have ht := isTerminalPositive_of_isPositiveCharge hγ
  obtain ⟨Γ, hΓ, -⟩ := (existsUnique_pos_isNonnegFixedPoint_of_nonneg ht.1 hG ht.2 hm).1
  rw [chartAtFixedPoint_eq hG ht hm hΓ.1 hΓ.2, ChargedLfp.chart_eq_pricingOutput hγ hm.1 hΓ.2]

/-- The chart read at the fixed point maps share vectors to proper, strictly positive, subcritical
laws. Here `G` is productive and `γ` is terminal-positive. -/
theorem chartAtFixedPoint_mem [DecidableEq V] (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m) :
    G.IsProperLaw (chartAtFixedPoint γ m) ∧ G.IsPositiveLaw (chartAtFixedPoint γ m) ∧
      G.IsSubcriticalLaw (chartAtFixedPoint γ m) := by
  obtain ⟨Γ, hΓ, -⟩ := (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).1
  obtain ⟨-, -, hP, hPos, hS, -⟩ :=
    (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).2 Γ hΓ.1 hΓ.2
  rw [chartAtFixedPoint_eq hG hγ hm hΓ.1 hΓ.2]
  exact ⟨hP, hPos, hS⟩

/-! ### Reading a law -/

section Reading

variable [DecidableEq V]

/-- At a terminal-positive charge, a proper, strictly positive, subcritical law has a strictly
positive expected charge. Here `G` is productive. -/
theorem expectedCharge_pos {γ Q : G.ProdFun} (hG : G.Productive) (hγ : IsTerminalPositive G γ)
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) (R : V) :
    0 < G.expectedCharge γ Q R := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQ.1
  have hdnn : ∀ i, 0 ≤ G.chargePerNode γ Q i := chargePerNode_nonneg hγ.1 hQ.1
  have hE0 : ∀ i, 0 ≤ G.expectedCharge γ Q i := fun i => Matrix.neumannSolve_nonneg hMnn hdnn i
  have haff := ChargedChartBijection.expectedCharge_eq_affine hsub γ
  have hmono : ∀ k, ∀ i, ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q) i ≤
      G.expectedCharge γ Q i := by
    intro k
    induction k with
    | zero =>
        intro i
        have h := congrFun haff i
        have : 0 ≤ (G.meanMatrix Q *ᵥ G.expectedCharge γ Q) i := Matrix.mulVec_nonneg hMnn hE0 i
        simp only [pow_zero, Matrix.one_mulVec]
        rw [Pi.add_apply] at h
        linarith
    | succ k ih =>
        intro i
        have h := congrFun haff i
        have hd : 0 ≤ G.chargePerNode γ Q i := hdnn i
        have hle : (G.meanMatrix Q *ᵥ ((G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q)) i ≤
            (G.meanMatrix Q *ᵥ G.expectedCharge γ Q) i := by
          have hsub0 : 0 ≤ (G.meanMatrix Q *ᵥ (G.expectedCharge γ Q -
              (G.meanMatrix Q ^ k) *ᵥ G.chargePerNode γ Q)) i :=
            Matrix.mulVec_nonneg hMnn (fun j => sub_nonneg.2 (ih j)) i
          rw [Matrix.mulVec_sub] at hsub0
          simp only [Pi.sub_apply] at hsub0
          linarith
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        rw [Pi.add_apply] at h
        linarith
  have hP := hpos
  have hnfd := hγ.noFreeDerivation
  obtain ⟨k, hk⟩ := exists_pow_mulVec_chargePerNode_pos hγ.1 hP
    (IsProductive.reachesCharged hγ.1 hnfd (hG R))
  exact lt_of_lt_of_le hk (hmono k R)

theorem prodChargeAtExpected_pos {γ Q : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (R : V) (p : G.Production R) :
    0 < G.prodChargeAtExpected γ Q R p :=
  NoFreeDerivation.prodCharge_pos hγ.1 hγ.noFreeDerivation
    (expectedCharge_pos hG hγ hQ hpos hsub) p

/-- The shares read off a safe law are a share vector. Here `G` is productive and `γ` is
terminal-positive. -/
theorem isShareVector_chartInv {γ Q : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : G.IsShareVector (G.chartInv γ Q) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rw [chartInv_apply]
    exact div_pos (mul_pos
      (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) (hpos R p))
      (prodChargeAtExpected_pos hG hγ hQ hpos hsub R p)) (expectedCharge_pos hG hγ hQ hpos hsub R)
  · have hE := (expectedCharge_pos hG hγ hQ hpos hsub R).ne'
    simp only [chartInv_apply]
    rw [← Finset.sum_div, div_eq_iff hE]
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ChargedChartBijection.sum_mul_prodChargeAtExpected hsub γ R]

/-- The expected charge of a safe law is a fixed point at the shares read off (strictly positive by
`ZeroCharge.expectedCharge_pos`), and pricing there returns the law. Here `G` is productive and `γ`
is terminal-positive. -/
theorem isNonnegFixedPoint_chartInv_expectedCharge {γ Q : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    G.IsNonnegFixedPoint γ (G.chartInv γ Q) (G.expectedCharge γ Q) ∧
      G.pricingOutput γ (G.chartInv γ Q) (G.expectedCharge γ Q) = Q :=
  ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq
    (expectedCharge_pos hG hγ hQ hpos hsub) (prodChargeAtExpected_pos hG hγ hQ hpos hsub)
    (fun R => hQ.2 R)
    fun R p => mul_prodChargeAtExpected_eq (expectedCharge_pos hG hγ hQ hpos hsub R).ne' p

/-- **Pricing the shares read off a law returns the law.** Here `G` is productive, `Q` is proper,
strictly positive and subcritical, and the charge `γ` is terminal-positive. -/
theorem chartAtFixedPoint_chartInv {γ Q : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : chartAtFixedPoint γ (G.chartInv γ Q) = Q := by
  have hm := isShareVector_chartInv hG hγ hQ hpos hsub
  have h := isNonnegFixedPoint_chartInv_expectedCharge hG hγ hQ hpos hsub
  rw [chartAtFixedPoint_eq hG hγ hm (expectedCharge_pos hG hγ hQ hpos hsub) h.1]
  exact h.2

/-- **Reading off the chart of a share vector returns the share vector.** Here `G` is productive and
`γ` is terminal-positive. -/
theorem chartInv_chartAtFixedPoint {γ m : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m) :
    G.chartInv γ (chartAtFixedPoint γ m) = m := by
  obtain ⟨Γ, hΓ, -⟩ := (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).1
  obtain ⟨hpay, -, -, -, hsc, hE⟩ :=
    (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).2 Γ hΓ.1 hΓ.2
  rw [chartAtFixedPoint_eq hG hγ hm hΓ.1 hΓ.2]
  funext R p
  have hwp := (hpay R p).ne'
  have hWR := (hΓ.1 R).ne'
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hprod : G.prodChargeAtExpected γ (G.pricingOutput γ m Γ) R p = G.prodCharge γ Γ p := by
    rw [prodChargeAtExpected_apply, prodCharge, ← hE]
  rw [chartInv_apply, hprod, ← hE, pricingOutput_apply]
  field_simp

/-- **The chart, read at the fixed point, is a bijection** from share vectors onto the proper,
strictly positive, subcritical laws, at a terminal-positive charge (one that may be zero on
referencing productions). Here `G` is productive. -/
theorem bijOn_chartAtFixedPoint {γ : G.ProdFun} (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) :
    Set.BijOn (chartAtFixedPoint γ) {m | G.IsShareVector m}
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} :=
  ⟨fun _ hm => chartAtFixedPoint_mem hG hγ hm,
    fun m₁ hm₁ m₂ hm₂ h => by
      rw [← chartInv_chartAtFixedPoint hG hγ hm₁, ← chartInv_chartAtFixedPoint hG hγ hm₂, h],
    fun Q hQ => ⟨G.chartInv γ Q, isShareVector_chartInv hG hγ hQ.1 hQ.2.1 hQ.2.2,
      chartAtFixedPoint_chartInv hG hγ hQ.1 hQ.2.1 hQ.2.2⟩⟩



/-- The `L`-step sum `s_L = Σ_{k<L} M^k d`. -/
def lstepSum (M : Matrix V V ℝ) (d : V → ℝ) (L : ℕ) : V → ℝ :=
  ∑ k ∈ Finset.range L, (M ^ k) *ᵥ d

/-- The relative floor `δ_L = min_R s(R)/Γ(R)`. JUNK VALUES: `0` on an empty rule type; a rule with
`Γ(R) = 0` enters with the value `0`. -/
noncomputable def lstepGap (Γ s : V → ℝ) : ℝ := ⨅ R, s R / Γ R

/-- **Reach depth at most `j`**: a rule has a production of positive charge, or (for `j ≥ 1`)
a production referencing a rule of reach depth at most `j − 1`. -/
def ReachWithin (γ : G.ProdFun) : ℕ → V → Prop
  | 0, R => ∃ p : G.Production R, 0 < γ R p
  | j + 1, R => (∃ p : G.Production R, 0 < γ R p) ∨
      ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ ReachWithin γ j S

end Reading

variable [DecidableEq V]

lemma pow_nonneg_entry {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

/-- Unrolling an affine identity `Γ = d + M Γ`. -/
theorem eq_lstepSum_add_pow_mulVec_of_affine {M : Matrix V V ℝ} {d Γ : V → ℝ}
    (h : Γ = d + M *ᵥ Γ) (L : ℕ) : Γ = lstepSum M d L + (M ^ L) *ᵥ Γ := by
  induction L with
  | zero => simp [lstepSum]
  | succ L ih =>
      have h2 : (M ^ L) *ᵥ Γ = (M ^ L) *ᵥ d + (M ^ (L + 1)) *ᵥ Γ := by
        conv_lhs => rw [h]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
      calc Γ = lstepSum M d L + (M ^ L) *ᵥ Γ := ih
        _ = lstepSum M d (L + 1) + (M ^ (L + 1)) *ᵥ Γ := by
          have hs : lstepSum M d (L + 1) = lstepSum M d L + (M ^ L) *ᵥ d := by
            simp [lstepSum, Finset.sum_range_succ]
          rw [h2, hs, add_assoc]

section Gap

variable {M : Matrix V V ℝ} {d Γ : V → ℝ}

lemma lstepGap_le (L : ℕ) (R : V) :
    lstepGap Γ (lstepSum M d L) ≤ lstepSum M d L R / Γ R :=
  ciInf_le (Set.finite_range _).bddBelow R

lemma exists_eq_lstepGap [Nonempty V] (L : ℕ) :
    ∃ R, lstepSum M d L R / Γ R = lstepGap Γ (lstepSum M d L) :=
  exists_eq_ciInf_of_finite

/-- **`M^L Γ̄ ≤ (1 − δ_L) Γ̄`**, with `δ_L` the relative floor of `s_L = Σ_{k<L} M^k d` over `Γ̄`.
Here `Γ̄` is a strictly positive vector with `Γ̄ = d + M Γ̄`. -/
theorem pow_mulVec_le_gap (hΓ : ∀ R, 0 < Γ R) (h : Γ = d + M *ᵥ Γ) (L : ℕ) (R : V) :
    ((M ^ L) *ᵥ Γ) R ≤ (1 - lstepGap Γ (lstepSum M d L)) * Γ R := by
  have h1 := congrFun (eq_lstepSum_add_pow_mulVec_of_affine h L) R
  have h2 := lstepGap_le (Γ := Γ) (M := M) (d := d) L R
  rw [le_div_iff₀ (hΓ R)] at h2
  simp only [Pi.add_apply] at h1
  nlinarith

/-- Equality at some rule: `1 − δ_L` is the maximum of `(M^L Γ̄)_R/Γ̄_R` (no rule exceeds it, by
`ZeroCharge.pow_mulVec_le_gap`). Here `Γ̄` is a strictly positive vector with `Γ̄ = d + M Γ̄`, and
`δ_L` is the relative floor of `Σ_{k<L} M^k d` over `Γ̄`. -/
theorem exists_pow_mulVec_eq_gap [Nonempty V] (hΓ : ∀ R, 0 < Γ R) (h : Γ = d + M *ᵥ Γ) (L : ℕ) :
    ∃ R, ((M ^ L) *ᵥ Γ) R = (1 - lstepGap Γ (lstepSum M d L)) * Γ R := by
  obtain ⟨R, hR⟩ := exists_eq_lstepGap (Γ := Γ) (M := M) (d := d) L
  refine ⟨R, ?_⟩
  have h1 := congrFun (eq_lstepSum_add_pow_mulVec_of_affine h L) R
  simp only [Pi.add_apply] at h1
  have h3 : lstepSum M d L R = lstepGap Γ (lstepSum M d L) * Γ R := by
    rw [← hR]; field_simp [(hΓ R).ne']
  linarith

/-- **`ρ^L ≤ 1 − δ_L`** for a nonnegative matrix `M` of spectral radius `ρ` with a strictly positive
vector `Γ = d + M Γ`. Here `δ_L` is the relative floor of `Σ_{k<L} M^k d` over `Γ`. -/
theorem spectralRadius_pow_le_one_sub_gap [Nonempty V] (hM : ∀ i j, 0 ≤ M i j) (hΓ : ∀ R, 0 < Γ R)
    (h : Γ = d + M *ᵥ Γ) (L : ℕ) :
    spectralRadius ℂ (M.map Complex.ofReal) ^ L ≤
      ENNReal.ofReal (1 - lstepGap Γ (lstepSum M d L)) := by
  obtain ⟨R₀⟩ := (inferInstance : Nonempty V)
  have hle := pow_mulVec_le_gap hΓ h L
  have hc : 0 ≤ 1 - lstepGap Γ (lstepSum M d L) := by
    have h0 : 0 ≤ ((M ^ L) *ᵥ Γ) R₀ :=
      Matrix.mulVec_nonneg (pow_nonneg_entry hM L) (fun i => (hΓ i).le) R₀
    have := le_trans h0 (hle R₀)
    exact nonneg_of_mul_nonneg_left this (hΓ R₀)
  refine le_trans (spectrum.spectralRadius_pow_le' (𝕜 := ℂ) (M.map Complex.ofReal) L) ?_
  rw [map_ofReal_pow]
  exact Matrix.spectralRadius_le_of_mulVec_le (pow_nonneg_entry hM L) hΓ hc hle

omit [DecidableEq V] in
lemma spectralRadius_pow_le_pow [DecidableEq V] (A : Matrix V V ℂ) {n : ℕ} (hn : 0 < n) :
    spectralRadius ℂ (A ^ n) ≤ spectralRadius ℂ A ^ n := by
  unfold spectralRadius
  refine iSup₂_le fun k hk => ?_
  rw [spectrum.map_pow_of_pos A hn] at hk
  obtain ⟨z, hz, rfl⟩ := hk
  have : (‖z‖₊ : ENNReal) ≤ ⨆ k ∈ spectrum ℂ A, (‖k‖₊ : ENNReal) :=
    le_iSup₂ (f := fun k _ => (‖k‖₊ : ENNReal)) z hz
  rw [nnnorm_pow, ENNReal.coe_pow]
  exact pow_le_pow_left' this n

/-- **Equality** `ρ^L = 1 − δ_L` when `M^L Γ̄` is a multiple of `Γ̄` (`L ≥ 1`). Here `M` is
nonnegative with spectral radius `ρ`, `Γ̄` is a strictly positive vector with `Γ̄ = d + M Γ̄`, and
`δ_L` is the relative floor of `Σ_{k<L} M^k d` over `Γ̄`. -/
theorem spectralRadius_pow_eq_one_sub_gap [Nonempty V] (hM : ∀ i j, 0 ≤ M i j) (hΓ : ∀ R, 0 < Γ R)
    (h : Γ = d + M *ᵥ Γ) {L : ℕ} (hL : 0 < L) {c : ℝ}
    (hc : ∀ R, ((M ^ L) *ᵥ Γ) R = c * Γ R) :
    spectralRadius ℂ (M.map Complex.ofReal) ^ L =
      ENNReal.ofReal (1 - lstepGap Γ (lstepSum M d L)) := by
  apply le_antisymm (spectralRadius_pow_le_one_sub_gap hM hΓ h L)
  obtain ⟨R, hR⟩ := exists_pow_mulVec_eq_gap hΓ h L
  have hcc : c = 1 - lstepGap Γ (lstepSum M d L) := by
    rw [hc R] at hR
    exact mul_right_cancel₀ (hΓ R).ne' hR
  rw [← hcc, ← spectralRadius_eq_of_mulVec_eq (pow_nonneg_entry hM L) hΓ hc, ← map_ofReal_pow]
  exact spectralRadius_pow_le_pow _ hL

omit [DecidableEq V] in
lemma one_sub_lstepGap_nonneg [Nonempty V] (hM : ∀ i j, 0 ≤ M i j) (hΓ : ∀ R, 0 < Γ R)
    (h : Γ = d + M *ᵥ Γ) [DecidableEq V] (L : ℕ) : 0 ≤ 1 - lstepGap Γ (lstepSum M d L) := by
  obtain ⟨R₀⟩ := (inferInstance : Nonempty V)
  have h0 : 0 ≤ ((M ^ L) *ᵥ Γ) R₀ :=
    Matrix.mulVec_nonneg (pow_nonneg_entry hM L) (fun i => (hΓ i).le) R₀
  exact nonneg_of_mul_nonneg_left (le_trans h0 (pow_mulVec_le_gap hΓ h L R₀)) (hΓ R₀)

open scoped Matrix.Norms.Operator ENNReal NNReal Topology in
/-- **Gelfand for the `L`-step rate**: `(1 − δ_L)^{1/L} → ρ`, in `ℝ≥0∞`. The norm in Gelfand's
formula is the `L∞` operator norm of the conjugate `Γ̄⁻¹ M Γ̄`, whose `L`-th power has largest row
sum `1 − δ_L`; the conjugation does not change the spectral radius. Here `M` is nonnegative with
spectral radius `ρ`, `Γ̄` is a strictly positive vector with `Γ̄ = d + M Γ̄`, and `δ_L` is the
relative floor of `Σ_{k<L} M^k d` over `Γ̄`. -/
theorem tendsto_one_sub_gap_rpow [Nonempty V] (hM : ∀ i j, 0 ≤ M i j) (hΓ : ∀ R, 0 < Γ R)
    (h : Γ = d + M *ᵥ Γ) :
    Filter.Tendsto (fun L : ℕ => ENNReal.ofReal (1 - lstepGap Γ (lstepSum M d L)) ^ (1 / (L : ℝ)))
      Filter.atTop (𝓝 (spectralRadius ℂ (M.map Complex.ofReal))) := by
  have key : ∀ L : ℕ, (‖((diagConj M Γ).map Complex.ofReal) ^ L‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (1 - lstepGap Γ (lstepSum M d L)) := fun L => by
    have hc := one_sub_lstepGap_nonneg hM hΓ h L
    have hnn := diagConj_nonneg (pow_nonneg_entry hM L) hΓ
    rw [map_ofReal_pow, linfty_opNNNorm_map_ofReal, diagConj_pow M hΓ L]
    apply le_antisymm
    · refine linfty_opNNNorm_le_of_rowSum_le hc hnn fun i => ?_
      rw [diagConj_rowSum, div_le_iff₀ (hΓ i)]
      exact pow_mulVec_le_gap hΓ h L i
    · obtain ⟨R, hR⟩ := exists_pow_mulVec_eq_gap hΓ h L
      refine le_linfty_opNNNorm_of_le_rowSum hc hnn R ?_
      rw [diagConj_rowSum, hR, mul_div_assoc, div_self (hΓ R).ne', mul_one]
  have := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius
    ((diagConj M Γ).map Complex.ofReal)
  rw [spectralRadius_diagConj M hΓ] at this
  simpa only [key] using this

open scoped Topology in
/-- **Gelfand for the `L`-step rate, real form**: `(1 − δ_L)^{1/L} → ρ(M)`. Here `M` is nonnegative
with spectral radius `ρ(M)`, `Γ̄` is a strictly positive vector with `Γ̄ = d + M Γ̄`, and `δ_L` is
the relative floor of `Σ_{k<L} M^k d` over `Γ̄`. -/
theorem tendsto_one_sub_gap_rpow_real [Nonempty V] (hM : ∀ i j, 0 ≤ M i j) (hΓ : ∀ R, 0 < Γ R)
    (h : Γ = d + M *ᵥ Γ) :
    Filter.Tendsto (fun L : ℕ => (1 - lstepGap Γ (lstepSum M d L)) ^ (1 / (L : ℝ)))
      Filter.atTop (𝓝 (Matrix.realRadius M)) := by
  have h1 := (ENNReal.tendsto_toReal (Matrix.spectralRadius_map_ofReal_ne_top M)).comp
    (tendsto_one_sub_gap_rpow hM hΓ h)
  refine h1.congr fun L => ?_
  simp only [Function.comp_apply]
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (one_sub_lstepGap_nonneg hM hΓ h L)]

end Gap

section Reach

variable {γ : G.ProdFun}

lemma sum_pos_iff_exists {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∑ i, f i ≤ 0 := Finset.sum_nonpos fun i _ => hne i
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i))

omit [DecidableEq V] in
lemma mulVec_pos_iff {M : Matrix V V ℝ} {v : V → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ S, 0 ≤ v S)
    (R : V) : 0 < (M *ᵥ v) R ↔ ∃ S, 0 < M R S ∧ 0 < v S := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_pos_iff_exists fun S => mul_nonneg (hM R S) (hv S)]
  exact exists_congr fun S => Real.mul_pos_iff_of_nonneg (hM R S)

/-- A rule reaches a positively charged production within `j` steps exactly when some `M^k d`,
`k ≤ j`, is positive at it, for a strictly positive law `P`. Here `γ` is nonnegative, `M` is the
mean matrix of `P` and `d` its charge per node at `γ`. -/
theorem reachWithin_iff_exists_pow_pos {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 < P R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (j : ℕ) (R : V) :
    ReachWithin γ j R ↔
      ∃ k ≤ j, 0 < ((G.meanMatrix P ^ k) *ᵥ G.chargePerNode γ P) R := by
  have hMnn : ∀ i j, 0 ≤ G.meanMatrix P i j := G.meanMatrix_nonneg fun S q => (hP S q).le
  have hdnn : ∀ i, 0 ≤ G.chargePerNode γ P i := chargePerNode_nonneg hγ fun S q => (hP S q).le
  have hd : ∀ R, 0 < G.chargePerNode γ P R ↔ ∃ p : G.Production R, 0 < γ R p := fun R => by
    unfold Skeleton.chargePerNode
    rw [sum_pos_iff_exists fun p => mul_nonneg (hP R p).le (hγ R p)]
    exact exists_congr fun p => by rw [Real.mul_pos_iff_of_nonneg (hP R p).le]; simp [hP R p]
  have hM : ∀ R S, 0 < G.meanMatrix P R S ↔ ∃ p : G.Production R, G.mult R p S ≠ 0 := fun R S => by
    rw [meanMatrix_apply,
      sum_pos_iff_exists fun p => mul_nonneg (hP R p).le (Nat.cast_nonneg _)]
    refine exists_congr fun p => ?_
    rw [Real.mul_pos_iff_of_nonneg (hP R p).le]
    simp [hP R p, Nat.pos_iff_ne_zero]
  have hsucc : ∀ k R, 0 < ((G.meanMatrix P ^ (k + 1)) *ᵥ G.chargePerNode γ P) R ↔
      ∃ S, (∃ p : G.Production R, G.mult R p S ≠ 0) ∧
        0 < ((G.meanMatrix P ^ k) *ᵥ G.chargePerNode γ P) S := fun k R => by
    rw [pow_succ', ← Matrix.mulVec_mulVec,
      mulVec_pos_iff hMnn (fun S => Matrix.mulVec_nonneg (pow_nonneg_entry hMnn k) hdnn S) R]
    exact exists_congr fun S => by rw [hM]
  induction j generalizing R with
  | zero =>
      simp only [ReachWithin, nonpos_iff_eq_zero, exists_eq_left, pow_zero, Matrix.one_mulVec]
      exact (hd R).symm
  | succ j ih =>
      simp only [ReachWithin]
      constructor
      · rintro (h | ⟨p, S, hS, hr⟩)
        · exact ⟨0, Nat.zero_le _, by rw [pow_zero, Matrix.one_mulVec]; exact (hd R).2 h⟩
        · obtain ⟨k, hk, hpos⟩ := (ih S).1 hr
          exact ⟨k + 1, Nat.succ_le_succ hk, (hsucc k R).2 ⟨S, ⟨p, hS⟩, hpos⟩⟩
      · rintro ⟨k, hk, hpos⟩
        cases k with
        | zero => exact Or.inl ((hd R).1 (by rwa [pow_zero, Matrix.one_mulVec] at hpos))
        | succ k =>
            obtain ⟨S, ⟨p, hS⟩, h2⟩ := (hsucc k R).1 hpos
            exact Or.inr ⟨p, S, hS, (ih S).2 ⟨k, Nat.le_of_succ_le_succ hk, h2⟩⟩

omit [DecidableEq V] in
lemma reachWithin_mono {j : ℕ} {R : V} (h : ReachWithin γ j R) : ReachWithin γ (j + 1) R := by
  induction j generalizing R with
  | zero => exact Or.inl h
  | succ j ih =>
      rcases h with h | ⟨p, S, hS, hr⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, S, hS, ih hr⟩

omit [DecidableEq V] in
lemma reachWithin_mono_le {j k : ℕ} (hjk : j ≤ k) {R : V} (h : ReachWithin γ j R) :
    ReachWithin γ k R := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact reachWithin_mono ih

omit [DecidableEq V] in
/-- At a terminal-positive charge on a productive skeleton, every rule has a finite
reach depth. -/
lemma exists_reachWithin (hG : G.Productive) (hγ : IsTerminalPositive G γ) (R : V) :
    ∃ j, ReachWithin γ j R := by
  have h := IsProductive.reachesCharged hγ.1 hγ.noFreeDerivation (hG R)
  induction h with
  | here R p hp => exact ⟨0, p, hp⟩
  | step R p S hS _ ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨j + 1, Or.inr ⟨p, S, hS, hj⟩⟩

omit [DecidableEq V] in
/-- **The reach depth is below the number of rules**: `λ(R) ≤ |V| − 1`. Here `G` is productive and
`γ` is terminal-positive. -/
theorem exists_reachWithin_card [Nonempty V] (hG : G.Productive) (hγ : IsTerminalPositive G γ)
    (R : V) : ReachWithin γ (Fintype.card V - 1) R := by
  classical
  have key : ∀ j, (∀ R, ReachWithin γ j R) ∨
      j + 1 ≤ (Finset.univ.filter fun R => ReachWithin γ j R).card := by
    intro j
    induction j with
    | zero =>
        right
        obtain ⟨R₀⟩ := (inferInstance : Nonempty V)
        have h := IsProductive.reachesCharged hγ.1 hγ.noFreeDerivation (hG R₀)
        have : ∃ R, ReachWithin γ 0 R := by
          induction h with
          | here R p hp => exact ⟨R, p, hp⟩
          | step R p S hS _ ih => exact ih
        obtain ⟨R, hR⟩ := this
        exact Finset.card_pos.2 ⟨R, by simpa using hR⟩
    | succ j ih =>
        by_cases hall : ∀ R, ReachWithin γ j R
        · exact Or.inl fun R => reachWithin_mono (hall R)
        · right
          have hstrict : ∃ S, ReachWithin γ (j + 1) S ∧ ¬ ReachWithin γ j S := by
            by_contra hno
            push Not at hno
            apply hall
            have hk : ∀ k R, ReachWithin γ (j + k) R → ReachWithin γ j R := by
              intro k
              induction k with
              | zero => exact fun R h => h
              | succ k ihk =>
                  intro R h
                  apply hno R
                  rcases h with h | ⟨p, S, hS, hr⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨p, S, hS, ihk S hr⟩
            intro R
            obtain ⟨j', hj'⟩ := exists_reachWithin hG hγ R
            exact hk j' R (reachWithin_mono_le (by omega) hj')
          obtain ⟨S, hS1, hS2⟩ := hstrict
          have hlt : (Finset.univ.filter fun R => ReachWithin γ j R).card <
              (Finset.univ.filter fun R => ReachWithin γ (j + 1) R).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset fun R hR => by
              simpa using reachWithin_mono (by simpa using hR)]
            exact ⟨S, by simpa using hS1, by simpa using hS2⟩
          rcases ih with h | h
          · exact absurd h hall
          · omega
  rcases key (Fintype.card V - 1) with h | h
  · exact h R
  · have hc : 0 < Fintype.card V := Fintype.card_pos
    have hle := Finset.card_le_univ
      (Finset.univ.filter fun R => ReachWithin γ (Fintype.card V - 1) R)
    have heq : (Finset.univ.filter fun R => ReachWithin γ (Fintype.card V - 1) R) = Finset.univ :=
      Finset.eq_univ_of_card _ (by omega)
    have : R ∈ (Finset.univ.filter fun R => ReachWithin γ (Fintype.card V - 1) R) := by
      rw [heq]; exact Finset.mem_univ R
    simpa using this

end Reach

section IterationRate

variable {γ m : G.ProdFun} {Γ : V → ℝ}

lemma sum_range_pos_iff {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (n : ℕ) :
    0 < ∑ k ∈ Finset.range n, f k ↔ ∃ k < n, 0 < f k := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : ∑ k ∈ Finset.range n, f k ≤ 0 :=
      Finset.sum_nonpos fun k hk => hne k (Finset.mem_range.1 hk)
    linarith
  · rintro ⟨k, hk, hpos⟩
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j _ => hf j) (Finset.mem_range.2 hk))

omit [Fintype V] [DecidableEq V] in
lemma lstepGap_pos_iff [Finite V] [Nonempty V] {s : V → ℝ} (hΓ : ∀ R, 0 < Γ R) :
    0 < lstepGap Γ s ↔ ∀ R, 0 < s R := by
  constructor
  · intro h R
    have h1 : lstepGap Γ s ≤ s R / Γ R := ciInf_le (Set.finite_range _).bddBelow R
    exact (div_pos_iff_of_pos_right (hΓ R)).1 (lt_of_lt_of_le h h1)
  · intro h
    obtain ⟨R, hR⟩ : ∃ R, s R / Γ R = lstepGap Γ s := exists_eq_ciInf_of_finite
    rw [← hR]
    exact div_pos (h R) (hΓ R)

omit [DecidableEq V] in
/-- **The least number of steps.** `δ_{L+1} > 0` iff every rule has reach depth at most `L`; with
`exists_reachWithin_card` the least `L` giving a positive floor is at most the number of rules. Here
`m` is a share vector, the charge `γ` is terminal-positive and `Γ` is a strictly positive vector. -/
theorem lstepGap_succ_pos_iff [Nonempty V] [DecidableEq V]
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m) (hΓ : ∀ R, 0 < Γ R) (L : ℕ) :
    0 < lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) (L + 1)) ↔
      ∀ R, ReachWithin γ L R := by
  have hP := isPositiveLaw_pricingOutput_of_noFreeDerivation hγ.1 hγ.noFreeDerivation hm.1 hΓ
  have hMnn : ∀ i j, 0 ≤ G.meanMat γ m Γ i j := G.meanMatrix_nonneg fun S q => (hP S q).le
  have hdnn : ∀ i, 0 ≤ G.chargePerNodeOfOutput γ m Γ i :=
    chargePerNode_nonneg hγ.1 fun S q => (hP S q).le
  have hk : ∀ k R, 0 ≤ ((G.meanMat γ m Γ ^ k) *ᵥ G.chargePerNodeOfOutput γ m Γ) R :=
    fun k R => Matrix.mulVec_nonneg (pow_nonneg_entry hMnn k) hdnn R
  rw [lstepGap_pos_iff hΓ]
  refine forall_congr' fun R => ?_
  rw [reachWithin_iff_exists_pow_pos hP hγ.1 L R]
  simp only [lstepSum, Finset.sum_apply]
  rw [sum_range_pos_iff (f := fun k =>
    ((G.meanMat γ m Γ ^ k) *ᵥ G.chargePerNodeOfOutput γ m Γ) R) (fun k => hk k R)]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, Nat.lt_succ_iff.1 hk, h⟩,
    fun ⟨k, hk, h⟩ => ⟨k, Nat.lt_succ_iff.2 hk, h⟩⟩

/-- **The `L`-step rate at the solved charge**: at a strictly positive vector `Γ̄`, `Γ̄ = s_L + M^L
Γ̄`, `M^L Γ̄ ≤ (1 − δ_L)Γ̄` with equality at some rule, and `ρ^L ≤ 1 − δ_L`. Here `m` is a share
vector and the charge `γ` is terminal-positive. -/
theorem lstep_rate [Nonempty V] (hγ : IsTerminalPositive G γ)
    (hm : G.IsShareVector m) (hpos : ∀ R, 0 < Γ R) (L : ℕ) :
    Γ = lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L
        + (G.meanMat γ m Γ ^ L) *ᵥ Γ ∧
      (∀ R, ((G.meanMat γ m Γ ^ L) *ᵥ Γ) R ≤
        (1 - lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L)) * Γ R)
      ∧ (∃ R, ((G.meanMat γ m Γ ^ L) *ᵥ Γ) R =
        (1 - lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L)) * Γ R)
      ∧ spectralRadius ℂ ((G.meanMat γ m Γ).map Complex.ofReal) ^ L ≤
        ENNReal.ofReal
          (1 - lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L)) := by
  have hP := isPositiveLaw_pricingOutput_of_noFreeDerivation hγ.1 hγ.noFreeDerivation hm.1 hpos
  have hMnn : ∀ i j, 0 ≤ G.meanMat γ m Γ i j := G.meanMatrix_nonneg fun S q => (hP S q).le
  have haff := eq_chargePerNode_add_mulVec_pricingOutput (γ := γ) hm.2 (v := Γ)
    fun R p => NoFreeDerivation.prodCharge_pos hγ.1 hγ.noFreeDerivation hpos p
  exact ⟨eq_lstepSum_add_pow_mulVec_of_affine haff L, pow_mulVec_le_gap hpos haff L,
    exists_pow_mulVec_eq_gap hpos haff L, spectralRadius_pow_le_one_sub_gap hMnn hpos haff L⟩

/-- **Gelfand at the solved charge**: `(1 − δ_L)^{1/L} → ρ` for the mean matrix of the pricing
output at a strictly positive `Γ`. Here `m` is a share vector and the charge `γ` is
terminal-positive. -/
theorem lstep_rate_tendsto [Nonempty V] (hγ : IsTerminalPositive G γ)
    (hm : G.IsShareVector m) (hpos : ∀ R, 0 < Γ R) :
    Filter.Tendsto (fun L : ℕ =>
      (1 - lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L)) ^
        (1 / (L : ℝ))) Filter.atTop (nhds (Matrix.realRadius (G.meanMat γ m Γ))) := by
  have hP := isPositiveLaw_pricingOutput_of_noFreeDerivation hγ.1 hγ.noFreeDerivation hm.1 hpos
  have hMnn : ∀ i j, 0 ≤ G.meanMat γ m Γ i j := G.meanMatrix_nonneg fun S q => (hP S q).le
  have haff := eq_chargePerNode_add_mulVec_pricingOutput (γ := γ) hm.2 (v := Γ)
    fun R p => NoFreeDerivation.prodCharge_pos hγ.1 hγ.noFreeDerivation hpos p
  exact tendsto_one_sub_gap_rpow_real hMnn hpos haff

end IterationRate

/-! ### The fair iteration -/

section Iteration

variable {γ m : G.ProdFun} {Γ : V → ℝ}

omit [DecidableEq V] in
/-- A state is **strictly positive** at every rule. -/
def PosState (x : V → ℝ) : Prop := ∀ S, 0 < x S

omit [DecidableEq V] in
lemma prodCharge_pos_of_posState (hγ : IsTerminalPositive G γ) {x : V → ℝ} (hx : PosState x)
    {R : V} (p : G.Production R) : 0 < G.prodCharge γ x p := by
  unfold Skeleton.prodCharge
  by_cases h : ∀ S, G.mult R p S = 0
  · simp only [h, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    exact hγ.2 R p h
  · push Not at h
    obtain ⟨S, hS⟩ := h
    refine add_pos_of_nonneg_of_pos (hγ.1 R p) ?_
    refine Finset.sum_pos' (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T).le)
      ⟨S, Finset.mem_univ _, mul_pos ?_ (hx S)⟩
    exact_mod_cast Nat.pos_of_ne_zero hS

omit [DecidableEq V] in
lemma chargedPhiAtShares_pos_of_exists (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) {R : V}
    (p : G.Production R) (hp : 0 < G.prodCharge γ x p) : 0 < G.chargedPhiAtShares γ m x R := by
  rw [chargedPhiAtShares_apply]
  refine div_pos (by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)) ?_
  exact Finset.sum_pos' (fun q _ => mul_nonneg (hm R q).le
    (inv_nonneg.2 (prodCharge_nonneg hγ hx q)))
    ⟨p, Finset.mem_univ _, mul_pos (hm R p) (inv_pos.2 hp)⟩

omit [DecidableEq V] in
lemma chargedPhiAtShares_pos_of_posState (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {x : V → ℝ} (hx : PosState x) (R : V) :
    0 < G.chargedPhiAtShares γ m x R :=
  chargedPhiAtShares_pos hm fun p => prodCharge_pos_of_posState hγ hx p

omit [DecidableEq V] in
/-- Scaling of the operator by a comparison of production charges (from below):
`a·Φ(x)(R) ≤ Φ(x')(R)`. Here `m` is strictly positive, `0 < a`, every production `p` of `R` has a
positive production charge `γ_x(p)` at `x`, and `a·γ_x(p) ≤ γ_{x'}(p)`. -/
lemma le_chargedPhiAtShares_of_prodCharge_ge (hm : ∀ R (p : G.Production R), 0 < m R p)
    {x x' : V → ℝ} {a : ℝ} (ha : 0 < a) {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p)
    (hle : ∀ p : G.Production R, a * G.prodCharge γ x p ≤ G.prodCharge γ x' p) :
    a * G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m x' R := by
  have hw' : ∀ p : G.Production R, 0 < G.prodCharge γ x' p := fun p =>
    lt_of_lt_of_le (mul_pos ha (hw p)) (hle p)
  have hD := sum_mul_inv_prodCharge_pos hm hw
  have hD' := sum_mul_inv_prodCharge_pos hm hw'
  have hsum : ∑ p : G.Production R, m R p * (G.prodCharge γ x' p)⁻¹
      ≤ a⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 : (G.prodCharge γ x' p)⁻¹ ≤ (a * G.prodCharge γ x p)⁻¹ :=
      inv_anti₀ (mul_pos ha (hw p)) (hle p)
    calc m R p * (G.prodCharge γ x' p)⁻¹ ≤ m R p * (a * G.prodCharge γ x p)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (hm R p).le
      _ = a⁻¹ * (m R p * (G.prodCharge γ x p)⁻¹) := by rw [mul_inv]; ring
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  calc a * ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹)
      = (G.n R : ℝ) / (a⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹) := by
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hn.le hD' hsum

omit [DecidableEq V] in
/-- Scaling of the operator by a comparison of production charges (from above):
`Φ(x')(R) ≤ a·Φ(x)(R)`. Here `m` is strictly positive, `0 < a`, every production `p` of `R` has a
positive production charge `γ_{x'}(p)` at `x'`, and `γ_{x'}(p) ≤ a·γ_x(p)`. -/
lemma chargedPhiAtShares_le_of_prodCharge_le (hm : ∀ R (p : G.Production R), 0 < m R p)
    {x x' : V → ℝ} {a : ℝ} (ha : 0 < a) {R : V}
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x' p)
    (hle : ∀ p : G.Production R, G.prodCharge γ x' p ≤ a * G.prodCharge γ x p) :
    G.chargedPhiAtShares γ m x' R ≤ a * G.chargedPhiAtShares γ m x R := by
  have hw' : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    pos_of_mul_pos_right (lt_of_lt_of_le (hw p) (hle p)) ha.le
  have hD := sum_mul_inv_prodCharge_pos hm hw
  have hD' := sum_mul_inv_prodCharge_pos hm hw'
  have hsum : a⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹
      ≤ ∑ p : G.Production R, m R p * (G.prodCharge γ x' p)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h1 : (a * G.prodCharge γ x p)⁻¹ ≤ (G.prodCharge γ x' p)⁻¹ :=
      inv_anti₀ (hw p) (hle p)
    calc a⁻¹ * (m R p * (G.prodCharge γ x p)⁻¹) = m R p * (a * G.prodCharge γ x p)⁻¹ := by
          rw [mul_inv]; ring
      _ ≤ m R p * (G.prodCharge γ x' p)⁻¹ := mul_le_mul_of_nonneg_left h1 (hm R p).le
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  calc (G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ x' p)⁻¹
      ≤ (G.n R : ℝ) / (a⁻¹ * ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹) :=
        div_le_div_of_nonneg_left hn.le (mul_pos (inv_pos.2 ha) hD') hsum
    _ = _ := by field_simp

omit [DecidableEq V] in
/-- The production charge at a scaled state. -/
lemma prodCharge_smul_state (x : V → ℝ) (t : ℝ) {R : V} (p : G.Production R) :
    G.prodCharge γ (fun S => t * x S) p = γ R p + t * (G.prodCharge γ x p - γ R p) := by
  unfold Skeleton.prodCharge
  have : ∑ S, (G.mult R p S : ℝ) * (t * x S) = t * ∑ S, (G.mult R p S : ℝ) * x S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [this]; ring

omit [DecidableEq V] in
/-- **Subhomogeneity from below**: `t Φ(x) ≤ Φ(t x)` for `0 < t ≤ 1` on a strictly positive state.
Here `γ` is terminal-positive and `m` is strictly positive. -/
lemma smul_le_chargedPhiAtShares_smul (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {x : V → ℝ} (hx : PosState x) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (R : V) :
    t * G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m (fun S => t * x S) R := by
  refine le_chargedPhiAtShares_of_prodCharge_ge hm ht
    (fun p => prodCharge_pos_of_posState hγ hx p) fun p => ?_
  rw [prodCharge_smul_state]
  nlinarith [hγ.1 R p]

omit [DecidableEq V] in
/-- **Subhomogeneity from above**: `Φ(t x) ≤ t Φ(x)` for `t ≥ 1` on a strictly positive state. Here
`γ` is terminal-positive and `m` is strictly positive. -/
lemma chargedPhiAtShares_smul_le (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {x : V → ℝ} (hx : PosState x) {t : ℝ}
    (ht : 1 ≤ t) (R : V) :
    G.chargedPhiAtShares γ m (fun S => t * x S) R ≤ t * G.chargedPhiAtShares γ m x R := by
  have hx' : PosState (fun S => t * x S) := fun S => mul_pos (by linarith) (hx S)
  refine chargedPhiAtShares_le_of_prodCharge_le hm (by linarith)
    (fun p => prodCharge_pos_of_posState hγ hx' p) fun p => ?_
  rw [prodCharge_smul_state]
  nlinarith [hγ.1 R p]

omit [DecidableEq V] in
lemma chargedPhiAtShares_mono_posState (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {x y : V → ℝ} (hx : PosState x)
    (hxy : ∀ S, x S ≤ y S) (R : V) :
    G.chargedPhiAtShares γ m x R ≤ G.chargedPhiAtShares γ m y R :=
  chargedPhiAtShares_mono hm hxy (fun _ p => prodCharge_pos_of_posState hγ hx p) R

/-- The iteration from a strictly positive start stays strictly positive. Here `γ` is
terminal-positive and `m` is strictly positive. -/
lemma posState_chargedIter (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) (U : ℕ → Finset V) {x₀ : V → ℝ}
    (hx₀ : PosState x₀) (t : ℕ) : PosState (G.chargedIter γ m U x₀ t) := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
      intro R
      rw [chargedIter_succ]
      split_ifs
      · exact chargedPhiAtShares_pos_of_posState hγ hm ih R
      · exact ih R

/-- The iteration is monotone in its strictly positive start. -/
lemma chargedIter_mono_start (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) (U : ℕ → Finset V) {x y : V → ℝ}
    (hx : PosState x) (hxy : ∀ S, x S ≤ y S) (t : ℕ) :
    ∀ R, G.chargedIter γ m U x t R ≤ G.chargedIter γ m U y t R := by
  induction t with
  | zero => exact hxy
  | succ t ih =>
      intro R
      rw [chargedIter_succ, chargedIter_succ]
      split_ifs
      · exact chargedPhiAtShares_mono_posState hγ hm (posState_chargedIter hγ hm U hx t) ih R
      · exact ih R

/-- From a strictly positive subsolution the iteration is a nondecreasing sequence of subsolutions.
Here `γ` is terminal-positive and `m` is strictly positive. -/
lemma chargedIter_subsolution (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) (U : ℕ → Finset V) {x : V → ℝ}
    (hx : PosState x) (hsub : ∀ R, x R ≤ G.chargedPhiAtShares γ m x R) (t : ℕ) :
    (∀ R, G.chargedIter γ m U x t R ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U x t) R) ∧
      ∀ R, G.chargedIter γ m U x t R ≤ G.chargedIter γ m U x (t + 1) R := by
  have key : ∀ t, ∀ R, G.chargedIter γ m U x t R ≤
      G.chargedPhiAtShares γ m (G.chargedIter γ m U x t) R := by
    intro t
    induction t with
    | zero => exact hsub
    | succ t ih =>
        have hle : ∀ R, G.chargedIter γ m U x t R ≤ G.chargedIter γ m U x (t + 1) R := fun R => by
          rw [chargedIter_succ]
          split_ifs
          · exact ih R
          · exact le_rfl
        intro R
        have hmono := chargedPhiAtShares_mono_posState hγ hm (posState_chargedIter hγ hm U hx t)
          hle R
        rw [chargedIter_succ]
        split_ifs
        · exact hmono
        · exact (ih R).trans hmono
  refine ⟨key t, fun R => ?_⟩
  rw [chargedIter_succ]
  split_ifs
  · exact key t R
  · exact le_rfl

/-- From a strictly positive supersolution the iteration is a nonincreasing sequence of
supersolutions. Here `γ` is terminal-positive and `m` is strictly positive. -/
lemma chargedIter_supersolution (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) (U : ℕ → Finset V) {x : V → ℝ}
    (hx : PosState x) (hsup : ∀ R, G.chargedPhiAtShares γ m x R ≤ x R) (t : ℕ) :
    (∀ R, G.chargedPhiAtShares γ m (G.chargedIter γ m U x t) R ≤ G.chargedIter γ m U x t R) ∧
      ∀ R, G.chargedIter γ m U x (t + 1) R ≤ G.chargedIter γ m U x t R := by
  have key : ∀ t, ∀ R, G.chargedPhiAtShares γ m (G.chargedIter γ m U x t) R ≤
      G.chargedIter γ m U x t R := by
    intro t
    induction t with
    | zero => exact hsup
    | succ t ih =>
        have hle : ∀ R, G.chargedIter γ m U x (t + 1) R ≤ G.chargedIter γ m U x t R := fun R => by
          rw [chargedIter_succ]
          split_ifs
          · exact ih R
          · exact le_rfl
        intro R
        have hmono := chargedPhiAtShares_mono_posState hγ hm
          (posState_chargedIter hγ hm U hx (t + 1)) hle R
        conv_rhs => rw [chargedIter_succ]
        split_ifs
        · exact hmono
        · exact hmono.trans (ih R)
  refine ⟨key t, fun R => ?_⟩
  rw [chargedIter_succ]
  split_ifs
  · exact key t R
  · exact le_rfl

omit [DecidableEq V] in
/-- The operator at a rule is continuous at every strictly positive state. Here `γ` is
terminal-positive and `m` is strictly positive. -/
lemma continuousAt_chargedPhiAtShares_posState (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {z : V → ℝ} (hz : PosState z) (R : V) :
    ContinuousAt (fun u : V → ℝ => G.chargedPhiAtShares γ m u R) z := by
  simp only [chargedPhiAtShares_apply]
  have hcm : ∀ p : G.Production R, Continuous fun u : V → ℝ => G.prodCharge γ u p := fun p => by
    simp only [Skeleton.prodCharge]
    fun_prop
  have hsum : ContinuousAt (fun u : V → ℝ => ∑ p : G.Production R, m R p * (G.prodCharge γ u p)⁻¹)
      z := by
    exact tendsto_finsetSum _ fun p _ => continuousAt_const.mul
      ((hcm p).continuousAt.inv₀ (prodCharge_pos_of_posState hγ hz p).ne')
  exact continuousAt_const.div hsum
    (sum_mul_inv_prodCharge_pos hm fun p => prodCharge_pos_of_posState hγ hz p).ne'

/-- A strictly positive limit of a fair iteration is a fixed point. Here `γ` is terminal-positive
and `m` is strictly positive. -/
lemma isNonnegFixedPoint_of_tendsto_posState (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {U : ℕ → Finset V} (hU : IsFair U)
    {x₀ z : V → ℝ} (hz : PosState z)
    (h : Filter.Tendsto (G.chargedIter γ m U x₀) Filter.atTop (nhds z)) :
    G.IsNonnegFixedPoint γ m z := by
  refine ⟨fun S => (hz S).le, fun R => ?_⟩
  have h1 : Filter.Tendsto (fun t => G.chargedIter γ m U x₀ (t + 1) R) Filter.atTop
      (nhds (z R)) :=
    ((continuous_apply R).tendsto z).comp (h.comp (Filter.tendsto_add_atTop_nat 1))
  have h2 : Filter.Tendsto (fun t => G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R)
      Filter.atTop (nhds (G.chargedPhiAtShares γ m z R)) :=
    (continuousAt_chargedPhiAtShares_posState hγ hm hz R).tendsto.comp h
  have hfreq : ∃ᶠ t in Filter.atTop,
      G.chargedIter γ m U x₀ (t + 1) R = G.chargedPhiAtShares γ m (G.chargedIter γ m U x₀ t) R := by
    rw [Filter.frequently_atTop]
    intro t
    obtain ⟨s, hs, hR⟩ := hU R t
    exact ⟨s, hs, by rw [chargedIter_succ, if_pos hR]⟩
  exact (tendsto_nhds_unique_of_frequently_eq h1 h2 hfreq).symm

/-- A strictly positive start reaches the fixed point, on every fair schedule. Here `G` is
productive, `m` is a share vector, the charge `γ` is terminal-positive and the fixed point `Γ` is
strictly positive. -/
theorem tendsto_chargedIter_of_posState (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hpos : PosState Γ) {U : ℕ → Finset V}
    (hU : IsFair U) {x₀ : V → ℝ} (hx₀ : PosState x₀) :
    Filter.Tendsto (G.chargedIter γ m U x₀) Filter.atTop (nhds Γ) := by
  have hm1 := hm.1
  -- the two scale factors
  obtain ⟨t₁, ht₁, ht₁1, hlow⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ R, t * Γ R ≤ x₀ R := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, one_pos, le_rfl, fun R => isEmptyElim R⟩
    · obtain ⟨R₀, hR₀⟩ := Finite.exists_min fun R => x₀ R / Γ R
      refine ⟨min 1 (x₀ R₀ / Γ R₀), lt_min one_pos (div_pos (hx₀ R₀) (hpos R₀)),
        min_le_left _ _, fun R => ?_⟩
      have h1 : min 1 (x₀ R₀ / Γ R₀) ≤ x₀ R / Γ R := (min_le_right _ _).trans (hR₀ R)
      rwa [le_div_iff₀ (hpos R), ] at h1
  obtain ⟨t₂, ht₂, ht₂1, hhigh⟩ : ∃ t : ℝ, 0 < t ∧ 1 ≤ t ∧ ∀ R, x₀ R ≤ t * Γ R := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, one_pos, le_rfl, fun R => isEmptyElim R⟩
    · obtain ⟨R₀, hR₀⟩ := Finite.exists_max fun R => x₀ R / Γ R
      refine ⟨max 1 (x₀ R₀ / Γ R₀), lt_max_of_lt_left one_pos, le_max_left _ _, fun R => ?_⟩
      have h1 : x₀ R / Γ R ≤ max 1 (x₀ R₀ / Γ R₀) := (hR₀ R).trans (le_max_right _ _)
      rwa [div_le_iff₀ (hpos R)] at h1
  have hΓfix : ∀ R, G.chargedPhiAtShares γ m Γ R = Γ R := hΓ.2
  have hΓit := chargedIter_of_isNonnegFixedPoint hΓ U
  set a₀ : V → ℝ := fun S => t₁ * Γ S with ha₀
  set b₀ : V → ℝ := fun S => t₂ * Γ S with hb₀
  have ha₀pos : PosState a₀ := fun S => mul_pos ht₁ (hpos S)
  have hb₀pos : PosState b₀ := fun S => mul_pos ht₂ (hpos S)
  have ha₀sub : ∀ R, a₀ R ≤ G.chargedPhiAtShares γ m a₀ R := fun R => by
    have := smul_le_chargedPhiAtShares_smul hγ hm1 hpos ht₁ ht₁1 R
    rwa [hΓfix] at this
  have hb₀sup : ∀ R, G.chargedPhiAtShares γ m b₀ R ≤ b₀ R := fun R => by
    have := chargedPhiAtShares_smul_le hγ hm1 hpos ht₂1 R
    rwa [hΓfix] at this
  -- the lower bound `a`
  have ha_le_Γ : ∀ t R, G.chargedIter γ m U a₀ t R ≤ Γ R := fun t R => by
    have := chargedIter_mono_start hγ hm1 U ha₀pos (fun S => (mul_le_of_le_one_left (hpos S).le
      ht₁1 : a₀ S ≤ Γ S)) t R
    rwa [hΓit] at this
  have ha_le_x : ∀ t R, G.chargedIter γ m U a₀ t R ≤ G.chargedIter γ m U x₀ t R :=
    fun t R => chargedIter_mono_start hγ hm1 U ha₀pos hlow t R
  have hΓ_le_b : ∀ t R, Γ R ≤ G.chargedIter γ m U b₀ t R := fun t R => by
    have := chargedIter_mono_start hγ hm1 U hpos (fun S => (le_mul_of_one_le_left (hpos S).le
      ht₂1 : Γ S ≤ b₀ S)) t R
    rwa [hΓit] at this
  have hx_le_b : ∀ t R, G.chargedIter γ m U x₀ t R ≤ G.chargedIter γ m U b₀ t R :=
    fun t R => chargedIter_mono_start hγ hm1 U hx₀ hhigh t R
  have ha_mono : ∀ R, Monotone fun t => G.chargedIter γ m U a₀ t R := fun R =>
    monotone_nat_of_le_succ fun t => (chargedIter_subsolution hγ hm1 U ha₀pos ha₀sub t).2 R
  have hb_anti : ∀ R, Antitone fun t => G.chargedIter γ m U b₀ t R := fun R =>
    antitone_nat_of_succ_le fun t => (chargedIter_supersolution hγ hm1 U hb₀pos hb₀sup t).2 R
  have ha_lim : Filter.Tendsto (G.chargedIter γ m U a₀) Filter.atTop (nhds Γ) := by
    set z : V → ℝ := fun R => ⨆ t, G.chargedIter γ m U a₀ t R with hz
    have hbdd : ∀ R, BddAbove (Set.range fun t => G.chargedIter γ m U a₀ t R) := fun R =>
      ⟨Γ R, by rintro _ ⟨t, rfl⟩; exact ha_le_Γ t R⟩
    have hlim : Filter.Tendsto (G.chargedIter γ m U a₀) Filter.atTop (nhds z) :=
      tendsto_pi_nhds.2 fun R => tendsto_atTop_ciSup (ha_mono R) (hbdd R)
    have hzpos : PosState z := fun R =>
      lt_of_lt_of_le (ha₀pos R) (le_ciSup (f := fun t => G.chargedIter γ m U a₀ t R) (hbdd R) 0)
    have hzfix := isNonnegFixedPoint_of_tendsto_posState hγ hm1 hU hzpos hlim
    obtain ⟨Γ₀, -, hu⟩ := (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).1
    have h1 : Γ = Γ₀ := hu _ ⟨hpos, hΓ⟩
    have h2 : z = Γ₀ := hu _ ⟨hzpos, hzfix⟩
    rwa [h2, ← h1] at hlim
  have hb_lim : Filter.Tendsto (G.chargedIter γ m U b₀) Filter.atTop (nhds Γ) := by
    set z : V → ℝ := fun R => ⨅ t, G.chargedIter γ m U b₀ t R with hz
    have hbdd : ∀ R, BddBelow (Set.range fun t => G.chargedIter γ m U b₀ t R) := fun R =>
      ⟨Γ R, by rintro _ ⟨t, rfl⟩; exact hΓ_le_b t R⟩
    have hlim : Filter.Tendsto (G.chargedIter γ m U b₀) Filter.atTop (nhds z) :=
      tendsto_pi_nhds.2 fun R => tendsto_atTop_ciInf (hb_anti R) (hbdd R)
    have hzpos : PosState z := fun R =>
      lt_of_lt_of_le (hpos R) (le_ciInf fun t => hΓ_le_b t R)
    have hzfix := isNonnegFixedPoint_of_tendsto_posState hγ hm1 hU hzpos hlim
    obtain ⟨Γ₀, -, hu⟩ := (existsUnique_pos_isNonnegFixedPoint_of_nonneg hγ.1 hG hγ.2 hm).1
    have h1 : Γ = Γ₀ := hu _ ⟨hpos, hΓ⟩
    have h2 : z = Γ₀ := hu _ ⟨hzpos, hzfix⟩
    rwa [h2, ← h1] at hlim
  exact tendsto_pi_nhds.2 fun R => tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((continuous_apply R).tendsto Γ |>.comp ha_lim) ((continuous_apply R).tendsto Γ |>.comp hb_lim)
    (fun t => ha_le_x t R) fun t => hx_le_b t R

/-! #### Positivity after finitely many fair rounds -/

lemma eventually_pos_of_forall_exists (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {U : ℕ → Finset V} (hU : IsFair U)
    {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) (R : V) {T₀ : ℕ}
    (h : ∀ t ≥ T₀, ∃ p : G.Production R, 0 < G.prodCharge γ (G.chargedIter γ m U x₀ t) p) :
    ∃ T, ∀ t ≥ T, 0 < G.chargedIter γ m U x₀ t R := by
  have hnn := chargedIter_nonneg (fun R p => (hm R p).le) hγ.1 U hx₀
  obtain ⟨s, hs, hRs⟩ := hU R T₀
  refine ⟨s + 1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
      rw [chargedIter_succ, if_pos hRs]
      obtain ⟨p, hp⟩ := h s hs
      exact chargedPhiAtShares_pos_of_exists hm hγ.1 (hnn s) p hp
  | succ t ht ih =>
      rw [chargedIter_succ]
      split_ifs
      · obtain ⟨p, hp⟩ := h t (by omega)
        exact chargedPhiAtShares_pos_of_exists hm hγ.1 (hnn t) p hp
      · exact ih

omit [DecidableEq V] in
/-- At a nonnegative state, a production of positive charge has a positive production charge. -/
lemma prodCharge_pos_of_charge_pos {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) {R : V} {p : G.Production R} (hp : 0 < γ R p) :
    0 < G.prodCharge γ x p :=
  lt_of_lt_of_le hp (by
    unfold Skeleton.prodCharge
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx S)))

omit [DecidableEq V] in
lemma prodCharge_pos_of_ref_pos {x : V → ℝ} (hγ : IsTerminalPositive G γ) (hx : ∀ S, 0 ≤ x S)
    {R : V} {p : G.Production R} {S : V} (hS : G.mult R p S ≠ 0) (hxS : 0 < x S) :
    0 < G.prodCharge γ x p := by
  unfold Skeleton.prodCharge
  refine add_pos_of_nonneg_of_pos (hγ.1 R p) (Finset.sum_pos'
    (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hx T))
    ⟨S, Finset.mem_univ _, mul_pos ?_ hxS⟩)
  exact_mod_cast Nat.pos_of_ne_zero hS

/-- Every rule of reach depth at most `j` is eventually positive along a fair schedule. Here `γ` is
terminal-positive, `m` is strictly positive and the start is nonnegative. -/
lemma eventually_pos_reachWithin (hγ : IsTerminalPositive G γ)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {U : ℕ → Finset V} (hU : IsFair U)
    {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) (j : ℕ) :
    ∃ T, ∀ t ≥ T, ∀ R, ReachWithin γ j R → 0 < G.chargedIter γ m U x₀ t R := by
  have hnn := chargedIter_nonneg (fun R p => (hm R p).le) hγ.1 U hx₀
  induction j with
  | zero =>
      have h : ∀ R, ∃ T, ReachWithin γ 0 R → ∀ t ≥ T, 0 < G.chargedIter γ m U x₀ t R := fun R => by
        by_cases hR : ReachWithin γ 0 R
        · obtain ⟨p, hp⟩ := hR
          obtain ⟨T, hT⟩ := eventually_pos_of_forall_exists hγ hm hU hx₀ R (T₀ := 0)
            fun t _ => ⟨p, prodCharge_pos_of_charge_pos (hnn t) hp⟩
          exact ⟨T, fun _ => hT⟩
        · exact ⟨0, fun h => absurd h hR⟩
      choose Tf hTf using h
      exact ⟨Finset.univ.sup Tf, fun t ht R hR =>
        hTf R hR t ((Finset.le_sup (Finset.mem_univ R)).trans ht)⟩
  | succ j ih =>
      obtain ⟨T₁, hT₁⟩ := ih
      have h : ∀ R, ∃ T, ReachWithin γ (j + 1) R → ∀ t ≥ T,
          0 < G.chargedIter γ m U x₀ t R := fun R => by
        by_cases hR : ReachWithin γ (j + 1) R
        · rcases hR with ⟨p, hp⟩ | ⟨p, S, hS, hr⟩
          · obtain ⟨T, hT⟩ := eventually_pos_of_forall_exists hγ hm hU hx₀ R (T₀ := 0)
              fun t _ => ⟨p, prodCharge_pos_of_charge_pos (hnn t) hp⟩
            exact ⟨T, fun _ => hT⟩
          · obtain ⟨T, hT⟩ := eventually_pos_of_forall_exists hγ hm hU hx₀ R (T₀ := T₁)
              fun t ht => ⟨p, prodCharge_pos_of_ref_pos hγ (hnn t) hS (hT₁ t ht S hr)⟩
            exact ⟨T, fun _ => hT⟩
        · exact ⟨0, fun h => absurd h hR⟩
      choose Tf hTf using h
      exact ⟨Finset.univ.sup Tf, fun t ht R hR =>
        hTf R hR t ((Finset.le_sup (Finset.mem_univ R)).trans ht)⟩

/-- The scheduled iteration, restarted at time `T`, is the shifted iteration. -/
lemma chargedIter_add (U : ℕ → Finset V) (x₀ : V → ℝ) (T s : ℕ) :
    G.chargedIter γ m U x₀ (T + s) =
      G.chargedIter γ m (fun s => U (T + s)) (G.chargedIter γ m U x₀ T) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
      funext R
      rw [← add_assoc, chargedIter_succ, chargedIter_succ, ih]

/-- **Fair iterations from every nonnegative start**: at a terminal-positive charge
on a productive skeleton, at a share vector with strictly positive fixed point `Γ̄`, the scheduled
iteration along any fair schedule from any nonnegative start is eventually strictly positive and
converges to `Γ̄`. Proved by: positivity layers by reach depth, then the sandwich
between the iterates from `t₁Γ̄` and `t₂Γ̄`. -/
theorem tendsto_chargedIter_of_terminalPositive (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hpos : ∀ R, 0 < Γ R) {U : ℕ → Finset V}
    (hU : IsFair U) {x₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) :
    (∃ T, ∀ t ≥ T, ∀ R, 0 < G.chargedIter γ m U x₀ t R) ∧
      Filter.Tendsto (G.chargedIter γ m U x₀) Filter.atTop (nhds Γ) := by
  have hm1 := hm.1
  have hdepth : ∃ J, ∀ R, ReachWithin γ J R := by
    choose j hj using exists_reachWithin hG hγ
    exact ⟨Finset.univ.sup j, fun R => reachWithin_mono_le (Finset.le_sup (Finset.mem_univ R))
      (hj R)⟩
  obtain ⟨J, hJ⟩ := hdepth
  obtain ⟨T, hT⟩ := eventually_pos_reachWithin hγ hm1 hU hx₀ J
  have hposT : ∀ t ≥ T, ∀ R, 0 < G.chargedIter γ m U x₀ t R := fun t ht R => hT t ht R (hJ R)
  refine ⟨⟨T, hposT⟩, ?_⟩
  have hfair : IsFair fun s => U (T + s) := fun R t => by
    obtain ⟨s, hs, hR⟩ := hU R (T + t)
    exact ⟨s - T, by omega, by simpa only [show T + (s - T) = s by omega] using hR⟩
  have h := tendsto_chargedIter_of_posState hG hγ hm hΓ hpos hfair (hposT T le_rfl)
  refine (Filter.tendsto_add_atTop_iff_nat T).1 ?_
  have e : (fun n => G.chargedIter γ m U x₀ (n + T)) =
      G.chargedIter γ m (fun s => U (T + s)) (G.chargedIter γ m U x₀ T) := by
    funext n
    rw [add_comm]
    exact chargedIter_add U x₀ T n
  rw [e]
  exact h

end Iteration

end ZeroCharge

end PricedGrammars
