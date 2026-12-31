/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableHiddenChargeUniquenessWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.SubharmonicPart
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PassStopChainTwoSolvedCharges
import PricedGrammars.Countable.ThresholdRate

/-!
# Chains whose charges hide a search: when the profile is exact

Where all but finitely many passes of a chain are cheap, the solved charge at depth `n` is at most a
multiple of `2⁻ⁿ`: nothing is carried to infinity and the harmonic part is zero. Where infinitely
many passes are dear, the solved charge at depth `n` is at least `2ⁿ`, the derivation passes with a
probability whose product stays positive, and a positive part of the charge is carried to infinity.

## Main results

* `HiddenChargeWitness.isExactProfile_iff_silent` — the share profile is exact on the gated chains
  exactly when on every chain only finitely many searches never succeed, where the weights of the
  terminal productions are positive and sum to one and each search succeeds at most once.
* `HiddenChargeWitness.harmG_eq_zero`, `HiddenChargeWitness.harmG_ne_zero` — the two directions: the
  harmonic part is zero when every chain has finitely many silent levels, and nonzero on a chain
  with infinitely many.

## Modeling decisions

* `HiddenChargeWitness.lfpG` is the solved charge and `HiddenChargeWitness.harmG` its harmonic part.

## Scope

* The grammar is defined in `PricedGrammars.Witness.CountableHiddenChargeWitness`; that the solved
  charge grows along a chain with infinitely many dear passes uses that it is the only one there,
  from `PricedGrammars.Witness.CountableHiddenChargeUniquenessWitness`.

## Tags

witness, countable skeleton, exactness, harmonic part
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HiddenChargeWitness

variable {ι : Type} [Countable ι] {w : ι → ℝ≥0} {ev : ℕ × ℕ → ι → Bool}

/-- A sum against the unit vector at `a` is the entry at `a`. -/
theorem tsum_single_mul (a : GatedRule) (y : GatedRule → ℝ≥0∞) :
    ∑' S, ((Finsupp.single a 1 S : ℕ) : ℝ≥0∞) * y S = y a := by
  rw [tsum_eq_single a fun _ hS ↦ by simp [Ne.symm hS]]
  simp

/-- The mean matrix of a row function on the gated chains reads the first production only. -/
theorem meanMatrix_smul_gated (Q : ∀ R, (gatedChains ι).Production R → ℝ≥0∞) (h : GatedRule → ℝ≥0∞)
    (R : GatedRule) : ((gatedChains ι).meanMatrix Q • h) R =
      Q R none * ∑' S, (gatedMult R S : ℝ≥0∞) * h S := by
  rw [meanMatrix_smul_apply_eq_tsum_tsum, tsum_production]
  have h0 : ∀ i S, ((gatedChains ι).mult R (some i) S : ℝ≥0∞) = 0 := fun i S ↦ by
    simp [gatedChains]
  simp only [h0, mul_zero, zero_mul, tsum_zero, add_zero]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rfl

theorem meanMatrix_smul_chain (Q : ∀ R, (gatedChains ι).Production R → ℝ≥0∞)
    (h : GatedRule → ℝ≥0∞) (m n : ℕ) :
    ((gatedChains ι).meanMatrix Q • h) (Sum.inr (Sum.inl (m, n))) =
      Q (Sum.inr (Sum.inl (m, n))) none *
        (h (Sum.inr (Sum.inr (m, n))) + h (Sum.inr (Sum.inl (m, n + 1)))) := by
  rw [meanMatrix_smul_gated]
  simp only [gatedMult, Finsupp.add_apply, Nat.cast_add, add_mul]
  rw [ENNReal.tsum_add, tsum_single_mul, tsum_single_mul]

theorem meanMatrix_smul_spine (Q : ∀ R, (gatedChains ι).Production R → ℝ≥0∞)
    (h : GatedRule → ℝ≥0∞) (m : ℕ) : ((gatedChains ι).meanMatrix Q • h) (Sum.inl m) =
      Q (Sum.inl m) none * (h (Sum.inl (m + 1)) + h (Sum.inr (Sum.inl (m, 0)))) := by
  rw [meanMatrix_smul_gated]
  simp only [gatedMult, Finsupp.add_apply, Nat.cast_add, add_mul]
  rw [ENNReal.tsum_add, tsum_single_mul, tsum_single_mul]

theorem meanMatrix_smul_gate (Q : ∀ R, (gatedChains ι).Production R → ℝ≥0∞)
    (h : GatedRule → ℝ≥0∞) (q : ℕ × ℕ) :
    ((gatedChains ι).meanMatrix Q • h) (Sum.inr (Sum.inr q)) = 0 := by
  rw [meanMatrix_smul_gated]
  simp [gatedMult]

/-- A value at most every power of a ratio less than one times a finite factor is zero. -/
theorem eq_zero_of_forall_pow_le {a b r : ℝ≥0∞} (hb : b ≠ ⊤) (hr : r < 1)
    (h : ∀ j : ℕ, a ≤ r ^ j * b) : a = 0 := by
  have ht : Filter.Tendsto (fun j : ℕ ↦ r ^ j * b) Filter.atTop (nhds (0 * b)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) (Or.inr hb)
  rw [zero_mul] at ht
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

/-- The pricing output of the gated chains at a vector `x`, on the first production of a rule. Here
the charges are `gatedCharge w ev` and the shares `gatedShares w`. -/
theorem pricingOutput_none (x : GatedRule → ℝ≥0∞) (R : GatedRule) :
    (gatedChains ι).pricingOutput (gatedCharge w ev) (gatedShares w) x R none =
      ((1 - tailShare R : ℝ≥0) : ℝ≥0∞) * x R /
        (gatedChains ι).prodCharge (gatedCharge w ev) x (R := R) none := rfl

section Exact

variable (hw0 : ∀ i, 0 < w i) (hw : ∑' i, (w i : ℝ≥0∞) = 1)
  (h1 : ∀ q i j, ev q i = true → ev q j = true → i = j)

variable (w ev) in
/-- The least solution of the pricing of the gated chains at the charges `gatedCharge w ev` and the
shares `gatedShares w`. -/
abbrev lfpG : GatedRule → ℝ≥0∞ := (gatedChains ι).chargedLfp (gatedCharge w ev) (gatedShares w)

variable (w ev) in
/-- The harmonic part at the least solution `lfpG w ev` of the gated chains, at the charges
`gatedCharge w ev` and the shares `gatedShares w`. -/
abbrev harmG : GatedRule → ℝ≥0∞ :=
  (gatedChains ι).harmonicPart (gatedCharge w ev) (gatedShares w) (lfpG w ev)

include hw0 hw h1

theorem isSolvedCharge_lfpG [Nonempty ι] :
    (gatedChains ι).IsSolvedCharge (gatedCharge w ev) (gatedShares w) (lfpG w ev) :=
  isSolvedCharge_chargedLfp productive_gatedChains
    (isShareProfile_gatedShares hw0 hw).isUnnormalizedShares
      (hasPositiveRuleFloor_gatedCharge hw0 hw h1)

theorem harmG_fixed [Nonempty ι] : (gatedChains ι).meanMatrix ((gatedChains ι).pricingOutput
    (gatedCharge w ev) (gatedShares w) (lfpG w ev)) • harmG w ev = harmG w ev := by
  have hx := isSolvedCharge_lfpG hw0 hw h1
  have hle : (gatedChains ι).meanMatrix ((gatedChains ι).pricingOutput
      (gatedCharge w ev) (gatedShares w) (lfpG w ev)) • lfpG w ev ≤ lfpG w ev := fun R ↦ by
    have h := chargePerNode_add_meanMatrix_smul_pricingOutput
      (isPositiveCharge_gatedCharge (ev := ev) hw0) hx.ne_top (m := gatedShares w) R
    rw [(isShareProfile_gatedShares hw0 hw).2 R, one_mul] at h
    rw [← h]
    exact le_add_self
  exact NonnegKernel.isHarmonic_harmonicPart hle fun R ↦
    ne_top_of_le_ne_top (hx.ne_top R) (hle R)

theorem harmG_gate [Nonempty ι] (q : ℕ × ℕ) : harmG w ev (Sum.inr (Sum.inr q)) = 0 := by
  rw [← harmG_fixed hw0 hw h1, meanMatrix_smul_gate]

theorem harmG_chain [Nonempty ι] (m n : ℕ) : harmG w ev (Sum.inr (Sum.inl (m, n))) =
    ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) * lfpG w ev (Sum.inr (Sum.inl (m, n))) /
      (2⁻¹ ^ n + (gateValue w ev (m, n) + lfpG w ev (Sum.inr (Sum.inl (m, n + 1))))) *
        harmG w ev (Sum.inr (Sum.inl (m, n + 1))) := by
  conv_lhs => rw [← harmG_fixed hw0 hw h1]
  rw [meanMatrix_smul_chain, harmG_gate hw0 hw h1, zero_add, pricingOutput_none, prodCharge_chain,
    solved_gate (isSolvedCharge_lfpG hw0 hw h1)]
  rfl

theorem harmG_spine [Nonempty ι] (m : ℕ) : harmG w ev (Sum.inl m) =
    2⁻¹ * lfpG w ev (Sum.inl m) /
      (1 + (lfpG w ev (Sum.inl (m + 1)) + lfpG w ev (Sum.inr (Sum.inl (m, 0))))) *
        (harmG w ev (Sum.inl (m + 1)) + harmG w ev (Sum.inr (Sum.inl (m, 0)))) := by
  conv_lhs => rw [← harmG_fixed hw0 hw h1]
  rw [meanMatrix_smul_spine, pricingOutput_none, prodCharge_spine]
  congr 3
  exact coe_one_sub_half

omit h1 in
/-- Past the last silent level the least solution is at most `8·2^{-n}`. Here the weights `w` are
positive and sum to one. -/
theorem lfpG_chain_le {m N : ℕ} (hN : ∀ n, N ≤ n → n ∉ silent ev m) {n : ℕ}
    (hn : N ≤ n) : lfpG w ev (Sum.inr (Sum.inl (m, n))) ≤ 8 * 2⁻¹ ^ n := by
  classical
  let y : GatedRule → ℝ≥0∞ := Sum.elim (fun _ ↦ ⊤) (Sum.elim
    (fun q ↦ if q.1 = m ∧ N ≤ q.2 then 8 * 2⁻¹ ^ q.2 else ⊤) (gateValue w ev))
  have hy : (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) y ≤ y := by
    rintro (m' | ⟨m', n'⟩ | q)
    · exact le_top
    · by_cases h : m' = m ∧ N ≤ n'
      · obtain ⟨rfl, hn'⟩ := h
        have e1 : y (Sum.inr (Sum.inl (m', n'))) = 8 * 2⁻¹ ^ n' := if_pos ⟨rfl, hn'⟩
        have e2 : y (Sum.inr (Sum.inl (m', n' + 1))) = 8 * 2⁻¹ ^ (n' + 1) :=
          if_pos ⟨rfl, hn'.trans n'.le_succ⟩
        rw [e1, chargedPhi_chain hw, e2, chainValue]
        change (_ / (2⁻¹ ^ n' + gateValue w ev (m', n') + _) + _)⁻¹ ≤ _
        have hg := gateValue_le_of_notMem hw0 (hN n' hn')
        refine (ENNReal.inv_le_inv.2 (le_self_add)).trans ?_
        rw [ENNReal.inv_div (Or.inr ENNReal.coe_ne_top) (Or.inr (ENNReal.coe_pos.2
          (tsub_pos_of_lt ((stopShare_le_half n').trans_lt (by
            rw [← NNReal.coe_lt_coe]; norm_num)))).ne')]
        have hr : (3 / 4 : ℝ≥0∞) ≤ ((1 - stopShare n' : ℝ≥0) : ℝ≥0∞) := by
          have : (3 / 4 : ℝ≥0) ≤ 1 - stopShare n' := by
            rw [le_tsub_iff_right ((stopShare_le_half n').trans (by
              rw [← NNReal.coe_le_coe]; norm_num))]
            refine (add_le_add_right (stopShare_le n') _).trans (le_of_eq ?_)
            rw [← NNReal.coe_inj]; norm_num
          have h2 := ENNReal.coe_le_coe.2 this
          rwa [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat, ENNReal.coe_ofNat] at h2
        refine (ENNReal.div_le_div ((add_le_add_left (add_le_add_right hg _) _)) hr).trans ?_
        refine ENNReal.div_le_of_le_mul (le_of_eq ?_)
        have ht : (2⁻¹ : ℝ≥0∞) ^ n' ≠ ⊤ := ENNReal.pow_ne_top (by simp)
        rw [pow_succ]
        generalize (2⁻¹ : ℝ≥0∞) ^ n' = t at ht
        rw [show (8 : ℝ≥0∞) * (t * 2⁻¹) = 4 * t * (2 * 2⁻¹) by ring,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one,
          show (8 : ℝ≥0∞) * t * (3 / 4) = 6 * t * (4 / 4) by simp only [div_eq_mul_inv]; ring,
          ENNReal.div_self (by simp) ENNReal.ofNat_ne_top]
        ring
      · have e1 : y (Sum.inr (Sum.inl (m', n'))) = ⊤ := if_neg h
        rw [e1]; exact le_top
    · rw [chargedPhi_gate]; exact le_rfl
  exact (chargedLfp_le_of_isSupersolution hy _).trans_eq (if_pos ⟨rfl, hn⟩)

/-- Past the last silent level the harmonic part is zero. Here the weights `w` are positive and sum
to one, and each search succeeds at most once. -/
theorem harmG_chain_tail [Nonempty ι] {m N : ℕ} (hN : ∀ n, N ≤ n → n ∉ silent ev m) {n : ℕ}
    (hn : N ≤ n) : harmG w ev (Sum.inr (Sum.inl (m, n))) = 0 := by
  have hx := isSolvedCharge_lfpG hw0 hw h1
  have key : ∀ j n, N ≤ n → harmG w ev (Sum.inr (Sum.inl (m, n))) ≤
      (4 / 5) ^ j * lfpG w ev (Sum.inr (Sum.inl (m, n))) := by
    intro j
    induction j with
    | zero => intro n _; rw [pow_zero, one_mul]; exact NonnegKernel.harmonicPart_le _ _ _
    | succ j ih =>
      intro n hn
      rw [harmG_chain hw0 hw h1]
      refine (mul_le_mul_right (ih (n + 1) (hn.trans n.le_succ)) _).trans ?_
      have hy := lfpG_chain_le hw0 hw hN (hn.trans n.le_succ)
      have hyt := hx.ne_top (Sum.inr (Sum.inl (m, n + 1)))
      set y := lfpG w ev (Sum.inr (Sum.inl (m, n + 1)))
      have ht : (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by simp)
      have ht0 : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (by simp)
      have hratio : y / (2⁻¹ ^ n + (gateValue w ev (m, n) + y)) ≤ 4 / 5 := by
        refine ENNReal.div_le_of_le_mul ?_
        have hy' : y ≤ 4 * 2⁻¹ ^ n := hy.trans_eq (by
          rw [pow_succ, show (8 : ℝ≥0∞) * (2⁻¹ ^ n * 2⁻¹) = 4 * 2⁻¹ ^ n * (2 * 2⁻¹) by ring,
            ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one])
        calc y = 1 / 5 * y + 4 / 5 * y := by
              rw [← add_mul, ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 4 = 5 by norm_num,
                ENNReal.div_self (by simp) ENNReal.ofNat_ne_top, one_mul]
          _ ≤ 1 / 5 * (4 * 2⁻¹ ^ n) + 4 / 5 * y := by gcongr
          _ = 4 / 5 * (2⁻¹ ^ n + y) := by simp only [div_eq_mul_inv]; ring
          _ ≤ 4 / 5 * (2⁻¹ ^ n + (gateValue w ev (m, n) + y)) := by gcongr; exact le_add_self
      calc ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) * lfpG w ev (Sum.inr (Sum.inl (m, n))) /
            (2⁻¹ ^ n + (gateValue w ev (m, n) + y)) * ((4 / 5) ^ j * y)
          = ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) * ((4 / 5) ^ j *
              (y / (2⁻¹ ^ n + (gateValue w ev (m, n) + y)))) *
                lfpG w ev (Sum.inr (Sum.inl (m, n))) := by simp only [div_eq_mul_inv]; ring
        _ ≤ 1 * ((4 / 5) ^ j * (4 / 5)) * lfpG w ev (Sum.inr (Sum.inl (m, n))) := by
            gcongr
            exact ENNReal.coe_le_one_iff.2 tsub_le_self
        _ = _ := by rw [one_mul, pow_succ]
  refine eq_zero_of_forall_pow_le (hx.ne_top _) (r := 4 / 5) ?_ fun j ↦ key j n hn
  exact ENNReal.div_lt_of_lt_mul (by norm_num)

/-- **Where every chain has finitely many silent levels the profile is exact.** Here the weights `w`
are positive and sum to one, and each search succeeds at most once. -/
theorem harmG_eq_zero [Nonempty ι] (hfin : ∀ m, (silent ev m).Finite) : harmG w ev = 0 := by
  have hx := isSolvedCharge_lfpG hw0 hw h1
  have hch : ∀ m n, harmG w ev (Sum.inr (Sum.inl (m, n))) = 0 := by
    intro m
    obtain ⟨N, hN⟩ := (hfin m).bddAbove
    have ht : ∀ n, N + 1 ≤ n → harmG w ev (Sum.inr (Sum.inl (m, n))) = 0 := fun n hn ↦
      harmG_chain_tail hw0 hw h1 (N := N + 1) (fun k hk h ↦ absurd (hN h) (by omega)) hn
    have hdown : ∀ j n, N + 1 ≤ n + j → harmG w ev (Sum.inr (Sum.inl (m, n))) = 0 := by
      intro j
      induction j with
      | zero => exact fun n hn ↦ ht n hn
      | succ j ih =>
        intro n hn
        rw [harmG_chain hw0 hw h1, ih (n + 1) (by omega), mul_zero]
    exact fun n ↦ hdown (N + 1) n (by omega)
  have hsp : ∀ j m, harmG w ev (Sum.inl m) ≤ 2⁻¹ ^ j * lfpG w ev (Sum.inl m) := by
    intro j
    induction j with
    | zero => intro m; rw [pow_zero, one_mul]; exact NonnegKernel.harmonicPart_le _ _ _
    | succ j ih =>
      intro m
      rw [harmG_spine hw0 hw h1, hch, add_zero]
      refine (mul_le_mul_right (ih (m + 1)) _).trans ?_
      set y := lfpG w ev (Sum.inl (m + 1))
      set z := lfpG w ev (Sum.inr (Sum.inl (m, 0)))
      have hr : y / (1 + (y + z)) ≤ 1 := ENNReal.div_le_of_le_mul (by
        rw [one_mul]; exact le_add_left le_self_add)
      calc 2⁻¹ * lfpG w ev (Sum.inl m) / (1 + (y + z)) * (2⁻¹ ^ j * y)
          = 2⁻¹ ^ j * 2⁻¹ * (y / (1 + (y + z))) * lfpG w ev (Sum.inl m) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ 2⁻¹ ^ j * 2⁻¹ * 1 * lfpG w ev (Sum.inl m) := by gcongr
        _ = _ := by rw [mul_one, pow_succ]
  funext R
  rcases R with m | ⟨m, n⟩ | q
  · exact eq_zero_of_forall_pow_le (hx.ne_top _) (r := 2⁻¹) (by simp) fun j ↦ hsp j m
  · exact hch m n
  · exact harmG_gate hw0 hw h1 q

/-- **A chain with infinitely many silent levels has a positive harmonic part.** Here the weights
`w` are positive and sum to one, and each search succeeds at most once. -/
theorem harmG_ne_zero [Nonempty ι] {m : ℕ} (hinf : (silent ev m).Infinite) :
    harmG w ev (Sum.inr (Sum.inl (m, 3))) ≠ 0 := by
  have hx := isSolvedCharge_lfpG hw0 hw h1
  have hlow : ∀ n, (2 : ℝ≥0∞) ^ n ≤ lfpG w ev (Sum.inr (Sum.inl (m, n))) := by
    have hg := isSolvedCharge_gfp_passStop (k := fun _ b ↦ b.toNat) (fun _ ↦ rfl)
      (psCharge_pos (passCost_pos (w := w) (ev := ev) m))
        (psShares_pos stopShare_pos stopShare_le_half)
    have heq := eq_of_isSolvedCharge_ps (passCost_pos m) stopShare_pos stopShare_le_half
      (hinf.mono fun n hn ↦ one_le_passCost hw hn) (solved_chain hx hw m) hg
    have hL : (fun n ↦ (2 : ℝ≥0∞) ^ n) ≤
        (passStop.chargedPhiAtShares (psCharge (passCost w ev m))
          (psShares stopShare)).gfp := by
      refine OrderHom.le_gfp _ fun n ↦ ?_
      change (2 : ℝ≥0∞) ^ n ≤ _
      rw [chain_chargedPhiAtShares_apply, psStep, ENNReal.le_inv_iff_le_inv]
      have h2 : ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) / (passCost w ev m n + 2 ^ (n + 1)) ≤
          2⁻¹ ^ (n + 1) := by
        rw [← ENNReal.inv_pow, ← one_div]
        exact ENNReal.div_le_div (ENNReal.coe_le_one_iff.2 tsub_le_self) le_add_self
      have h3 : (stopShare n : ℝ≥0∞) ≤ 2⁻¹ ^ (n + 1) := by
        have : stopShare n ≤ 2⁻¹ ^ (n + 1) := by
          rw [stopShare, pow_succ']
          gcongr
          rw [← NNReal.coe_le_coe]; norm_num
        simpa [ENNReal.inv_pow] using ENNReal.coe_le_coe.2 this
      refine (add_le_add h2 h3).trans_eq ?_
      rw [ENNReal.inv_pow, ← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero
        ENNReal.ofNat_ne_top, one_mul]
    intro n
    have h := hL n
    rwa [← heq] at h
  let α : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 - 5 * (1 / 2) ^ n)
  classical
  let u : GatedRule → ℝ≥0∞ := Sum.elim (fun _ ↦ 0) (Sum.elim
    (fun q ↦ if q.1 = m then α q.2 * lfpG w ev (Sum.inr (Sum.inl q)) else 0) fun _ ↦ 0)
  have hα : ∀ n, α n ≤ 1 := fun n ↦ ENNReal.ofReal_le_one.2 (by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith)
  have hux : u ≤ lfpG w ev := by
    rintro (k | ⟨k, n⟩ | q)
    · exact bot_le
    · change (if k = m then _ else _) ≤ _
      split_ifs
      · exact mul_le_of_le_one_left' (hα n)
      · exact bot_le
    · exact bot_le
  have hstep : ∀ n, α n ≤ ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) *
      (lfpG w ev (Sum.inr (Sum.inl (m, n + 1))) /
        (2⁻¹ ^ n + (gateValue w ev (m, n) + lfpG w ev (Sum.inr (Sum.inl (m, n + 1)))))) *
          α (n + 1) := by
    intro n
    have hy := hlow (n + 1)
    have hyt := hx.ne_top (Sum.inr (Sum.inl (m, n + 1)))
    have hy0 := hx.pos (Sum.inr (Sum.inl (m, n + 1)))
    set y := lfpG w ev (Sum.inr (Sum.inl (m, n + 1)))
    have hd := gateValue_le_one (ev := ev) hw (m, n)
    have hdt := ne_top_of_le_ne_top ENNReal.one_ne_top hd
    set d := gateValue w ev (m, n)
    have ht : (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    have hr0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hr1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases le_or_gt (1 - 5 * ((1 : ℝ) / 2) ^ n) 0 with h0 | h0
    · simp only [α]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
    · have hY : (2 : ℝ) ^ (n + 1) ≤ y.toReal := by
        simpa using ENNReal.toReal_mono hyt hy
      have hD : d.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hd
      have hratio : ENNReal.ofReal (1 - (1 / 2) ^ n) ≤ y / (2⁻¹ ^ n + (d + y)) := by
        have hDt : (2⁻¹ : ℝ≥0∞) ^ n + (d + y) ≠ ⊤ :=
          ENNReal.add_ne_top.2 ⟨ht, ENNReal.add_ne_top.2 ⟨hdt, hyt⟩⟩
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl hDt),
          ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.toReal_add ht (ENNReal.add_ne_top.2 ⟨hdt, hyt⟩), ENNReal.toReal_add hdt hyt]
        have e : ((2⁻¹ : ℝ≥0∞) ^ n).toReal = (1 / 2) ^ n := by simp
        rw [e]
        have hprod : ((1 : ℝ) / 2) ^ n * 2 ^ (n + 1) = 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        have h3 : 2 ≤ ((1 : ℝ) / 2) ^ n * y.toReal := by
          exact hprod.symm.le.trans (mul_le_mul_of_nonneg_left hY hr0.le)
        have hd0 : 0 ≤ d.toReal := ENNReal.toReal_nonneg
        nlinarith
      have hs : ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - 1 / 4 * (1 / 2) ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub ((stopShare_le_half n).trans (by
          rw [← NNReal.coe_le_coe]; norm_num))]
        simp [stopShare]
      rw [hs]
      refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hratio _) _)
      simp only [α]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith), pow_succ]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg hr0.le hr0.le, mul_nonneg (mul_nonneg hr0.le hr0.le) hr0.le]
  have hu : u ≤ (gatedChains ι).meanMatrix ((gatedChains ι).pricingOutput
      (gatedCharge w ev) (gatedShares w) (lfpG w ev)) • u := by
    rintro (k | ⟨k, n⟩ | q)
    · exact bot_le
    · rw [meanMatrix_smul_chain, pricingOutput_none, prodCharge_chain, solved_gate hx]
      by_cases hk : k = m
      · subst hk
        have e1 : ∀ n, u (Sum.inr (Sum.inl (k, n))) = α n * lfpG w ev (Sum.inr (Sum.inl (k, n))) :=
          fun n ↦ if_pos rfl
        have e2 : u (Sum.inr (Sum.inr (k, n))) = 0 := rfl
        rw [e1, e1, e2, zero_add]
        refine (mul_le_mul_left (hstep n) _).trans_eq ?_
        simp only [div_eq_mul_inv, tailShare]
        ring
      · have e1 : u (Sum.inr (Sum.inl (k, n))) = 0 := if_neg hk
        rw [e1]; exact bot_le
    · exact bot_le
  have h3 : u (Sum.inr (Sum.inl (m, 3))) ≠ 0 := by
    have e1 : u (Sum.inr (Sum.inl (m, 3))) = α 3 * lfpG w ev (Sum.inr (Sum.inl (m, 3))) :=
      if_pos rfl
    rw [e1]
    refine mul_ne_zero ?_ (hx.pos _).ne'
    simp only [α]
    exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  exact ne_bot_of_le_ne_bot h3 (NonnegKernel.le_harmonicPart_of_le_smul hux hu _)

/-- **The profile is exact exactly when every chain has finitely many silent levels.** Here, on the
gated chains at the charges `gatedCharge w ev` and the shares `gatedShares w`, the weights `w` are
positive and sum to one, and the search `ev q` at each gate `D_q` succeeds at most once. -/
theorem isExactProfile_iff_silent [Nonempty ι] :
    (gatedChains ι).IsExactProfile (gatedCharge w ev) (gatedShares w) ↔
      ∀ m, (silent ev m).Finite := by
  constructor
  · intro h m
    by_contra hinf
    exact harmG_ne_zero hw0 hw h1 hinf (congrFun h _)
  · exact harmG_eq_zero hw0 hw h1

end Exact

end HiddenChargeWitness

end CountableSkeleton

end PricedGrammars
