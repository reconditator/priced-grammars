/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableNonProductiveFixedPointWitness

/-!
# Witness: the set of solved charges need not be compact when the greatest fixed point is infinite

The chain `R_n → ⟨R_{n+1}⟩` (`n ≥ 0`), one production per rule, charged `2^{−n}` at `R_n`, at
the share profile `sp ≡ 1` (share scale one at every rule). No rule is productive. Its solved
charges are exactly the vectors `x_n = 2^{1−n} + C` with `C ∈ [0, ∞)`; the least fixed point is
the one with `C = 0`, the greatest fixed point is `∞` at every rule, and the values of the solved
charges at `R_0` are exactly `[2, ∞)`. The set of solved charges is therefore not compact.

The compactness theorem `CountableSkeleton.isCompact_setOf_isSolvedCharge` asks for unnormalised
shares, the least fixed point a solved charge, and the greatest fixed point finite at every rule.
Here the first two hold and the third fails, and the conclusion fails: the hypothesis on the
greatest fixed point cannot be dropped. The charge is positive and the positive rule floor holds
(`Σ_p m_p / γ_p = 2^n` at `R_n`), so the set of solved charges is still connected
(`CountableSkeleton.isConnected_setOf_isSolvedCharge`); it is the interval at `R_0` that is not
closed.

## Main results

* `CountableSkeleton.SolvedChargesNotCompactWitness.isSolvedCharge_iff` — the solved charges are
  exactly the `fixedPoint C` with `C ≠ ∞`.
* `CountableSkeleton.SolvedChargesNotCompactWitness.chargedLfp_eq` — the least fixed point is
  `fixedPoint 0`, a solved charge.
* `CountableSkeleton.SolvedChargesNotCompactWitness.gfp_eq_top` — the greatest fixed point is `∞`
  at every rule.
* `CountableSkeleton.SolvedChargesNotCompactWitness.image_apply_zero_setOf_isSolvedCharge` — the
  values at `R_0` of the solved charges are `[2, ∞)`.
* `CountableSkeleton.SolvedChargesNotCompactWitness.witness_passOnly_not_isCompact` — positive
  charge, share profile, positive rule floor, no rule productive, the least fixed point solved,
  the greatest fixed point infinite at `R_0`, and the set of solved charges not compact.

## Modeling decisions

* The skeleton, charge, shares and the vectors `fixedPoint C` are those of
  `PricedGrammars.Witness.CountableNonProductiveFixedPointWitness`, read through its pricing step
  `chargedPhiAtShares_apply'`.
* Non-compactness is read through the values at `R_0`: a compact set has a compact image under
  evaluation at a rule, and `[2, ∞)` has no greatest element.

## Scope

This module is a witness: one hand-built skeleton with infinitely many rules, one charge and one
share profile; nothing here is a result about every admissible grammar. It shows only that the set
of all solved charges can fail to be compact when the greatest fixed point is infinite at `R_0`, and
that a skeleton with no productive rule can carry solved charges at share scale one
(`CountableSkeleton.SolvedChargesNotCompactWitness.witness_passOnly_not_isCompact`).

## Tags

witness, countable skeleton, chain grammar, solved charge, compactness, greatest fixed point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Set

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargesNotCompactWitness

open NonProductiveFixedPointWitness

/-- **Every fixed point lies above `fixedPoint 0`**: a fixed point of the charged operator, in
`[0, ∞]`, is at least `2^{1−n}` at `R_n`. Here, on the pass-only chain, the charge is the halving
charge and the share profile is `sp ≡ 1`. -/
theorem fixedPoint_zero_le {y : ℕ → ℝ≥0∞}
    (hy : passOnly.chargedPhiAtShares halvingCharge unitShares y = y) : fixedPoint 0 ≤ y := by
  have hsum : ∀ N n, ∑ k ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (n + k) ≤ y n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro n
      rw [Finset.sum_range_succ', add_zero, ← congrFun hy n, chargedPhiAtShares_apply', add_comm]
      gcongr
      refine le_trans (le_of_eq ?_) (ih (n + 1))
      exact Finset.sum_congr rfl fun k _ ↦ by rw [add_right_comm, add_assoc]
  intro n
  have htsum : ∑' k, (2⁻¹ : ℝ≥0∞) ^ (n + k) = fixedPoint 0 n := by
    simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv, fixedPoint, add_zero, mul_comm]
  rw [← htsum]
  exact ENNReal.tsum_le_of_sum_range_le fun N ↦ hsum N n

/-- **The solved charges are exactly the `fixedPoint C` with `C` finite.** Here, on the pass-only
chain, the charge is the halving charge and the share profile is `sp ≡ 1`. -/
theorem isSolvedCharge_iff {y : ℕ → ℝ≥0∞} :
    passOnly.IsSolvedCharge halvingCharge unitShares y ↔ ∃ C, C ≠ ⊤ ∧ y = fixedPoint C := by
  refine ⟨fun hy ↦ ?_, fun ⟨C, hC, h⟩ ↦ h ▸ isSolvedCharge_fixedPoint hC⟩
  have hle := fixedPoint_zero_le hy.fixed
  have hfin : ∀ n, fixedPoint 0 n ≠ ⊤ := fun n ↦
    ((hle n).trans_lt (hy.ne_top n).lt_top).ne
  have hstep : ∀ n, 2⁻¹ ^ n + fixedPoint 0 (n + 1) = fixedPoint 0 n := fun n ↦ by
    rw [← chargedPhiAtShares_apply', chargedPhiAtShares_fixedPoint]
  have hD : ∀ n, y (n + 1) - fixedPoint 0 (n + 1) = y n - fixedPoint 0 n := fun n ↦ by
    have h1 : y n = fixedPoint 0 n + (y (n + 1) - fixedPoint 0 (n + 1)) := by
      rw [← congrFun hy.fixed n, chargedPhiAtShares_apply', ← hstep, add_assoc,
        add_tsub_cancel_of_le (hle (n + 1))]
    rw [h1, ENNReal.add_sub_cancel_left (hfin n)]
  have hconst : ∀ n, y n - fixedPoint 0 n = y 0 - fixedPoint 0 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [hD, ih]
  refine ⟨y 0 - fixedPoint 0 0, (tsub_le_self.trans_lt (hy.ne_top 0).lt_top).ne, ?_⟩
  funext n
  have hf0 : fixedPoint 0 n = 2 * 2⁻¹ ^ n := add_zero _
  rw [← hconst n]
  change y n = 2 * 2⁻¹ ^ n + (y n - fixedPoint 0 n)
  rw [hf0, add_tsub_cancel_of_le (hf0 ▸ hle n)]

/-- **The least fixed point is `fixedPoint 0`**, `2^{1−n}` at `R_n`. Here, on the pass-only chain,
the charge is the halving charge and the share profile is `sp ≡ 1`. -/
theorem chargedLfp_eq : passOnly.chargedLfp halvingCharge unitShares = fixedPoint 0 :=
  le_antisymm (OrderHom.lfp_le_fixed _ (chargedPhiAtShares_fixedPoint 0))
    (fixedPoint_zero_le (OrderHom.map_lfp _))

/-- **The greatest fixed point is `∞` at every rule.** Here, on the pass-only chain, the charge is
the halving charge and the share profile is `sp ≡ 1`. -/
theorem gfp_eq_top : OrderHom.gfp (passOnly.chargedPhiAtShares halvingCharge unitShares) = ⊤ := by
  refine top_le_iff.mp (OrderHom.le_gfp _ (le_of_eq ?_))
  have h := chargedPhiAtShares_fixedPoint ⊤
  have htop : fixedPoint ⊤ = ⊤ := funext fun n ↦ by simp [fixedPoint]
  rw [htop] at h
  exact h.symm

/-- **The values at `R_0` are `[2, ∞)`**: the solved charges take at `R_0` exactly the finite values
from `2` on. Here, on the pass-only chain, the charge is the halving charge and the share profile is
`sp ≡ 1`. -/
theorem image_apply_zero_setOf_isSolvedCharge :
    (fun y ↦ y 0) '' {y | passOnly.IsSolvedCharge halvingCharge unitShares y} = Ico 2 ⊤ := by
  ext t
  simp only [Set.mem_image, isSolvedCharge_iff, Set.mem_Ico]
  constructor
  · rintro ⟨y, ⟨C, hC, rfl⟩, rfl⟩
    simp only [fixedPoint, pow_zero, mul_one]
    exact ⟨le_self_add, ENNReal.add_ne_top.mpr ⟨by simp, hC⟩ |>.lt_top⟩
  · rintro ⟨h2, ht⟩
    refine ⟨fixedPoint (t - 2), ⟨t - 2, ?_, rfl⟩, ?_⟩
    · exact (tsub_le_self.trans_lt ht).ne
    · simp only [fixedPoint, pow_zero, mul_one]
      exact add_tsub_cancel_of_le h2

/-- **The set of solved charges is not compact.** Here, on the pass-only chain, the charge is the
halving charge and the share profile is `sp ≡ 1`. -/
theorem not_isCompact_setOf_isSolvedCharge :
    ¬ IsCompact {y | passOnly.IsSolvedCharge halvingCharge unitShares y} := by
  intro hK
  have hI : IsCompact (Ico (2 : ℝ≥0∞) ⊤) := by
    rw [← image_apply_zero_setOf_isSolvedCharge]
    exact hK.image (continuous_apply 0)
  obtain ⟨g, ⟨hg2, hgt⟩, hmax⟩ := hI.exists_isGreatest ⟨2, le_rfl, by simp⟩
  have hmem : g + 1 ∈ Ico (2 : ℝ≥0∞) ⊤ :=
    ⟨hg2.trans le_self_add, ENNReal.add_lt_top.mpr ⟨hgt, ENNReal.one_lt_top⟩⟩
  exact absurd (hmax hmem) (not_le.mpr (ENNReal.lt_add_right hgt.ne one_ne_zero))

/-- **The positive rule floor holds**: `Σ_p m_p / γ_p = 2^n < ∞` at `R_n`. Here, on the pass-only
chain, the charge is the halving charge and the share profile is `sp ≡ 1`. -/
theorem hasPositiveRuleFloor : passOnly.HasPositiveRuleFloor halvingCharge unitShares := by
  intro n
  change ∑' _ : Unit, (1 : ℝ≥0∞) / ((2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) ≠ ⊤
  simp

/-- **Witness: the finiteness of the greatest fixed point is needed for compactness.** On the
pass-only chain at the halving charge and the share profile `sp ≡ 1`: the charge is positive, the
shares are a share profile, the positive rule floor holds, no rule is productive, the least fixed
point is a solved charge, the greatest fixed point is `∞` at `R_0`, and the set of solved charges
is not compact. -/
theorem witness_passOnly_not_isCompact :
    passOnly.IsPositiveCharge halvingCharge ∧ passOnly.IsShareProfile unitShares ∧
      passOnly.HasPositiveRuleFloor halvingCharge unitShares ∧
      (∀ n, ¬ passOnly.IsProductive n) ∧
      passOnly.IsSolvedCharge halvingCharge unitShares
        (passOnly.chargedLfp halvingCharge unitShares) ∧
      OrderHom.gfp (passOnly.chargedPhiAtShares halvingCharge unitShares) 0 = ⊤ ∧
      ¬ IsCompact {y | passOnly.IsSolvedCharge halvingCharge unitShares y} :=
  ⟨isPositiveCharge_halvingCharge, isShareProfile_unitShares, hasPositiveRuleFloor,
    not_isProductive, chargedLfp_eq ▸ isSolvedCharge_fixedPoint ENNReal.zero_ne_top,
    by rw [gfp_eq_top]; rfl, not_isCompact_setOf_isSolvedCharge⟩

end SolvedChargesNotCompactWitness

end CountableSkeleton

end PricedGrammars
