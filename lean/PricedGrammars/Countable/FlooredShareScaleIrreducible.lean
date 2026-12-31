/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.LeastShareScale
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.LeastShareScaleByClass

/-!
# The floored least share scale with any number of productions at a rule

For a law `Q` with an irreducible mean matrix `M_Q` the least share scale over the floored charges
is the global rate `ρ_glob`, attained, at a finite global rate, exactly when the global rate is,
whatever the number of productions at a rule. With infinitely many productions a generation mean
`(M_Q^n 𝟙)(R)` can be infinite. At an irreducible kernel such a value recurs along a cycle through
`R`, which makes the growth rate infinite: so at a finite global rate every generation mean is
finite, and above the global rate the unit charge has a finite discounted expected charge.

## Main results

* `NonnegKernel.IsIrreducible.pow_smul_one_ne_top_of_rowGrowthRate_ne_top` — at an irreducible
  kernel with a finite row growth rate every row sum of every power is finite.
* `CountableSkeleton.isDialVector_unitCharge_of_isIrreducible`,
  `CountableSkeleton.leastShareScale_flooredChargeClass_eq_globalRate_of_isIrreducible`,
  `CountableSkeleton.isLeastShareScaleAttained_flooredChargeClass_iff_of_isIrreducible` — the unit
  charge realises every share scale above the global rate; the least share scale over the floored
  charges is the global rate, attained, at a finite global rate, iff the global rate is.
* `CountableSkeleton.leastShareScale_pathDivergentChargeClass_le_globalRate_of_isIrreducible`,
  `CountableSkeleton.discountedExpectedCharge_ne_top_iff_of_isIrreducible` — the path-divergent
  least share scale is at most the global rate; at charges in `[γ_min, γ_max]` the discounted
  expected charge is finite exactly above the global rate or at an attained one.

## Modeling decisions

* The rates are those of `PricedGrammars/Countable/LeastShareScaleByClass.lean`, whose statements
  ask finitely many productions at every rule; irreducibility replaces that hypothesis here.

## Scope

At a mean matrix that is not irreducible, with infinitely many productions at a rule, nothing is
said here.

## Tags

countable skeleton, share scale, global rate, charge floor, irreducible kernel, growth rate
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries NonnegKernel

open scoped ENNReal NNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **At an irreducible kernel with a finite row growth rate every row sum of every power is
finite.** An infinite one at `i` after `n` steps recurs after `n + j·k` steps, `k` the length of a
cycle through `i`. -/
theorem IsIrreducible.pow_smul_one_ne_top_of_rowGrowthRate_ne_top {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι}
    (hρ : rowGrowthRate K o ≠ ⊤) (n : ℕ) (i : ι) : (K ^ n • fun _ => (1 : ℝ≥0∞)) i ≠ ⊤ := by
  intro htop
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ (K ^ k) i i ≠ 0 := by
    obtain ⟨j, hj⟩ := hK.ne_zero_row i
    obtain ⟨a, ha⟩ := hK.exists_pow_apply_ne_zero j i
    refine ⟨a + 1, by omega, fun h0 => ?_⟩
    rw [pow_succ', mul_apply] at h0
    exact mul_ne_zero hj ha (ENNReal.tsum_eq_zero.1 h0 j)
  have hpow : ∀ j : ℕ, (K ^ (k * j)) i i ≠ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [mul_add, mul_one, pow_add, mul_apply]
      intro h0
      exact mul_ne_zero ih hk (ENNReal.tsum_eq_zero.1 h0 i)
  have hinf : ∀ j : ℕ, (K ^ (n + k * j) • fun _ => (1 : ℝ≥0∞)) i = ⊤ := fun j => by
    refine top_le_iff.1 ?_
    have := pow_apply_mul_le_pow_add_smul K (fun _ => (1 : ℝ≥0∞)) (k * j) n i i
    rwa [htop, ENNReal.mul_top (hpow j)] at this
  refine hρ ?_
  rw [hK.rowGrowthRate_eq o i, rowGrowthRate, limsup_eq_iInf_iSup_of_nat']
  refine iInf_eq_top.2 fun N => top_le_iff.1 ?_
  have hN : N ≤ n + k * (N + 1) := by nlinarith
  refine le_iSup_of_le (n + k * (N + 1) - N) ?_
  rw [Nat.sub_add_cancel hN, hinf]
  have : 0 < n + k * (N + 1) := by positivity
  rw [ENNReal.top_rpow_of_pos (by positivity)]

end NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The unit charge realises every share scale above the global rate**: a law with an irreducible
mean matrix, any number of productions at a rule, `ρ_glob < 𝔰 < ∞`. -/
theorem isDialVector_unitCharge_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) {s : ℝ≥0∞}
    (hρs : G.globalRate Q.rows o < s) (hs : s ≠ ⊤) :
    G.IsDialVector G.unitCharge Q.rows s
      (G.discountedExpectedCharge G.unitCharge Q.rows s) := by
  refine isDialVector_unitCharge_of_evalENNReal_ne_top Q (pos_of_gt hρs).ne' hs fun R => ?_
  refine evalENNReal_ne_top_of_lt_radiusENNReal (fun n => ?_) ?_
  · rw [coeff_rowSumSeries]
    exact hK.pow_smul_one_ne_top_of_rowGrowthRate_ne_top (o := o) (ne_top_of_lt hρs) n R
  · rw [radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.inv_lt_inv]
    exact (hK.rowGrowthRate_eq R o).trans_lt hρs

/-- **Over the floored charges the least share scale is the global rate**: a law with an irreducible
mean matrix, any number of productions at a rule. -/
theorem leastShareScale_flooredChargeClass_eq_globalRate_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.leastShareScale G.flooredChargeClass Q.rows = G.globalRate Q.rows o := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_)
    (le_leastShareScale fun s hs0 hs γ y hγ hy => globalRate_le_of_isDialVector Q hγ hs0.ne' hs
      hy o)
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  exact leastShareScale_le (pos_of_gt hr) hrt hasChargeFloor_unitCharge
    (isDialVector_unitCharge_of_isIrreducible Q hK o hr hrt)

/-- **Over the floored charges the least share scale is attained iff the global rate is
attained**, at a finite global rate: a law with an irreducible mean matrix, any number of
productions at a rule. -/
theorem isLeastShareScaleAttained_flooredChargeClass_iff_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {o : V} (hρ : G.globalRate Q.rows o ≠ ⊤) :
    G.IsLeastShareScaleAttained G.flooredChargeClass Q.rows ↔
      G.IsGlobalRateAttained Q.rows o := by
  have hρ0 : G.globalRate Q.rows o ≠ 0 := fun h0 =>
    hK.convergenceNorm_ne_zero o (le_antisymm (h0 ▸ convergenceNorm_le_rowGrowthRate _ o)
      bot_le)
  rw [IsLeastShareScaleAttained,
    leastShareScale_flooredChargeClass_eq_globalRate_of_isIrreducible Q hK o,
    isGlobalRateAttained_iff, isRowGrowthRateAttained_iff]
  constructor
  · rintro ⟨-, -, γ, y, hγ, hy⟩
    exact evalENNReal_rowSumSeries_ne_top_of_isDialVector Q hγ hρ0 hρ hy o
  · intro h
    refine ⟨pos_iff_ne_zero.mpr hρ0, hρ, G.unitCharge, _, hasChargeFloor_unitCharge,
      isDialVector_unitCharge_of_evalENNReal_ne_top Q hρ0 hρ fun R => ?_⟩
    have hR := (hK.isRowGrowthRateAttained_iff o R).1 ((isRowGrowthRateAttained_iff _ o).2 h)
    rw [isRowGrowthRateAttained_iff, hK.rowGrowthRate_eq R o] at hR
    exact hR

/-- **The path-divergent least share scale is at most the global rate**: a law with an irreducible
mean matrix, any number of productions at a rule. -/
theorem leastShareScale_pathDivergentChargeClass_le_globalRate_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.leastShareScale G.pathDivergentChargeClass Q.rows ≤ G.globalRate Q.rows o := by
  refine le_of_forall_gt_imp_ge_of_dense fun (r : ℝ≥0∞) hr => ?_
  rcases eq_or_ne r ⊤ with rfl | hrt
  · exact le_top
  exact leastShareScale_le (pos_of_gt hr) hrt (pathDivergentChargeClass_unitCharge _)
    (isDialVector_unitCharge_of_isIrreducible Q hK o hr hrt)

/-- **At charges in `[γ_min, γ_max]` the discounted expected charge is finite exactly above the
global rate or at an attained global rate**: a law with an irreducible mean matrix, any number of
productions at a rule, `𝔰 ∈ (0, ∞)`. -/
theorem discountedExpectedCharge_ne_top_iff_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hb : G.IsBoundedCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (R : V) :
    G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ ↔
      G.globalRate Q.rows R < s ∨
        (G.globalRate Q.rows R = s ∧ G.IsGlobalRateAttained Q.rows R) := by
  obtain ⟨c, hc0, hc⟩ := hfl
  obtain ⟨C, hC⟩ := hb
  have hlo := mul_discountedExpectedCharge_le_of_mul_chargePerNode_le s
    (fun R => chargePerNode_ge_of_floor Q hc R) R
  have hup := discountedExpectedCharge_le_mul_of_chargePerNode_le s
    (fun R => chargePerNode_le_of_ceiling Q hC R) R
  have hu : G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ ↔
      G.discountedExpectedCharge G.unitCharge Q.rows s R ≠ ⊤ := by
    constructor
    · intro h htop
      rw [htop, ENNReal.mul_top (by simp [hc0.ne']), top_le_iff] at hlo
      exact h hlo
    · exact fun h => ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h) hup
  rw [hu]
  constructor
  · intro h
    rw [discountedExpectedCharge_unitCharge_apply] at h
    have hev : evalENNReal ((G.meanMatrix Q.rows).rowSumSeries R) s⁻¹ ≠ ⊤ := fun htop => by
      rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hs)] at h
      exact h rfl
    have hle := le_radiusENNReal_of_evalENNReal_ne_top hev
    rw [radiusENNReal, ← rowGrowthRate_eq_coeffGrowthRate, ENNReal.inv_le_inv] at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, (isGlobalRateAttained_iff Q.rows R).2
        ((isRowGrowthRateAttained_iff _ R).2 (by rw [heq]; exact hev))⟩
  · rintro (hlt | ⟨heq, hatt⟩)
    · exact (isDialVector_unitCharge_of_isIrreducible Q hK R hlt hs).2.1 R
    · have h1 := (isRowGrowthRateAttained_iff _ R).1 ((isGlobalRateAttained_iff Q.rows R).1 hatt)
      rw [show (G.meanMatrix Q.rows).rowGrowthRate R = s from heq] at h1
      rw [discountedExpectedCharge_unitCharge_apply]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) h1

end CountableSkeleton

end PricedGrammars

end
