/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.MeanShapeForcing
public import PricedGrammars.Pricing.ZeroChargeChart
public import PricedGrammars.Witness.FreeExitWitness
public import PricedGrammars.Witness.UnnormalizedSharePricingWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Witness.NonnegFunWitness

/-!
# What fails at a charge that is zero on referencing productions

The failure witnesses of the zero-charge chart (`PricedGrammars.Pricing.ZeroChargeChart`), each a
statement about one small skeleton. The main witness is the two-rule skeleton `W12`
(`R → ⟨S⟩ | ⟨S⟩⟨S⟩`, `S → a | ⟨R⟩`, charge `0` everywhere except `1` on `a`, equal shares), which
has a strictly positive fixed point `Γ̄ = (5/3, 5/4)`. The witnesses on one-rule skeletons are the
library's, restated.

## Main results

* `ZeroChargeWitnesses.w12_isTerminalPositive`, `ZeroChargeWitnesses.w12_isFixedPoint_gammaBar` —
  the charge is terminal-positive and the shares are a share vector, and `Γ̄` is a strictly positive
  fixed point of `W12`; `W12` is productive (`ZeroChargeWitnesses.w12_productive`).
* `ZeroChargeWitnesses.w12_overshoot`, `ZeroChargeWitnesses.stayExit_overshoot` — the iteration from
  `0` rises above the fixed point: at `W12` the second Jacobi round gives `8/3 > 5/3`, on
  `S → ⟨S⟩ | a` (charges `0, 1`) the first update at the shares `(2 − u, u)` is `2/u > 1`.
* `ZeroChargeWitnesses.w12_chargedLfp`, `ZeroChargeWitnesses.w12_chargedLfp_not_fixedPoint`,
  `ZeroChargeWitnesses.w12_pricingOutput_chargedLfp_sum` — the supremum of the states from `0` is
  `(8/3, 2)`, not a fixed point; the output computed there has row `S` summing to `11/8`.
* `ZeroChargeWitnesses.w12_one_step_rate_lost` — the relative floor `δ_L` of the `L`-step sum has
  `δ₁ = 0` while the spectral radius `ρ` of the mean matrix has `ρ² = 1/2`; the rate needs two steps
  (`δ₂ = 1/2 = 1 − ρ²`).
* `ZeroChargeWitnesses.stayExit_size_unbounded` — the expected size is `2/u`, so no constant
  multiple of `Γ̄` bounds it.
* `ZeroChargeWitnesses.selfLoop_fixed_points_and_halting` — on `R → ⟨R⟩`, charge `0`, every
  positive constant and `0` are fixed points and the stopping rule halts from `0`.
* `ZeroChargeWitnesses.twoTerminal_output_not_positive` — `S → a | b`, charges `(0, 1)`: a strictly
  positive fixed point whose output gives `a` probability `0`.
* `ZeroChargeWitnesses.w12_not_monotone` — the charged operator is not monotone at the boundary
  of the orthant.

* `ZeroChargeWitnesses.w12_gap_two_eq_one_sub_sq` — `δ_2 = 1 − ρ(M)²` on `W12`.
* `ZeroChargeWitnesses.w12_phi_S_of_zero`, `ZeroChargeWitnesses.w12_phi_S_of_thousandth` — the
  value of `Φ(x)_S` on `W12` at every state with `x_R = 0` (it is `2`) and `x_R = 1/1000`
  (`2/1001`).
* `ZeroChargeWitnesses.w12_not_monotone_named` — the two states `x_R = 0`, `y_R = 1/1000` with
  `x ≤ y` and `Φ(x) ≰ Φ(y)`.

## Modeling decisions

* Rules of `W12` are `0 = R`, `1 = S`; production `0` of `R` is `⟨S⟩`, production `1` is
  `⟨S⟩⟨S⟩`; production `0` of `S` is `a`, production `1` is `⟨R⟩`.
* A vanishing term of the harmonic sum reads as `0` (`0⁻¹ = 0`), as in the library's operator.
* The Jacobi iteration is `chargedIter` with the schedule that updates every rule at every step.

## Scope

Witnesses on skeletons with one or two rules; nothing here is a statement about other skeletons.
`ZeroChargeWitnesses.selfLoop_fixed_points_and_halting` and
`ZeroChargeWitnesses.twoTerminal_output_not_positive` are the library's statements restated; on
`R → ⟨R⟩` productivity fails (`¬ selfLoop.Productive`), and on `S → a | b` the charge is `0` on
`a`, so it is not terminal-positive.

## Tags

witness, zero charge, terminal-positive
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace ZeroChargeWitnesses

open Skeleton ZeroCharge

/-- **W12**: `R → ⟨S⟩ | ⟨S⟩⟨S⟩`, `S → a | ⟨R⟩`; rules `0 = R`, `1 = S`. -/
abbrev w12 : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R = 0 then (if S = 1 then p.val + 1 else 0) else (if p = 1 ∧ S = 0 then 1 else 0)
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The charge of `W12`: `1` on `a`, `0` on every production that references a rule. -/
abbrev w12Charge : w12.ProdFun := fun R p => if R = 1 ∧ p = 0 then 1 else 0

/-- Equal shares on `W12`. -/
abbrev w12Shares : w12.ProdFun := fun _ _ => 1

/-- A strictly positive fixed point `Γ̄ = (5/3, 5/4)` of `W12` at its charge and equal shares. -/
noncomputable def gammaBar : Fin 2 → ℝ := fun R => if R = 0 then 5 / 3 else 5 / 4

lemma w12_phi_R (x : Fin 2 → ℝ) :
    w12.chargedPhiAtShares w12Charge w12Shares x 0 = 4 * x 1 / 3 := by
  simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, w12Charge, w12Shares]
  by_cases h : x 1 = 0
  · simp [h]
  · field_simp
    ring

lemma w12_phi_S (x : Fin 2 → ℝ) :
    w12.chargedPhiAtShares w12Charge w12Shares x 1 = 2 / (1 + (x 0)⁻¹) := by
  simp [chargedPhiAtShares, prodCharge, Fin.sum_univ_two, Skeleton.n, w12Charge, w12Shares]

lemma w12_productive : w12.Productive := by
  have hS : w12.IsProductive 1 :=
    Skeleton.IsProductive.step (0 : Fin 2) fun S h => absurd (by simp) h
  intro R
  fin_cases R
  · refine Skeleton.IsProductive.step (0 : Fin 2) fun S h => ?_
    have : S = 1 := by
      by_contra hne
      exact h (by simp [hne])
    exact this ▸ hS
  · exact hS

/-- The charge of `W12` is terminal-positive, and equal shares are a share vector. -/
theorem w12_isTerminalPositive :
    IsTerminalPositive w12 w12Charge ∧ w12.IsShareVector w12Shares := by
  refine ⟨⟨fun R p => ?_, fun R p hp => ?_⟩, fun R p => ?_, fun R => ?_⟩
  · simp only [w12Charge]; split_ifs <;> norm_num
  · fin_cases R <;> fin_cases p
    · simp at hp
    · simp at hp
    · simp [w12Charge]
    · have := hp 0
      simp at this
  · exact one_pos
  · simp [Skeleton.n]

/-- The vector `Γ̄` (`gammaBar`) is a strictly positive fixed point of `W12` at its charge and equal
shares. -/
theorem w12_isFixedPoint_gammaBar :
    (∀ R, 0 < gammaBar R) ∧ w12.IsNonnegFixedPoint w12Charge w12Shares gammaBar := by
  have hpos : ∀ R, 0 < gammaBar R := fun R => by
    fin_cases R <;> simp [gammaBar]
  have h0 : w12.chargedPhiAtShares w12Charge w12Shares gammaBar 0 = gammaBar 0 := by
    rw [w12_phi_R]; simp [gammaBar]; norm_num
  have h1 : w12.chargedPhiAtShares w12Charge w12Shares gammaBar 1 = gammaBar 1 := by
    rw [w12_phi_S]; simp [gammaBar]; norm_num
  refine ⟨hpos, fun R => (hpos R).le, fun R => ?_⟩
  fin_cases R
  · exact h0
  · exact h1

/-! ### The Jacobi iteration and the supremum from zero -/

local notation "Φ" => w12.chargedPhiAtShares w12Charge w12Shares

lemma Φ_zero_0 : Φ 0 0 = 0 := by rw [w12_phi_R]; simp
lemma Φ_zero_1 : Φ 0 1 = 2 := by rw [w12_phi_S]; simp

lemma iter_one_0 : (Φ^[1] 0) 0 = 0 := Φ_zero_0
lemma iter_one_1 : (Φ^[1] 0) 1 = 2 := Φ_zero_1
lemma iter_two_0 : (Φ^[2] 0) 0 = 8 / 3 := by
  rw [Function.iterate_succ_apply', w12_phi_R, Function.iterate_one]
  rw [Φ_zero_1]; norm_num
lemma iter_two_1 : (Φ^[2] 0) 1 = 2 := by
  rw [Function.iterate_succ_apply', w12_phi_S, Function.iterate_one, Φ_zero_0]; norm_num

lemma iter_bound (k : ℕ) :
    0 ≤ (Φ^[k] 0) 0 ∧ (Φ^[k] 0) 0 ≤ 8 / 3 ∧ 0 ≤ (Φ^[k] 0) 1 ∧ (Φ^[k] 0) 1 ≤ 2 := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', w12_phi_R, w12_phi_S]
    have hinv : 0 ≤ ((Φ^[k] 0) 0)⁻¹ := inv_nonneg.mpr h0
    refine ⟨by positivity, by linarith, by positivity, ?_⟩
    exact div_le_self (by norm_num) (by linarith)

lemma chargedIter_univ_eq (t : ℕ) :
    w12.chargedIter w12Charge w12Shares (fun _ => Finset.univ) 0 t = Φ^[t] 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    funext R
    rw [chargedIter_succ, if_pos (Finset.mem_univ _), ih, Function.iterate_succ_apply']

/-- **The rise from zero fails (W12).** The Jacobi iteration from `0` has first coordinates
`0, 0, 8/3` and second `0, 2, 2` and overshoots `Γ̄ = (5/3, 5/4)` at the second round. Here the
grammar is `W12`, with its charge and equal shares. -/
theorem w12_overshoot :
    w12.chargedIter w12Charge w12Shares (fun _ => Finset.univ) 0 1 = ![0, 2] ∧
    w12.chargedIter w12Charge w12Shares (fun _ => Finset.univ) 0 2 = ![8 / 3, 2] ∧
    gammaBar 0 < w12.chargedIter w12Charge w12Shares (fun _ => Finset.univ) 0 2 0 ∧
    gammaBar 1 < w12.chargedIter w12Charge w12Shares (fun _ => Finset.univ) 0 2 1 := by
  rw [chargedIter_univ_eq, chargedIter_univ_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext R; fin_cases R
    · exact iter_one_0
    · exact iter_one_1
  · funext R; fin_cases R
    · exact iter_two_0
    · exact iter_two_1
  · rw [iter_two_0]; simp [gammaBar]; norm_num
  · rw [iter_two_1]; simp [gammaBar]; norm_num

/-- **The supremum from zero (W12).** `sup_k Φ^k(0) = (8/3, 2)`. Here `Φ` is the charged operator of
`W12` at its charge and equal shares. -/
theorem w12_chargedLfp : w12.chargedLfp w12Charge w12Shares 0 = 8 / 3 ∧
    w12.chargedLfp w12Charge w12Shares 1 = 2 := by
  have hb0 : BddAbove (Set.range fun k : ℕ => (Φ^[k] 0) 0) :=
    ⟨8 / 3, by rintro _ ⟨k, rfl⟩; exact (iter_bound k).2.1⟩
  have hb1 : BddAbove (Set.range fun k : ℕ => (Φ^[k] 0) 1) :=
    ⟨2, by rintro _ ⟨k, rfl⟩; exact (iter_bound k).2.2.2⟩
  refine ⟨?_, ?_⟩
  · rw [chargedLfp_apply]
    exact le_antisymm (ciSup_le fun k => (iter_bound k).2.1)
      (le_ciSup_of_le hb0 2 (iter_two_0.ge))
  · rw [chargedLfp_apply]
    exact le_antisymm (ciSup_le fun k => (iter_bound k).2.2.2)
      (le_ciSup_of_le hb1 2 (iter_two_1.ge))

/-- The supremum from zero is not a fixed point, and lies strictly above the fixed point `Γ̄`. Here
the grammar is `W12`, with its charge and equal shares. -/
theorem w12_chargedLfp_not_fixedPoint :
    ¬ w12.IsNonnegFixedPoint w12Charge w12Shares (w12.chargedLfp w12Charge w12Shares) ∧
      gammaBar 0 < w12.chargedLfp w12Charge w12Shares 0 ∧
      gammaBar 1 < w12.chargedLfp w12Charge w12Shares 1 := by
  obtain ⟨h0, h1⟩ := w12_chargedLfp
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := h.2 1
    rw [w12_phi_S, h0, h1] at this
    norm_num at this
  · rw [h0]; simp [gammaBar]; norm_num
  · rw [h1]; simp [gammaBar]; norm_num

/-- The output computed at the supremum from zero has row `S` summing to `11/8`: it is not a proper
law. Here the grammar is `W12`, with its charge and equal shares. -/
theorem w12_pricingOutput_chargedLfp_sum :
    ∑ p : w12.Production 1,
      w12.pricingOutput w12Charge w12Shares (w12.chargedLfp w12Charge w12Shares) 1 p = 11 / 8 := by
  obtain ⟨h0, h1⟩ := w12_chargedLfp
  simp [Fin.sum_univ_two, pricingOutput_apply, prodCharge, Skeleton.n, w12Charge, w12Shares, h0,
    h1]
  norm_num

/-! ### The one-step rate -/

/-- The mean matrix of the pricing output at the fixed point `Γ̄`, on `W12` with its charge and
equal shares. -/
noncomputable def MM : Matrix (Fin 2) (Fin 2) ℝ := w12.meanMat w12Charge w12Shares gammaBar

/-- The charge per node of the pricing output at the fixed point `Γ̄`, on `W12` with its charge and
equal shares. -/
noncomputable def dd : Fin 2 → ℝ := w12.chargePerNodeOfOutput w12Charge w12Shares gammaBar

lemma MM_entries : MM 0 0 = 0 ∧ MM 0 1 = 4 / 3 ∧ MM 1 0 = 3 / 8 ∧ MM 1 1 = 0 := by
  simp [MM, meanMat_apply, Fin.sum_univ_two, pricingOutput_apply, prodCharge, Skeleton.n,
    w12Charge, w12Shares, gammaBar]
  norm_num

lemma dd_entries : dd 0 = 0 ∧ dd 1 = 5 / 8 := by
  simp [dd, chargePerNodeOfOutput_apply, Fin.sum_univ_two, pricingOutput_apply, prodCharge,
    Skeleton.n, w12Charge, w12Shares, gammaBar]
  norm_num

lemma MM_nonneg : ∀ i j, 0 ≤ MM i j := by
  obtain ⟨a, b, c, d⟩ := MM_entries
  intro i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d] <;> norm_num

lemma gammaBar_affine : gammaBar = dd + MM *ᵥ gammaBar := by
  obtain ⟨a, b, c, d⟩ := MM_entries
  obtain ⟨e, f⟩ := dd_entries
  funext R; fin_cases R <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d, e, f,
    gammaBar]
  all_goals norm_num

lemma lstepSum_one : lstepSum MM dd 1 = dd := by simp [lstepSum]

lemma lstepSum_two : lstepSum MM dd 2 = ![5 / 6, 5 / 8] := by
  obtain ⟨a, b, c, d⟩ := MM_entries
  obtain ⟨e, f⟩ := dd_entries
  funext R
  fin_cases R <;> simp [lstepSum, Finset.sum_range_succ, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, b, d, e, f]
  all_goals norm_num

lemma gammaBar_pos : ∀ R, 0 < gammaBar R := w12_isFixedPoint_gammaBar.1

lemma gap_one : lstepGap gammaBar (lstepSum MM dd 1) = 0 := by
  obtain ⟨e, f⟩ := dd_entries
  rw [lstepSum_one]
  apply le_antisymm
  · refine le_trans (ciInf_le (Set.finite_range _).bddBelow 0) ?_
    simp [e]
  · refine le_ciInf fun R => ?_
    fin_cases R
    · simp [e]
    · simp [f, gammaBar]; norm_num

lemma gap_two : lstepGap gammaBar (lstepSum MM dd 2) = 1 / 2 := by
  rw [lstepSum_two, lstepGap]
  have : (fun R : Fin 2 => (![5 / 6, 5 / 8] : Fin 2 → ℝ) R / gammaBar R) = fun _ => 1 / 2 := by
    funext R; fin_cases R <;> simp [gammaBar] <;> norm_num
  rw [this]
  exact ciInf_const

lemma MM_sq_gammaBar : ∀ R, ((MM ^ 2) *ᵥ gammaBar) R = (1 / 2) * gammaBar R := by
  obtain ⟨a, b, c, d⟩ := MM_entries
  intro R
  rw [pow_two, ← Matrix.mulVec_mulVec]
  fin_cases R <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b, c, d, gammaBar] <;>
    norm_num

/-- **The one-step rate loses its margin (W12).** At the fixed point `Γ̄`, the relative floor `δ_L`
of the `L`-step sum has `δ₁ = 0` although the spectral radius of the mean matrix satisfies
`ρ² = 1/2`, so `ρ < 1`; the first `L` with `δ_L > 0` is `2`, and there `δ₂ = 1/2 = 1 − ρ²`
(equality). Here the grammar is `W12`, with its charge and equal shares. -/
theorem w12_one_step_rate_lost :
    lstepGap gammaBar (lstepSum MM dd 1) = 0 ∧
      Matrix.realRadius MM ^ 2 = 1 / 2 ∧ 0 < Matrix.realRadius MM ∧ Matrix.realRadius MM < 1 ∧
      lstepGap gammaBar (lstepSum MM dd 2) = 1 / 2 ∧
      0 < lstepGap gammaBar (lstepSum MM dd 2) := by
  have hrad := spectralRadius_pow_eq_one_sub_gap (M := MM) (d := dd) (Γ := gammaBar)
    MM_nonneg gammaBar_pos gammaBar_affine (L := 2) (by norm_num) (c := 1 / 2) MM_sq_gammaBar
  rw [gap_two] at hrad
  have hsq : Matrix.realRadius MM ^ 2 = 1 / 2 := by
    unfold Matrix.realRadius
    rw [← ENNReal.toReal_pow, hrad, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h0 := Matrix.realRadius_nonneg MM
  refine ⟨gap_one, hsq, ?_, ?_, gap_two, by rw [gap_two]; norm_num⟩
  · rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq; norm_num at hsq
  · nlinarith

/-! ### The charged operator is not monotone at the boundary -/

/-- **Not monotone at the boundary (W12).** There are states `x ≤ y` with `x ≥ 0`, `Φ(x)_S = 2` and
`Φ(y)_S = 2/1001`, so `Φ(x) ≰ Φ(y)`. Here `Φ` is the charged operator of `W12` at its charge and
equal shares. -/
theorem w12_not_monotone :
    ∃ x y : Fin 2 → ℝ, (∀ R, 0 ≤ x R) ∧ x ≤ y ∧
      w12.chargedPhiAtShares w12Charge w12Shares x 1 = 2 ∧
      w12.chargedPhiAtShares w12Charge w12Shares y 1 = 2 / 1001 ∧
      ¬ w12.chargedPhiAtShares w12Charge w12Shares x ≤
          w12.chargedPhiAtShares w12Charge w12Shares y := by
  refine ⟨0, ![1 / 1000, 0], fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · intro R; fin_cases R <;> simp
  · rw [w12_phi_S]; simp
  · rw [w12_phi_S]; simp; norm_num
  · intro h
    have := h 1
    rw [w12_phi_S, w12_phi_S] at this
    simp at this
    norm_num at this

/-! ### The witnesses of the library, restated -/

open DiversityDivergence FreeExitWitness NonnegFunWitness in
/-- **Rise from zero on `S → ⟨S⟩ | a`** (charges `0, 1`, shares `(2 − u, u)`): the first update from
`0` is `2/u`, above the fixed point `1`, and the supremum of the states from `0` is `2/u`, so it
is not the fixed point. -/
theorem stayExit_overshoot :
    ∀ m : stayExitGraph.ProdFun, stayExitGraph.IsShareVector m →
      stayExitGraph.chargedPhiAtShares stayFreeFun m 0 0 = 2 / m 0 1 ∧
      1 < stayExitGraph.chargedIter stayFreeFun m (fun _ => Finset.univ) 0 1 0 ∧
      stayExitGraph.chargedLfp stayFreeFun m 0 = 2 / m 0 1 ∧
      1 < stayExitGraph.chargedLfp stayFreeFun m 0 := fun m hm =>
  ⟨chargedPhiAtShares_stayFree_zero m, one_lt_chargedIter_stayFree hm,
    (chargedLfp_stayFree_eq hm).1, (chargedLfp_stayFree_eq hm).2⟩

open DiversityDivergence FreeExitWitness NonnegFunWitness in
/-- **The size bound by `Γ̄/γ_min` fails (`γ_min = 0`).** On `S → ⟨S⟩ | a`, charges `(0, 1)`, at
every share vector `(2 − u, u)` the expected size from `S` is `2/u` while `Γ̄ = 1`; no constant
multiple of `Γ̄` bounds it. -/
theorem stayExit_size_unbounded :
    (∀ (m : stayExitGraph.ProdFun) (hm : stayExitGraph.IsShareVector m),
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ENNReal) ∂stayExitGraph.derivationMeasure
        (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1)
        (isProperLaw_pricingOutput_stayFree hm) 0).toReal = 2 / m 0 1) ∧
    ¬ ∃ C : ℝ, ∀ (m : stayExitGraph.ProdFun) (hm : stayExitGraph.IsShareVector m),
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ENNReal) ∂stayExitGraph.derivationMeasure
        (stayExitGraph.pricingOutput stayFreeFun m fun _ => 1)
        (isProperLaw_pricingOutput_stayFree hm) 0).toReal ≤ C * 1 :=
  ⟨fun _ hm => toReal_lintegral_nodeCount_stayFree hm, not_exists_lintegral_nodeCount_le_stayFree⟩

open UnnormalizedSharePricingWitness in
/-- **Without productivity the fixed point is not unique, and the stopping rule from `0` halts at
once.** On `R → ⟨R⟩`, which is not productive, charge `0`, share vector `1`: every positive
constant is a fixed point, `0` is one too, and the stopping rule from `0` halts under every fair
schedule. -/
theorem selfLoop_fixed_points_and_halting :
    ¬ selfLoop.Productive ∧ selfLoop.IsShareVector (fun _ _ => 1) ∧
      (∀ a : ℝ, 0 < a →
        selfLoop.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 1) (fun _ => a)) ∧
      selfLoop.IsNonnegFixedPoint (fun _ _ => 0) (fun _ _ => 1) 0 ∧
      ∀ U : ℕ → Finset Unit, Skeleton.IsFair U → ∀ ε : ℝ, 0 < ε →
        selfLoop.Halts (fun _ _ => 0) (fun _ _ => 1) U 0 ε :=
  ⟨selfLoop_not_productive, NonnegFunWitness.selfLoop_isShareVector_one,
    fun _ ha => NonnegFunWitness.selfLoop_isNonnegFixedPoint_zero_of_pos ha,
    NonnegFunWitness.selfLoop_isNonnegFixedPoint_zero_zero,
    fun U hU _ hε => NonnegFunWitness.selfLoop_halts_zero U hU hε⟩

/-- **Without terminal positivity the output can fail to be strictly positive.** On
`S → a | b`, charges `(0, 1)`, at shares with `m_b > 0` the constant `2/m_b` is a strictly
positive fixed point, and the output there gives `a` probability `0`. -/
theorem twoTerminal_output_not_positive (m : twoTerminalGraph.ProdFun) (h1 : 0 < m 0 1) :
    0 < 2 / m 0 1 ∧
      twoTerminalGraph.IsNonnegFixedPoint (fun _ p => if p = 0 then 0 else 1) m
        (fun _ => 2 / m 0 1) ∧
      twoTerminalGraph.pricingOutput (fun _ p => if p = 0 then 0 else 1) m (fun _ => 2 / m 0 1)
        0 0 = 0 ∧
      ¬ twoTerminalGraph.IsPositiveLaw (twoTerminalGraph.pricingOutput
        (fun _ p => if p = 0 then 0 else 1) m (fun _ => 2 / m 0 1)) :=
  ⟨NonnegFunWitness.twoTerminal_pos_isNonnegFixedPoint_exitFree h1 |>.1,
    NonnegFunWitness.twoTerminal_isNonnegFixedPoint_exitFree h1,
    NonnegFunWitness.twoTerminal_pricingOutput_exitFree_zero m,
    NonnegFunWitness.twoTerminal_not_isPositiveLaw_exitFree m⟩

/-- On `W12` at its charge and equal shares, the relative floor `δ_2` of the two-step sum at the
fixed point `Γ̄` is `1 − ρ(M)²`, with `M` the mean matrix of the pricing output there and `ρ` its
spectral radius; it is the first positive floor (`w12_one_step_rate_lost`). -/
theorem w12_gap_two_eq_one_sub_sq :
    ZeroCharge.lstepGap gammaBar (ZeroCharge.lstepSum MM dd 2) = 1 - Matrix.realRadius MM ^ 2 := by
  rw [w12_one_step_rate_lost.2.1, w12_one_step_rate_lost.2.2.2.2.1]; norm_num

/-- `Φ(x)_S = 2` at every state with `x_R = 0`. Here `Φ` is the charged operator of `W12` at its
charge and equal shares. -/
theorem w12_phi_S_of_zero {x : Fin 2 → ℝ} (hx : x 0 = 0) :
    w12.chargedPhiAtShares w12Charge w12Shares x 1 = 2 := by
  rw [w12_phi_S, hx]; simp

/-- `Φ(x)_S = 2/1001` at every state with `x_R = 1/1000`. Here `Φ` is the charged operator of `W12`
at its charge and equal shares. -/
theorem w12_phi_S_of_thousandth {x : Fin 2 → ℝ} (hx : x 0 = 1 / 1000) :
    w12.chargedPhiAtShares w12Charge w12Shares x 1 = 2 / 1001 := by
  rw [w12_phi_S, hx]; norm_num

/-- **The two named states.** There are states `x ≤ y`, both nonnegative, with `x_R = 0`,
`y_R = 1/1000` and `Φ(x) ≰ Φ(y)`. Here `Φ` is the charged operator of `W12` at its charge and equal
shares. -/
theorem w12_not_monotone_named :
    ∃ x y : Fin 2 → ℝ, (∀ R, 0 ≤ x R) ∧ x ≤ y ∧ x 0 = 0 ∧ y 0 = 1 / 1000 ∧
      ¬ w12.chargedPhiAtShares w12Charge w12Shares x ≤
          w12.chargedPhiAtShares w12Charge w12Shares y := by
  refine ⟨0, ![1 / 1000, 0], fun _ => le_rfl, ?_, rfl, rfl, fun h => ?_⟩
  · intro R; fin_cases R <;> simp
  · have := h 1
    rw [w12_phi_S_of_zero rfl, w12_phi_S_of_thousandth (x := ![1 / 1000, 0]) rfl] at this
    norm_num at this

end ZeroChargeWitnesses

end PricedGrammars
