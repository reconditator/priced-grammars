/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.TangentChainKilledChain
public import PricedGrammars.Witness.TangentChainWallWitness
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Pricing.LawFamilyShares
import PricedGrammars.Solver.SolverJacobianPricingOutput

/-!
# The block-triangular Jacobian of the tangent-chain witness

For the witness `S → ⟨A⟩⟨B⟩`, `A → ⟨A⟩ | ε`, `B → ⟨B⟩⟨B⟩ | ε` at the unit charge and the shares
`wShares t`, the solver Jacobian is upper triangular on `(S, A, B)` with diagonal
`(0, J_AA, J_BB)`.

## Main results

* `TangentChainWitness.wJ_BB` — `J(B,B) = (3 - s)(1 + s) / (4(1 + s + 2t²))`, `s = √(1 + 8t²)`.
* `TangentChainWitness.wRadius_eq_max` — `ρ(J) = max(J_AA, J_BB)`.
* `TangentChainWitness.tendsto_wJ_BB` — `J_BB → 1/2` as `t → 0⁺`.
* `TangentChainWitness.tendsto_wRadius_blocks` — `ρ(J) → 1` through the equality `ρ = max`.
* `TangentChainWitness.vRadius_eq`, `TangentChainWitness.tendsto_vRadius` — without rule `A`
  (`S → ⟨B⟩`), `ρ(J) = J_BB`, and it tends to `1/2`.
* `TangentChainWitness.rootLeak_A_eq`, `TangentChainWitness.tendsto_rootLeak_A` — the root leak at
  `A` is `t(1 − t)/(1 + t) + t` and tends to `0` as the exit share tends to `0`.
* `TangentChainWitness.tendsto_chart_A_empty`, `TangentChainWitness.tendsto_chart_A_rec`,
  `TangentChainWitness.tendsto_ownFraction_A`, `TangentChainWitness.tendsto_descentFraction_A` —
  the class `{A}` is without exit mass or leak in the limit: `P(A → ε) → 0`, `P(A → ⟨A⟩) → 1`, the
  own-charge fraction of `A → ⟨A⟩` tends to `0` and its descent fraction into `A` to `1`.

## Modeling decisions

The parametrisation is that of `TangentChainWitness`: exit share `t²`. The contrast grammar
`vSk` has the rules `S = 0`, `B = 1` with the same shares on `B`. The leak is the library's
`Skeleton.rootLeak` at the unit charge; the fractions of the class `{A}` are written in the objects
the criterion of the solver Jacobian uses: the output `Skeleton.chart`,
`γ R p / prodChargeFun γ Γ̄ R p` and `mult R p S * Γ̄ S / prodChargeFun γ Γ̄ R p`.

## Scope

The witness only; `0 < t < 1`, and for the class `{A}` the limit `t ↓ 0`.

## Tags

witness, tangent chain, Jacobian, block triangular matrix
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace TangentChainWitness

open Skeleton

theorem wJ_zero_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 0 0 = 0 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_one (fun p : Fin 1 => wSk.chart wSk.unitCharge (wShares t) 0 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 0 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 0 p) * (wSk.mult 0 p 0 : ℝ))).trans ?_
  simp

theorem wJ_one_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 1 0 = 0 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 1 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 1 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 1 p) * (wSk.mult 1 p 0 : ℝ))).trans ?_
  simp

theorem wJ_one_two {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 1 2 = 0 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 1 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 1 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 1 p) * (wSk.mult 1 p 2 : ℝ))).trans ?_
  simp

theorem wJ_two_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 2 0 = 0 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 2 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 2 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 2 p) * (wSk.mult 2 p 0 : ℝ))).trans ?_
  simp

theorem wJ_two_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 2 1 = 0 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 2 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 2 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 2 p) * (wSk.mult 2 p 1 : ℝ))).trans ?_
  simp

/-- The `B`-`B` entry of the solver Jacobian is `(3 - s)(1 + s) / (4(1 + s + 2t²))`. Here the
grammar is the witness at the unit charge and the shares `wShares t`, with `0 < t < 1` and
`s = √(1 + 8t²)`. -/
theorem wJ_BB {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 2 2 =
      (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) := by
  obtain ⟨hm, hsolve, hchart⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  have hs := sq_sq t
  have h1 := one_lt_sq ht
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 2 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 2 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 2 p) * (wSk.mult 2 p 2 : ℝ))).trans ?_
  rw [hchart, hsolve]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  have h2 : 0 < 1 + sq t + 2 * t ^ 2 := by positivity
  simp [wLaw, wGamma, Skeleton.unitCharge]
  field_simp
  ring

/-- **The radius is the larger diagonal entry**: `ρ(J) = max(J_AA, J_BB)`, at the unit charge and
the shares `wShares t`, `0 < t < 1`. -/
theorem wRadius_eq_max {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (wSk.solverJacobian wSk.unitCharge (wShares t)).realRadius =
      max ((1 - t) / (1 + t)) ((3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2))) := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hJ := wJ_nonneg ht ht1
  have hAA := wJ_AA ht ht1
  have hBB := wJ_BB ht ht1
  set J := wSk.solverJacobian wSk.unitCharge (wShares t) with hJdef
  have h1 := one_lt_sq ht
  have h3 := sq_lt_three ht1 ht
  have hpa : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
  have hpb : 0 < (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  apply le_antisymm
  · set c := max ((1 - t) / (1 + t)) ((3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)))
      with hc
    have hca : (1 - t) / (1 + t) ≤ c := le_max_left _ _
    have hcb : (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) ≤ c := le_max_right _ _
    have hc0 : 0 < c := lt_of_lt_of_le hpa hca
    refine Matrix.realRadius_le_of_mulVec_le hJ (v := ![(J 0 1 + J 0 2) / c + 1, 1, 1])
      (fun i => ?_) hc0.le fun i => ?_
    · fin_cases i
      · change 0 < (J 0 1 + J 0 2) / c + 1
        have := hJ 0 1; have := hJ 0 2; positivity
      · simp
      · simp
    · have h00 : J 0 0 = 0 := wJ_zero_zero ht ht1
      have h10 : J 1 0 = 0 := wJ_one_zero ht ht1
      have h12 : J 1 2 = 0 := wJ_one_two ht ht1
      have h20 : J 2 0 = 0 := wJ_two_zero ht ht1
      have h21 : J 2 1 = 0 := wJ_two_one ht ht1
      rw [Matrix.mulVec_apply_eq_sum]
      simp only [Fin.sum_univ_three]
      have hk : c * ((J 0 1 + J 0 2) / c + 1) = J 0 1 + J 0 2 + c := by field_simp
      fin_cases i
      · simp [h00]
        linarith [hk]
      · simp [h10, h12]
        linarith
      · simp [h20, h21]
        linarith
  · have hdiag : ∀ R : Fin 3, J R R ≤ J.realRadius := fun R =>
      le_trans (Matrix.le_componentRadius_of_le_sum_comp hJ (Finset.singleton_nonempty R)
        (u := fun _ => 1) (fun _ _ => one_pos) (hJ R R) (fun S hS => by
          rw [Finset.mem_singleton] at hS; subst hS; simp))
        (Matrix.componentRadius_le_realRadius hJ {R})
    refine max_le ?_ ?_
    · rw [← hAA]; exact hdiag 1
    · rw [← hBB]; exact hdiag 2

theorem tendsto_wJ_BB_formula :
    Tendsto (fun t : ℝ => (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  convert tendsto_right_of_continuous (f := fun t : ℝ =>
      (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)))
    (by
      have := continuous_sq
      refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
      have := Real.sqrt_nonneg (1 + 8 * t ^ 2)
      change 4 * (1 + √(1 + 8 * t ^ 2) + 2 * t ^ 2) ≠ 0
      positivity) using 2
  norm_num [sq_zero]

/-- **`J_BB → 1/2`** along the exit shares `t² → 0` of the witness, with `J` the solver Jacobian at
the unit charge and `wShares t`. -/
theorem tendsto_wJ_BB :
    Tendsto (fun t : ℝ => wSk.solverJacobian wSk.unitCharge (wShares t) 2 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_wJ_BB_formula.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [wJ_BB ht.1 ht.2]

/-- `J_AA → 1`, `J_BB → 1/2` and `ρ(J) → 1`, with `J` the solver Jacobian, whose radius is
`max(J_AA, J_BB)` for `0 < t < 1` (`wRadius_eq_max`). Here the grammar is the witness at the unit
charge and the shares `wShares t`, and the limit is `t → 0⁺`. -/
theorem tendsto_wRadius_blocks :
    Tendsto (fun t => wSk.solverJacobian wSk.unitCharge (wShares t) 1 1) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => wSk.solverJacobian wSk.unitCharge (wShares t) 2 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun t => (wSk.solverJacobian wSk.unitCharge (wShares t)).realRadius)
      (𝓝[>] 0) (𝓝 1) := by
  have hAA : Tendsto (fun t : ℝ => (1 - t) / (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))) (by norm_num)
    simp only [id, sub_zero, add_zero, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht
  refine ⟨hAA.congr' ?_, tendsto_wJ_BB, ?_⟩
  · filter_upwards [hev] with t ht using (wJ_AA ht.1 ht.2).symm
  · have h := hAA.max tendsto_wJ_BB_formula
    rw [show max (1 : ℝ) (1 / 2) = 1 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [hev] with t ht using (wRadius_eq_max ht.1 ht.2).symm

/-! ### The contrast: without rule `A` -/

/-- Number of productions of the rules `S = 0`, `B = 1` of the contrast grammar. -/
def vProd : Fin 2 → ℕ := ![1, 2]

/-- **The contrast grammar**, the witness without rule `A`: `S → ⟨B⟩`, `B → ⟨B⟩⟨B⟩ | ε`, on the
rules `S = 0`, `B = 1`. -/
@[reducible] def vSk : Skeleton (Fin 2) where
  Production R := Fin (vProd R)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by fin_cases R <;> simp [vProd]⟩⟩
  mult R p T := if R = 0 then (if T = 1 then 1 else 0)
    else (if T = 1 ∧ (p : ℕ) = 0 then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

theorem vSk_productive : vSk.Productive := by
  have hB : vSk.IsProductive 1 :=
    IsProductive.step (⟨1, by simp [vProd]⟩ : Fin (vProd 1)) fun T hT => by
      simp at hT
  have hS : vSk.IsProductive 0 :=
    IsProductive.step (⟨0, by simp [vProd]⟩ : Fin (vProd 0)) fun T hT => by
      fin_cases T
      · simp at hT
      · exact hB
  intro R; fin_cases R
  exacts [hS, hB]

/-- **The solved charges of the contrast grammar** at the exit share `t²` and the unit charge
(`vPrices`, for `0 < t < 1`): `Γ̄(B) = (1 + s)/(4t²)`, `Γ̄(S) = 1 + Γ̄(B)`, with `s = √(1 + 8t²)`;
at `t = 0` the quotient is `0`. -/
noncomputable def vGamma (t : ℝ) : Fin 2 → ℝ :=
  ![1 + (1 + sq t) / (4 * t ^ 2), (1 + sq t) / (4 * t ^ 2)]

/-- **The shares of the contrast grammar**: `1` at `S`, and `(2(1 - t²), 2t²)` at `B` on (recursive
production, empty production), as in `wShares`. -/
noncomputable def vShares (t : ℝ) : vSk.ProdFun := fun R p =>
  if R = 0 then 1 else if (p : ℕ) = 0 then 2 * (1 - t ^ 2) else 2 * t ^ 2

/-- **The pricing output of the contrast grammar** at the unit charge and `vShares t` (`vPrices`,
for `0 < t < 1`): `S → ⟨B⟩` has probability `1`, `B → ⟨B⟩⟨B⟩` has `(3 − s)/4` and `B → ε` has
`(1 + s)/4`, with `s = √(1 + 8t²)`. -/
noncomputable def vLaw (t : ℝ) : vSk.ProdFun := fun R p =>
  if R = 0 then 1 else (if (p : ℕ) = 0 then (3 - sq t) / 4 else (1 + sq t) / 4)

theorem vGamma_pos {t : ℝ} (ht : 0 < t) (R : Fin 2) : 0 < vGamma t R := by
  have := one_lt_sq ht
  have hs0 : 0 < sq t := by linarith
  fin_cases R
  · change 0 < 1 + (1 + sq t) / (4 * t ^ 2)
    positivity
  · change 0 < (1 + sq t) / (4 * t ^ 2)
    positivity

theorem vLaw_proper {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    vSk.IsProperLaw (vLaw t) ∧ vSk.IsPositiveLaw (vLaw t) := by
  have h1 := one_lt_sq ht
  have h3 := sq_lt_three ht1 ht
  refine ⟨⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_⟩
  · fin_cases R <;> fin_cases p <;> simp [vLaw] <;> linarith
  · fin_cases R
    · exact (Fin.sum_univ_one (fun p : Fin 1 => vLaw t 0 p)).trans (by simp [vLaw])
    · refine (Fin.sum_univ_two (fun p : Fin 2 => vLaw t 1 p)).trans ?_
      simp [vLaw]; ring
  · fin_cases R <;> fin_cases p <;> simp [vLaw] <;> linarith

theorem vn_zero : vSk.n 0 = 1 := Fintype.card_fin 1
theorem vn_one : vSk.n 1 = 2 := Fintype.card_fin 2

theorem vFamily {t : ℝ} (ht : 0 < t) :
    (fun R p => (vSk.n R : ℝ) * vLaw t R p * vSk.prodChargeFun vSk.unitCharge (vGamma t) R p /
      vGamma t R) = vShares t := by
  have hs := sq_sq t
  have h1 := one_lt_sq ht
  have ht0 : t ≠ 0 := ht.ne'
  have hd : 4 * t ^ 2 + (1 + sq t) ≠ 0 := by positivity
  funext R p
  fin_cases R <;> fin_cases p <;>
  · simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
    simp [vn_zero, vn_one, vLaw, vShares, vGamma, Skeleton.unitCharge]
    field_simp
    first | done | simpa using hd | ring1 | linear_combination (-2) * hs

/-- **The contrast grammar at one exit share `t²`**, `0 < t < 1`: `vShares t` is a share vector, its
solved charge at the unit charge is `vGamma t`, and its pricing output is `vLaw t`. -/
theorem vPrices {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    vSk.IsShareVector (vShares t) ∧ vSk.chargedLfp vSk.unitCharge (vShares t) = vGamma t ∧
    vSk.chart vSk.unitCharge (vShares t) = vLaw t := by
  obtain ⟨hQ, hQpos⟩ := vLaw_proper ht ht1
  obtain ⟨hU, -, hsolve, -, hchart⟩ := lawFamily_prices vSk vSk.unitCharge
    (fun _ _ => one_pos) _ hQ hQpos (vGamma t) (vGamma_pos ht)
  rw [vFamily ht] at hU hsolve hchart
  refine ⟨⟨hU, fun R => ?_⟩, hsolve, hchart⟩
  fin_cases R
  · exact (Fin.sum_univ_one (fun p : Fin 1 => vShares t 0 p)).trans (by simp [vShares, vn_zero])
  · refine (Fin.sum_univ_two (fun p : Fin 2 => vShares t 1 p)).trans ?_
    simp [vShares, vn_one]; ring

theorem vJ_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (R S : Fin 2) :
    0 ≤ vSk.solverJacobian vSk.unitCharge (vShares t) R S := by
  obtain ⟨hm, -, -⟩ := vPrices ht ht1
  have hγ : vSk.IsPositiveCharge vSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart vSk vSk_productive _ _ hγ hm]
  refine Finset.sum_nonneg fun p _ => ?_
  have h1 := Skeleton.chart_pos_of_isShareVector vSk_productive hγ hm R p
  have h2 := chargedLfp_pos_of_isShareVector vSk_productive hγ hm R
  have h3 := prodChargeFun_chargedLfp_pos vSk_productive hγ hm R p
  positivity

theorem vJ_one_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    vSk.solverJacobian vSk.unitCharge (vShares t) 1 0 = 0 := by
  obtain ⟨hm, -, -⟩ := vPrices ht ht1
  have hγ : vSk.IsPositiveCharge vSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart vSk vSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => vSk.chart vSk.unitCharge (vShares t) 1 p *
    (vSk.chargedLfp vSk.unitCharge (vShares t) 1 / vSk.prodChargeFun vSk.unitCharge
      (vSk.chargedLfp vSk.unitCharge (vShares t)) 1 p) * (vSk.mult 1 p 0 : ℝ))).trans ?_
  simp

theorem vJ_zero_zero {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    vSk.solverJacobian vSk.unitCharge (vShares t) 0 0 = 0 := by
  obtain ⟨hm, -, -⟩ := vPrices ht ht1
  have hγ : vSk.IsPositiveCharge vSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart vSk vSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_one (fun p : Fin 1 => vSk.chart vSk.unitCharge (vShares t) 0 p *
    (vSk.chargedLfp vSk.unitCharge (vShares t) 0 / vSk.prodChargeFun vSk.unitCharge
      (vSk.chargedLfp vSk.unitCharge (vShares t)) 0 p) * (vSk.mult 0 p 0 : ℝ))).trans ?_
  simp

/-- Without rule `A` the `B`-`B` entry of the solver Jacobian is
`(3 - s)(1 + s) / (4(1 + s + 2t²))`. Here the grammar is the contrast grammar at the unit charge and
the shares `vShares t`, with `0 < t < 1` and `s = √(1 + 8t²)`. -/
theorem vJ_BB {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    vSk.solverJacobian vSk.unitCharge (vShares t) 1 1 =
      (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) := by
  obtain ⟨hm, hsolve, hchart⟩ := vPrices ht ht1
  have hγ : vSk.IsPositiveCharge vSk.unitCharge := fun _ _ => one_pos
  have hs := sq_sq t
  have h1 := one_lt_sq ht
  rw [solverJacobian_apply_chart vSk vSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => vSk.chart vSk.unitCharge (vShares t) 1 p *
    (vSk.chargedLfp vSk.unitCharge (vShares t) 1 / vSk.prodChargeFun vSk.unitCharge
      (vSk.chargedLfp vSk.unitCharge (vShares t)) 1 p) * (vSk.mult 1 p 1 : ℝ))).trans ?_
  rw [hchart, hsolve]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  have h2 : 0 < 1 + sq t + 2 * t ^ 2 := by positivity
  simp [vLaw, vGamma, Skeleton.unitCharge]
  field_simp
  ring

/-- **Without rule `A`, the radius is `J_BB`**: `ρ(J) = (3 - s)(1 + s) / (4(1 + s + 2t²))` (its
limit is `tendsto_vRadius`). Here `J` is the solver Jacobian of the contrast grammar at the unit
charge and the shares `vShares t`, with `0 < t < 1` and `s = √(1 + 8t²)`. -/
theorem vRadius_eq {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (vSk.solverJacobian vSk.unitCharge (vShares t)).realRadius =
      (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) := by
  have hJ := vJ_nonneg ht ht1
  have hBB := vJ_BB ht ht1
  have h00 : vSk.solverJacobian vSk.unitCharge (vShares t) 0 0 = 0 := vJ_zero_zero ht ht1
  have h10 : vSk.solverJacobian vSk.unitCharge (vShares t) 1 0 = 0 := vJ_one_zero ht ht1
  set J := vSk.solverJacobian vSk.unitCharge (vShares t) with hJdef
  have h1 := one_lt_sq ht
  have h3 := sq_lt_three ht1 ht
  have hpb : 0 < (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  set c := (3 - sq t) * (1 + sq t) / (4 * (1 + sq t + 2 * t ^ 2)) with hc
  apply le_antisymm
  · refine Matrix.realRadius_le_of_mulVec_le hJ (v := ![J 0 1 / c + 1, 1])
      (fun i => ?_) hpb.le fun i => ?_
    · fin_cases i
      · change 0 < J 0 1 / c + 1
        have := hJ 0 1; positivity
      · simp
    · rw [Matrix.mulVec_apply_eq_sum]
      simp only [Fin.sum_univ_two]
      have hk : c * (J 0 1 / c + 1) = J 0 1 + c := by field_simp
      fin_cases i
      · simp [h00]
        linarith [hk]
      · simp [h10, hBB]
  · rw [← hBB]
    exact le_trans (Matrix.le_componentRadius_of_le_sum_comp hJ (Finset.singleton_nonempty 1)
        (u := fun _ => 1) (fun _ _ => one_pos) (hJ 1 1) (fun S hS => by
          rw [Finset.mem_singleton] at hS; subst hS; simp))
      (Matrix.componentRadius_le_realRadius hJ {1})

/-- Without rule `A`, `ρ(J) → 1/2` as `t → 0⁺`, with `J` the solver Jacobian of the contrast grammar
at the unit charge and `vShares t`. -/
theorem tendsto_vRadius :
    Tendsto (fun t : ℝ => (vSk.solverJacobian vSk.unitCharge (vShares t)).realRadius)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_wJ_BB_formula.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [vRadius_eq ht.1 ht.2]

/-- **The root leak at `A` in closed form**: for `0 < t < 1` the leak of the witness at `A`, at the
unit charge and the shares `wShares t`, is `t(1 − t)/(1 + t) + t`. -/
theorem rootLeak_A_eq {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.rootLeak wSk.unitCharge (wShares t) 1 = t * (1 - t) / (1 + t) + t := by
  obtain ⟨-, hsolve, hchart⟩ := wPrices ht ht1
  unfold Skeleton.rootLeak
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 1 p *
    wSk.unitCharge 1 p / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 1 p)).trans ?_
  rw [hchart, hsolve]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  simp [wLaw, wGamma, Skeleton.unitCharge]
  field_simp
  ring

/-- **The class `{A}` has no leak in the limit**: the root leak of the witness at `A` tends to `0`
as the exit share `t² ↓ 0`, at the unit charge and the shares `wShares t`. -/
theorem tendsto_rootLeak_A :
    Tendsto (fun t => wSk.rootLeak wSk.unitCharge (wShares t) 1) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht
  have hlim : Tendsto (fun t : ℝ => t * (1 - t) / (1 + t) + t) (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_id (x := 𝓝 (0 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))) (by norm_num)).add
      (tendsto_id (x := 𝓝 (0 : ℝ)))
    simp only [id, sub_zero, add_zero, zero_mul, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [hev] with t ht using (rootLeak_A_eq ht.1 ht.2).symm

private lemma hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht

private lemma tendsto_t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- `P(A → ε) → 0`, with `P` the pricing output. Here the grammar is the witness at the unit charge
and the shares `wShares t`, and the limit is `t → 0⁺`. -/
theorem tendsto_chart_A_empty :
    Tendsto (fun t => wSk.chart wSk.unitCharge (wShares t) 1 ⟨1, by simp [nProd]⟩)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_t.congr' ?_
  filter_upwards [hev] with t ht
  rw [(wPrices ht.1 ht.2).2.2]
  simp [wLaw]

/-- `P(A → ⟨A⟩) → 1`, with `P` the pricing output; for `0 < t < 1` this probability is `1 − t`
(`wPrices`). Here the grammar is the witness at the unit charge and the shares `wShares t`, and the
limit is `t → 0⁺`. -/
theorem tendsto_chart_A_rec :
    Tendsto (fun t => wSk.chart wSk.unitCharge (wShares t) 1 ⟨0, by simp [nProd]⟩)
      (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_t
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with t ht
  rw [(wPrices ht.1 ht.2).2.2]
  simp [wLaw]

/-- The own-charge fraction of `A → ⟨A⟩` tends to `0`. Here the grammar is the witness at the unit
charge and the shares `wShares t`, and the limit is `t → 0⁺`. -/
theorem tendsto_ownFraction_A :
    Tendsto (fun t => wSk.unitCharge 1 ⟨0, by simp [nProd]⟩ /
      wSk.prodChargeFun wSk.unitCharge (wSk.chargedLfp wSk.unitCharge (wShares t)) 1
        ⟨0, by simp [nProd]⟩) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => t / (1 + t)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t / (1 + t)) (𝓝[>] 0) (𝓝 (0 / (1 + 0))) :=
      Tendsto.div tendsto_t (tendsto_const_nhds.add tendsto_t) (by norm_num)
    simpa using h
  refine hl.congr' ?_
  filter_upwards [hev] with t ht
  rw [(wPrices ht.1 ht.2).2.1]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  simp [wGamma, Skeleton.unitCharge]
  have := ht.1.ne'
  field_simp
  ring

/-- The descent fraction of `A → ⟨A⟩` into `A` tends to `1`. Here the grammar is the witness at the
unit charge and the shares `wShares t`, and the limit is `t → 0⁺`. -/
theorem tendsto_descentFraction_A :
    Tendsto (fun t => (wSk.mult 1 ⟨0, by simp [nProd]⟩ 1 : ℝ) *
      wSk.chargedLfp wSk.unitCharge (wShares t) 1 /
      wSk.prodChargeFun wSk.unitCharge (wSk.chargedLfp wSk.unitCharge (wShares t)) 1
        ⟨0, by simp [nProd]⟩) (𝓝[>] 0) (𝓝 1) := by
  have hl : Tendsto (fun t : ℝ => 1 / (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 / (1 + t)) (𝓝[>] 0) (𝓝 (1 / (1 + 0))) :=
      Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add tendsto_t) (by norm_num)
    simpa using h
  refine hl.congr' ?_
  filter_upwards [hev] with t ht
  rw [(wPrices ht.1 ht.2).2.1]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  simp [wGamma, Skeleton.unitCharge]
  have := ht.1.ne'
  field_simp
  ring

end TangentChainWitness

end PricedGrammars
