/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ChargeSelfCompensation
import PricedGrammars.Pricing.LawFamilyShares
import PricedGrammars.Solver.SolverJacobianPricingOutput
import PricedGrammars.Solver.TangentChainKilledChain

/-!
# The tangent-chain witness: the radius tends to one while the solved charge diverges

The witness `S → ⟨A⟩⟨B⟩`, `A → ⟨A⟩ | ε`, `B → ⟨B⟩⟨B⟩ | ε` at the unit charge and the shares
`(1; 2(1-t²), 2t²; 2(1-t²), 2t²)`.

## Main results

* `TangentChainWitness.wall_witness` — as `t → 0⁺` the radius of the solver Jacobian tends to `1`,
  while the solved charge diverges along the single direction `(½, 0, ½)` and the divergent block
  `{S, B}` keeps exit mass `P(B → ε) → ½`.

## Modeling decisions

The witness is indexed by `t` with exit share `e = t²`, so that `Γ̄(A) = 1/t`; `Γ̄(B)` involves
`√(1 + 8t²)`. It is built from the pricing output through `Skeleton.lawFamily_prices`.

## Scope

The witness only; `0 < t < 1`.

## Tags

witness, tangent chain, spectral radius, solved charge
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace TangentChainWitness

open Skeleton Filter Topology

/-- Number of productions of the three rules `S = 0`, `A = 1`, `B = 2`. -/
def nProd : Fin 3 → ℕ := ![1, 2, 2]

/-- **The witness skeleton** `S → ⟨A⟩⟨B⟩`, `A → ⟨A⟩ | ε`, `B → ⟨B⟩⟨B⟩ | ε` on the
rules
`0 = S`, `1 = A`, `2 = B`; production `0` is the first listed, production `1` the empty one. -/
@[reducible] def wSk : Skeleton (Fin 3) where
  Production R := Fin (nProd R)
  eFin _ := inferInstance
  nonempty R := ⟨⟨0, by fin_cases R <;> simp [nProd]⟩⟩
  mult R p T := if R = 0 then (if T = 0 then 0 else 1)
    else if R = 1 then (if T = 1 ∧ (p : ℕ) = 0 then 1 else 0)
    else (if T = 2 ∧ (p : ℕ) = 0 then 2 else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

theorem wSk_productive : wSk.Productive := by
  have hA : wSk.IsProductive 1 :=
    IsProductive.step (⟨1, by simp [nProd]⟩ : Fin (nProd 1)) fun T hT => by
      simp at hT
  have hB : wSk.IsProductive 2 :=
    IsProductive.step (⟨1, by simp [nProd]⟩ : Fin (nProd 2)) fun T hT => by
      simp at hT
  have hS : wSk.IsProductive 0 :=
    IsProductive.step (⟨0, by simp [nProd]⟩ : Fin (nProd 0)) fun T hT => by
      fin_cases T
      · simp at hT
      · exact hA
      · exact hB
  intro R; fin_cases R
  exacts [hS, hA, hB]

/-- `s(t) = √(1 + 8t²)`. -/
noncomputable def sq (t : ℝ) : ℝ := √(1 + 8 * t ^ 2)

theorem sq_sq (t : ℝ) : sq t ^ 2 = 1 + 8 * t ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_lt_sq {t : ℝ} (ht : 0 < t) : 1 < sq t := by
  have h := sq_sq t
  have h0 : 0 ≤ sq t := Real.sqrt_nonneg _
  nlinarith [sq_nonneg t, mul_pos ht ht]

theorem sq_lt_three {t : ℝ} (ht1 : t < 1) (ht : 0 < t) : sq t < 3 := by
  have h := sq_sq t
  have h0 : 0 ≤ sq t := Real.sqrt_nonneg _
  nlinarith [mul_pos ht ht]

/-- **The solved charges** at the exit share `t²`: `Γ̄(A) = 1/t`, `Γ̄(B) = (1 + s)/(4t²)`,
`Γ̄(S) = 1 + Γ̄(A) + Γ̄(B)`. These are the witness's at the unit charge and `wShares t` for
`0 < t < 1` (`wPrices`), with `s = √(1 + 8t²)`; at `t = 0` the quotients are `0`. -/
noncomputable def wGamma (t : ℝ) : Fin 3 → ℝ :=
  ![1 + 1 / t + (1 + sq t) / (4 * t ^ 2), 1 / t, (1 + sq t) / (4 * t ^ 2)]

/-- **The share vector of the witness**: `S` has its one production, `A` and `B` have
`(2(1 - t²), 2t²)` on (recursive production, empty production). -/
noncomputable def wShares (t : ℝ) : wSk.ProdFun := fun R p =>
  if R = 0 then 1 else if (p : ℕ) = 0 then 2 * (1 - t ^ 2) else 2 * t ^ 2

/-- **The pricing output of the witness** at the unit charge and `wShares t`: `A → ⟨A⟩` has
probability `1 - t`, `B → ε` has probability `(1 + s)/4`, with `s = √(1 + 8t²)`; the identity is
proved for `0 < t < 1` (`wPrices`). -/
noncomputable def wLaw (t : ℝ) : wSk.ProdFun := fun R p =>
  if R = 0 then 1 else if R = 1 then (if (p : ℕ) = 0 then 1 - t else t)
    else (if (p : ℕ) = 0 then (3 - sq t) / 4 else (1 + sq t) / 4)

theorem wGamma_pos {t : ℝ} (ht : 0 < t) (R : Fin 3) : 0 < wGamma t R := by
  have := one_lt_sq ht
  have hs0 : 0 < sq t := by linarith
  fin_cases R
  · change 0 < 1 + 1 / t + (1 + sq t) / (4 * t ^ 2)
    positivity
  · change 0 < 1 / t
    positivity
  · change 0 < (1 + sq t) / (4 * t ^ 2)
    positivity

theorem wLaw_proper {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.IsProperLaw (wLaw t) ∧ wSk.IsPositiveLaw (wLaw t) := by
  have h1 := one_lt_sq ht
  have h3 := sq_lt_three ht1 ht
  refine ⟨⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_⟩
  · fin_cases R <;> fin_cases p <;> simp [wLaw] <;> linarith
  · fin_cases R
    · exact (Fin.sum_univ_one (fun p : Fin 1 => wLaw t 0 p)).trans (by simp [wLaw])
    · exact (Fin.sum_univ_two (fun p : Fin 2 => wLaw t 1 p)).trans (by simp [wLaw])
    · refine (Fin.sum_univ_two (fun p : Fin 2 => wLaw t 2 p)).trans ?_
      simp [wLaw]; ring
  · fin_cases R <;> fin_cases p <;> simp [wLaw] <;> linarith

theorem wn_zero : wSk.n 0 = 1 := Fintype.card_fin 1
theorem wn_one : wSk.n 1 = 2 := Fintype.card_fin 2
theorem wn_two : wSk.n 2 = 2 := Fintype.card_fin 2

theorem wFamily {t : ℝ} (ht : 0 < t) :
    (fun R p => (wSk.n R : ℝ) * wLaw t R p * wSk.prodChargeFun wSk.unitCharge (wGamma t) R p /
      wGamma t R) = wShares t := by
  have hs := sq_sq t
  have h1 := one_lt_sq ht
  have ht0 : t ≠ 0 := ht.ne'
  funext R p
  fin_cases R <;> fin_cases p <;>
  · simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
    simp [wn_zero, wn_one, wn_two, wLaw, wShares, wGamma, Fin.sum_univ_three,
      Skeleton.unitCharge]
    field_simp
    first | done | ring1 | linear_combination (-2) * hs

/-- **The witness at one exit share `t²`** (`0 < t < 1`): `wShares t` is a share vector, its solved
charge at the unit charge is `wGamma t`, and its pricing output is `wLaw t`. -/
theorem wPrices {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.IsShareVector (wShares t) ∧ wSk.chargedLfp wSk.unitCharge (wShares t) = wGamma t ∧
    wSk.chart wSk.unitCharge (wShares t) = wLaw t := by
  obtain ⟨hQ, hQpos⟩ := wLaw_proper ht ht1
  obtain ⟨hU, -, hsolve, -, hchart⟩ := lawFamily_prices wSk wSk.unitCharge
    (fun _ _ => one_pos) _ hQ hQpos (wGamma t) (wGamma_pos ht)
  rw [wFamily ht] at hU hsolve hchart
  refine ⟨⟨hU, fun R => ?_⟩, hsolve, hchart⟩
  fin_cases R
  · exact (Fin.sum_univ_one (fun p : Fin 1 => wShares t 0 p)).trans (by simp [wShares, wn_zero])
  · refine (Fin.sum_univ_two (fun p : Fin 2 => wShares t 1 p)).trans ?_
    simp [wShares, wn_one]; ring
  · refine (Fin.sum_univ_two (fun p : Fin 2 => wShares t 2 p)).trans ?_
    simp [wShares, wn_two]; ring

theorem wJ_nonneg {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (R S : Fin 3) :
    0 ≤ wSk.solverJacobian wSk.unitCharge (wShares t) R S := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine Finset.sum_nonneg fun p _ => ?_
  have h1 := Skeleton.chart_pos_of_isShareVector wSk_productive hγ hm R p
  have h2 := chargedLfp_pos_of_isShareVector wSk_productive hγ hm R
  have h3 := prodChargeFun_chargedLfp_pos wSk_productive hγ hm R p
  positivity

/-- The `A`-`A` entry of the solver Jacobian is `(1 - t)/(1 + t)`. Here the grammar is the witness
at the unit charge and the shares `wShares t`, with `0 < t < 1`. -/
theorem wJ_AA {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    wSk.solverJacobian wSk.unitCharge (wShares t) 1 1 = (1 - t) / (1 + t) := by
  obtain ⟨hm, hsolve, hchart⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  rw [solverJacobian_apply_chart wSk wSk_productive _ _ hγ hm]
  refine (Fin.sum_univ_two (fun p : Fin 2 => wSk.chart wSk.unitCharge (wShares t) 1 p *
    (wSk.chargedLfp wSk.unitCharge (wShares t) 1 / wSk.prodChargeFun wSk.unitCharge
      (wSk.chargedLfp wSk.unitCharge (wShares t)) 1 p) * (wSk.mult 1 p 1 : ℝ))).trans ?_
  rw [hchart, hsolve]
  simp only [Skeleton.prodChargeFun, Skeleton.prodCharge]
  simp [wLaw, wGamma, Skeleton.unitCharge]
  field_simp
  ring

/-- **Squeeze for the radius**: `(1-t)/(1+t) ≤ ρ(J) < 1`, with `J` the solver Jacobian. Here the
grammar is the witness at the unit charge and the shares `wShares t`, with `0 < t < 1`. -/
theorem wRadius_bounds {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (1 - t) / (1 + t) ≤ (wSk.solverJacobian wSk.unitCharge (wShares t)).realRadius ∧
    (wSk.solverJacobian wSk.unitCharge (wShares t)).realRadius < 1 := by
  obtain ⟨hm, -, -⟩ := wPrices ht ht1
  have hγ : wSk.IsPositiveCharge wSk.unitCharge := fun _ _ => one_pos
  refine ⟨?_, realRadius_solverJacobian_lt_one wSk wSk_productive _ _ hγ hm⟩
  rw [← wJ_AA ht ht1]
  refine le_trans ?_ (Matrix.componentRadius_le_realRadius (wJ_nonneg ht ht1) {1})
  refine Matrix.le_componentRadius_of_le_sum_comp (wJ_nonneg ht ht1) (Finset.singleton_nonempty 1)
    (u := fun _ => 1) (fun _ _ => one_pos) (wJ_nonneg ht ht1 1 1) fun R hR => ?_
  rw [Finset.mem_singleton] at hR
  subst hR
  simp

theorem continuous_sq : Continuous sq := by
  unfold sq; fun_prop

theorem sq_zero : sq 0 = 1 := by simp [sq]

theorem tendsto_right_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf.tendsto 0).mono_left nhdsWithin_le_nhds

theorem wGamma_ratio_A {t : ℝ} (ht : 0 < t) :
    wGamma t 1 / wGamma t 0 = 4 * t / (4 * t ^ 2 + 4 * t + 1 + sq t) := by
  have := one_lt_sq ht
  have hd : 4 * t ^ 2 + 4 * t + 1 + sq t ≠ 0 := by positivity
  simp [wGamma]
  field_simp
  ring

theorem wGamma_ratio_B {t : ℝ} (ht : 0 < t) :
    wGamma t 2 / wGamma t 0 = (1 + sq t) / (4 * t ^ 2 + 4 * t + 1 + sq t) := by
  have := one_lt_sq ht
  have hd : 4 * t ^ 2 + 4 * t + 1 + sq t ≠ 0 := by positivity
  simp [wGamma]
  field_simp
  ring

/-- **The radius tends to one while the solved charge diverges along one direction.** Along the exit
shares `t²`, `t → 0⁺`, of `S → ⟨A⟩⟨B⟩`, `A → ⟨A⟩ | ε`, `B → ⟨B⟩⟨B⟩ | ε` at the unit charge: the
radius of the solver Jacobian tends to `1` (the class `{A}` has no leak in the limit, since
`J(A,A) = (1-t)/(1+t) → 1`), although the solved charge leaves every bound along the single
direction `(½, 0, ½)` of `(S, A, B)` (`Γ̄(A)/Γ̄(S) → 0`, `Γ̄(B)/Γ̄(S) → 1`, `Γ̄(S) → ∞`), and the
divergent block `{S, B}` keeps the exit mass `P(B → ε) → ½`. -/
theorem wall_witness :
    Tendsto (fun t => (wSk.solverJacobian wSk.unitCharge (wShares t)).realRadius)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => wSk.chart wSk.unitCharge (wShares t) 2 ⟨1, by simp [nProd]⟩)
      (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun t => wSk.chargedLfp wSk.unitCharge (wShares t) 0) (𝓝[>] 0) atTop ∧
    Tendsto (fun t => wSk.chargedLfp wSk.unitCharge (wShares t) 1 /
      wSk.chargedLfp wSk.unitCharge (wShares t) 0) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => wSk.chargedLfp wSk.unitCharge (wShares t) 2 /
      wSk.chargedLfp wSk.unitCharge (wShares t) 0) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ht
  have hden : Tendsto (fun t : ℝ => 4 * t ^ 2 + 4 * t + 1 + sq t) (𝓝[>] 0) (𝓝 2) := by
    convert tendsto_right_of_continuous (f := fun t : ℝ => 4 * t ^ 2 + 4 * t + 1 + sq t)
      (by have := continuous_sq; fun_prop) using 2
    norm_num [sq_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlow : Tendsto (fun t : ℝ => (1 - t) / (1 + t)) (𝓝[>] 0) (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id (x := 𝓝 (0 : ℝ)))) (by norm_num)
      simp only [id, sub_zero, add_zero, div_one] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with t ht using (wRadius_bounds ht.1 ht.2).1
    · filter_upwards [hev] with t ht using (wRadius_bounds ht.1 ht.2).2.le
  · have h : Tendsto (fun t : ℝ => (1 + sq t) / 4) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      convert tendsto_right_of_continuous (f := fun t : ℝ => (1 + sq t) / 4)
        (by have := continuous_sq; fun_prop) using 2
      norm_num [sq_zero]
    refine h.congr' ?_
    filter_upwards [hev] with t ht
    rw [(wPrices ht.1 ht.2).2.2]
    simp [wLaw]
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [hev] with t ht
    rw [(wPrices ht.1 ht.2).2.1]
    have := one_lt_sq ht.1
    simp only [wGamma, Matrix.cons_val_zero, one_div]
    have : 0 ≤ (1 + sq t) / (4 * t ^ 2) := by positivity
    linarith
  · have hnum : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝 0) := by
      convert tendsto_right_of_continuous (f := fun t : ℝ => 4 * t) (by fun_prop) using 2
      norm_num
    have h := hnum.div hden (by norm_num)
    simp only [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hev] with t ht
    rw [(wPrices ht.1 ht.2).2.1, wGamma_ratio_A ht.1]
    rfl
  · have hnum : Tendsto (fun t : ℝ => 1 + sq t) (𝓝[>] 0) (𝓝 2) := by
      convert tendsto_right_of_continuous (f := fun t : ℝ => 1 + sq t)
        (by have := continuous_sq; fun_prop) using 2
      norm_num [sq_zero]
    have h := hnum.div hden (by norm_num)
    simp only [div_self (two_ne_zero' ℝ)] at h
    refine h.congr' ?_
    filter_upwards [hev] with t ht
    rw [(wPrices ht.1 ht.2).2.1, wGamma_ratio_B ht.1]
    rfl

end TangentChainWitness

end PricedGrammars
