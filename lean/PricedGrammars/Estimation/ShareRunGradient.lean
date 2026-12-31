/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ShareRunBoundary
import PricedGrammars.Estimation.SolvedChargeObjectiveGradient
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# Along a run of bounded objective, a gradient entry tends to zero with its production's share

The gradient of the moment-fit objective at a production is one logit source times one adjoint
solve. On a productive skeleton at a positive charge, this file caps both factors by data that a run
with a non-increasing objective supplies, and reads off the consequence: along a run whose objective
does not increase, the gradient entry of a production whose share vanishes vanishes with it.

The logit source at a production carries the production's own share as a factor, and its other
factors are capped by a ceiling on the solved charges and the production's own charge, which is
strictly positive. The adjoint solve is the resolvent of the solver Jacobian applied to the
solved-charge residual; the resolvent cap at a supersolution bounds every entry of that
resolvent by the solved charge divided by the least charge, so with a ceiling on the solved
charges and a ceiling on the residual the adjoint solve is capped too. Both ceilings come from one
cap on the objective, which is exactly what a non-increasing run gives.

## Main results

* `Skeleton.inv_one_sub_solverJacobian_le` — every entry of the resolvent of the solver
  Jacobian at a share vector is between `0` and the solved charge divided by the least charge.
* `Skeleton.abs_logitSource_le_of_momentMap_le` — the logit source at a production is at most
  its share times a constant built from a solved-charge ceiling and the production's charge.
* `Skeleton.abs_adjointSolve_le` — the adjoint solve against the solved-charge residual is
  capped by the rule count, a solved-charge ceiling, a residual ceiling and the least charge.
* `Skeleton.abs_objectiveGradient_le_mul_softmaxShare` — the gradient entry at a production
  is at most a constant times its share.
* `Skeleton.tendsto_objectiveGradient_zero_of_tendsto_softmaxShare_zero` — along a run with a
  capped objective, a vanishing share forces its gradient entry to vanish.

## Modeling decisions

* **Pricing coordinates.** Everything is read on share logits, the shares they induce, the solved
  charges and the residual against a target vector. No probability row is formed or edited;
  the pricing output appears only as the factor the logit source is defined with.
* **The ceilings are hypotheses, not conclusions.** The caps on the solved charges and on the
  residual are taken as given, so that a caller may supply them from an objective cap, from a
  compactness argument, or from anywhere else.
* **The constants are explicit, not optimal.** The bounds are stated with concrete constants built
  from the data; no attempt is made to sharpen them, and `|x|` is used to make them nonnegative
  without a case split.
* **The target vector is arbitrary.** No positivity is asked of the vector the residual is measured
  against.

## Scope

Only the entry of the gradient at the vanishing production is controlled. Nothing is claimed about
the other entries, about the norm of the gradient, about stationarity of any limit, or about the
rate at which the entry vanishes.

## Tags

gradient, resolvent, adjoint solve, logit source, vanishing share, descent
-/

@[expose] public section

open scoped BigOperators Matrix Topology

open Filter Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The resolvent of the solver Jacobian -/

/-- **The resolvent of the solver Jacobian is nonnegative and capped by the solved charge.** At a
positive charge on a productive skeleton and at a share vector, every entry of `(1 − J)⁻¹`
lies between `0` and the solved charge of the row divided by the least charge. -/
theorem inv_one_sub_solverJacobian_le [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (S R : V) :
    0 ≤ (1 - G.solverJacobian γ m)⁻¹ S R ∧
      (1 - G.solverJacobian γ m)⁻¹ S R ≤ G.chargedLfp γ m S / G.leastCharge γ := by
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hsup := hfix.isSupersolution
  have hρ : realRadius (G.tangentMap γ m (G.chargedLfp γ m)) < 1 :=
    realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hsup
  have hnn : ∀ T U : V, 0 ≤ (1 - G.solverJacobian γ m)⁻¹ T U := fun T U =>
    inv_one_sub_tangentMap_nonneg hm.1 hρ T U
  refine ⟨hnn S R, ?_⟩
  have hrow : (1 - G.solverJacobian γ m)⁻¹ S R
      ≤ ∑ T, (1 - G.solverJacobian γ m)⁻¹ S T :=
    Finset.single_le_sum (f := fun T => (1 - G.solverJacobian γ m)⁻¹ S T)
      (fun T _ => hnn S T) (Finset.mem_univ R)
  have hcap : ((1 - G.tangentMap γ m (G.chargedLfp γ m))⁻¹ *ᵥ fun _ => (1 : ℝ)) S
      ≤ G.chargedLfp γ m S / G.leastCharge γ :=
    inv_one_sub_tangentMap_mulVec_one_le hγ hm hsup S
  have hmv : ((1 - G.tangentMap γ m (G.chargedLfp γ m))⁻¹ *ᵥ fun _ => (1 : ℝ)) S
      = ∑ T, (1 - G.solverJacobian γ m)⁻¹ S T := by
    rw [solverJacobian_eq]
    simp [mulVec, dotProduct]
  rw [hmv] at hcap
  exact hrow.trans hcap

/-! ### The two factors of the gradient entry -/

omit [DecidableEq V] in
/-- **The logit source carries its own share as a factor.** With a ceiling `B` on the solved
charges, the logit source at a production of a rule is at most its share times a constant built from
`B` and the production's charge. Here `G` is productive and `γ` a positive charge. -/
theorem abs_logitSource_le_of_momentMap_le (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {B : ℝ} {η : G.ProdFun} (hB : ∀ S, G.momentMap γ η S ≤ B)
    (R : V) (p : G.Production R) :
    |G.logitSource γ (G.softmaxShare η) R p| ≤
      G.softmaxShare η R p *
        |B / γ R p * (γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B)| := by
  have hfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (G.softmaxShare_pos η) hG
  have hWnn : ∀ S, 0 ≤ G.momentMap γ η S := hfix.1
  have hγp : 0 < γ R p := hγ R p
  have hBnn : 0 ≤ B := le_trans (hWnn R) (hB R)
  have hmultnn : ∀ S, (0 : ℝ) ≤ (G.mult R p S : ℝ) := fun S => Nat.cast_nonneg _
  have hmpos : 0 < G.softmaxShare η R p := G.softmaxShare_pos η R p
  have hwlow : γ R p ≤ G.prodChargeFun γ (G.momentMap γ η) R p := by
    rw [prodChargeFun_apply]
    have : (0 : ℝ) ≤ ∑ S, (G.mult R p S : ℝ) * G.momentMap γ η S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (hmultnn S) (hWnn S)
    linarith
  have hwpos : 0 < G.prodChargeFun γ (G.momentMap γ η) R p := lt_of_lt_of_le hγp hwlow
  have hwhigh : G.prodChargeFun γ (G.momentMap γ η) R p
      ≤ γ R p + (∑ S, (G.mult R p S : ℝ)) * B := by
    rw [prodChargeFun_apply, Finset.sum_mul]
    have : ∑ S, (G.mult R p S : ℝ) * G.momentMap γ η S ≤ ∑ S, (G.mult R p S : ℝ) * B :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hB S) (hmultnn S)
    linarith
  have hn : (1 : ℝ) ≤ (G.n R : ℝ) := by
    have h0 : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast h0
  have hden : γ R p ≤ (G.n R : ℝ) * G.prodChargeFun γ (G.momentMap γ η) R p := by
    nlinarith [hwlow, hwpos, hn]
  have hP : G.pricingOutput γ (G.softmaxShare η) (G.momentMap γ η) R p
      ≤ G.softmaxShare η R p * (B / γ R p) := by
    rw [pricingOutput_apply,
      show G.prodCharge γ (G.momentMap γ η) p = G.prodChargeFun γ (G.momentMap γ η) R p from
          rfl,
      show G.softmaxShare η R p * (B / γ R p) = G.softmaxShare η R p * B / γ R p from
        (mul_div_assoc _ _ _).symm]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hB R) hmpos.le) hγp hden
  have hPnn : 0 ≤ G.pricingOutput γ (G.softmaxShare η) (G.momentMap γ η) R p := by
    rw [pricingOutput_apply,
      show G.prodCharge γ (G.momentMap γ η) p = G.prodChargeFun γ (G.momentMap γ η) R p from
          rfl]
    exact div_nonneg (mul_nonneg hmpos.le (hWnn R)) (mul_nonneg (Nat.cast_nonneg _) hwpos.le)
  have hdiff : |G.prodChargeFun γ (G.momentMap γ η) R p - G.momentMap γ η R|
      ≤ γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := hB R
      have h2 : (0 : ℝ) ≤ (∑ S, (G.mult R p S : ℝ)) * B :=
        mul_nonneg (Finset.sum_nonneg fun S _ => hmultnn S) hBnn
      linarith [hwlow, hγp]
    · linarith [hwhigh, hWnn R]
  calc |G.logitSource γ (G.softmaxShare η) R p|
      = G.pricingOutput γ (G.softmaxShare η) (G.momentMap γ η) R p *
          |G.prodChargeFun γ (G.momentMap γ η) R p - G.momentMap γ η R| := by
        rw [logitSource_apply, ← G.momentMap_eq γ η, abs_mul, abs_of_nonneg hPnn]
    _ ≤ G.softmaxShare η R p * (B / γ R p) *
          (γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B) :=
        mul_le_mul hP hdiff (abs_nonneg _) (by positivity)
    _ ≤ G.softmaxShare η R p *
          |B / γ R p * (γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B)| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hmpos.le

/-- **The adjoint solve is capped.** With a ceiling `B` on the solved charges and a ceiling `D` on
the solved-charge residual, the resolvent of the solver Jacobian transposed, applied to the
residual, is capped by the rule count times `B` divided by the least charge times `D`. Here `G` is
productive and `γ` a positive charge. -/
theorem abs_adjointSolve_le [Nonempty ((R : V) × G.Production R)] (hG :
    G.Productive)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (Estar : V → ℝ) {B D : ℝ} {η : G.ProdFun}
    (hB : ∀ S,
        G.momentMap γ η S ≤ B) (hD : ∀ S, |G.solvedChargeResidual γ Estar η S| ≤ D) (R : V) :
    |((1 - (G.solverJacobian γ (G.softmaxShare η))ᵀ)⁻¹ *ᵥ G.solvedChargeResidual γ Estar η) R|
      ≤ (Fintype.card V : ℝ) * (B / G.leastCharge γ) * D := by
  have hm : G.IsShareVector (G.softmaxShare η) :=
    ⟨G.softmaxShare_pos η, G.softmaxShare_isShareNormalized η⟩
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hDnn : 0 ≤ D := le_trans (abs_nonneg _) (hD R)
  have hT : (1 - (G.solverJacobian γ (G.softmaxShare η))ᵀ)⁻¹
      = ((1 - G.solverJacobian γ (G.softmaxShare η))⁻¹)ᵀ := by
    rw [transpose_nonsing_inv, transpose_sub, transpose_one]
  have hbound : ∀ S : V,
      |((1 - G.solverJacobian γ (G.softmaxShare η))⁻¹)ᵀ R S *
        G.solvedChargeResidual γ Estar η S| ≤ B / G.leastCharge γ * D := by
    intro S
    obtain ⟨hnn, hle⟩ := inv_one_sub_solverJacobian_le hG hγ hm S R
    have hwle : G.chargedLfp γ (G.softmaxShare η) S / G.leastCharge γ ≤ B
        / G.leastCharge γ :=
      div_le_div_of_nonneg_right (hB S) hc.le
    rw [abs_mul, transpose_apply, abs_of_nonneg hnn]
    exact mul_le_mul (hle.trans hwle) (hD S) (abs_nonneg _)
      (le_trans (le_trans hnn (hle.trans hwle)) (le_refl _))
  rw [hT, mulVec, dotProduct]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum fun S _ => hbound S) ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-! ### The gradient entry at a vanishing production -/

omit [DecidableEq V] in
/-- **The gradient entry is capped by the share.** With a ceiling `B` on the solved charges and a
ceiling `D` on the solved-charge residual, the gradient entry of the solved-charge objective at a
production is at most a constant, built from the data alone, times the production's share. Here `G`
is productive and `γ` a positive charge. -/
theorem abs_objectiveGradient_le_mul_softmaxShare [Nonempty ((R : V) × G.Production R)]
    [DecidableEq (Σ R : V, G.Production R)] (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (Estar : V → ℝ) {B D : ℝ} {η : G.ProdFun}
    (hB : ∀ S, G.momentMap γ η S ≤ B) (hD : ∀ S, |G.solvedChargeResidual γ Estar η S| ≤ D)
    (R : V) (p : G.Production R) :
    |G.objectiveGradient γ Estar η ⟨R, p⟩| ≤
      (|B / γ R p * (γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B)| *
        ((Fintype.card V : ℝ) * (B / G.leastCharge γ) * D)) * G.softmaxShare η R p := by
  classical
  rw [objectiveGradient_apply_eq_adjointSolve hG hγ Estar η R p, abs_mul]
  refine le_trans (mul_le_mul (abs_logitSource_le_of_momentMap_le hG hγ hB R p)
    (abs_adjointSolve_le hG hγ Estar hB hD R) (abs_nonneg _)
    (mul_nonneg (G.softmaxShare_pos η R p).le (abs_nonneg _))) (le_of_eq (by ring))

omit [DecidableEq V] in
/-- **A vanishing share kills its gradient entry.** Along a logit sequence whose solved-charge
objective is capped, the gradient entry of the moment-fit objective at a production whose share
tends to zero tends to zero. Here `G` is productive and `γ` a positive charge. -/
theorem tendsto_objectiveGradient_zero_of_tendsto_softmaxShare_zero
    [DecidableEq (Σ R : V, G.Production R)] (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (Estar : V → ℝ) {b : ℝ} {θ : ℕ → G.ProdFun}
    (hb : ∀ k, G.solvedChargeObjective γ Estar (θ k) ≤ b) {R : V} {p : G.Production R}
    (hz : Tendsto (fun k => G.softmaxShare (θ k) R p) atTop (𝓝 0)) :
    Tendsto (fun k => G.objectiveGradient γ Estar (θ k) ⟨R, p⟩) atTop (𝓝 0) := by
  classical
  have hprod : Nonempty ((R : V) × G.Production R) := ⟨⟨R, p⟩⟩
  have hV : Nonempty V := ⟨R⟩
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max Estar
  set B : ℝ := Estar R₀ + (2 * b + 1) with hBdef
  set D : ℝ := 2 * b + 1 with hDdef
  have hB : ∀ k S, G.momentMap γ (θ k) S ≤ B := by
    intro k S
    have h1 := chargedLfp_le_of_solvedChargeObjective_le Estar (hb k) S
    have h2 := hR₀ S
    rw [hBdef]
    linarith
  have hD : ∀ k S, |G.solvedChargeResidual γ Estar (θ k) S| ≤ D := by
    intro k S
    have hterm : (G.solvedChargeResidual γ Estar (θ k) S) ^ 2
        ≤ ∑ T, (G.solvedChargeResidual γ Estar (θ k) T) ^ 2 :=
      Finset.single_le_sum (f := fun T => (G.solvedChargeResidual γ Estar (θ k) T) ^ 2)
        (fun T _ => sq_nonneg _) (Finset.mem_univ S)
    have hobj : (1 / 2 : ℝ) * ∑ T, (G.solvedChargeResidual γ Estar (θ k) T) ^ 2 ≤ b := by
      rw [← solvedChargeObjective_eq]
      exact hb k
    have hsq : (G.solvedChargeResidual γ Estar (θ k) S) ^ 2 ≤ 2 * b := by linarith
    rw [hDdef]
    nlinarith [sq_abs (G.solvedChargeResidual γ Estar (θ k) S),
      sq_nonneg (|G.solvedChargeResidual γ Estar (θ k) S| - 1)]
  set C : ℝ := |B / γ R p * (γ R p + (∑ S, (G.mult R p S : ℝ)) * B + B)| *
    ((Fintype.card V : ℝ) * (B / G.leastCharge γ) * D) with hCdef
  refine squeeze_zero_norm (a := fun k => C * G.softmaxShare (θ k) R p) (fun k => ?_) ?_
  · rw [Real.norm_eq_abs, hCdef]
    exact le_trans (abs_objectiveGradient_le_mul_softmaxShare hG hγ Estar (hB k) (hD k) R p)
      (le_of_eq (by ring))
  · have := hz.const_mul C
    simpa using this


end Skeleton

end PricedGrammars
