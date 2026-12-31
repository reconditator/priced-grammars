/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.RationalNeumannSolve
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The read-off shares of a safe law at rational data, and rational safe laws

On a finite skeleton, at a charge whose values are rational numbers, reading a safe law with
rational rows back into shares stays inside the rationals: the expected charge of the law is the
solution of one square linear system with rational coefficients, and the read-off shares
`n_R·Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` are quotients of rationals. The same holds for the shares of a
rational count vector that conserves flow and is anchored. The forward direction, pricing a rational
share vector into a law, is described as far as rationality goes: the rational safe laws are the
pricing outputs of the rational share vectors whose solved charge is rational. At a positive charge,
a proper law with rational rows is subcritical exactly when its expected charge is a strictly
positive rational solution of the expected-charge system, so the test is one rational linear solve.

## Main results

* `Skeleton.exists_ratCast_eq_expectedCharge` — at a rational charge, a subcritical law with
  rational rows has a rational expected charge at every rule.
* `Skeleton.chartInv_rational_of_rational_law` — at a positive rational charge, a proper, strictly
  positive, subcritical law with rational rows reads off to a share vector with rational values,
  re-pricing it returns the law, and its expected charge is rational.
* `Skeleton.countSystemShares_rational` — at a positive rational charge, the shares of a rational
  count vector that conserves flow and is anchored (with rational base shares at the rules the
  counts do not visit) are rational.
* `Skeleton.rational_safe_law_iff` — at a positive rational charge, a law is proper, strictly
  positive, subcritical and rational exactly when it is the pricing output of a rational share
  vector at a nonnegative fixed point of the operator that is rational at every rule.
* `Skeleton.isSubcriticalLaw_iff_exists_rat_expectedCharge` — on a skeleton, at a positive rational
  charge, a proper law with rational rows is subcritical exactly when `y = d^γ_Q + M_Q·y` has a
  solution with rational coordinates, strictly positive at every rule, that is the expected charge.

## Modeling decisions

* **Rational values.** A real number `x` is rational when `∃ q : ℚ, x = q`; a charge, a law or a
  share vector is rational when each of its values is. No predicate is defined for it.
* **Safe** is the library's reading at a proper, strictly positive law: `G.IsSubcriticalLaw Q`,
  the complex spectral radius of the mean matrix below one. The expected charge is
  `G.expectedCharge γ Q` (the Neumann solve), the read-off is `G.chartInv γ Q`, the pricing is
  `G.chart γ m`, and the solved charge at a share vector is the from-zero solve `G.chargedLfp γ m`.
* **Counts.** A count vector enters by the share map at counts at the Neumann solve of its count
  system (`G.countSystemShares γ m0 N`); its rules without mass take the base shares `m0`, which
  are asked to be rational. Anchoring is the library's hypothesis that makes the count system
  solvable (`Skeleton.countSystem_of_anchored`).
* **One linear solve.** The safety test states the existence of a rational solution of the
  expected-charge system, so a positive answer is a certificate checkable by rational arithmetic;
  that the solution is the expected charge is part of the statement.

## Scope

* Rationality only: nothing here is a statement about computability, decidability as a formal
  notion, or the size of the rational numbers involved.
* The read-off and the characterisation of the rational safe laws need a positive rational charge;
  productivity of the skeleton is not assumed (a safe law, or a fixed point at a share vector,
  forces it: `ImportedLaw.productive_of_importable`,
  `ChargedSolveDynamics.productive_of_isNonnegFixedPoint`); the count statement needs anchoring
  (nothing is claimed without it).
* Nothing is claimed for the forward direction beyond the characterisation: it says which
  rational share vectors price to rational laws, by naming the rationality of the solved charge,
  and no statement here says how often that fails.
* The safety test is stated for a positive charge (so that the charge per node is positive at
  every rule); at the unit charge it is the test on the expected size.

## Tags

chart, read-off, rational, expected charge, count vector, safe law
-/

@[expose] public section

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected charge at rational data is rational.** At a charge with rational values, a
subcritical law with rational rows has, at every rule, an expected charge `Γ̄^γ_Q(R)` that is a
rational number: the mean matrix and the charge per node are rational, and the Neumann solve of
rational data is rational. -/
theorem exists_ratCast_eq_expectedCharge {γ Q : G.ProdFun}
    (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) (hQ : G.IsSubcriticalLaw Q) (R : V) :
    ∃ q : ℚ, G.expectedCharge γ Q R = q := by
  have hK : ∀ x : ℝ, (∃ q : ℚ, x = q) ↔ x ∈ (algebraMap ℚ ℝ).fieldRange := fun x => by
    simp [RingHom.mem_fieldRange, eq_comm]
  refine Matrix.exists_ratCast_eq_neumannSolve hQ (fun S T => ?_) (fun S => ?_) R
  · rw [hK]
    simp only [meanMatrix, Matrix.of_apply]
    refine sum_mem fun p _ => mul_mem ((hK _).1 (hQq S p)) ?_
    exact (hK _).1 ⟨(G.mult S p T : ℚ), by push_cast; rfl⟩
  · rw [hK, chargePerNode_apply]
    exact sum_mem fun p _ => mul_mem ((hK _).1 (hQq S p)) ((hK _).1 (hγq S p))

/-- **The read-off of a rational safe law is rational.** At a positive charge with rational
values, a proper, strictly positive, subcritical law `Q` with rational rows reads off to a share
vector `χ_γ⁻¹(Q)` whose values are rational numbers; re-pricing it returns `Q`, and the expected
charge of `Q` is rational at every rule. -/
theorem chartInv_rational_of_rational_law {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q)
    (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) :
    (∀ R (p : G.Production R), ∃ q : ℚ, G.chartInv γ Q R p = q) ∧
      G.IsShareVector (G.chartInv γ Q) ∧ G.chart γ (G.chartInv γ Q) = Q ∧
      ∀ R, ∃ q : ℚ, G.expectedCharge γ Q R = q := by
  have hK : ∀ x : ℝ, (∃ q : ℚ, x = q) ↔ x ∈ (algebraMap ℚ ℝ).fieldRange := fun x => by
    simp [RingHom.mem_fieldRange, eq_comm]
  have hE := exists_ratCast_eq_expectedCharge hγq hQq hQsub
  obtain ⟨-, hinv, -, -⟩ := ChargedChartBijection.chart_bijection G
    (ImportedLaw.productive_of_importable hγ hQ hQpos hQsub) γ hγ
  obtain ⟨hsv, hchart, -⟩ := hinv Q hQ hQpos hQsub
  refine ⟨fun R p => ?_, hsv, hchart, hE⟩
  rw [hK, chartInv_apply, prodChargeAtExpected_apply]
  refine div_mem (mul_mem (mul_mem ((hK _).1 ⟨(G.n R : ℚ), by push_cast; rfl⟩)
    ((hK _).1 (hQq R p))) (add_mem ((hK _).1 (hγq R p)) (sum_mem fun S _ => mul_mem
    ((hK _).1 ⟨(G.mult R p S : ℚ), by push_cast; rfl⟩) ((hK _).1 (hE S))))) ((hK _).1 (hE R))

/-- **The shares of a rational count vector are rational.** At a positive charge with rational
values, a count vector `N` with rational values that conserves flow with some root mass and is
anchored there has shares `𝔪_{Γ̄_N}[N]` (the share map at counts at the Neumann solve of its
count system) with rational values, when the base shares `m0` used at the rules without mass are
rational. -/
theorem countSystemShares_rational {γ m0 N : G.ProdFun} {a : V → ℝ} (hγ : G.IsPositiveCharge γ)
    (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hm0q : ∀ R (p : G.Production R), ∃ q : ℚ, m0 R p = q)
    (hNq : ∀ R (p : G.Production R), ∃ q : ℚ, N R p = q)
    (hflow : G.ConservesFlow N a) (hanch : G.IsAnchored N a) :
    ∀ R (p : G.Production R), ∃ q : ℚ, G.countSystemShares γ m0 N R p = q := by
  have hK : ∀ x : ℝ, (∃ q : ℚ, x = q) ↔ x ∈ (algebraMap ℚ ℝ).fieldRange := fun x => by
    simp [RingHom.mem_fieldRange, eq_comm]
  have hrad := (G.countSystem_of_anchored γ hγ N a hflow hanch).1
  have hmass : ∀ R, G.ruleMass N R ∈ (algebraMap ℚ ℝ).fieldRange := fun R =>
    sum_mem fun p _ => (hK _).1 (hNq R p)
  have hx : ∀ S, ∃ q : ℚ, G.countSystemSolution γ N S = q := by
    refine Matrix.exists_ratCast_eq_neumannSolve hrad (fun R T => ?_) (fun R => ?_)
    · rw [hK, countMatrix_apply]
      exact div_mem (sum_mem fun p _ => mul_mem ((hK _).1 (hNq R p))
        ((hK _).1 ⟨(G.mult R p T : ℚ), by push_cast; rfl⟩)) (hmass R)
    · rw [hK, countCharge_apply]
      exact div_mem (sum_mem fun p _ => mul_mem ((hK _).1 (hNq R p)) ((hK _).1 (hγq R p)))
        (hmass R)
  have hpc : ∀ R (p : G.Production R),
      G.prodChargeFun γ (G.countSystemSolution γ N) R p ∈ (algebraMap ℚ ℝ).fieldRange :=
    fun R p => by
      rw [prodChargeFun_apply]
      exact add_mem ((hK _).1 (hγq R p)) (sum_mem fun S _ => mul_mem
        ((hK _).1 ⟨(G.mult R p S : ℚ), by push_cast; rfl⟩) ((hK _).1 (hx S)))
  intro R p
  rw [hK, countSystemShares_eq]
  by_cases hR : 0 < G.ruleMass N R
  · rw [shareAtCounts_of_pos _ _ _ _ _ hR, rowShareAt_apply]
    exact div_mem (mul_mem (mul_mem ((hK _).1 ⟨(G.n R : ℚ), by push_cast; rfl⟩)
      ((hK _).1 (hNq R p))) (hpc R p))
      (sum_mem fun p' _ => mul_mem ((hK _).1 (hNq R p')) (hpc R p'))
  · rw [shareAtCounts_of_not_pos _ _ _ _ _ hR]
    exact (hK _).1 (hm0q R p)

/-- **The rational safe laws are the pricing outputs of the rational share vectors with a rational
solved charge.** At a positive charge with rational values, a law `Q` is proper, strictly positive,
subcritical and rational exactly when it is the pricing output at a share vector `m` with rational
values and a nonnegative fixed point `Γ` of the operator at `m` that is rational at every rule.
Neither side assumes the skeleton productive; each forces it
(`ImportedLaw.productive_of_importable`, `ChargedSolveDynamics.productive_of_isNonnegFixedPoint`).
-/
theorem rational_safe_law_iff {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (Q : G.ProdFun) :
    (G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q ∧
        ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) ↔
      ∃ (m : G.ProdFun) (Γ : V → ℝ), G.IsShareVector m ∧
        (∀ R (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.IsNonnegFixedPoint γ m Γ ∧
        (∀ R, ∃ q : ℚ, Γ R = q) ∧ G.pricingOutput γ m Γ = Q := by
  have hK : ∀ x : ℝ, (∃ q : ℚ, x = q) ↔ x ∈ (algebraMap ℚ ℝ).fieldRange := fun x => by
    simp [RingHom.mem_fieldRange, eq_comm]
  constructor
  · rintro ⟨hQ, hQpos, hQsub, hQq⟩
    have hG := ImportedLaw.productive_of_importable hγ hQ hQpos hQsub
    obtain ⟨hmq, hsv, hchart, hE⟩ :=
      chartInv_rational_of_rational_law hγ hγq hQ hQpos hQsub hQq
    refine ⟨G.chartInv γ Q, G.chargedLfp γ (G.chartInv γ Q), hsv, hmq,
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hsv.1 hG, fun R => ?_, hchart⟩
    rw [CrossAgreement.chargedLfp_chartInv hG hγ hQ hQpos hQsub]
    exact hE R
  · rintro ⟨m, Γ, hsv, hmq, hΓ, hx, rfl⟩
    have hG := ChargedSolveDynamics.productive_of_isNonnegFixedPoint hγ hsv hΓ
    rw [← ChargedLfp.chart_eq_pricingOutput hγ hsv.1 hΓ]
    rw [← ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ hsv.1 hΓ] at hx
    obtain ⟨hbij, -, -, -⟩ := ChargedChartBijection.chart_bijection G hG γ hγ
    obtain ⟨hQ, hQpos, hQsub⟩ := hbij.mapsTo hsv
    refine ⟨hQ, hQpos, hQsub, fun R p => ?_⟩
    rw [hK, chart_eq, pricingOutput_apply, prodCharge]
    exact div_mem (mul_mem ((hK _).1 (hmq R p)) ((hK _).1 (hx R)))
      (mul_mem ((hK _).1 ⟨(G.n R : ℚ), by push_cast; rfl⟩) (add_mem ((hK _).1 (hγq R p))
        (sum_mem fun S _ => mul_mem ((hK _).1 ⟨(G.mult R p S : ℚ), by push_cast; rfl⟩)
          ((hK _).1 (hx S)))))

/-- **Safety at rational rows is one rational linear solve.** On a skeleton, at a positive charge
with rational values, a proper law `Q` with rational rows is subcritical exactly when the
expected-charge system `y = d^γ_Q + M_Q·y` has a solution `y` with rational coordinates, strictly
positive at every rule, that is the expected charge `Γ̄^γ_Q`. Here `d^γ_Q` is the charge vector and
`M_Q` the mean matrix of `Q`. -/
theorem isSubcriticalLaw_iff_exists_rat_expectedCharge {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγq : ∀ R (p : G.Production R), ∃ q : ℚ, γ R p = q)
    (hQ : G.IsProperLaw Q) (hQq : ∀ R (p : G.Production R), ∃ q : ℚ, Q R p = q) :
    G.IsSubcriticalLaw Q ↔
      ∃ y : V → ℚ, (∀ R, 0 < y R) ∧
        (∀ R, (y R : ℝ) = G.chargePerNode γ Q R + (G.meanMatrix Q *ᵥ fun S => (y S : ℝ)) R) ∧
        (fun S => (y S : ℝ)) = G.expectedCharge γ Q := by
  have hK : ∀ x : ℝ, (∃ q : ℚ, x = q) ↔ x ∈ (algebraMap ℚ ℝ).fieldRange := fun x => by
    simp [RingHom.mem_fieldRange, eq_comm]
  have hM0 : ∀ R S, 0 ≤ G.meanMatrix Q R S := fun R S => by
    simp only [meanMatrix, Matrix.of_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 R p) (Nat.cast_nonneg _)
  have hMq : ∀ R S, ∃ q : ℚ, G.meanMatrix Q R S = q := fun R S => by
    rw [hK]
    simp only [meanMatrix, Matrix.of_apply]
    exact sum_mem fun p _ => mul_mem ((hK _).1 (hQq R p))
      ((hK _).1 ⟨(G.mult R p S : ℚ), by push_cast; rfl⟩)
  have hdq : ∀ R, ∃ q : ℚ, G.chargePerNode γ Q R = q := fun R => by
    rw [hK, chargePerNode_apply]
    exact sum_mem fun p _ => mul_mem ((hK _).1 (hQq R p)) ((hK _).1 (hγq R p))
  have hiff := Matrix.spectralRadius_lt_one_iff_exists_rat_affine hM0 hMq hdq
    (G.chargePerNode_pos hγ hQ)
  constructor
  · intro hsub
    obtain ⟨y, hy0, hy⟩ := hiff.1 hsub
    refine ⟨y, hy0, hy, ?_⟩
    exact Matrix.eq_neumannSolve_of_spectralRadius_lt_one hsub (funext hy)
  · rintro ⟨y, hy0, hy, -⟩
    exact hiff.2 ⟨y, hy0, hy⟩

end Skeleton

end PricedGrammars
