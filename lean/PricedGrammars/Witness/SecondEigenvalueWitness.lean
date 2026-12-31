/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart

/-!
# A witness: the dial's expected charges do not determine the second eigenvalue

On the mirrored skeleton `A → ⟨A⟩⟨A⟩ | ⟨B⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | ⟨A⟩⟨A⟩ | b`, read at the law
`(α, 3/4 − α, 1/4)` at both rules, the mean matrix is `[[2α, 3/2 − 2α], [3/2 − 2α, 2α]]`: its
spectral radius is `3/2` with the constant vector as right and left Perron vector, whatever `α` in
`[0, 3/4]`, and its other eigenvalue, on `(1, −1)`, is `4α − 3/2`. At the two laws `α = 5/8` and
`α = 7/10` (both proper, strictly positive and supercritical) the spectral radius, the two Perron
vectors and the discounted expected charge `Γ̄^{γ,𝔰}_Q = g/(𝔰 − 3/2)` at every share scale `𝔰 > 3/2`
and every charge equal to one constant `g` on all productions agree, while the second eigenvalue is
`1` against `13/10`, on either side of `√(3/2)`. The read-off share vectors themselves, at the unit
charge, differ at every share scale `𝔰 > 3/2`: the dial tells the two laws apart.

## Main definitions

* `SecondEigenvalueWitness.mirrorPair` — the mirrored skeleton.
* `SecondEigenvalueWitness.mirrorLaw` — the law `(α, 3/4 − α, 1/4)` at both rules.

## Main results

* `SecondEigenvalueWitness.meanMatrix_mirrorLaw` — the mean matrix, for every `α`.
* `SecondEigenvalueWitness.meanMatrix_mirrorLaw_mulVec_one` — the constant vector is a right and
  a left fixed vector at `3/2`, for every `α`.
* `SecondEigenvalueWitness.meanMatrix_mirrorLaw_mulVec_alt` — `(1, −1)` is an eigenvector at
  `4α − 3/2`, for every `α`.
* `SecondEigenvalueWitness.realRadius_mirrorLaw` — for `0 ≤ α ≤ 3/4`, `ρ(M_Q) = 3/2`.
* `SecondEigenvalueWitness.discountedExpectedCharge_mirrorLaw` — for `0 ≤ α ≤ 3/4`, at a charge
  constant on the productions, `Γ̄^{γ,𝔰}_Q = g/(𝔰 − 3/2)` at both rules, for every `𝔰 > 3/2`.
* `SecondEigenvalueWitness.dial_equal_secondEigenvalue_differs` — the assembled witness at
  `α = 5/8` and `α = 7/10`.

## Modeling decisions

* The laws are laws that are read, not outputs of a pricing; what is compared is what the dial
  reads from them: the spectral radius, the Perron vectors, the discounted expected charge
  `Skeleton.discountedExpectedCharge` and the read-off `Skeleton.shareScaleReadOff`.
* "The second eigenvalue" is the eigenvalue of the two-by-two mean matrix other than `3/2`,
  exhibited by its eigenvector `(1, −1)`; its position against `√(3/2)` is stated as
  `λ₂² < 3/2` or `3/2 < λ₂²`.

## Scope

* The agreement of the discounted expected charges is proved at charges constant on all productions
  only; at a charge that differs between productions no agreement is claimed.
* The module proves only that the spectral radius, the Perron vectors and the discounted
  expected charges at constant charges agree while the second eigenvalues and the read-off share
  vectors differ; nothing else about the derivations of the two laws is stated.

## Tags

witness, dial, second eigenvalue, Perron vector, discounted expected charge
-/

@[expose] public section

noncomputable section

open Filter Topology Matrix

namespace PricedGrammars

namespace SecondEigenvalueWitness

open Skeleton

/-- The mirrored skeleton `A → ⟨A⟩⟨A⟩ | ⟨B⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | ⟨A⟩⟨A⟩ | b` (rules `0 = A`,
`1 = B`; production `0` of a rule refers twice to itself, production `1` twice to the other rule,
production `2` to nothing; tokens are not part of a skeleton). -/
@[reducible] def mirrorPair : Skeleton (Fin 2) where
  Production := fun _ => Fin 3
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if p.val = 0 ∧ S = R then 2 else if p.val = 1 ∧ S ≠ R then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The mirrored law `(α, 3/4 − α, 1/4)` at both rules of the mirrored skeleton. -/
@[reducible] def mirrorLaw (α : ℝ) : mirrorPair.ProdFun :=
  fun _ p => if p.val = 0 then α else if p.val = 1 then 3 / 4 - α else 1 / 4

/-- A mean-matrix entry of the mirrored skeleton is the sum over its three productions. -/
theorem meanMatrix_mirrorPair_apply (Q : mirrorPair.ProdFun) (R S : Fin 2) :
    mirrorPair.meanMatrix Q R S = Q R 0 * (mirrorPair.mult R 0 S : ℝ) +
      Q R 1 * (mirrorPair.mult R 1 S : ℝ) + Q R 2 * (mirrorPair.mult R 2 S : ℝ) :=
  Fin.sum_univ_three (fun p : Fin 3 => Q R p * (mirrorPair.mult R p S : ℝ))

/-- The mean matrix of the mirrored law is `[[2α, 3/2 − 2α], [3/2 − 2α, 2α]]`. Here the grammar is
the mirrored skeleton. -/
theorem meanMatrix_mirrorLaw (α : ℝ) :
    mirrorPair.meanMatrix (mirrorLaw α) = !![2 * α, 3 / 2 - 2 * α; 3 / 2 - 2 * α, 2 * α] := by
  ext i j
  rw [meanMatrix_mirrorPair_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] <;> ring

/-- Every rule of the mirrored skeleton derives (production `2` refers to
nothing). -/
theorem mirrorPair_productive : mirrorPair.Productive :=
  fun _ => IsProductive.step (G := mirrorPair) (2 : Fin 3) fun _ h => (h (by simp)).elim

/-- For `0 < α < 3/4` the mirrored law is a proper, strictly positive law. Here the grammar is the
mirrored skeleton. -/
theorem isProperLaw_isPositiveLaw_mirrorLaw {α : ℝ} (h0 : 0 < α) (h1 : α < 3 / 4) :
    mirrorPair.IsProperLaw (mirrorLaw α) ∧ mirrorPair.IsPositiveLaw (mirrorLaw α) := by
  have hpos : mirrorPair.IsPositiveLaw (mirrorLaw α) := fun R p => by
    fin_cases p <;> norm_num [mirrorLaw, h0, h1]
  refine ⟨⟨fun R p => (hpos R p).le, fun R => ?_⟩, hpos⟩
  rw [Fin.sum_univ_three (fun p : Fin 3 => mirrorLaw α R p)]
  norm_num [mirrorLaw]

/-- **The constant vector is a right and a left eigenvector** of the mean matrix of the mirrored law
at the eigenvalue `3/2`, for every `α`. Here the grammar is the mirrored skeleton. -/
theorem meanMatrix_mirrorLaw_mulVec_one (α : ℝ) :
    mirrorPair.meanMatrix (mirrorLaw α) *ᵥ 1 = (3 / 2 : ℝ) • 1 ∧
      (1 : Fin 2 → ℝ) ᵥ* mirrorPair.meanMatrix (mirrorLaw α) = (3 / 2 : ℝ) • 1 := by
  rw [meanMatrix_mirrorLaw]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- **The second eigenvalue** of the mirrored law is `4α − 3/2`, on the vector `(1, −1)`. Here the
grammar is the mirrored skeleton. -/
theorem meanMatrix_mirrorLaw_mulVec_alt (α : ℝ) :
    mirrorPair.meanMatrix (mirrorLaw α) *ᵥ ![1, -1] = (4 * α - 3 / 2) • ![1, -1] := by
  rw [meanMatrix_mirrorLaw]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- **The spectral radius of the mirrored law is `3/2`** for `0 ≤ α ≤ 3/4`. Here the grammar is the
mirrored skeleton. -/
theorem realRadius_mirrorLaw {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 4) :
    (mirrorPair.meanMatrix (mirrorLaw α)).realRadius = 3 / 2 := by
  refine Matrix.realRadius_eq_of_mulVec_eq (v := 1) (fun i j => ?_) (fun _ => one_pos)
    (by norm_num) fun i => ?_
  · rw [meanMatrix_mirrorLaw]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rw [(meanMatrix_mirrorLaw_mulVec_one α).1]
    simp

/-- **The discounted expected charge does not see `α`.** For `0 ≤ α ≤ 3/4`, at the charge equal to a
constant `g` on every production and every share scale `𝔰 > 3/2`, the discounted expected charge of
the mirrored law is `g/(𝔰 − 3/2)` at both rules. Here the grammar is the mirrored skeleton. -/
theorem discountedExpectedCharge_mirrorLaw {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 4) (g : ℝ)
    {s : ℝ} (hs : 3 / 2 < s) (R : Fin 2) :
    mirrorPair.discountedExpectedCharge (fun _ _ => g) (mirrorLaw α) s R = g / (s - 3 / 2) := by
  have hQ : ∀ R p, 0 ≤ mirrorLaw α R p := fun R p => by
    fin_cases p <;> norm_num [mirrorLaw] <;> linarith
  have h := smul_discountedExpectedCharge (fun _ _ => g) hQ (s := s)
    (by rw [realRadius_mirrorLaw h0 h1]; exact hs)
  have hd : mirrorPair.chargePerNode (fun _ _ => g) (mirrorLaw α) = fun _ => g := by
    funext R
    rw [Skeleton.chargePerNode, Fin.sum_univ_three (fun p : Fin 3 => mirrorLaw α R p * g)]
    norm_num [mirrorLaw]
    ring
  rw [hd, meanMatrix_mirrorLaw] at h
  generalize mirrorPair.discountedExpectedCharge (fun _ _ => g) (mirrorLaw α) s = x at h ⊢
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cons_mulVec, dotProduct, Fin.sum_univ_two,
    cons_val_zero, cons_val_one, cons_val_fin_one, empty_mulVec, Pi.add_apply] at e0 e1
  have hx : x 0 = x 1 := by
    have hk : (s + 3 / 2 - 4 * α) * (x 0 - x 1) = 0 := by linarith
    rcases mul_eq_zero.1 hk with hk | hk
    · linarith
    · linarith
  have hs' : s - 3 / 2 ≠ 0 := by linarith
  rw [eq_div_iff hs']
  fin_cases R
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hx] at e1 ⊢
    linarith
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hx] at e1
    linarith

/-- At the unit charge and a share scale `𝔰 > 3/2`, the read-off of the mirrored law at `A`, at the
production `A → ⟨A⟩⟨A⟩`, is `3α·(1 + 2c)/(𝔰c)` with `c = 1/(𝔰 − 3/2)`. Here `0 ≤ α ≤ 3/4` and the
grammar is the mirrored skeleton. -/
theorem shareScaleReadOff_mirrorLaw_zero {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 4) {s : ℝ}
    (hs : 3 / 2 < s) :
    mirrorPair.shareScaleReadOff (fun _ _ => 1) s (mirrorLaw α) 0 0 =
      3 * α * (1 + 2 * (1 / (s - 3 / 2))) / (s * (1 / (s - 3 / 2))) := by
  rw [shareScaleReadOff_apply, prodChargeAtDiscounted_apply, Fin.sum_univ_two,
    discountedExpectedCharge_mirrorLaw h0 h1 1 hs, discountedExpectedCharge_mirrorLaw h0 h1 1 hs,
    show mirrorPair.n 0 = 3 from Fintype.card_fin 3]
  norm_num [mirrorLaw]

/-- **The dial's expected charges at a constant charge agree, the second eigenvalues do not.** Every
rule of the mirrored skeleton derives. For `α = 5/8` and `α = 7/10` the mirrored law is proper and
strictly positive, its spectral radius is `3/2` with the constant vector as right and left Perron
vector, and at the charge equal to any constant `g` on every production its discounted expected
charge is `g/(𝔰 − 3/2)` at both rules and every share scale `𝔰 > 3/2`. The other eigenvalue of the
mean matrix, on `(1, −1)`, is `1` at `α = 5/8` and `13/10` at `α = 7/10`, on either side of
`√(3/2)`; at the unit charge the read-off share vectors at `A` of the two laws differ at every share
scale `𝔰 > 3/2`.
-/
theorem dial_equal_secondEigenvalue_differs :
    mirrorPair.Productive ∧
    (∀ α ∈ ({5 / 8, 7 / 10} : Set ℝ),
      mirrorPair.IsProperLaw (mirrorLaw α) ∧ mirrorPair.IsPositiveLaw (mirrorLaw α) ∧
      (mirrorPair.meanMatrix (mirrorLaw α)).realRadius = 3 / 2 ∧
      mirrorPair.meanMatrix (mirrorLaw α) *ᵥ 1 = (3 / 2 : ℝ) • 1 ∧
      (1 : Fin 2 → ℝ) ᵥ* mirrorPair.meanMatrix (mirrorLaw α) = (3 / 2 : ℝ) • 1 ∧
      ∀ g 𝔰 : ℝ, 3 / 2 < 𝔰 → ∀ R,
        mirrorPair.discountedExpectedCharge (fun _ _ => g) (mirrorLaw α) 𝔰 R = g / (𝔰 - 3 / 2)) ∧
    mirrorPair.meanMatrix (mirrorLaw (5 / 8)) *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] ∧
    mirrorPair.meanMatrix (mirrorLaw (7 / 10)) *ᵥ ![1, -1] = (13 / 10 : ℝ) • ![1, -1] ∧
    (1 : ℝ) ^ 2 < 3 / 2 ∧ 3 / 2 < (13 / 10 : ℝ) ^ 2 ∧
    ∀ 𝔰 : ℝ, 3 / 2 < 𝔰 → mirrorPair.shareScaleReadOff (fun _ _ => 1) 𝔰 (mirrorLaw (5 / 8)) 0 ≠
      mirrorPair.shareScaleReadOff (fun _ _ => 1) 𝔰 (mirrorLaw (7 / 10)) 0 := by
  have hα : ∀ α ∈ ({5 / 8, 7 / 10} : Set ℝ), 0 < α ∧ α < 3 / 4 := by
    intro α hα
    rcases hα with rfl | rfl <;> norm_num
  refine ⟨mirrorPair_productive, fun α hα' => ?_,
    ?_, ?_, by norm_num, by norm_num, fun 𝔰 h𝔰 h => ?_⟩
  · obtain ⟨h0, h1⟩ := hα α hα'
    exact ⟨(isProperLaw_isPositiveLaw_mirrorLaw h0 h1).1,
      (isProperLaw_isPositiveLaw_mirrorLaw h0 h1).2, realRadius_mirrorLaw h0.le h1.le,
      (meanMatrix_mirrorLaw_mulVec_one α).1, (meanMatrix_mirrorLaw_mulVec_one α).2,
      fun g _ h𝔰 R => discountedExpectedCharge_mirrorLaw h0.le h1.le g h𝔰 R⟩
  · rw [meanMatrix_mirrorLaw_mulVec_alt]
    norm_num
  · rw [meanMatrix_mirrorLaw_mulVec_alt]
    norm_num
  · have h0 := congrFun h 0
    rw [shareScaleReadOff_mirrorLaw_zero (by norm_num) (by norm_num) h𝔰,
      shareScaleReadOff_mirrorLaw_zero (by norm_num) (by norm_num) h𝔰] at h0
    have hc : 0 < 1 / (𝔰 - 3 / 2) := by
      have : 0 < 𝔰 - 3 / 2 := by linarith
      positivity
    have hK : 0 < (1 + 2 * (1 / (𝔰 - 3 / 2))) / (𝔰 * (1 / (𝔰 - 3 / 2))) := by
      have : 0 < 𝔰 := by linarith
      positivity
    rw [mul_div_assoc, mul_div_assoc] at h0
    nlinarith

end SecondEigenvalueWitness

end PricedGrammars
