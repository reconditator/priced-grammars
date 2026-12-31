/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
public import PricedGrammars.Pricing.DirichletConductance
public import PricedGrammars.Pricing.ThomsonEquality
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedSolveAnalytic

/-!
# The matrices of Thomson's and Dirichlet's systems

The matrix of the energy system at the pricing output is the solver Jacobian, the derivative of
the charged operator at the solved charge. The matrix of the conductance system at the solved
policy `θ*` is `D⁻²·J·D²` with `D = diag(Γ̄)`. The solved policy is the descent law of the spine:
averaging its stop and descent probabilities against the spine's law of productions
`P(p|R)·Γ̄(p)/Γ̄(R)` gives the spine's killing rate and spine kernel.

## Main definitions

* `Skeleton.conductanceMatrix` — the matrix `K_θ(R,S) = Σ_p w_p·Σ_{i : S_i = S} θ_{p,i}²`, with `w_p
  = m_p/n_R`.
* `Skeleton.spineLaw` — the spine's law of productions `P(p|R)·Γ̄(p)/Γ̄(R)`.

## Main results

* `Skeleton.energyMatrix_pricingOutput_eq_tangentMap` — the energy matrix at the pricing output is
  the tangent map at the solved charge.
* `Skeleton.hasFDerivAt_chargedPhiAtShares_energyMatrix` — it is the derivative of the charged
  operator at the solved charge.
* `Skeleton.conductanceMatrix_solvedPolicy_apply`, `Skeleton.conductanceMatrix_solvedPolicy` —
  `K_{θ*} = diag(Γ)⁻²·J·diag(Γ)²` at any nonnegative fixed point `Γ`, with `J` the tangent map at
  `Γ` and `θ*` the solved policy there, entrywise and as a product of matrices.
* `Skeleton.conductanceStep_eq_matrix` — the conductance system is affine with matrix
  `conductanceMatrix`.
* `Skeleton.spineKernel_eq_sum_spineLaw_solvedPolicy`,
  `Skeleton.spineKilling_eq_sum_spineLaw_solvedPolicy` — the spine identification of `θ*`.

## Modeling decisions

* The matrix identities hold at positive charge and positive unnormalised shares, at any
  nonnegative fixed point; the spine identities are stated for a priced grammar, whose shares are
  normalised, and the entry-level identities behind them hold at unnormalised shares.
* The tangent map is the library's `Skeleton.tangentMap`, the Jacobian is `tangentMap` at the
  solved charge.

## Scope

Uniqueness of the optimal policy and the expectation form of the energy are not treated here.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

section Jacobian

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hΓ in
/-- **The matrix of the energy system at the pricing output is the solver Jacobian**: at a
nonnegative fixed point `Γ`, `E_P = tangentMap γ m Γ`. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem energyMatrix_pricingOutput_eq_tangentMap :
    G.energyMatrix (G.pricingOutput γ m Γ) m = G.tangentMap γ m Γ := by
  ext R S
  rw [energyMatrix_pricingOutput_apply hγ hm hΓ, tangentMap_apply, hΓ.2 R]

include hγ hm hΓ in
/-- **The energy matrix at the pricing output is the derivative of the charged operator** in the
state, at the nonnegative fixed point. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem hasFDerivAt_chargedPhiAtShares_energyMatrix :
    HasFDerivAt (fun y : V → ℝ => G.chargedPhiAtShares γ m y)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (G.energyMatrix (G.pricingOutput γ m Γ) m))) Γ := by
  rw [energyMatrix_pricingOutput_eq_tangentMap hγ hm hΓ]
  exact ChargedSolveAnalytic.hasFDerivAt_chargedPhiAtShares hγ hm hΓ.1

include hγ hm in
/-- At the from-zero solve, the energy matrix of the pricing output is the solver Jacobian. Here `G`
is productive, `γ` is a positive charge and `m` is a vector of unnormalised shares. -/
theorem energyMatrix_pricingOutput_chargedLfp (hG : G.Productive) :
    G.energyMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) m = G.solverJacobian γ m :=
  energyMatrix_pricingOutput_eq_tangentMap hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)

end Jacobian

section Conductance

variable (G)

/-- **The matrix of the conductance system** of a policy:
`K_θ(R,S) = Σ_p (m_p/n_R)·Σ_{occurrences i of S} θ_{p,i}²`. -/
noncomputable def conductanceMatrix [DecidableEq V] (θ : G.ConductancePolicy) (m : G.ProdFun) :
    Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p : G.Production R, m R p / (G.n R : ℝ) *
    ∑ o : (Σ T : V, Fin (G.mult R p T)), if o.1 = S then θ.step R p o ^ 2 else 0

variable {G}

/-- The conductance system is affine: `C ↦ b + K_θ·C`, with `b(R) = Σ_p w_p·θ_{p,0}²/γ(p)` and `w_p
= m_p/n_R`, at positive unnormalised shares. -/
theorem conductanceStep_eq_matrix [DecidableEq V] (hm : G.IsUnnormalizedShares m)
    (θ : G.ConductancePolicy) (C : V → ℝ≥0∞) (R : V) :
    G.conductanceStep θ γ m C R =
      ∑ p : G.Production R, ENNReal.ofReal (m R p / (G.n R : ℝ)) *
          ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
        ∑ S, ENNReal.ofReal (G.conductanceMatrix θ m R S) * C S := by
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hw : ∀ p : G.Production R, 0 ≤ m R p / (G.n R : ℝ) := fun p =>
    div_nonneg (hm R p).le hn.le
  have hite : ∀ (p : G.Production R) (S : V) (o : Σ T : V, Fin (G.mult R p T)),
      0 ≤ (if o.1 = S then θ.step R p o ^ 2 else 0) := fun p S o => by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hcol : ∀ (p : G.Production R) (S : V),
      ENNReal.ofReal (∑ o : (Σ T : V, Fin (G.mult R p T)),
        if o.1 = S then θ.step R p o ^ 2 else 0) =
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        if o.1 = S then ENNReal.ofReal (θ.step R p o ^ 2) else 0 := fun p S => by
    rw [ENNReal.ofReal_sum_of_nonneg fun o _ => hite p S o]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  have key : ∀ p : G.Production R,
      ∑ S, ENNReal.ofReal (m R p / (G.n R : ℝ)) *
        (∑ o : (Σ T : V, Fin (G.mult R p T)),
          if o.1 = S then ENNReal.ofReal (θ.step R p o ^ 2) else 0) * C S =
      ENNReal.ofReal (m R p / (G.n R : ℝ)) *
        ∑ o : (Σ T : V, Fin (G.mult R p T)), ENNReal.ofReal (θ.step R p o ^ 2) * C o.1 := by
    intro p
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [ite_mul]
  unfold conductanceStep conductanceMatrix
  simp only [Matrix.of_apply]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (hw p) (Finset.sum_nonneg fun o _ => hite p _ o),
    ENNReal.ofReal_mul (hw _), hcol, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [key, mul_add, Finset.sum_add_distrib]

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hΓ in
/-- **The matrix of the conductance system at `θ*` is `D⁻²·J·D²`**, entrywise, with `D = diag(Γ)`
and `J` the tangent map at `Γ`. Here `Γ` is a nonnegative fixed point of the charged operator at `γ`
and `m`, `γ` is a positive charge and `m` is a vector of unnormalised shares. -/
theorem conductanceMatrix_solvedPolicy_apply [DecidableEq V] (R S : V) :
    G.conductanceMatrix (solvedPolicy γ hγ hΓ) m R S =
      (Γ R ^ 2)⁻¹ * G.tangentMap γ m Γ R S * Γ S ^ 2 := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  have hΓR := (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R).ne'
  have hsum : ∀ p : G.Production R,
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        (if o.1 = S then (solvedPolicy γ hγ hΓ).step R p o ^ 2 else 0) =
      (G.mult R p S : ℝ) * (Γ S / G.prodCharge γ Γ p) ^ 2 := by
    intro p
    rw [Fintype.sum_sigma]
    simp only [solvedPolicy]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  unfold conductanceMatrix
  simp only [Matrix.of_apply, tangentMap_apply, hΓ.2 R]
  calc _ = ∑ p : G.Production R, (Γ R ^ 2)⁻¹ * (Γ R ^ 2 / (G.n R : ℝ) *
        (m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2)) * Γ S ^ 2 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hsum p]
        have := (solved_prodCharge_pos hγ hΓ p).ne'
        field_simp
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]

include hγ hm hΓ in
/-- **`K_{θ*} = diag(Γ)⁻²·J·diag(Γ)²`** as a product of matrices. Here `Γ` is a nonnegative fixed
point of the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a vector of
unnormalised shares. -/
theorem conductanceMatrix_solvedPolicy [DecidableEq V] :
    G.conductanceMatrix (solvedPolicy γ hγ hΓ) m =
      Matrix.diagonal (fun R => (Γ R ^ 2)⁻¹) * G.tangentMap γ m Γ *
        Matrix.diagonal (fun S => Γ S ^ 2) := by
  ext R S
  rw [conductanceMatrix_solvedPolicy_apply hγ hm hΓ, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

end Conductance

section Spine

/-- **The spine's law of productions** at a rule: `P(p|R)·Γ̄(p)/Γ̄(R)`, where `Γ̄(p)` is the
production charge at the state `Γ`. JUNK VALUE: `0` where `Γ̄(R) = 0`. -/
noncomputable def spineLaw (γ m : G.ProdFun) (Γ : V → ℝ) (R : V) (p : G.Production R) : ℝ :=
  G.pricingOutput γ m Γ R p * G.prodCharge γ Γ p / Γ R

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
  {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)

include hγ hm hΓ in
/-- The spine's law of productions is the normalised share `m_p/n_R`. Here `γ` is a positive charge,
`m` is a vector of unnormalised shares and `Γ` is a nonnegative fixed point of the charged operator
at `γ` and `m`. -/
theorem spineLaw_eq (R : V) (p : G.Production R) :
    spineLaw γ m Γ R p = m R p / (G.n R : ℝ) := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  have hΓR := (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R).ne'
  have := (solved_prodCharge_pos hγ hΓ p).ne'
  simp only [spineLaw, pricingOutput_apply]
  field_simp

include hγ hΓ in
/-- The probabilities of descent averaged against the spine's law, entrywise:
`Σ_p spineLaw·Σ_{i : S_i = S} θ*_{p,i} = M(R,S)·Γ(S)/Γ(R)`, with `M` the mean matrix of the pricing
output at `Γ`. Here `γ` is a positive charge and `Γ` is a nonnegative fixed point of the charged
operator at `γ` and shares `m`. -/
theorem sum_spineLaw_step_solvedPolicy [DecidableEq V] (R S : V) :
    ∑ p : G.Production R, spineLaw γ m Γ R p *
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        (if o.1 = S then (solvedPolicy γ hγ hΓ).step R p o else 0) =
    G.meanMat γ m Γ R S * Γ S / Γ R := by
  have hsum : ∀ p : G.Production R,
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        (if o.1 = S then (solvedPolicy γ hγ hΓ).step R p o else 0) =
      (G.mult R p S : ℝ) * (Γ S / G.prodCharge γ Γ p) := by
    intro p
    rw [Fintype.sum_sigma]
    simp only [solvedPolicy]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · simp
  simp only [hsum, meanMat_apply, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := (solved_prodCharge_pos hγ hΓ p).ne'
  by_cases hR : Γ R = 0
  · simp [spineLaw, hR]
  · simp only [spineLaw, pricingOutput_apply]
    field_simp

include hγ hΓ in
/-- The probabilities of stopping averaged against the spine's law: `Σ_p spineLaw·θ*_{p,0}` is the
charge per node of the pricing output at `Γ` over `Γ(R)`. Here `γ` is a positive charge and `Γ` is a
nonnegative fixed point of the charged operator at `γ` and shares `m`. -/
theorem sum_spineLaw_stop_solvedPolicy (R : V) :
    ∑ p : G.Production R, spineLaw γ m Γ R p * (solvedPolicy γ hγ hΓ).stop R p =
      G.chargePerNodeOfOutput γ m Γ R / Γ R := by
  simp only [chargePerNodeOfOutput_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have := (solved_prodCharge_pos hγ hΓ p).ne'
  by_cases hR : Γ R = 0
  · simp [spineLaw, hR]
  · simp only [spineLaw, solvedPolicy]
    field_simp

/-- **The spine kernel is the spine-law average of the descent probability of `θ*`**, for a priced
grammar. -/
theorem spineKernel_eq_sum_spineLaw_solvedPolicy [DecidableEq V] (P : G.PricedGrammar) (R S : V) :
    P.spineKernel R S = ∑ p : G.Production R, spineLaw P.charge P.shares P.solvedCharge R p *
      ∑ o : (Σ T : V, Fin (G.mult R p T)),
        (if o.1 = S then
          (solvedPolicy P.charge P.charge_pos P.isFixedPoint).step R p o else 0) := by
  rw [sum_spineLaw_step_solvedPolicy P.charge_pos P.isFixedPoint]
  rfl

/-- **The spine's killing rate is the spine-law average of the stop probability of `θ*`**, for a
priced grammar. -/
theorem spineKilling_eq_sum_spineLaw_solvedPolicy (P : G.PricedGrammar) (R : V) :
    P.spineKilling R = ∑ p : G.Production R, spineLaw P.charge P.shares P.solvedCharge R p *
      (solvedPolicy P.charge P.charge_pos P.isFixedPoint).stop R p := by
  rw [sum_spineLaw_stop_solvedPolicy P.charge_pos P.isFixedPoint]
  rfl

/-- The spine's law of productions of a priced grammar sums to one at every rule. -/
theorem sum_spineLaw_eq_one (P : G.PricedGrammar) (R : V) :
    ∑ p : G.Production R, spineLaw P.charge P.shares P.solvedCharge R p = 1 := by
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  simp_rw [spineLaw_eq P.charge_pos P.isShareVector.1 P.isFixedPoint, ← Finset.sum_div,
    P.isShareVector.2 R]
  exact div_self hn

end Spine

end Skeleton

end PricedGrammars
