/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.NonnegMatrix.WeightNorm
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# Certificates for the charged operator at shares: residual audits, and the bracket of a scheduled
  run from zero

A state proposed by any means at all can be audited by one application of the operator: its residual
`e_z = z − Φ_{γ,m}(z)` bounds its distance to the fixed point. This module proves that audit at a
general charge and general unnormalised shares. The engine is a single comparison between two
nonnegative states, obtained from the tangent map at the second one: exactness on its own base point
and domination of the operator everywhere give `a − b ≤ e_a − e_b + D_b·(a − b)`, and the
nonnegative resolvent of a subcritical `1 − D_b` turns that into `a − b ≤ (1 − D_b)⁻¹·(e_a − e_b)`.
Taking the base point to be the fixed point gives the certificate at every trial state; taking it to
be a trial state and the other point to be the fixed point gives the matching lower certificate. The
resolvent cap at a supersolution then converts the matrix bound into two scalar bounds: a
rule-by-rule bound by the largest residual entry, and a bound of the error in the solved-charge
norm by the residual in the solved-charge norm, both with the factor `1/γ_min` of the least
charge.

The lower certificate applies, in particular, along a scheduled iteration of `Φ_{γ,m}` started at
the zero state. Such a run never overshoots: the zero state is a subsolution, and one scheduled
step from a subsolution is again a subsolution, so every visited state lies below the fixed point
`Γ̄`. Where the tangent map at a visited state `y` is subcritical, the tangent (Newton–policy) step
`y⁺` at `y` overshoots `Γ̄` and is itself a supersolution, so the run brackets the fixed point
between two computed vectors `y ≤ Γ̄ ≤ y⁺`, with the certified gap
`Γ̄ − y ≤ (1 − D_y)⁻¹·(Φ_{γ,m}(y) − y)`. Where the tangent map is not subcritical the bracket is
not asserted.

## Main results

### Residual certificates

* `Skeleton.sub_le_residual_sub_add_tangentMap_mulVec` — the tangent comparison of two
  nonnegative states.
* `Skeleton.sub_le_inv_one_sub_tangentMap_mulVec_residual_sub` — its resolvent form.
* `Skeleton.sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual` — the certificate at
  the fixed point: `x − Γ̄ ≤ (1 − D_{Γ̄})⁻¹·e_x` at every trial state.
* `Skeleton.fixedPoint_sub_le_inv_one_sub_tangentMap_mulVec_gap` — the lower certificate at
  a trial state with subcritical tangent map: `Γ̄ − y ≤ (1 − D_y)⁻¹·(Φ_{γ,m}(y) − y)`.
* `Skeleton.sub_fixedPoint_le_div_leastCharge_mul_vectorMax_residual` — at a
  supersolution,
  `x(R) − Γ̄(R) ≤ (Γ̄(R)/γ_min)·max_S e_x(S)`.
* `Skeleton.errorNorm_le_vectorMax_div_leastCharge_mul_weightedSupNorm_residual` —
  at a supersolution,
  `‖x − Γ̄‖_{Γ̄} ≤ (max_R Γ̄(R)/γ_min)·‖e_x‖_{Γ̄}`.

### The bracket of a scheduled run from zero

* `Skeleton.isSubsolution_chargedIter_zero` — every state of a scheduled run from the zero
  state is a subsolution, at every schedule and every time.
* `Skeleton.newtonBracket_chargedIter_zero` — where the tangent map at the visited state is
  subcritical, the run brackets the fixed point: the state lies below `Γ̄`, the tangent step lies
  above `Γ̄` and is a supersolution, and the gap to `Γ̄` is bounded by the resolvent applied to the
  one-step increment.

## Modeling decisions

* **Everything is at a general charge and general unnormalised shares**, never at the step charge or
  at equal shares; the hypotheses are a positive charge, positive unnormalised shares (a share
  vector only where the least charge is named) and nonnegativity of the states.
* **The reference is a hypothesised nonnegative fixed point**, not the from-zero solve, so no junk
  value of a solver enters any statement.
* **Subcriticality is supplied, never assumed silently.** At the fixed point it comes from the
  margin at a supersolution; at a trial state, and in particular at the states of a run from below
  (subsolutions, where it may fail), it is an explicit hypothesis, and the lower certificate and
  the bracket abstain without it.
* **The inverse is Mathlib's matrix inverse**, with a junk value at a singular matrix; the
  subcriticality hypothesis rules the junk value out wherever the statements use it.
* **The scalar bounds are stated with the norms** `Real.vectorMax`,
  `Matrix.weightedSupNorm` and
  `errorNorm`, and the
  constant is the least charge, so the certificate reads in the same units as the solver's error
  statements.
* **The schedule is arbitrary and unconstrained.** Bracketing is a statement about each individual
  visited state, not about the limit of the run, so no fairness hypothesis appears; fairness is
  what turns the bracket into convergence, and that is a separate statement.
* **Unnormalised shares are never normalised**: no share row or probability row is formed or edited
  here.

## Scope

* The certificates are one-sided: an upper bound of `x − Γ̄` from a residual and an upper bound of
  `Γ̄ − y` from the gap `Φ_{γ,m}(y) − y`, not a two-sided enclosure at one state; the bracket of a
  run is two-sided only through two different vectors `y` and `y⁺`.
* Nothing here computes the residual, bounds it in terms of the iteration that produced the
  state, or gives a rate for the error or for the bracket's width; and the solved-charge-norm
  bound is proved at a supersolution, where the error has a sign, not at an arbitrary trial state.
* Nothing here bounds how long a run must go before its tangent map becomes subcritical, or says
  that it ever does, and nothing exhibits a visited state whose tangent map is not subcritical.
* No start state other than the zero state, and no inexact evaluation of the operator or of the
  step, is treated.

## Tags

residual certificate, tangent map, resolvent, solved-charge norm, least charge,
scheduled iteration, subsolution, bracket, Newton step, supersolution, spectral radius
-/

@[expose] public section
section Skeleton

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### The tangent comparison of two states -/

/-- **The residual comparison between two nonnegative states**: the affine tangent map at `b` is
exact on `b` and dominates the operator at `a`, so `a − b ≤ e_a − e_b + D_b·(a − b)` entrywise, with
`e_z = z − Φ_{γ,m}(z)`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem sub_le_residual_sub_add_tangentMap_mulVec (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {a b : V → ℝ} (ha : ∀ S, 0 ≤ a S) (hb : ∀ S, 0 ≤ b S) (R : V) :
    a R - b R ≤ G.residual γ m a R - G.residual γ m b R + (G.tangentMap γ m b *ᵥ (a - b)) R := by
  have hsplit : (G.tangentMap γ m b *ᵥ (a - b)) R
      = (G.tangentMap γ m b *ᵥ a) R - (G.tangentMap γ m b *ᵥ b) R := by
    rw [Matrix.mulVec_sub]
    rfl
  have hself : (G.tangentMap γ m b *ᵥ b) R = G.chargedPhiAtShares γ m b R
      - G.tangentConst γ m b R :=
    by rw [tangentMap_mulVec_eq_sub, Pi.sub_apply]
  have henv : G.chargedPhiAtShares γ m a R
      ≤ G.tangentConst γ m b R + (G.tangentMap γ m b *ᵥ a) R := by
    have h := chargedPhiAtShares_le_tangentAffine hγ hm hb ha R
    rwa [tangentAffine_eq, Pi.add_apply] at h
  simp only [residual_apply]
  rw [hsplit, hself]
  linarith

section Resolvent

variable [DecidableEq V]

/-- **The residual certificate between two nonnegative states**: where the tangent map at `b` is
subcritical, `a − b ≤ (1 − D_b)⁻¹·(e_a − e_b)` entrywise. Here `γ` is a positive charge and `m`
unnormalised shares. -/
theorem sub_le_inv_one_sub_tangentMap_mulVec_residual_sub (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {a b : V → ℝ} (ha : ∀ S, 0 ≤ a S) (hb : ∀ S, 0 ≤ b S)
    (hρ : Matrix.realRadius (G.tangentMap γ m b) < 1) (R : V) :
    a R - b R ≤ ((1 - G.tangentMap γ m b)⁻¹ *ᵥ (G.residual γ m a - G.residual γ m b)) R := by
  have hnn : ∀ i j, 0 ≤ G.tangentMap γ m b i j := fun i j =>
    ChargedSolveAnalytic.tangentMap_nonneg (fun T q => (hm T q).le) b i j
  exact Matrix.le_inv_one_sub_mulVec_of_le_add_mulVec (M := G.tangentMap γ m b)
    (d := G.residual γ m a - G.residual γ m b) (z := a - b) hnn hρ
    (fun i => sub_le_residual_sub_add_tangentMap_mulVec hγ hm ha hb i) R

/-! ### The certificate at the fixed point -/

/-- **The residual certificate at the fixed point**: at every trial state `x`, `x − Γ ≤ (1 −
D_Γ)⁻¹·e_x` entrywise. Here `γ` is a positive charge, `m` unnormalised shares, and the fixed point
`Γ` and the trial state `x` are nonnegative. -/
theorem sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    x R - Γ R ≤ ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ G.residual γ m x) R := by
  have hres : G.residual γ m x - G.residual γ m Γ = G.residual γ m x := by
    funext S
    simp only [Pi.sub_apply, residual_apply, hΓ.2 S, sub_self, sub_zero]
  have hρ : Matrix.realRadius (G.tangentMap γ m Γ) < 1 :=
    realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hΓ.isSupersolution
  have h := sub_le_inv_one_sub_tangentMap_mulVec_residual_sub hγ hm hx hΓ.1 hρ R
  rwa [hres] at h

/-- **The gap certificate at a trial state**: where the tangent map at a nonnegative state `y` is
subcritical, `Γ − y ≤ (1 − D_y)⁻¹·(Φ_{γ,m}(y) − y)` entrywise. Here `Γ` is a nonnegative fixed point
of `Φ_{γ,m}`, `γ` is a positive charge and `m` is a vector of unnormalised shares. -/
theorem fixedPoint_sub_le_inv_one_sub_tangentMap_mulVec_gap (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {y : V
        → ℝ}
    (hy : ∀ S, 0 ≤ y S) (hρ : Matrix.realRadius (G.tangentMap γ m y) < 1) (R : V) :
    Γ R - y R ≤ ((1 - G.tangentMap γ m y)⁻¹ *ᵥ (G.chargedPhiAtShares γ m y - y)) R := by
  have hres : G.residual γ m Γ - G.residual γ m y = G.chargedPhiAtShares γ m y - y := by
    funext S
    simp only [Pi.sub_apply, residual_apply, hΓ.2 S]
    ring
  have h := sub_le_inv_one_sub_tangentMap_mulVec_residual_sub hγ hm hΓ.1 hy hρ R
  rwa [hres] at h

end Resolvent

/-! ### The scalar certificates at a supersolution -/

/-- **The residual certificate in max form**: at a supersolution `x`, `x(R) − Γ(R) ≤
(Γ(R)/γ_min)·max_S e_x(S)`, with `γ_min` the least charge. Here `Γ` is a nonnegative fixed point of
the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a share vector. -/
theorem sub_fixedPoint_le_div_leastCharge_mul_vectorMax_residual [Nonempty ((R : V) ×
    G.Production R)]
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (R : V) :
    x R - Γ R ≤ Γ R / G.leastCharge γ * Real.vectorMax (G.residual γ m x) := by
  classical
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hρ : Matrix.realRadius (G.tangentMap γ m Γ) < 1 :=
    realRadius_tangentMap_lt_one_of_isSupersolution hγ hm.1 hΓ.isSupersolution
  have hinv : ∀ i j, 0 ≤ (1 - G.tangentMap γ m Γ)⁻¹ i j := fun i j =>
    inv_one_sub_tangentMap_nonneg hm.1 hρ i j
  have hres0 : ∀ S, 0 ≤ G.residual γ m x S := fun S => by
    rw [residual_apply]
    linarith [hx.2 S]
  have hresmax : ∀ S, G.residual γ m x S ≤ Real.vectorMax (G.residual γ m x) := fun S =>
    le_ciSup (Finite.bddAbove_range _) S
  have hmax0 : 0 ≤ Real.vectorMax (G.residual γ m x) :=
    le_trans (hres0 (Classical.arbitrary V)) (hresmax _)
  have hstep := sub_fixedPoint_le_inv_one_sub_tangentMap_mulVec_residual hγ hm.1 hΓ hx.1 R
  have hcap := inv_one_sub_tangentMap_mulVec_one_le hγ hm hΓ.isSupersolution R
  have hbound : ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ G.residual γ m x) R
      ≤ Real.vectorMax (G.residual γ m x) * ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ fun _ => (1 : ℝ))
          R
          := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    calc (1 - G.tangentMap γ m Γ)⁻¹ R S * G.residual γ m x S
        ≤ (1 - G.tangentMap γ m Γ)⁻¹ R S * Real.vectorMax (G.residual γ m x) :=
          mul_le_mul_of_nonneg_left (hresmax S) (hinv R S)
      _ = Real.vectorMax (G.residual γ m x) * ((1 - G.tangentMap γ m Γ)⁻¹ R S * 1) := by
          ring
  have hfinal : Real.vectorMax (G.residual γ m x) * ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ fun _
      => (1 :
      ℝ)) R
      ≤ Real.vectorMax (G.residual γ m x) * (Γ R / G.leastCharge γ) :=
    mul_le_mul_of_nonneg_left hcap hmax0
  have hcomm : Real.vectorMax (G.residual γ m x) * (Γ R / G.leastCharge γ)
      = Γ R / G.leastCharge γ * Real.vectorMax (G.residual γ m x) := mul_comm _ _
  linarith

/-- **The residual certificate in the solved-charge norm**: at a supersolution `x`, `‖x − Γ‖_Γ ≤
(max_R Γ(R)/γ_min)·‖e_x‖_Γ`, with `γ_min` the least charge. Here `Γ` is a nonnegative fixed point of
the charged operator at `γ` and `m`, `γ` is a positive charge and `m` is a share vector. -/
theorem errorNorm_le_vectorMax_div_leastCharge_mul_weightedSupNorm_residual
    [Nonempty ((R : V) × G.Production R)] (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) :
    errorNorm Γ x ≤ Real.vectorMax Γ / G.leastCharge γ * Matrix.weightedSupNorm Γ
        (G.residual γ m x)
        := by
  classical
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hΓpos : ∀ R, 0 < Γ R := fun R =>
    pos_of_isSupersolution hγ hm.1 hΓ.isSupersolution R
  have hΓmax : ∀ R, Γ R ≤ Real.vectorMax Γ := fun R => le_ciSup (Finite.bddAbove_range Γ) R
  have hΓmax0 : 0 ≤ Real.vectorMax Γ := le_trans (hΓpos (Classical.arbitrary V)).le (hΓmax
      _)
  have hwn0 : 0 ≤ Matrix.weightedSupNorm Γ (G.residual γ m x) := Matrix.weightedSupNorm_nonneg
      _ _
  have hμ : 0 ≤ Real.vectorMax Γ / G.leastCharge γ * Matrix.weightedSupNorm Γ (G.residual
      γ m x) :=
    mul_nonneg (div_nonneg hΓmax0 hc.le) hwn0
  rw [errorNorm_eq, Matrix.weightedSupNorm_le_iff hΓpos hμ]
  intro R
  have hΓx : Γ R ≤ x R :=
    ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hΓ.isSubsolution hx R
  have habs : |errorVec Γ x R| = x R - Γ R := by
    rw [errorVec_apply, abs_of_nonneg (by linarith)]
  have hres_le : ∀ S, G.residual γ m x S ≤ Matrix.weightedSupNorm Γ (G.residual γ m x)
      * Real.vectorMax Γ := fun S =>
    le_trans (le_trans (le_abs_self _) (Matrix.abs_le_weightedSupNorm_mul Γ (G.residual γ m x)
        (hΓpos
        S)))
      (mul_le_mul_of_nonneg_left (hΓmax S) hwn0)
  have hmax_le : Real.vectorMax (G.residual γ m x) ≤ Matrix.weightedSupNorm Γ (G.residual
      γ m x)
      * Real.vectorMax Γ :=
    ciSup_le hres_le
  have hΓc : 0 ≤ Γ R / G.leastCharge γ := div_nonneg (hΓpos R).le hc.le
  rw [habs]
  calc x R - Γ R ≤ Γ R / G.leastCharge γ * Real.vectorMax (G.residual γ m x) :=
        sub_fixedPoint_le_div_leastCharge_mul_vectorMax_residual hγ hm hΓ hx R
    _ ≤ Γ R / G.leastCharge γ * (Matrix.weightedSupNorm Γ (G.residual γ m x)
        * Real.vectorMax Γ) :=
        mul_le_mul_of_nonneg_left hmax_le hΓc
    _ = Real.vectorMax Γ / G.leastCharge γ * Matrix.weightedSupNorm Γ (G.residual γ m x)
        * Γ R :=
          by ring

end Skeleton

end PricedGrammars

end Skeleton

section RunBracketFromZero

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

/-- **Every state of a scheduled run from the zero state is a subsolution**, at every schedule and
every time. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem isSubsolution_chargedIter_zero (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (U : ℕ → Finset V) (t : ℕ) : G.IsSubsolution γ m (G.chargedIter γ m U 0 t) :=
  ChargedSolveBracket.isSubsolution_chargedIter hγ hm
    (ChargedSolveBracket.isSubsolution_zero (fun R p => (hγ R p).le) (fun R p => (hm R p).le)) U t

/-- **A run from the zero state brackets the fixed point at every state whose tangent map is
subcritical**: the state lies below `Γ`, the tangent step lies above `Γ` and is a supersolution, and
the gap between `Γ` and the state is bounded by the resolvent of the tangent map applied to the
one-step increment `Φ_{γ,m}(y) − y`. Here `γ` is a positive charge, `m` is unnormalised shares and
the fixed point `Γ` is nonnegative. -/
theorem newtonBracket_chargedIter_zero (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (U : ℕ → Finset V) (t : ℕ)
    (hρ : Matrix.realRadius (G.tangentMap γ m (G.chargedIter γ m U 0 t)) < 1) :
    (∀ R, G.chargedIter γ m U 0 t R ≤ Γ R) ∧
      (∀ R, Γ R ≤ G.newtonStep γ m (G.chargedIter γ m U 0 t) R) ∧
      G.IsSupersolution γ m (G.newtonStep γ m (G.chargedIter γ m U 0 t)) ∧
      ∀ R, Γ R - G.chargedIter γ m U 0 t R ≤
        ((1 - G.tangentMap γ m (G.chargedIter γ m U 0 t))⁻¹ *ᵥ
          (G.chargedPhiAtShares γ m (G.chargedIter γ m U 0 t) - G.chargedIter γ m U 0 t)) R := by
  have hsub := isSubsolution_chargedIter_zero hγ hm U t
  exact ⟨fun R => ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm hsub
      hΓ.isSupersolution R,
    fun R => le_newtonStep hγ hm hΓ hsub.1 hρ R,
    isSupersolution_newtonStep hγ hm hΓ hsub.1 hρ,
    fun R => fixedPoint_sub_le_inv_one_sub_tangentMap_mulVec_gap hγ hm hΓ hsub.1 hρ R⟩

end Skeleton

end PricedGrammars

end RunBracketFromZero
