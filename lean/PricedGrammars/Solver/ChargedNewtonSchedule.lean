/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.ChargedOperator.StepAtSharesPersistence
public import PricedGrammars.Classical.Order.TsumMax
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Calculus.QuadraticPhase
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.ChargedOneBitEnvelope

/-!
# The schedule of the tangent iteration at a general charge and general shares, and its start at the
  structural bound

Iterating the tangent step from a supersolution `x₀` above the nonnegative fixed point `Γ̄` produces
a sequence of errors `ξ^rel_{∞,j} = ‖x_j − Γ̄‖_{Γ̄}` obeying the per-step law
`ξ^rel_{∞,j+1} ≤ (ξ^rel_{∞,j})²/(2ξ^rel_{∞,j} + 1)`. In the reciprocal coordinate that law is
repeated squaring, so the whole trajectory is dominated by the closed form
`((1 + 1/ξ^rel_{∞,0})^{2^j} − 1)⁻¹`, and the number of steps needed to reach a tolerance `ε` is the
count `⌈log₂(ln(1 + 1/ε)/ln(1 + 1/ξ^rel_{∞,0}))⌉`. Both statements hold at a general positive charge
and general positive unnormalised shares, including the degenerate start `ξ^rel_{∞,0} = 0` (the
trial state is already the fixed point), where the closed form and the count are both `0`.

The module then makes the start explicit. The structural bound `bnd_{γ,m}` is a supersolution built
by descending the productive depth `Skeleton.depth` of the skeleton (the stage at which the
productivity iteration admits a rule): at every rule it prices one witness production, whose
references are admitted strictly earlier. Descending the productive depth gives
`bnd_{γ,m}(R) ≤ γ_max·(n_max(1 + |c|_max)/m_min)^{depth_max}` at every rule, an explicit constant in
the skeleton's shape (largest out-degree, largest total reference multiplicity, smallest
unnormalised share, largest productive depth) and the largest charge. Comparing with the
solved-charge floor `γ_min ≤ Γ̄` gives `‖y − Γ̄‖_{Γ̄} ≤ max_R y(R)/γ_min` at every supersolution
`y`. Together they bound the start error at the structural bound by an explicit constant, and the
step count turns that constant into an explicit number of steps: a quantity linear in the productive
depth and doubly logarithmic in the tolerance.

## Main results

### The trajectory and the step count

* `Skeleton.errorNorm_newtonIter_le_inv_pow` — the closed-form envelope
  `ξ^rel_{∞,j} ≤ ((1 + 1/ξ^rel_{∞,0})^{2^j} − 1)⁻¹`, valid at every start including
  `ξ^rel_{∞,0} = 0`.
* `Skeleton.errorNorm_newtonIter_le_of_stepCount_le` — the tolerance is reached at every
  index past the count.

### The start at the structural bound (at a share vector, productive skeleton)

* `Skeleton.structuralBound_le_maxCharge_mul_pow` — the closed estimate, graded by productive depth,
  on the structural bound.
* `Skeleton.errorNorm_le_vectorMax_div_leastCharge`,
  `Skeleton.errorNorm_structuralBound_le_vectorMax_div_leastCharge` — the start error
  of any
  supersolution, and of the structural bound, is at most its largest entry divided by the least
  charge.
* `Skeleton.vectorMax_structuralBound_div_leastCharge_le` — the two combined at the
  structural
  bound.
* `Skeleton.errorNorm_newtonIter_structuralBound_le` — from the structural start, a tolerance
  `0 < ε ≤ 1/2` is reached at every index past the explicit count.

## Modeling decisions

* **The degenerate start is carried, not excluded.** A trial state equal to the fixed point has
  error `0`; with Lean's `a / 0 = 0` the closed form reads `0` there and the count reads `0`, and
  both statements hold as written, so no positivity side condition appears in the hypotheses.
* **The trajectory and the step count are at a general charge and general positive unnormalised
  shares**, with the reference a hypothesised nonnegative fixed point and the start a supersolution;
  no statement specialises the charge.
* **The structural estimate is stated at a share vector**, since the normalisation
  `Σ_p m_p = n_R` is what makes the smallest unnormalised share at most `1`, hence the base of the
  geometric factor at least `1`.
* **Every rule carries a production** (and, for the structural start, the skeleton is
  productive), which is what makes the solved charge positive, the weighted norm faithful and
  gives every rule a witness production.
* **The base of the geometric factor is written as it stands**, `n_max(1 + |c|_max)/m_min`; no
  attempt is made to sharpen the `1 +` or to replace `n_max` by a per-rule degree.
* **Unnormalised shares are never normalised**: the share vector enters through its normalisation
  only, and no share row or output row is formed or edited.

## Scope

* Only upper envelopes are proved: no matching lower bound on `ξ^rel_{∞,j}`, no claim that the
  count is attained, and nothing shows that the structural bound actually grows geometrically in
  the productive depth. The per-step law is the graded cap proved elsewhere; nothing here improves
  it.
* The structural estimate is crude in the charge (one global maximum) and in the shape (one global
  degree and one global multiplicity).
* The cost of one step (a linear solve) is not modelled, and nothing is said about inexact inner
  solves, damped steps, or starts that are not supersolutions (in particular starts below the
  fixed point).

## Tags

tangent iteration, quadratic convergence, majorant, iteration count, error norm, structural bound,
productive depth, least charge, start error, step count
-/

@[expose] public section
section TangentSchedule

namespace PricedGrammars

/-! ### The count at a degenerate start -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The trajectory of the tangent iteration -/

/-- **The closed-form envelope of the tangent iteration.** From a supersolution `x`, against a fixed
point `Γ`, the error after `j` steps is at most `((1 + 1/ξ^rel_{∞,0})^{2^j} − 1)⁻¹`, where
`ξ^rel_{∞,0}` is the error at the start. Here `γ` is a positive charge, `m` is a vector of
unnormalised shares and the fixed point `Γ` is nonnegative. -/
theorem errorNorm_newtonIter_le_inv_pow {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) (j : ℕ) :
    errorNorm Γ (G.newtonIter γ m x j)
      ≤ ((1 + 1 / errorNorm Γ x) ^ (2 ^ j) - 1)⁻¹ := by
  have hnn : ∀ k, 0 ≤ errorNorm Γ (G.newtonIter γ m x k) := fun k
      => Matrix.weightedSupNorm_nonneg _ _
  have hstep : ∀ k, errorNorm Γ (G.newtonIter γ m x (k + 1))
      ≤ Real.quadStep (errorNorm Γ (G.newtonIter γ m x k)) := by
    intro k
    rw [newtonIter_succ]
    exact (errorNorm_newtonStep_le_and_le_min hγ hm hΓ
      (isSupersolution_newtonIter hγ hm hΓ hx k)).1
  rcases eq_or_lt_of_le (hnn 0) with h0 | h0
  · -- the start is already the fixed point: every error vanishes and so does the bound
    have hvan : ∀ k, errorNorm Γ (G.newtonIter γ m x k) = 0 := by
      intro k
      induction k with
      | zero => exact h0.symm
      | succ k ih =>
          refine le_antisymm ?_ (hnn (k + 1))
          have := hstep k
          rwa [ih, Real.quadStep, show (0 : ℝ) ^ 2 / (2 * 0 + 1) = 0 by norm_num] at this
    have hx0 : errorNorm Γ x = 0 := (hvan 0).symm ▸ rfl
    rw [hvan j, hx0]
    norm_num
  · have hmaj := Real.le_quadMajorant hnn h0 hstep j
    rwa [Real.quadMajorant, one_div] at hmaj

/-- **The tolerance is reached past the step count.** From a supersolution `x`, every index at least
`stepCount ξ^rel_{∞,0} ε` has error at most `ε`. Here `Γ` is a nonnegative fixed point of the
charged operator at `γ` and `m`, `γ` is a positive charge, `m` is a vector of unnormalised shares
and `ε` is positive. -/
theorem errorNorm_newtonIter_le_of_stepCount_le {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) {ε : ℝ}
    (hε : 0 < ε) {j : ℕ} (hj : stepCount (errorNorm Γ x) ε ≤ j) :
    errorNorm Γ (G.newtonIter γ m x j) ≤ ε := by
  have hnn : ∀ k, 0 ≤ errorNorm Γ (G.newtonIter γ m x k) := fun k
      => Matrix.weightedSupNorm_nonneg _ _
  rcases eq_or_lt_of_le (hnn 0) with h0 | h0
  · have hbound := errorNorm_newtonIter_le_inv_pow hγ hm hΓ hx j
    have hx0 : errorNorm Γ x = 0 := (h0).symm
    rw [hx0] at hbound
    norm_num at hbound
    linarith [hbound, hε]
  · have hmaj : errorNorm Γ (G.newtonIter γ m x j) ≤ Real.quadMajorant (errorNorm Γ x) j := by
      have h := errorNorm_newtonIter_le_inv_pow hγ hm hΓ hx j
      rwa [Real.quadMajorant, one_div]
    exact hmaj.trans (Real.quadMajorant_le_of_ceil_le h0 hε hj)

end Skeleton

end PricedGrammars

end TangentSchedule

section StructuralStart

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The structural bound in closed form -/

/-- **The structural bound is at most a geometric factor in the productive depth.** At a positive
charge and a share vector, on a productive skeleton,
`bnd_{γ,m}(R) ≤ γ_max·(n_max(1 + |c|_max)/m_min)^{depth_max}`. Here `bnd_{γ,m}` is the structural
bound, `γ_max` the largest charge, `n_max` the largest number of productions of a rule, `|c|_max`
the largest number of references of a production, `m_min` the smallest share and the exponent the
largest productive depth, `G.depthMax`. -/
theorem structuralBound_le_maxCharge_mul_pow {γ m : G.ProdFun}
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R : V) :
    G.structuralBound γ m R
      ≤ G.maxCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax := by
  have hminpos : 0 < G.minMult m := G.minMult_pos m hm.1
  have hApos : 0 < G.maxCharge γ := lt_of_lt_of_le (hγ R (G.witnessProduction hG R))
    (G.le_maxCharge γ R (G.witnessProduction hG R))
  -- the smallest unnormalised share is at most one, because the shares at a rule sum to its degree
  have hminle : G.minMult m ≤ 1 := by
    have hnR : (0 : ℝ) < (G.n R : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
    have hconst : ∑ _p : G.Production R, G.minMult m = (G.n R : ℝ) * G.minMult m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have hle : (G.n R : ℝ) * G.minMult m ≤ (G.n R : ℝ) := by
      rw [← hconst, ← hm.2 R]
      exact Finset.sum_le_sum fun p _ => G.minMult_le m p
    nlinarith
  -- the base of the geometric factor is at least one
  have hnum : (1 : ℝ) ≤ (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (G.maxDeg : ℝ) := by
      have : 1 ≤ G.maxDeg := le_trans (Nat.pos_of_ne_zero (G.n_ne_zero R)) (G.n_le_maxDeg R)
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ (G.maxMult : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hK1 : (1 : ℝ) ≤ (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m := by
    rw [le_div_iff₀ hminpos]
    nlinarith
  have hKpos : (0 : ℝ) < (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m := by linarith
  -- descend the productive depth
  have key : ∀ d : ℕ, ∀ T : V, G.depth T ≤ d →
      G.structuralBound γ m T
        ≤ G.maxCharge γ
            * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d := by
    intro d
    induction d with
    | zero =>
        intro T hT
        have hmem := G.mem_prodStage_depth (hG T)
        rw [Nat.le_zero.1 hT] at hmem
        exact absurd hmem (by simp [Skeleton.prodStage])
    | succ d ih =>
        intro T hT
        have hKd : (1 : ℝ) ≤ ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d :=
          one_le_pow₀ hK1
        have hchild : ∀ S : V, (G.mult T (G.witnessProduction hG T) S : ℝ)
            * G.structuralBound γ m S
            ≤ (G.mult T (G.witnessProduction hG T) S : ℝ)
              * (G.maxCharge γ
                * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d) := by
          intro S
          rcases eq_or_ne (G.mult T (G.witnessProduction hG T) S) 0 with hc | hc
          · rw [hc]
            norm_num
          · have hdep : G.depth S ≤ d := by
              have := G.witnessProduction_spec hG S hc
              omega
            exact mul_le_mul_of_nonneg_left (ih S hdep) (Nat.cast_nonneg _)
        have hsumle : ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ)
              * G.structuralBound γ m S
            ≤ (G.maxMult : ℝ)
              * (G.maxCharge γ
                * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d) := by
          refine (Finset.sum_le_sum fun S _ => hchild S).trans ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcast : ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ)
              = ((∑ S, G.mult T (G.witnessProduction hG T) S : ℕ) : ℝ) := by
            push_cast
            rfl
          rw [hcast]
          exact_mod_cast G.sum_mult_le_maxMult (G.witnessProduction hG T)
        have hsumnn : 0 ≤ ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ)
            * G.structuralBound γ m S :=
          Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
            (G.structuralBound_nonneg (fun U q => (hγ U q).le) (fun U q => (hm.1 U q).le) S)
        have hfac : (G.n T : ℝ) / m T (G.witnessProduction hG T)
            ≤ (G.maxDeg : ℝ) / G.minMult m := by
          have hmpos : (0 : ℝ) < m T (G.witnessProduction hG T) := hm.1 _ _
          have h1 : (G.n T : ℝ) ≤ (G.maxDeg : ℝ) := by exact_mod_cast G.n_le_maxDeg T
          have h2 : G.minMult m ≤ m T (G.witnessProduction hG T) :=
            G.minMult_le m (G.witnessProduction hG T)
          gcongr
        have hfacnn : (0 : ℝ) ≤ (G.maxDeg : ℝ) / G.minMult m := by positivity
        have hinner : γ T (G.witnessProduction hG T)
              + ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ) * G.structuralBound γ m S
            ≤ G.maxCharge γ
              + (G.maxMult : ℝ)
                * (G.maxCharge γ
                  * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d) := by
          have := G.le_maxCharge γ T (G.witnessProduction hG T)
          linarith
        have hinnernn : (0 : ℝ) ≤ γ T (G.witnessProduction hG T)
            + ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ) * G.structuralBound γ m S := by
          have := (hγ T (G.witnessProduction hG T)).le
          linarith
        rw [G.structuralBound_recursion γ m hG]
        calc (G.n T : ℝ) / m T (G.witnessProduction hG T)
              * (γ T (G.witnessProduction hG T)
                + ∑ S, (G.mult T (G.witnessProduction hG T) S : ℝ) * G.structuralBound γ m S)
            ≤ (G.maxDeg : ℝ) / G.minMult m
              * (G.maxCharge γ
                + (G.maxMult : ℝ)
                  * (G.maxCharge γ
                    * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d)) :=
              mul_le_mul hfac hinner hinnernn hfacnn
          _ ≤ G.maxCharge γ
                * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ (d + 1) := by
              have hsplit : (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m
                  = (G.maxDeg : ℝ) / G.minMult m * (1 + (G.maxMult : ℝ)) := by
                field_simp
              have hgoal : G.maxCharge γ
                    * (((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d
                      * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m))
                  = (G.maxDeg : ℝ) / G.minMult m
                      * (G.maxCharge γ
                        * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d)
                    + (G.maxDeg : ℝ) / G.minMult m
                      * ((G.maxMult : ℝ)
                        * (G.maxCharge γ
                          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ d)) := by
                rw [hsplit]
                ring
              rw [pow_succ, hgoal]
              nlinarith [mul_nonneg (mul_nonneg hfacnn hApos.le) (sub_nonneg.2 hKd)]
  exact key G.depthMax R (G.depth_le_depthMax R)

/-! ### The start error of a supersolution -/

/-- **The start error of a supersolution.** Against a nonnegative fixed point, the weighted error
norm of any supersolution is at most its largest entry divided by the least charge. Here `γ` is a
positive charge and `m` a share vector. -/
theorem errorNorm_le_vectorMax_div_leastCharge [Nonempty ((R : V) × G.Production R)] {γ m :
    G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {y : V → ℝ} (hy : G.IsSupersolution γ m y) :
    errorNorm Γ y ≤ Real.vectorMax y / G.leastCharge γ := by
  obtain ⟨R₀, -⟩ : Nonempty ((R : V) × G.Production R) := inferInstance
  have hcpos : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hΓpos : ∀ S, 0 < Γ S := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hΓ
  have hcΓ : ∀ S, G.leastCharge γ ≤ Γ S := fun S =>
    (leastCharge_le_chargedPhiAtShares hγ hm hΓ.1).trans_eq (hΓ.2 S)
  have hΓy : ∀ S, Γ S ≤ y S :=
    ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution hγ hm.1 hΓ.isSubsolution hy
  have hbdd : BddAbove (Set.range y) := Set.Finite.bddAbove (Set.finite_range y)
  have hyle : ∀ S, y S ≤ Real.vectorMax y := fun S => le_ciSup hbdd S
  have hmnn : 0 ≤ Real.vectorMax y := (hy.1 R₀).trans (hyle R₀)
  refine (Matrix.weightedSupNorm_le_iff hΓpos (div_nonneg hmnn hcpos.le)).2 fun S => ?_
  have hnn : 0 ≤ errorVec Γ y S := by
    simp only [errorVec]
    linarith [hΓy S]
  rw [abs_of_nonneg hnn]
  simp only [errorVec]
  have hstep : Real.vectorMax y / G.leastCharge γ * G.leastCharge γ
      ≤ Real.vectorMax y / G.leastCharge γ * Γ S :=
    mul_le_mul_of_nonneg_left (hcΓ S) (div_nonneg hmnn hcpos.le)
  rw [div_mul_cancel₀ _ hcpos.ne'] at hstep
  linarith [hyle S, hΓpos S]

/-- **The start error at the structural bound.** On a productive skeleton, at a positive charge and
a share vector, the error of the structural bound relative to a nonnegative fixed point is at most
the largest value of the bound over the least charge. -/
theorem errorNorm_structuralBound_le_vectorMax_div_leastCharge [Nonempty ((R : V) ×
    G.Production R)]
    {γ m : G.ProdFun} (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    errorNorm Γ (G.structuralBound γ m) ≤ Real.vectorMax (G.structuralBound γ m)
        / G.leastCharge
        γ :=
  errorNorm_le_vectorMax_div_leastCharge hγ hm hΓ
    (ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm.1)

/-- **The cap on the start error at the structural bound, in closed form**: the largest value of the
bound over the least charge is at most `(γ_max/γ_min)·(n_max(1 + |c|_max)/m_min)^{depth_max}`. Here
`G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem vectorMax_structuralBound_div_leastCharge_le [Nonempty ((R : V) × G.Production R)]
    {γ m : G.ProdFun}
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    Real.vectorMax (G.structuralBound γ m) / G.leastCharge γ
      ≤ G.maxCharge γ / G.leastCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax := by
  obtain ⟨R₀, -⟩ : Nonempty ((R : V) × G.Production R) := inferInstance
  have hcpos : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hne : Nonempty V := ⟨R₀⟩
  have hsup : Real.vectorMax (G.structuralBound γ m)
      ≤ G.maxCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax :=
    ciSup_le fun R => structuralBound_le_maxCharge_mul_pow hG hγ hm R
  have hdiv : Real.vectorMax (G.structuralBound γ m) / G.leastCharge γ
      ≤ G.maxCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax
        / G.leastCharge γ := by
    gcongr
  calc Real.vectorMax (G.structuralBound γ m) / G.leastCharge γ
      ≤ G.maxCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax
        / G.leastCharge γ := hdiv
    _ = G.maxCharge γ / G.leastCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax := by ring

/-! ### The step count from the structural start -/

/-- **The explicit step count from the structural start.** At a tolerance `ε ≤ 1/2`, every index at
least `depth_max·log₂(n_max(1 + |c|_max)/m_min) + log₂(γ_max/γ_min) + log₂ ln(1/ε) + 3` has weighted
error at most `ε` along the tangent iteration started at the structural bound. Here `Γ` is a
nonnegative fixed point of the charged operator at `γ` and `m`, `G` is productive, `γ` a positive
charge, `m` a share vector and `ε` positive. -/
theorem errorNorm_newtonIter_structuralBound_le [DecidableEq V] [Nonempty ((R : V) × G.Production
    R)]
    {γ m : G.ProdFun} (hG : G.Productive) (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {j : ℕ}
    (hj : (G.depthMax : ℝ)
            * Real.logb 2 ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m)
          + Real.logb 2 (G.maxCharge γ / G.leastCharge γ)
          + Real.logb 2 (Real.log (1 / ε)) + 3 ≤ (j : ℝ)) :
    errorNorm Γ (G.newtonIter γ m (G.structuralBound γ m) j) ≤ ε := by
  obtain ⟨R₀, p₀⟩ : Nonempty ((R : V) × G.Production R) := inferInstance
  have hcpos : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hminpos : 0 < G.minMult m := G.minMult_pos m hm.1
  have hB : G.IsSupersolution γ m (G.structuralBound γ m) :=
    ChargedSolveBracket.isSupersolution_structuralBound hG hγ hm.1
  -- the base of the geometric factor is at least one
  have hnum : (1 : ℝ) ≤ (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (G.maxDeg : ℝ) := by
      have : 1 ≤ G.maxDeg := le_trans (Nat.pos_of_ne_zero (G.n_ne_zero R₀)) (G.n_le_maxDeg R₀)
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ (G.maxMult : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hminle : G.minMult m ≤ 1 := by
    have hnR : (0 : ℝ) < (G.n R₀ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R₀)
    have hconst : ∑ _p : G.Production R₀, G.minMult m = (G.n R₀ : ℝ) * G.minMult m := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have hle : (G.n R₀ : ℝ) * G.minMult m ≤ (G.n R₀ : ℝ) := by
      rw [← hconst, ← hm.2 R₀]
      exact Finset.sum_le_sum fun p _ => G.minMult_le m p
    nlinarith
  have hK1 : (1 : ℝ) ≤ (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m := by
    rw [le_div_iff₀ hminpos]
    nlinarith
  have hKpos : (0 : ℝ) < (G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m := by linarith
  -- the charge ratio is at least one
  have hratio : (1 : ℝ) ≤ G.maxCharge γ / G.leastCharge γ := by
    rw [le_div_iff₀ hcpos]
    have h1 : G.leastCharge γ ≤ γ R₀ p₀ := G.leastCharge_le γ R₀ p₀
    have h2 : γ R₀ p₀ ≤ G.maxCharge γ := G.le_maxCharge γ R₀ p₀
    linarith
  have hratiopos : (0 : ℝ) < G.maxCharge γ / G.leastCharge γ := by linarith
  -- the start error is at most the explicit constant
  have hstart : errorNorm Γ (G.structuralBound γ m)
      ≤ G.maxCharge γ / G.leastCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax :=
    (errorNorm_le_vectorMax_div_leastCharge hγ hm hΓ hB).trans
      (vectorMax_structuralBound_div_leastCharge_le hG hγ hm)
  have hMpos : (0 : ℝ) < G.maxCharge γ / G.leastCharge γ
      * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax :=
    mul_pos hratiopos (pow_pos hKpos _)
  have hM1 : (1 : ℝ) ≤ G.maxCharge γ / G.leastCharge γ
      * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax := by
    have := one_le_pow₀ (n := G.depthMax) hK1
    nlinarith
  -- its logarithm is the constant in the bound
  have hlogM : Real.logb 2 (G.maxCharge γ / G.leastCharge γ
        * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax)
      = Real.logb 2 (G.maxCharge γ / G.leastCharge γ)
        + (G.depthMax : ℝ)
          * Real.logb 2 ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) := by
    rw [Real.logb_mul hratiopos.ne' (pow_pos hKpos _).ne', Real.logb_pow]
  -- hence the count is below the stated number of steps
  have hμ0 : 0 ≤ errorNorm Γ (G.structuralBound γ m) := Matrix.weightedSupNorm_nonneg _ _
  have hmaxle : max 0 (Real.logb 2 (errorNorm Γ (G.structuralBound γ m)))
      ≤ Real.logb 2 (G.maxCharge γ / G.leastCharge γ
          * ((G.maxDeg : ℝ) * (1 + (G.maxMult : ℝ)) / G.minMult m) ^ G.depthMax) := by
    refine max_le (Real.logb_nonneg (by norm_num) hM1) ?_
    rcases eq_or_lt_of_le hμ0 with h | h
    · rw [← h]
      simpa using Real.logb_nonneg (b := 2) (by norm_num) hM1
    · exact Real.logb_le_logb_of_le (by norm_num) h hstart
  have hcount : (stepCount (errorNorm Γ (G.structuralBound γ m)) ε : ℝ) ≤ (j : ℝ) := by
    have hbound := stepCount_le_logbPos_add hμ0 hε hε2
    rw [hlogM] at hmaxle
    linarith
  exact errorNorm_newtonIter_le_of_stepCount_le hγ hm.1 hΓ hB hε
    (by exact_mod_cast hcount)

end Skeleton

end PricedGrammars

end StructuralStart
