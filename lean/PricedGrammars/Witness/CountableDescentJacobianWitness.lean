/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.TangentCalculus
public import PricedGrammars.Witness.CountableHeldValueShareScaleWitness
import PricedGrammars.Classical.NonnegKernel.BoundedSolution
import PricedGrammars.Countable.SolverJacobianInverse

/-!
# A chain where the identity minus the solver Jacobian is not invertible

On the descent `R_0 → a`, `R_{n+1} → ⟨R_n⟩` at the unit charge and share one the least fixed point
at `R_n` is `n + 1`, and the solver Jacobian carries `R_{n+1}` to `R_n` with weight one. The
potential of the least fixed point grows faster than any multiple of it, so `I - J` is not
invertible on the vectors bounded relative to the least fixed point. The charge has a floor and the
shares are a share profile.

## Main results

* `CountableSkeleton.HeldValueShareScaleWitness.not_forall_existsUnique_descent` — it is not true
  that every source bounded relative to the least fixed point has exactly one bounded solution.
* `CountableSkeleton.HeldValueShareScaleWitness.descent_chargedLfp` — the least fixed point.

## Modeling decisions

* **The descent** is the one of `PricedGrammars.Witness.CountableHeldValueShareScaleWitness`.

## Scope

* One chain, at the unit charge and share one on its one production per rule.

## Tags

countable skeleton, solver Jacobian, descent, potential, witness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HeldValueShareScaleWitness

/-- Share one on the one production of every rule of the descent. -/
def unitShare : ∀ n, descent.Production n → ℝ≥0∞ := fun _ _ => 1

/-- The charged operator of the descent at `R_0` is `1`, at the unit charge and share one. -/
theorem descent_phi_zero (x : ℕ → ℝ≥0∞) :
    descent.chargedPhiAtShares descent.unitCharge unitShare x 0 = 1 := by
  rw [chargedPhiAtShares_apply, tsum_fintype, Fintype.sum_unique, prodCharge_eq_tsum]
  simp [unitCharge, unitShare]

/-- A production of the descent at `R_{n+1}` is charged one plus the value at `R_n`, at the unit
charge. -/
theorem descent_prodCharge_succ (x : ℕ → ℝ≥0∞) (n : ℕ) (p : descent.Production (n + 1)) :
    descent.prodCharge descent.unitCharge x p = 1 + x n := by
  rw [prodCharge_eq_tsum, tsum_eq_single n fun S hS => by simp [Ne.symm hS]]
  simp [unitCharge]

/-- The charged operator of the descent at `R_{n+1}` is one plus the value at `R_n`, at the unit
charge and share one. -/
theorem descent_phi_succ (x : ℕ → ℝ≥0∞) (n : ℕ) :
    descent.chargedPhiAtShares descent.unitCharge unitShare x (n + 1) = 1 + x n := by
  rw [chargedPhiAtShares_apply, tsum_fintype, Fintype.sum_unique, descent_prodCharge_succ]
  simp [unitShare]

/-- **The least fixed point of the descent** at `R_n` is `n + 1`, at the unit charge and share one.
-/
theorem descent_chargedLfp (n : ℕ) :
    descent.chargedLfp descent.unitCharge unitShare n = n + 1 := by
  induction n with
  | zero =>
    rw [← chargedPhiAtShares_chargedLfp, descent_phi_zero]
    simp
  | succ n ih =>
    rw [← chargedPhiAtShares_chargedLfp, descent_phi_succ, ih]
    push_cast
    ring

/-- **The solver Jacobian of the descent** carries `R_{n+1}` to `R_n` with weight one, at the unit
charge and share one. -/
theorem descent_solverJacobian_smul (z : ℕ → ℝ≥0∞) (n : ℕ) :
    (descent.solverJacobian descent.unitCharge unitShare • z) (n + 1) = z n := by
  have h1 : (n : ℝ≥0∞) + 1 + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ≥0∞) + 1 + 1 ≠ ⊤ := by finiteness
  have hJ : ∀ S, descent.solverJacobian descent.unitCharge unitShare (n + 1) S =
      if S = n then 1 else 0 := by
    intro S
    rw [solverJacobian_apply, tsum_fintype, Fintype.sum_unique, pricingOutput_apply,
      descent_prodCharge_succ, descent_chargedLfp, descent_chargedLfp]
    have h3 : (1 : ℝ≥0∞) + ((n : ℝ≥0∞) + 1) = n + 1 + 1 := by ring
    push_cast
    rw [h3, show unitShare (n + 1) (default : descent.Production (n + 1)) = 1 from rfl, one_mul,
      ENNReal.div_self h1 h2, one_mul, one_mul]
    by_cases hS : S = n
    · subst hS; simp
    · simp [hS]
  rw [NonnegKernel.smul_apply]
  simp only [hJ]
  rw [tsum_eq_single n fun S hS => by simp [hS]]
  simp

/-- The potential under the solver Jacobian of the least fixed point of the descent at `R_n` is at
least `(n + 1)(n + 2)/2`, at the unit charge and share one. -/
theorem descent_potential_ge (n : ℕ) :
    ((n : ℝ≥0∞) + 1) * (n + 2) ≤ 2 * (descent.solverJacobian descent.unitCharge unitShare).potential
      (descent.chargedLfp descent.unitCharge unitShare) n := by
  induction n with
  | zero =>
    have h := NonnegKernel.le_potential (descent.solverJacobian descent.unitCharge unitShare)
      (descent.chargedLfp descent.unitCharge unitShare) 0
    rw [descent_chargedLfp] at h
    calc _ = 2 * (((0 : ℕ) : ℝ≥0∞) + 1) := by push_cast; ring
      _ ≤ _ := by gcongr
  | succ n ih =>
    rw [NonnegKernel.potential_eq, Pi.add_apply, descent_solverJacobian_smul, descent_chargedLfp]
    refine le_trans (le_of_eq ?_) ((add_le_add_right ih _).trans_eq (mul_add _ _ _).symm)
    push_cast
    ring

/-- **`I - J` need not be invertible on the vectors bounded relative to the least fixed point.** On
the descent `R_0 → a`, `R_{n+1} → ⟨R_n⟩` at the unit charge and share one, a charge floor, a share
profile and the least fixed point `n + 1` at `R_n`: it is not true that for every real `s` with
`|s| ≤ c·Γ̄`, `c` finite, the equation `y = s + J y` has exactly one real solution with
`|y| ≤ c'·Γ̄` for a finite `c'`. -/
theorem not_forall_existsUnique_descent :
    descent.HasChargeFloor descent.unitCharge ∧ descent.IsShareProfile unitShare ∧
      (∀ n : ℕ, descent.chargedLfp descent.unitCharge unitShare n = n + 1) ∧
      ¬ ∀ s : ℕ → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧
          ∀ n, ENNReal.ofReal |s n| ≤ c * descent.chargedLfp descent.unitCharge unitShare n) →
        ∃! y : ℕ → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧
            ∀ n, ENNReal.ofReal |y n| ≤ c * descent.chargedLfp descent.unitCharge unitShare n) ∧
          ∀ n, y n = s n +
            ∑' k, (descent.solverJacobian descent.unitCharge unitShare n k).toReal * y k := by
  have hprof : descent.IsShareProfile unitShare :=
    ⟨fun _ _ => ⟨one_pos, ENNReal.one_ne_top⟩, fun n => by
      rw [shareScale_apply, tsum_fintype, Fintype.sum_unique]; rfl⟩
  refine ⟨descent.hasChargeFloor_unitCharge, hprof, descent_chargedLfp, fun h => ?_⟩
  obtain ⟨C, hC, hle⟩ := (existsUnique_eq_add_solverJacobian_iff hprof.1 fun n => by
    rw [descent_chargedLfp]; finiteness).mp h
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hC)
  have h1 := (descent_potential_ge N).trans (mul_le_mul' le_rfl (hle N))
  change _ ≤ 2 * (C * descent.chargedLfp descent.unitCharge unitShare N) at h1
  rw [descent_chargedLfp, ← mul_assoc, mul_comm] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left (by positivity) (by finiteness)).mp h1
  exact absurd (hN.trans_le (le_self_add.trans h2)) (lt_irrefl _)

end HeldValueShareScaleWitness

end CountableSkeleton

end PricedGrammars

end

end
