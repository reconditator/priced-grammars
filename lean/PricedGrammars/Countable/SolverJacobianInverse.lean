/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.TangentCalculus
import PricedGrammars.Classical.NonnegKernel.BoundedSolution
import PricedGrammars.Countable.ProfileSelfCompensation

/-!
# Where the identity minus the solver Jacobian is invertible

At unnormalised shares whose least fixed point `Γ̄` is finite at every rule, with `J` the solver
Jacobian there, `J^n Γ̄` tends to zero at every rule. On a countable rule set this does not make
`I - J` invertible on the vectors bounded relative to `Γ̄`: the equation `y = s + J y` has exactly
one such solution for every such source exactly when `Σ_k J^k Γ̄` is within a bounded factor of
`Γ̄`. A positive tangent margin gives that, and so does a bounded-charge profile under a charge
floor.

## Main results

* `CountableSkeleton.existsUnique_eq_add_solverJacobian_iff` — the equivalence at the solver
  Jacobian.
* `CountableSkeleton.existsUnique_eq_add_solverJacobian_of_tangentConst_ge` — a positive tangent
  margin suffices.
* `CountableSkeleton.existsUnique_eq_add_solverJacobian_of_mem_boundedChargeProfiles` — so at a
  bounded-charge profile, under a charge floor.

## Modeling decisions

* **The space** is the set of real vectors `y` with `|y| ≤ c·Γ̄` for a finite `c`; no norm is named.

## Scope

* The equation is solved at one charge and one table of shares.
* On a chain at the unit charge and share one the condition fails
  (`CountableSkeleton.HeldValueShareScaleWitness.not_forall_existsUnique_descent`).

## Tags

countable skeleton, solver Jacobian, tangent margin, bounded-charge profile, weighted sup norm
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Where `I - J` is invertible on the vectors bounded relative to the least fixed point.** At
unnormalised shares whose least fixed point `Γ̄` is finite at every rule, with `J` the solver
Jacobian: for every real `s` with `|s| ≤ c·Γ̄`, `c` finite, the equation `y = s + J y` has exactly
one real solution with `|y| ≤ c'·Γ̄` for a finite `c'`, exactly when `Σ_k J^k Γ̄ ≤ C·Γ̄` for a
finite `C`. -/
theorem existsUnique_eq_add_solverJacobian_iff (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    (∀ s : V → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |s R| ≤ c * G.chargedLfp γ m R) →
      ∃! y : V → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |y R| ≤ c * G.chargedLfp γ m R) ∧
        ∀ R, y R = s R + ∑' S, (G.solverJacobian γ m R S).toReal * y S) ↔
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        (G.solverJacobian γ m).potential (G.chargedLfp γ m) ≤ C • G.chargedLfp γ m := by
  constructor
  · intro h
    obtain ⟨y, ⟨⟨c, hc, hy⟩, he⟩, -⟩ := h (fun R => (G.chargedLfp γ m R).toReal)
      ⟨1, ENNReal.one_ne_top, fun R => by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, one_mul]
        exact ENNReal.ofReal_toReal_le⟩
    refine ⟨c, hc, NonnegKernel.potential_le_of_eq_add_tsum hfin (fun R => ?_)
      (tendsto_solverJacobian_pow_smul_chargedLfp hm hfin) hc hy he⟩
    refine ne_top_of_le_ne_top (hfin R) ?_
    conv_rhs => rw [← tangentConst_add_solverJacobian_smul hm hfin]
    exact le_add_self
  · rintro ⟨C, hC, h⟩ s ⟨c, hc, hs⟩
    obtain ⟨y, hy, he, hu⟩ := NonnegKernel.existsUnique_eq_add_tsum_of_potential_le hfin hC h hc hs
    exact ⟨y, ⟨⟨c * C, ENNReal.mul_ne_top hc hC, hy⟩, he⟩, fun y' hy' => hu y' hy'.1 hy'.2⟩

/-- **A positive tangent margin makes `I - J` invertible** on the vectors bounded relative to the
least fixed point: at unnormalised shares whose least fixed point `Γ̄` is finite at every rule, if
the tangent constant is at least `θ·Γ̄` at every rule for some `θ > 0`, then for every real `s` with
`|s| ≤ c·Γ̄`, `c` finite, `y = s + J y` has exactly one real solution with `|y| ≤ c'·Γ̄` for a
finite `c'`. -/
theorem existsUnique_eq_add_solverJacobian_of_tangentConst_ge (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) {θ : ℝ≥0∞} (hθ : θ ≠ 0) (hθt : θ ≠ ⊤)
    (h : ∀ R, θ * G.chargedLfp γ m R ≤ G.tangentConst γ m (G.chargedLfp γ m) R) (s : V → ℝ)
    (hs : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |s R| ≤ c * G.chargedLfp γ m R) :
    ∃! y : V → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |y R| ≤ c * G.chargedLfp γ m R) ∧
      ∀ R, y R = s R + ∑' S, (G.solverJacobian γ m R S).toReal * y S := by
  refine (existsUnique_eq_add_solverJacobian_iff hm hfin).mpr
    ⟨θ⁻¹, ENNReal.inv_ne_top.mpr hθ, fun R => ?_⟩ s hs
  have h1 := NonnegKernel.potential_mono (G.solverJacobian γ m)
    (show θ • G.chargedLfp γ m ≤ _ from h) R
  rw [← chargedLfp_eq_potential_solverJacobian hm hfin, ← NonnegKernel.green_smul, smul_comm,
    NonnegKernel.green_smul] at h1
  change _ ≤ θ⁻¹ * _
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hθ) (Or.inl hθt), mul_comm]
  exact h1

/-- **At a bounded-charge profile `I - J` is invertible** on the vectors bounded relative to the
least fixed point, under a charge floor: for every real `s` with `|s| ≤ c·Γ̄`, `c` finite,
`y = s + J y` has exactly one real solution with `|y| ≤ c'·Γ̄` for a finite `c'`. -/
theorem existsUnique_eq_add_solverJacobian_of_mem_boundedChargeProfiles (hfl : G.HasChargeFloor γ)
    (hm : m ∈ G.boundedChargeProfiles γ) (s : V → ℝ)
    (hs : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |s R| ≤ c * G.chargedLfp γ m R) :
    ∃! y : V → ℝ, (∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ R, ENNReal.ofReal |y R| ≤ c * G.chargedLfp γ m R) ∧
      ∀ R, y R = s R + ∑' S, (G.solverJacobian γ m R S).toReal * y S := by
  have hx := isSolvedCharge_chargedLfp_of_mem_boundedChargeProfiles hfl hm
  have hθ := tangentMargin_pos_of_mem_boundedChargeProfiles hfl hm
  refine existsUnique_eq_add_solverJacobian_of_tangentConst_ge hm.1.1 hx.ne_top
    (θ := min (G.tangentMargin γ m (G.chargedLfp γ m)) 1) (lt_min hθ one_pos).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) (fun R => ?_) s hs
  refine (mul_le_mul' ((min_le_left _ _).trans (iInf_le _ R)) le_rfl).trans_eq ?_
  rw [tangentConst_chargedLfp_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  simp only [div_eq_mul_inv]
  ring

end CountableSkeleton

end PricedGrammars

end

end
