/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The solver Jacobian through the pricing output, and where its resolvent reaches

On a productive skeleton at a positive charge `γ` and a share vector `m`, write `Γ̄` for the
from-zero solve `chargedLfp γ m`, `Γ̄(p)` for the solved charge through a production
and `P` for the chart. The solver Jacobian `J = solverJacobian γ m` is read through the pricing
output: `J(R,S) = Σ_p P(p|R)·(Γ̄(R)/Γ̄(p))·c_p(S)`. Its action on `Γ̄` falls short of `Γ̄` by the
probability-weighted part of the rule's solved charge paid at the root, and its resolvent `(1 −
J)⁻¹` is nonnegative, positive exactly on the pairs `(R, S)` with `S` in the reach of `R`, and zero
elsewhere.

## Main results

* `solverJacobian_apply_chart` — the entry formula, on a productive skeleton at a positive charge
  and a share vector.
* `solverJacobian_mulVec_chargedLfp` — `(J Γ̄)(R) = Γ̄(R)·(1 − Σ_p P(p|R)·γ(p)/Γ̄(p))`,
  under the same hypotheses.
* `realRadius_solverJacobian_lt_one` — the spectral radius of `J` is below one, on a
  productive skeleton at a positive charge and a share vector.
* `inv_one_sub_solverJacobian_nonneg` — every entry of `(1 − J)⁻¹` is nonnegative, on a
  productive skeleton at a positive charge and a share vector.
* `solverJacobian_pos_iff_refs` — under the same hypotheses, `J(R,S) > 0` iff some production
  of `R` references `S`.
* `inv_one_sub_solverJacobian_pos_iff_reach` — under the same hypotheses, `(1 − J)⁻¹(R,S) > 0`
  iff `R` reaches `S` (reflexively), and the entry is `0` otherwise.

## Modeling decisions

* `J` is `solverJacobian γ m`, the tangent map of the charged operator at the from-zero solve
  (`solverJacobian_eq`); the chart is the pricing output at that solution (`chart_eq`).
* The production charge is `prodChargeFun γ Γ̄`, which unfolds to the
  production charge the tangent map reads.
* The reach is `Skeleton.Reach`, reflexive: every rule reaches itself.
* The resolvent is the matrix inverse `(1 - J)⁻¹`; positivity is read off its Neumann series,
  which converges because the spectral radius of `J` is below one at the fixed point.

## Scope

* The entry formula and the row sum use the fixed-point equation only; they do not need
  positivity of the denominators (a zero denominator reads `x / 0 = 0` on both
  sides).
* Only the from-zero solve is treated; nothing here describes the tangent map at another state.
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- **The solver Jacobian through the pricing output.** A rule's solved charge responds to a
referenced rule through each production in proportion to that production's probability, scaled by
the ratio of the rule's solved charge to the production's. Here `G` is productive, `γ` a positive
charge and `m` a share vector. -/
theorem solverJacobian_apply_chart (G : Skeleton V) (hG : G.Productive) (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    let Γ := G.chargedLfp γ m
    ∀ R S, G.solverJacobian γ m R S =
      ∑ p : G.Production R,
        G.chart γ m R p * (Γ R / G.prodChargeFun γ Γ R p) * (G.mult R p S : ℝ) := by
  intro Γ R S
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  rw [solverJacobian_eq, tangentMap_apply, hfix.2 R, chart_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pricingOutput_apply]
  change _ = m R p * Γ R / (G.n R * G.prodCharge γ Γ p) * (Γ R / G.prodCharge γ Γ p) * _
  ring

/-- **The row sums of the solver Jacobian.** Applied to the solved charges, the solver Jacobian
falls short of them by the probability-weighted share of each rule's solved charge paid at its root.
Here `G` is productive, `γ` a positive charge and `m` a share vector. -/
theorem solverJacobian_mulVec_chargedLfp (G : Skeleton V) (hG : G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    let Γ := G.chargedLfp γ m
    ∀ R, (G.solverJacobian γ m *ᵥ Γ) R =
      Γ R * (1 - ∑ p : G.Production R,
        G.chart γ m R p * γ R p / G.prodChargeFun γ Γ R p) := by
  intro Γ R
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  rw [solverJacobian_eq, ChargedSolveAnalytic.tangentMap_mulVec_self hγ hm.1 hfix R, chart_eq,
    mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pricingOutput_apply]
  change _ = Γ R * (m R p * Γ R / (G.n R * G.prodChargeFun γ Γ R p) * γ R p /
    G.prodChargeFun γ Γ R p)
  ring

variable [DecidableEq V]

/-- The spectral radius of the solver Jacobian is below one on a productive skeleton at
a positive charge and a share vector. -/
theorem realRadius_solverJacobian_lt_one (G : Skeleton V) (hG : G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (G.solverJacobian γ m).realRadius < 1 := by
  rw [solverJacobian_eq]
  exact ChargedSolveAnalytic.realRadius_tangentMap_lt_one hγ hm.1
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG)

/-- **The resolvent of the solver Jacobian is nonnegative**: a change of a rule's solved charge
never reaches another rule with a reversed sign. Here `G` is productive, `γ` a positive charge and
`m` a share vector. -/
theorem inv_one_sub_solverJacobian_nonneg (G : Skeleton V) (hG : G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ∀ R S, 0 ≤ (1 - G.solverJacobian γ m)⁻¹ R S := by
  have hρ := G.realRadius_solverJacobian_lt_one hG γ m hγ hm
  rw [solverJacobian_eq] at hρ ⊢
  exact inv_one_sub_tangentMap_nonneg hm.1 hρ

omit [DecidableEq V] in
/-- **The pattern of the solver Jacobian.** An entry `J(R,S)` is positive exactly when some
production of `R` references `S`. Here `G` is productive, `γ` a positive charge and `m` a share
vector. -/
theorem solverJacobian_pos_iff_refs (G : Skeleton V) (hG : G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (R S : V) :
    0 < G.solverJacobian γ m R S ↔ Condensation.Refs G R S := by
  have hfix :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm.1 hG
  have hΓ := (G.isShareAccounted_prodChargeFun hγ hm hfix).solvedCharge_pos R
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hpc : ∀ p : G.Production R, 0 < G.prodCharge γ (G.chargedLfp γ m) p :=
    fun p => G.prodChargeFun_pos_of_nonneg hγ (fun S => hfix.1 S) R p
  rw [solverJacobian_eq, tangentMap_apply, hfix.2 R,
    mul_pos_iff_of_pos_left (div_pos (pow_pos hΓ 2) hn),
    Finset.sum_pos_iff_of_nonneg (fun p _ => by have := hm.1 R p; have := hpc p; positivity)]
  constructor
  · rintro ⟨p, -, hp⟩
    refine ⟨p, fun h => ?_⟩
    rw [h] at hp
    simp at hp
  · rintro ⟨p, hp⟩
    refine ⟨p, Finset.mem_univ _, ?_⟩
    have := hm.1 R p
    have := hpc p
    have : (0 : ℝ) < G.mult R p S := by exact_mod_cast Nat.pos_of_ne_zero hp
    positivity

/-- **Where a change reaches.** The entry `(R,S)` of the resolvent of the solver Jacobian, the
response of `R`'s solved charge to a change at `S`, is positive exactly when `R` reaches `S` (every
rule reaching itself), and zero otherwise. Here `G` is productive, `γ` a positive charge and `m` a
share vector. -/
theorem inv_one_sub_solverJacobian_pos_iff_reach (G : Skeleton V)
    (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    ∀ R S, (0 < (1 - G.solverJacobian γ m)⁻¹ R S ↔ G.Reach R S) ∧
      (¬ G.Reach R S → (1 - G.solverJacobian γ m)⁻¹ R S = 0) := by
  have hρ := G.realRadius_solverJacobian_lt_one hG γ m hγ hm
  have hsum := Matrix.summable_pow_apply_of_realRadius_lt_one hρ
  have hnn : ∀ R S, 0 ≤ G.solverJacobian γ m R S := by
    rw [solverJacobian_eq]
    exact ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm.1 R p).le) _
  have hrel : (fun a b => 0 < G.solverJacobian γ m a b) = Condensation.Refs G := by
    funext a b
    exact propext (G.solverJacobian_pos_iff_refs hG γ m hγ hm a b)
  have hpos : ∀ R S, 0 < (1 - G.solverJacobian γ m)⁻¹ R S ↔ G.Reach R S := by
    intro R S
    have hcol : (1 - G.solverJacobian γ m)⁻¹ R S =
        (G.solverJacobian γ m).neumannSolve (Pi.single S 1) R := by
      rw [← Matrix.inv_one_sub_mulVec_eq_neumannSolve hsum, Matrix.mulVec_single_one]
      rfl
    have hd : ∀ T, (0 : ℝ) ≤ (Pi.single S (1 : ℝ) : V → ℝ) T := by
      intro T
      by_cases h : T = S
      · subst h; simp
      · simp [h]
    rw [hcol, Matrix.neumannSolve_pos_iff_exists_reflTransGen hnn hsum hd, hrel,
      reach_iff_eq_or_reach]
    change _ ↔ S = R ∨ Relation.TransGen (Condensation.Refs G) R S
    rw [← Relation.reflTransGen_iff_eq_or_transGen]
    constructor
    · rintro ⟨T, hT, hTS⟩
      by_cases h : T = S
      · exact h ▸ hT
      · simp [h] at hTS
    · intro h
      exact ⟨S, h, by simp⟩
  intro R S
  refine ⟨hpos R S, fun h => ?_⟩
  exact le_antisymm (not_lt.mp (mt (hpos R S).mp h))
    (G.inv_one_sub_solverJacobian_nonneg hG γ m hγ hm R S)

end Skeleton

end PricedGrammars
