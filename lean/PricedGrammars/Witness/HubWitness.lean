/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.Charge.ChargeFloor
import PricedGrammars.Witness.ClusterFamilyWitness

/-!
# The hub (one rule, k self-references, one terminal production): its pricing, and the floor modulus
  it attains

The hub `hub k` is the one-rule skeleton whose rule has `k + 1` productions: the first `k`
reference the rule once each, the last references nothing. At the unit charge and equal shares
its production charges are `1 + Γ̄` on the `k` self-references and `1` on the terminal
production, so the harmonic equation reads `Γ̄·(k/(1 + Γ̄) + 1) = k + 1` and the solved charge is
`√(k+1)`. Everything about the hub that the comparison of the tangent matrix with the mean
matrix needs is computed here in closed form: the ratio `Γ̄_max/γ_min` is `√(k+1)`, which is
unbounded in `k`, and the two `1 × 1` matrices are `k/(1 + Γ̄)²` and `k/(Γ̄(1 + Γ̄))`, which turn
both inequalities of that comparison into equalities.

The hub also attains the lower bound `γ_min/Γ̄_max` on the floor modulus
`υ_min = min_R Φ_{γ,m}(0)(R)/Γ̄(R)` of a nonnegative fixed point: every value through a
production at the zero state is `1`, so `Φ(0) ≡ 1`, while the solved charge is `√(k+1)` and the
least charge is `1`. Since `Γ̄_max/γ_min = √(k+1)` is unbounded in `k`, the floor `γ_min/Γ̄_max` is
attained on a family of admissible grammars on which it is arbitrarily small.
The hub is the witness that the floor `γ_min/Γ̄_max` of `ChargedRate.floorModulus_bounds` and the
comparison `Skeleton.realRadius_tangentMap_le_ratio_mul_meanMat` are attained, by grammars on
which `Γ̄_max/γ_min` is unbounded.

## Main definitions

* `HubWitness.hub` — the hub skeleton with `k + 1` productions at its single rule.

## Main results

### The pricing of the hub and the tangent comparison

* `HubWitness.hub_isAdmissibleGrammar` — the hub is admissible at its single rule at the unit
  charge.
* `HubWitness.hub_isNonnegFixedPoint` — `√(k+1)` is a nonnegative fixed point of the charged
  operator at the unit charge and equal shares.
* `HubWitness.hub_vectorMax_div_leastCharge` — `Γ̄_max/γ_min = √(k+1)`, unbounded in `k`.
* `HubWitness.hub_tangentMap_apply`, `HubWitness.hub_meanMat_apply` — the two `1 × 1` values
  `k/(1 + Γ̄)²` and `k/(Γ̄(1 + Γ̄))`.
* `HubWitness.hub_tangentMap_mul_eq`, `HubWitness.hub_realRadius_tangentMap_eq` — both
  comparisons hold with equality on the hub.

### The floor modulus

* `HubWitness.hub_chargedPhiAtShares_zero` — the operator's value at the zero state on the hub
  is `1` at the unit charge and equal shares.
* `HubWitness.hub_chargedFloorModulus` — the hub's floor modulus is exactly `γ_min/Γ̄_max`.

## Modeling decisions

* **The skeleton is on `Unit`** with productions indexed by `Fin (k+1)`: production `p` is a
  self-reference exactly when `p < k`. The `cost` field is identically `0` and is never read —
  the charge is an argument, and the charge used throughout is the unit charge.
* **The solved charge is written `√(k+1)`, not a root of a polynomial.** Squaring is the only
  algebraic fact used: `√(k+1)² = k + 1` turns every closed form into a rational identity
  in `√(k+1)`.
* **The `1 × 1` spectral radii are read off the entry.** On a one-rule skeleton the mean matrix
  and the tangent matrix each have a single nonnegative entry, which is their Perron root; this
  is the Collatz–Wielandt identity at the constant positive vector, `Matrix.realRadius_unit`
  (in `RealRadius`).
* **The value at the zero state is computed by a block sum**, the production index being split at
  the `k` self-references and the terminal production; both blocks contribute the same term,
  because at the zero state the value `1 + x` through the self-referencing production is also `1`.
* **`k = 0` is included.** The hub with no self-reference has solved charge `1`, both matrices are
  `0`, and every statement degenerates correctly; no positivity of `k` is assumed anywhere.

## Scope

This module is a witness: a hand-built family of grammars (`hub k`) on which the floor
`γ_min/Γ̄_max` and the tangent comparison are attained while `Γ̄_max/γ_min` is unbounded; nothing
here is a result about every admissible grammar.
Facts about one family of concrete skeletons, at the unit charge and equal shares only. Nothing here
is claimed for another charge, other shares, another solved-charge vector or another skeleton.
Nothing here proves that the tangent comparison it saturates, or the inequality
`γ_min/Γ̄_max ≤ υ_min` it attains, is valid in general — those are separate, general statements;
this module only exhibits a family on which they are tight and on which `Γ̄_max/γ_min` is
unbounded. No uniqueness of the fixed point is proved, and no asymptotics in `k` beyond the
closed forms are stated.

## Tags

witness, hub, harmonic mean, spectral radius, mean matrix, tangent map, floor modulus, sharpness,
convergence rate

-/

@[expose] public section
section HubPricing

open scoped BigOperators

namespace PricedGrammars

namespace HubWitness

open Skeleton

/-- **The hub skeleton** with `k + 1` productions at its single rule: production `p` references
the rule once when `p < k`, and the last production references nothing. -/
@[reducible] def hub (k : ℕ) : Skeleton Unit where
  Production _ := Fin (k + 1)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if (p : ℕ) < k then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The single rule of the hub has `k + 1` productions. -/
theorem hub_n (k : ℕ) (R : Unit) : (hub k).n R = k + 1 := Fintype.card_fin (k + 1)

/-- The multiplicity of the hub's single rule in a production: `1` on a self-reference and `0`
on the terminal production. -/
theorem hub_mult (k : ℕ) (R S : Unit) (p : (hub k).Production R) :
    (((hub k).mult R p S : ℕ) : ℝ) = if (p : ℕ) < k then 1 else 0 := by
  split_ifs with h <;> simp [h]

/-- **The hub is productive**: its last production references nothing. -/
theorem hub_productive (k : ℕ) : (hub k).Productive := fun _ =>
  IsProductive.step (Fin.last k) fun _ hS => absurd (by simp) hS

/-- **The hub is preconditioned** at its single rule. -/
theorem hub_isPreconditioned (k : ℕ) : (hub k).IsPreconditioned () :=
  fun _ => CountFlow.UsedReaches.refl

/-- **The hub is an admissible grammar** at its single rule and the unit charge. -/
theorem hub_isAdmissibleGrammar (k : ℕ) :
    (hub k).IsAdmissibleGrammar () (hub k).unitCharge where
  preconditioned := hub_isPreconditioned k
  productive := hub_productive k
  activeCharge := fun _ _ _ => one_pos

/-- The least charge of the unit charge on the hub is `1`. -/
theorem hub_leastCharge (k : ℕ) : (hub k).leastCharge (hub k).unitCharge = 1 :=
  (hub k).leastCharge_const 1

/-- The production charges of the hub at the unit charge: `1 + x` on a self-reference, `1` on
the terminal production. -/
theorem hub_prodCharge (k : ℕ) (x : Unit → ℝ) (R : Unit) (p : (hub k).Production R) :
    (hub k).prodCharge (hub k).unitCharge x p = if (p : ℕ) < k then 1 + x () else 1 := by
  rw [prodCharge]
  split_ifs with h <;> simp [unitCharge, h]

/-- **`√(k+1)` is a nonnegative fixed point** of the charged operator of the hub at the unit charge
and equal shares. -/
theorem hub_isNonnegFixedPoint (k : ℕ) :
    (hub k).IsNonnegFixedPoint (hub k).unitCharge (hub k).equalShares
      (fun _ => Real.sqrt (k + 1)) := by
  have hs : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h1s : (0 : ℝ) < 1 + Real.sqrt ((k : ℝ) + 1) := by linarith
  refine ⟨fun _ => hs.le, fun R => ?_⟩
  change _ = Real.sqrt ((k : ℝ) + 1)
  have hterm : ∀ p : (hub k).Production R, (hub k).equalShares R p *
      ((hub k).prodCharge (hub k).unitCharge (fun _ => Real.sqrt ((k : ℝ) + 1)) p)⁻¹
      = if (p : ℕ) < k then (1 + Real.sqrt ((k : ℝ) + 1))⁻¹ else 1 := by
    intro p
    rw [hub_prodCharge]
    split_ifs <;> simp [equalShares, unitCharge]
  rw [chargedPhiAtShares_apply, hub_n,
    ClusterFamilyWitness.sum_block k _ _ _ hterm]
  push_cast
  rw [div_eq_iff (by positivity)]
  field_simp
  nlinarith [hsq, hs]

/-- **The `1 × 1` tangent matrix of the hub** with `k` self-references, at the unit charge, equal
shares and its solved charge `√(k+1)`, is `k/(1 + √(k+1))²`. -/
theorem hub_tangentMap_apply (k : ℕ) (R S : Unit) :
    (hub k).tangentMap (hub k).unitCharge (hub k).equalShares
        (fun _ => Real.sqrt (k + 1)) R S = k / (1 + Real.sqrt ((k : ℝ) + 1)) ^ 2 := by
  have hs : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h1s : (0 : ℝ) < 1 + Real.sqrt ((k : ℝ) + 1) := by linarith
  have hfix : (hub k).chargedPhiAtShares (hub k).unitCharge (hub k).equalShares
      (fun _ => Real.sqrt ((k : ℝ) + 1)) R = Real.sqrt ((k : ℝ) + 1) :=
    (hub_isNonnegFixedPoint k).2 R
  have hterm : ∀ p : (hub k).Production R, (hub k).equalShares R p * ((hub k).mult R p S : ℝ) /
      ((hub k).prodCharge (hub k).unitCharge (fun _ => Real.sqrt ((k : ℝ) + 1)) p) ^ 2
      = if (p : ℕ) < k then 1 / (1 + Real.sqrt ((k : ℝ) + 1)) ^ 2 else 0 := by
    intro p
    rw [hub_prodCharge, hub_mult]
    split_ifs <;> simp [equalShares, unitCharge]
  rw [tangentMap_apply, hfix, hub_n, ClusterFamilyWitness.sum_block k _ _ _ hterm]
  push_cast
  field_simp
  nlinarith [hsq, hs]

/-- **The `1 × 1` mean matrix of the hub** with `k` self-references, at the unit charge, equal
shares and its solved charge `√(k+1)`, is `k/(√(k+1)·(1 + √(k+1)))`. -/
theorem hub_meanMat_apply (k : ℕ) (R S : Unit) :
    (hub k).meanMat (hub k).unitCharge (hub k).equalShares
        (fun _ => Real.sqrt (k + 1)) R S
      = k / (Real.sqrt ((k : ℝ) + 1) * (1 + Real.sqrt ((k : ℝ) + 1))) := by
  have hs : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h1s : (0 : ℝ) < 1 + Real.sqrt ((k : ℝ) + 1) := by linarith
  have hterm : ∀ p : (hub k).Production R, (hub k).pricingOutput (hub k).unitCharge
      (hub k).equalShares (fun _ => Real.sqrt ((k : ℝ) + 1)) R p * ((hub k).mult R p S : ℝ)
      = if (p : ℕ) < k then Real.sqrt ((k : ℝ) + 1) /
          (((k : ℝ) + 1) * (1 + Real.sqrt ((k : ℝ) + 1))) else 0 := by
    intro p
    rw [pricingOutput_apply, hub_prodCharge, hub_mult, hub_n]
    split_ifs <;> simp [equalShares, unitCharge]
  rw [meanMat_apply, ClusterFamilyWitness.sum_block k _ _ _ hterm]
  field_simp
  nlinarith [hsq, hs]

/-- `Γ̄_max/γ_min = √(k+1)` on the hub with `k` self-references, at the unit charge and
`Γ̄ = √(k+1)`: the ratio the comparison constant is built from is unbounded in `k`. -/
theorem hub_vectorMax_div_leastCharge (k : ℕ) :
    Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) / (hub k).leastCharge (hub
        k).unitCharge
      = Real.sqrt (k + 1) := by
  rw [hub_leastCharge, Real.vectorMax_eq, ciSup_const, div_one]

/-- **The entrywise comparison is an equality on the hub** with `k` self-references, at the unit
charge, equal shares and `Γ̄ = √(k+1)`: `D_{Γ̄}[R,S]·(γ_min + Γ̄(S)) = Γ̄(R)·M[R,S]`. -/
theorem hub_tangentMap_mul_eq (k : ℕ) (R S : Unit) :
    (hub k).tangentMap (hub k).unitCharge (hub k).equalShares
          (fun _ => Real.sqrt (k + 1)) R S *
        ((hub k).leastCharge (hub k).unitCharge + Real.sqrt (k + 1))
      = Real.sqrt (k + 1) * (hub k).meanMat (hub k).unitCharge (hub k).equalShares
          (fun _ => Real.sqrt (k + 1)) R S := by
  have hs : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h1s : (0 : ℝ) < 1 + Real.sqrt ((k : ℝ) + 1) := by linarith
  rw [hub_tangentMap_apply, hub_meanMat_apply, hub_leastCharge]
  field_simp

/-- **The spectral comparison is an equality on the hub** with `k` self-references, at the unit
charge, equal shares and `Γ̄ = √(k+1)`: `ρ(D_{Γ̄}) = (Γ̄_max/(γ_min + Γ̄_max))·ρ(M)`. -/
theorem hub_realRadius_tangentMap_eq (k : ℕ) :
    Matrix.realRadius ((hub k).tangentMap (hub k).unitCharge (hub k).equalShares
        (fun _ => Real.sqrt (k + 1)))
      = Real.vectorMax (fun _ : Unit => Real.sqrt (k + 1)) /
          ((hub k).leastCharge (hub k).unitCharge + Real.vectorMax (fun _ : Unit
              => Real.sqrt (k
              + 1))) *
        Matrix.realRadius ((hub k).meanMat (hub k).unitCharge (hub k).equalShares
          (fun _ => Real.sqrt (k + 1))) := by
  have hs : (0 : ℝ) < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h1s : (0 : ℝ) < 1 + Real.sqrt ((k : ℝ) + 1) := by linarith
  have hJ : (0 : ℝ) ≤ (hub k).tangentMap (hub k).unitCharge (hub k).equalShares
      (fun _ => Real.sqrt ((k : ℝ) + 1)) () () := by
    rw [hub_tangentMap_apply]
    positivity
  have hM : (0 : ℝ) ≤ (hub k).meanMat (hub k).unitCharge (hub k).equalShares
      (fun _ => Real.sqrt ((k : ℝ) + 1)) () () := by
    rw [hub_meanMat_apply]
    positivity
  rw [Matrix.realRadius_unit hJ, Matrix.realRadius_unit hM, hub_tangentMap_apply, hub_meanMat_apply,
    hub_leastCharge, Real.vectorMax_eq, ciSup_const]
  field_simp

end HubWitness

end PricedGrammars

end HubPricing

section HubFloor

namespace PricedGrammars

namespace HubWitness

open Skeleton HubWitness

/-- **The hub's value at the zero state** is `1` at every rule, at the unit charge and equal shares:
at the zero state every value through a production of the hub is `1`, so the harmonic mean of
`k + 1` ones is `1`. -/
theorem hub_chargedPhiAtShares_zero (k : ℕ) (R : Unit) :
    (hub k).chargedPhiAtShares (hub k).unitCharge (hub k).equalShares 0 R = 1 := by
  have hterm : ∀ p : (hub k).Production R, (hub k).equalShares R p *
      ((hub k).prodCharge (hub k).unitCharge (0 : Unit → ℝ) p)⁻¹
      = if (p : ℕ) < k then 1 else 1 := by
    intro p
    rw [hub_prodCharge]
    split_ifs <;> simp [equalShares, unitCharge]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [chargedPhiAtShares_apply, hub_n,
    ClusterFamilyWitness.sum_block k _ _ _ hterm]
  push_cast
  field_simp

/-- **The hub attains the floor**: at the unit charge, equal shares and the state `√(k+1)` its floor
modulus is exactly `γ_min/Γ̄_max`, the least charge over the largest solved charge. -/
theorem hub_chargedFloorModulus (k : ℕ) :
    (hub k).chargedFloorModulus (hub k).unitCharge (hub k).equalShares
        (fun _ => Real.sqrt (k + 1))
      = (hub k).leastCharge (hub k).unitCharge / Real.vectorMax (fun _ : Unit => Real.sqrt
          (k
          + 1)) := by
  have hfun : (fun R : Unit =>
      (hub k).chargedPhiAtShares (hub k).unitCharge (hub k).equalShares 0 R
        / Real.sqrt ((k : ℝ) + 1))
      = fun _ : Unit => 1 / Real.sqrt ((k : ℝ) + 1) := by
    funext R
    rw [hub_chargedPhiAtShares_zero]
  rw [chargedFloorModulus_eq, hub_leastCharge, Real.vectorMax_eq, ciSup_const, hfun,
      ciInf_const]

end HubWitness

end PricedGrammars

end HubFloor
