/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMissingCentreWitness
import PricedGrammars.DerivationLaw.Census.ChargeGradedPressureBounds

/-!
# The descending skeleton: the values of its counting series

On the descending skeleton `R → ⟨S_k⟩` (`k ≥ 0`), `S_{k+1} → ⟨S_k⟩`, `S_0 → a` at the unit charge,
at every `θ > 0` the counting series at the root is `Σ_k e^{−θ(k+2)}`, and the referenced total of
the root's `k`-th production is `e^{−θ(k+1)}`: each `S_k` has one derivation, of charge `k + 1`, and
the root has one through each `S_k`, of charge `k + 2`. The referenced totals tend to zero.

## Main results

* `PricedGrammars.CountableSkeleton.DescendingProductionsWitness.chargeTransform_eq_bound` — at
  every `x` in `[0, ∞]` the counting series at the unit charge is `x^{k+1}` at `S_k` and
  `Σ_k x^{k+2}` at the root.
* `PricedGrammars.CountableSkeleton.DescendingProductionsWitness.chargeTransform_values` — the two
  values and the limit at every `θ > 0` (the finiteness of the counting series is
  `PricedGrammars.CountableSkeleton.DescendingProductionsWitness.counterexample`).

## Modeling decisions

* The counting series `Z_θ` is the charge transform at the unit charge, the unit table and
  `x = e^{−θ}`; the referenced total of a production `p` is `Π_S Z_θ(S)^{c_p(S)}`; the values are
  stated in `[0, ∞]` through `ENNReal.ofReal`.

## Scope

* One skeleton at the unit charge and the unit table; no other charge is read here.

## Tags

witness, counting series, infinitely many productions
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DescendingProductionsWitness

/-- **The counting series of the descending skeleton**: at every `x` in `[0, ∞]` the charge
transform at the unit charge and the unit table is `x^{k+1}` at `S_k` and `Σ_k x^{k+2}` at the
root. -/
theorem chargeTransform_eq_bound (x : ℝ≥0∞) :
    descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1) x = bound x := by
  rw [chargeTransform_eq_extinctionVector]
  refine (extinctionVector_le_of_generatingMap_le (generatingMap_bound_le x)).antisymm ?_
  set Z := descSkeleton.extinctionVector fun R p =>
    (1 : ℝ≥0∞) * x ^ (descSkeleton.unitCharge R p : ℝ) with hZ
  have hfix (o : Option ℕ) : Z o = descSkeleton.generatingMap (fun R p =>
      (1 : ℝ≥0∞) * x ^ (descSkeleton.unitCharge R p : ℝ)) Z o :=
    (congrFun (descSkeleton.generatingMap_extinctionVector _) o).symm
  have hsome : ∀ n : ℕ, Z (some n) = x ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [hfix, generatingMap_apply]
      simp only [unitCharge, NNReal.coe_one, ENNReal.rpow_one, one_mul]
      change ∑' _ : Unit, x * (0 : Option ℕ →₀ ℕ).prod (fun S k => Z S ^ k) = _
      simp
    | succ n ih =>
      rw [hfix, generatingMap_apply]
      simp only [unitCharge, NNReal.coe_one, ENNReal.rpow_one, one_mul]
      change ∑' _ : Unit, x * (Finsupp.single (some n) 1).prod (fun S k => Z S ^ k) = _
      simp only [Finsupp.prod_single_index (h := fun S k => Z S ^ k) (pow_zero _), pow_one, ih,
        tsum_fintype, Fintype.sum_unique]
      exact (pow_succ' x (n + 1)).symm
  rintro (_ | n)
  · rw [hfix, generatingMap_apply]
    simp only [unitCharge, NNReal.coe_one, ENNReal.rpow_one, one_mul]
    change ∑' k : ℕ, x ^ (k + 2) ≤
      ∑' k : ℕ, x * (Finsupp.single (some k) 1).prod (fun S k => Z S ^ k)
    simp only [Finsupp.prod_single_index (h := fun S k => Z S ^ k) (pow_zero _), pow_one, hsome]
    exact (tsum_congr fun k => pow_succ' x (k + 1)).le
  · exact (hsome n).ge

/-- **The counting series of the descending skeleton at `x = e^{−θ}`**: at every `θ > 0`, with `Z_θ`
the charge transform at the unit charge, the unit table and `x = e^{−θ}`,
`Z_θ(R) = Σ_k e^{−θ(k+2)}`, the referenced total `Z_θ(S_k)` of the root's `k`-th production is
`e^{−θ(k+1)}`, and these referenced totals tend to zero. -/
theorem chargeTransform_values (θ : ℝ) (hθ : 0 < θ) :
    descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1) (ENNReal.ofReal (Real.exp
        (-θ)))
        none = ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(θ * ((k : ℝ) + 2)))) ∧
    (∀ k : ℕ, descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1)
        (ENNReal.ofReal (Real.exp (-θ))) (some k) =
      ENNReal.ofReal (Real.exp (-(θ * ((k : ℝ) + 1))))) ∧
    Tendsto (fun k : ℕ => descSkeleton.chargeTransform descSkeleton.unitCharge (fun _ _ => 1)
      (ENNReal.ofReal (Real.exp (-θ))) (some k)) atTop (𝓝 0) := by
  set x := ENNReal.ofReal (Real.exp (-θ)) with hx
  have hx1 : x < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  simp only [chargeTransform_eq_bound]
  refine ⟨?_, fun k => ?_, ?_⟩
  · refine tsum_congr fun k => ?_
    rw [PricedGrammars.Skeleton.ofReal_exp_neg_pow]
    push_cast
    ring_nf
  · change x ^ (k + 1) = _
    rw [PricedGrammars.Skeleton.ofReal_exp_neg_pow]
    push_cast
    ring_nf
  · exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx1).comp (tendsto_add_atTop_nat 1)

end DescendingProductionsWitness

end CountableSkeleton

end PricedGrammars
