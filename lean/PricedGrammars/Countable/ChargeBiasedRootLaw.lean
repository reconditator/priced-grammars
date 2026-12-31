/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.Finishing

/-!
# The charge-biased root law at depth `k`

For a row function `Q` and a charge `γ`, the expected charge at depth `k` of a derivation
from `R` is `(M_Q^k d^γ_Q)(R)` (generation `0` is the root). Split by the production `p` applied
at the root, the part carried by `p` is `Q(p|R)` times the *generation charge through `p`*: `γ(p)`
at `k = 0`, and `Σ_S c_p(S)(M_Q^{k−1} d^γ_Q)(S)` at `k ≥ 1`. The *depth-`k` charge-biased root
law* at `R` is the ratio
`𝔼[charge of generation k; root production p]/𝔼[charge of generation k]`
`= Q(p|R)·(generation charge through p)/(M_Q^k d^γ_Q)(R)`,
a probability row at every rule where `(M_Q^k d^γ_Q)(R)` is positive and finite. Summed over the
generations with the weights `𝔰^{−k}`, the generation charges through `p` give the production
charge of `p` at the discounted expected charge, `Γ̄^{γ,𝔰}_Q(p)`, whose ratio to `𝔰Γ̄^{γ,𝔰}_Q(R)` is
the read-off at share scale `𝔰`.

## Main definitions

* `CountableSkeleton.generationChargeThrough` — the generation charge through a production.
* `CountableSkeleton.ProperLaw.chargeBiasedRootLaw` — the depth-`k` charge-biased root law, as
  rows.

## Main results

* `CountableSkeleton.tsum_rows_mul_generationChargeThrough` — any row function: the root split
  `Σ_p Q(p|R)·(generation charge through p) = (M_Q^k d^γ_Q)(R)`.
* `CountableSkeleton.ProperLaw.tsum_chargeBiasedRootLaw` — the depth-`k` charge-biased root law is
  a probability row where `(M_Q^k d^γ_Q)(R)` is positive and finite.
* `CountableSkeleton.prodChargeAtDiscounted_eq_tsum_generationChargeThrough` — any row
  function, any `𝔰`: `Γ̄^{γ,𝔰}_Q(p) = Σ_k 𝔰^{−k}·(generation charge of generation k through p)`.

## Modeling decisions

* **Kernel form.** The expectations over generations are read through the mean matrix and the
  charge per node (sums over generations in `[0, ∞]`); no law on infinite derivations is used. For a
  law they are the expected charges at each depth, finite derivations or not.
* **Rows with `[0, ∞]` division.** The root law is defined at every rule; where
  `(M_Q^k d^γ_Q)(R)` is `0` or `∞` its value is a junk value of the division and it is not a
  probability row. A law that is read, not installed.

## Scope

* No limit as `k → ∞` and no comparison with the read-off near the threshold is stated here.

## Tags

countable skeleton, generation, charge, root law, size-biased law, read-off at a share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The generation charge through a production** `p` of `R`, per unit of `Q(p|R)`: the expected
charge at depth `k` of a derivation whose root applies `p` — `γ(p)` at `k = 0`, and
`Σ_S c_p(S)(M_Q^{k−1} d^γ_Q)(S)` at `k ≥ 1`. -/
def generationChargeThrough (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ℕ → ∀ R, G.Production R → ℝ≥0∞
  | 0 => fun R p => γ R p
  | k + 1 => fun R p => ∑ S ∈ (G.mult R p).support,
      (G.mult R p S : ℝ≥0∞) * (G.meanMatrix Q ^ k • G.chargePerNode γ Q) S

variable {G}

/-- **The depth-`k` charge-biased root law** at `R`:
`𝔼[charge of generation k; root production p]/𝔼[charge of generation k]`, that is
`Q(p|R)·(generation charge through p)/(M_Q^k d^γ_Q)(R)`. JUNK VALUE: where `(M_Q^k d^γ_Q)(R)` is `0`
or `∞` the value is that of the `[0, ∞]` division and the row is not a probability row. -/
def ProperLaw.chargeBiasedRootLaw (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (k : ℕ) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => Q.rows R p * G.generationChargeThrough γ Q.rows k R p /
    (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R

theorem generationChargeThrough_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    G.generationChargeThrough γ Q 0 R p = γ R p := rfl

theorem generationChargeThrough_succ (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (k : ℕ) (R : V) (p : G.Production R) :
    G.generationChargeThrough γ Q (k + 1) R p = ∑ S ∈ (G.mult R p).support,
      (G.mult R p S : ℝ≥0∞) * (G.meanMatrix Q ^ k • G.chargePerNode γ Q) S := rfl

theorem ProperLaw.chargeBiasedRootLaw_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (k : ℕ) (R : V) (p : G.Production R) :
    Q.chargeBiasedRootLaw γ k R p = Q.rows R p * G.generationChargeThrough γ Q.rows k R p /
      (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R := rfl

/-- **The root split of the expected charge at depth `k`**:
`Σ_p Q(p|R)·(generation charge through p) = (M_Q^k d^γ_Q)(R)`, for any row function. -/
theorem tsum_rows_mul_generationChargeThrough (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (k : ℕ) (R : V) :
    ∑' p, Q R p * G.generationChargeThrough γ Q k R p =
      (G.meanMatrix Q ^ k • G.chargePerNode γ Q) R := by
  cases k with
  | zero => simp [generationChargeThrough_zero, chargePerNode_apply]
  | succ k =>
    rw [(NonnegKernel.pow_succ_smul _ k _).2, meanMatrix_smul_apply]
    rfl

/-- **The depth-`k` charge-biased root law is a probability row** at a rule where the expected
charge at depth `k` is positive and finite. -/
theorem ProperLaw.tsum_chargeBiasedRootLaw (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    (k : ℕ) {R : V} (h0 : (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R ≠ 0)
    (htop : (G.meanMatrix Q.rows ^ k • G.chargePerNode γ Q.rows) R ≠ ⊤) :
    ∑' p, Q.chargeBiasedRootLaw γ k R p = 1 := by
  simp only [chargeBiasedRootLaw_apply, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_rows_mul_generationChargeThrough,
    ENNReal.mul_inv_cancel h0 htop]

/-- **The production charge at the discounted expected charge, by generations**:
`Γ̄^{γ,𝔰}_Q(p) = Σ_k 𝔰^{−k}·(generation charge of generation k through p)`, for any row function
and any `𝔰`. -/
theorem prodChargeAtDiscounted_eq_tsum_generationChargeThrough
    (γ : ∀ R, G.Production R → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (s : ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.prodChargeAtDiscounted γ Q s R p =
      ∑' k, s⁻¹ ^ k * G.generationChargeThrough γ Q k R p := by
  rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, one_mul, generationChargeThrough_zero,
    prodChargeAtDiscounted_apply, prodCharge]
  congr 1
  simp only [generationChargeThrough_succ, discountedExpectedCharge_apply, Finset.mul_sum,
    ← ENNReal.tsum_mul_left]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun S _ => tsum_congr fun n => ?_
  ring

end CountableSkeleton

end PricedGrammars

end
