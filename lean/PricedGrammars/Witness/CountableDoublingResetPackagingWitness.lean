/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ClassDLimitTheorems
public import PricedGrammars.Witness.CountableDoublingResetWitness

/-!
# The doubling-reset law packaged: class D, no bounded density against `u^pf`, as one name

The doubling-reset law `CountableSkeleton.DoublingResetWitness.doublingResetLaw` is in class D
(`CountableSkeleton.DoublingResetWitness.isClassD`), and no power of its mean matrix has a bounded
density with respect to its left vector `u(i) = 2^{−(i+1)}`
(`CountableSkeleton.DoublingResetWitness.not_exists_bounded_density`). This module identifies that
vector with the left Perron vector `u^pf` of class D
(`CountableSkeleton.IsClassD.leftPerronVector`, normalised by `⟨u^pf, v^pf⟩ = 1` against the
chosen `v^pf`), up to a positive finite factor, and states the conjunction with the density taken
against `u^pf`: class D does not give a bounded density with respect to `u^pf` at any power.

## Main results

* `DoublingResetWitness.leftVector_eq_smul_leftPerronVector` — for every class-D witness the
  witness's left vector is `κ·u^pf`, `κ ∈ (0, ∞)`.
* `DoublingResetWitness.isClassD_and_not_exists_bounded_density` — the law is in class D; for
  every class-D witness `hD`, `u = κ·u^pf` for some `κ ∈ (0, ∞)`, and for every `t` no finite `C`
  bounds `M^t(i, j) ≤ C·u^pf(j)` for all rules `i`, `j`.

## Modeling decisions

* `u^pf` is read through any proof `hD` of class D: its value does not depend on the proof
  (proofs of a proposition are equal), and the factor `κ` is `Σ_i u(i)·v^pf(i)`.
* The identification uses the uniqueness of the normalised left eigenvector of class D
  (`CountableSkeleton.IsClassD.perronTriple`).

## Scope

One law on one skeleton.

## Tags

witness, countable skeleton, class D, bounded density, left Perron vector
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace DoublingResetWitness

/-- **The left vector `u(i) = 2^{−(i+1)}` of the doubling-reset law is the left Perron vector of
class D up to a factor**: for every class-D witness, `u = κ·u^pf` for some `κ ∈ (0, ∞)`. -/
theorem leftVector_eq_smul_leftPerronVector
    (hD : doublingReset.IsClassD doublingResetLaw.rows) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ leftVector = κ • hD.leftPerronVector := by
  obtain ⟨-, -, -, -, -, hP, huniq⟩ := hD.perronTriple
  have hρ : hD.perronVector.radius = 1 := ((hP boundedPerronVector).1).symm
  set κ := ∑' i, leftVector i * hD.perronVector.vec i
  obtain ⟨b, hb⟩ := hD.perronVector.upper
  obtain ⟨a, ha, hlow⟩ := hD.perronVector.lower
  have hκ0 : κ ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)).ne'
    exact ENNReal.mul_pos (by simp [leftVector])
      (lt_of_lt_of_le (by exact_mod_cast ha) (hlow 0)).ne'
  have hκtop : κ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' i, leftVector i * b) ?_ (ENNReal.tsum_le_tsum fun i =>
      mul_le_mul' le_rfl (hb i))
    rw [ENNReal.tsum_mul_right, tsum_leftVector, one_mul]
    exact ENNReal.coe_ne_top
  have hw := huniq (κ⁻¹ • leftVector) ?_ ?_
  · refine ⟨κ, hκ0, hκtop, ?_⟩
    rw [← hw, smul_smul, ENNReal.mul_inv_cancel hκ0 hκtop, one_smul]
  · rw [hρ, one_smul, smul_comm]
    congr 1
    funext j
    rw [NonnegKernel.smul_apply, ← tsum_leftVector_mul_meanMatrix j]
    exact tsum_congr fun i => by rw [NonnegKernel.transpose_apply, mul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.inv_mul_cancel hκ0 hκtop]

/-- **Class D without a bounded density against `u^pf` at any power**: the doubling-reset law is
in class D, and for every class-D witness the left vector of the law is a positive finite
multiple of `u^pf` and, at every power `t`, no finite `C` has `M^t(i, j) ≤ C·u^pf(j)` at all
rules `i`, `j`. -/
theorem isClassD_and_not_exists_bounded_density :
    doublingReset.IsClassD doublingResetLaw.rows ∧
      ∀ hD : doublingReset.IsClassD doublingResetLaw.rows,
        (∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ leftVector = κ • hD.leftPerronVector) ∧
        ∀ t : ℕ, ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i j : ℕ,
          (doublingReset.meanMatrix doublingResetLaw.rows ^ t) i j ≤
            C * hD.leftPerronVector j := by
  refine ⟨isClassD, fun hD => ⟨leftVector_eq_smul_leftPerronVector hD, fun t ⟨C, hC, hle⟩ => ?_⟩⟩
  obtain ⟨κ, hκ0, hκtop, hu⟩ := leftVector_eq_smul_leftPerronVector hD
  refine not_exists_bounded_density t ⟨C * κ⁻¹, ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.2 hκ0),
    fun i j => (hle i j).trans_eq ?_⟩
  rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_assoc κ⁻¹,
    ENNReal.inv_mul_cancel hκ0 hκtop, one_mul]

end DoublingResetWitness

end CountableSkeleton

end PricedGrammars
