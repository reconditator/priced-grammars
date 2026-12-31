/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.PerronDoeblin
public import PricedGrammars.Countable.Law

/-!
# A bounded Perron vector at an infinite root: the strict share-scale bound needs a finite root

One rule `S` with the productions `S → ε` and `S → ⟨S⟩^{2^k}` (`k ≥ 1`), production `k` at
probability `2^{−(k+1)}` (`ε` is production `0`). The skeleton is productive and the law strictly
positive; the mean `M(S, S) = Σ_{k ≥ 1} 2^{−(k+1)}·2^k` is infinite, so the constant `1` is a
bounded Perron vector at the root `∞`. At this root the strict bound "the root lies below the
largest share scale along the family of the law" of
`CountableSkeleton.radius_lt_iSup_shareScale_lawFamily` fails at every positive finite point `y` of
the family and the unit charge (which has a floor): nothing lies above `∞`. So that bound needs a
finite root; the productions of this skeleton have unboundedly many references.

## Main definitions

* `CountableSkeleton.InfiniteRootWitness.burstLoop` — the skeleton.
* `CountableSkeleton.InfiniteRootWitness.burstLoopLaw` — the law `2^{−(k+1)}`.
* `CountableSkeleton.InfiniteRootWitness.boundedPerronVector` — the constant `1` at the root `∞`.

## Main results

* `CountableSkeleton.InfiniteRootWitness.productive`,
  `CountableSkeleton.InfiniteRootWitness.isPositiveLaw_burstLoopLaw` — the hypotheses.
* `CountableSkeleton.InfiniteRootWitness.meanMatrix_eq_top` — `M(S, S) = ∞`.
* `CountableSkeleton.InfiniteRootWitness.not_radius_lt_iSup_shareScale_lawFamily` — the unit charge
  has a floor, and at every positive finite point `y` of the family the root is not below the
  largest share scale along the family.

## Modeling decisions

* Production `0` is `ε`; production `k ≥ 1` has `2^k` references to `S`.

## Scope

* A witness: one rule, one law. It shows the finite root used by the strict bound, not the
  behaviour of the infimum over profiles at an infinite root.

## Tags

witness, countable skeleton, bounded Perron vector, infinite mean, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteRootWitness

/-- **The burst loop** `S → ε | ⟨S⟩^{2^k}` (`k ≥ 1`); production `0` is `ε`. -/
abbrev burstLoop : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ k := if k = 0 then 0 else Finsupp.single () (2 ^ k)

/-- **The law** `2^{−(k+1)}` on the productions of `S`. -/
def burstLoopLaw : burstLoop.ProperLaw where
  productionLaw _ := ⟨fun (k : ℕ) => 2⁻¹ ^ (k + 1), by
    refine ENNReal.summable.hasSum_iff.mpr ?_
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩

theorem burstLoopLaw_rows (R : Unit) (k : ℕ) : burstLoopLaw.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- **The burst loop is productive**: `ε` finishes. -/
theorem productive : burstLoop.Productive := fun _ =>
  .step (0 : ℕ) fun _ h => (h (by simp)).elim

/-- **The law `2^{−(k+1)}` of the burst loop is strictly positive.** -/
theorem isPositiveLaw_burstLoopLaw : IsPositiveLaw burstLoopLaw :=
  fun _ (k : ℕ) => ENNReal.pow_pos (by norm_num) (k + 1)

/-- **The mean `M(S, S)` of the burst loop at the law `2^{−(k+1)}` is infinite.** -/
theorem meanMatrix_eq_top : burstLoop.meanMatrix burstLoopLaw.rows () () = ⊤ := by
  rw [meanMatrix_apply]
  have h : ∀ k : ℕ, burstLoopLaw.rows () (k + 1) *
      (burstLoop.mult () (k + 1) () : ℝ≥0∞) = 2⁻¹ := fun k => by
    rw [burstLoopLaw_rows]
    simp only [Nat.add_one_ne_zero, if_false, Finsupp.single_eq_same, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [pow_succ, mul_assoc, mul_comm, mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ = ∑' k : ℕ, burstLoopLaw.rows () (k + 1) * (burstLoop.mult () (k + 1) () : ℝ≥0∞) :=
        tsum_congr fun k => (h k).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective (fun k : ℕ =>
        burstLoopLaw.rows () k * (burstLoop.mult () k () : ℝ≥0∞))

/-- **The constant `1` is a bounded Perron vector at the root `∞`** of the mean matrix of
`burstLoopLaw`. -/
def boundedPerronVector : (burstLoop.meanMatrix burstLoopLaw.rows).BoundedPerronVector where
  radius := ⊤
  vec := 1
  eq := by
    funext R
    cases R
    rw [NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_unique]
    simp [meanMatrix_eq_top]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **The strict share-scale bound fails at the infinite root**: the unit charge of the burst loop
has a floor, and at every point `y` of the family of the law `burstLoopLaw` with `0 < y < ∞` the
root `∞` is not below the largest share scale there.

Kept, though the proof does not read it: that `y` is positive and finite. The family of a law runs
over the positive finite `y`, its possible solved charges. -/
theorem not_radius_lt_iSup_shareScale_lawFamily :
    burstLoop.HasChargeFloor burstLoop.unitCharge ∧
      ∀ y : Unit → ℝ≥0∞, (∀ R, 0 < y R) → (∀ R, y R ≠ ⊤) →
        ¬ boundedPerronVector.radius <
          ⨆ R, burstLoop.shareScale (burstLoop.lawFamily burstLoop.unitCharge burstLoopLaw y) R :=
  ⟨hasChargeFloor_unitCharge, fun _ _ _ => not_top_lt⟩

end InfiniteRootWitness

end CountableSkeleton

end PricedGrammars

end
