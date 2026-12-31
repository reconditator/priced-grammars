/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PlugInConsistency

/-!
# Witness: counts that are not anchored with the right solution and the wrong charge

At a positive charge whose expected value at the start is finite, and for counts of finite support
that conserve flow, are anchored at the start and converge per draw, with a charge floor or
converging visits at each visited rule, the solved charges of the counts converge to the expected
charge of the limit law exactly when the charge per draw does
(`CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge`). That the charge per draw
converges when the solutions do is stated for counts anchored at the start. Here are counts of
finite support that use a loop the start does not reach: the solution at the start is the law's
expected charge, and the charge per draw is one above it.

## Main definitions

* `CountableSkeleton.UnanchoredCountsWitness.skeleton` — a start with two productions without
  references, and countably many rules with a loop.
* `CountableSkeleton.UnanchoredCountsWitness.counts` — the row of the start plus one use of a loop
  at a rule the start does not reach.

## Main results

* `CountableSkeleton.UnanchoredCountsWitness.counts_readings` — the solution at the start, the only
  rule the law visits from it, is the law's expected charge `1` for every `n`, and the charge per
  draw is two.

## Modeling decisions

* The counts are a sequence of count vectors for one draw (root mass one at the start), so the
  counts per draw are the counts themselves; their values are in `[0, ∞]`, finite at every
  production, and they are not drawn.

## Scope

* One skeleton, one law, the unit charge and one family of counts.
* That the solutions converge when the charge per draw does, for counts that are not anchored, is
  `CountableSkeleton.tendsto_countSystemSolution_of_tendsto_charge`: anchoring serves the other
  direction only.

## Tags

witness, count system, plug-in estimate, charge per draw, anchoring
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace UnanchoredCountsWitness

/-- **The skeleton**: a start `none` with two productions without references, and for every `j` a
rule with a production referencing itself (`true`) and one without references (`false`). -/
abbrev skeleton : CountableSkeleton (Option ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R b := R.elim 0 fun j => if b then Finsupp.single (some j) 1 else 0

/-- **The witness law** `(1/2, 1/2)` at every rule. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fun _ => 2⁻¹, ENNReal.summable.hasSum_iff.2 (by
    rw [tsum_bool, ENNReal.inv_two_add_inv_two])⟩

theorem law_rows (R : Option ℕ) (b : Bool) : law.rows R b = 2⁻¹ := rfl

/-- **The witness counts** for one draw from the start: the law's row at the start and one use of
the loop at the rule `n`. -/
def counts (n : ℕ) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R b =>
  R.elim 2⁻¹ fun j => if j = n ∧ b = true then 1 else 0

theorem ruleMass_counts (n : ℕ) (R : Option ℕ) :
    skeleton.ruleMass (counts n) R = R.elim 1 fun j => if j = n then 1 else 0 := by
  rw [ruleMass_apply, tsum_bool]
  cases R <;> simp [counts, ENNReal.inv_two_add_inv_two]

/-- **The witness counts conserve flow** on the witness skeleton, with root mass one at the start
only. -/
theorem conservesFlow_counts (n : ℕ) :
    skeleton.ConservesFlow (counts n) (Pi.single none 1) := by
  intro R
  rw [ruleMass_counts, countInflow]
  simp only [meanMatrix_apply, tsum_bool]
  rw [ENNReal.tsum_option]
  cases R with
  | none => simp
  | some i =>
    rw [tsum_eq_single i fun j hj => by simp [hj]]
    simp [counts]

theorem finite_support_counts (n : ℕ) :
    {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite := by
  refine (((({none, some n} : Finset (Option ℕ)).sigma
    fun _ => (univ : Finset Bool)).finite_toSet)).subset ?_
  rintro ⟨R, b⟩ h
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, and_true]
  cases R with
  | none => simp
  | some j =>
    have hj : j = n := by
      by_contra hj
      exact h (if_neg fun h' => hj h'.1)
    simp [hj]

theorem counts_ne_top (n : ℕ) (R : Option ℕ) (b : Bool) : counts n R b ≠ ⊤ := by
  cases R with
  | none => exact ENNReal.inv_ne_top.2 two_ne_zero
  | some j =>
    change (if j = n ∧ b = true then (1 : ℝ≥0∞) else 0) ≠ ⊤
    split_ifs <;> simp

/-- On the witness skeleton a production charge at the start is one, at the unit charge. -/
theorem prodCharge_none (x : Option ℕ → ℝ≥0∞) (b : Bool) :
    skeleton.prodCharge skeleton.unitCharge (R := none) x b = 1 := by
  simp [prodCharge, unitCharge]

theorem expectedCharge_law_none :
    skeleton.expectedCharge skeleton.unitCharge law.rows none = 1 := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge, tsum_bool, prodCharge_none,
    prodCharge_none, mul_one, mul_one, law_rows, law_rows, ENNReal.inv_two_add_inv_two]

/-- **The solution at the start is `1` for the witness counts**, for every `n`, at the unit charge;
it is the expected charge of the witness law
(`CountableSkeleton.UnanchoredCountsWitness.counts_readings`). -/
theorem countSystemSolution_counts_none (n : ℕ) :
    skeleton.countSystemSolution skeleton.unitCharge (counts n) none = 1 := by
  have hm : skeleton.ruleMass (counts n) none = 1 := ruleMass_counts n none
  have h := isCountSystemSolution_countSystemSolution skeleton.unitCharge (counts n) none
    (by simp [hm]) (by simp [hm])
  rw [hm, one_mul, tsum_bool, prodCharge_none, prodCharge_none, mul_one, mul_one] at h
  exact h.trans ENNReal.inv_two_add_inv_two

/-- From the start of the witness skeleton the witness law visits no other rule. -/
theorem treeLawVisitation_law_some (j : ℕ) :
    skeleton.treeLawVisitation law.rows none (some j) = 0 := by
  by_contra h
  have hp := (NonnegKernel.green_apply_ne_zero_iff _ _ _).1 h
  rcases Relation.ReflTransGen.cases_head hp with h0 | ⟨T, hT, -⟩
  · exact Option.some_ne_none j h0.symm
  · obtain ⟨p, -, hp⟩ := (meanMatrix_ne_zero_iff _ _ _).1 hT
    exact hp rfl

/-- **The witness counts converge at every production** to the expected uses of the witness law from
the start of the witness skeleton. -/
theorem tendsto_counts (R : Option ℕ) (b : Bool) :
    Tendsto (fun n => counts n R b) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows none R b)) := by
  refine tendsto_const_nhds.congr' ?_
  cases R with
  | none =>
    refine Eventually.of_forall fun n => ?_
    have h1 : skeleton.treeLawVisitation law.rows none none = 1 := by
      rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same,
        NonnegKernel.smul_apply]
      refine (congrArg _ (ENNReal.tsum_eq_zero.2 fun T => ?_)).trans (add_zero 1)
      cases T with
      | none =>
        rw [NonnegKernel.transpose_apply, meanMatrix_apply, tsum_bool]
        simp
      | some j => rw [treeLawVisitation_law_some, mul_zero]
    rw [treeLawExpectedUses_apply, h1, one_mul]
    rfl
  | some j =>
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [treeLawExpectedUses_apply, treeLawVisitation_law_some, zero_mul]
    exact (if_neg fun h => hn.ne h.1).symm

/-- **The charge per draw** of the witness counts is two, for every `n`, at the unit charge. -/
theorem tsum_counts (n : ℕ) :
    ∑' R, ∑' b, counts n R b * (skeleton.unitCharge R b : ℝ≥0∞) = 2 := by
  have h : ∀ R, ∑' b, counts n R b * (skeleton.unitCharge R b : ℝ≥0∞) =
      R.elim 1 fun j => if j = n then 1 else 0 := fun R => by
    rw [← ruleMass_counts, ruleMass_apply]
    simp [unitCharge]
  simp_rw [h]
  rw [ENNReal.tsum_option]
  simp only [Option.elim_none, Option.elim_some, tsum_ite_eq]
  norm_num

/-- **The witness counts are not anchored** at the start of the witness skeleton: they use a loop
the start does not reach.
-/
theorem not_isAnchored_counts (n : ℕ) :
    ¬ skeleton.IsAnchored (counts n) (Pi.single none 1) := fun h => by
  have h1 := countSystemSolution_eq_tsum_div (s := none) skeleton.unitCharge (by simp) (by simp)
    (fun R hR => Pi.single_eq_of_ne hR _) (conservesFlow_counts n) h (finite_support_counts n)
    (counts_ne_top n)
  rw [countSystemSolution_counts_none, tsum_counts, Pi.single_eq_same, div_one] at h1
  norm_num at h1

/-- **Without anchoring the solutions may converge to the expected charge and the charge per draw to
another value**: at the unit charge and under the witness law, positive on every production, the
witness counts, of finite support, which conserve flow with root mass one at the start only and are
not anchored there, converge at every production to the law's expected uses; the law visits no other
rule from the start, the solution at the start is its expected charge `1` for every `n`, and the
charge per draw is `2`. -/
theorem counts_readings :
    (∀ R b, law.rows R b ≠ 0) ∧
    (∀ n, skeleton.ConservesFlow (counts n) (Pi.single none 1) ∧
      ¬ skeleton.IsAnchored (counts n) (Pi.single none 1) ∧
      {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite ∧
      ∀ R b, counts n R b ≠ ⊤) ∧
    (∀ R b, Tendsto (fun n => counts n R b) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows none R b))) ∧
    (∀ j, skeleton.treeLawVisitation law.rows none (some j) = 0) ∧
    skeleton.expectedCharge skeleton.unitCharge law.rows none = 1 ∧
    (∀ n, skeleton.countSystemSolution skeleton.unitCharge (counts n) none = 1) ∧
    ∀ n, ∑' R, ∑' b, counts n R b * (skeleton.unitCharge R b : ℝ≥0∞) = 2 :=
  ⟨fun _ _ => ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top, fun n => ⟨conservesFlow_counts n,
    not_isAnchored_counts n, finite_support_counts n, counts_ne_top n⟩, tendsto_counts,
    treeLawVisitation_law_some, expectedCharge_law_none, countSystemSolution_counts_none,
    tsum_counts⟩

end UnanchoredCountsWitness

end CountableSkeleton

end PricedGrammars
