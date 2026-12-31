/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FlowsAndUses

/-!
# Witness: counts of infinite support with the right solution and the wrong charge

At a positive charge whose expected value at the start is finite, and for counts of finite support
and finite entries that conserve flow with root mass at the start only, are anchored there and
converge per draw at the productions of nonzero expected uses, with a charge floor or converging
visits at each visited rule, the solved charges of the counts converge to the expected charge of the
limit law exactly when the charge per draw does
(`CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge`). That the charge per draw
converges when the solutions do is stated for counts of finite support. Here are anchored counts of
infinite support whose solution is the law's expected charge at every rule, while the charge per
draw stays two above it.

## Main definitions

* `CountableSkeleton.InfiniteSupportWitness.skeleton` — countably many chains of doublings, all
  referenced from one start.
* `CountableSkeleton.InfiniteSupportWitness.counts` — the expected uses of a law plus those of an
  invariant measure of its mean matrix carried by one of the chains.

## Main results

* `CountableSkeleton.InfiniteSupportWitness.counts_readings` — the solution is the law's expected
  charge at every rule for every `n`, and the charge per draw is the law's plus two.

## Modeling decisions

* The counts are a sequence of count vectors for one draw (root mass one at the start), so the
  counts per draw are the counts themselves; their values are in `[0, ∞]`, finite at every
  production, and they are not drawn.

## Scope

* One skeleton, one law, the unit charge and one family of counts.
* That the solutions converge when the charge per draw does, for counts of infinite support, is
  `CountableSkeleton.tendsto_countSystemSolution_of_tendsto_charge`: finite support serves the other
  direction only.

## Tags

witness, count system, plug-in estimate, charge per draw, infinite support, invariant measure
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace InfiniteSupportWitness

/-- **The productions**: one for every pair `(j, k)` at the start `none`, and one at every other
rule. -/
abbrev Prod : Option (ℕ × ℕ) → Type
  | none => ℕ × ℕ
  | some _ => Unit

/-- **The references**: the production `(j, k)` of the start references the rule `(j, k)`; the rule
`(j, k + 1)` references `(j, k)` twice and `(j, 0)` references nothing. -/
def refs : ∀ R, Prod R → Option (ℕ × ℕ) →₀ ℕ
  | none, x => Finsupp.single (some x) 1
  | some (_, 0), _ => 0
  | some (j, k + 1), _ => Finsupp.single (some (j, k)) 2

/-- **The skeleton**: countably many chains of doublings, all referenced from one start. -/
abbrev skeleton : CountableSkeleton (Option (ℕ × ℕ)) where
  Production := Prod
  countable R := by cases R <;> infer_instance
  nonempty R := by cases R <;> infer_instance
  mult := refs

/-- The start's row `2^{-(j+1)}·3·4^{-(k+1)}`. -/
def startRow (x : ℕ × ℕ) : ℝ≥0∞ := 2⁻¹ ^ (x.1 + 1) * (3 * 4⁻¹ ^ (x.2 + 1))

/-- `Σ_k 3·4^{-(k+1)}·3^k = 3`. -/
theorem tsum_three_mul_pow : ∑' k : ℕ, (3 * 4⁻¹ ^ (k + 1) * 3 ^ k : ℝ≥0∞) = 3 := by
  have h1 : (4⁻¹ : ℝ≥0∞) * 3 + 4⁻¹ = 1 := by
    rw [← mul_add_one, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have h : ∀ k : ℕ, (3 * 4⁻¹ ^ (k + 1) * 3 ^ k : ℝ≥0∞) = 3 * 4⁻¹ * (4⁻¹ * 3) ^ k := fun k => by
    rw [pow_succ, mul_pow]
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    show (1 : ℝ≥0∞) - 4⁻¹ * 3 = 4⁻¹ from ENNReal.sub_eq_of_eq_add_rev
      (ENNReal.mul_ne_top (by simp) (by norm_num)) h1.symm, inv_inv, mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

/-- `Σ_k 3·4^{-(k+1)} = 1`. -/
theorem tsum_three_mul_inv_pow : ∑' k : ℕ, (3 * 4⁻¹ ^ (k + 1) : ℝ≥0∞) = 1 := by
  have h1 : (3 * 4⁻¹ : ℝ≥0∞) + 4⁻¹ = 1 := by
    rw [← add_one_mul, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have h2 : (1 : ℝ≥0∞) - 4⁻¹ = 3 * 4⁻¹ := ENNReal.sub_eq_of_eq_add (by simp) h1.symm
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, h2, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (ENNReal.mul_ne_top (by norm_num) (by simp))]

/-- A series over the start's row of a function of the position `k` along a chain is the series over
`k` with weights `3·4^{-(k+1)}`. -/
theorem tsum_startRow_mul (f : ℕ → ℝ≥0∞) :
    ∑' x : ℕ × ℕ, startRow x * f x.2 = ∑' k : ℕ, 3 * 4⁻¹ ^ (k + 1) * f k := by
  rw [ENNReal.tsum_prod']
  simp only [startRow, mul_assoc]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem tsum_startRow : ∑' x, startRow x = 1 := by
  have h := tsum_startRow_mul fun _ => 1
  simpa only [mul_one, tsum_three_mul_inv_pow] using h

/-- **The law**: the start's row, and the one production at every other rule. -/
def law : skeleton.ProperLaw where
  productionLaw
    | none => ⟨startRow, ENNReal.summable.hasSum_iff.2 tsum_startRow⟩
    | some _ => PMF.pure ()

theorem law_rows_none (x : ℕ × ℕ) : law.rows none x = startRow x := rfl

theorem law_rows_some (x : ℕ × ℕ) (p : Unit) : law.rows (some x) p = 1 := by
  change PMF.pure () p = 1
  simp

theorem startRow_ne_zero (x : ℕ × ℕ) : startRow x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))

/-- The mean matrix from the start is the start's row. -/
theorem meanMatrix_none (x : ℕ × ℕ) : skeleton.meanMatrix law.rows none (some x) = startRow x := by
  rw [meanMatrix_apply]
  refine Eq.trans (tsum_eq_single (β := ℕ × ℕ) x fun y hy => ?_) ?_
  · change _ * ((Finsupp.single (some y) 1 : Option (ℕ × ℕ) →₀ ℕ) (some x) : ℝ≥0∞) = 0
    rw [Finsupp.single_eq_of_ne fun h => hy (Option.some.inj h).symm, Nat.cast_zero, mul_zero]
  · change _ * ((Finsupp.single (some x) 1 : Option (ℕ × ℕ) →₀ ℕ) (some x) : ℝ≥0∞) = _
    rw [Finsupp.single_eq_same, Nat.cast_one, mul_one, law_rows_none]

/-- The mean matrix at a chain rule is the reference count of its one production. -/
theorem meanMatrix_some (x : ℕ × ℕ) (S : Option (ℕ × ℕ)) :
    skeleton.meanMatrix law.rows (some x) S = (refs (some x) () S : ℝ≥0∞) := by
  rw [meanMatrix_apply]
  refine Eq.trans (tsum_eq_single (β := Unit) () fun y hy => absurd rfl hy) ?_
  rw [law_rows_some, one_mul]

/-- **The law's expected charge at the start is finite** at the unit charge. -/
theorem expectedCharge_law_ne_top :
    skeleton.expectedCharge skeleton.unitCharge law.rows none ≠ ⊤ := by
  set z : Option (ℕ × ℕ) → ℝ≥0∞ := fun R => R.elim 4 fun x => 3 ^ x.2 with hz
  have hle : skeleton.expectedCharge skeleton.unitCharge law.rows ≤ z := by
    refine expectedCharge_le_of_le fun R => ?_
    rw [Pi.add_apply, chargePerNode_unitCharge, Pi.one_apply, meanMatrix_smul_apply]
    match R with
    | none =>
      refine le_of_eq ?_
      have h : ∑' x : ℕ × ℕ, startRow x * 3 ^ x.2 = 3 :=
        (tsum_startRow_mul fun k => 3 ^ k).trans tsum_three_mul_pow
      change (1 : ℝ≥0∞) + ∑' x : ℕ × ℕ, startRow x * _ = 4
      rw [show (4 : ℝ≥0∞) = 1 + 3 by norm_num, ← h]
      congr 1
      refine tsum_congr fun x => ?_
      change _ * ∑ S ∈ (Finsupp.single (some x) 1 : Option (ℕ × ℕ) →₀ ℕ).support, _ = _
      rw [Finsupp.support_single _ one_ne_zero, sum_singleton]
      simp [refs, hz]
    | some (j, 0) =>
      simp [refs, hz]
    | some (j, k + 1) =>
      have h : (1 : ℝ≥0∞) + 2 * 3 ^ k ≤ 3 ^ (k + 1) := by
        rw [pow_succ', show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]
        exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine Eq.trans (tsum_eq_single (β := Unit) () fun y hy => absurd rfl hy) ?_
      rw [law_rows_some, one_mul]
      change ∑ S ∈ (Finsupp.single (some (j, k)) 2 : Option (ℕ × ℕ) →₀ ℕ).support, _ = _
      rw [Finsupp.support_single _ two_ne_zero, sum_singleton]
      simp [refs, hz]
  exact ne_top_of_le_ne_top (by simp [hz]) (hle none)

/-- **An invariant measure carried by the chain `n`**: `2^{-k}` at the rule `(n, k)`. -/
def chainMeasure (n : ℕ) : Option (ℕ × ℕ) → ℝ≥0∞ := fun R =>
  R.elim 0 fun x => if x.1 = n then 2⁻¹ ^ x.2 else 0

theorem chainMeasure_mem_invariantMeasureCone (n : ℕ) :
    chainMeasure n ∈ skeleton.invariantMeasureCone law.rows := by
  refine ⟨funext fun R => ?_, fun R => ?_⟩
  · rw [NonnegKernel.smul_apply]
    simp only [NonnegKernel.transpose_apply]
    match R with
    | none =>
      refine ENNReal.tsum_eq_zero.2 fun T => ?_
      match T with
      | none => exact mul_zero _
      | some (j, 0) => rw [meanMatrix_some]; simp [refs]
      | some (j, k + 1) => rw [meanMatrix_some]; simp [refs]
    | some (j, k) =>
      rw [tsum_eq_single (some (j, k + 1)) fun T hT => ?_, meanMatrix_some]
      · have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
        change ((Finsupp.single (some (j, k)) 2 : Option (ℕ × ℕ) →₀ ℕ) (some (j, k)) : ℝ≥0∞) *
          (if j = n then 2⁻¹ ^ (k + 1) else 0) = if j = n then 2⁻¹ ^ k else 0
        rw [Finsupp.single_eq_same, Nat.cast_ofNat]
        split_ifs
        · rw [pow_succ', ← mul_assoc, h2, one_mul]
        · rw [mul_zero]
      · match T with
        | none => exact mul_zero _
        | some (i, 0) => rw [meanMatrix_some]; simp [refs]
        | some (i, m + 1) =>
          rw [meanMatrix_some]
          change ((Finsupp.single (some (i, m)) 2 : Option (ℕ × ℕ) →₀ ℕ) (some (j, k)) : ℝ≥0∞) * _
            = 0
          rw [Finsupp.single_eq_of_ne fun h => hT (by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl), Nat.cast_zero, zero_mul]
  · match R with
    | none => exact ENNReal.zero_ne_top
    | some x =>
      change (if x.1 = n then (2⁻¹ : ℝ≥0∞) ^ x.2 else 0) ≠ ⊤
      split_ifs
      · exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
      · exact ENNReal.zero_ne_top

/-- The total mass of the invariant measure is two. -/
theorem tsum_chainMeasure (n : ℕ) : ∑' R, chainMeasure n R = 2 := by
  rw [ENNReal.tsum_option]
  change 0 + ∑' x : ℕ × ℕ, (if x.1 = n then (2⁻¹ : ℝ≥0∞) ^ x.2 else 0) = 2
  rw [zero_add, ENNReal.tsum_prod', tsum_eq_single n fun j hj => by simp [hj]]
  simp only [if_true]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- The visits of the counts: the law's from the start, plus the invariant measure of the
chain `n`. -/
def visits (n : ℕ) : Option (ℕ × ℕ) → ℝ≥0∞ :=
  skeleton.treeLawVisitation law.rows none + chainMeasure n

/-- **The counts** for one draw from the start: the law's expected uses, plus those of the invariant
measure of the chain `n`. -/
def counts (n : ℕ) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R p => visits n R * law.rows R p

theorem treeLawVisitation_law_ne_zero (R : Option (ℕ × ℕ)) :
    skeleton.treeLawVisitation law.rows none R ≠ 0 := by
  match R with
  | none => exact treeLawVisitation_self_ne_zero _ _
  | some x =>
    exact treeLawVisitation_ne_zero_of_meanMatrix_ne_zero (treeLawVisitation_self_ne_zero _ _)
      (by rw [meanMatrix_none]; exact startRow_ne_zero x)

theorem treeLawVisitation_law_ne_top (R : Option (ℕ × ℕ)) :
    skeleton.treeLawVisitation law.rows none R ≠ ⊤ :=
  treeLawVisitation_ne_top_of_expectedCharge_ne_top (γ := skeleton.unitCharge)
    (fun _ _ => one_pos) law expectedCharge_law_ne_top R

theorem visits_ne_zero (n : ℕ) (R : Option (ℕ × ℕ)) : visits n R ≠ 0 := fun h =>
  treeLawVisitation_law_ne_zero R (add_eq_zero.1 h).1

theorem visits_ne_top (n : ℕ) (R : Option (ℕ × ℕ)) : visits n R ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨treeLawVisitation_law_ne_top R,
    (chainMeasure_mem_invariantMeasureCone n).2 R⟩

/-- **The counts conserve flow** with root mass one at the start only, on the skeleton of countably
many chains of doublings referenced from one start. -/
theorem conservesFlow_counts (n : ℕ) :
    skeleton.ConservesFlow (counts n) (Pi.single none 1) :=
  conservesFlow_treeLawVisitation_add_mul (chainMeasure_mem_invariantMeasureCone n)

/-- **The counts are anchored** at the start, on the skeleton of countably many chains of doublings
referenced from one start. -/
theorem isAnchored_counts (n : ℕ) : skeleton.IsAnchored (counts n) (Pi.single none 1) := by
  intro R _
  refine ⟨none, by simp, ?_⟩
  match R with
  | none => exact Relation.ReflTransGen.refl
  | some x =>
    refine Relation.ReflTransGen.single ⟨x, mul_ne_zero (visits_ne_zero n none)
      (startRow_ne_zero x), ?_⟩
    change (Finsupp.single (some x) 1 : Option (ℕ × ℕ) →₀ ℕ) (some x) ≠ 0
    simp

theorem counts_ne_top (n : ℕ) (R : Option (ℕ × ℕ)) (p : skeleton.Production R) :
    counts n R p ≠ ⊤ :=
  ENNReal.mul_ne_top (visits_ne_top n R)
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((law.productionLaw R).coe_le_one p))

/-- **The counts converge at every production** to the law's expected uses, on the skeleton of
countably many chains of doublings referenced from one start. -/
theorem tendsto_counts (R : Option (ℕ × ℕ)) (p : skeleton.Production R) :
    Tendsto (fun n => counts n R p) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows none R p)) := by
  refine tendsto_const_nhds.congr' ?_
  have hR : ∀ᶠ n in atTop, chainMeasure n R = 0 := by
    match R with
    | none => exact Eventually.of_forall fun _ => rfl
    | some x =>
      filter_upwards [eventually_gt_atTop x.1] with n hn
      exact if_neg hn.ne
  filter_upwards [hR] with n hn
  rw [counts, visits, Pi.add_apply, hn, add_zero, treeLawExpectedUses_apply]

/-- **The charge per draw** of the counts `counts n` at the unit charge is the law's expected charge
at the start plus two, for every `n`. Here the skeleton is `InfiniteSupportWitness.skeleton` and the
law is `InfiniteSupportWitness.law`. -/
theorem tsum_counts (n : ℕ) :
    ∑' R, ∑' p, counts n R p * (skeleton.unitCharge R p : ℝ≥0∞) =
      skeleton.expectedCharge skeleton.unitCharge law.rows none + 2 := by
  have h : ∀ R, ∑' p, counts n R p * (skeleton.unitCharge R p : ℝ≥0∞) = visits n R := fun R => by
    rw [← ruleMass_expectedUses law (visits n) R, ruleMass_apply]
    simp [unitCharge, counts]
  simp_rw [h, visits, Pi.add_apply]
  rw [ENNReal.tsum_add, tsum_chainMeasure, expectedCharge_eq_tsum_treeLawVisitation_mul,
    chargePerNode_unitCharge]
  simp

/-- **Without finite support the solutions may give the expected charge and the charge per draw not
tend to it**: at the unit charge and a law positive on every production, counts that conserve flow
with root mass one at the start only, anchored and finite, converge at every production to the law's
expected uses; their solution is the law's expected charge at every rule, for every `n`, while their
charge per draw is the law's expected charge at the start plus two. -/
theorem counts_readings :
    (∀ R p, law.rows R p ≠ 0) ∧
    skeleton.expectedCharge skeleton.unitCharge law.rows none ≠ ⊤ ∧
    (∀ n, skeleton.ConservesFlow (counts n) (Pi.single none 1) ∧
      skeleton.IsAnchored (counts n) (Pi.single none 1) ∧ ∀ R p, counts n R p ≠ ⊤) ∧
    (∀ R p, Tendsto (fun n => counts n R p) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows none R p))) ∧
    (∀ n, skeleton.countSystemSolution skeleton.unitCharge (counts n) =
      skeleton.expectedCharge skeleton.unitCharge law.rows) ∧
    ∀ n, ∑' R, ∑' p, counts n R p * (skeleton.unitCharge R p : ℝ≥0∞) =
      skeleton.expectedCharge skeleton.unitCharge law.rows none + 2 := by
  refine ⟨fun R p => ?_, expectedCharge_law_ne_top, fun n => ⟨conservesFlow_counts n,
    isAnchored_counts n, counts_ne_top n⟩, tendsto_counts, fun n =>
    countSystemSolution_expectedUses law (visits_ne_zero n) (visits_ne_top n), tsum_counts⟩
  match R with
  | none => exact startRow_ne_zero p
  | some x => rw [law_rows_some]; exact one_ne_zero

end InfiniteSupportWitness

end CountableSkeleton

end PricedGrammars
