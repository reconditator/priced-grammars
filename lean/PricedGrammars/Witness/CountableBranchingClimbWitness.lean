/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Witness.CountableHubFloorChainWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.IrreducibleVisits
import PricedGrammars.Countable.LocalSurvival

/-!
# An irreducible law that never finishes, whose open-block bit depends on the rule set

Rules `o = 0`, `S = 1` and `R_n = n + 2` with the productions `o → ⟨S⟩ | ⟨S⟩⟨R_0⟩`,
`S → ⟨S⟩⟨S⟩⟨o⟩` (two productions with these references) and `R_n → ⟨o⟩ | ⟨R_{n+1}⟩`, and the
strictly positive law with `1/2` on each production of `o` and of `S` and `(e_n, 1 − e_n)` at `R_n`,
`e_n = 2^{−(n+2)}`. No rule can finish. Below an `o`-node or an `S`-node every rule is visited at
infinitely many depths, while from `R_0` the climb goes on forever with probability at least `1/2`.
So the open-block bit is one at `{R_0}` and zero at `{o}`, and whether every finite rule set is
visited at infinitely many depths depends on the start.

## Main definitions

* `CountableSkeleton.BranchingClimbWitness.branchingClimb`,
  `CountableSkeleton.BranchingClimbWitness.climbLaw` — the skeleton on `ℕ` and its law.

## Main results

* `CountableSkeleton.BranchingClimbWitness.isPositiveLaw_climbLaw`,
  `CountableSkeleton.BranchingClimbWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.BranchingClimbWitness.extinctionVector_eq_zero` — strictly positive,
  irreducible, and `q = 0`.
* `CountableSkeleton.BranchingClimbWitness.hasOpenBlock_and_not_hasOpenBlock` — an open block at
  `{R_0}` and none at `{o}`.
* `CountableSkeleton.BranchingClimbWitness.localExtinctionProb_zero_eq_zero`,
  `CountableSkeleton.BranchingClimbWitness.half_le_localExtinctionProb_two` — from `o`,
  `q(o, A) = 0 = q(o)` at every finite nonempty `A`; from `R_0`, `q(R_0, A) ≥ 1/2` at every finite
  nonempty `A`.
* `CountableSkeleton.BranchingClimbWitness.not_hasStrongLocalSurvival`,
  `CountableSkeleton.BranchingClimbWitness.start_dependent` — local survival is not strong: it is
  read as strong from `o` and as not strong from `R_0`.

## Modeling decisions

* The pass probabilities are `1 − e_n` with `e_n` of
  `CountableSkeleton.HubFloorChainWitness.stopMass`.
* `S` has two productions with the same references, so that every rule has the two productions
  indexed by `Bool`.

## Scope

A witness at one law. The charge plays no part.

## Tags

witness, countable skeleton, open block, strong local survival, start rule
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchingClimbWitness

open HubFloorChainWitness (stopMass stopMass_pos stopMass_le)

/-- **The branching climb**: rule `0` is `o → ⟨S⟩ | ⟨S⟩⟨R_0⟩`, rule `1` is
`S → ⟨S⟩⟨S⟩⟨o⟩` twice, rule `n + 2` is `R_n → ⟨o⟩ | ⟨R_{n+1}⟩`. -/
abbrev branchingClimb : CountableSkeleton ℕ where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n b := match n, b with
    | 0, false => Finsupp.single 1 1
    | 0, true => Finsupp.single 1 1 + Finsupp.single 2 1
    | 1, _ => Finsupp.single 1 2 + Finsupp.single 0 1
    | _ + 2, false => Finsupp.single 0 1
    | n + 2, true => Finsupp.single (n + 3) 1

/-- The real row of rule `n`, `false` first: `(1/2, 1/2)` at `o` and `S`, `(e_n, 1 − e_n)` at `R_n`,
`e_n = 2^{−(n+2)}`. -/
def row (n : ℕ) (b : Bool) : ℝ := match n with
  | 0 => 1 / 2
  | 1 => 1 / 2
  | n + 2 => if b then 1 - stopMass n else stopMass n

theorem row_pos (n : ℕ) (b : Bool) : 0 < row n b := by
  match n with
  | 0 => norm_num [row]
  | 1 => norm_num [row]
  | n + 2 =>
    have h1 := stopMass_pos n
    have h2 := stopMass_le n
    cases b
    · simpa [row] using h1
    · simp only [row, if_true]; linarith

theorem sum_row (n : ℕ) : ∑ b, row n b = 1 := by
  match n with
  | 0 => norm_num [row]
  | 1 => norm_num [row]
  | n + 2 => simp [row]

/-- **The law** of the branching climb, with the rows `row`. -/
def climbLaw : branchingClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun b : Bool => ENNReal.ofReal (row n b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => (row_pos n b).le, sum_row, ENNReal.ofReal_one])

theorem climbLaw_rows (n : ℕ) (b : Bool) : climbLaw.rows n b = ENNReal.ofReal (row n b) := rfl

theorem climbLaw_productionLaw (n : ℕ) (b : Bool) :
    climbLaw.productionLaw n b = ENNReal.ofReal (row n b) := rfl

/-- **Every production has positive probability.** Here the law is `climbLaw` on the branching
climb. -/
theorem isPositiveLaw_climbLaw : IsPositiveLaw climbLaw := fun n b =>
  ENNReal.ofReal_pos.2 (row_pos n b)

/-- **The mean matrix is irreducible.** Here the law is `climbLaw` on the branching climb. -/
theorem isIrreducible_meanMatrix : (branchingClimb.meanMatrix climbLaw.rows).IsIrreducible := by
  rw [isIrreducible_meanMatrix_iff isPositiveLaw_climbLaw]
  have h01 : branchingClimb.Refs 0 1 := ⟨false, by simp⟩
  have h02 : branchingClimb.Refs 0 2 := ⟨true, by simp⟩
  have h10 : branchingClimb.Refs 1 0 := ⟨true, by simp⟩
  have hup : ∀ n, branchingClimb.Refs (n + 2) (n + 3) := fun n => ⟨true, by simp⟩
  have hdn : ∀ n, branchingClimb.Refs (n + 2) 0 := fun n => ⟨false, by simp⟩
  have hto : ∀ i, Relation.TransGen branchingClimb.Refs i 0 := fun i => by
    match i with
    | 0 => exact (Relation.TransGen.single h01).tail h10
    | 1 => exact Relation.TransGen.single h10
    | n + 2 => exact Relation.TransGen.single (hdn n)
  have hfrom : ∀ j, Relation.TransGen branchingClimb.Refs 0 j := fun j => by
    match j with
    | 0 => exact hto 0
    | 1 => exact Relation.TransGen.single h01
    | n + 2 =>
      induction n with
      | zero => exact Relation.TransGen.single h02
      | succ n ih => exact ih.tail (hup n)
  exact fun i j => (hto i).trans (hfrom j)

/-! ### The tree system -/

theorem half_add_half : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem generatingMap_zero (s : ℕ → ℝ≥0∞) :
    branchingClimb.generatingMap climbLaw.rows s 0 =
      ENNReal.ofReal (1 / 2) * (s 1 * s 2) + ENNReal.ofReal (1 / 2) * s 1 := by
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [climbLaw_rows, row]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]

theorem generatingMap_one (s : ℕ → ℝ≥0∞) :
    branchingClimb.generatingMap climbLaw.rows s 1 = s 1 ^ 2 * s 0 := by
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [climbLaw_rows, row]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, ← add_mul,
    half_add_half, one_mul]

theorem generatingMap_add_two (s : ℕ → ℝ≥0∞) (n : ℕ) :
    branchingClimb.generatingMap climbLaw.rows s (n + 2) =
      ENNReal.ofReal (1 - stopMass n) * s (n + 3) + ENNReal.ofReal (stopMass n) * s 0 := by
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [climbLaw_rows, row]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
  rfl

/-- **No rule can finish**: `q = 0`. Here the law is `climbLaw` on the branching climb. -/
theorem extinctionVector_eq_zero : branchingClimb.extinctionVector climbLaw.rows = 0 := by
  refine le_antisymm (extinctionVector_le_of_generatingMap_le fun n => ?_) bot_le
  match n with
  | 0 => rw [generatingMap_zero]; simp
  | 1 => rw [generatingMap_one]; simp
  | n + 2 => rw [generatingMap_add_two]; simp

/-! ### The climb goes on forever with probability at least one half -/

/-- The vector `0` at `o` and `S`, `1 − 2 e_n` at `R_n`, `e_n = 2^{−(n+2)}`. -/
def climbBound (n : ℕ) : ℝ≥0∞ := match n with
  | 0 => 0
  | 1 => 0
  | n + 2 => ENNReal.ofReal (1 - 2 * stopMass n)

theorem climbBound_le_one : climbBound ≤ 1 := fun n => by
  match n with
  | 0 => exact zero_le
  | 1 => exact zero_le
  | n + 2 => exact ENNReal.ofReal_le_one.2 (by linarith [stopMass_pos n])

theorem climbBound_le_step (n : ℕ) :
    climbBound (n + 2) ≤ ENNReal.ofReal (1 - stopMass n) * climbBound (n + 3) := by
  have h1 := stopMass_pos n
  have h2 := stopMass_le n
  have h3 : 2 * stopMass (n + 1) = stopMass n := by unfold stopMass; rw [pow_succ _ (n + 2)]; ring
  change ENNReal.ofReal _ ≤ _ * ENNReal.ofReal (1 - 2 * stopMass (n + 1))
  rw [h3, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem climbBound_two : climbBound 2 = ENNReal.ofReal (1 / 2) := by
  change ENNReal.ofReal (1 - 2 * stopMass 0) = _
  unfold stopMass
  norm_num

/-- A vector `x ≤ 1` below its image under a monotone map lies below every iterate from `1`. -/
theorem le_iterate_one_of_le (f : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞)) {x : ℕ → ℝ≥0∞} (hx : x ≤ f x)
    (h1 : x ≤ 1) (n : ℕ) : x ≤ f^[n] 1 := by
  induction n with
  | zero => exact h1
  | succ n ih => rw [Function.iterate_succ_apply']; exact hx.trans (f.monotone ih)

/-- **From `R_0` the climb never meets `o` with probability at least `1/2`.** Here the law is
`climbLaw` on the branching climb. -/
theorem half_le_avoidanceVector_two :
    ENNReal.ofReal (1 / 2) ≤ branchingClimb.avoidanceVector climbLaw.rows {0} 2 := by
  have hstep : climbBound ≤ branchingClimb.avoidanceMap climbLaw.rows {0} climbBound := fun n => by
    match n with
    | 0 => exact zero_le
    | 1 => exact zero_le
    | n + 2 =>
      rw [avoidanceMap_apply, if_neg (by simp), generatingMap_add_two]
      exact (climbBound_le_step n).trans le_self_add
  rw [← climbBound_two]
  unfold avoidanceVector
  refine le_iInf (a := climbBound) (fun n => ?_) 2
  exact le_iterate_one_of_le _ hstep climbBound_le_one n

/-! ### Local extinction -/

/-- **From `o` every finite nonempty set of rules is visited at infinitely many depths**:
`q(o, A) = 0`. Here the law is `climbLaw` on the branching climb. -/
theorem localExtinctionProb_zero_eq_zero {A : Set ℕ} (hA : IsCoreRuleSet A) :
    branchingClimb.localExtinctionProb climbLaw.rows A 0 = 0 := by
  rw [localExtinctionProb_eq_of_isIrreducible isIrreducible_meanMatrix hA
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩ 0, localExtinctionProb_eq_iSup, iSup_apply,
    ENNReal.iSup_eq_zero]
  have h0 : branchingClimb.avoidanceVector climbLaw.rows {0} 0 = 0 :=
    avoidanceVector_of_mem _ (Set.mem_singleton 0)
  have h1 : branchingClimb.avoidanceVector climbLaw.rows {0} 1 = 0 := by
    refine le_antisymm ?_ bot_le
    unfold avoidanceVector
    rw [iInf_apply]
    refine (iInf_le _ 2).trans_eq ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, avoidanceMap_apply,
      if_neg (by simp), generatingMap_one, avoidanceMap_apply _ _ _ 0, if_pos (by simp), mul_zero]
  have key : ∀ n, (branchingClimb.generatingMap climbLaw.rows)^[n]
        (branchingClimb.avoidanceVector climbLaw.rows {0}) 0 = 0 ∧
      (branchingClimb.generatingMap climbLaw.rows)^[n]
        (branchingClimb.avoidanceVector climbLaw.rows {0}) 1 = 0 := fun n => by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', generatingMap_zero, generatingMap_one, ih.1, ih.2]
      simp
  exact fun n => (key n).1

/-- **From `R_0` every finite nonempty set of rules is visited at finitely many depths with
probability at least `1/2`.** Here the law is `climbLaw` on the branching climb. -/
theorem half_le_localExtinctionProb_two {A : Set ℕ} (hA : IsCoreRuleSet A) :
    ENNReal.ofReal (1 / 2) ≤ branchingClimb.localExtinctionProb climbLaw.rows A 2 := by
  rw [localExtinctionProb_eq_of_isIrreducible isIrreducible_meanMatrix hA
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩ 2, localExtinctionProb_eq_iSup, iSup_apply]
  exact half_le_avoidanceVector_two.trans (le_iSup (fun n =>
    (branchingClimb.generatingMap climbLaw.rows)^[n]
      (branchingClimb.avoidanceVector climbLaw.rows {0}) 2) 0)

/-- **Local survival is not strong.** Here the law is `climbLaw` on the branching climb. -/
theorem not_hasStrongLocalSurvival : ¬ branchingClimb.HasStrongLocalSurvival climbLaw.rows := by
  intro h
  have h2 := half_le_localExtinctionProb_two (A := {0})
    ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩
  rw [h {0} (Set.finite_singleton 0) (Set.singleton_nonempty 0) 2, extinctionVector_eq_zero] at h2
  simp at h2

/-- **The answer depends on the start**: from `o` the local extinction probability equals the
finishing probability at every finite nonempty rule set, and from `R_0` it exceeds it at every such
set. Here the law is `climbLaw` on the branching climb. -/
theorem start_dependent :
    (∀ A : Set ℕ, IsCoreRuleSet A → branchingClimb.localExtinctionProb climbLaw.rows A 0 =
        branchingClimb.extinctionVector climbLaw.rows 0) ∧
      (∀ A : Set ℕ, IsCoreRuleSet A → branchingClimb.extinctionVector climbLaw.rows 2 <
        branchingClimb.localExtinctionProb climbLaw.rows A 2) ∧
      ¬ branchingClimb.HasStrongLocalSurvival climbLaw.rows := by
  refine ⟨fun A hA => ?_, fun A hA => ?_, not_hasStrongLocalSurvival⟩
  · rw [localExtinctionProb_zero_eq_zero hA, extinctionVector_eq_zero, Pi.zero_apply]
  · rw [extinctionVector_eq_zero, Pi.zero_apply]
    exact (ENNReal.ofReal_pos.2 (by norm_num)).trans_le (half_le_localExtinctionProb_two hA)

/-! ### The open-block bit -/

open Classical in
/-- The tree system of the killed region at `V₀` at the law `climbLaw` with a factor `s` per
reference into `V₀`, whose iterates from `1` give the finite-leaf mass. -/
def leafMap (V₀ : Set ℕ) (s : ℝ≥0∞) : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞) :=
  (branchingClimb.killedRegion V₀).generatingMap
    (fun T p => climbLaw.rows T p * s ^ ((branchingClimb.mult T p).filter (· ∈ V₀)).degree)

theorem finiteLeafMass_eq (V₀ : Set ℕ) (R : ℕ) :
    branchingClimb.finiteLeafMass climbLaw.rows V₀ R =
      ⨆ s : Set.Iio (1 : ℝ≥0∞), ⨅ n : ℕ, (leafMap V₀ s)^[n] 1 R := rfl

theorem leafMap_two_add_two (s : ℝ≥0∞) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    ENNReal.ofReal (1 - stopMass n) * x (n + 3) ≤ leafMap {2} s x (n + 2) := by
  unfold leafMap
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  refine le_trans (le_of_eq ?_) le_self_add
  simp only [climbLaw_rows, row]
  rw [Finsupp.filter_single_of_neg, Finsupp.filter_single_of_pos, map_zero, pow_zero, mul_one,
    Finsupp.prod_single_index (by simp), pow_one]
  · rfl
  · simp
  · simp

theorem leafMap_zero_one (s : ℝ≥0∞) (x : ℕ → ℝ≥0∞) : leafMap {0} s x 1 = s * x 1 ^ 2 := by
  unfold leafMap
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [climbLaw_rows, row, Finsupp.filter_add]
  simp only [Set.mem_singleton_iff, one_ne_zero, not_false_eq_true, Finsupp.filter_single_of_pos,
    not_true_eq_false, Finsupp.filter_single_of_neg, add_zero, zero_add, Finsupp.degree_single,
    pow_one]
  rw [Finsupp.prod_single_index (by simp), ← add_mul, ← add_mul, half_add_half, one_mul]

theorem leafMap_zero_zero_le (s : ℝ≥0∞) {x : ℕ → ℝ≥0∞} (hx : x ≤ 1) :
    leafMap {0} s x 0 ≤ x 1 := by
  unfold leafMap
  rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
  simp only [climbLaw_rows, row, Finsupp.filter_add]
  simp only [Set.mem_singleton_iff, one_ne_zero, not_false_eq_true, Finsupp.filter_single_of_pos,
    Finsupp.filter_single_of_neg, OfNat.ofNat_ne_zero, add_zero, map_zero, pow_zero, mul_one]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
  calc _ ≤ ENNReal.ofReal (1 / 2) * (x 1 * 1) + ENNReal.ofReal (1 / 2) * x 1 := by
        gcongr
        exact hx 2
    _ = x 1 := by rw [mul_one, ← add_mul, half_add_half, one_mul]

theorem leafMap_le_one (V₀ : Set ℕ) {s : ℝ≥0∞} (hs : s ≤ 1) (n : ℕ) :
    (leafMap V₀ s)^[n] 1 ≤ 1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ((leafMap V₀ s).monotone ih).trans fun T => ?_
    unfold leafMap
    rw [generatingMap_apply]
    simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    exact (ENNReal.tsum_le_tsum fun p => mul_le_of_le_one_right'
      (pow_le_one₀ zero_le hs)).trans (climbLaw.tsum_rows T).le

/-- **An open block at `{R_0}`**: the piece below `R_0` climbs forever, with no further `R_0`-leaf,
with probability at least `1/2`. Here the law is `climbLaw` on the branching climb. -/
theorem hasOpenBlock_two : branchingClimb.HasOpenBlock climbLaw.rows {2} := by
  refine ⟨2, Set.mem_singleton 2, ?_⟩
  have hrow : branchingClimb.rowMass climbLaw.rows {2} 2 = 0 := by
    rw [rowMass_eq_extinctionVector]
    have : (branchingClimb.killedRegion {2}).extinctionVector climbLaw.rows ≤ 0 := by
      refine extinctionVector_le_of_generatingMap_le fun n => ?_
      rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool]
      match n with
      | 0 => simp [Finsupp.filter_add, Finsupp.filter_single_of_pos, Finsupp.filter_single_of_neg]
      | 1 => simp [Finsupp.filter_add, Finsupp.filter_single_of_pos, Finsupp.prod_add_index',
          pow_add]
      | n + 2 => simp [Finsupp.filter_single_of_pos]
    exact le_antisymm (this 2) bot_le
  have hstep : climbBound ≤ leafMap {2} 0 climbBound := fun n => by
    match n with
    | 0 => exact zero_le
    | 1 => exact zero_le
    | n + 2 => exact (climbBound_le_step n).trans (leafMap_two_add_two 0 climbBound n)
  have hle : ENNReal.ofReal (1 / 2) ≤ branchingClimb.finiteLeafMass climbLaw.rows {2} 2 := by
    rw [finiteLeafMass_eq]
    refine le_iSup_of_le (⟨0, Set.mem_Iio.2 zero_lt_one⟩ : Set.Iio (1 : ℝ≥0∞))
      (le_iInf fun n => ?_)
    rw [← climbBound_two]
    exact le_iterate_one_of_le _ hstep climbBound_le_one n 2
  rw [finiteLeafUnfinishedMass, hrow, tsub_zero]
  exact ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le hle).ne'

/-- **No open block at `{o}`**: below an `o`-node the `S`-nodes go on forever and each has an
`o`-leaf. Here the law is `climbLaw` on the branching climb. -/
theorem not_hasOpenBlock_zero : ¬ branchingClimb.HasOpenBlock climbLaw.rows {0} := by
  rintro ⟨R, hR, h⟩
  rw [Set.mem_singleton_iff] at hR
  subst hR
  refine h ?_
  rw [finiteLeafUnfinishedMass, finiteLeafMass_eq]
  refine tsub_eq_zero_of_le (le_trans (iSup_le fun ⟨s, hs⟩ => ?_) bot_le)
  have hs1 : s ≤ 1 := le_of_lt hs
  have hS : ∀ n, (leafMap {0} s)^[n] 1 1 ≤ s ^ n := fun n => by
    induction n with
    | zero => exact (pow_zero s).ge
    | succ n ih =>
      rw [Function.iterate_succ_apply', leafMap_zero_one, pow_succ' s n]
      exact mul_le_mul_right
        ((pow_le_of_le_one zero_le (leafMap_le_one {0} hs1 n 1) two_ne_zero).trans ih) s
  refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hs) fun n => ?_
  refine (iInf_le _ (n + 1)).trans ?_
  rw [Function.iterate_succ_apply']
  exact (leafMap_zero_zero_le s (leafMap_le_one {0} hs1 n)).trans (hS n)

/-- **The open-block bit depends on the rule set**: at a strictly positive law with an irreducible
mean matrix, under which no rule can finish, there is an open block at `{R_0}` and none at `{o}`.
Here the law is `climbLaw` on the branching climb. -/
theorem hasOpenBlock_and_not_hasOpenBlock :
    branchingClimb.HasOpenBlock climbLaw.rows {2} ∧
      ¬ branchingClimb.HasOpenBlock climbLaw.rows {0} :=
  ⟨hasOpenBlock_two, not_hasOpenBlock_zero⟩

end BranchingClimbWitness

end CountableSkeleton

end PricedGrammars
