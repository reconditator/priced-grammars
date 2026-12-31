/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.Finishing

/-!
# The plug-in needs a finite expected charge at the start, and counts that conserve flow

At a positive charge whose expected value at the start is finite, and for counts of finite support
that conserve flow, are anchored at the start and converge per draw, with, at each visited rule, a
charge floor or converging visits per draw, the solved charges of the counts converge at every
visited rule to the expected charge of the limit law exactly when the charge per draw converges to
the expected charge at the start
(`CountableSkeleton.tendsto_countSystemSolution_iff_tendsto_charge`). This module gives two
skeletons on which the charge per draw converges and the solutions do not: one with an infinite
expected charge at the start, one with counts that do not conserve flow.

## Main definitions

* `CountableSkeleton.PlugInHypothesesWitness.cutRow` — the row `(1/2, 1/4, …)` cut at `n`.
* `CountableSkeleton.PlugInHypothesesWitness.movedRow` — that row with the mass `1 / (n + 2)` moved
  to the production `n`.

## Main results

* `CountableSkeleton.PlugInHypothesesWitness.InfiniteCharge.counts_readings` — a start whose
  productions all reference one rule and carry an infinite expected charge: the charge per draw
  tends to it, and the solution at the other rule tends to four, where the expected charge is three.
* `CountableSkeleton.PlugInHypothesesWitness.LostFlow.counts_readings` — a start whose production
  `j` references the rule `j`, with counts that move mass of the start's row to its production `n`
  and leave the rule `n` as it was: the charge per draw tends to the expected charge four, and the
  solution at the start to five.

## Modeling decisions

* The counts are given for one draw (root mass one), so that the counts per draw are the counts
  themselves; they are not drawn. The law is positive on every production, and the charges are at
  least one.

## Scope

* Each witness is one skeleton, one law, one charge and one family of counts. The limits of the
  plug-in from independent derivations of a law that finishes, at a positive charge, also at an
  infinite expected charge from the start, are `CountableSkeleton.ae_tendsto_plugIn_of_iIndepFun`.

## Tags

witness, count system, plug-in estimate, charge per draw, conservation of flow
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace PlugInHypothesesWitness

/-! ### The rows -/

/-- The row `(1/2, 1/4, …)`. -/
def fullRow (j : ℕ) : ℝ≥0∞ := 2⁻¹ ^ (j + 1)

/-- **The cut row**: the row `(1/2, 1/4, …)` below `n`, with the rest of its mass at `n`. -/
def cutRow (n j : ℕ) : ℝ≥0∞ := if j < n then 2⁻¹ ^ (j + 1) else if j = n then 2⁻¹ ^ n else 0

/-- The mass moved, `1 / (n + 2)`. -/
def moved (n : ℕ) : ℝ≥0∞ := ((n + 2 : ℕ) : ℝ≥0∞)⁻¹

/-- **The moved row**: the cut row with the mass `1 / (n + 2)` moved to the production `n`. -/
def movedRow (n j : ℕ) : ℝ≥0∞ := (1 - moved n) * cutRow n j + if j = n then moved n else 0

theorem tsum_fullRow : ∑' j, fullRow j = 1 := by
  simp only [fullRow, pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem fullRow_ne_zero (j : ℕ) : fullRow j ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

theorem tsum_cutRow_mul (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' j, cutRow n j * f j = ∑ j ∈ range n, 2⁻¹ ^ (j + 1) * f j + 2⁻¹ ^ n * f n := by
  rw [tsum_eq_sum (s := range (n + 1)) fun j hj => by
    rw [mem_range, not_lt] at hj
    rw [cutRow, if_neg (by omega), if_neg (by omega), zero_mul], sum_range_succ]
  refine congrArg₂ _ (sum_congr rfl fun j hj => ?_) ?_
  · rw [cutRow, if_pos (mem_range.1 hj)]
  · rw [cutRow, if_neg (lt_irrefl n), if_pos rfl]

theorem tsum_cutRow (n : ℕ) : ∑' j, cutRow n j = 1 := by
  have h := tsum_cutRow_mul n fun _ => 1
  simp only [mul_one] at h
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_assoc, ENNReal.inv_two_pow_add_one_add_self, ih]

theorem moved_le_one (n : ℕ) : moved n ≤ 1 :=
  ENNReal.inv_le_one.2 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (n + 1)))

theorem moved_ne_zero (n : ℕ) : moved n ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

theorem moved_mul (n : ℕ) : moved n * ((n + 2 : ℕ) : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

theorem tendsto_moved : Tendsto moved atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)

theorem tendsto_one_sub_moved : Tendsto (fun n => 1 - moved n) atTop (𝓝 1) := by
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds tendsto_moved (Or.inl ENNReal.one_ne_top)

theorem tsum_movedRow_mul (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑' j, movedRow n j * f j = (1 - moved n) * ∑' j, cutRow n j * f j + moved n * f n := by
  simp only [movedRow, add_mul, ite_mul, zero_mul, mul_assoc]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_ite_eq]

theorem tsum_movedRow (n : ℕ) : ∑' j, movedRow n j = 1 := by
  have h := tsum_movedRow_mul n fun _ => 1
  simp only [mul_one, tsum_cutRow] at h
  rw [h, tsub_add_cancel_of_le (moved_le_one n)]

theorem cutRow_ne_top (n j : ℕ) : cutRow n j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans (tsum_cutRow n).le)

theorem movedRow_ne_top (n j : ℕ) : movedRow n j ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum j).trans (tsum_movedRow n).le)

theorem cutRow_eq_zero {n j : ℕ} (h : n < j) : cutRow n j = 0 := by
  rw [cutRow, if_neg (by omega), if_neg (by omega)]

theorem movedRow_eq_zero {n j : ℕ} (h : n < j) : movedRow n j = 0 := by
  rw [movedRow, cutRow_eq_zero h, if_neg h.ne', mul_zero, add_zero]

theorem tendsto_cutRow (j : ℕ) : Tendsto (fun n => cutRow n j) atTop (𝓝 (fullRow j)) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [cutRow, if_pos hn, fullRow])

theorem tendsto_movedRow (j : ℕ) : Tendsto (fun n => movedRow n j) atTop (𝓝 (fullRow j)) := by
  have h : Tendsto (fun n => (1 - moved n) * cutRow n j) atTop (𝓝 (fullRow j)) := by
    simpa using ENNReal.Tendsto.mul tendsto_one_sub_moved (Or.inl one_ne_zero) (tendsto_cutRow j)
      (Or.inr ENNReal.one_ne_top)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  rw [movedRow, if_neg hn.ne, add_zero]

/-- The charge `j + 2` on the cut row: three, less `2 ^ (-n)`. -/
theorem tsum_cutRow_charge (n : ℕ) :
    ∑' j, cutRow n j * ((j + 2 : ℕ) : ℝ≥0∞) + 2⁻¹ ^ n = 3 := by
  rw [tsum_cutRow_mul]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [← ih, sum_range_succ, ← ENNReal.inv_two_pow_add_one_add_self n]
    push_cast
    ring

theorem tendsto_two_inv_pow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

theorem tendsto_cutRow_charge :
    Tendsto (fun n => ∑' j, cutRow n j * ((j + 2 : ℕ) : ℝ≥0∞)) atTop (𝓝 3) :=
  ENNReal.tendsto_of_le_add_of_le_add tendsto_two_inv_pow
    (fun n => (le_self_add.trans (tsum_cutRow_charge n).le).trans le_self_add)
    fun n => (tsum_cutRow_charge n).ge

/-- The expected charge of the row at the charge `j + 2` is three. -/
theorem tsum_fullRow_charge : ∑' j, fullRow j * ((j + 2 : ℕ) : ℝ≥0∞) = 3 := by
  refine tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) ?_
  have h : ∀ n : ℕ, ∑ j ∈ range n, fullRow j * ((j + 2 : ℕ) : ℝ≥0∞) + 2⁻¹ ^ n * (n + 3) = 3 := by
    intro n
    have h1 := tsum_cutRow_charge n
    rw [tsum_cutRow_mul] at h1
    simp only [fullRow]
    refine Eq.trans ?_ h1
    rw [add_assoc]
    refine congrArg _ ?_
    push_cast
    ring
  have h2 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n * (n + 3)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 3) * (1 / 2) ^ n) atTop (𝓝 0) := by
      have h4 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 3
      simpa [add_mul] using h4.add h5
    have h6 := ENNReal.tendsto_ofReal h3
    rw [ENNReal.ofReal_zero] at h6
    refine h6.congr fun n => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (by norm_num), mul_comm,
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.tendsto_of_le_add_of_le_add h2
    (fun n => (le_self_add.trans (h n).le).trans le_self_add) fun n => (h n).ge

/-- The charge `j + 2` on the moved row tends to four. -/
theorem tendsto_movedRow_charge :
    Tendsto (fun n => ∑' j, movedRow n j * ((j + 2 : ℕ) : ℝ≥0∞)) atTop (𝓝 4) := by
  simp only [tsum_movedRow_mul, moved_mul]
  have h := (ENNReal.Tendsto.mul tendsto_one_sub_moved (Or.inl one_ne_zero) tendsto_cutRow_charge
    (Or.inr ENNReal.one_ne_top)).add_const 1
  rwa [one_mul, show (3 : ℝ≥0∞) + 1 = 4 by norm_num] at h

/-! ### An infinite expected charge at the start -/

namespace InfiniteCharge

/-- **The skeleton**: a start `true` whose productions `0, 1, …` all reference the rule `false`,
whose productions `0, 1, …` reference nothing. -/
abbrev skeleton : CountableSkeleton Bool where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R _ := if R then Finsupp.single false 1 else 0

/-- **The charge**: `4 ^ j` at the production `j` of the start, `j + 2` at that of the other rule.
-/
def charge : ∀ R, skeleton.Production R → ℝ≥0 := fun R j =>
  if R then 4 ^ j else ((show ℕ from j) + 2 : ℕ)

/-- **The law** `(1/2, 1/4, …)` at both rules. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fullRow, ENNReal.summable.hasSum_iff.2 tsum_fullRow⟩

/-- **The counts** for one draw: the cut row at the start, the moved row at the other rule. -/
def counts (n : ℕ) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R j =>
  if R then cutRow n j else movedRow n j

theorem law_rows (R : Bool) (j : ℕ) : law.rows R j = fullRow j := rfl

theorem one_le_charge (R : Bool) (j : ℕ) : 1 ≤ charge R j := by
  cases R
  · change (1 : ℝ≥0) ≤ ((j + 2 : ℕ) : ℝ≥0)
    exact_mod_cast (by omega : 1 ≤ j + 2)
  · exact one_le_pow₀ (by norm_num)

theorem prodCharge_true (x : Bool → ℝ≥0∞) (j : ℕ) :
    skeleton.prodCharge charge (R := true) x j = 4 ^ j + x false := by
  simp [prodCharge_eq_tsum, charge]

theorem prodCharge_false (x : Bool → ℝ≥0∞) (j : ℕ) :
    skeleton.prodCharge charge (R := false) x j = ((j + 2 : ℕ) : ℝ≥0∞) := by
  simp [prodCharge_eq_tsum, charge]

theorem meanMatrix_true (q : ∀ R, skeleton.Production R → ℝ≥0∞) (R : Bool) :
    skeleton.meanMatrix q R true = 0 := by
  rw [meanMatrix_apply]
  cases R <;> simp

theorem meanMatrix_false (q : ∀ R, skeleton.Production R → ℝ≥0∞) (R : Bool) :
    skeleton.meanMatrix q R false = if R then ∑' j, q true j else 0 := by
  rw [meanMatrix_apply]
  cases R <;> simp

theorem ruleMass_counts (n : ℕ) (R : Bool) : skeleton.ruleMass (counts n) R = 1 := by
  rw [ruleMass_apply]
  cases R
  · exact tsum_movedRow n
  · exact tsum_cutRow n

theorem conservesFlow_counts (n : ℕ) :
    skeleton.ConservesFlow (counts n) (Pi.single true 1) := by
  intro R
  rw [ruleMass_counts, countInflow, tsum_bool]
  cases R
  · rw [meanMatrix_false, meanMatrix_false]
    simpa [counts] using (tsum_cutRow n).symm
  · rw [meanMatrix_true, meanMatrix_true]
    simp

theorem isAnchored_counts (n : ℕ) : skeleton.IsAnchored (counts n) (Pi.single true 1) := by
  intro R _
  refine ⟨true, by simp, ?_⟩
  cases R
  · refine Relation.ReflTransGen.single ⟨n, ?_, by simp⟩
    change cutRow n n ≠ 0
    rw [cutRow, if_neg (lt_irrefl n), if_pos rfl]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  · exact .refl

theorem finite_support_counts (n : ℕ) :
    {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite := by
  refine (((univ : Finset Bool).sigma fun _ => range (n + 1)).finite_toSet).subset ?_
  rintro ⟨R, j⟩ h
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range, mem_univ, true_and]
  by_contra hj
  have hj' : n < j := by simpa [Nat.lt_succ_iff] using hj
  refine h ?_
  cases R
  · exact movedRow_eq_zero hj'
  · exact cutRow_eq_zero hj'

theorem counts_ne_top (n : ℕ) (R : Bool) (j : ℕ) : counts n R j ≠ ⊤ := by
  cases R
  · exact movedRow_ne_top n j
  · exact cutRow_ne_top n j

theorem treeLawVisitation_law (R : Bool) : skeleton.treeLawVisitation law.rows true R = 1 := by
  have h1 : skeleton.treeLawVisitation law.rows true true = 1 := by
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same, NonnegKernel.smul_apply,
      tsum_bool, NonnegKernel.transpose_apply, NonnegKernel.transpose_apply, meanMatrix_true,
      meanMatrix_true]
    simp
  cases R
  · rw [treeLawVisitation_eq_single_add, Pi.add_apply, NonnegKernel.smul_apply,
      tsum_bool, NonnegKernel.transpose_apply, NonnegKernel.transpose_apply, meanMatrix_false,
      meanMatrix_false, h1]
    simp
  · exact h1

/-- **The counts converge at every production** to the law's expected uses. -/
theorem tendsto_counts (R : Bool) (j : ℕ) : Tendsto (fun n => counts n R j) atTop
    (𝓝 (skeleton.treeLawExpectedUses law.rows true R j)) := by
  rw [treeLawExpectedUses_apply, treeLawVisitation_law, one_mul, law_rows]
  cases R
  · exact tendsto_movedRow j
  · exact tendsto_cutRow j

theorem expectedCharge_false : skeleton.expectedCharge charge law.rows false = 3 := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  simp only [prodCharge_false]
  exact tsum_fullRow_charge

theorem expectedCharge_true : skeleton.expectedCharge charge law.rows true = ⊤ := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  simp only [prodCharge_true]
  refine top_unique (le_trans (top_le_iff.2 ?_) (ENNReal.tsum_le_tsum fun j =>
    show (2⁻¹ : ℝ≥0∞) ≤ _ from ?_))
  · exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  · change _ ≤ (2⁻¹ : ℝ≥0∞) ^ (j + 1) * (4 ^ j + _)
    refine le_trans ?_ (mul_le_mul' le_rfl le_self_add)
    rw [pow_succ', mul_assoc, ← mul_pow]
    refine le_mul_of_one_le_right' (one_le_pow₀ ?_)
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    exact one_le_two

/-- The charge per draw of the counts tends to infinity, the expected charge at the start
(`counts_readings`). Here the skeleton is the one whose start has all its productions reference one
rule, with its counts and its charge. -/
theorem tendsto_charge : Tendsto (fun n => ∑' R, ∑' j, counts n R j * (charge R j : ℝ≥0∞)) atTop
    (𝓝 ⊤) := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ≥0∞) ^ n) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_pow_atTop_nhds_top_iff.2 (by norm_num)
  refine tendsto_nhds_top_mono' h2 fun n => ?_
  refine le_trans ?_ (ENNReal.le_tsum true)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  change _ = cutRow n n * ((4 ^ n : ℝ≥0) : ℝ≥0∞)
  rw [cutRow, if_neg (lt_irrefl n), if_pos rfl, ENNReal.coe_pow, ← mul_pow, ENNReal.coe_ofNat,
    show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem countSystemSolution_false (n : ℕ) : skeleton.countSystemSolution charge (counts n) false =
    ∑' j, movedRow n j * ((j + 2 : ℕ) : ℝ≥0∞) := by
  have hm := ruleMass_counts n false
  have h := isCountSystemSolution_countSystemSolution charge (counts n) false
    (by simp [hm]) (by simp [hm])
  simp only [hm, one_mul, prodCharge_false] at h
  exact h

/-- **The expected charge at the start must be finite**: at a charge that is at least one and a law
positive on every production, counts of finite support that conserve flow with root mass one at the
start only, are anchored there and converge at every production to the law's expected uses, with a
charge per draw that tends to the expected charge at the start, which is infinite; the solution at
the other rule, whose expected number of visits is one, tends to four, and the expected charge
there is three. -/
theorem counts_readings :
    (∀ R j, 1 ≤ charge R j) ∧ (∀ R j, law.rows R j ≠ 0) ∧
    (∀ n, skeleton.ConservesFlow (counts n) (Pi.single true 1) ∧
      skeleton.IsAnchored (counts n) (Pi.single true 1) ∧
      {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite ∧
      ∀ R j, counts n R j ≠ ⊤) ∧
    (∀ R j, Tendsto (fun n => counts n R j) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows true R j))) ∧
    skeleton.expectedCharge charge law.rows true = ⊤ ∧
    Tendsto (fun n => ∑' R, ∑' j, counts n R j * (charge R j : ℝ≥0∞)) atTop (𝓝 ⊤) ∧
    skeleton.treeLawVisitation law.rows true false = 1 ∧
    skeleton.expectedCharge charge law.rows false = 3 ∧
    Tendsto (fun n => skeleton.countSystemSolution charge (counts n) false) atTop (𝓝 4) := by
  refine ⟨one_le_charge, fun _ j => fullRow_ne_zero j, fun n => ⟨conservesFlow_counts n,
    isAnchored_counts n, finite_support_counts n, counts_ne_top n⟩, tendsto_counts,
    expectedCharge_true, tendsto_charge, treeLawVisitation_law false, expectedCharge_false, ?_⟩
  simp only [countSystemSolution_false]
  exact tendsto_movedRow_charge

end InfiniteCharge

/-! ### Counts that do not conserve flow -/

namespace LostFlow

/-- **The skeleton**: a start `none` whose production `j` references the rule `some j`, which has
one production, without references. -/
abbrev skeleton : CountableSkeleton (Option ℕ) where
  Production R := R.elim ℕ fun _ => Unit
  countable R := by cases R <;> (dsimp only [Option.elim]; infer_instance)
  nonempty R := by cases R <;> (dsimp only [Option.elim]; infer_instance)
  mult R := match R with
    | none => fun j => Finsupp.single (some j) 1
    | some _ => fun _ => 0

/-- **The charge**: one at the start, `j + 2` at the rule `some j`. -/
def charge : ∀ R, skeleton.Production R → ℝ≥0 := fun R _ => R.elim 1 fun j => ((j + 2 : ℕ) : ℝ≥0)

/-- **The rows of the law**: `(1/2, 1/4, …)` at the start. -/
def rows : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R => match R with
  | none => fun j => fullRow j
  | some _ => fun _ => 1

/-- The production `j` of the start. -/
def pick (j : ℕ) : skeleton.Production none := j

/-- The production of the rule `some j`. -/
def stop (j : ℕ) : skeleton.Production (some j) := ()

theorem exists_eq_pick (p : skeleton.Production none) : ∃ j, p = pick j := ⟨p, rfl⟩

theorem eq_stop {j : ℕ} (p : skeleton.Production (some j)) : p = stop j := rfl

theorem tsum_none (f : skeleton.Production none → ℝ≥0∞) : ∑' p, f p = ∑' j, f (pick j) := rfl

theorem tsum_some {j : ℕ} (f : skeleton.Production (some j) → ℝ≥0∞) : ∑' p, f p = f (stop j) :=
  tsum_eq_single (stop j) fun p h => absurd (eq_stop p) h

theorem tsum_rows (R : Option ℕ) : ∑' p, rows R p = 1 := by
  cases R with
  | none => exact tsum_fullRow
  | some j => exact tsum_some _

/-- **The law** with rows `(1/2, 1/4, …)` at the start and `1` at the one production of each rule
`some j`. -/
def law : skeleton.ProperLaw where
  productionLaw R := ⟨rows R, ENNReal.summable.hasSum_iff.2 (tsum_rows R)⟩

theorem law_rows (R : Option ℕ) (p : skeleton.Production R) : law.rows R p = rows R p := rfl

/-- **The counts** for one draw: the moved row at the start, and at the rule `some j` the mass of
the production `j` in the cut row. -/
def counts (n : ℕ) : ∀ R, skeleton.Production R → ℝ≥0∞ := fun R => match R with
  | none => fun j => movedRow n j
  | some j => fun _ => cutRow n j

theorem one_le_charge (R : Option ℕ) (p : skeleton.Production R) : 1 ≤ charge R p := by
  cases R with
  | none => exact le_rfl
  | some j =>
    change (1 : ℝ≥0) ≤ ((j + 2 : ℕ) : ℝ≥0)
    exact_mod_cast (by omega : 1 ≤ j + 2)

theorem mult_none (j : ℕ) (S : Option ℕ) :
    skeleton.mult none (pick j) S = if S = some j then 1 else 0 := by
  change (Finsupp.single (some j) 1 : Option ℕ →₀ ℕ) S = _
  rw [Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

theorem mult_some (j : ℕ) (p : skeleton.Production (some j)) (S : Option ℕ) :
    skeleton.mult (some j) p S = 0 := rfl

theorem prodCharge_none (x : Option ℕ → ℝ≥0∞) (j : ℕ) :
    skeleton.prodCharge charge x (pick j) = 1 + x (some j) := by
  rw [prodCharge_eq_tsum, tsum_eq_single (some j) fun S hS => by
    rw [mult_none j S, if_neg hS, Nat.cast_zero, zero_mul], mult_none j, if_pos rfl, Nat.cast_one,
    one_mul]
  rfl

theorem prodCharge_some (x : Option ℕ → ℝ≥0∞) (j : ℕ) (p : skeleton.Production (some j)) :
    skeleton.prodCharge charge x p = ((j + 2 : ℕ) : ℝ≥0∞) := by
  rw [prodCharge_eq_tsum, ENNReal.tsum_eq_zero.2 fun S => by
    rw [mult_some, Nat.cast_zero, zero_mul], add_zero]
  exact ENNReal.coe_natCast _

theorem ruleMass_some (n j : ℕ) : skeleton.ruleMass (counts n) (some j) = cutRow n j := by
  rw [ruleMass_apply]
  exact tsum_some _

theorem ruleMass_none (n : ℕ) : skeleton.ruleMass (counts n) none = 1 := by
  rw [ruleMass_apply]
  exact tsum_movedRow n

theorem meanMatrix_none (q : ∀ R, skeleton.Production R → ℝ≥0∞) (R : Option ℕ) :
    skeleton.meanMatrix q R none = 0 := by
  rw [meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  cases R with
  | none =>
    obtain ⟨j, hj⟩ := exists_eq_pick p
    rw [hj, mult_none j, if_neg (Option.some_ne_none _).symm, Nat.cast_zero, mul_zero]
  | some j => rw [mult_some, Nat.cast_zero, mul_zero]

theorem meanMatrix_none_some (q : ∀ R, skeleton.Production R → ℝ≥0∞) (j : ℕ) :
    skeleton.meanMatrix q none (some j) = q none (pick j) := by
  rw [meanMatrix_apply, tsum_none]
  refine (tsum_eq_single j fun i hi => ?_).trans ?_
  · rw [mult_none i, if_neg fun h => hi (Option.some.inj h).symm, Nat.cast_zero, mul_zero]
  · rw [mult_none j, if_pos rfl, Nat.cast_one, mul_one]

theorem meanMatrix_some (q : ∀ R, skeleton.Production R → ℝ≥0∞) (j : ℕ) (R : Option ℕ) :
    skeleton.meanMatrix q (some j) R = 0 := by
  rw [meanMatrix_apply]
  exact ENNReal.tsum_eq_zero.2 fun p => by rw [mult_some, Nat.cast_zero, mul_zero]

/-- **The counts do not conserve flow** from `n = 1` on, whatever the root mass at the start. -/
theorem not_conservesFlow_counts (n : ℕ) (m : ℝ≥0∞) :
    ¬ skeleton.ConservesFlow (counts (n + 1)) (Pi.single none m) := fun h => by
  have h1 := h (some (n + 1))
  have hin : skeleton.countInflow (counts (n + 1)) (some (n + 1)) = movedRow (n + 1) (n + 1) := by
    refine Eq.trans (b := ∑' T, skeleton.meanMatrix (counts (n + 1)) T (some (n + 1))) rfl ?_
    rw [ENNReal.tsum_option, meanMatrix_none_some,
      ENNReal.tsum_eq_zero.2 fun j => meanMatrix_some _ _ _, add_zero]
    rfl
  rw [ruleMass_some, hin, Pi.single_eq_of_ne (Option.some_ne_none _), zero_add, movedRow,
    if_pos rfl] at h1
  set c := cutRow (n + 1) (n + 1) with hc
  have h2 : (1 - moved (n + 1)) * c + moved (n + 1) * c = (1 - moved (n + 1)) * c +
      moved (n + 1) * 1 := by
    rw [mul_one, ← h1, ← add_mul, tsub_add_cancel_of_le (moved_le_one _), one_mul]
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
    tsub_le_self) (cutRow_ne_top _ _))).1 h2
  have h4 : c = 1 := (ENNReal.mul_right_inj (moved_ne_zero _) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (moved_le_one _))).1 h3
  rw [hc, cutRow, if_neg (lt_irrefl _), if_pos rfl] at h4
  exact (pow_lt_one₀ zero_le (by norm_num : (2⁻¹ : ℝ≥0∞) < 1) n.succ_ne_zero).ne h4

theorem isAnchored_counts (n : ℕ) : skeleton.IsAnchored (counts n) (Pi.single none 1) := by
  intro R hR
  refine ⟨none, by simp, ?_⟩
  cases R with
  | none => exact .refl
  | some j =>
    rw [ruleMass_some] at hR
    refine Relation.ReflTransGen.single ⟨pick j, ?_, ?_⟩
    · change movedRow n j ≠ 0
      have h1 : (1 : ℝ≥0∞) - moved n ≠ 0 := by
        rw [Ne, tsub_eq_zero_iff_le, not_le]
        exact ENNReal.inv_lt_one.2 (by exact_mod_cast (by omega : 1 < n + 2))
      exact fun h => mul_ne_zero h1 hR (add_eq_zero.1 h).1
    · rw [mult_none j, if_pos rfl]
      exact one_ne_zero

theorem finite_support_counts (n : ℕ) :
    {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite := by
  let f : ℕ → Σ R, skeleton.Production R := fun j => ⟨none, pick j⟩
  let g : ℕ → Σ R, skeleton.Production R := fun j => ⟨some j, stop j⟩
  refine (((range (n + 1)).finite_toSet.image f).union
    ((range (n + 1)).finite_toSet.image g)).subset ?_
  rintro ⟨R, p⟩ h
  cases R with
  | none =>
    obtain ⟨j, hp⟩ := exists_eq_pick p
    refine .inl ⟨j, ?_, by rw [hp]⟩
    by_contra hj
    exact h ((congrArg (counts n none) hp).trans
      (movedRow_eq_zero (show n < j by simpa [Nat.lt_succ_iff] using hj)))
  | some j =>
    refine .inr ⟨j, ?_, rfl⟩
    by_contra hj
    exact h (cutRow_eq_zero (by simpa [Nat.lt_succ_iff] using hj))

theorem counts_ne_top (n : ℕ) (R : Option ℕ) (p : skeleton.Production R) : counts n R p ≠ ⊤ := by
  cases R with
  | none => exact movedRow_ne_top n p
  | some j => exact cutRow_ne_top n j

theorem treeLawVisitation_none : skeleton.treeLawVisitation law.rows none none = 1 := by
  rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same, NonnegKernel.smul_apply,
    ENNReal.tsum_eq_zero.2 fun T => by rw [NonnegKernel.transpose_apply, meanMatrix_none, zero_mul],
    add_zero]

theorem treeLawVisitation_some (j : ℕ) :
    skeleton.treeLawVisitation law.rows none (some j) = fullRow j := by
  rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_of_ne (Option.some_ne_none j),
    zero_add, NonnegKernel.smul_apply, ENNReal.tsum_option, treeLawVisitation_none, mul_one,
    NonnegKernel.transpose_apply, meanMatrix_none_some, ENNReal.tsum_eq_zero.2 fun T => by
      rw [NonnegKernel.transpose_apply, meanMatrix_some, zero_mul], add_zero]
  rfl

/-- **The counts converge at every production** to the law's expected uses. -/
theorem tendsto_counts (R : Option ℕ) (p : skeleton.Production R) : Tendsto (fun n => counts n R p)
    atTop (𝓝 (skeleton.treeLawExpectedUses law.rows none R p)) := by
  rw [treeLawExpectedUses_apply]
  cases R with
  | none => rw [treeLawVisitation_none, one_mul]; exact tendsto_movedRow p
  | some j =>
    rw [treeLawVisitation_some, show law.rows (some j) p = 1 from rfl, mul_one]
    exact tendsto_cutRow j

theorem expectedCharge_some (j : ℕ) :
    skeleton.expectedCharge charge law.rows (some j) = ((j + 2 : ℕ) : ℝ≥0∞) := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  rw [tsum_some, prodCharge_some]
  exact one_mul _

theorem expectedCharge_none : skeleton.expectedCharge charge law.rows none = 4 := by
  rw [expectedCharge_eq_tsum_rows_mul_prodCharge]
  rw [tsum_none]
  simp only [prodCharge_none, expectedCharge_some]
  change ∑' j, fullRow j * (1 + ((j + 2 : ℕ) : ℝ≥0∞)) = 4
  simp only [mul_add, mul_one]
  rw [ENNReal.tsum_add, tsum_fullRow, tsum_fullRow_charge]
  norm_num

/-- The charge per draw of the counts at stage `n` is one plus the charge `j + 2` on the cut row, so
four, less `2 ^ (-n)` (`tsum_cutRow_charge`). Here the skeleton is the one whose start has its
production `j` reference the rule `some j`, with its counts and its charge. -/
theorem tsum_counts_mul_charge (n : ℕ) : ∑' R, ∑' p, counts n R p * (charge R p : ℝ≥0∞) =
    1 + ∑' j, cutRow n j * ((j + 2 : ℕ) : ℝ≥0∞) := by
  rw [ENNReal.tsum_option]
  refine congrArg₂ _ ?_ (tsum_congr fun j => (tsum_some _).trans ?_)
  · exact Eq.trans (tsum_congr fun p => mul_one _) (tsum_movedRow n)
  · exact congrArg _ (ENNReal.coe_natCast _)

theorem countSystemSolution_some {n j : ℕ} (h0 : cutRow n j ≠ 0) :
    skeleton.countSystemSolution charge (counts n) (some j) = ((j + 2 : ℕ) : ℝ≥0∞) := by
  have hm := ruleMass_some n j
  have h := isCountSystemSolution_countSystemSolution charge (counts n) (some j)
    (by rwa [hm]) (by rw [hm]; exact cutRow_ne_top n j)
  rw [hm, tsum_some, prodCharge_some] at h
  exact (ENNReal.mul_right_inj h0 (cutRow_ne_top n j)).1 h

theorem countSystemSolution_none (n : ℕ) : skeleton.countSystemSolution charge (counts n) none =
    1 + ∑' j, movedRow n j * ((j + 2 : ℕ) : ℝ≥0∞) := by
  have hm := ruleMass_none n
  have h := isCountSystemSolution_countSystemSolution charge (counts n) none
    (by simp [hm]) (by simp [hm])
  rw [tsum_none] at h
  simp only [hm, one_mul, prodCharge_none] at h
  refine h.trans ?_
  change ∑' j, movedRow n j * (1 + skeleton.countSystemSolution charge (counts n) (some j)) = _
  simp only [mul_add, mul_one]
  rw [ENNReal.tsum_add, tsum_movedRow]
  refine congrArg _ (tsum_congr fun j => ?_)
  rcases lt_or_ge n j with hj | hj
  · rw [movedRow_eq_zero hj, zero_mul, zero_mul]
  · rw [countSystemSolution_some]
    rw [cutRow]
    split_ifs with h1 h2
    · exact fullRow_ne_zero j
    · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    · omega

/-- **The counts must conserve flow**: at a charge that is at least one and a law positive on every
production, counts of finite support, anchored at the start, that do not conserve flow from `n = 1`
on and converge at every production to the law's expected uses; the expected charge at the start is
four and the charge per draw tends to it, and the solution at the start tends to five. -/
theorem counts_readings :
    (∀ R p, 1 ≤ charge R p) ∧ (∀ R p, law.rows R p ≠ 0) ∧
    (∀ n, skeleton.IsAnchored (counts n) (Pi.single none 1) ∧
      {x : Σ R, skeleton.Production R | counts n x.1 x.2 ≠ 0}.Finite ∧
      ∀ R p, counts n R p ≠ ⊤) ∧
    (∀ n m, ¬ skeleton.ConservesFlow (counts (n + 1)) (Pi.single none m)) ∧
    (∀ R p, Tendsto (fun n => counts n R p) atTop
      (𝓝 (skeleton.treeLawExpectedUses law.rows none R p))) ∧
    skeleton.expectedCharge charge law.rows none = 4 ∧
    Tendsto (fun n => ∑' R, ∑' p, counts n R p * (charge R p : ℝ≥0∞)) atTop (𝓝 4) ∧
    Tendsto (fun n => skeleton.countSystemSolution charge (counts n) none) atTop (𝓝 5) := by
  refine ⟨one_le_charge, fun R p => ?_, fun n => ⟨isAnchored_counts n, finite_support_counts n,
    counts_ne_top n⟩, not_conservesFlow_counts, tendsto_counts, expectedCharge_none, ?_, ?_⟩
  · cases R with
    | none => exact fullRow_ne_zero p
    | some j => exact one_ne_zero
  · simp only [tsum_counts_mul_charge]
    simpa [show (1 : ℝ≥0∞) + 3 = 4 by norm_num] using tendsto_cutRow_charge.const_add 1
  · simp only [countSystemSolution_none]
    simpa [show (1 : ℝ≥0∞) + 4 = 5 by norm_num] using tendsto_movedRow_charge.const_add 1

end LostFlow

end PlugInHypothesesWitness

end CountableSkeleton

end PricedGrammars

end
