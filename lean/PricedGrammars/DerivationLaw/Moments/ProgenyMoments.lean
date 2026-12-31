/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
public import PricedGrammars.DerivationLaw.Moments.Variance
import PricedGrammars.DerivationLaw.Visitation.CountFlow
import PricedGrammars.DerivationLaw.Visitation.VisitCountReward

/-!
# All moments of the per-tree statistics, from one exponential moment

A finite exponential moment of the total progeny of a random derivation makes every polynomial
moment of the progeny finite, and with it every moment of any per-tree statistic dominated by a
constant multiple of the progeny: the derivation size, a visit count at a rule, and the
accumulated reward of any finite-valued reward.

## Main results

One parenthetical is the whole argument: *the per-tree statistics are at most a constant times the
size, so all their moments are finite.* Made precise:

* `derivAccum_const_one_eq_nodeCount`, `derivSize_eq_nodeCount` — the derivation size is
  the total progeny. (A `Derivation` expands at every node,
  so the two counts coincide on the nose.)
* `derivVisits_le_nodeCount` — a visit count is at most the total progeny, at
  every rule.
* `expect_pow_nodeCount_ne_top` — **one** finite exponential moment of the total
  progeny makes **every** polynomial moment finite, since `n^k ≤ C·z^n`
  (`exists_pow_le_mul_pow`).
* `derivAccum_le_mul_nodeCount` — an accumulated reward bounded at each expansion
  is at most that bound times the progeny.
* `expect_pow_ne_top_of_le_mul_nodeCount`, `expect_pow_derivAccum_ne_top` — hence
  every moment of such an observable, and of the accumulated reward of any
  finite-valued reward, is finite (given the exponential moment at every rule).

## Modeling decisions

* **The law is given.** Derivations follow the offspring law `L` of the grammar
  (`DerivationLaw.ProperLaw`), assumed subcritical (`IsSubcritical L`), so that the
  derivation law `DerivationLaw.derivPMF` exists. Nothing here builds or changes a law.
* **Counting.** The progeny is `DerivationLaw.nodeCount`, the number of expansions of a
  complete derivation; moments are `ℝ≥0∞`-valued expectations under `DerivationLaw.derivPMF`.
* **The exponential moment is a hypothesis**, the finiteness of
  `DerivationLaw.mgf L (ENNReal.ofReal z)` at some `z > 1`, at the root (for the progeny)
  or at every rule (for the dominated observables).

## Scope

* The moment results assume one finite exponential moment of the progeny at some `z > 1`; it
  is not derived here. For the law of a nonnegative, row-normalized assignment with mean-matrix
  spectral radius below one it is `TiltSupersolution.exists_mgf_ne_top_gt_one_assign`; the
  critical case is not covered.
* Finiteness only, with no explicit constants. No central limit theorem or covariance is
  stated here.

## Tags

branching process, total progeny, moments, exponential moment, subcriticality
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars MeasureTheory

namespace PricedGrammars

namespace ProgenyMoments

open VisitCountReward VisitCountReward
open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The derivation size is the total progeny -/

omit [DecidableEq V] in
/-- **The constant-`1` accumulated reward is the total progeny.** Both count the
expansions of a complete derivation. -/
theorem derivAccum_const_one_eq_nodeCount {R : V} (w : G.Derivation R) :
    derivAccum (fun _ _ => (1 : ℝ≥0∞)) w = (nodeCount w : ℝ≥0∞) := by
  induction w with
  | @node R' p ch ih =>
      have hnode : derivAccum (fun _ _ => (1 : ℝ≥0∞)) (.node p ch : G.Derivation R')
          = 1 + ∑ c : Σ U : V, Fin (G.mult R' p U),
              derivAccum (fun _ _ => (1 : ℝ≥0∞)) (ch c.1 c.2) := rfl
      rw [hnode, nodeCount_node]
      push_cast
      exact congrArg (fun x => 1 + x) (Finset.sum_congr rfl fun c _ => ih c.1 c.2)

/-- **The derivation size is the total progeny.** -/
theorem derivSize_eq_nodeCount {R : V} (w : G.Derivation R) :
    derivSize G w = (nodeCount w : ℝ≥0∞) := by
  rw [derivSize_eq_derivAccum_const_one, derivAccum_const_one_eq_nodeCount]

/-! ### The two per-tree statistics are polynomially bounded by the progeny -/

/-- **A visit count is at most the total progeny**. -/
theorem derivVisits_le_nodeCount {S : V} {R : V}
    (w : G.Derivation R) : derivVisits G w S ≤ (nodeCount w : ℝ≥0∞) := by
  induction w with
  | @node R' p ch ih =>
      rw [CountFlow.derivVisits_node, nodeCount_node]
      push_cast
      refine add_le_add ?_ (Finset.sum_le_sum fun c _ => ih c.1 c.2)
      split_ifs <;> simp

omit [DecidableEq V] in
/-- **The accumulated reward is at most a bound on the reward times the
progeny** — the derivation pays at most `C` at each of its expansions. -/
lemma derivAccum_le_mul_nodeCount {r : ∀ T : V, G.Production T → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ (T : V) (p : G.Production T), r T p ≤ C) {R : V} (w : G.Derivation R) :
    derivAccum r w ≤ C * (nodeCount w : ℝ≥0∞) := by
  induction w with
  | @node R' p ch ih =>
      have hnode : derivAccum r (.node p ch : G.Derivation R')
          = r R' p + ∑ c : Σ U : V, Fin (G.mult R' p U), derivAccum r (ch c.1 c.2) := rfl
      rw [hnode, nodeCount_node]
      push_cast
      rw [mul_add, mul_one]
      refine add_le_add (hC R' p) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => ih c.1 c.2

/-! ### One exponential moment gives every polynomial moment -/

/-- A power of `n` is dominated by a geometric with ratio `> 1`, uniformly. -/
theorem exists_pow_le_mul_pow_real {z : ℝ} (hz : 1 < z) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n : ℝ) ^ k ≤ C * z ^ n := by
  have hz0 : (0 : ℝ) < z := lt_trans zero_lt_one hz
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k (inv_nonneg.mpr hz0.le)
    (inv_lt_one_of_one_lt₀ hz)
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  have hzn : (0 : ℝ) < z ^ n := pow_pos hz0 n
  have h1 : (n : ℝ) ^ k * (z⁻¹) ^ n ≤ max C 0 :=
    le_trans (hC (Set.mem_range_self n)) (le_max_left _ _)
  calc (n : ℝ) ^ k = ((n : ℝ) ^ k * (z⁻¹) ^ n) * z ^ n := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0.ne', one_pow, mul_one]
    _ ≤ max C 0 * z ^ n := mul_le_mul_of_nonneg_right h1 hzn.le

/-- A power of `n` is at most a finite constant times `z ^ n`, for every `z > 1`, in `ℝ≥0∞`. -/
theorem exists_pow_le_mul_pow {z : ℝ} (hz : 1 < z) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, (n : ℝ≥0∞) ^ k ≤ C * ENNReal.ofReal z ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_pow_le_mul_pow_real hz k
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun n => ?_⟩
  have hz0 : (0 : ℝ) ≤ z := le_of_lt (lt_trans zero_lt_one hz)
  have hcast : ((n : ℝ≥0∞)) ^ k = ENNReal.ofReal ((n : ℝ) ^ k) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_pow hz0, ← ENNReal.ofReal_mul hC0]
  exact ENNReal.ofReal_le_ofReal (hC n)

section Law

variable (L : ProperLaw G) (hsub : IsSubcritical L)

/-- **Every polynomial moment of the total progeny is finite** as soon as one exponential moment is.
Here `L` is a subcritical offspring law and, at one `z > 1`, the exponential moment of the progeny
from the rule is finite. -/
theorem expect_pow_nodeCount_ne_top {z : ℝ} (hz : 1 < z) (R : V)
    (hmgf : PricedGrammars.DerivationLaw.mgf L (ENNReal.ofReal z) R ≠ ⊤) (k : ℕ) :
    PMF.expect (derivPMF L hsub R) (fun w => (nodeCount w : ℝ≥0∞) ^ k) ≠ ⊤ := by
  obtain ⟨C, hCtop, hC⟩ := exists_pow_le_mul_pow hz k
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hCtop hmgf) ?_
  rw [PMF.expect_def, PricedGrammars.DerivationLaw.mgf, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  calc derivPMF L hsub R w * (nodeCount w : ℝ≥0∞) ^ k
      ≤ derivMass L w * (C * ENNReal.ofReal z ^ nodeCount w) := by
        rw [derivPMF_apply]
        exact mul_le_mul' le_rfl (hC (nodeCount w))
    _ = C * (derivMass L w * ENNReal.ofReal z ^ nodeCount w) := by ring

/-- Every moment of a derivation observable dominated by a constant multiple of the progeny is
finite, since one finite exponential moment of the progeny makes all of its polynomial moments
finite. Here `L` is a subcritical offspring law and, at one `z > 1`, the exponential moment of the
progeny is finite at every rule. -/
theorem expect_pow_ne_top_of_le_mul_nodeCount {z : ℝ} (hz : 1 < z)
    (hmgf : ∀ T : V, PricedGrammars.DerivationLaw.mgf L
      (ENNReal.ofReal z) T ≠ ⊤) {C : ℝ≥0∞} (hC : C ≠ ⊤) {R : V}
    (g : G.Derivation R → ℝ≥0∞) (hg : ∀ w, g w ≤ C * (nodeCount w : ℝ≥0∞)) (k : ℕ) :
    PMF.expect (derivPMF L hsub R) (fun w => g w ^ k) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := C ^ k) (ENNReal.pow_ne_top hC)
    (expect_pow_nodeCount_ne_top L hsub hz R (hmgf R) k)) ?_
  rw [PMF.expect_def, PMF.expect_def, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  calc derivPMF L hsub R w * g w ^ k
      ≤ derivPMF L hsub R w * (C * (nodeCount w : ℝ≥0∞)) ^ k :=
        mul_le_mul' le_rfl (pow_le_pow_left' (hg w) k)
    _ = C ^ k * (derivPMF L hsub R w * (nodeCount w : ℝ≥0∞) ^ k) := by
        rw [mul_pow]; ring

/-- **Every moment of the accumulated reward of a random derivation is finite**, for every
finite-valued reward. Here `L` is a subcritical offspring law and, at one `z > 1`, the exponential
moment of the progeny is finite at every rule. -/
theorem expect_pow_derivAccum_ne_top {z : ℝ} (hz : 1 < z)
    (hmgf : ∀ T : V, PricedGrammars.DerivationLaw.mgf L
      (ENNReal.ofReal z) T ≠ ⊤) {r : ∀ T : V, G.Production T → ℝ≥0∞}
    (hr : ∀ T p, r T p ≠ ⊤) (k : ℕ) (R : V) :
    PMF.expect (derivPMF L hsub R) (fun w => derivAccum r w ^ k) ≠ ⊤ := by
  obtain ⟨C, hCtop, hC⟩ := exists_bound_of_ne_top hr
  exact expect_pow_ne_top_of_le_mul_nodeCount L hsub hz hmgf hCtop _
    (fun w => derivAccum_le_mul_nodeCount hC w) k


end Law


end ProgenyMoments

end PricedGrammars
