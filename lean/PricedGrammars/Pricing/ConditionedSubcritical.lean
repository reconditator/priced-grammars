/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DualWeights
public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedSupportRestriction
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.StrictSubinvariance
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.Pricing.ConditionedKeptTransport
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# When the conditioned law is subcritical

For a proper law `Q` on a skeleton, with finishing probabilities `q`, and a start `s`
with `q_s > 0`, the conditioned rows `keptConditionedRows` (the extinction-dual rows `Q̂`) read on
the conditioned skeleton `Ĝ` — the restriction along the support of `Q` at `s` (see
`PricedGrammars.Pricing.ConditionedSkeleton`) — are subcritical exactly when every component of
`Ĝ` on which finishing is certain (`q ≡ 1`) is subcritical under `Q` read on `Ĝ`. A component
where `q < 1` is always conditioned to a strictly subcritical block, and on a component where
`q ≡ 1` the conditioned rows are the rows.

## Main results

* `Skeleton.spectralRadius_blockOn_dualProb_lt_one` — on any skeleton, for rows `P`
  positive on every production with row sums at most one and a vector `q ∈ (0, 1]` solving
  `q_R = Σ_p P(p|R)·Π_S q_S^{c_p(S)}` that is least among the supersolutions below it, the block of
  the dual mean matrix on a component where `q < 1` has spectral radius below one.
* `Skeleton.extinctionVector_component_dichotomy` — on a component of `Ĝ`, `q` is identically
  one or below one everywhere.
* `Skeleton.blockOn_meanMatrix_precondition_eq` — on a component of `Ĝ` where `q ≡ 1` the
  blocks of the mean matrices of `Q̂` and of `Q` coincide.
* `Skeleton.componentRadius_keptConditionedRows_lt_one` — on a component of `Ĝ` where `q < 1` the
  block of the mean matrix of `Q̂` has radius below one.
* `Skeleton.componentRadius_keptConditionedRows_dichotomy` — each component of `Ĝ` is of one of the
  two kinds: `q < 1` and a conditioned block of radius below one, or `q ≡ 1`, unchanged rows and an
  unchanged radius.
* `Skeleton.isSubcriticalLaw_precondition_extinctionDualRows_iff` — the criterion, for a
  proper law on a skeleton and a start that finishes with positive probability.

## Modeling decisions

* **Components** are the `Condensation.component` of `Ĝ` (a rule together with the rules
  mutually
  reachable with it); "subcritical under `Q`" for a component is `Matrix.componentRadius` of the
  mean matrix
  of `Q` read on `Ĝ`, below one; "subcritical" for `Q̂` is `IsSubcriticalLaw` on `Ĝ`.
* **Leastness enters through supersolutions.** The strictness on a component with `q < 1` is
  obtained by contradiction: if no member had slack, a supersolution strictly below `q` on the
  component would exist, against leastness (`extinctionVector_le_of_supersolution_precondition`).
* **The rows are an input.** `Q` and `Q̂` are read, never edited.

* **The conditioned skeleton is a restriction.** `Ĝ` is `restrictToKept` along the support of `Q`
  at `s`, formed from `q_s > 0`; its rules and productions are those the start reaches along
  productions of positive extinction-dual value (`restrictToKept_supportMask_data`), so no rule of
  `Ĝ` is left without a production. `Q` read on `Ĝ` is `keptProdFun`.

## Scope

The criterion is about the mean matrix of `Q̂` on `Ĝ` only: a component of the skeleton that the
start reaches only through dropped productions is not read. At `q_s = 0` there is no conditioned
skeleton (the start has no production of positive extinction-dual value) and nothing is stated.
The general block lemma assumes the rows positive on every production and a leastness hypothesis
stated for supersolutions between `0` and `q`.

## Tags

conditioned law, extinction dual, subcritical, spectral radius, component, Perron–Frobenius
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix PricedGrammars.DualWeights

namespace PricedGrammars

namespace Skeleton

section Generic

variable {K : Type*} [Fintype K] [DecidableEq K] {H : Skeleton K}

omit [DecidableEq K] in
/-- An affine map `a ↦ a - t·(1 - a)` commutes with a monomial in which at most one slot (counted
with multiplicity) carries a value other than one. -/
theorem prod_pow_sub_mul_one_sub {a : K → ℝ} {c : K → ℕ} (t : ℝ)
    (h : ∑ S ∈ Finset.univ.filter (fun S => a S ≠ 1), c S ≤ 1) :
    ∏ S, (a S - t * (1 - a S)) ^ c S = ∏ S, a S ^ c S - t * (1 - ∏ S, a S ^ c S) := by
  classical
  by_cases hex : ∃ S₀, a S₀ ≠ 1 ∧ c S₀ ≠ 0
  · obtain ⟨S₀, ha₀, hc₀⟩ := hex
    have hmem₀ : S₀ ∈ Finset.univ.filter (fun S => a S ≠ 1) := by simp [ha₀]
    have hothers : ∀ S, S ≠ S₀ → a S = 1 ∨ c S = 0 := by
      intro S hS
      by_contra hcon
      push Not at hcon
      have hmem : S ∈ Finset.univ.filter (fun S => a S ≠ 1) := by simp [hcon.1]
      have hsub : ({S, S₀} : Finset K) ⊆ Finset.univ.filter (fun S => a S ≠ 1) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hmem
        · rw [Finset.mem_singleton.1 hx]; exact hmem₀
      have := (Finset.sum_le_sum_of_subset (f := c) hsub).trans h
      rw [Finset.sum_pair hS] at this
      omega
    have hc1 : c S₀ = 1 := by
      have := (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hmem₀).trans h
      omega
    have hfac : ∀ S, S ≠ S₀ → (a S - t * (1 - a S)) ^ c S = 1 := by
      intro S hS
      rcases hothers S hS with h1 | h0
      · rw [h1]; simp
      · rw [h0, pow_zero]
    have hfac' : ∀ S, S ≠ S₀ → a S ^ c S = 1 := by
      intro S hS
      rcases hothers S hS with h1 | h0
      · rw [h1, one_pow]
      · rw [h0, pow_zero]
    rw [Finset.prod_eq_single S₀ (fun S _ hS => hfac S hS) (by simp),
      Finset.prod_eq_single S₀ (fun S _ hS => hfac' S hS) (by simp), hc1, pow_one, pow_one]
  · push Not at hex
    have hfac : ∀ S, (a S - t * (1 - a S)) ^ c S = 1 := by
      intro S
      by_cases h1 : a S = 1
      · rw [h1]; simp
      · rw [hex S h1, pow_zero]
    have hfac' : ∀ S, a S ^ c S = 1 := by
      intro S
      by_cases h1 : a S = 1
      · rw [h1, one_pow]
      · rw [hex S h1, pow_zero]
    rw [Finset.prod_eq_one fun S _ => hfac S, Finset.prod_eq_one fun S _ => hfac' S]
    ring

/-- Inside a component, a reference path of the skeleton is a path of positive entries of the block
of a mean matrix whose rows are positive on every production. -/
theorem reachable_blockOn_component {P : ∀ R : K, H.Production R → ℝ} (hP : ∀ R p, 0 < P R p) (T :
    K)
    {i j : K} (hi : i ∈ Condensation.component H T) (hj : j ∈ Condensation.component H T)
    (hij : Condensation.ReachByStep H i j) :
    ((H.meanMatrix P).blockOn (Condensation.component H T : Set K)).Reachable i j := by
  have hnn : ∀ a b, 0 ≤ ((H.meanMatrix P).blockOn (Condensation.component H T : Set K)) a b := by
    intro a b
    by_cases ha : a ∈ (Condensation.component H T : Set K)
    · by_cases hb : b ∈ (Condensation.component H T : Set K)
      · rw [blockOn_of_mem ha hb]; exact H.meanMatrix_nonneg (fun R p => (hP R p).le) a b
      · rw [blockOn_of_notMem_right hb]
    · rw [blockOn_of_notMem_left ha]
  have hstep : ∀ a b, a ∈ Condensation.component H T → b ∈ Condensation.component H T →
      Condensation.Refs H a b →
      ((H.meanMatrix P).blockOn (Condensation.component H T : Set K)).Reachable a b := by
    intro a b ha hb hab
    refine reachable_of_apply_pos ?_
    rw [blockOn_of_mem (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)]
    exact meanMatrix_pos_of_refs_of_forall_pos (hP a) hab
  induction hij using Relation.TransGen.head_induction_on with
  | single h => exact hstep _ _ hi hj h
  | head h hcj ih =>
    rename_i a c
    have hc : c ∈ Condensation.component H T :=
      Condensation.mem_component_of_reach_of_reach H hi hj (Relation.TransGen.single h) hcj
    exact (hstep a c hi hc h).trans hnn (ih hc)

omit [DecidableEq K] in
/-- **A closed set with full rows and at most one unfinished reference per production finishes with
probability one.** Let `P` be nonnegative, `q` nonnegative with `Σ_p P(p|R)·Π_S q_S^{c_p(S)} ≤ q_R`
at every `R`, and the least such vector among `0 ≤ x ≤ q`, and `C` a set of rules with `0 < q ≤ 1`
on `C` and rows of `P` summing to one on `C`. If every production of a rule of `C` refers at most
once to rules with `q ≠ 1`, and every rule with `q ≠ 1` referenced from `C` lies in `C`, then
`q = 1` on `C`. -/
private theorem eq_one_on_of_mult_le_one_of_isLeast {P : ∀ R : K, H.Production R → ℝ}
    {q : K → ℝ} (hP0 : ∀ R p, 0 ≤ P R p) (hq0 : ∀ S, 0 ≤ q S)
    (hsup : ∀ R, ∑ p : H.Production R, P R p * ∏ S, q S ^ H.mult R p S ≤ q R)
    (hleast : ∀ x : K → ℝ, 0 ≤ x → x ≤ q →
      (∀ R, ∑ p : H.Production R, P R p * ∏ S, x S ^ H.mult R p S ≤ x R) → q ≤ x)
    {C : Finset K} (hqpos : ∀ S ∈ C, 0 < q S) (hq1 : ∀ S ∈ C, q S ≤ 1)
    (hfull : ∀ i ∈ C, ∑ p : H.Production i, P i p = 1)
    (hone : ∀ i ∈ C, ∀ p : H.Production i,
      ∑ S ∈ Finset.univ.filter (fun S => q S ≠ 1), H.mult i p S ≤ 1)
    (hstay : ∀ i ∈ C, ∀ (p : H.Production i) S, H.mult i p S ≠ 0 → S ∉ C → q S = 1) :
    ∀ T ∈ C, q T = 1 := by
  classical
  intro T hT
  by_contra hTne
  -- a supersolution strictly below `q` on `C`
  obtain ⟨S₀, hS₀C, hS₀⟩ := Finset.exists_min_image C q ⟨T, hT⟩
  set t := q S₀ with htdef
  have ht0 : 0 < t := hqpos S₀ hS₀C
  set x : K → ℝ := fun S => if S ∈ C then q S - t * (1 - q S) else q S with hxdef
  have hx0 : 0 ≤ x := by
    intro S
    simp only [hxdef, Pi.zero_apply]
    split_ifs with hS
    · nlinarith [hS₀ S hS, hq1 S hS, mul_pos ht0 (hqpos S hS)]
    · exact hq0 S
  have hxq : x ≤ q := by
    intro S
    simp only [hxdef]
    split_ifs with hS
    · nlinarith [hq1 S hS]
    · exact le_rfl
  have hxsup : ∀ R, ∑ p : H.Production R, P R p * ∏ S, x S ^ H.mult R p S ≤ x R := by
    intro R
    by_cases hR : R ∈ C
    · have hfac : ∀ p : H.Production R, ∏ S, x S ^ H.mult R p S
          = ∏ S, (q S - t * (1 - q S)) ^ H.mult R p S := by
        intro p
        refine Finset.prod_congr rfl fun S _ => ?_
        by_cases hc : H.mult R p S = 0
        · rw [hc, pow_zero, pow_zero]
        · by_cases hS : S ∈ C
          · simp only [hxdef, if_pos hS]
          · simp only [hxdef, if_neg hS, hstay R hR p S hc hS]
            ring
      simp only [hfac, prod_pow_sub_mul_one_sub t (hone R hR _)]
      simp only [hxdef, if_pos hR]
      have : ∑ p : H.Production R, P R p * (∏ S, q S ^ H.mult R p S
          - t * (1 - ∏ S, q S ^ H.mult R p S))
          = (1 + t) * ∑ p : H.Production R, P R p * ∏ S, q S ^ H.mult R p S
            - t * ∑ p : H.Production R, P R p := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [this, hfull R hR]
      nlinarith [hsup R]
    · simp only [hxdef, if_neg hR]
      refine le_trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hP0 R p)) (hsup R)
      exact Finset.prod_le_prod (fun S _ => pow_nonneg (hx0 S) _)
        fun S _ => pow_le_pow_left₀ (hx0 S) (hxq S) _
  have hqx := hleast x hx0 hxq hxsup T
  simp only [hxdef, if_pos hT] at hqx
  nlinarith [lt_of_le_of_ne (hq1 T hT) hTne, ht0]

/-- **A component on which nothing finishes with probability one is strictly subcritical for the
dual rows.** Let `P` be rows positive on every production with row sums at most one, and
`q ∈ (0, 1]` a solution of `q_R = Σ_p P(p|R)·Π_S q_S^{c_p(S)}` that is least among the
supersolutions `0 ≤ x ≤ q`. On a component where `q < 1` at every member, the block of the mean
matrix of the dual rows `P(p|R)·Π_S q_S^{c_p(S)}/q_R` has spectral radius below one. -/
theorem spectralRadius_blockOn_dualProb_lt_one [Nonempty K] {P : ∀ R : K, H.Production R → ℝ}
    {q : K → ℝ} (hP : ∀ R p, 0 < P R p) (hq0 : ∀ S, 0 < q S) (hq1 : ∀ S, q S ≤ 1)
    (hPsum : ∀ R, ∑ p : H.Production R, P R p ≤ 1)
    (hfix : ∀ R, q R = ∑ p : H.Production R, P R p * ∏ S, q S ^ H.mult R p S)
    (hleast : ∀ x : K → ℝ, 0 ≤ x → x ≤ q →
      (∀ R, ∑ p : H.Production R, P R p * ∏ S, x S ^ H.mult R p S ≤ x R) → q ≤ x)
    (T : K) (hlt : ∀ S ∈ Condensation.component H T, q S < 1) :
    spectralRadius ℂ (((H.meanMatrix (dualProb P q)).blockOn
      (Condensation.component H T : Set K)).map Complex.ofReal) < 1 := by
  classical
  set C := Condensation.component H T with hCdef
  set M := H.meanMatrix (dualProb P q)
  set A := M.blockOn (C : Set K) with hAdef
  have hP0 : ∀ R p, 0 ≤ P R p := fun R p => (hP R p).le
  have hMnn : ∀ i j, 0 ≤ M i j := meanMatrix_dual_nonneg hP0 hq0
  have hz0 : ∀ S, 0 ≤ zvec q S := zvec_nonneg hq0 hq1
  set z : K → ℝ := fun i => if i ∈ C then zvec q i else 0 with hzdef
  -- the row identity: the block part plus the escape part is the full row
  set e3 : K → ℝ := fun i => ∑ j, if j ∈ C then 0 else M i j * zvec q j with he3
  have he3nn : ∀ i, 0 ≤ e3 i := fun i => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hMnn i j) (hz0 j)
  have hAz : ∀ i ∈ C, (A *ᵥ z) i + e3 i = (M *ᵥ zvec q) i := by
    intro i hi
    rw [mulVec, dotProduct, mulVec, dotProduct, he3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ C
    · rw [hAdef, blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hzdef]
      simp [hj]
    · rw [hAdef, blockOn_of_notMem_right (fun h => hj (Finset.mem_coe.1 h))]
      simp [hj]
  -- the full row is at most the certificate value
  have hterm : ∀ i (p : H.Production i), dualProb P q i p * (∑ S, (H.mult i p S : ℝ) * zvec q S)
      ≤ (P i p - P i p * ∏ S, q S ^ H.mult i p S) / q i :=
    fun i p => dualProb_mul_sum_mult_le hP0 hq0 hq1 i p
  have hsumterm : ∀ i, ∑ p : H.Production i, (P i p - P i p * ∏ S, q S ^ H.mult i p S) / q i
      = (∑ p : H.Production i, P i p - q i) / q i := by
    intro i
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← hfix]
  have hzq : ∀ i, zvec q i = (1 - q i) / q i := fun i => (zvec_eq (hq0 i)).symm
  have hrow : ∀ i, (M *ᵥ zvec q) i ≤ zvec q i := by
    intro i
    rw [← sum_assign_mul_sum_mult, hzq]
    refine (Finset.sum_le_sum fun p _ => hterm i p).trans ?_
    rw [hsumterm]
    exact div_le_div_of_nonneg_right (by linarith [hPsum i]) (hq0 i).le
  -- the slack vector
  set w : K → ℝ := fun i => if i ∈ C then zvec q i - (A *ᵥ z) i else 0 with hwdef
  have hwnn : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hi : i ∈ C
    · simp only [hwdef, if_pos hi]
      linarith [hAz i hi, hrow i, he3nn i]
    · simp [hwdef, hi]
  -- some member of the component has positive slack
  obtain ⟨R₀, hR₀, hw₀⟩ : ∃ R₀ ∈ C, 0 < w R₀ := by
    by_contra hall
    push Not at hall
    have heq : ∀ i ∈ C, zvec q i ≤ (A *ᵥ z) i := by
      intro i hi
      have := hall i hi
      simp only [hwdef, if_pos hi] at this
      linarith
    -- the three consequences of zero slack
    have hesc : ∀ i ∈ C, e3 i = 0 := by
      intro i hi
      linarith [heq i hi, hAz i hi, hrow i, he3nn i]
    have hfull : ∀ i ∈ C, ∑ p : H.Production i, P i p = 1 := by
      intro i hi
      have h1 : zvec q i ≤ (M *ᵥ zvec q) i := by linarith [heq i hi, hAz i hi, he3nn i]
      have h2 : (M *ᵥ zvec q) i ≤ (∑ p : H.Production i, P i p - q i) / q i := by
        rw [← sum_assign_mul_sum_mult, ← hsumterm]
        exact Finset.sum_le_sum fun p _ => hterm i p
      rw [hzq] at h1
      have h3 := h1.trans h2
      rw [div_le_div_iff_of_pos_right (hq0 i)] at h3
      linarith [hPsum i]
    have hprodeq : ∀ i ∈ C, ∀ p : H.Production i,
        dualProb P q i p * (∑ S, (H.mult i p S : ℝ) * zvec q S)
          = (P i p - P i p * ∏ S, q S ^ H.mult i p S) / q i := by
      intro i hi p
      have h1 : zvec q i ≤ (M *ᵥ zvec q) i := by linarith [heq i hi, hAz i hi, he3nn i]
      rw [← sum_assign_mul_sum_mult, hzq] at h1
      have h2 : ∑ p : H.Production i, (P i p - P i p * ∏ S, q S ^ H.mult i p S) / q i
          ≤ ∑ p : H.Production i, dualProb P q i p * (∑ S, (H.mult i p S : ℝ) * zvec q S) := by
        rw [hsumterm, hfull i hi]
        exact h1
      exact (Finset.sum_eq_sum_iff_of_le fun p _ => hterm i p).1
        (le_antisymm (Finset.sum_le_sum fun p _ => hterm i p) h2) p (Finset.mem_univ _)
    have hDpos : ∀ i (p : H.Production i), 0 < dualProb P q i p := fun i p =>
      div_pos (mul_pos (hP i p) (prod_q_pos hq0 _)) (hq0 i)
    -- at most one live slot
    have hone : ∀ i ∈ C, ∀ p : H.Production i,
        ∑ S ∈ Finset.univ.filter (fun S => q S ≠ 1), H.mult i p S ≤ 1 := by
      intro i hi p
      by_contra h2
      push Not at h2
      obtain ⟨S₁, hS₁, S₂, hS₂, hec⟩ :=
        Finset.exists_twoSlot_le (H.mult i p)
          (Finset.univ.filter fun S => q S ≠ 1) (by omega)
      have hlive : ∀ S ∈ Finset.univ.filter (fun S => q S ≠ 1), 0 < zvec q S := fun S hS =>
        zvec_pos (hq0 S) (lt_of_le_of_ne (hq1 S) (Finset.mem_filter.1 hS).2)
      have hadd := dualProb_mul_sum_mult_add_le hP0 hq0 hq1 i p S₁ S₂ hec
      rw [← hprodeq i hi p] at hadd
      have : 0 < dualProb P q i p * (zvec q S₁ * zvec q S₂) :=
        mul_pos (hDpos i p) (mul_pos (hlive S₁ hS₁) (hlive S₂ hS₂))
      linarith
    -- a live slot stays in the component
    have hstay : ∀ i ∈ C, ∀ (p : H.Production i) S, H.mult i p S ≠ 0 → S ∉ C → q S = 1 := by
      intro i hi p S hS hSC
      by_contra hq
      have hzS : 0 < zvec q S := zvec_pos (hq0 S) (lt_of_le_of_ne (hq1 S) hq)
      have hMS : 0 < M i S := meanMatrix_pos_of_refs_of_forall_pos (hDpos i) ⟨p, hS⟩
      have hle : M i S * zvec q S ≤ e3 i := by
        rw [he3]
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j =>
          if j ∈ C then 0 else M i j * zvec q j) (fun j _ => ?_) (Finset.mem_univ S))
        · simp [hSC]
        · split_ifs
          · exact le_rfl
          · exact mul_nonneg (hMnn i j) (hz0 j)
      linarith [hesc i hi, mul_pos hMS hzS]
    have hT := eq_one_on_of_mult_le_one_of_isLeast hP0 (fun S => (hq0 S).le)
      (fun R => (hfix R).ge) hleast (fun S _ => hq0 S) (fun S _ => hq1 S) hfull hone hstay T
      (Condensation.mem_component_self H T)
    exact (hlt T (Condensation.mem_component_self H T)).ne hT
  -- the gap propagates around the component
  obtain ⟨i₁, hi₁, hi₁max⟩ := Finset.exists_max_image C z ⟨R₀, hR₀⟩
  have hzpos : ∀ i ∈ C, 0 < z i := by
    intro i hi
    simp only [hzdef, if_pos hi]
    exact zvec_pos (hq0 i) (hlt i hi)
  have hi₁pos : 0 < z i₁ := hzpos i₁ hi₁
  refine Matrix.spectralRadius_lt_one_of_gap (z := z) (w := w) (T := C) (R₀ := R₀)
    (θ := w R₀ / z i₁) (fun i j => ?_)
    (fun i j hi => blockOn_of_notMem_left fun hc => hi (Finset.mem_coe.1 hc))
    (fun i j hj => blockOn_of_notMem_right fun hc => hj (Finset.mem_coe.1 hc))
    hR₀ (fun i hi => ?_) hzpos (fun i hi => by simp [hzdef, hi]) hwnn
    (div_pos hw₀ hi₁pos) (fun i hi => ?_) (fun i hi => ?_)
  · rw [hAdef]
    by_cases hi : i ∈ (C : Set K)
    · by_cases hj : j ∈ (C : Set K)
      · rw [blockOn_of_mem hi hj]; exact hMnn i j
      · rw [blockOn_of_notMem_right hj]
    · rw [blockOn_of_notMem_left hi]
  · by_cases hiR : i = R₀
    · exact ⟨0, by rw [hiR, pow_zero, one_apply_eq]; exact one_pos⟩
    · obtain ⟨k, -, hk⟩ := reachable_blockOn_component (P := dualProb P q)
        (fun R p => div_pos (mul_pos (hP R p) (prod_q_pos hq0 _)) (hq0 R)) T hi hR₀
        (Condensation.reach_of_mem_component_of_ne H hi hR₀ hiR)
      exact ⟨k, hk⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hi₁pos]
    exact mul_le_mul_of_nonneg_left (hi₁max i hi) hw₀.le
  · change (A *ᵥ z) i + (if i ∈ C then zvec q i - (A *ᵥ z) i else 0) ≤
      (if i ∈ C then zvec q i else 0)
    rw [if_pos hi, if_pos hi]
    linarith

end Generic

section Conditioned

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A production of the restriction along a family `A` at a rule of the restriction references
only rules of the restriction, so a monomial over all rules is the monomial over the rules of the
restriction (the real-valued case of `prod_pow_restrictToKept_mult`, read the other way). -/
theorem prod_pow_mult_reachSet {A : ∀ R, Finset (G.Production R)} {s : V}
    {hs : G.IsMaskProductive A s} (R : {R : V // R ∈ G.keptReachSet A s hs})
    (p : (G.restrictToKept A s hs).Production R) (x : V → ℝ) :
    ∏ S, x S ^ G.mult R.1 p.1 S =
      ∏ S : {R : V // R ∈ G.keptReachSet A s hs}, x S.1 ^ G.mult R.1 p.1 S.1 :=
  (prod_pow_restrictToKept_mult G s A hs R p x).symm

/-- A production of positive extinction-dual value has positive value under the law. Here the law is
proper. -/
theorem pos_of_extinctionDualRows_pos {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    {p : G.Production R} (hp : 0 < G.extinctionDualRows Q R p) : 0 < Q R p := by
  refine lt_of_le_of_ne (hQ.1 R p) fun h0 => ?_
  rw [extinctionDualRows_apply, ← h0, zero_mul, zero_div] at hp
  exact lt_irrefl 0 hp

/-- **The finishing equations, read on the conditioned skeleton**: when the start finishes with
positive probability, at every rule of the restriction along the support of `Q` at `s`, `q_R` is the
sum over the productions of the restriction only — a dropped production contributes nothing. Here
`Q` is proper. -/
theorem extinctionVector_eq_sum_precondition {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) :
    G.extinctionVector Q R.1 =
      ∑ p : (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R, Q R.1 p.1 *
        ∏ S : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)},
          G.extinctionVector Q S.1 ^ G.mult R.1 p.1 S.1 := by
  classical
  have hR := extinctionVector_pos_of_mem_reachSet hQ hs R
  rw [Finset.sum_congr rfl fun p _ => by rw [← prod_pow_mult_reachSet R p],
    extinctionVector_eq_sum hQ R.1]
  rw [show (∑ p : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R,
      Q R.1 p.1 * ∏ S, G.extinctionVector Q S ^ G.mult R.1 p.1 S)
      = ∑ p ∈ G.keptProductiveMask (G.supportMask Q) R.1,
        Q R.1 p * ∏ S, G.extinctionVector Q S ^ G.mult R.1 p S from
      Finset.sum_attach (G.keptProductiveMask (G.supportMask Q) R.1)
        (fun p => Q R.1 p * ∏ S, G.extinctionVector Q S ^ G.mult R.1 p S)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
  have h0 : G.extinctionDualRows Q R.1 p = 0 :=
    le_antisymm (not_lt.1 ((extinctionDualRows_pos_iff_mem_keptProductiveMask hQ p).not.2 hp))
      (extinctionDualRows_nonneg hQ R.1 p)
  rw [extinctionDualRows_apply, div_eq_zero_iff] at h0
  exact h0.resolve_right hR.ne'

/-- **Leastness, read on the conditioned skeleton**: a nonnegative supersolution of the finishing
equations of the restriction along the support of `Q` at `s` that lies below `q` lies above it. Here
`Q` is proper and the rule `s` finishes with positive probability. -/
theorem extinctionVector_le_of_supersolution_precondition {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (x : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)} → ℝ)
    (hx0 : 0 ≤ x) (hxq : ∀ R, x R ≤ G.extinctionVector Q R.1)
    (hsup : ∀ R, ∑ p : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R,
      Q R.1 p.1 * ∏ S, x S ^ G.mult R.1 p.1 S.1 ≤ x R) (R) :
    G.extinctionVector Q R.1 ≤ x R := by
  classical
  set y : V → ℝ := fun S => if h : S ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) then x ⟨S, h⟩
    else G.extinctionVector Q S
    with hy
  have hq0 : ∀ S, 0 ≤ G.extinctionVector Q S := fun S => (extinctionVector_mem_Icc hQ S).1
  have hy0 : 0 ≤ y := by
    intro S
    simp only [hy, Pi.zero_apply]
    split_ifs
    · exact hx0 _
    · exact hq0 S
  have hyq : y ≤ G.extinctionVector Q := by
    intro S
    simp only [hy]
    split_ifs
    · exact hxq _
    · exact le_rfl
  have hsup' : G.generatingMap Q y ≤ y := by
    intro T
    by_cases hT : T ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)
    · have hRpos : 0 < G.extinctionVector Q T :=
        extinctionVector_pos_of_mem_reachSet hQ hs ⟨T, hT⟩
      rw [generatingMap_apply _ _ _]
      have hyT : y T = x ⟨T, hT⟩ := by simp only [hy, dif_pos hT]
      rw [hyT]
      refine le_trans (le_of_eq ?_) (hsup ⟨T, hT⟩)
      have hcong : (∑ p : (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production ⟨T, hT⟩,
          Q T p.1 * ∏ S : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}, x S ^ G.mult T p.1 S.1)
          = ∑ p : (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production ⟨T, hT⟩,
          Q T p.1 * ∏ S, y S ^ G.mult T p.1 S :=
        Finset.sum_congr rfl fun p _ => by
          rw [prod_pow_mult_reachSet ⟨T, hT⟩ p y]
          exact congrArg _ (Finset.prod_congr rfl fun S _ => by simp only [hy, dif_pos S.2])
      rw [hcong, show (∑ p : (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production ⟨T, hT⟩,
          Q T p.1 * ∏ S, y S ^ G.mult T p.1 S)
          = ∑ p ∈ G.keptProductiveMask (G.supportMask Q) T, Q T p * ∏ S, y S ^ G.mult T p S from
        Finset.sum_attach (G.keptProductiveMask (G.supportMask Q) T)
          (fun p => Q T p * ∏ S, y S ^ G.mult T p S)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
      have h0 : G.extinctionDualRows Q T p = 0 :=
        le_antisymm
          (not_lt.1 ((extinctionDualRows_pos_iff_mem_keptProductiveMask hQ p).not.2 hp))
          (extinctionDualRows_nonneg hQ T p)
      rw [extinctionDualRows_apply, div_eq_zero_iff, mul_eq_zero] at h0
      rcases h0 with (hQ0 | hprod) | hq
      · rw [hQ0, zero_mul]
      · obtain ⟨S, -, hS⟩ := Finset.prod_eq_zero_iff.1 hprod
        have hqS : G.extinctionVector Q S = 0 := pow_eq_zero_iff'.1 hS |>.1
        have hc : G.mult T p S ≠ 0 := (pow_eq_zero_iff'.1 hS).2
        have hSn : S ∉ G.keptReachSet (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) := fun hSm =>
          (extinctionVector_pos_of_mem_reachSet hQ hs ⟨S, hSm⟩).ne' hqS
        have hyS : y S = 0 := by simp only [hy, dif_neg hSn, hqS]
        rw [Finset.prod_eq_zero (Finset.mem_univ S) (by rw [hyS, zero_pow hc]), mul_zero]
      · exact absurd hq hRpos.ne'
    · have hyT : y T = G.extinctionVector Q T := by simp only [hy, dif_neg hT]
      rw [hyT]
      refine le_trans (generatingMap_mono hQ.1 hy0 hyq T) (le_of_eq ?_)
      rw [generatingMap_apply _ _ _, ← extinctionVector_eq_sum hQ T]
  have h := extinctionVector_le_of_generatingMap_le hQ.1 hy0 hsup' R.1
  simp only [hy, dif_pos R.2] at h
  exact h

/-- **Finishing with probability one passes to the referenced rules**: at a rule that finishes
almost surely, every production of positive value references only rules that finish almost surely.
Here `Q` is proper. -/
theorem prod_eq_one_of_extinctionVector_eq_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hR : G.extinctionVector Q R = 1) {p : G.Production R}
    (hp : 0 < Q R p) : ∏ S, G.extinctionVector Q S ^ G.mult R p S = 1 := by
  have hq := extinctionVector_mem_Icc hQ
  have hle : ∀ p' : G.Production R, ∏ S, G.extinctionVector Q S ^ G.mult R p' S ≤ 1 := fun p' =>
    Finset.prod_le_one (fun S _ => pow_nonneg (hq S).1 _) fun S _ => pow_le_one₀ (hq S).1 (hq S).2
  have hsum : ∑ p' : G.Production R, Q R p' * (1 - ∏ S, G.extinctionVector Q S ^ G.mult R p' S) = 0
      := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← extinctionVector_eq_sum hQ, hR,
      hQ.2 R, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
    mul_nonneg (hQ.1 R p') (sub_nonneg.2 (hle p'))).1 hsum p (Finset.mem_univ _)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hp.ne'
  · linarith

/-- At a rule that finishes almost surely, a production of positive value references only rules that
finish almost surely. Here the law is proper. -/
theorem extinctionVector_eq_one_of_mult_ne_zero {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (hR : G.extinctionVector Q R = 1) {p : G.Production R}
    (hp : 0 < Q R p) {S : V} (hS : G.mult R p S ≠ 0) : G.extinctionVector Q S = 1 := by
  classical
  have hq := extinctionVector_mem_Icc hQ
  have hπ := prod_eq_one_of_extinctionVector_eq_one hQ hR hp
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ S)] at hπ
  have hrest : ∏ T ∈ Finset.univ.erase S, G.extinctionVector Q T ^ G.mult R p T ≤ 1 :=
    Finset.prod_le_one (fun T _ => pow_nonneg (hq T).1 _) fun T _ => pow_le_one₀ (hq T).1 (hq T).2
  have hS1 : G.extinctionVector Q S ^ G.mult R p S ≤ 1 := pow_le_one₀ (hq S).1 (hq S).2
  have hS0 : 0 ≤ G.extinctionVector Q S ^ G.mult R p S := pow_nonneg (hq S).1 _
  have hge : 1 ≤ G.extinctionVector Q S ^ G.mult R p S := by nlinarith
  exact (pow_eq_one_iff_of_nonneg (hq S).1 hS).1 (le_antisymm hS1 hge)

/-- Finishing with probability one propagates along the references of the conditioned skeleton (the
restriction along the support of `Q` at a start that finishes with positive probability). Here `Q`
is a proper law. -/
theorem extinctionVector_eq_one_of_reach_precondition {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    {R S : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}}
    (h : Condensation.ReachByStep (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R S)
    (hR : G.extinctionVector Q R.1 = 1) :
    G.extinctionVector Q S.1 = 1 := by
  induction h with
  | single hab =>
    obtain ⟨p, hp⟩ := hab
    exact extinctionVector_eq_one_of_mult_ne_zero hQ hR
      ((G.mem_supportMask Q p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1) hp
  | tail _ hbc ih =>
    obtain ⟨p, hp⟩ := hbc
    exact extinctionVector_eq_one_of_mult_ne_zero hQ ih
      ((G.mem_supportMask Q p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1) hp

/-- On the restriction along any family `A` at a start that derives within it, the
extinction-dual rows read there are the dual rows of the law read there (with the finishing
probabilities read there). On the conditioned skeleton (`A` the support of `Q`, the start
finishing with positive probability) these are the conditioned rows
(`keptConditionedRows_supportMask_eq_extinctionDualRows`). -/
theorem restrictProdFun_extinctionDualRows_eq_dualProb {Q : G.ProdFun}
    (A : ∀ R, Finset (G.Production R)) {s : V} (hs : G.IsMaskProductive A s) :
    G.keptProdFun A s hs (G.extinctionDualRows Q) =
      dualProb (G.keptProdFun A s hs Q)
        (fun R : {R : V // R ∈ G.keptReachSet A s hs} => G.extinctionVector Q R.1) := by
  funext R p
  change G.extinctionDualRows Q R.1 p.1 = Q R.1 p.1 *
    (∏ S : {R : V // R ∈ G.keptReachSet A s hs},
        G.extinctionVector Q S.1 ^ G.mult R.1 p.1 S.1) / G.extinctionVector Q R.1
  rw [extinctionDualRows_apply, prod_pow_mult_reachSet R p]

/-- If the start finishes with probability zero, the start reaches nothing along productions of
positive extinction-dual value. Here the law is proper. -/
theorem eq_of_reach_of_extinctionVector_eq_zero {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s R : V} (hs : G.extinctionVector Q s = 0)
    (h : CountFlow.UsedReaches G (fun T q => 0 < G.extinctionDualRows Q T q) s R) : R = s := by
  induction h with
  | refl => rfl
  | step _ p hp _ ih =>
    subst ih
    exact absurd hs (extinctionVector_pos_of_extinctionDualRows_pos hQ hp).ne'

variable [DecidableEq V]

/-- **On a component of the conditioned skeleton the finishing probabilities are all one or all
below one.** Here `Q` is proper and a derivation from `s` finishes with positive probability. -/
theorem extinctionVector_component_dichotomy {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) :
    (∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
        G.extinctionVector Q T.1 = 1) ∨
      ∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
        G.extinctionVector Q T.1 < 1 := by
  by_cases h : ∃ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R, G.extinctionVector Q T.1 = 1
  · obtain ⟨T, hT, hT1⟩ := h
    left
    intro U hU
    by_cases hTU : T = U
    · rw [← hTU]; exact hT1
    · exact extinctionVector_eq_one_of_reach_precondition hQ hs
        (Condensation.reach_of_mem_component_of_ne _ hT hU hTU) hT1
  · push Not at h
    right
    intro T hT
    exact lt_of_le_of_ne (extinctionVector_mem_Icc hQ T.1).2 (h T hT)

/-- **Where finishing is certain the conditioned rows are the rows**: the blocks of the two mean
matrices on a component of the conditioned skeleton where `q ≡ 1` coincide. Here `Q` is proper and
the rule `s` at which the skeleton is conditioned finishes with positive probability. -/
theorem blockOn_meanMatrix_precondition_eq {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
    (h1 : ∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
        G.extinctionVector Q T.1 = 1) :
    ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs))).blockOn
      (Condensation.component (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R :
        Set {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) =
    ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
        (G.keptProdFun (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) Q)).blockOn
      (Condensation.component (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R :
        Set {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) := by
  ext i j
  by_cases hi : i ∈ (Condensation.component (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R :
      Set {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
  · by_cases hj : j ∈ (Condensation.component (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R :
        Set {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
    · rw [blockOn_of_mem hi hj, blockOn_of_mem hi hj, meanMatrix_apply, meanMatrix_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hq1 := h1 i (Finset.mem_coe.1 hi)
      have hp : 0 < Q i.1 p.1 :=
        (G.mem_supportMask Q p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1
      rw [keptConditionedRows_supportMask_eq_extinctionDualRows hQ hs i p]
      change G.extinctionDualRows Q i.1 p.1 * _ = Q i.1 p.1 * _
      rw [extinctionDualRows_apply, prod_eq_one_of_extinctionVector_eq_one hQ hq1 hp, hq1,
        mul_one, div_one]
    · rw [blockOn_of_notMem_right hj, blockOn_of_notMem_right hj]
  · rw [blockOn_of_notMem_left hi, blockOn_of_notMem_left hi]


/-- **A component on which `q < 1` is conditioned to a subcritical one.** On a component of the
conditioned skeleton on which no rule finishes with probability one, the block of the mean matrix of
the conditioned rows has spectral radius below one. Here `Q` is proper and the rule `s` at which the
skeleton is conditioned finishes with positive probability. -/
theorem componentRadius_keptConditionedRows_lt_one {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
    (hlt : ∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
        G.extinctionVector Q T.1 < 1) :
    componentRadius ((G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)))
      (Condensation.component (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R) < 1 := by
  have hne : Nonempty {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)} := ⟨R⟩
  have hrows : G.keptConditionedRows Q (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) =
      G.keptProdFun (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) (G.extinctionDualRows Q) :=
    funext fun R => funext fun p =>
      keptConditionedRows_supportMask_eq_extinctionDualRows hQ hs R p
  rw [← ENNReal.ofReal_lt_one, Matrix.ofReal_componentRadius, hrows,
    restrictProdFun_extinctionDualRows_eq_dualProb]
  refine spectralRadius_blockOn_dualProb_lt_one (H := G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs))
    (P := G.keptProdFun (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) Q)
    (q := fun R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)} => G.extinctionVector Q R.1)
    (fun R p => (G.mem_supportMask Q p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1)
    (fun S => extinctionVector_pos_of_mem_reachSet hQ hs S)
    (fun S => (extinctionVector_mem_Icc hQ S.1).2) (fun T => ?_)
    (extinctionVector_eq_sum_precondition hQ hs)
    (fun x hx0 hxq hsup T => extinctionVector_le_of_supersolution_precondition hQ hs
      x hx0 hxq hsup T) R hlt
  change ∑ p : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production T, Q T.1 p.1 ≤ 1
  rw [show (∑ p : (G.restrictToKept (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production T, Q T.1 p.1) =
      ∑ p ∈ G.keptProductiveMask (G.supportMask Q) T.1, Q T.1 p from
        Finset.sum_attach (G.keptProductiveMask (G.supportMask Q) T.1) (fun p => Q T.1 p),
    ← hQ.2 T.1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun p _ _ => hQ.1 T.1 p

/-- **What conditioning on finishing does to one component.** On every component of the conditioned
skeleton either `q < 1` at every rule, and the block of the conditioned mean matrix has spectral
radius below one, or `q = 1` at every rule, and there the conditioned rows are the rows of `Q` and
the two blocks have the same spectral radius. Here `Q` is proper and the start `s` finishes with
positive probability. -/
theorem componentRadius_keptConditionedRows_dichotomy {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) :
    ((∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
          G.extinctionVector Q T.1 < 1) ∧
        componentRadius ((G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
            (G.keptConditionedRows Q (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)))
          (Condensation.component (G.restrictToKept (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R) < 1) ∨
      (∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
          G.extinctionVector Q T.1 = 1 ∧
            ∀ p, G.keptConditionedRows Q (G.supportMask Q) s
                ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) T p =
              G.keptProdFun (G.supportMask Q) s
                ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) Q T p) ∧
        componentRadius ((G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
            (G.keptConditionedRows Q (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)))
          (Condensation.component (G.restrictToKept (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R) =
        componentRadius ((G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
            (G.keptProdFun (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) Q))
          (Condensation.component (G.restrictToKept (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R) := by
  rcases extinctionVector_component_dichotomy hQ hs R with h1 | hlt
  · refine Or.inr ⟨fun T hT => ⟨h1 T hT, fun p => ?_⟩, ?_⟩
    · have hp : 0 < Q T.1 p.1 :=
        (G.mem_supportMask Q p.1).1 ((G.mem_keptProductiveMask _).1 p.2).1
      rw [keptConditionedRows_supportMask_eq_extinctionDualRows hQ hs T p]
      change G.extinctionDualRows Q T.1 p.1 = Q T.1 p.1
      rw [extinctionDualRows_apply, prod_eq_one_of_extinctionVector_eq_one hQ (h1 T hT) hp,
        h1 T hT, mul_one, div_one]
    · have h := congrArg (fun A => spectralRadius ℂ (A.map Complex.ofReal))
        (blockOn_meanMatrix_precondition_eq hQ hs R h1)
      simp only [← Matrix.ofReal_componentRadius] at h
      exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg).1 h
  · exact Or.inl ⟨hlt, componentRadius_keptConditionedRows_lt_one hQ hs R hlt⟩

/-- **When the conditioned law is subcritical.** Let `Q` be a proper law on a skeleton,
`s` a start that finishes with positive probability, and `Ĝ` the conditioned skeleton at `s` (the
restriction along the support of `Q` at `s`, whose rules and productions are those the start
reaches along productions of positive extinction-dual value). The conditioned law (the conditioned
rows `keptConditionedRows`, which are the extinction-dual rows `Q̂`) is subcritical on `Ĝ` exactly
when every component of `Ĝ` on which finishing is certain (`q ≡ 1`) is subcritical under `Q` read
on `Ĝ`: components with `q < 1` are always conditioned to subcritical ones, and on a component with
`q ≡ 1` the conditioned rows are the rows. -/
theorem isSubcriticalLaw_precondition_extinctionDualRows_iff {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).IsSubcriticalLaw
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) ↔
      ∀ R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)},
        (∀ T ∈ Condensation.component (G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R,
            G.extinctionVector Q T.1 = 1) →
        componentRadius ((G.restrictToKept (G.supportMask Q) s
            ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix
            (G.keptProdFun (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) Q))
          (Condensation.component (G.restrictToKept (G.supportMask Q) s
              ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) R) < 1 := by
  have hne : Nonempty {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)} :=
    ⟨G.keptStart (G.supportMask Q) s ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)⟩
  have hD0 : ∀ (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)})
      (p : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R),
      0 ≤ G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) R p := fun R p => by
    rw [keptConditionedRows_supportMask_eq_extinctionDualRows hQ hs R p]
    exact extinctionDualRows_nonneg hQ R.1 p.1
  constructor
  · intro hsub R h1
    rw [← ENNReal.ofReal_lt_one, Matrix.ofReal_componentRadius]
    rw [← blockOn_meanMatrix_precondition_eq hQ hs R h1]
    exact lt_of_le_of_lt
      (Matrix.spectralRadius_blockOn_le ((G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).meanMatrix_nonneg hD0) _)
      hsub
  · intro h
    refine spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component _ hD0 fun R => ?_
    rcases extinctionVector_component_dichotomy hQ hs R with h1 | hlt
    · rw [blockOn_meanMatrix_precondition_eq hQ hs R h1,
        ← Matrix.ofReal_componentRadius]
      exact ENNReal.ofReal_lt_one.2 (h R h1)
    · rw [← Matrix.ofReal_componentRadius]
      exact ENNReal.ofReal_lt_one.2 (componentRadius_keptConditionedRows_lt_one hQ hs R hlt)

end Conditioned

end Skeleton

end PricedGrammars
