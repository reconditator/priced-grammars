/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockOnReachConvex
public import PricedGrammars.Classical.NonnegMatrix.OwnRate
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues

/-!
# The own order of a rule

The own height of a rule is its critical height at its own rate, and the own order is the pair of
own rate and own height, compared by the rate first. This module proves that the own order falls or
stays along references. The mechanism is that a closed set of rules keeps critical heights, and
that a block of positive radius on a reach-convex set holds a class of that radius.

## Main definitions

* `PricedGrammars.DepthTail.ownHeight` — the own height of a rule.
* `PricedGrammars.DepthTail.ownOrder` — the own rate and own height, in lexicographic order.

## Main results

* `exists_isCriticalClass_blockOn` — a block of positive radius on a reach-convex set holds a class
  of that radius.
* `one_le_ruleHeight_iff_ownRate` — for a rule of own rate at most `ρ`, with `ρ > 0`, the critical
  height at the rate `ρ` is positive exactly when the own rate is `ρ`.
* `ownOrder_le_of_reachable` — the own order of a reached rule is at most that of the rule reaching
  it.
* `realRadius_blockOn_le_of_ownRate_le` — the block on a closed set of rules of own rate at most `ρ`
  has radius at most `ρ`.
* `ruleHeight_blockOn_of_closed` — cutting the matrix down to a closed set keeps the critical height
  of its rules.

## Modeling decisions

* The critical height at the rate `ρ` is `ruleHeight` of the matrix divided by `ρ`.
* At own rate zero the matrix is multiplied by `0⁻¹ = 0`.

## Scope

* The matrix is nonnegative.

## Tags

nonnegative matrix, spectral radius, critical height, reachability
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- **The own height of a rule**: its critical height at its own rate, the critical height for
`(ownRate M R)⁻¹ • M`. It is `0` at a rule of own rate zero. -/
noncomputable def ownHeight (M : Matrix V V ℝ) (R : V) : ℕ := ruleHeight ((ownRate M R)⁻¹ • M) R

/-- The own rate and the own height of a rule, compared by the rate first. -/
noncomputable def ownOrder (M : Matrix V V ℝ) (R : V) : ℝ ×ₗ ℕ := toLex (ownRate M R, ownHeight M R)

/-- **A block of positive radius on a reach-convex set holds a class of that radius.** Here the
matrix is nonnegative. -/
theorem exists_isCriticalClass_blockOn (hM : ∀ i j, 0 ≤ M i j) {U : Set V} (hU : IsReachConvex M U)
    (h : 0 < (M.blockOn U).realRadius) :
    ∃ C, IsCriticalClass ((M.blockOn U).realRadius⁻¹ • M) C ∧ C ⊆ U := by
  have hB := Matrix.blockOn_nonneg hM U
  obtain ⟨C, hC, hrad⟩ := Matrix.exists_isClass_componentRadius_eq_realRadius hB h
  rw [Matrix.componentRadius_eq] at hrad
  have hcrit := (isCriticalClass_inv_smul_iff hB h _).2 ⟨hC, hrad⟩
  rw [← blockOn_smul] at hcrit
  have hU' : IsReachConvex ((M.blockOn U).realRadius⁻¹ • M) U := fun T hT X hX Y h1 h2 =>
    hU T hT X hX Y ((reachable_smul_iff (inv_pos.2 h)).1 h1)
      ((reachable_smul_iff (inv_pos.2 h)).1 h2)
  exact ⟨C, (isCriticalClass_blockOn_iff (inv_smul_apply_nonneg hM h) hU').1 hcrit⟩

/-- A rule of positive own rate has positive own height. Here the matrix is nonnegative. -/
theorem one_le_ownHeight (hM : ∀ i j, 0 ≤ M i j) {R : V} (h : 0 < ownRate M R) :
    1 ≤ ownHeight M R := by
  have hU := isReachConvex_of_closed hM (U := (M.reachFinset R : Set V))
    fun T hT S hS => reachFinset_closed hM R T hT S hS
  unfold ownHeight
  unfold ownRate at h ⊢
  rw [reachedMatrix_eq_blockOn hM] at h ⊢
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_blockOn hM hU h
  obtain ⟨c, hc⟩ := hC.1.nonempty
  refine (one_le_ruleHeight_iff (inv_smul_apply_nonneg hM h)).2 ⟨C, hC, c, hc, ?_⟩
  rcases Matrix.mem_reachFinset.1 (Finset.mem_coe.1 (hsub hc)) with e | e
  · have h1 := hC.1.connected c hc c hc
    nth_rewrite 1 [← e] at h1
    exact h1
  · exact (reachable_smul_iff (inv_pos.2 h)).2 e

/-- A rule of positive critical height at the rate `ρ` has own rate at least `ρ`. Here the matrix is
nonnegative and `ρ > 0`. -/
theorem le_ownRate_of_one_le_ruleHeight (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ) {R : V}
    (h : 1 ≤ ruleHeight (ρ⁻¹ • M) R) : ρ ≤ ownRate M R := by
  obtain ⟨C, hC, c, hc, hRc⟩ := (one_le_ruleHeight_iff (inv_smul_apply_nonneg hM hρ)).1 h
  obtain ⟨hCl, hrad⟩ := (isCriticalClass_inv_smul_iff hM hρ C).1 hC
  rw [← hrad]
  exact realRadius_blockOn_le_ownRate hM hCl hc (Or.inr ((reachable_smul_iff (inv_pos.2 hρ)).1 hRc))

/-- **At the rate `ρ`, a rule whose own rate is at most `ρ` has positive critical height exactly
when its own rate is `ρ`.** Here the matrix is nonnegative and `ρ > 0`. -/
theorem one_le_ruleHeight_iff_ownRate (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ) {R : V}
    (h : ownRate M R ≤ ρ) : 1 ≤ ruleHeight (ρ⁻¹ • M) R ↔ ownRate M R = ρ := by
  refine ⟨fun h1 => le_antisymm h (le_ownRate_of_one_le_ruleHeight hM hρ h1), fun e => ?_⟩
  have h1 := one_le_ownHeight hM (R := R) (by rw [e]; exact hρ)
  unfold ownHeight at h1
  rwa [e] at h1

/-- **The own order is nonincreasing along references.** Here the matrix is nonnegative. -/
theorem ownOrder_le_of_reachable (hM : ∀ i j, 0 ≤ M i j) {R S : V} (h : M.Reachable R S) :
    ownOrder M S ≤ ownOrder M R := by
  refine Prod.Lex.toLex_le_toLex.2 ?_
  rcases (ownRate_le_of_reachable hM h).lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    change ruleHeight ((ownRate M S)⁻¹ • M) S ≤ ruleHeight ((ownRate M R)⁻¹ • M) R
    rcases (ownRate_nonneg M R).lt_or_eq with h0 | h0
    · rw [heq]
      exact ruleHeight_le_of_reachable (inv_smul_apply_nonneg hM h0)
        ((reachable_smul_iff (inv_pos.2 h0)).2 h)
    · rw [heq, ← h0, _root_.inv_zero, zero_smul]
      refine (Nat.eq_zero_of_not_pos fun h1 => ?_).trans_le (Nat.zero_le _)
      obtain ⟨C, hC, c, hc, k, hk, hp⟩ := (one_le_ruleHeight_iff (M := (0 : Matrix V V ℝ))
        (fun _ _ => le_rfl)).1 h1
      rw [zero_pow hk.ne'] at hp
      exact lt_irrefl _ hp

/-- **The block on a closed set of rules of own rate at most `ρ` has radius at most `ρ`.** Here the
matrix is nonnegative and `ρ ≥ 0`. -/
theorem realRadius_blockOn_le_of_ownRate_le (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {U : Set V} (hU : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (h : ∀ R ∈ U, ownRate M R ≤ ρ) :
    (M.blockOn U).realRadius ≤ ρ := by
  by_contra hlt
  have hpos := hρ.trans_lt (not_le.1 hlt)
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_blockOn hM (isReachConvex_of_closed hM hU) hpos
  obtain ⟨hCl, hrad⟩ := (isCriticalClass_inv_smul_iff hM hpos C).1 hC
  obtain ⟨c, hc⟩ := hCl.nonempty
  refine hlt ?_
  rw [← hrad]
  exact (realRadius_blockOn_le_ownRate hM hCl hc (Or.inl rfl)).trans (h c (hsub hc))

/-- **The critical height of a rule is unchanged when the matrix is cut down to a closed set that
holds the rule.** Here the matrix is nonnegative. -/
theorem ruleHeight_blockOn_of_closed (hM : ∀ i j, 0 ≤ M i j) {U : Set V}
    (hU : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) {R : V} (hR : R ∈ U) :
    ruleHeight (M.blockOn U) R = ruleHeight M R := by
  have hB := Matrix.blockOn_nonneg hM U
  have hC := isReachConvex_of_closed hM hU
  refine eq_of_forall_le_iff fun k => ?_
  induction k generalizing R with
  | zero => exact iff_of_true (Nat.zero_le _) (Nat.zero_le _)
  | succ k ih =>
    rw [add_one_le_ruleHeight_iff hB, add_one_le_ruleHeight_iff hM]
    constructor
    · rintro ⟨C, hCc, c, hc, hRc, hk⟩
      obtain ⟨hCM, hsub⟩ := (isCriticalClass_blockOn_iff hM hC).1 hCc
      refine ⟨C, hCM, c, hc, ((IsReachConvex.reachable_blockOn_iff hM hC).1 hRc).2.2,
        hk.imp_right ?_⟩
      rintro ⟨S, hS, hcS, hkS⟩
      obtain ⟨-, hSU, hcS'⟩ := (IsReachConvex.reachable_blockOn_iff hM hC).1 hcS
      exact ⟨S, hS, hcS', (ih hSU).1 hkS⟩
    · rintro ⟨C, hCc, c, hc, hRc, hk⟩
      have hcU := mem_of_reachable_of_closed hM hU hR hRc
      have hsub : C ⊆ U := fun d hd =>
        mem_of_reachable_of_closed hM hU hcU (hCc.1.connected c hc d hd)
      refine ⟨C, (isCriticalClass_blockOn_iff hM hC).2 ⟨hCc, hsub⟩, c, hc,
        (IsReachConvex.reachable_blockOn_iff hM hC).2 ⟨hR, hcU, hRc⟩, hk.imp_right ?_⟩
      rintro ⟨S, hS, hcS, hkS⟩
      have hSU := mem_of_reachable_of_closed hM hU hcU hcS
      exact ⟨S, hS, (IsReachConvex.reachable_blockOn_iff hM hC).2 ⟨hcU, hSU, hcS⟩, (ih hSU).2 hkS⟩

end PricedGrammars.DepthTail
