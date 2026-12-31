/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
public import PricedGrammars.DerivationLaw.Growth.OwnOrder
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple

/-!
# The leading classes of a rule and their cyclic classes

`M` is a nonnegative matrix on finitely many rules and `R` a rule of own rate `r_R`: the radius of
the block of `M` on `R` and the rules it reaches. The leading classes of `R` are the classes there
whose block has radius `r_R`; the own height `d` of `R` is the greatest number of them on a chain
going down from `R`, each reaching the next. A leading class splits into classes of `M ^ H`, its
cyclic classes. This module names them and reads them in the matrix itself.

## Main definitions

* `IsLeadingClass` — a leading class of a rule.
* `IsLeadingPeriodMultiple` — `H` is a common multiple of the periods of the leading
  classes; `IsClassPeriodMultiple` — of the periods of all classes, of every radius.
* `IsLeadingCyclicClass` — a class of `M ^ H` inside a leading class that starts a chain
  of `d`; `leadingCyclicClasses` is the finite set of them.

## Main results

* `isLeadingClass_iff` — at a positive own rate the leading classes are the critical classes of the
  block on the rules reached, divided by the own rate.
* `isLeadingPeriodMultiple_iff` — the same for the periods.
* `exists_isLeadingPeriodMultiple` — one common multiple serves every rule.
* `exists_isClassPeriodMultiple` — a common multiple of the periods of all classes exists;
  `IsClassPeriodMultiple.isPeriodMultiple_inv_smul` — at every rate `ρ > 0` it serves the classes of
  radius `ρ`.
* `isLeadingPeriodMultiple_one_iff` — at a positive own rate `H = 1` serves exactly when every
  leading class is aperiodic.
* `isLeadingCyclicClass_iff` — at a positive own rate and `H ≥ 1` the cyclic classes are the
  critical classes of the power `H` whose critical height is the own height of the rule.

## Modeling decisions

* A class is a set of rules that reach each other, its rules included, by walks of positive length;
  a rule on no closed walk is in no class.
* The number `d` is `ownHeight`: the critical height of the rule in `r_R⁻¹ M`. Every critical
  class that the rule reaches at that rate is a leading class.

## Scope

* Finitely many rules, nonnegative matrices.

## Tags

nonnegative matrix, spectral radius, strongly connected class, period
-/

@[expose] public section

open Matrix

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {R : V} {H : ℕ}

/-! ### Definitions -/

/-- **A leading class of the rule `R`**: a class of `M` that holds `R` or a rule that `R` reaches,
and whose block has the own rate of `R` as its radius. -/
structure IsLeadingClass (M : Matrix V V ℝ) (R : V) (C : Set V) : Prop where
  /-- It is a class of rules that reach each other. -/
  isClass : M.IsClass C
  /-- Its block has the radius `r_R`, the own rate of `R`. -/
  realRadius_eq : (M.blockOn C).realRadius = ownRate M R
  /-- It holds `R` or a rule that `R` reaches. -/
  reached : ∃ c ∈ C, c = R ∨ M.Reachable R c

/-- **A common multiple of the periods of the leading classes of `R`.** -/
def IsLeadingPeriodMultiple (M : Matrix V V ℝ) (R : V) (H : ℕ) : Prop :=
  ∀ C : Set V, IsLeadingClass M R C → ∀ [Fintype C] (c₀ : C) (h : ℕ),
    (M.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h → h ∣ H

/-- **A common multiple of the periods of the classes of `M`**, of every radius. -/
def IsClassPeriodMultiple (M : Matrix V V ℝ) (H : ℕ) : Prop :=
  ∀ C : Set V, M.IsClass C → ∀ [Fintype C] (c₀ : C) (h : ℕ),
    (M.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h → h ∣ H

/-- **A cyclic class of a leading class that starts a chain of `d` leading classes**, `d` the own
height of `R`: a class of `M ^ H` inside a leading class whose rules have critical height `d` at the
own rate of `R`. -/
def IsLeadingCyclicClass (M : Matrix V V ℝ) (H : ℕ) (R : V) (C : Set V) : Prop :=
  (M ^ H).IsClass C ∧ ∃ D, IsLeadingClass M R D ∧ C ⊆ D ∧
    ∀ c ∈ D, ruleHeight ((ownRate M R)⁻¹ • M) c = ownHeight M R

open scoped Classical in
/-- The finite set of the cyclic classes `IsLeadingCyclicClass`. -/
noncomputable def leadingCyclicClasses (M : Matrix V V ℝ) (H : ℕ) (R : V) : Finset (Set V) :=
  Finset.univ.filter (IsLeadingCyclicClass M H R)

/-- Membership in the finite set of the cyclic classes. -/
theorem mem_leadingCyclicClasses {C : Set V} :
    C ∈ leadingCyclicClasses M H R ↔ IsLeadingCyclicClass M H R C := by
  classical
  simp [leadingCyclicClasses]

/-- A leading class lies among the rules reached. Here `M` is nonnegative. -/
theorem IsLeadingClass.subset (hM : ∀ i j, 0 ≤ M i j) {C : Set V} (h : IsLeadingClass M R C) :
    C ⊆ (M.reachFinset R : Set V) := fun d hd => by
  obtain ⟨c, hc, hRc⟩ := h.reached
  have hcd := h.isClass.connected c hc d hd
  exact Finset.mem_coe.2 (Matrix.mem_reachFinset.2 (Or.inr
    (hRc.elim (fun e => e ▸ hcd) fun e => e.trans hM hcd)))

/-- **The leading classes as critical classes**: at a positive own rate `r_R` they are the critical
classes of the matrix `r_R⁻¹ M` cut down to `R` and the rules it reaches. Here `M` is nonnegative.
-/
theorem isLeadingClass_iff (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) {C : Set V} :
    IsLeadingClass M R C ↔ IsCriticalClass ((ownRate M R)⁻¹ • reachedMatrix M R) C := by
  rw [smul_reachedMatrix hM, isCriticalClass_blockOn_iff (inv_smul_apply_nonneg hM hr)
    (isReachConvex_of_closed (inv_smul_apply_nonneg hM hr) (smul_reachFinset_closed hM _ R)),
    isCriticalClass_inv_smul_iff hM hr]
  refine ⟨fun h => ⟨⟨h.isClass, h.realRadius_eq⟩, h.subset hM⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, ?_⟩⟩
  obtain ⟨c, hc⟩ := h1.nonempty
  exact ⟨c, hc, (Matrix.mem_reachFinset.1 (Finset.mem_coe.1 (h3 hc))).imp_left Eq.symm⟩

/-- A leading class of `R` is a critical class of `r_R⁻¹ M`. Here `M` is nonnegative and the own
rate `r_R` of `R` is positive. -/
theorem IsLeadingClass.isCriticalClass (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) {C : Set V}
    (h : IsLeadingClass M R C) : IsCriticalClass ((ownRate M R)⁻¹ • M) C :=
  (isCriticalClass_inv_smul_iff hM hr C).2 ⟨h.isClass, h.realRadius_eq⟩

/-- The critical heights at the own rate of `R` may be read on the rules reached. Here `M` is
nonnegative. -/
theorem ruleHeight_smul_reachedMatrix (hM : ∀ i j, 0 ≤ M i j) {S : V}
    (hS : S ∈ M.reachFinset R) :
    ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) S = ruleHeight ((ownRate M R)⁻¹ • M) S := by
  rw [smul_reachedMatrix hM]
  exact ruleHeight_blockOn_of_closed (fun i j => mul_nonneg
    (inv_nonneg.2 (ownRate_nonneg M R)) (hM i j)) (smul_reachFinset_closed hM _ R)
    (Finset.mem_coe.2 hS)

/-- Walks that meet critical classes may be read on the rules reached. Here `M` is nonnegative, the
own rate of `R` is positive, the walk starts among the rules reached, and the critical classes are
those at that rate. -/
theorem hasClassWalk_smul_reachedMatrix_iff (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) {S : V}
    (hS : S ∈ M.reachFinset R) (k n : ℕ) (T : V) :
    HasClassWalk ((ownRate M R)⁻¹ • reachedMatrix M R) k n S T ↔
      HasClassWalk ((ownRate M R)⁻¹ • M) k n S T := by
  have hA := inv_smul_apply_nonneg hM hr
  have hB : ∀ i j, 0 ≤ ((ownRate M R)⁻¹ • reachedMatrix M R) i j :=
    inv_smul_apply_nonneg (rowsOn_nonneg hM _) hr
  have hcv := isReachConvex_of_closed hA (smul_reachFinset_closed hM (ownRate M R)⁻¹ R)
  have key : T ∈ M.reachFinset R → (HasClassWalk ((ownRate M R)⁻¹ • reachedMatrix M R) k n S T ↔
      HasClassWalk ((ownRate M R)⁻¹ • M) k n S T) := fun hT => by
    rw [smul_reachedMatrix hM]
    exact hasClassWalk_blockOn_iff hA hcv (Finset.mem_coe.2 hS) (Finset.mem_coe.2 hT)
  constructor
  · intro h
    exact (key (mem_reachFinset_of_pow_pos hM hS
      ((smul_reachedMatrix_pow_pos_iff hM hr hS n T).1 (h.pow_pos hB)))).1 h
  · intro h
    have h1 := h.pow_pos hA
    rw [inv_smul_pow_apply, div_pos_iff_of_pos_right (pow_pos hr n)] at h1
    exact (key (mem_reachFinset_of_pow_pos hM hS h1)).2 h

/-! ### Periods -/

/-- **The common multiples of the periods of the leading classes**, read in the matrix on the rules
reached. Here `M` is nonnegative, the own rate of `R` is positive and `H ≥ 1`. -/
theorem isLeadingPeriodMultiple_iff (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) (hH : 0 < H) :
    IsLeadingPeriodMultiple M R H ↔
      IsPeriodMultiple ((ownRate M R)⁻¹ • reachedMatrix M R) H := by
  have hB : ∀ i j, 0 ≤ reachedMatrix M R i j := rowsOn_nonneg hM _
  rw [isPeriodMultiple_inv_smul_iff hB hr hH]
  have hsub : ∀ C : Set V, IsLeadingClass M R C →
      (reachedMatrix M R).submatrix (Subtype.val : C → V) (Subtype.val : C → V) =
        M.submatrix (Subtype.val : C → V) (Subtype.val : C → V) := fun C hC => by
    ext a b
    exact rowsOn_apply_of_mem (Finset.mem_coe.1 (hC.subset hM a.2)) b.1
  have hiff : ∀ C : Set V, IsLeadingClass M R C ↔ (reachedMatrix M R).IsClass C ∧
      ((reachedMatrix M R).blockOn C).realRadius = ownRate M R := fun C => by
    rw [isLeadingClass_iff hM hr, isCriticalClass_inv_smul_iff hB hr]
  constructor
  · intro h C hC hrad _ c₀ p hp
    have hL := (hiff C).2 ⟨hC, hrad⟩
    exact h C hL c₀ p (by rwa [hsub C hL] at hp)
  · intro h C hL _ c₀ p hp
    exact h C ((hiff C).1 hL).1 ((hiff C).1 hL).2 c₀ p (by rwa [hsub C hL])

/-- **A common multiple of the periods of all classes exists**, the classes being finitely many.
Here `M` is nonnegative. -/
theorem exists_isClassPeriodMultiple (hM : ∀ i j, 0 ≤ M i j) :
    ∃ H : ℕ, 0 < H ∧ IsClassPeriodMultiple M H := by
  obtain ⟨H, hH, h⟩ := exists_pos_forall_pow_apply_self_pos hM
  refine ⟨H, hH, fun C hC _ c₀ p hp => hp.dvd_of_apply_pos H ?_⟩
  rw [IsClass.pow_submatrix_pos_iff hM hC]
  exact h c₀ (hC.connected c₀ c₀.2 c₀ c₀.2)

/-- **A common multiple of the periods of all classes serves every rate**: at every `ρ > 0` it is a
common multiple of the periods of the critical classes of `ρ⁻¹ M`. Here `M` is nonnegative and
`H ≥ 1`. -/
theorem IsClassPeriodMultiple.isPeriodMultiple_inv_smul (hM : ∀ i j, 0 ≤ M i j) (hH : 0 < H)
    (h : IsClassPeriodMultiple M H) {ρ : ℝ} (hρ : 0 < ρ) : IsPeriodMultiple (ρ⁻¹ • M) H :=
  (isPeriodMultiple_inv_smul_iff hM hρ hH).2 fun C hC _ => h C hC

/-- **One common multiple of the periods serves every rule.** Here `M` is nonnegative. -/
theorem exists_isLeadingPeriodMultiple (hM : ∀ i j, 0 ≤ M i j) :
    ∃ H : ℕ, 0 < H ∧ ∀ R, IsLeadingPeriodMultiple M R H := by
  obtain ⟨H, hH, h⟩ := exists_isClassPeriodMultiple hM
  exact ⟨H, hH, fun _ C hC => h C hC.isClass⟩

/-- **`H = 1` serves exactly when every leading class is aperiodic**: some power of `M` is positive
on every pair of its rules. Here `M` is nonnegative and the own rate of `R` is positive. -/
theorem isLeadingPeriodMultiple_one_iff (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) :
    IsLeadingPeriodMultiple M R 1 ↔ ∀ C, IsLeadingClass M R C →
      ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (M ^ k) a b := by
  have hB : ∀ i j, 0 ≤ reachedMatrix M R i j := rowsOn_nonneg hM _
  rw [isLeadingPeriodMultiple_iff hM hr one_pos,
    isPeriodMultiple_one_iff (inv_smul_apply_nonneg hB hr)
    (spectralRadius_inv_smul_le_one hB hr le_rfl)]
  refine forall_congr' fun C => ?_
  rw [← isLeadingClass_iff hM hr]
  refine forall_congr' fun hC => exists_congr fun k => and_congr_right fun _ =>
    forall₂_congr fun a ha => forall₂_congr fun b _ => ?_
  exact smul_reachedMatrix_pow_pos_iff hM hr (Finset.mem_coe.1 (hC.subset hM ha)) k b

/-! ### Cyclic classes -/

/-- The classes of a power, inside the rules reached, may be read on the rules reached. Here `M` is
nonnegative, and the matrix cut down is divided by any `ρ > 0`. -/
theorem isClass_smul_reachedMatrix_pow_iff (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ) (H : ℕ)
    {C : Set V} (hC : C ⊆ (M.reachFinset R : Set V)) :
    ((ρ⁻¹ • reachedMatrix M R) ^ H).IsClass C ↔ (M ^ H).IsClass C := by
  have hreach : ∀ S ∈ (M.reachFinset R : Set V), ∀ T,
      ((ρ⁻¹ • reachedMatrix M R) ^ H).Reachable S T ↔ (M ^ H).Reachable S T := fun S hS T => by
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [← pow_mul, ← pow_mul]
    exact smul_reachedMatrix_pow_pos_iff hM hρ (Finset.mem_coe.1 hS) _ T
  have hmem : ∀ c ∈ C, ∀ v, (M ^ H).Reachable c v → v ∈ (M.reachFinset R : Set V) :=
    fun c hc v ⟨k, _, hk⟩ => by
      rw [← pow_mul] at hk
      exact Finset.mem_coe.2 (mem_reachFinset_of_pow_pos hM (Finset.mem_coe.1 (hC hc)) hk)
  constructor
  · intro h
    refine ⟨h.nonempty, fun a ha b hb => (hreach a (hC ha) b).1 (h.connected a ha b hb), ?_⟩
    rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
    exact h.maximal v ⟨c, hc, (hreach v (hmem c' hc' v hcv) c).2 hvc⟩
      ⟨c', hc', (hreach c' (hC hc') v).2 hcv⟩
  · intro h
    refine ⟨h.nonempty, fun a ha b hb => (hreach a (hC ha) b).2 (h.connected a ha b hb), ?_⟩
    rintro v ⟨c, hc, hvc⟩ ⟨c', hc', hcv⟩
    have hcv' := (hreach c' (hC hc') v).1 hcv
    exact h.maximal v ⟨c, hc, (hreach v (hmem c' hc' v hcv') c).1 hvc⟩ ⟨c', hc', hcv'⟩

/-- The rules of a leading class have one critical height. Here `M` is nonnegative, the own rate of
`R` is positive, and the height is the one at that rate. -/
theorem IsLeadingClass.ruleHeight_eq (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) {C : Set V}
    (h : IsLeadingClass M R C) {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    ruleHeight ((ownRate M R)⁻¹ • M) a = ruleHeight ((ownRate M R)⁻¹ • M) b := by
  have hA := inv_smul_apply_nonneg hM hr
  have hC := h.isCriticalClass hM hr
  exact le_antisymm (ruleHeight_le_of_reachable hA (hC.1.connected b hb a ha))
    (ruleHeight_le_of_reachable hA (hC.1.connected a ha b hb))

/-- A cyclic class lies among the rules reached. Here `M` is nonnegative. -/
theorem IsLeadingCyclicClass.subset (hM : ∀ i j, 0 ≤ M i j) {C : Set V}
    (h : IsLeadingCyclicClass M H R C) : C ⊆ (M.reachFinset R : Set V) := by
  obtain ⟨-, D, hD, hsub, -⟩ := h
  exact hsub.trans (hD.subset hM)

/-- **The cyclic classes as critical classes of a power**: at a positive own rate `r_R` they are the
critical classes of `(r_R⁻¹ M) ^ H`, `M` cut down to the rules reached, whose rules have the own
height of `R` as their critical height. Here `M` is nonnegative and `H ≥ 1`. -/
theorem isLeadingCyclicClass_iff (hM : ∀ i j, 0 ≤ M i j) (hr : 0 < ownRate M R) (hH : 0 < H)
    {C : Set V} : IsLeadingCyclicClass M H R C ↔
      IsCriticalClass (((ownRate M R)⁻¹ • reachedMatrix M R) ^ H) C ∧
        ∀ c ∈ C, ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) c = ownHeight M R := by
  have hB : ∀ i j, 0 ≤ reachedMatrix M R i j := rowsOn_nonneg hM _
  have hA := inv_smul_apply_nonneg hB hr
  have hrad := spectralRadius_inv_smul_le_one hB hr le_rfl
  constructor
  · rintro ⟨hC, D, hD, hsub, hh⟩
    have hCl := (isClass_smul_reachedMatrix_pow_iff hM hr H (hsub.trans (hD.subset hM))).2 hC
    obtain ⟨x, hx⟩ := hC.nonempty
    obtain ⟨C', hC', hxC', -⟩ :=
      exists_isCriticalClass_pow hA hrad hH ((isLeadingClass_iff hM hr).1 hD) (hsub hx)
    refine ⟨IsClass.eq_of_mem hCl hC'.1 hx hxC' ▸ hC', fun c hc => ?_⟩
    rw [ruleHeight_smul_reachedMatrix hM (Finset.mem_coe.1 (hD.subset hM (hsub hc)))]
    exact hh c (hsub hc)
  · rintro ⟨hC, hh⟩
    obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
    have hD' := (isLeadingClass_iff hM hr).2 hD
    refine ⟨(isClass_smul_reachedMatrix_pow_iff hM hr H (hsub.trans (hD'.subset hM))).1 hC.1,
      D, hD', hsub, fun c hc => ?_⟩
    obtain ⟨x, hx⟩ := hC.1.nonempty
    rw [hD'.ruleHeight_eq hM hr hc (hsub hx), ← hh x hx,
      ruleHeight_smul_reachedMatrix hM (Finset.mem_coe.1 (hD'.subset hM (hsub hx)))]

/-- At `H = 1` the cyclic classes are the leading classes that start a chain of `d`, `d` the own
height of `R`. -/
theorem isLeadingCyclicClass_one_iff {C : Set V} : IsLeadingCyclicClass M 1 R C ↔
    IsLeadingClass M R C ∧ ∀ c ∈ C, ruleHeight ((ownRate M R)⁻¹ • M) c = ownHeight M R := by
  constructor
  · rintro ⟨hC, D, hD, hsub, hh⟩
    rw [pow_one] at hC
    obtain ⟨x, hx⟩ := hC.nonempty
    rw [IsClass.eq_of_mem hC hD.isClass hx (hsub hx)]
    exact ⟨hD, hh⟩
  · rintro ⟨hC, hh⟩
    exact ⟨by rw [pow_one]; exact hC.isClass, C, hC, subset_rfl, hh⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The critical height of `R` at its own rate, read on the matrix cut down to `R` and the rules it
reaches, is the own height of `R`. Here `M` is nonnegative. -/
theorem ruleHeight_smul_reachedMatrix_self {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    ruleHeight ((ownRate M R)⁻¹ • reachedMatrix M R) R = ownHeight M R :=
  ruleHeight_smul_reachedMatrix hM (Matrix.self_mem_reachFinset M R)

end

end PricedGrammars.DepthTail
