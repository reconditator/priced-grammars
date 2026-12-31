/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.ClassHeight
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyClasses
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyCritical

/-!
# Heights in the residue copy

Let `𝔉` be a polynomial system that finishes, `D ≥ 1` a common multiple of the size periods of its
critical classes and `K` its residue copy at the modulus `D`. A size `n` of the rule `R` passes
through a set `C` of rules when `n` is the size of a context from `R` to a rule of `C` plus a size
of that rule. The height of a critical class is the greatest number of critical classes on a chain
going down from it, itself included. The critical height of `R` at the residue `j` is the greatest
height of a critical class through which a size `n ≡ j (mod D)` of `R` passes, `0` if there is none.
It is the height of the pair `(R, j)` in `K`.

## Main definitions

* `MonotonePolySystem.PassesThrough` — a size of `R` passes through `C`.
* `MonotonePolySystem.criticalHeightAt` — the critical height of `R` at the residue `j`.

## Main results

All for a system that finishes (`leastSolution = 1`) and a common multiple `D ≥ 1` of the size
periods.

* `MonotonePolySystem.classHeight_residueLift` — the lift of a set of rules has the height of the
  set.
* `MonotonePolySystem.ruleHeight_residueCopy_eq_criticalHeightAt` — the height of a pair of the
  residue copy.
* `MonotonePolySystem.exists_ruleHeight_residueCopy_eq` — the pair of some residue that occurs at
  `R` has the height of `R`, and none is higher (`MonotonePolySystem.ruleHeight_residueCopy_le`).

## Modeling decisions

* Passing through is stated by context sizes, without derivations.
* `criticalHeightAt` is over all critical classes of the mean matrix; in a system that finishes each
  of them finishes surely.
* The equality of heights is stated at every pair: where the residue does not occur both sides are
  `0`.

## Scope

* The reading on the derivations of a grammar is not given here.

## Tags

critical class, height, residue class, context
-/

@[expose] public section

open Matrix PricedGrammars PricedGrammars.DepthTail

noncomputable section

namespace MonotonePolySystem

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V)

/-- The size `n` of `R` **passes through** `C`: it is the size of a context from `R` to a rule `T`
of `C` plus a size of `T`. -/
def PassesThrough (C : Set V) (R : V) (n : ℕ) : Prop :=
  ∃ T ∈ C, ∃ t, F.IsContextSize R T t ∧ ∃ n' ∈ F.sizes T, n = t + n'

variable {F} in
/-- A number that passes through some set is a size. -/
theorem PassesThrough.mem_sizes {C : Set V} {R : V} {n : ℕ} (h : F.PassesThrough C R n) :
    n ∈ F.sizes R := by
  obtain ⟨T, -, t, ht, n', hn', rfl⟩ := h
  exact ht.add_mem_sizes hn'

variable [DecidableEq V]

open scoped Classical in
/-- The **critical height of `R` at the residue `j`**: the greatest height of a critical class
through which a size `n ≡ j (mod D)` of `R` passes, `0` if there is none. -/
def criticalHeightAt (D : ℕ) (R : V) (j : ZMod D) : ℕ :=
  (Finset.univ.filter fun C => IsCriticalClass F.meanMatrix C ∧
    ∃ n : ℕ, (n : ZMod D) = j ∧ F.PassesThrough C R n).sup (classHeight F.meanMatrix)

variable {F}

/-- A rule one of whose sizes passes through `C` lies in `C` or reaches it. -/
theorem PassesThrough.reachesClass {C : Set V} {R : V} {n : ℕ} (h : F.PassesThrough C R n) :
    ReachesClass F.meanMatrix R C := by
  obtain ⟨T, hT, t, ht, -⟩ := h
  rcases isContextSize_iff.1 ht with ⟨rfl, -⟩ | ht
  · exact Or.inl hT
  · exact Or.inr ⟨T, hT, ht.reachable⟩

/-- In a probabilistic system, where the residue `j` does not occur at `R` no size `≡ j (mod D)`
passes through a class, and the critical height of `R` at `j` is `0`. -/
theorem criticalHeightAt_eq_zero_of_residueMass_eq_zero (hF : F.IsProbabilistic) {D : ℕ} {R : V}
    {j : ZMod D}
    (h : F.residueMass D R j = 0) : F.criticalHeightAt D R j = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
  obtain ⟨-, -, n, hn, hp⟩ := Finset.mem_filter.1 hC
  exact absurd ((residueMass_pos_iff hF).2 ⟨n, hp.mem_sizes, hn⟩) (by simp [h])

/-- In a system that finishes a rule lies in `C` or reaches it exactly when one of its sizes passes
through `C`. -/
theorem reachesClass_iff_exists_passesThrough (hF : F.leastSolution = 1) {C : Set V} {R : V} :
    ReachesClass F.meanMatrix R C ↔ ∃ n, F.PassesThrough C R n := by
  refine ⟨?_, fun ⟨_, h⟩ => h.reachesClass⟩
  rintro (hR | ⟨T, hT, hRT⟩)
  · obtain ⟨n, hn⟩ := sizes_nonempty hF R
    exact ⟨0 + n, R, hR, 0, .refl R, n, hn, rfl⟩
  · obtain ⟨t, ht⟩ := (reachable_iff_exists_isStrictContextSize hF).1 hRT
    obtain ⟨n, hn⟩ := sizes_nonempty hF T
    exact ⟨t + n, T, hT, t, ht.isContextSize, n, hn, rfl⟩

variable {D : ℕ} [NeZero D]

/-- A pair of the residue copy whose residue does not occur has height zero. -/
theorem ruleHeight_residueCopy_of_residueMass_eq_zero {x : V × ZMod D}
    (h : F.residueMass D x.1 x.2 = 0) :
    ruleHeight (F.residueCopy D).meanMatrix x = 0 := by
  refine ruleHeight_eq_zero_of_forall_not_reachesClass fun C hC hx => ?_
  rcases hx with hx | ⟨c, -, hxc⟩
  · exact (residueMass_pos_of_mem_isClass D hC.1 hx).ne' h
  · exact (residueMass_pos_of_reachable D hxc).1.ne' h

variable (hF : F.leastSolution = 1) (hD : F.IsSizePeriodMultiple D)
include hF hD

omit hD in
/-- In a system that finishes the lift of one set of rules to the residue copy at a modulus `D ≥ 1`
is above the lift of another exactly when the first is above the second. -/
theorem classAbove_residueLift_iff {C C' : Set V} :
    ClassAbove (F.residueCopy D).meanMatrix (F.residueLift D C) (F.residueLift D C') ↔
      ClassAbove F.meanMatrix C C' := by
  constructor
  · rintro ⟨hne, x, hx, y, hy, hxy⟩
    exact ⟨fun h => hne (h ▸ rfl), x.1, hx.1, y.1, hy.1,
      reachable_of_reachable_residueCopy hF D hxy⟩
  · rintro ⟨hne, c, hc, c', hc', hcc'⟩
    obtain ⟨t, ht⟩ := (reachable_iff_exists_isStrictContextSize hF).1 hcc'
    obtain ⟨n, hn⟩ := sizes_nonempty hF c'
    have hP := isProbabilistic_of_leastSolution_eq_one F hF
    have hi : 0 < F.residueMass D c' (n : ZMod D) := (residueMass_pos_iff hP).2 ⟨n, hn, rfl⟩
    have hj : 0 < F.residueMass D c ((t : ZMod D) + n) :=
      (residueMass_pos_iff hP).2 ⟨t + n, ht.isContextSize.add_mem_sizes hn, Nat.cast_add t n⟩
    exact ⟨fun h => hne (by
        rw [← image_fst_residueLift hF D C, h, image_fst_residueLift hF D C']),
      (c, (t : ZMod D) + n), ⟨hc, hj⟩, (c', (n : ZMod D)), ⟨hc', hi⟩,
      (reachable_residueCopy_iff hF D hj hi).2 ⟨t, ht, rfl⟩⟩

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, the lift of a
critical class is at least as high as the class; `m` is any bound of the height of the class. -/
private theorem le_classHeight_residueLift (m : ℕ) {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hm : classHeight F.meanMatrix C ≤ m) : classHeight F.meanMatrix C ≤
      classHeight (F.residueCopy D).meanMatrix (F.residueLift D C) := by
  have hK := (F.residueCopy D).meanMatrix_nonneg
  have hL := isCriticalClass_residueLift hF hC (hD C hC)
  induction m generalizing C with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (classHeight F.meanMatrix C) 2 with h | h
    · have := one_le_classHeight hK hL
      omega
    · obtain ⟨C', hC', hab, hht⟩ := exists_classAbove_of_two_le F.meanMatrix_nonneg h
      have hL' := isCriticalClass_residueLift hF hC' (hD C' hC')
      have h1 := ih hC' (by omega) hL'
      have h2 := classHeight_lt_of_classAbove hK hL hL'
        ((classAbove_residueLift_iff hF).2 hab)
      omega

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, the lift of a
critical class is no higher than the class; `m` is any bound of the height of the lift. -/
private theorem classHeight_residueLift_le (m : ℕ) {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hm : classHeight (F.residueCopy D).meanMatrix (F.residueLift D C) ≤ m) :
    classHeight (F.residueCopy D).meanMatrix (F.residueLift D C) ≤
      classHeight F.meanMatrix C := by
  induction m generalizing C with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (classHeight (F.residueCopy D).meanMatrix (F.residueLift D C)) 2 with h | h
    · have := one_le_classHeight F.meanMatrix_nonneg hC
      omega
    · obtain ⟨E, hE, hab, hht⟩ :=
        exists_classAbove_of_two_le (F.residueCopy D).meanMatrix_nonneg h
      obtain ⟨hC', hCE⟩ := isCriticalClass_image_fst hF hD hE
      rw [← hCE] at hab hht
      have h1 := ih hC' (by omega)
      have h2 := classHeight_lt_of_classAbove F.meanMatrix_nonneg hC hC'
        ((classAbove_residueLift_iff hF).1 hab)
      omega

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, the lift of a set
`C` of rules has the height of `C`. -/
theorem classHeight_residueLift (C : Set V) :
    classHeight (F.residueCopy D).meanMatrix (F.residueLift D C) = classHeight F.meanMatrix C := by
  by_cases hC : IsCriticalClass F.meanMatrix C
  swap
  · rw [classHeight_eq_zero_of_not_isCriticalClass hC,
      classHeight_eq_zero_of_not_isCriticalClass fun h => hC ?_]
    exact image_fst_residueLift hF D C ▸ (isCriticalClass_image_fst hF hD h).1
  exact le_antisymm (classHeight_residueLift_le hF hD _ hC le_rfl)
    (le_classHeight_residueLift hF hD _ hC le_rfl)

omit hD in
/-- In a system that finishes, at a modulus `D ≥ 1`, where `j` occurs at `R`, the pair `(R, j)` lies
in or reaches the lift of `C` exactly when a size `n ≡ j (mod D)` of `R` passes through `C`. -/
theorem reachesClass_residueLift_iff {C : Set V} {R : V} {j : ZMod D}
    (hj : 0 < F.residueMass D R j) :
    ReachesClass (F.residueCopy D).meanMatrix (R, j) (F.residueLift D C) ↔
      ∃ n : ℕ, (n : ZMod D) = j ∧ F.PassesThrough C R n := by
  have hP := isProbabilistic_of_leastSolution_eq_one F hF
  constructor
  · rintro (hR | ⟨⟨T, i⟩, ⟨hT, hi⟩, hRT⟩)
    · obtain ⟨n, hn, hnj⟩ := (residueMass_pos_iff hP).1 hj
      exact ⟨0 + n, by rw [zero_add, hnj], R, hR.1, 0, .refl R, n, hn, rfl⟩
    · obtain ⟨t, ht, hjt⟩ := (reachable_residueCopy_iff hF D hj hi).1 hRT
      obtain ⟨n, hn, hni⟩ := (residueMass_pos_iff hP).1 hi
      exact ⟨t + n, by rw [Nat.cast_add, hni, hjt], T, hT, t, ht.isContextSize, n, hn, rfl⟩
  · rintro ⟨_, hnj, T, hT, t, ht, n, hn, rfl⟩
    have hi : 0 < F.residueMass D T (n : ZMod D) := (residueMass_pos_iff hP).2 ⟨n, hn, rfl⟩
    rcases isContextSize_iff.1 ht with ⟨rfl, -⟩ | ht
    · exact Or.inl ⟨hT, hj⟩
    · exact Or.inr ⟨(T, (n : ZMod D)), ⟨hT, hi⟩, (reachable_residueCopy_iff hF D hj hi).2
        ⟨t, ht, by rw [← hnj, Nat.cast_add]⟩⟩

/-- **The height in the residue copy.** In a system that finishes, at a common multiple `D ≥ 1` of
the size periods, the height of the pair `(R, j)` is the critical height of `R` at the residue `j`.
-/
theorem ruleHeight_residueCopy_eq_criticalHeightAt (R : V) (j : ZMod D) :
    ruleHeight (F.residueCopy D).meanMatrix (R, j) = F.criticalHeightAt D R j := by
  classical
  rcases (F.residueMass_nonneg D R j).eq_or_lt with h0 | hj
  · rw [ruleHeight_residueCopy_of_residueMass_eq_zero (x := (R, j)) h0.symm,
      criticalHeightAt_eq_zero_of_residueMass_eq_zero (isProbabilistic_of_leastSolution_eq_one F hF)
        h0.symm]
  · refine le_antisymm (Finset.sup_le fun E hE => ?_) (Finset.sup_le fun C hC => ?_)
    · obtain ⟨-, hE, hRE⟩ := Finset.mem_filter.1 hE
      obtain ⟨hC, hCE⟩ := isCriticalClass_image_fst hF hD hE
      rw [← hCE] at hRE ⊢
      rw [classHeight_residueLift hF hD]
      exact Finset.le_sup (f := classHeight F.meanMatrix) (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hC, (reachesClass_residueLift_iff hF hj).1 hRE⟩)
    · obtain ⟨-, hC, hn⟩ := Finset.mem_filter.1 hC
      rw [← classHeight_residueLift hF hD]
      exact classHeight_le_ruleHeight (isCriticalClass_residueLift hF hC (hD C hC))
        ((reachesClass_residueLift_iff hF hj).2 hn)

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, no pair of `R` is
higher than `R`. -/
theorem ruleHeight_residueCopy_le (R : V) (j : ZMod D) :
    ruleHeight (F.residueCopy D).meanMatrix (R, j) ≤ ruleHeight F.meanMatrix R := by
  classical
  rw [ruleHeight_residueCopy_eq_criticalHeightAt hF hD]
  refine Finset.sup_le fun C hC => ?_
  obtain ⟨-, hC, n, -, hn⟩ := Finset.mem_filter.1 hC
  exact classHeight_le_ruleHeight hC hn.reachesClass

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, some residue that
occurs at `R` gives a pair with the height of `R`; with `ruleHeight_residueCopy_le`, the height of
`R` is the greatest height of its pairs. -/
theorem exists_ruleHeight_residueCopy_eq (R : V) :
    ∃ j, 0 < F.residueMass D R j ∧
      ruleHeight (F.residueCopy D).meanMatrix (R, j) = ruleHeight F.meanMatrix R := by
  rcases Nat.eq_zero_or_pos (ruleHeight F.meanMatrix R) with h0 | h0
  · obtain ⟨j, hj⟩ := exists_residueMass_pos hF D R
    have hle := ruleHeight_residueCopy_le hF hD R j
    exact ⟨j, hj, by omega⟩
  · obtain ⟨C, hC, hRC, hht⟩ := exists_classHeight_eq_ruleHeight h0
    obtain ⟨n, hn⟩ := (reachesClass_iff_exists_passesThrough hF).1 hRC
    have hj : 0 < F.residueMass D R (n : ZMod D) :=
      (residueMass_pos_iff (isProbabilistic_of_leastSolution_eq_one F hF)).2 ⟨n, hn.mem_sizes, rfl⟩
    refine ⟨n, hj, le_antisymm (ruleHeight_residueCopy_le hF hD R n) ?_⟩
    rw [← hht, ← classHeight_residueLift hF hD]
    exact classHeight_le_ruleHeight (isCriticalClass_residueLift hF hC (hD C hC))
      ((reachesClass_residueLift_iff hF hj).2 ⟨n, rfl, hn⟩)

/-- In a system that finishes, at a common multiple `D ≥ 1` of the size periods, every pair of a
rule of a critical class, at a residue that occurs, has the height of the class. -/
theorem ruleHeight_residueCopy_of_mem {C : Set V} (hC : IsCriticalClass F.meanMatrix C) {T : V}
    (hT : T ∈ C) {i : ZMod D} (hi : 0 < F.residueMass D T i) :
    ruleHeight (F.residueCopy D).meanMatrix (T, i) = classHeight F.meanMatrix C := by
  rw [ruleHeight_eq_classHeight (F.residueCopy D).meanMatrix_nonneg
    (isCriticalClass_residueLift hF hC (hD C hC)) (show (T, i) ∈ F.residueLift D C from ⟨hT, hi⟩),
    classHeight_residueLift hF hD]

end MonotonePolySystem
