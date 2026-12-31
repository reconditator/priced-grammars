/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.StayRow
public import PricedGrammars.Sweep.Laps.ForcedStaySegments
import PricedGrammars.Countable.FiniteSkeletonReach

/-!
# The stay row of a finite skeleton as a countable stay row

On a finite skeleton, read a nonnegative real row function in `[0, ∞]` entry by
entry. The stay mass of the countable skeleton is the finite total of the row over the stays, and
where that total is positive the countable stay row is the finite stay row of Laps, entry by entry.

## Main results

* `Laps.stayMass_toCountableSkeleton` — the countable stay mass is the finite stay total read in
  `[0, ∞]`; nonnegative rows.
* `Laps.stayRow_toCountableSkeleton` — at a rule whose stays carry positive total mass, the
  countable stay row is the finite stay row `Laps.stayRow` read in `[0, ∞]`; nonnegative rows.

## Modeling decisions

* **Stays are the same productions**: `CountableSkeleton.IsStay` on the countable skeleton is
  `Condensation.IsStay` on the finite one (`Skeleton.isStay_toCountableSkeleton_iff`).
* **The junk value is excluded by a hypothesis.** Where the stays carry no mass, the finite stay
  row is uniform on the stays and the countable one is the zero row; the bridge is stated at
  positive stay mass, where both are the conditional row.

## Scope

* At zero stay mass nothing is stated: there the finite stay row is, by its definition, uniform
  on the stays, and the countable one is the zero row.
* The finite statements `Laps.stayRow_eq_zero_of_not_isStay` and `Laps.stayRow_le_one` hold at
  every rule; they are read from the countable ones, in `example`s, only at a nonnegative row
  and positive stay mass. Both proofs stand.

## Tags

countable skeleton, finite skeleton, stay, stay mass, stay row, Laps
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Laps

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

open Classical in
/-- **The stay mass of a nonnegative finite row** read in `[0, ∞]` is the finite total of the row
over the stays. -/
theorem stayMass_toCountableSkeleton {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    (R : V) :
    (G.toCountableSkeleton).stayMass (fun R p => ENNReal.ofReal (P R p)) R =
      ENNReal.ofReal (∑ q ∈ Finset.univ.filter fun q => Condensation.IsStay G R q, P R q) := by
  rw [CountableSkeleton.stayMass, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun q _ => hP R q,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : Condensation.IsStay G R q
  · rw [if_pos hq, Set.indicator_of_mem]
    exact (Skeleton.isStay_toCountableSkeleton_iff q).2 hq
  · rw [if_neg hq, Set.indicator_of_notMem]
    exact fun h => hq ((Skeleton.isStay_toCountableSkeleton_iff q).1 h)

open Classical in
/-- **The stay row of a finite skeleton is the countable stay row** at a rule whose stays carry
positive total mass: entry by entry, the countable stay row of the row read in `[0, ∞]` is the
finite stay row read in `[0, ∞]`. Here the finite row is nonnegative. -/
theorem stayRow_toCountableSkeleton {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p)
    {R : V} (hR : 0 < ∑ q ∈ Finset.univ.filter fun q => Condensation.IsStay G R q, P R q)
    (p : G.Production R) :
    (G.toCountableSkeleton).stayRow (fun R p => ENNReal.ofReal (P R p)) R p =
      ENNReal.ofReal (stayRow G P R p) := by
  by_cases hp : Condensation.IsStay G R p
  · rw [CountableSkeleton.stayRow_of_isStay _ ((Skeleton.isStay_toCountableSkeleton_iff p).2 hp),
      stayMass_toCountableSkeleton hP, ← ENNReal.ofReal_div_of_pos hR, stayRow, keepRow,
      if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩), if_neg hR.ne']
  · rw [CountableSkeleton.stayRow_of_not_isStay _
      fun h => hp ((Skeleton.isStay_toCountableSkeleton_iff p).1 h),
      stayRow_eq_zero_of_not_isStay hp, ENNReal.ofReal_zero]

/-! ### Two finite statements read through the bridge -/

open Classical in
/-- The finite stay row vanishes off the stays (`Laps.stayRow_eq_zero_of_not_isStay`), adding a
nonnegative row and positive stay mass, from the countable statement. -/
example {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {R : V}
    (hR : 0 < ∑ q ∈ Finset.univ.filter fun q => Condensation.IsStay G R q, P R q)
    {p : G.Production R} (hp : ¬ Condensation.IsStay G R p) : stayRow G P R p = 0 := by
  have h := stayRow_toCountableSkeleton hP hR p
  rw [CountableSkeleton.stayRow_of_not_isStay _
    fun h => hp ((Skeleton.isStay_toCountableSkeleton_iff p).1 h)] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h.symm) (stayRow_nonneg hP R p)

open Classical in
/-- Every entry of the finite stay row is at most one (`Laps.stayRow_le_one`), adding a
nonnegative row and positive stay mass, from the countable statement. -/
example {P : G.ProdFun} (hP : ∀ R p, 0 ≤ P R p) {R : V}
    (hR : 0 < ∑ q ∈ Finset.univ.filter fun q => Condensation.IsStay G R q, P R q)
    (p : G.Production R) : stayRow G P R p ≤ 1 := by
  have h := CountableSkeleton.stayRow_le_one (G := G.toCountableSkeleton)
    (fun R p => ENNReal.ofReal (P R p))
    (by rw [stayMass_toCountableSkeleton hP]; exact ENNReal.ofReal_ne_top) p
  rwa [stayRow_toCountableSkeleton hP hR, ENNReal.ofReal_le_one] at h

end Laps

end PricedGrammars
