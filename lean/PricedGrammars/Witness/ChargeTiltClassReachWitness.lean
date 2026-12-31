/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChargeTilt
public import PricedGrammars.Witness.DialLimitChargeWitness
import PricedGrammars.Classical.NonnegMatrix.AffineSolutionGap
import PricedGrammars.Countable.ChargeTiltClassReach
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Countable.PhaseCertificates

/-!
# Witness: the class at a rule is not read off the spectral radius of the whole mean matrix

The finite skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` of
`DialLimitChargeWitness.skeleton` (`T = 0`, `A = 1`, `B = 2`), read as a countable skeleton, at the
law `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, `0 < p < 1`. The
rule `T` reaches every rule; `A` and `B` reach only themselves. The mean matrix has spectral radius
`max(1, 2p)`; on what it reaches it has spectral radius `1` at `A` and `2p` at `B`. So at the unit
charge `A` is `IC` at every `p`, and `B` is `FC`, `IC` or `SV` as `2p` is below, at or above one.
At `p = 1/4` the whole spectral radius is one and `B` is `FC`; at `p = 3/4` it is `3/2` and `A` is
`IC`.

## Main definitions

* `ChargeTiltClassReachWitness.law`, `ChargeTiltClassReachWitness.properLaw` — the law, on the
  finite skeleton and on the countable one.

## Main results

* `ChargeTiltClassReachWitness.realRadius_law` — `ρ(M_Q) = max(1, 2p)`.
* `ChargeTiltClassReachWitness.isInfiniteChargeFinishing_one`,
  `ChargeTiltClassReachWitness.classes_two` — the classes of `A` and of `B` at the unit charge.
* `ChargeTiltClassReachWitness.whole_realRadius_not_class` — both failures: `ρ(M_Q) = 1` with `B`
  `FC` where `2p < 1`, and `A` `IC` with `ρ(M_Q) = 2p` where `2p > 1`.

## Modeling decisions

* At `T` production `0` is `⟨A⟩`, `1` is `⟨B⟩`, `2` is `t`; at `A` and at `B` production `0` is the
  doubling. The classes are those of the skeleton read as a countable one
  (`Skeleton.toCountableSkeleton`) at its unit charge, a floor and a ceiling.

## Scope

* This module is a witness: one hand-built grammar with three rules and a one-parameter family of
  laws; nothing here is a result about every admissible grammar.

## Tags

witness, charge tilt, finishing, critical, spectral radius, reach
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace ChargeTiltClassReachWitness

open DialLimitChargeWitness Skeleton

/-- **The law**: `1/3` on each production of `T`, `(1/2, 1/2)` at `A`, `(p, 1 − p)` at `B`, on
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`. -/
def law (p : ℝ) : skeleton.ProdFun := fun R q =>
  if R = 0 then 1 / 3 else if R = 1 then 1 / 2 else if q.val = 0 then p else 1 - p

variable {p : ℝ}

/-- The law is proper: nonnegative, each row summing to one. Here, on `T → ⟨A⟩ | ⟨B⟩ | t`, `A →
⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the rows are `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and
`(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem isProperLaw (hp0 : 0 < p) (hp1 : p < 1) : skeleton.IsProperLaw (law p) := by
  refine ⟨fun R q => ?_, fun R => ?_⟩
  · simp only [law]; split_ifs <;> linarith
  · fin_cases R
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [sum_zero]; norm_num [law]
    · rw [sum_one]; norm_num [law]
    · rw [sum_two]; norm_num [law, Fin.ext_iff]

/-- The law is strictly positive. Here, on `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`,
the rows are `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 <
p < 1`. -/
theorem isPositiveLaw (hp0 : 0 < p) (hp1 : p < 1) : skeleton.IsPositiveLaw (law p) := by
  intro R q
  simp only [law]; split_ifs <;> linarith

/-- **The law on the countable skeleton.** Here the law is `1/3` on each production of `T`,
`(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B` of `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`,
`B → ⟨B⟩⟨B⟩ | b`, with `0 < p < 1`. -/
def properLaw (hp0 : 0 < p) (hp1 : p < 1) : skeleton.toCountableSkeleton.ProperLaw :=
  skeleton.toProperLaw (law p) (isProperLaw hp0 hp1)

/-- The law on the countable skeleton is strictly positive. Here, on `T → ⟨A⟩ | ⟨B⟩ | t`, `A →
⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the rows are `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and
`(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem isPositiveLaw_properLaw (hp0 : 0 < p) (hp1 : p < 1) :
    CountableSkeleton.IsPositiveLaw (properLaw hp0 hp1) :=
  (isPositiveLaw hp0 hp1).isPositiveLaw_toProperLaw (isProperLaw hp0 hp1)

/-- The mean matrix applied to a vector: `(v_A + v_B)/3` at `T`, `v_A` at `A`, `2p·v_B` at `B`.
Here, on `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the rows are `1/3` on each
production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`. -/
theorem mulVec_law (v : Fin 3 → ℝ) (i : Fin 3) :
    (skeleton.meanMatrix (law p) *ᵥ v) i =
      if i = 0 then (v 1 + v 2) / 3 else if i = 1 then v 1 else 2 * p * v 2 := by
  have h0 : ∀ S, skeleton.meanMatrix (law p) 0 S = if S = 0 then 0 else 1 / 3 := fun S => by
    rw [meanMatrix_apply, sum_zero]; fin_cases S <;> norm_num [law, Fin.ext_iff]
  have h1 : ∀ S, skeleton.meanMatrix (law p) 1 S = if S = 1 then 1 else 0 := fun S => by
    rw [meanMatrix_apply, sum_one]; fin_cases S <;> norm_num [law]
  have h2 : ∀ S, skeleton.meanMatrix (law p) 2 S = if S = 2 then 2 * p else 0 := fun S => by
    rw [meanMatrix_apply, sum_two]; fin_cases S <;> norm_num [law, Fin.ext_iff, mul_comm]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp [h0]; ring
  · simp [h1]
  · simp [h2]

/-- **The whole mean matrix has spectral radius `max(1, 2p)`.** Here, on `T → ⟨A⟩ | ⟨B⟩ | t`, `A →
⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the rows are `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and
`(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem realRadius_law (hp0 : 0 < p) (hp1 : p < 1) :
    (skeleton.meanMatrix (law p)).realRadius = max 1 (2 * p) := by
  have hM := skeleton.meanMatrix_nonneg (isProperLaw hp0 hp1).1
  have hlow : ∀ (S : Fin 3) (c : ℝ), 0 ≤ c →
      (∀ i, c * (Pi.single S 1 : Fin 3 → ℝ) i ≤
        (skeleton.meanMatrix (law p) *ᵥ Pi.single S 1) i) →
      c ≤ (skeleton.meanMatrix (law p)).realRadius := fun S c hc h =>
    Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg hM
      (fun i => (Pi.single_nonneg.2 zero_le_one : (0 : Fin 3 → ℝ) ≤ Pi.single S 1) i) (by simp) hc h
  refine le_antisymm (Matrix.realRadius_le_of_mulVec_le hM (v := fun _ => 1) (fun _ => one_pos)
    (by positivity) fun i => ?_) (max_le (hlow 1 1 zero_le_one fun i => ?_)
      (hlow 2 (2 * p) (by linarith) fun i => ?_))
  · have h1 := le_max_left 1 (2 * p)
    have h2 := le_max_right 1 (2 * p)
    rw [mulVec_law]
    split_ifs <;> linarith
  · rw [mulVec_law]; fin_cases i <;> simp
  · rw [mulVec_law]; fin_cases i <;> simp

/-! ### The classes -/

/-- The mean matrix of the law on the countable skeleton is that of the finite one. Here, on `T →
⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b`, the rows are `1/3` on each production of `T`,
`(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem meanMatrix_properLaw (hp0 : 0 < p) (hp1 : p < 1) :
    skeleton.toCountableSkeleton.meanMatrix (properLaw hp0 hp1).rows =
      NonnegKernel.ofMatrix (skeleton.meanMatrix (law p)) :=
  meanMatrix_toCountableSkeleton (isProperLaw hp0 hp1).1

/-- `A` and `B` of `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` reach only themselves. -/
theorem reachSet_eq {R : Fin 3} (hR : R ≠ 0) :
    skeleton.toCountableSkeleton.reachSet R = {R} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨CountableSkeleton.self_mem_reachSet _ R, fun S hS => ?_⟩
  induction hS with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨q, hq⟩ := ih ▸ h
    by_contra hS
    exact hq (by simp [hR, hS])

/-- Every rule of `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` is productive: each has a
terminal production. -/
theorem productive : skeleton.toCountableSkeleton.Productive := by
  intro R
  fin_cases R
  · exact .step (⟨2, by decide⟩ : skeleton.Production 0) fun S hS => absurd hS (by simp)
  · exact .step (⟨1, by decide⟩ : skeleton.Production 1) fun S hS => absurd hS (by simp)
  · exact .step (⟨1, by decide⟩ : skeleton.Production 2) fun S hS => absurd hS (by simp)

open scoped Classical in
/-- **On what `A`, resp. `B`, reaches, the mean matrix has spectral radius `1`, resp. `2p`.** Here
the law on the countable skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` has the
rows `1/3` on each production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`.
-/
theorem realRadius_restrict (hp0 : 0 < p) (hp1 : p < 1) {R : Fin 3} (hR : R ≠ 0) :
    ((skeleton.toCountableSkeleton.meanMatrix (properLaw hp0 hp1).rows).restrict
      (skeleton.toCountableSkeleton.reachSet R)).toMatrix.realRadius =
      if R = 1 then 1 else 2 * p := by
  have hM := skeleton.meanMatrix_nonneg (isProperLaw hp0 hp1).1
  have huniq : ∀ i : skeleton.toCountableSkeleton.reachSet R, i.1 = R := fun i =>
    Set.mem_singleton_iff.1 ((reachSet_eq hR).subset i.2)
  have : Nonempty (skeleton.toCountableSkeleton.reachSet R) :=
    ⟨⟨R, CountableSkeleton.self_mem_reachSet _ R⟩⟩
  have : Subsingleton (skeleton.toCountableSkeleton.reachSet R) :=
    ⟨fun i j => Subtype.ext ((huniq i).trans (huniq j).symm)⟩
  have hdiag : skeleton.meanMatrix (law p) R R = if R = 1 then 1 else 2 * p := by
    have h := mulVec_law (p := p) (Pi.single R 1) R
    rw [Matrix.mulVec_single_one] at h
    change skeleton.meanMatrix (law p) R R = _ at h
    rw [h, if_neg hR]
    fin_cases R
    · exact absurd rfl hR
    · simp
    · simp
  refine Matrix.realRadius_eq_of_mulVec_eq (fun _ _ => ENNReal.toReal_nonneg) (v := fun _ => 1)
    (fun _ => one_pos) (by split_ifs <;> linarith) fun i => ?_
  rw [Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ i, mul_one, mul_one, ← hdiag,
    NonnegKernel.toMatrix_apply, NonnegKernel.restrict_apply, meanMatrix_properLaw,
    NonnegKernel.ofMatrix_apply, ENNReal.toReal_ofReal (hM _ _), huniq i]

open scoped Classical in
/-- At the unit charge, `A` and `B` are `FC`, `IC` or `SV` as the spectral radius of the mean matrix
on what the rule reaches, `1` at `A` and `2p` at `B`
(`ChargeTiltClassReachWitness.realRadius_restrict`), is below, at or above one. Here the law on the
countable skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` has the rows `1/3` on
each production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem classes_of_ne_zero (hp0 : 0 < p) (hp1 : p < 1) {R : Fin 3} (hR : R ≠ 0) :
    (skeleton.toCountableSkeleton.IsFiniteChargeFinishing skeleton.toCountableSkeleton.unitCharge
        (properLaw hp0 hp1).rows R ↔ (if R = 1 then 1 else 2 * p) < 1) ∧
      (skeleton.toCountableSkeleton.IsInfiniteChargeFinishing
        skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows R ↔
          (if R = 1 then 1 else 2 * p) = 1) ∧
      (skeleton.toCountableSkeleton.IsSurviving (properLaw hp0 hp1).rows R ↔
        1 < (if R = 1 then 1 else 2 * p)) := by
  rw [← realRadius_restrict hp0 hp1 hR]
  exact CountableSkeleton.chargeTiltClass_iff_realRadius_reachSet (fun S _ => productive S)
    (isPositiveLaw_properLaw hp0 hp1)
    (fun S S' _ _ => by rw [meanMatrix_properLaw hp0 hp1]; exact ENNReal.ofReal_ne_top)
    CountableSkeleton.hasChargeFloor_unitCharge CountableSkeleton.isBoundedCharge_unitCharge

/-- **`A` is `IC`** at the unit charge, for every `p`. Here the law on the countable skeleton
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` has the rows `1/3` on each production of
`T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem isInfiniteChargeFinishing_one (hp0 : 0 < p) (hp1 : p < 1) :
    skeleton.toCountableSkeleton.IsInfiniteChargeFinishing
      skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows 1 :=
  (classes_of_ne_zero hp0 hp1 (by decide)).2.1.2 (if_pos rfl)

/-- **`B` is `FC`, `IC` or `SV`** as `2p` is below, at or above one, at the unit charge. Here the
law on the countable skeleton `T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` has the rows
`1/3` on each production of `T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem classes_two (hp0 : 0 < p) (hp1 : p < 1) :
    (skeleton.toCountableSkeleton.IsFiniteChargeFinishing skeleton.toCountableSkeleton.unitCharge
        (properLaw hp0 hp1).rows 2 ↔ 2 * p < 1) ∧
      (skeleton.toCountableSkeleton.IsInfiniteChargeFinishing
        skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows 2 ↔ 2 * p = 1) ∧
      (skeleton.toCountableSkeleton.IsSurviving (properLaw hp0 hp1).rows 2 ↔ 1 < 2 * p) := by
  simpa using classes_of_ne_zero hp0 hp1 (R := 2) (by decide)

/-- **The whole spectral radius does not give the class at a rule that reaches only part of the
skeleton**, in either direction, on a productive skeleton whose rule `T` reaches every rule, at
strictly positive laws and the unit charge: where `2p < 1` the whole spectral radius is one and `B`
is `FC`, not `IC`; where `2p > 1` it is `2p` and `A` is `IC`. Here the law on the countable skeleton
`T → ⟨A⟩ | ⟨B⟩ | t`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` has the rows `1/3` on each production of
`T`, `(1/2, 1/2)` at `A` and `(p, 1 − p)` at `B`, with `0 < p < 1`. -/
theorem whole_realRadius_not_class :
    skeleton.toCountableSkeleton.Productive ∧
      (∀ R, skeleton.toCountableSkeleton.Reach 0 R) ∧
      ∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
        CountableSkeleton.IsPositiveLaw (properLaw hp0 hp1) ∧
        (2 * p < 1 →
          (skeleton.toCountableSkeleton.meanMatrix (properLaw hp0 hp1).rows).toMatrix.realRadius =
              1 ∧
            skeleton.toCountableSkeleton.IsFiniteChargeFinishing
              skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows 2 ∧
            ¬ skeleton.toCountableSkeleton.IsInfiniteChargeFinishing
              skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows 2) ∧
        (1 < 2 * p →
          (skeleton.toCountableSkeleton.meanMatrix (properLaw hp0 hp1).rows).toMatrix.realRadius =
              2 * p ∧
            skeleton.toCountableSkeleton.IsInfiniteChargeFinishing
              skeleton.toCountableSkeleton.unitCharge (properLaw hp0 hp1).rows 1) := by
  refine ⟨productive, fun R => reach_toCountableSkeleton_iff.2 (isPreconditioned R),
    fun p hp0 hp1 => ?_⟩
  have hrad : (skeleton.toCountableSkeleton.meanMatrix
      (properLaw hp0 hp1).rows).toMatrix.realRadius = max 1 (2 * p) := by
    rw [meanMatrix_properLaw, NonnegKernel.toMatrix_ofMatrix
      (skeleton.meanMatrix_nonneg (isProperLaw hp0 hp1).1), realRadius_law hp0 hp1]
  rw [hrad]
  exact ⟨isPositiveLaw_properLaw hp0 hp1,
    fun h => ⟨max_eq_left h.le, (classes_two hp0 hp1).1.2 h,
      fun h' => h.ne ((classes_two hp0 hp1).2.1.1 h')⟩,
    fun h => ⟨max_eq_right h.le, isInfiniteChargeFinishing_one hp0 hp1⟩⟩

end ChargeTiltClassReachWitness

end PricedGrammars

end
