/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.TreeSystemZeroEntriesSafety

/-!
# Two one-rule witnesses for the tree system at a proper law with zero entries

`R → ⟨R⟩ | a` at the law `(1, 0)`: the skeleton is productive and the law proper but not strictly
positive, and every value in `[0,1]` is a fixed point of the tree system. `R → ⟨R⟩⟨R⟩` at
probability one: the law is strictly positive but the skeleton is not productive, no component is
single-reference, and the fixed points are exactly `0` and `1`.

## Main results

* `TreeSystemZeroEntriesWitness.loopOrStop_fixedPoints` — on the first grammar the fixed points in
  `[0,1]^V` are all the vectors of `[0,1]^V`.
* `TreeSystemZeroEntriesWitness.loopOrStop_not_injOn_treeFamily` — on the first grammar, productive
  and at a proper law, the fixed points are infinitely many and `q ↦ treeFamily q`, read on the
  skeleton itself, is not injective on them: strict positivity cannot be dropped from
  `Skeleton.treeSystem_fixedPoints_deadFamilies_bijection`.
* `TreeSystemZeroEntriesWitness.fork_fixedPoints` — on the second grammar the fixed points are
  exactly `0` and `1`.
* `TreeSystemZeroEntriesWitness.fork_not_isSingleReference` — on the second grammar, which is not
  productive, no component of the support skeleton is single-reference.
* `TreeSystemZeroEntriesWitness.fork_conditionedLaw_zero` — at its fixed point `0` the conditioned
  skeleton has no rule and the conditioned law is safe.

## Modeling decisions

* Both grammars have the one rule `() : Unit`. The first has the productions `0 = ⟨R⟩` and `1 = a`,
  with probabilities `1` and `0`; the second has one production.

## Scope

Two grammars at one law each.

## Tags

tree system, fixed point, single-reference component, witness
-/

@[expose] public section

namespace PricedGrammars

namespace TreeSystemZeroEntriesWitness

open Skeleton

/-- The witness grammar `R → ⟨R⟩ | a`: production `0` references `R` once,
production `1` nothing. -/
def loopOrStop : Skeleton Unit where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ (p : Fin 2) _ := if p = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law `(1, 0)` on `R → ⟨R⟩ | a`: the recursive production has probability one. -/
def loopLaw : loopOrStop.ProdFun := fun _ (p : Fin 2) => if p = 0 then 1 else 0

theorem loopOrStop_productive : loopOrStop.Productive := fun _ =>
  Skeleton.IsProductive.step (G := loopOrStop) (1 : Fin 2)
    fun S hS => absurd (by simp [loopOrStop]) hS

theorem loopLaw_isProperLaw : loopOrStop.IsProperLaw loopLaw :=
  ⟨fun _ (p : Fin 2) => by unfold loopLaw; split_ifs <;> norm_num,
    fun _ => (Fin.sum_univ_two (fun p : Fin 2 => if p = 0 then (1 : ℝ) else 0)).trans (by simp)⟩

theorem not_isPositiveLaw_loopLaw : ¬ loopOrStop.IsPositiveLaw loopLaw := fun h =>
  (h () (1 : Fin 2)).ne' (by simp [loopLaw])

theorem generatingMap_loopLaw (q : Unit → ℝ) : loopOrStop.generatingMap loopLaw q = q := by
  funext R
  rw [Skeleton.generatingMap_apply]
  refine (Fin.sum_univ_two (fun p : Fin 2 => (if p = 0 then (1 : ℝ) else 0) *
    ∏ S : Unit, q S ^ (if p = 0 then 1 else 0))).trans ?_
  simp

/-- **Every value is a fixed point.** On `R → ⟨R⟩ | a` at the law `(1, 0)` the fixed points of the
tree system in `[0,1]^V` are all the vectors of `[0,1]^V`. -/
theorem loopOrStop_fixedPoints :
    {q : Unit → ℝ | IsTreeFixedPoint loopOrStop loopLaw q} = {q | q () ∈ Set.Icc (0 : ℝ) 1} := by
  ext q
  exact ⟨fun h => h.1 (), fun h => ⟨fun _ => h, generatingMap_loopLaw q⟩⟩

/-- **Strict positivity cannot be dropped.** `R → ⟨R⟩ | a` is productive and the law `(1, 0)` on it
is proper; the fixed points of the tree system are infinitely many, and `q ↦ treeFamily q`, read
on the skeleton itself, is not injective on them. -/
theorem loopOrStop_not_injOn_treeFamily :
    loopOrStop.Productive ∧ loopOrStop.IsProperLaw loopLaw ∧
      {q : Unit → ℝ | IsTreeFixedPoint loopOrStop loopLaw q}.Infinite ∧
      ¬ Set.InjOn (treeFamily loopOrStop loopLaw)
        {q : Unit → ℝ | IsTreeFixedPoint loopOrStop loopLaw q} := by
  have hinf : {q : Unit → ℝ | IsTreeFixedPoint loopOrStop loopLaw q}.Infinite := by
    rw [loopOrStop_fixedPoints]
    intro hfin
    refine (Set.Icc_infinite (zero_lt_one' ℝ)) ((hfin.image fun q => q ()).subset fun t ht => ?_)
    exact ⟨fun _ => t, ht, rfl⟩
  exact ⟨loopOrStop_productive, loopLaw_isProperLaw, hinf, fun hinj =>
    hinf (Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj Set.finite_univ)⟩

/-- The witness grammar `R → ⟨R⟩⟨R⟩`: one production, with two references to `R`. -/
def fork : Skeleton Unit where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 2
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law on `R → ⟨R⟩⟨R⟩`: its one production has probability one. -/
def forkLaw : fork.ProdFun := fun _ _ => 1

theorem not_productive_fork : ¬ fork.Productive := fun h => by
  have key : ∀ R, fork.IsProductive R → False := by
    intro R hR
    induction hR with
    | step p hp ih => exact ih () (by simp [fork])
  exact key () (h ())

theorem forkLaw_isProperLaw : fork.IsProperLaw forkLaw :=
  ⟨fun _ _ => zero_le_one, fun _ => Fintype.sum_unique (fun _ : Unit => (1 : ℝ))⟩

theorem forkLaw_isPositiveLaw : fork.IsPositiveLaw forkLaw := fun _ _ => one_pos

theorem generatingMap_forkLaw (q : Unit → ℝ) (R : Unit) :
    fork.generatingMap forkLaw q R = q () ^ 2 := by
  rw [Skeleton.generatingMap_apply]
  refine (Fintype.sum_unique (fun _ : Unit => (1 : ℝ) * ∏ S : Unit, q S ^ 2)).trans ?_
  simp

/-- **The fixed points are exactly `0` and `1`** on `R → ⟨R⟩⟨R⟩` at probability one. -/
theorem fork_fixedPoints : {q : Unit → ℝ | IsTreeFixedPoint fork forkLaw q} = {0, 1} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 : q () ^ 2 = q () := (generatingMap_forkLaw q ()).symm.trans (congrFun h.2 ())
    have h2 : q () * (q () - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h0 | h0
    · exact Or.inl (funext fun _ => h0)
    · exact Or.inr (funext fun _ => by simpa using sub_eq_zero.1 h0)
  · rintro (rfl | rfl)
    · exact ⟨fun _ => by simp, funext fun R => by rw [generatingMap_forkLaw]; simp⟩
    · exact ⟨fun _ => by simp, funext fun R => by rw [generatingMap_forkLaw]; simp⟩

/-- `R → ⟨R⟩⟨R⟩` is not productive, and no component of its support skeleton at probability one is
single-reference. -/
theorem fork_not_isSingleReference : ¬ fork.Productive ∧
    ∀ C, forkLaw_isProperLaw.supportSkeleton.IsRefComponent C →
      ¬ forkLaw_isProperLaw.supportSkeleton.IsSingleReference C :=
  ⟨not_productive_fork, (finite_treeFixedPoints_iff forkLaw_isProperLaw).1 (by
    rw [fork_fixedPoints]; exact Set.toFinite _)⟩

/-- `0` is a fixed point on `R → ⟨R⟩⟨R⟩` at probability one. -/
theorem fork_zero : IsTreeFixedPoint fork forkLaw 0 :=
  (Set.ext_iff.1 fork_fixedPoints 0).2 (Or.inl rfl)

/-- **The conditioned law at the fixed point `0`** of `R → ⟨R⟩⟨R⟩` at probability one: there is no
rule of positive value, and the conditioned law is safe. -/
theorem fork_conditionedLaw_zero : IsEmpty {R : Unit // 0 < (0 : Unit → ℝ) R} ∧
    (fork_zero.conditionedSkeleton forkLaw_isProperLaw).IsSafeLaw
      (fork_zero.conditionedLaw forkLaw_isProperLaw) :=
  ⟨⟨fun R => lt_irrefl _ R.2⟩,
    fork_zero.conditionedLaw_isSafeLaw_of_eq_zero forkLaw_isProperLaw fun _ => rfl⟩

end TreeSystemZeroEntriesWitness

end PricedGrammars
