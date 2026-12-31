/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.TreeSystemDeadFamilies

/-!
# Two witness grammars for the count of dead families

The count of the dead families when the supercritical components are two
(`Skeleton.deadFamilies_eq_of_independent_pair`, `Skeleton.deadFamilies_eq_of_chain_pair`), on two
witness grammars: `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` (four dead families) and
`A → ⟨A⟩⟨A⟩ | ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` (three).

## Main results

* `DeadFamilyWitness.indep_deadFamilies` — on the first witness grammar at every strictly positive
  proper law with doubling probabilities above one half, the dead families are the four named and
  there are exactly four fixed points.
* `DeadFamilyWitness.chain_deadFamilies` — on the second, at every strictly positive proper law at
  which both rules are supercritical, the dead families are the empty one, `{A}` and `{A, B}`,
  `{B}` is not one, and there are exactly three fixed points.

## Modeling decisions

* The witness grammars live on the rules `false = A` and `true = B`; their laws are parametrised
  by the probabilities of the branching productions, so the count holds at every law meeting the
  stated hypotheses, not at one.

## Scope

Two grammars on two rules; strictly positive proper laws with the supercritical hypotheses named.

## Tags

tree system, fixed point, dead family, witness
-/

@[expose] public section

namespace PricedGrammars

namespace DeadFamilyWitness

open Skeleton

/-- First grammar: `A → ⟨A⟩⟨A⟩ | a` and `B → ⟨B⟩⟨B⟩ | b` on the rules `false`,
`true`;
production `0` is the doubling one, production `1` the terminal one. -/
def indepSkel : Skeleton Bool where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R (p : Fin 2) S := if p = 0 ∧ S = R then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law of `indepSkel` giving the doubling production probability `a R` at the rule `R`. -/
noncomputable def indepLaw (a : Bool → ℝ) : indepSkel.ProdFun :=
  fun R (p : Fin 2) => if p = 0 then a R else 1 - a R

theorem indepSkel_productive : indepSkel.Productive := fun R =>
  Skeleton.IsProductive.step (G := indepSkel) (1 : Fin 2)
    (fun S hS => absurd (by simp [indepSkel]) hS)

theorem indepSkel_refs {R S : Bool} (h : Condensation.Refs indepSkel R S) : S = R := by
  obtain ⟨p, hp⟩ := h
  by_contra hne
  exact hp (by simp [indepSkel, hne])

theorem indepSkel_reach {R S : Bool} (h : Condensation.ReachByStep indepSkel R S) : S = R := by
  induction h with
  | single h => exact indepSkel_refs h
  | tail _ h ih => exact (indepSkel_refs h).trans ih

theorem indepSkel_component (R : Bool) : Condensation.component indepSkel R = {R} := by
  ext S
  rw [Condensation.mem_component_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · simp
    · simp [indepSkel_reach h]
  · intro h; exact Or.inl (Finset.mem_singleton.1 h)

theorem indepSkel_meanMatrix (a : Bool → ℝ) (R : Bool) :
    indepSkel.meanMatrix (indepLaw a) R R = 2 * a R := by
  rw [Skeleton.meanMatrix_apply]
  exact (Fin.sum_univ_two (fun p : Fin 2 =>
    (if p = 0 then a R else 1 - a R) * ((if p = 0 ∧ R = R then 2 else 0 : ℕ) : ℝ))).trans
    (by simp [mul_comm])

theorem indepLaw_proper (a : Bool → ℝ) (h : ∀ R, 0 ≤ a R ∧ a R ≤ 1) :
    indepSkel.IsProperLaw (indepLaw a) :=
  ⟨fun R (p : Fin 2) => by
    obtain ⟨h0, h1⟩ := h R
    by_cases hp : p = 0 <;> simp [indepLaw, hp, h0, h1],
   fun R => (Fin.sum_univ_two (fun p : Fin 2 => if p = 0 then a R else 1 - a R)).trans
    (by simp)⟩

theorem indepLaw_positive (a : Bool → ℝ) (h : ∀ R, 0 < a R ∧ a R < 1) :
    indepSkel.IsPositiveLaw (indepLaw a) := fun R (p : Fin 2) => by
  obtain ⟨h0, h1⟩ := h R
  by_cases hp : p = 0
  · simp [indepLaw, hp, h0]
  · simp [indepLaw, hp, h1]

theorem indepSkel_supercritical (a : Bool → ℝ) (h : ∀ R, 1 / 2 < a R) (C : Finset Bool) :
    indepSkel.IsSupercriticalComponent (indepLaw a) C ↔ C = {false} ∨ C = {true} := by
  constructor
  · rintro ⟨⟨R, rfl⟩, -⟩
    rw [indepSkel_component]
    cases R <;> simp
  · intro hC
    have : ∃ R, C = {R} := by rcases hC with rfl | rfl <;> simp
    obtain ⟨R, rfl⟩ := this
    refine ⟨⟨R, indepSkel_component R⟩, ?_⟩
    rw [componentRadius_singleton, indepSkel_meanMatrix, abs_of_pos (by linarith [h R])]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [h R])).2 (by linarith [h R])

theorem indepSkel_not_reaches (R S : Bool) (hne : R ≠ S) :
    ¬ indepSkel.CompReaches {R} {S} := by
  rintro ⟨-, R', hR', S', hS', h⟩
  have h1 := indepSkel_reach h
  rw [Finset.mem_singleton] at hR' hS'
  exact hne (hR'.symm.trans (h1.symm.trans hS'))

/-- **Two supercritical components neither reaching the other**: on
`A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` at any strictly positive proper law whose doubling
probabilities exceed one half, the dead families are the empty one, each component alone and
both, and the tree system has exactly four fixed points in `[0, 1]^V`. -/
theorem indep_deadFamilies (a : Bool → ℝ) (h : ∀ R, 1 / 2 < a R ∧ a R < 1) :
    {F | indepSkel.IsDeadFamily (indepLaw a) F} = {∅, {{false}}, {{true}}, {{false}, {true}}} ∧
    {q : Bool → ℝ | Skeleton.IsTreeFixedPoint indepSkel (indepLaw a) q}.ncard = 4 := by
  have hp := indepLaw_positive a fun R => ⟨by linarith [(h R).1], (h R).2⟩
  have hq := indepLaw_proper a fun R => ⟨by linarith [(h R).1], (h R).2.le⟩
  have hs := indepSkel_supercritical a fun R => (h R).1
  refine ⟨deadFamilies_eq_of_independent_pair hs (indepSkel_not_reaches _ _ (by simp))
    (indepSkel_not_reaches _ _ (by simp)), ?_⟩
  exact ncard_treeFixedPoints_of_independent_pair indepSkel_productive hq hp hs (by simp)
    (indepSkel_not_reaches _ _ (by simp)) (indepSkel_not_reaches _ _ (by simp))

/-- The productions of the chain grammar: `A` (the rule `false`) has three, `B` (the rule `true`)
has two. -/
def ChainProd : Bool → Type
  | false => Fin 3
  | true => Fin 2

/-- The productions at each rule of the chain grammar form a finite type. -/
instance (R : Bool) : Fintype (ChainProd R) := by cases R <;> unfold ChainProd <;> infer_instance

/-- Each rule of the chain grammar has a production. -/
instance (R : Bool) : Nonempty (ChainProd R) := by cases R <;> unfold ChainProd <;> infer_instance

/-- Second grammar: `A → ⟨A⟩⟨A⟩ | ⟨A⟩⟨B⟩ | a` (productions `0, 1, 2` of the rule
`false`) and `B → ⟨B⟩⟨B⟩ | b` (productions `0, 1` of the rule `true`). -/
def chainSkel : Skeleton Bool where
  Production := ChainProd
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult := fun R => match R with
    | false => fun (p : Fin 3) S =>
        if p = 0 then (if S = false then 2 else 0) else if p = 1 then 1 else 0
    | true => fun (p : Fin 2) S => if p = 0 ∧ S = true then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law of `chainSkel` with `Q(A → ⟨A⟩⟨A⟩) = x`, `Q(A → ⟨A⟩⟨B⟩) = y`, `Q(B → ⟨B⟩⟨B⟩) = w`. -/
noncomputable def chainLaw (x y w : ℝ) : chainSkel.ProdFun := fun R => match R with
  | false => fun (p : Fin 3) => if p = 0 then x else if p = 1 then y else 1 - x - y
  | true => fun (p : Fin 2) => if p = 0 then w else 1 - w

theorem chainSkel_productive : chainSkel.Productive := fun R => by
  cases R
  · exact Skeleton.IsProductive.step (G := chainSkel) (2 : Fin 3) (fun S hS => absurd rfl hS)
  · exact Skeleton.IsProductive.step (G := chainSkel) (1 : Fin 2) (fun S hS => absurd rfl hS)

theorem chainSkel_refs_true {S : Bool} (h : Condensation.Refs chainSkel true S) : S = true := by
  obtain ⟨p, hp⟩ := h
  by_contra hne
  have : ∀ p : Fin 2, chainSkel.mult true p S = 0 := fun p => by simp [chainSkel, hne]
  exact hp (this p)

theorem chainSkel_reach_true {S : Bool}
    (h : Condensation.ReachByStep chainSkel true S) : S = true := by
  induction h with
  | single h => exact chainSkel_refs_true h
  | tail _ h ih => exact chainSkel_refs_true (ih ▸ h)

theorem chainSkel_reach_false_true : Condensation.ReachByStep chainSkel false true :=
  .single ⟨(1 : Fin 3), by simp [chainSkel]⟩

theorem chainSkel_reach_self_false : Condensation.ReachByStep chainSkel false false :=
  .single ⟨(0 : Fin 3), by simp [chainSkel]⟩

theorem chainSkel_component_false : Condensation.component chainSkel false = {false} := by
  ext S
  rw [Condensation.mem_component_iff]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · simp
    · cases S
      · simp
      · exact absurd (chainSkel_reach_true h) (by simp)
  · intro h; exact Or.inl (Finset.mem_singleton.1 h)

theorem chainSkel_component_true : Condensation.component chainSkel true = {true} := by
  ext S
  rw [Condensation.mem_component_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · simp
    · simp [chainSkel_reach_true h]
  · intro h; exact Or.inl (Finset.mem_singleton.1 h)

theorem chainSkel_meanMatrix_false (x y w : ℝ) :
    chainSkel.meanMatrix (chainLaw x y w) false false = 2 * x + y := by
  rw [Skeleton.meanMatrix_apply]
  exact (Fin.sum_univ_three (fun p : Fin 3 => chainLaw x y w false p *
    ((chainSkel.mult false p false : ℕ) : ℝ))).trans (by simp [chainLaw, chainSkel, mul_comm])

theorem chainSkel_meanMatrix_true (x y w : ℝ) :
    chainSkel.meanMatrix (chainLaw x y w) true true = 2 * w := by
  rw [Skeleton.meanMatrix_apply]
  exact (Fin.sum_univ_two (fun p : Fin 2 => chainLaw x y w true p *
    ((chainSkel.mult true p true : ℕ) : ℝ))).trans (by simp [chainLaw, chainSkel, mul_comm])

theorem chainLaw_proper (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (hw : 0 ≤ w)
    (hw1 : w ≤ 1) : chainSkel.IsProperLaw (chainLaw x y w) := by
  constructor
  · intro R; cases R
    · intro (p : Fin 3)
      change 0 ≤ (if p = 0 then x else if p = 1 then y else 1 - x - y)
      split_ifs <;> linarith
    · intro (p : Fin 2)
      change 0 ≤ (if p = 0 then w else 1 - w)
      split_ifs <;> linarith
  · intro R; cases R
    · exact (Fin.sum_univ_three (fun p : Fin 3 =>
        if p = 0 then x else if p = 1 then y else 1 - x - y)).trans (by simp)
    · exact (Fin.sum_univ_two (fun p : Fin 2 => if p = 0 then w else 1 - w)).trans (by simp)

theorem chainLaw_positive (x y w : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) (hw : 0 < w)
    (hw1 : w < 1) : chainSkel.IsPositiveLaw (chainLaw x y w) := by
  intro R; cases R
  · intro (p : Fin 3)
    change 0 < (if p = 0 then x else if p = 1 then y else 1 - x - y)
    split_ifs <;> linarith
  · intro (p : Fin 2)
    change 0 < (if p = 0 then w else 1 - w)
    split_ifs <;> linarith

theorem chainSkel_supercritical (x y w : ℝ) (hA : 1 < 2 * x + y) (hB : 1 / 2 < w)
    (C : Finset Bool) :
    chainSkel.IsSupercriticalComponent (chainLaw x y w) C ↔ C = {false} ∨ C = {true} := by
  constructor
  · rintro ⟨⟨R, rfl⟩, -⟩
    cases R
    · exact Or.inl chainSkel_component_false
    · exact Or.inr chainSkel_component_true
  · rintro (rfl | rfl)
    · refine ⟨⟨false, chainSkel_component_false⟩, ?_⟩
      rw [componentRadius_singleton, chainSkel_meanMatrix_false, abs_of_pos (by linarith)]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hA
    · refine ⟨⟨true, chainSkel_component_true⟩, ?_⟩
      rw [componentRadius_singleton, chainSkel_meanMatrix_true, abs_of_pos (by linarith)]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

theorem chainSkel_reaches : chainSkel.CompReaches {false} {true} :=
  ⟨by simp, false, by simp, true, by simp, chainSkel_reach_false_true⟩

theorem chainSkel_not_reaches : ¬ chainSkel.CompReaches {true} {false} := by
  rintro ⟨-, R', hR', S', hS', h⟩
  rw [Finset.mem_singleton] at hR' hS'
  subst hR' hS'
  exact absurd (chainSkel_reach_true h) (by simp)

/-- **The chain**: on `A → ⟨A⟩⟨A⟩ | ⟨A⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | b` at a strictly
positive proper law at which `A` and `B` are supercritical, the dead families are the empty one,
`{A}` and `{A, B}`; `{B}` is not one; the tree system has exactly three fixed points. -/
theorem chain_deadFamilies (x y w : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1)
    (hw : 1 / 2 < w) (hw1 : w < 1) (hA : 1 < 2 * x + y) :
    {F | chainSkel.IsDeadFamily (chainLaw x y w) F} = {∅, {{false}}, {{false}, {true}}} ∧
    ¬ chainSkel.IsDeadFamily (chainLaw x y w) {{true}} ∧
    {q : Bool → ℝ | Skeleton.IsTreeFixedPoint chainSkel (chainLaw x y w) q}.ncard = 3 := by
  have hs := chainSkel_supercritical x y w hA hw
  exact ⟨deadFamilies_eq_of_chain_pair hs chainSkel_reaches,
    not_isDeadFamily_second hs chainSkel_reaches,
    ncard_treeFixedPoints_of_chain_pair chainSkel_productive
      (chainLaw_proper x y w hx.le hy.le hxy.le (by linarith) hw1.le)
      (chainLaw_positive x y w hx hy hxy (by linarith) hw1) hs chainSkel_reaches⟩

end DeadFamilyWitness

end PricedGrammars
