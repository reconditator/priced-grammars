/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Pricing.HeightStartRowGraphWitness
public import PricedGrammars.StructureChange.ConstrainedStartRow
public import PricedGrammars.StructureChange.CounterAutomata
import Mathlib.Analysis.PSeries
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.StructureChange.ConstrainYieldWitness
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible

/-!
# The start row of the height automaton need not return to the base law

The grammar constrained by the height automaton with bound `K` starts with a fresh rule whose
productions pick an exact height `1, …, K` for the derivation; the law it draws is a mixture over
the heights, weighted by the start row. This file computes that start row on two one-rule grammars
at the unit charge, with the fresh start charged `1` and equal shares, and shows that it does not
tend to the base law as `K` grows.

* On `s → a | ⟨s⟩⟨s⟩` the copies of heights one and two have solved charges `1` and `3`, so for
  every `K ≥ 2` the start row puts at most `2/3` on height one, while the base law, whose expected
  charge is the golden ratio, puts `(1 + √5)/4` on `a`.
* On `s → a | ⟨s⟩` the copy of height `h + 1` has solved charge `h + 1`, so the start row is
  proportional to `1/(h + 2)` over the heights below the bound; the partial harmonic sums diverge,
  and the mass on every fixed height tends to zero.

## Main definitions

* `Skeleton.heightStartRowMass` — the mass the start row puts on one height, formed when the start
  derives in the constrained grammar.

The one-rule grammar `s → a | ⟨s⟩^r`, `HeightStartWitness.graph r`, is defined in
`PricedGrammars.Pricing.HeightStartRowGraphWitness`.

## Main results

* `TreeAutomaton.prodChargeFun_constrainedGrammar_some_eq`,
  `TreeAutomaton.prodChargeFun_constrainedGrammar_none_eq` — reading the production charge
  of a production of the constrained grammar through the copies it references, at
  a start that derives in the constrained grammar.
* `HeightStartWitness.branching_startMass_le`, `HeightStartWitness.branching_chart` — the start
  row on the branching grammar puts at most `2/3` on height one for every `K ≥ 2`; its base law
  puts `(1 + √5)/4` on the terminal production.
* `HeightStartWitness.linear_startMass_tendsto` — on the linear grammar the start row mass on every
  fixed height tends to zero along the bounds `K + 1`, at each of which the start derives.

## Modeling decisions

* **Local fixed-point readings.** The solved charges of the constrained grammar are never computed
  globally: at each copy that matters, every production has the same solved charge through it, and
  the fixed point of the charged operator reads the rule's solved charge off it.
* **One family of grammars.** Both grammars are `graph r` (`r = 2` branching, `r = 1` linear); the
  facts that do not depend on `r` are proved once.

## Scope

Apart from the four readings of the production charge in the constrained grammar,
which hold for every grammar under their hypotheses, this module is a witness: two hand-built
grammars showing that the start row of the height-constrained grammar need not return to the base
law as the bound grows; nothing else here is a result about every admissible grammar.

Two witnesses at the unit charge and equal shares, the fresh start charged `1`. Apart from the
four readings above, nothing is claimed about other grammars, charges or shares.

## Tags

tree automaton, height, start row, witness, golden ratio, harmonic series
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section Reading

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q]

/-- **The production charge at a copy of the constrained grammar** is its charge plus the values of
the copies of its child occurrences, for a value read through the copies of the product skeleton
with the fresh start. Here the constraint `𝒜` is not refused at the start `s`. -/
theorem TreeAutomaton.prodChargeFun_constrainedGrammar_some (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : (𝒜.constrainedGrammar s hs).ProdFun)
    (F : Option (Σ _ : V, Q) → ℝ) (x : Σ _ : V, Q)
    (h : some x ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨some x, h⟩) :
    (𝒜.constrainedGrammar s hs).prodChargeFun γ (fun y => F y.1)
        ⟨some x, h⟩ e =
      γ ⟨some x, h⟩ e + ∑ z : Σ S, Fin (G.mult x.1 e.1.1 S), F (some ⟨z.1, e.1.2 z⟩) := by
  rw [prodChargeFun_apply]
  congr 1
  exact YieldConstraintWitness.sum_constrainedGrammar_mult_mul_some 𝒜 s hs x h e F

/-- **The production charge of a fresh start production of the constrained grammar** is its charge
plus the value of the accepting copy of the start it references. Here the constraint `𝒜` is not
refused at the start `s`. -/
theorem TreeAutomaton.prodChargeFun_constrainedGrammar_none (𝒜 : G.TreeAutomaton Q) (s : V)
    (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : (𝒜.constrainedGrammar s hs).ProdFun)
    (F : Option (Σ _ : V, Q) → ℝ)
    (h : none ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨none, h⟩) :
    (𝒜.constrainedGrammar s hs).prodChargeFun γ (fun y => F y.1)
        ⟨none, h⟩ e =
      γ ⟨none, h⟩ e + F (some ⟨s, e.1⟩) := by
  rw [prodChargeFun_apply]
  congr 1
  exact YieldConstraintWitness.sum_constrainedGrammar_mult_mul_none 𝒜 s hs e F

/-- **The production charge at a copy of the constrained grammar**, at a vector on its rules: the
charge plus the values of the copies of the child occurrences, a copy outside the grammar read as
`0`. Here the constraint `𝒜` is not refused at the start `s`. -/
theorem TreeAutomaton.prodChargeFun_constrainedGrammar_some_eq (𝒜 :
    G.TreeAutomaton Q) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : (𝒜.constrainedGrammar s hs).ProdFun) (Γ : 𝒜.ConstrainedRule s hs → ℝ)
    (x : Σ _ : V, Q)
    (h : some x ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨some x, h⟩) :
    (𝒜.constrainedGrammar s hs).prodChargeFun γ Γ ⟨some x, h⟩ e =
      γ ⟨some x, h⟩ e + ∑ z : Σ S, Fin (G.mult x.1 e.1.1 S),
        if h' : some ⟨z.1, e.1.2 z⟩ ∈ (TreeAutomaton.productStart G Q s).keptReachSet
            (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
          then Γ ⟨_, h'⟩ else 0 := by
  have hΓ : Γ = fun y => (fun o => if h' : o ∈ (TreeAutomaton.productStart G Q s).keptReachSet
      (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
      then Γ ⟨o, h'⟩ else 0) y.1 := funext fun y => by dsimp only; rw [dif_pos y.2]
  conv_lhs => rw [hΓ]
  exact 𝒜.prodChargeFun_constrainedGrammar_some s hs γ
    (fun o => if h' : o ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs) then Γ ⟨o, h'⟩ else 0) x h e

/-- **The production charge of a fresh start production of the constrained grammar**, at a vector on
its rules: the charge plus the value of the referenced accepting copy of the start. Here the
constraint `𝒜` is not refused at the start `s`. -/
theorem TreeAutomaton.prodChargeFun_constrainedGrammar_none_eq (𝒜 :
    G.TreeAutomaton Q) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)
    (γ : (𝒜.constrainedGrammar s hs).ProdFun) (Γ : 𝒜.ConstrainedRule s hs → ℝ)
    (h : none ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (e : (𝒜.constrainedGrammar s hs).Production ⟨none, h⟩) :
    (𝒜.constrainedGrammar s hs).prodChargeFun γ Γ ⟨none, h⟩ e =
      γ ⟨none, h⟩ e + if h' : some ⟨s, e.1⟩ ∈
            (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
              (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
          then Γ ⟨_, h'⟩ else 0 := by
  have hΓ : Γ = fun y => (fun o => if h' : o ∈ (TreeAutomaton.productStart G Q s).keptReachSet
      (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)
      then Γ ⟨o, h'⟩ else 0) y.1 := funext fun y => by dsimp only; rw [dif_pos y.2]
  conv_lhs => rw [hΓ]
  exact 𝒜.prodChargeFun_constrainedGrammar_none s hs γ
    (fun o => if h' : o ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs) then Γ ⟨o, h'⟩ else 0) h e

end Reading

/-! ### The start row of the height automaton -/

/-- **The mass the height automaton's start row puts on one height**: the pricing output at the
fresh start of the constrained grammar of `heightAutomaton K`, at the charge carried
by copying (`liftedCharge s hs γ γ₀`, the fresh start charged `γ₀`) and at equal shares, summed
over the fresh start productions whose accepting index is `h` (the height `h + 1`). Formed when
the start derives in the constrained grammar (`hs`). -/
noncomputable def heightStartRowMass {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ : G.ProdFun) (γ₀ : ℝ) (K h : ℕ)
    (hs : ¬ (G.heightAutomaton K).IsConstrainRefused s) : ℝ :=
  ∑ e : ((G.heightAutomaton K).constrainedGrammar s hs).Production
      ((G.heightAutomaton K).constrainedStart s hs),
    if ((show Fin (K + 1) from e.1) : ℕ) = h then
      ((G.heightAutomaton K).constrainedGrammar s hs).chart
        ((G.heightAutomaton K).liftedCharge s hs γ γ₀)
        ((G.heightAutomaton K).constrainedGrammar s hs).equalShares
        ((G.heightAutomaton K).constrainedStart s hs) e
    else 0

end Skeleton

namespace HeightStartWitness

open Skeleton

/-- The terminal production has no child occurrence. -/
instance isEmpty_ref_zero (r : ℕ) (R : Fin 1) :
    IsEmpty (Σ S, Fin ((graph r).mult R (0 : Fin 2) S)) :=
  ⟨fun x => by have := x.2.isLt; simp at this⟩

/-- The recursive production has a child occurrence when `r ≥ 1`. -/
theorem nonempty_ref_one {r : ℕ} (hr : 1 ≤ r) (R : Fin 1) :
    Nonempty (Σ S, Fin ((graph r).mult R (1 : Fin 2) S)) :=
  ⟨⟨0, ⟨0, by simp; omega⟩⟩⟩

/-- **Every unsaturated copy of the rule derives within the transitions** of the height
automaton (the kept family of the constraint), when `r ≥ 1`. -/
theorem isMaskProductive_copy {r : ℕ} (hr : 1 ≤ r) (K : ℕ) :
    ∀ (j : ℕ) (hj : j < K),
      (TreeAutomaton.productStart (graph r) (Fin (K + 1)) 0).IsMaskProductive
        (((graph r).heightAutomaton K).constraintKept 0) (some ⟨0, ⟨j, by omega⟩⟩) := by
  intro j
  induction j with
  | zero =>
    intro hj
    refine .step (⟨(0 : Fin 2), isEmptyElim⟩ :
      (ReplicatingDuplication.replicateGraph (graph r) fun _ => Fin (K + 1)).Production
        ⟨0, ⟨0, by omega⟩⟩) ?_ fun S hS => ?_
    · refine ((graph r).heightAutomaton K).mem_transitionMask 0 _ 0 isEmptyElim |>.2 ?_
      apply Fin.ext
      rw [heightAutomaton_step_val]
      rw [Finset.univ_eq_empty, Finset.sup_empty]
      simp
    · obtain ⟨z, -⟩ := TreeAutomaton.exists_of_productStart_mult_ne_zero 0 _ hS
      exact isEmptyElim z
  | succ j ih =>
    intro hj
    refine .step (⟨(1 : Fin 2), fun _ => ⟨j, by omega⟩⟩ :
      (ReplicatingDuplication.replicateGraph (graph r) fun _ => Fin (K + 1)).Production
        ⟨0, ⟨j + 1, by omega⟩⟩) ?_ fun S hS => ?_
    · refine ((graph r).heightAutomaton K).mem_transitionMask 0 _ 1 _ |>.2 ?_
      apply Fin.ext
      rw [heightAutomaton_step_val]
      have hne := nonempty_ref_one hr 0
      rw [Finset.sup_const Finset.univ_nonempty]
      simp only
      omega
    · obtain ⟨z, rfl⟩ :=
        TreeAutomaton.exists_of_productStart_mult_ne_zero 0 _ hS
      have hz : z.1 = 0 := Subsingleton.elim _ _
      simp only [hz]
      exact ih (by omega)

/-- A fresh start production references the accepting copy of the start it names. -/
theorem eq_of_productStart_mult_none_ne_zero {K : ℕ} (r : ℕ)
    (q : (TreeAutomaton.productStart (graph r) (Fin (K + 1)) 0).Production none)
    {S : Option (Σ _ : Fin 1, Fin (K + 1))}
    (hS : (TreeAutomaton.productStart (graph r) (Fin (K + 1)) 0).mult none q S ≠ 0) :
    S = some ⟨0, q⟩ := by
  by_contra hne
  exact hS (if_neg hne)

/-- **The constraint by the height automaton is not refused** when `r ≥ 1` and `K ≥ 1`. -/
theorem not_isConstrainRefused {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0 := fun h =>
  h (.step (⟨0, by omega⟩ : Fin (K + 1)) ((mem_heightAutomaton_accepting K _).2 hK)
    fun S hS => by
      rw [eq_of_productStart_mult_none_ne_zero r _ hS]
      exact isMaskProductive_copy hr K 0 hK)

/-- **The fresh start production to the index `j`**, kept by the restriction along the
transitions. -/
noncomputable def startProduction {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (j : ℕ) (hj : j < K) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr (Nat.one_le_of_lt hj))).Production
      (((graph r).heightAutomaton K).constrainedStart 0
          (not_isConstrainRefused hr (Nat.one_le_of_lt hj))) :=
  ⟨⟨j, by omega⟩, (mem_keptProductiveMask _ _).2
    ⟨(mem_heightAutomaton_accepting K _).2 hj, fun S hS => by
      rw [eq_of_productStart_mult_none_ne_zero r _ hS]
      exact isMaskProductive_copy hr K j hj⟩⟩

/-- **A fresh start production is determined by its index.** Here the grammar is `s → a | ⟨s⟩^r`
with `r ≥ 1`, and its height constraint with bound `K` is not refused at the start. -/
theorem startProduction_eq {r : ℕ} (hr : 1 ≤ r) {K : ℕ}
    (hs : ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0)
    (e : (((graph r).heightAutomaton K).constrainedGrammar 0 hs).Production
      (((graph r).heightAutomaton K).constrainedStart 0 hs))
    (j : ℕ) (hj : j < K)
    (he : ((show Fin (K + 1) from e.1) : ℕ) = j) :
    e = startProduction hr j hj :=
  Subtype.ext (Fin.ext he)

/-- **Every unsaturated copy is kept**: the copy at the index `j < K` is reached from the fresh
start. Here `r ≥ 1`. -/
theorem mem_copy {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (j : ℕ) (hj : j < K) :
    some ⟨0, ⟨j, by omega⟩⟩ ∈
      (TreeAutomaton.productStart (graph r) (Fin (K + 1)) 0).keptReachSet
        (((graph r).heightAutomaton K).constraintKept 0) none
        (((graph r).heightAutomaton K).isMaskProductive_of_not_isConstrainRefused
          (not_isConstrainRefused hr (Nat.one_le_of_lt hj))) :=
  (mem_keptReachSet _ _ _).2 (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
    (startProduction hr j hj).1 (startProduction hr j hj).2 (by
      change (if _ = _ then 1 else 0 : ℕ) ≠ 0
      split_ifs with hx
      · exact one_ne_zero
      · exact absurd rfl hx))

/-- **The constrained grammar is productive** when `r ≥ 1` and
`K ≥ 1`. -/
theorem constrainedGrammar_productive {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).Productive :=
  (((graph r).heightAutomaton K).constrained_admissible 0).2 (not_isConstrainRefused hr hK) |>.1.2

/-- **The from-zero solves are a fixed point** at the lifted unit charge (fresh start charged `1`)
and equal shares. Here `r ≥ 1` and `K ≥ 1`. -/
theorem isNonnegFixedPoint {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).IsNonnegFixedPoint
      (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
          (graph r).unitCharge 1)
      (((graph r).heightAutomaton K).constrainedGrammar 0
          (not_isConstrainRefused hr hK)).equalShares
      ((((graph r).heightAutomaton K).constrainedGrammar 0
          (not_isConstrainRefused hr hK)).chargedLfp
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        (((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).equalShares) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp
    (((graph r).heightAutomaton K).isPositiveCharge_liftedCharge 0 (not_isConstrainRefused hr hK)
        (fun _ _ => one_pos) one_pos)
    isShareVector_equalShares.1 (constrainedGrammar_productive hr hK)

/-- A value read at a copy of index `j < K` through the copies of the product skeleton with the
fresh start is the value at the kept copy. Here `r ≥ 1` and the height constraint is not refused at
the rule. -/
theorem dite_copy_eq {r : ℕ} (hr : 1 ≤ r) {K : ℕ}
    (hs : ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0)
    (z : ((graph r).heightAutomaton K).ConstrainedRule 0 hs → ℝ) (x : Σ _ : Fin 1, Fin (K + 1))
    (j : ℕ) (hj : j < K) (hx : (x.2 : ℕ) = j) :
    (if h' : some x ∈ (TreeAutomaton.productStart (graph r) (Fin (K + 1)) 0).keptReachSet
        (((graph r).heightAutomaton K).constraintKept 0) none
        (((graph r).heightAutomaton K).isMaskProductive_of_not_isConstrainRefused hs)
      then z ⟨_, h'⟩ else 0) = z ⟨_, mem_copy hr j hj⟩ := by
  obtain ⟨u, v⟩ := x
  obtain rfl : u = 0 := Subsingleton.elim _ _
  subst hx
  exact dif_pos _

/-- **The copy of height one has solved charge `1`**: its only productions are terminal. The charge
is the unit charge with the fresh start charged `1`, and the shares are equal. Here `r ≥ 1` and
`K ≥ 1`. -/
theorem chargedLfp_copy_zero {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).chargedLfp
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        (((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).equalShares
        ⟨_, mem_copy hr 0 hK⟩ = 1 := by
  refine eq_of_forall_prodChargeFun_eq ((isNonnegFixedPoint hr hK).2
      _) isShareVector_equalShares
    fun e => ?_
  rw [TreeAutomaton.prodChargeFun_constrainedGrammar_some_eq]
  have hstep := (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 e.2).1).2
  have hemp : IsEmpty (Σ S, Fin ((graph r).mult 0 e.1.1 S)) :=
    ⟨fun z => Nat.not_lt_zero _ (heightAutomaton_step_lt hstep (by simp only; omega) z)⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

/-- **The copy of height two has solved charge `1 + r`**: its only productions are the recursive one
with every child at height one. The charge is the unit charge with the fresh start charged `1`, and
the shares are equal. Here `r ≥ 1` and `K ≥ 2`. -/
theorem chargedLfp_copy_one {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 2 ≤ K) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr (le_trans one_le_two hK))).chargedLfp
        (((graph r).heightAutomaton K).liftedCharge 0
            (not_isConstrainRefused hr (le_trans one_le_two hK)) (graph r).unitCharge 1)
        (((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr (le_trans one_le_two hK))).equalShares
        ⟨_, mem_copy hr 1 hK⟩ = 1 + r := by
  refine eq_of_forall_prodChargeFun_eq ((isNonnegFixedPoint hr (by omega)).2 _)
    isShareVector_equalShares fun e => ?_
  rw [TreeAutomaton.prodChargeFun_constrainedGrammar_some_eq]
  have hstep := (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 e.2).1).2
  have hlt : ∀ z, ((e.1.2 z : Fin (K + 1)) : ℕ) = 0 := fun z => by
    have := heightAutomaton_step_lt hstep (by simp only; omega) z
    simp only at this
    omega
  have hK0 : 0 < K := lt_of_lt_of_le two_pos hK
  rw [Finset.sum_congr rfl fun z _ => dite_copy_eq hr _ _ _ 0 hK0 (hlt z),
    chargedLfp_copy_zero hr hK0]
  obtain ⟨z0, -⟩ := exists_heightAutomaton_step_eq hstep (by simp only; omega) (j := 0) rfl
  have hp : (e.1.1 : Fin 2).val = 1 := by
    by_contra hne
    have := z0.2.isLt
    simp [hne] at this
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
  simp [hp]
  rfl

/-- On the linear witness a production has at most one child occurrence. -/
instance subsingleton_ref_linear (R : Fin 1) (p : Fin 2) :
    Subsingleton (Σ S, Fin ((graph 1).mult R p S)) :=
  ⟨fun ⟨S, i⟩ ⟨T, k⟩ => by
    obtain rfl : S = T := Subsingleton.elim _ _
    have hi := i.isLt
    have hk := k.isLt
    have hm : (graph 1).mult R p S ≤ 1 := by
      change (if p.val = 1 then 1 else 0) ≤ 1
      split_ifs <;> omega
    obtain rfl : i = k := Fin.ext (by omega)
    rfl⟩

/-- **On the linear witness the copy of height `j + 1` has solved charge `j + 1`**, for `j < K`. The
charge is the unit charge with the fresh start charged `1`, and the shares are equal. -/
theorem chargedLfp_copy_linear {K : ℕ} :
    ∀ (j : ℕ) (hj : j < K),
      (((graph 1).heightAutomaton K).constrainedGrammar 0
          (not_isConstrainRefused le_rfl (Nat.one_le_of_lt hj))).chargedLfp
        (((graph 1).heightAutomaton K).liftedCharge 0
            (not_isConstrainRefused le_rfl (Nat.one_le_of_lt hj)) (graph 1).unitCharge 1)
        (((graph 1).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused le_rfl (Nat.one_le_of_lt hj))).equalShares
        ⟨_, mem_copy le_rfl j hj⟩ = j + 1 := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [chargedLfp_copy_zero le_rfl hj]
    norm_num
  | succ j ih =>
    intro hj
    refine eq_of_forall_prodChargeFun_eq ((isNonnegFixedPoint le_rfl (by omega)).2 _)
      isShareVector_equalShares fun e => ?_
    rw [TreeAutomaton.prodChargeFun_constrainedGrammar_some_eq]
    have hstep := (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 e.2).1).2
    obtain ⟨z0, hz0⟩ := exists_heightAutomaton_step_eq hstep (by simp only; omega) (j := j) rfl
    rw [Fintype.sum_subsingleton _ z0, dite_copy_eq le_rfl _ _ _ j (by omega) hz0,
      ih (by omega)]
    change (1 : ℝ) + (j + 1) = ((j + 1 : ℕ) : ℝ) + 1
    push_cast
    ring

/-- Every fresh start production names an unsaturated index. Here the grammar is `s → a | ⟨s⟩^r` and
its height constraint with bound `K` is not refused at the start. -/
theorem idx_lt {r : ℕ} {K : ℕ}
    (hs : ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0)
    (e : (((graph r).heightAutomaton K).constrainedGrammar 0 hs).Production
      (((graph r).heightAutomaton K).constrainedStart 0 hs)) :
    ((show Fin (K + 1) from e.1) : ℕ) < K :=
  (mem_heightAutomaton_accepting K _).1 ((mem_keptProductiveMask _ _).1 e.2).1

/-- **A fresh start production weighs one more than the solved charge of the copy it references.**
The charge is the unit charge with the fresh start charged `1`, and the shares are equal. Here
`r ≥ 1` and the height constraint is not refused at the rule. -/
theorem prodChargeFun_start {r : ℕ} (hr : 1 ≤ r) {K : ℕ}
    (hs : ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0)
    (e : (((graph r).heightAutomaton K).constrainedGrammar 0 hs).Production
      (((graph r).heightAutomaton K).constrainedStart 0 hs)) :
    (((graph r).heightAutomaton K).constrainedGrammar 0 hs).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0 hs (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0 hs).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0 hs (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              hs).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0 hs) e =
      1 + (((graph r).heightAutomaton K).constrainedGrammar 0 hs).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0 hs (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              hs).equalShares
          ⟨_, mem_copy hr _ (idx_lt hs e)⟩ := by
  exact (TreeAutomaton.prodChargeFun_constrainedGrammar_none_eq _ 0 hs _ _
    (((graph r).heightAutomaton K).constrainedStart 0 hs).2 e).trans
    (congrArg (1 + ·) (dite_copy_eq hr hs _ _ _ (idx_lt hs e) rfl))

/-- **The start row at equal shares** puts on a fresh start production the inverse of the solved
charge through it, normalized over the start row. The charge is the unit charge with the fresh start
charged `1`, and the shares are equal. Here `r ≥ 1` and `K ≥ 1`. -/
theorem chart_start {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K)
    (e : (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).Production
      (((graph r).heightAutomaton K).constrainedStart 0
          (not_isConstrainRefused hr hK))) :
    (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).chart
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        (((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).equalShares
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr hK)) e =
      ((((graph r).heightAutomaton K).constrainedGrammar 0
          (not_isConstrainRefused hr hK)).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
              (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              (not_isConstrainRefused hr hK)).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr hK))
        e)⁻¹ /
        ∑ q, ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
              (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              (not_isConstrainRefused hr hK)).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr hK))
        q)⁻¹ := by
  rw [chart_eq, pricingOutput_eq_div_sum ((isNonnegFixedPoint hr hK).2 _)]
  have h1 : ∀ q, (((graph r).heightAutomaton K).constrainedGrammar 0
      (not_isConstrainRefused hr hK)).equalShares
      (((graph r).heightAutomaton K).constrainedStart 0
          (not_isConstrainRefused hr hK)) q =
        1 := fun _ => rfl
  simp only [h1, one_mul]

/-- **Every fresh start production weighs at least `1`.** The charge is the unit charge with the
fresh start charged `1`, and the shares are equal. Here `r ≥ 1` and `K ≥ 1`. -/
theorem one_le_prodChargeFun_start {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K)
    (e : (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).Production
      (((graph r).heightAutomaton K).constrainedStart 0
          (not_isConstrainRefused hr hK))) :
    1 ≤ (((graph r).heightAutomaton K).constrainedGrammar 0
        (not_isConstrainRefused hr hK)).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
            (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr hK)).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
              (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              (not_isConstrainRefused hr hK)).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr hK))
        e :=
  charge_le_prodChargeFun_of_nonneg
    (γ := ((graph r).heightAutomaton K).liftedCharge 0 (not_isConstrainRefused hr hK)
        (graph r).unitCharge 1)
    (isNonnegFixedPoint hr hK).1 e

/-- **The start row mass on one height is the normalized inverse solved charge through its
production**, when that height is unsaturated. The charge is the unit charge with the fresh start
charged `1`, and the shares are equal. Here `r ≥ 1`. -/
theorem heightStartRowMass_eq {r : ℕ} (hr : 1 ≤ r) {K : ℕ} (h : ℕ) (hh : h < K) :
    heightStartRowMass (graph r) 0 (graph r).unitCharge 1 K h
        (not_isConstrainRefused hr (Nat.one_le_of_lt hh)) =
      ((((graph r).heightAutomaton K).constrainedGrammar 0
          (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh))
            (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0
              (not_isConstrainRefused hr (Nat.one_le_of_lt hh))
              (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh)))
        (startProduction hr h hh))⁻¹ /
        ∑ q, ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).prodChargeFun
        (((graph r).heightAutomaton K).liftedCharge 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh))
            (graph r).unitCharge 1)
        ((((graph r).heightAutomaton K).constrainedGrammar 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).chargedLfp
          (((graph r).heightAutomaton K).liftedCharge 0
              (not_isConstrainRefused hr (Nat.one_le_of_lt hh))
              (graph r).unitCharge 1)
          (((graph r).heightAutomaton K).constrainedGrammar 0
              (not_isConstrainRefused hr (Nat.one_le_of_lt hh))).equalShares)
        (((graph r).heightAutomaton K).constrainedStart 0
            (not_isConstrainRefused hr (Nat.one_le_of_lt hh)))
        q)⁻¹ := by
  unfold heightStartRowMass
  rw [Finset.sum_eq_single (startProduction hr h hh)]
  · exact (if_pos rfl).trans (chart_start hr (by omega) _)
  · intro b _ hb
    exact if_neg fun hbh => hb (startProduction_eq hr _ b h hh hbh)
  · exact fun hn => absurd (Finset.mem_univ _) hn

/-- **On the branching witness the start row puts at most `2/3` on height one**, for every `K ≥ 2`:
the copies of heights one and two have solved charges `1` and `3`, so the start rule's productions
to them have solved charges `2` and `4` through them. The charge is the unit charge with the fresh
start charged `1`, and the shares are equal. -/
theorem branching_startMass_le (K : ℕ) (hK : 2 ≤ K) :
    heightStartRowMass (graph 2) 0 (graph 2).unitCharge 1 K 0
      (not_isConstrainRefused one_le_two (le_trans one_le_two hK)) ≤ 2 / 3 := by
  have hr : 1 ≤ 2 := by norm_num
  have hs : ¬ ((graph 2).heightAutomaton K).IsConstrainRefused 0 :=
    not_isConstrainRefused one_le_two (le_trans one_le_two hK)
  rw [heightStartRowMass_eq hr 0 (by omega)]
  have hw0 := prodChargeFun_start hr hs (startProduction hr 0 (by omega : 0 < K))
  have hw1 := prodChargeFun_start hr hs (startProduction hr 1 (by omega : 1 < K))
  rw [show (⟨_, mem_copy hr _ (idx_lt hs (startProduction hr 0 (by omega : 0 < K)))⟩ :
      ((graph 2).heightAutomaton K).ConstrainedRule 0 hs) =
        ⟨_, mem_copy hr 0 (by omega)⟩ from rfl, chargedLfp_copy_zero hr (by omega)] at hw0
  rw [show (⟨_, mem_copy hr _ (idx_lt hs (startProduction hr 1 (by omega : 1 < K)))⟩ :
      ((graph 2).heightAutomaton K).ConstrainedRule 0 hs) =
        ⟨_, mem_copy hr 1 hK⟩ from rfl, chargedLfp_copy_one hr hK] at hw1
  have hne : startProduction hr 0 (by omega : 0 < K) ≠ startProduction hr 1 (by omega : 1 < K)
      := fun h => by
    have := congrArg (fun e : (((graph 2).heightAutomaton K).constrainedGrammar 0 hs).Production
        (((graph 2).heightAutomaton K).constrainedStart 0 hs) =>
          ((show Fin (K + 1) from e.1) : ℕ)) h
    exact zero_ne_one (α := ℕ) this
  have hD := Finset.add_le_sum (f := fun q =>
      ((((graph 2).heightAutomaton K).constrainedGrammar 0 hs).prodChargeFun
        (((graph 2).heightAutomaton K).liftedCharge 0 hs (graph 2).unitCharge 1)
        ((((graph 2).heightAutomaton K).constrainedGrammar 0 hs).chargedLfp
          (((graph 2).heightAutomaton K).liftedCharge 0 hs (graph 2).unitCharge 1)
          (((graph 2).heightAutomaton K).constrainedGrammar 0 hs).equalShares)
        (((graph 2).heightAutomaton K).constrainedStart 0 hs) q)⁻¹)
    (fun q _ => inv_nonneg.2 (zero_le_one.trans (one_le_prodChargeFun_start hr (by omega) q)))
    (Finset.mem_univ _) (Finset.mem_univ _) hne
  rw [hw0, hw1] at hD
  rw [hw0]
  have h3 : (3 : ℝ) / 4 ≤ ∑ q,
      ((((graph 2).heightAutomaton K).constrainedGrammar 0 hs).prodChargeFun
        (((graph 2).heightAutomaton K).liftedCharge 0 hs (graph 2).unitCharge 1)
        ((((graph 2).heightAutomaton K).constrainedGrammar 0 hs).chargedLfp
          (((graph 2).heightAutomaton K).liftedCharge 0 hs (graph 2).unitCharge 1)
          (((graph 2).heightAutomaton K).constrainedGrammar 0 hs).equalShares)
        (((graph 2).heightAutomaton K).constrainedStart 0 hs) q)⁻¹ := by
    refine le_trans (le_of_eq ?_) hD
    norm_num
  calc (1 + (1 : ℝ))⁻¹ / _ ≤ (1 + (1 : ℝ))⁻¹ / (3 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    _ = 2 / 3 := by norm_num

/-! ### The base law of the branching witness -/

/-- The production charges of the productions of the witness at the unit charge and a constant
state. -/
theorem prodCharge_graph (r : ℕ) (w : ℝ) (R : Fin 1) (p : Fin 2) :
    (graph r).prodCharge (graph r).unitCharge (fun _ => w) (R := R) p =
      1 + (if p.val = 1 then (r : ℝ) else 0) * w := by
  simp only [prodCharge, unitCharge, Fin.sum_univ_one]
  split_ifs <;> simp

/-- **The base solved charge of the branching witness is the golden ratio** `(1 + √5)/2`, at the
unit charge and equal shares: it solves `Γ̄² = Γ̄ + 1`. -/
theorem branching_chargedLfp :
    (graph 2).chargedLfp (graph 2).unitCharge (graph 2).equalShares =
      fun _ => BranchingDivergence.goldenSolvedCharge := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    (fun _ _ => one_pos) ⟨fun _ => BranchingDivergence.goldenSolvedCharge_pos.le, fun R => ?_⟩
  have hn : (graph 2).n R = 2 := Fintype.card_fin 2
  rw [chargedPhiAtShares, hn]
  change ((2 : ℕ) : ℝ) / ∑ p : Fin 2, 1 * ((graph 2).prodCharge (graph 2).unitCharge
    (fun _ => BranchingDivergence.goldenSolvedCharge) (R :=
        R) p)⁻¹ = BranchingDivergence.goldenSolvedCharge
  rw [Fin.sum_univ_two, prodCharge_graph, prodCharge_graph]
  have hφ := BranchingDivergence.goldenSolvedCharge_sq
  have hpos := BranchingDivergence.goldenSolvedCharge_pos
  simp only [Fin.val_zero, Fin.val_one, zero_ne_one, if_false, if_true, zero_mul, add_zero,
    inv_one, one_mul]
  have h1 : (0 : ℝ) < 1 + 2 * BranchingDivergence.goldenSolvedCharge := by linarith
  have hD : (0 : ℝ) < 1 + (1 + 2 * BranchingDivergence.goldenSolvedCharge)⁻¹ := by positivity
  push_cast
  rw [div_eq_iff hD.ne']
  field_simp
  nlinarith [hφ]

/-- **The base law of the branching witness puts `(1 + √5)/4` on the terminal production**, at the
unit charge and equal shares. -/
theorem branching_chart :
    (graph 2).chart (graph 2).unitCharge (graph 2).equalShares 0 (0 : Fin 2) =
      (1 + Real.sqrt 5) / 4 := by
  rw [chart_eq, pricingOutput_apply, branching_chargedLfp, prodCharge_graph]
  have hn : (graph 2).n 0 = 2 := Fintype.card_fin 2
  rw [hn]
  simp only [equalShares, unitCharge, Fin.val_zero, zero_ne_one, if_false, zero_mul, add_zero,
    BranchingDivergence.goldenSolvedCharge]
  norm_num
  ring

/-! ### The linear witness -/

/-- **The fresh start productions are the unsaturated indices.** Here `r ≥ 1`. -/
noncomputable def startProductionEquiv {r : ℕ} (hr : 1 ≤ r) {K : ℕ}
    (hs : ¬ ((graph r).heightAutomaton K).IsConstrainRefused 0) :
    (((graph r).heightAutomaton K).constrainedGrammar 0 hs).Production
      (((graph r).heightAutomaton K).constrainedStart 0 hs) ≃
      Fin K where
  toFun e := ⟨_, idx_lt hs e⟩
  invFun j := startProduction hr j j.2
  left_inv e := (startProduction_eq hr hs e _ _ rfl).symm
  right_inv _ := rfl

/-- **On the linear witness a fresh start production weighs its index plus `2`.** The charge is the
unit charge with the fresh start charged `1`, and the shares are equal. -/
theorem linear_prodChargeFun_start {K : ℕ}
    (hs : ¬ ((graph 1).heightAutomaton K).IsConstrainRefused 0)
    (e : (((graph 1).heightAutomaton K).constrainedGrammar 0 hs).Production
      (((graph 1).heightAutomaton K).constrainedStart 0 hs)) :
    (((graph 1).heightAutomaton K).constrainedGrammar 0 hs).prodChargeFun
        (((graph 1).heightAutomaton K).liftedCharge 0 hs (graph 1).unitCharge 1)
        ((((graph 1).heightAutomaton K).constrainedGrammar 0 hs).chargedLfp
          (((graph 1).heightAutomaton K).liftedCharge 0 hs (graph 1).unitCharge 1)
          (((graph 1).heightAutomaton K).constrainedGrammar 0
              hs).equalShares)
        (((graph 1).heightAutomaton K).constrainedStart 0 hs) e =
      ((startProductionEquiv le_rfl hs e : ℕ) : ℝ) + 2 := by
  rw [prodChargeFun_start le_rfl hs, chargedLfp_copy_linear _ (idx_lt hs e)]
  change (1 : ℝ) + (((show Fin (K + 1) from e.1) : ℕ) + 1) =
    (((show Fin (K + 1) from e.1) : ℕ) : ℝ) + 2
  ring

/-- **The linear start row mass on an unsaturated height**: `1/(h + 2)` over the partial harmonic
sum `Σ_{j < K} 1/(j + 2)`. The charge is the unit charge with the fresh start charged `1`, and the
shares are equal. -/
theorem linear_startMass_eq {K : ℕ} (h : ℕ) (hh : h < K) :
    heightStartRowMass (graph 1) 0 (graph 1).unitCharge 1 K h
        (not_isConstrainRefused le_rfl (Nat.one_le_of_lt hh)) =
      ((h : ℝ) + 2)⁻¹ / ∑ j ∈ Finset.range K, ((j : ℝ) + 2)⁻¹ := by
  rw [heightStartRowMass_eq le_rfl h hh, linear_prodChargeFun_start,
    Fintype.sum_equiv (startProductionEquiv le_rfl _) _ (fun j : Fin K => ((j : ℝ) + 2)⁻¹)
      fun e => by rw [linear_prodChargeFun_start],
    Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 2)⁻¹) K]
  rfl

/-- The partial sums `Σ_{j < K} 1/(j + 2)` grow without bound. -/
theorem tendsto_sum_inv_add_two :
    Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, ((j : ℝ) + 2)⁻¹) atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-1)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1))
  refine h.congr fun K => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_range_succ']
  push_cast
  simp only [one_div, zero_add, inv_one]
  ring_nf

/-- **On the linear witness the start row mass on every fixed height tends to zero** as the bound
grows: the start row is proportional to `1/(h + 2)` over the unsaturated heights, and the partial
harmonic sums diverge. The sequence runs over the bounds `K + 1`, at each of which the start derives
in the constrained grammar. The charge is the unit charge with the fresh start charged `1`, and the
shares are equal. -/
theorem linear_startMass_tendsto (h : ℕ) :
    Tendsto (fun K : ℕ => heightStartRowMass (graph 1) 0 (graph 1).unitCharge 1 (K + 1) h
      (not_isConstrainRefused le_rfl (Nat.le_add_left 1 K))) atTop (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := ((h : ℝ) + 2)⁻¹)).div_atTop
    tendsto_sum_inv_add_two).comp (tendsto_add_atTop_nat 1)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop h] with K hK
  exact (linear_startMass_eq h (Nat.lt_succ_of_lt hK)).symm

end HeightStartWitness

end PricedGrammars
