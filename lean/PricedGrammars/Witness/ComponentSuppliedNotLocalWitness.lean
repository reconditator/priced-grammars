/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ComponentSupplied.LocalFamilyTicket

/-!
# A component-supplied family that is not local

The family that charges every production of a skeleton the number of its rules is positive on every
production, and it has a component supply, since a charge that ignores the solved charges below is a
constant function of them. It is not local: adding a rule that no production references changes the
charge of a rule whose reachable sub-skeleton is unchanged.

## Main definitions

* `ComponentSuppliedNotLocalWitness.family` — the family that charges the number of rules.
* `ComponentSuppliedNotLocalWitness.terminalSkeleton` — on `n` rules, each with one production that
  references no rule.

## Main results

* `ComponentSuppliedNotLocalWitness.componentSupplied_not_isLocal` — the family has the skeleton
  ticket and a component supply on every type of rules, and is not local.

## Modeling decisions

The component supply is the constant supplier at equal shares. Locality fails between
`terminalSkeleton 1` and `terminalSkeleton 2`, whose rules `0` agree.

## Scope

One family. Which component supplies give local families is not treated.

## Tags

witness, cost family, component supply, locality
-/

@[expose] public section

namespace PricedGrammars

namespace ComponentSuppliedNotLocalWitness

universe u

/-- The family that charges every production the number of rules of its skeleton. -/
noncomputable def family : UniformCostFamily.{u} where
  family V _ _ := { charge := fun _ _ _ => (Fintype.card V : ℝ) }

/-- On `n` rules, each rule has one production, which references no rule. -/
def terminalSkeleton (n : ℕ) : Skeleton (Fin n) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ _ := 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every rule of `terminalSkeleton n` is productive. -/
theorem productive_terminalSkeleton (n : ℕ) : (terminalSkeleton n).Productive := fun R =>
  Skeleton.IsProductive.step (G := terminalSkeleton n) (R := R) () fun _ hS => absurd rfl hS

/-- In `terminalSkeleton n` a rule reaches itself only. -/
theorem eq_of_reach {n : ℕ} {R S : Fin n} (h : (terminalSkeleton n).Reach R S) : S = R := by
  induction h with
  | refl => rfl
  | step _ _ _ hm _ => exact absurd rfl hm

/-- The rules `0` of the skeletons on one and on two rules agree. -/
def agreement : (terminalSkeleton 1).ReachAgreement (terminalSkeleton 2) 0 0 where
  ruleEquiv :=
    { toFun := fun _ => (terminalSkeleton 2).reachRoot 0
      invFun := fun _ => (terminalSkeleton 1).reachRoot 0
      left_inv := fun S => Subtype.ext (eq_of_reach S.2).symm
      right_inv := fun S => Subtype.ext (eq_of_reach S.2).symm }
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- The family has a component supply on every type of rules: the constant supplier at equal
shares. -/
noncomputable def componentSupply (V : Type u) [Fintype V] [DecidableEq V] :
    ((family.{u}).family V).ComponentSupply where
  shares G := G.equalShares
  shares_isShareVector _ := Skeleton.isShareVector_equalShares
  supply _ _ _ _ := (Fintype.card V : ℝ)
  readsBelow _ _ _ _ _ _ := rfl
  charge_eq _ := rfl

/-- **Being component-supplied does not make a family local.** The family that charges the number of
rules is positive on every active production of every skeleton, has a component supply on every type
of rules, and is not local. -/
theorem componentSupplied_not_isLocal :
    (∀ (V : Type) [Fintype V] [DecidableEq V], ((family.{0}).family V).HasSkeletonTicket ∧
      Nonempty ((family.{0}).family V).ComponentSupply) ∧ ¬ (family.{0}).IsLocal := by
  refine ⟨fun V _ _ => ⟨fun G s _ _ R _ p => ?_, ⟨componentSupply V⟩⟩, fun h => ?_⟩
  · have : Nonempty V := ⟨R⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  · have h1 := h (Fin 1) (Fin 2) (terminalSkeleton 1) (terminalSkeleton 2)
      (productive_terminalSkeleton 1) (productive_terminalSkeleton 2) 0 0 agreement ()
    norm_num [family] at h1

end ComponentSuppliedNotLocalWitness

end PricedGrammars
