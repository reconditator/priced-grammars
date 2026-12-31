/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstraintProduct

/-!
# The finite replicating duplication with a fresh start as the countable rooted labelled copy

Let `G` be a finite skeleton, `Φ R` a finite nonempty value set at every rule and `s`
a start. The finite library builds the labelled copy as the replicating duplication of `G` by `Φ`
(`ReplicatingDuplication.replicateGraph`) with a fresh start whose production `a` references the
copy `⟨s, a⟩` once (`Skeleton.addStart`); the countable library builds the rooted labelled copy
of the countable skeleton of `G` (`CountableSkeleton.LabeledCopy.rootedCopy`). This module proves
that the two are the same object: read as a countable skeleton, the finite one is isomorphic to
the countable one on the same rules. A finite tree automaton is then a transition on the countable
copy, with the same state at every derivation, and the countable masked table of that transition
is the finite transition mask.

## Main definitions

* `ReplicatingDuplication.toCountableValueTupleEquiv` — the value tuples on the two reference types.
* `ReplicatingDuplication.toRootedCopyProductionEquiv` — the productions of the two copies.
* `ReplicatingDuplication.toRootedCopyIso` — the isomorphism of the two copies.
* `Skeleton.TreeAutomaton.toCountableStep` — a finite automaton's transition on the countable
  skeleton.

## Main results

* `ReplicatingDuplication.copyMultOf_toRootedCopyProductionEquiv` — corresponding productions
  have the same references.
* `ReplicatingDuplication.toRootedCopyIso_productionEquiv_none`,
  `ReplicatingDuplication.toRootedCopyIso_productionEquiv_some` — what the isomorphism does.
* `Skeleton.TreeAutomaton.evalState_toCountable` — the state of a derivation
  is the countable state of the countable derivation.
* `Skeleton.TreeAutomaton.maskedTable_toRootedCopyIso_some`,
  `Skeleton.TreeAutomaton.maskedTable_toRootedCopyIso_none` — the countable masked table of the
  transition, at the image of a replicated production, is the row value on the transition mask
  and `0` off it; at a root production it is the start weight; any row function and start weight.

## Modeling decisions

* **Hypotheses where both sides speak.** The finite value sets carry
  `Fintype` and `DecidableEq`; they are countable, as the countable copy assumes.
* **References.** The finite copy indexes the child occurrences of `p` by `Σ S, Fin (c_p(S))` over
  all rules, the countable copy by the same pairs with `S` in the support of the reference multiset;
  the two index types are matched by `Skeleton.toCountableRefEquiv`, which keeps every occurrence.
* **Root productions.** The finite fresh start has the productions `Φ s`; the countable root has
  `Φ s` lifted to the universe of the replicated productions; the isomorphism is `ULift.up`.
* **Masks against tables.** The finite constrained grammar deletes the productions off the
  transition mask and the start productions at non-accepting states; the countable copy keeps
  them and gives them the weight `0` in the masked table. The bridge is stated as that reading.

## Scope

The isomorphism is stated at nonempty value sets (`[∀ R, Nonempty (Φ R)]`); elsewhere the
finite theorems stay on the finite road. The finite constrained grammar
`TreeAutomaton.constrainedGrammar` (the restriction to the productive part of the constraint
before pruning) is not identified here with the live part of the countable masked table. Both
proofs of every fact about the two copies stand; this module joins the objects. One finite
theorem is recorded as an `example` read through the countable state:
`TreeAutomaton.evalState_isSome`.

## Tags

labelled copy, replicating duplication, fresh start, rooted labelled copy, tree automaton, masked
table, finite skeleton, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace ReplicatingDuplication

open CountableSkeleton Skeleton

variable {V : Type} [Fintype V] {G : Skeleton V} (Φ : V → Type)

/-- **The value tuples of a production on the countable skeleton**: a value at every occurrence
of the finite skeleton is a value at every reference of the countable one. -/
def toCountableValueTupleEquiv {R : V} (p : G.Production R) :
    ValueTuple G Φ p ≃ LabeledCopy.ValueTuple (G.toCountableSkeleton) Φ p where
  toFun c z := c ⟨z.1.1, z.2⟩
  invFun c x := c (G.toCountableRefEquiv p x)
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq V] [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]

/-- **The productions of the duplication with a fresh start against those of the rooted labelled
copy**: a start value at the root, and a replicated production `⟨p, c⟩` with its value tuple read
on the references of the countable skeleton. -/
def toRootedCopyProductionEquiv [∀ R, Nonempty (Φ R)] (s : V) :
    ∀ x, ((replicateGraph G Φ).addStart fun a : Φ s => (⟨s, a⟩ : Σ R, Φ R)).Production x ≃
      LabeledCopy.CopyProduction (G.toCountableSkeleton) Φ s x
  | none => Equiv.ulift.symm
  | some _ => Equiv.sigmaCongrRight fun p => toCountableValueTupleEquiv Φ p

open Classical in
/-- **The reference multisets agree**: the reference multiset of the image in the rooted labelled
copy of a production of the duplication with a fresh start counts its references. -/
theorem copyMultOf_toRootedCopyProductionEquiv [∀ R, Nonempty (Φ R)] (s : V)
    (x : Option (Σ R : V, Φ R))
    (e : ((replicateGraph G Φ).addStart fun a : Φ s => (⟨s, a⟩ : Σ R, Φ R)).Production x)
    (y : Option (Σ R : V, Φ R)) :
    (LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).mult x
        (toRootedCopyProductionEquiv Φ s x e) y =
      ((replicateGraph G Φ).addStart fun a : Φ s => (⟨s, a⟩ : Σ R, Φ R)).mult x e y := by
  cases x with
  | none =>
    change (Finsupp.single (some ⟨s, e⟩) 1 : Option (Σ R : V, Φ R) →₀ ℕ) y =
      if y = some ⟨s, e⟩ then 1 else 0
    rw [Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  | some x =>
    obtain ⟨R, j⟩ := x
    obtain ⟨p, c⟩ := e
    change LabeledCopy.copyMult (G.toCountableSkeleton) Φ
      (⟨p, toCountableValueTupleEquiv Φ p c⟩ : LabeledCopy.ReplicatedProduction _ Φ R) y = _
    rw [LabeledCopy.copyMult_apply]
    cases y with
    | none =>
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ => ?_)
      exact Option.some_ne_none _
    | some y =>
      obtain ⟨S, k⟩ := y
      change _ = (replicateGraph G Φ).mult ⟨R, j⟩ ⟨p, c⟩ ⟨S, k⟩
      rw [replicateGraph_mult, ← card_labelFiber, ← Fintype.card_subtype]
      exact Fintype.card_congr ((G.toCountableRefEquiv p).symm.subtypeEquiv
        fun _ => Option.some_inj)

/-- **The finite labelled copy is the countable rooted labelled copy**: on a finite skeleton with
finite nonempty value sets `Φ`, the replicating duplication by `Φ` with a fresh start
whose productions reference the copies `⟨s, a⟩` of the start, read as a countable skeleton, is
isomorphic to the rooted labelled copy of the countable skeleton of `G` by `Φ` at `s`, on the same
rules, through `toRootedCopyProductionEquiv`. -/
def toRootedCopyIso [∀ R, Nonempty (Φ R)] (s : V) :
    SkeletonRuleIso
      (((replicateGraph G Φ).addStart fun a : Φ s => (⟨s, a⟩ : Σ R, Φ R)).toCountableSkeleton)
      (LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s) :=
  SkeletonRuleIso.ofMultEq (Equiv.refl _) (toRootedCopyProductionEquiv Φ s)
    fun x e y => copyMultOf_toRootedCopyProductionEquiv Φ s x e y

variable [∀ R, Nonempty (Φ R)] (s : V)

/-- The isomorphism keeps the rules. -/
@[simp]
theorem toRootedCopyIso_ruleEquiv : (toRootedCopyIso (G := G) Φ s).ruleEquiv = Equiv.refl _ := rfl

/-- The isomorphism sends the root production of a start value `a` to the root production of `a`.
-/
theorem toRootedCopyIso_productionEquiv_none (a : Φ s) :
    (toRootedCopyIso (G := G) Φ s).productionEquiv none a = ULift.up a := rfl

/-- The isomorphism sends a replicated production `⟨p, c⟩` to `⟨p, c⟩` with the value tuple read on
the references of the countable skeleton. -/
theorem toRootedCopyIso_productionEquiv_some (x : Σ R : V, Φ R) (p : G.Production x.1)
    (c : ValueTuple G Φ p) :
    (toRootedCopyIso (G := G) Φ s).productionEquiv (some x) ⟨p, c⟩ =
      (⟨p, toCountableValueTupleEquiv Φ p c⟩ :
        LabeledCopy.ReplicatedProduction (G.toCountableSkeleton) Φ x.1) := rfl

end ReplicatingDuplication

namespace Skeleton.TreeAutomaton

open CountableSkeleton ReplicatingDuplication

variable {V : Type} [Fintype V] {G : Skeleton V} {Q : Type} (𝒜 : G.TreeAutomaton Q)

/-- **The transition of a finite tree automaton on the countable skeleton**: the state of `p` at a
state tuple on the references of the countable skeleton is the state of `p` at the same tuple read
on the occurrences. -/
def toCountableStep (R : V) (p : (G.toCountableSkeleton).Production R)
    (c : LabeledCopy.ValueTuple (G.toCountableSkeleton) (fun _ => Q) p) : Q :=
  𝒜.step R p ((toCountableValueTupleEquiv (fun _ => Q) p).symm c)

/-- **The state of a derivation is the countable state**: on a finite skeleton every
derivation has a state, and it is the state of the countable derivation under the transition
read on the countable skeleton. -/
theorem evalState_toCountable {R : V} (τ : G.Derivation R) :
    𝒜.evalState τ = some (LabeledCopy.evalState (𝒜.toCountableStep) (τ.toCountable)) := by
  induction τ with
  | node p ch ih =>
    refine (𝒜.evalState_node_eq_some_iff_of_refs p ch _).mpr
      ⟨fun x => LabeledCopy.evalState (𝒜.toCountableStep) ((ch x.1 x.2).toCountable),
        rfl, fun x => ih x.1 x.2⟩

/-- The finite `TreeAutomaton.evalState_isSome` read through the countable state: on a skeleton
every derivation has a state. -/
example {R : V} (τ : G.Derivation R) : (𝒜.evalState τ).isSome = true := by
  rw [𝒜.evalState_toCountable τ]
  rfl

variable [DecidableEq V] [Fintype Q] [DecidableEq Q] [Nonempty Q]

open Classical in
/-- **The masked table at a replicated production is the transition mask**: on the rooted
labelled copy by the states, the masked table of the transition read on the countable skeleton
gives the image of a replicated production `e` of the copy `⟨R, q⟩` the row value `P(p|R)` when `e`
is in the transition mask at `⟨R, q⟩` (its state is `q`), and `0` otherwise; any row function. -/
theorem maskedTable_toRootedCopyIso_some (s : V)
    (P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞) (π : Q → ℝ≥0∞)
    (x : Σ _ : V, Q) (e : (replicateGraph G fun _ => Q).Production x) :
    LabeledCopy.maskedTable (G.toCountableSkeleton) (fun _ => Q) P (𝒜.toCountableStep) s π
        (some x) ((toRootedCopyIso (G := G) (fun _ => Q) s).productionEquiv (some x) e) =
      if e ∈ 𝒜.transitionMask x then P x.1 e.1 else 0 := by
  have hm : e ∈ 𝒜.transitionMask x ↔ 𝒜.step x.1 e.1 e.2 = x.2 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  by_cases h : 𝒜.step x.1 e.1 e.2 = x.2
  · rw [if_pos (hm.mpr h)]
    exact if_pos h
  · rw [if_neg (mt hm.mp h)]
    exact if_neg h

/-- **The masked table at the root is the start weight**: the root production of a start state `a`
gets `π(a)`, for any row function and start weight. -/
theorem maskedTable_toRootedCopyIso_none (s : V)
    (P : ∀ R, (G.toCountableSkeleton).Production R → ℝ≥0∞) (π : Q → ℝ≥0∞) (a : Q) :
    LabeledCopy.maskedTable (G.toCountableSkeleton) (fun _ => Q) P (𝒜.toCountableStep) s π
        none ((toRootedCopyIso (G := G) (fun _ => Q) s).productionEquiv none a) = π a := rfl

end Skeleton.TreeAutomaton

end PricedGrammars

end
