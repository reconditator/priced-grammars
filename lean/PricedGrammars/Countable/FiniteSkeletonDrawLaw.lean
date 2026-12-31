/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteSkeletonLabeledCopy
public import PricedGrammars.Countable.WeightTable
public import PricedGrammars.StructureChange.LabeledCopy

/-!
# The finite rooted labelled copy and its live part, as countable objects

Let `G` be a finite skeleton, `Φ R` a finite nonempty value set at every rule, and `s` a start. The
finite library builds the rooted labelled copy (`LabeledCopy.rootedCopy`): the replicating
duplication of `G` by `Φ` with a fresh root carrying one production for every start value; and, for
a table `ω` on it whose root derives within the productions of positive weight (`hr`), its live part
(`LabeledCopy.livePart`: the restriction along the support from the root, which keeps the copies
reached through productions of positive weight whose every child can finish). The countable library
builds the rooted labelled copy of the countable skeleton of `G`
(`CountableSkeleton.LabeledCopy.rootedCopy`) and, for a table in `[0, ∞]`, its narrowed live part
(`CountableSkeleton.narrowPart`). This module reads `ω` as a countable table and proves that the two
rooted copies are the same object and that the finite live part is the countable narrowed live part,
on the same copies.

## Main definitions

* `LabeledCopy.toCountableProduction` — a production of the finite rooted copy on the countable
  one.
* `LabeledCopy.toCountableTable` — a table of the finite rooted copy as a countable table: the
  value of `ω` at every production, the root productions included, read in `[0, ∞]`.
* `LabeledCopy.toCountableLiveProductionEquiv` — the productions the finite live part keeps
  against the productions of nonzero productive weight of the countable table.
* `LabeledCopy.toCountableNarrowPartIso` — the isomorphism of the finite live part with the
  countable narrowed live part.

## Main results

* `LabeledCopy.toCountableTable_toCountableProduction`, `LabeledCopy.mult_toCountableProduction` —
  the countable table and the reference multisets at the image of a production are the finite
  weight read in `[0, ∞]` and the multiplicity.
* `LabeledCopy.mem_reachSet_supportCopy_iff_isLive` — a copy is reached from the root through
  productions of positive weight exactly when it is live from the root in the countable table.
* `LabeledCopy.isMaskProductive_support_iff_canFinish` — a copy derives within the productions of
  positive weight exactly when the countable table has nonzero tree total there.
* `LabeledCopy.mem_keptProductiveMask_iff`, `LabeledCopy.mem_keptReachSet_iff_isKept` — the
  productions and the copies of the finite live part are those the countable narrowed live part
  keeps.
* `LabeledCopy.exists_skeletonRuleIso_narrowPart_toCountableSkeleton` — wherever the finite live
  part is formed it is isomorphic to the countable narrowed live part, every copy going to itself
  and every kept production to its image.

## Modeling decisions

* **Every start value has a root production, on both sides.** The start law is not part of either
  copy; for a weight table at `π` the countable table's root row is `π` read in `[0, ∞]`
  (`LabeledCopy.toCountableTable_none`).
* **Positive against nonzero.** The countable table reads a real weight `ω x p` as
  `ENNReal.ofReal (ω x p)`, which is nonzero exactly when `ω x p > 0`; so the two cuts by weight
  agree for every real table, with no sign hypothesis.
* **Formation.** The finite live part takes the proof `hr` that the root derives within the
  productions of positive weight; the countable narrowed live part takes a nonzero tree total at
  the root; the two are equivalent (`LabeledCopy.isMaskProductive_support_iff_canFinish` at the
  root).
* **The reach along the support.** "Reached from the root through productions of positive weight" is
  `CountFlow.UsedReaches` along the support of `ω` in the rooted labelled copy; no masked copy is
  formed.

## Scope

The draw laws of the two sides are not joined here;
`PricedGrammars.Countable.FiniteSkeletonDrawLawMass` joins them. `LabeledCopy.toCountableTable_none`
takes a weight table; every other statement holds for every real table on the finite rooted labelled
copy, its only hypothesis, where the live part is read, being the formation of that part.

## Tags

rooted labelled copy, start law, weight table, live part, narrowed live part, finite skeleton,
countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V)

/-- **A production of the finite rooted labelled copy on the countable one**: the root production
of a start value `a` is the root production of `a`; a replicated production `⟨p, c⟩` is
`⟨p, c⟩` with its value tuple read on the references of the countable skeleton. -/
def toCountableProduction (x : Option (Σ R : V, Φ R)) :
    (rootedCopy G Φ s).Production x →
      (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production x :=
  toRootedCopyProductionEquiv Φ s x

/-- **A table of the finite rooted labelled copy on the countable one**: the value of `ω` at every
production, the root productions included, read in `[0, ∞]` (`0` where `ω ≤ 0`). -/
def toCountableTable (ω : (rootedCopy G Φ s).ProdFun) : ∀ x,
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production x →
      ℝ≥0∞ :=
  fun x e => ENNReal.ofReal (ω x ((toRootedCopyProductionEquiv Φ s x).symm e))

variable {Φ s}

/-- The countable table at the image of a production is the finite weight, read in `[0, ∞]`. -/
theorem toCountableTable_toCountableProduction {ω : (rootedCopy G Φ s).ProdFun}
    (x : Option (Σ R : V, Φ R)) (p : (rootedCopy G Φ s).Production x) :
    toCountableTable Φ s ω x (toCountableProduction Φ s x p) = ENNReal.ofReal (ω x p) :=
  congrArg (fun e => ENNReal.ofReal (ω x e)) (Equiv.symm_apply_apply _ p)

/-- The countable table is nonzero at the image of a production exactly when the production has
positive weight. -/
theorem toCountableTable_ne_zero_iff {ω : (rootedCopy G Φ s).ProdFun}
    (x : Option (Σ R : V, Φ R)) (p : (rootedCopy G Φ s).Production x) :
    toCountableTable Φ s ω x (toCountableProduction Φ s x p) ≠ 0 ↔
      p ∈ (rootedCopy G Φ s).supportMask ω x := by
  rw [toCountableTable_toCountableProduction, (rootedCopy G Φ s).mem_supportMask,
    ← pos_iff_ne_zero, ENNReal.ofReal_pos]

/-- For a weight table at the start law `π`, the countable table at the root production of a
start value `a` is `π a`, read in `[0, ∞]`. -/
theorem toCountableTable_none {π : Φ s → ℝ} {ω : (rootedCopy G Φ s).ProdFun}
    (hω : IsWeightTableOn G Φ s π ω) (a : Φ s) :
    toCountableTable Φ s ω none (ULift.up a) = ENNReal.ofReal (π a) :=
  congrArg ENNReal.ofReal (hω.root_eq a)

/-- **The reference multisets agree**: the reference multiset of the image of a production of the
finite rooted labelled copy is its multiplicity. -/
theorem mult_toCountableProduction (x : Option (Σ R : V, Φ R))
    (p : (rootedCopy G Φ s).Production x) (y : Option (Σ R : V, Φ R)) :
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).mult x
      (toCountableProduction Φ s x p) y = (rootedCopy G Φ s).mult x p y :=
  copyMultOf_toRootedCopyProductionEquiv Φ s x p y

/-- The images of productions are distinct. -/
theorem toCountableProduction_injective (x : Option (Σ R : V, Φ R)) :
    Function.Injective (toCountableProduction (G := G) Φ s x) :=
  (toRootedCopyProductionEquiv Φ s x).injective

/-- **Every production of the countable rooted copy is the image of a production**. -/
theorem exists_toCountableProduction_eq (x : Option (Σ R : V, Φ R))
    (p' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production x) :
    ∃ p, toCountableProduction Φ s x p = p' :=
  ⟨(toRootedCopyProductionEquiv Φ s x).symm p', Equiv.apply_symm_apply _ _⟩

/-- **The live copies are the reach of the support**: a copy is reached from the root through
productions of positive weight of the finite rooted labelled copy exactly when it is live from the
root in the countable table. -/
theorem mem_reachSet_supportCopy_iff_isLive {ω : (rootedCopy G Φ s).ProdFun}
    (x : Option (Σ R : V, Φ R)) :
    CountFlow.UsedReaches (rootedCopy G Φ s) (fun T q => q ∈ (rootedCopy G Φ s).supportMask ω T)
        none x ↔
      (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).IsLive
        (toCountableTable Φ s ω) none x := by
  constructor
  · intro hx
    induction hx with
    | refl => exact CountableSkeleton.isLive_self _ _
    | step _ q hq hm ih =>
      refine ih.of_mult (p := toCountableProduction Φ s _ q)
        ((toCountableTable_ne_zero_iff _ q).2 hq) ?_
      rw [mult_toCountableProduction]
      exact hm
  · intro hx
    induction hx with
    | refl => exact CountFlow.UsedReaches.refl
    | tail _ hedge ih =>
      obtain ⟨p', hp', hb⟩ := hedge
      obtain ⟨p, rfl⟩ := exists_toCountableProduction_eq _ p'
      rw [mult_toCountableProduction] at hb
      exact CountFlow.UsedReaches.step ih p ((toCountableTable_ne_zero_iff _ p).1 hp') hb

/-- A copy that derives within the support has nonzero countable tree total. -/
theorem canFinish_of_isMaskProductive {ω : (rootedCopy G Φ s).ProdFun}
    {T : Option (Σ R : V, Φ R)}
    (h : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) T) :
    (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
      (toCountableTable Φ s ω) T ≠ 0 := by
  induction h with
  | @step T p hp _ ih =>
    refine (CountableSkeleton.canFinish_iff_exists_kept _ _).2
      ⟨toCountableProduction Φ s T p, ?_⟩
    refine (CountableSkeleton.productiveTable_ne_zero_iff _ _ _).2
      ⟨(toCountableTable_ne_zero_iff T p).2 hp, fun S hS => ih S ?_⟩
    rwa [mult_toCountableProduction] at hS

/-- A copy with a countable derivation within the support derives within the support. -/
theorem isMaskProductive_of_withinSupport {ω : (rootedCopy G Φ s).ProdFun}
    {T : Option (Σ R : V, Φ R)}
    (τ : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Derivation T)
    (h : CountableSkeleton.WithinSupport (toCountableTable Φ s ω) τ) :
    (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) T := by
  induction τ with
  | @node T p ch ih =>
    obtain ⟨hp, hch⟩ := h
    obtain ⟨q, rfl⟩ := exists_toCountableProduction_eq T p
    refine .step q ((toCountableTable_ne_zero_iff T q).1 hp) fun S hS => ?_
    have hS' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).mult T
        (toCountableProduction Φ s T q) S ≠ 0 :=
      (mult_toCountableProduction T q S).trans_ne hS
    exact ih S ⟨0, Nat.pos_of_ne_zero hS'⟩ (hch S _)

/-- **Can finish, on both sides**: a copy derives within the productions of positive weight of the
finite rooted labelled copy exactly when the countable table has nonzero tree total there. -/
theorem isMaskProductive_support_iff_canFinish (ω : (rootedCopy G Φ s).ProdFun)
    (T : Option (Σ R : V, Φ R)) :
    (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) T ↔
      (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).extinctionVector
        (toCountableTable Φ s ω) T ≠ 0 := by
  refine ⟨canFinish_of_isMaskProductive, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := (CountableSkeleton.canFinish_iff_exists_withinSupport _ T).1 h
  exact isMaskProductive_of_withinSupport τ hτ

/-- **Kept productions, on both sides**: a production is kept by the restriction along the support
exactly when its image is nonzero in the productive table of the countable table. -/
theorem mem_keptProductiveMask_iff (ω : (rootedCopy G Φ s).ProdFun)
    (T : Option (Σ R : V, Φ R)) (p : (rootedCopy G Φ s).Production T) :
    p ∈ (rootedCopy G Φ s).keptProductiveMask ((rootedCopy G Φ s).supportMask ω) T ↔
      CountableSkeleton.productiveTable
        (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s)
        (toCountableTable Φ s ω) T (toCountableProduction Φ s T p) ≠ 0 := by
  rw [(rootedCopy G Φ s).mem_keptProductiveMask, CountableSkeleton.productiveTable_ne_zero_iff,
    toCountableTable_ne_zero_iff]
  refine and_congr_right fun _ => forall_congr' fun S => ?_
  rw [mult_toCountableProduction, isMaskProductive_support_iff_canFinish]

/-- **The copies of the live part are the kept copies of the countable table**; any table whose live
part is formed. -/
theorem mem_keptReachSet_iff_isKept (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (x : Option (Σ R : V, Φ R)) :
    x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr ↔
      CountableSkeleton.IsKept (toCountableTable Φ s ω) none x := by
  rw [(rootedCopy G Φ s).mem_keptReachSet _ hr]
  constructor
  · intro hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @step T S _ q hq hm ih =>
      refine ih.tail ⟨toCountableProduction Φ s T q, (mem_keptProductiveMask_iff ω T q).1 hq, ?_⟩
      rw [mult_toCountableProduction]
      exact hm
  · intro hx
    induction hx with
    | refl => exact CountFlow.UsedReaches.refl
    | @tail T S _ hedge ih =>
      obtain ⟨p', hp', hb⟩ := hedge
      obtain ⟨q, rfl⟩ := exists_toCountableProduction_eq T p'
      rw [mult_toCountableProduction] at hb
      exact CountFlow.UsedReaches.step ih q ((mem_keptProductiveMask_iff ω T q).2 hp') hb

/-- **The kept productions of the finite live part against those of the countable table**: a
production the restriction along the support keeps goes to its image, of nonzero productive
weight in the countable table. -/
def toCountableLiveProductionEquiv (ω : (rootedCopy G Φ s).ProdFun) (x : Option (Σ R : V, Φ R)) :
    {p : (rootedCopy G Φ s).Production x //
        p ∈ (rootedCopy G Φ s).keptProductiveMask ((rootedCopy G Φ s).supportMask ω) x} ≃
      {p' : (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production x
        // CountableSkeleton.productiveTable
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s)
          (toCountableTable Φ s ω) x p' ≠ 0} :=
  (toRootedCopyProductionEquiv Φ s x).subtypeEquiv fun p => mem_keptProductiveMask_iff ω x p

/-- **The finite live part is the countable narrowed live part**: wherever the live part of `ω`
is formed, it is isomorphic, read as a countable skeleton, to the narrowed live part from the root
of the countable table, on the same copies, every kept production going to its image. No
hypothesis on the tree totals of the copies. -/
def toCountableNarrowPartIso (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    CountableSkeleton.SkeletonRuleIso
      ((livePart G Φ s ω hr).toCountableSkeleton)
      (CountableSkeleton.narrowPart
        (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s)
        (toCountableTable Φ s ω) none ((isMaskProductive_support_iff_canFinish ω none).1 hr)) :=
  CountableSkeleton.SkeletonRuleIso.ofMultEq
    (Equiv.subtypeEquivRight (mem_keptReachSet_iff_isKept ω hr))
    (fun x => toCountableLiveProductionEquiv ω x.1)
    fun x p y => mult_toCountableProduction x.1 p.1 y.1

/-- **The finite live part is the countable narrowed live part, by the stated maps.** For any table
`ω` on the finite rooted labelled copy whose live part is formed, the live part, read as a countable
skeleton, is isomorphic to the narrowed live part from the root of the countable table, by an
isomorphism sending every copy to itself and every kept production `p` at `x` to
`toCountableProduction Φ s x p`. -/
theorem exists_skeletonRuleIso_narrowPart_toCountableSkeleton (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    ∃ e : CountableSkeleton.SkeletonRuleIso
        ((livePart G Φ s ω hr).toCountableSkeleton)
        (CountableSkeleton.narrowPart
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s)
          (toCountableTable Φ s ω) none
          ((isMaskProductive_support_iff_canFinish ω none).1 hr)),
      ∀ x (p : (livePart G Φ s ω hr).Production x),
        (⟨(e.ruleEquiv x).1, (e.productionEquiv x p).1⟩ : Σ y,
          (CountableSkeleton.LabeledCopy.rootedCopy (G.toCountableSkeleton) Φ s).Production y) =
          ⟨x.1, toCountableProduction Φ s x.1 p.1⟩ :=
  ⟨toCountableNarrowPartIso ω hr, fun _ _ => rfl⟩

end LabeledCopy

end PricedGrammars

end
