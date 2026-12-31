/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.StructureChange.NamedLawInstancesConditional
import PricedGrammars.StructureChange.UnionEmbedDerivations
import PricedGrammars.StructureChange.UnionMixtureLaw

/-!
# Totals of the rooted labelled copy

Let `ω` be a weight table on the rooted labelled copy `LabeledCopy.rootedCopy G Φ s` of a
grammar `G` (every rule copied once per value, a fresh root with one production per start value).
This module reads the tree total `Z_ω` and the size-weighted total `Σ_τ |τ|·Π ω` of `ω` in three
places and shows they agree.

* **On the live part.** The live part of `ω`, formed when the root derives within the productions
  of positive weight, keeps the copies reached from the root through productions of positive
  weight whose every child can finish. For `ω ≥ 0` the size-weighted total of
  the table read there, at the root, is that of `ω` at the root of the rooted labelled copy; a
  proper named law on the live part has tree totals neither `0` nor `∞` and gives a derivation its
  weight over the tree total at its root.
* **Below the root.** At a copy `x`, the totals of a table completed at the root by the start law
  (`LabeledCopy.rootTable`) are the totals of the table on the replicating duplication: the
  derivations of a skeleton with a fresh start, from an old rule, are those of the old skeleton.
* **At the root.** The root has one production per start value, towards the copy of the start at
  that value, and a weight table puts the start mass there, so `Z_ω(root) = Σ_a π(a)·Z_ω(⟨s, a⟩)`.

## Main results

* `LabeledCopy.treeTotal_liveTable_ne_zero_ne_top`, `LabeledCopy.prob_liveRows_eq_div` — on a
  formed live part, a proper named law has tree totals neither `0` nor `∞`, and gives a
  derivation its weight over the tree total at its root.
* `LabeledCopy.sizeTotal_liveTable_liveStart` — on a formed live part, for `ω ≥ 0`, the
  size-weighted total at the root is that of the rooted labelled copy.
* `LabeledCopy.treeTotal_liveTable_liveStart` — on a formed live part, the tree total at the root
  is that of the rooted labelled copy, for a table of any sign.
* `LabeledCopy.tsum_rootTable_some` — at a copy, any sum over derivations of a function of the
  node count and the weight is the same for the completed table and for the table on the
  replicating duplication; `LabeledCopy.rootTable_nonneg` — the completed table of a
  nonnegative table by a nonnegative start law is nonnegative.
* `LabeledCopy.treeTotal_rootTable_some` (for a nonnegative table),
  `LabeledCopy.sizeTotal_rootTable_some` — at a copy, the totals of the completed table are
  those of the table on the replicating duplication.
* `LabeledCopy.treeTotal_root` — for a weight table on the copy of a start with a value,
  `Z_ω(root) = Σ_a π(a)·Z_ω(⟨s, a⟩)` over every start value.

## Modeling decisions

* Below the root, the derivations of the skeleton with a fresh start are matched with those of
  the old skeleton by `Skeleton.addStartEmbed_bijective`
  (`PricedGrammars.StructureChange.UnionEmbedDerivations`).
* Totals are in `[0, ∞]`: `NamedLaw.treeTotal` is the tree total of `ENNReal.ofReal ∘ ω`, and
  `NamedLaw.sizeTotal` the sum over derivations of `|τ|·ENNReal.ofReal (Π ω)`.
* The start law enters the root identity through `ENNReal.ofReal (π a)`, summed over every value
  of the start. A start law vanishing at every value gives the root total `0`: the live part is
  then refused (`LabeledCopy.isLiveRefused_iff`).
* The live-part identities read the live part through the transfer of derivation sums to the
  restriction along the support (`Skeleton.sizeTotal_supportTable`,
  `Skeleton.treeTotal_supportTable`); the formation of the live part is the binder of
  the live part itself. The tree total reads every weight through `ENNReal.ofReal`, so its
  identity needs no sign of the table.

## Scope

The identities are equalities in `[0, ∞]`; none asserts finiteness or positivity of a total, which
only `treeTotal_liveTable_ne_zero_ne_top` gives, at a proper named law on the live part. The
size identity on the live part needs `ω ≥ 0`; the tree-total identity on the live part needs no
sign of the table; the tree-total identity below the root needs a nonnegative table (the start
law may take any sign); the root identity needs a value of the start and a weight table.

## Tags

rooted labelled copy, tree total, size-weighted total, fresh start, live part
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) {ι : Type} [Fintype ι]
  (target : ι → V)

end Skeleton

namespace LabeledCopy

open Skeleton ReplicatingDuplication

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (π : Φ s → ℝ)

variable {G Φ s} in
/-- On a formed live part, a proper named law has a tree total neither `0` nor `∞` at every rule
of the live part. -/
theorem treeTotal_liveTable_ne_zero_ne_top {ω : (rootedCopy G Φ s).ProdFun}
    {hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none}
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (x : {x // x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr}) :
    NamedLaw.treeTotal (liveTable G Φ s ω hr) x ≠ 0 ∧
      NamedLaw.treeTotal (liveTable G Φ s ω hr) x ≠ ⊤ := by
  refine ENNReal.toReal_ne_zero.mp fun h => ?_
  have h1 := hQ.2 x
  simp only [liveRows, NamedLaw.namedRows_apply_treeTotal _
    (fun T p => (liveTable_pos G Φ s ω hr T p).le), h, div_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

variable {G Φ s} in
/-- On a formed live part, under a proper named law, the named-law probability of a derivation is
its weight divided by the tree total at its root. -/
theorem prob_liveRows_eq_div {ω : (rootedCopy G Φ s).ProdFun}
    {hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none}
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    {x : {x // x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr}}
    (t : (livePart G Φ s ω hr).Derivation x) :
    t.prob (liveRows G Φ s ω hr) =
      t.prob (liveTable G Φ s ω hr) / (NamedLaw.treeTotal (liveTable G Φ s ω hr) x).toReal := by
  have hnn : ∀ T (p : (livePart G Φ s ω hr).Production T), 0 ≤ liveTable G Φ s ω hr T p :=
    fun T p => (liveTable_pos G Φ s ω hr T p).le
  have hZ := fun S => treeTotal_liveTable_ne_zero_ne_top hQ S
  rw [NamedLaw.treeTotal_eq_sizeTransform _ hnn]
  exact prob_namedRows
    (fun S => by rw [← NamedLaw.treeTotal_eq_sizeTransform _ hnn]; exact (hZ S).2)
    (fun S => by rw [← NamedLaw.treeTotal_eq_sizeTransform _ hnn]; exact (hZ S).1) t

/-- **The tree total at the root**: for a weight table on the copy of a start with a value,
`Z_ω(root) = Σ_a π(a)·Z_ω(⟨s, a⟩)` over every start value. -/
theorem treeTotal_root {ω : (rootedCopy G Φ s).ProdFun}
    (hω : IsWeightTableOn G Φ s π ω) :
    NamedLaw.treeTotal ω none
      = ∑ a : Φ s, ENNReal.ofReal (π a) * NamedLaw.treeTotal ω (some ⟨s, a⟩) := by
  classical
  rw [NamedLaw.treeTotal, ← TreeSystem.treeStep_treeTotal,
    TreeSystem.treeStep_apply _ _]
  set Z := TreeSystem.treeTotal (G := rootedCopy G Φ s) fun T p => ENNReal.ofReal (ω T p)
  have hrow : ∀ a : Φ s,
      ENNReal.ofReal (ω none a) * ∏ S, Z S ^ (rootedCopy G Φ s).mult none a S
        = ENNReal.ofReal (π a) * Z (some ⟨s, a⟩) := by
    intro a
    rw [hω.root_eq a]
    congr 1
    change ∏ S, Z S ^ (if S = some (startTarget Φ s a) then 1 else 0) = _
    simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rfl
  change ∑ a : Φ s, _ = _
  exact Fintype.sum_congr _ _ hrow

/-- The table completed by a nonnegative start law is nonnegative when the table is. -/
theorem rootTable_nonneg (hπ : ∀ a, 0 ≤ π a) {ω₀ : (replicateGraph G Φ).ProdFun}
    (hω₀ : ∀ x (p : (replicateGraph G Φ).Production x), 0 ≤ ω₀ x p) :
    ∀ x (p : (rootedCopy G Φ s).Production x), 0 ≤ rootTable G Φ s π ω₀ x p
  | none, a => hπ a
  | some x, p => hω₀ x p

/-- **Below the root, the completed table has the totals of the table**: the sum of any function of
the node count and the weight over the derivations from a copy `x` is the same in the rooted
labelled copy and in the replicating duplication. -/
theorem tsum_rootTable_some (ω₀ : (replicateGraph G Φ).ProdFun) (x : Σ R : V, Φ R)
    (F : ℕ → ℝ → ℝ≥0∞) :
    ∑' τ : (rootedCopy G Φ s).Derivation (some x),
        F (DerivationLaw.nodeCount τ) (τ.prob (rootTable G Φ s π ω₀))
      = ∑' σ : (replicateGraph G Φ).Derivation x, F (DerivationLaw.nodeCount σ) (σ.prob ω₀) := by
  let e := Equiv.ofBijective _ ((replicateGraph G Φ).addStartEmbed_bijective (startTarget Φ s) x)
  refine (e.tsum_eq (fun τ : (rootedCopy G Φ s).Derivation (some x) =>
    F (DerivationLaw.nodeCount τ) (τ.prob (rootTable G Φ s π ω₀)))).symm.trans ?_
  refine tsum_congr fun σ => ?_
  change F (DerivationLaw.nodeCount ((replicateGraph G Φ).addStartEmbed (startTarget Φ s) σ))
    (Derivation.prob (rootTable G Φ s π ω₀)
      ((replicateGraph G Φ).addStartEmbed (startTarget Φ s) σ)) = _
  rw [nodeCount_addStartEmbed]
  exact congrArg (F _) (prob_addStartEmbed (replicateGraph G Φ) (startTarget Φ s)
    (Q' := rootTable G Φ s π ω₀) (fun _ _ => rfl) σ)

/-- **Below the root, the completed table has the tree total of the table**, for a
nonnegative table (the start law may take any sign). -/
theorem treeTotal_rootTable_some {ω₀ : (replicateGraph G Φ).ProdFun}
    (hω₀ : ∀ x (p : (replicateGraph G Φ).Production x), 0 ≤ ω₀ x p) (x : Σ R : V, Φ R) :
    NamedLaw.treeTotal (rootTable G Φ s π ω₀) (some x) = NamedLaw.treeTotal ω₀ x := by
  have hw : (fun T (p : (rootedCopy G Φ s).Production T) =>
      ENNReal.ofReal (rootTable G Φ s π ω₀ T p)) =
      fun T p => ENNReal.ofReal (rootTable G Φ s (fun a => max (π a) 0) ω₀ T p) := by
    funext T p
    cases T with
    | none =>
      change ENNReal.ofReal (π p) = ENNReal.ofReal (max (π p) 0)
      simp
    | some y => rfl
  rw [NamedLaw.treeTotal, hw, NamedLaw.treeTotal,
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _
      (rootTable_nonneg G Φ s _ (fun a => le_max_right (π a) 0) hω₀),
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hω₀]
  exact tsum_rootTable_some G Φ s _ ω₀ x fun _ r => ENNReal.ofReal r

/-- **Below the root, the completed table has the size-weighted total of the table.** -/
theorem sizeTotal_rootTable_some (ω₀ : (replicateGraph G Φ).ProdFun) (x : Σ R : V, Φ R) :
    NamedLaw.sizeTotal (rootTable G Φ s π ω₀) (some x) = NamedLaw.sizeTotal ω₀ x :=
  tsum_rootTable_some G Φ s π ω₀ x fun n r => (n : ℝ≥0∞) * ENNReal.ofReal r

/-- **The live part's tree total at the root is the rooted labelled copy's**, for a formed live
part and a table `ω` of any sign. -/
theorem treeTotal_liveTable_liveStart
    (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    NamedLaw.treeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) =
      NamedLaw.treeTotal ω none :=
  treeTotal_supportTable ω hr (liveStart G Φ s ω hr)

/-- **The live part's size-weighted total at the root is the rooted labelled copy's**, for a
formed live part and `ω ≥ 0`. -/
theorem sizeTotal_liveTable_liveStart (ω : (rootedCopy G Φ s).ProdFun)
    (hω : ∀ x (p : (rootedCopy G Φ s).Production x), 0 ≤ ω x p)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    NamedLaw.sizeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) =
      NamedLaw.sizeTotal ω none :=
  sizeTotal_supportTable ω hω hr (liveStart G Φ s ω hr)

end LabeledCopy

end PricedGrammars
