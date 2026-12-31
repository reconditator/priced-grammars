/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstrainedForgetBijection
public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.LabeledCopyTotals

/-!
# The draw law of a completed table is a mixture over the start values

Let `ω₀` be a nonnegative weight table on the replicating duplication of a grammar `G` by value
sets `Φ`, and `π` a start law on the values of the start `s` (nonnegative, summing to one). Complete
`ω₀` by `π` at the root of the rooted labelled copy (`LabeledCopy.rootTable`). When `ω₀` has tree
total `1` at every start copy `⟨s, a⟩` of positive start mass and a finite size-weighted total
there, the draw law of the completed table is the mixture `τ ↦ Σ_a π(a)·Σ_{u ↦ τ} Π ω₀(u)` of the
fibre weights of `ω₀`, over the start values `a` and the derivations `u` of the duplication from
`⟨s, a⟩` forgetting to `τ`. When moreover `ω₀` has a nonzero tree total on a set of copies closed
under the productions of positive weight and containing those start copies, the completed table
has a nonzero tree total at every copy the root reaches through productions of positive weight,
and its live part is formed with a finite size-weighted total from the live start.

## Main results

* `LabeledCopy.prob_rootTable_rootNode`, `LabeledCopy.nodeCount_rootNode`,
  `LabeledCopy.forget_rootNode` — the derivation from the root through the start value `a`
  and a derivation `u` below it has weight `π(a)·Π ω₀(u)`, one node more than `u`, and forgets to
  the forgotten `u`.
* `LabeledCopy.eq_rootTable_of_isWeightTableOn`, `LabeledCopy.prob_rootNode_of_isWeightTableOn`
  — a weight table is the completed table of its values below the root, so the derivation from
  the root through `a` and `u` has weight `π(a)` times the weight of `u` under those values.
* `LabeledCopy.tsum_rootedCopy` — a sum over the derivations of the rooted labelled copy from the
  root is a sum over every start value and the derivations below it (the start has a value).
* `LabeledCopy.tsum_liveLift` — a sum over the derivations of the formed live part from the root,
  weighted by the table read there, is the sum over the derivations of the rooted labelled copy
  weighted by the table (a nonnegative table).
* `LabeledCopy.liveConditions_rootTable` — under the hypotheses above (and every
  value set nonempty), every copy the root reaches through productions of positive weight of the
  completed table has a nonzero tree total, and the live part is formed with a finite
  size-weighted total at its root.
* `LabeledCopy.drawLaw_rootTable` — for every value set nonempty, a nonnegative
  start law summing to one and a nonnegative table with tree total one and finite size-weighted
  total at every start copy of positive mass (no set `I`), the draw law of the completed table
  exists (its live part is formed and its named law is proper), is a probability law, and is the
  mixture of the fibre weights of `ω₀`.

## Modeling decisions

* For `liveConditions_rootTable`, the live copies are supplied as a set `I` with three closure
  properties (start copies of positive mass, children of productions of positive weight, nonzero
  tree total); every copy the root reaches through positive weights is then in `I`
  (`LabeledCopy.reach_rootTable_mem`), which gives its first conjunct. `drawLaw_rootTable` asks
  for no such set: the live part is formed from the tree total one at the root.
* "Reached through productions of positive weight" is `CountFlow.UsedReaches` along the support
  of the completed table, from the root; the formation of the live part is an existential of
  `liveConditions_rootTable` and `drawLaw_rootTable`.
* Masses are in `[0, ∞]`; the start mass enters as `ENNReal.ofReal (π a)`, summed over every value
  of the start (values of zero mass contribute `0`).

## Scope

`liveConditions_rootTable` and `drawLaw_rootTable` need every value set
nonempty, a nonnegative start law summing to one, and a nonnegative table with tree total one and
finite size-weighted total at every start copy of positive mass; `liveConditions_rootTable` also
needs the set `I`.
`drawLaw_rootTable` identifies the draw law with the mixture of fibre weights only; recognising
that mixture as a named law (a conditional law, a stage law, a forced law) is not done here.

## Tags

rooted labelled copy, draw law, mixture, start law, fibre weight
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (π : Φ s → ℝ)

/-- **The derivation from the root through a start value** `a` and a derivation `u` of the
duplication from `⟨s, a⟩` below it. -/
noncomputable def rootNode (a : Φ s) (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    (rootedCopy G Φ s).Derivation none :=
  (replicateGraph G Φ).addStartNode (startTarget Φ s) a u

/-- The root step of `rootNode a u`, the derivation from the root through a start value `a` and a
derivation `u` below it, is `a` and `u`. -/
theorem addStartRoot_rootNode (a : Φ s) (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    (replicateGraph G Φ).addStartRoot (startTarget Φ s) (rootNode G Φ s a u) rfl =
      some ⟨a, u⟩ :=
  addStartRoot_addStartNode (G := replicateGraph G Φ) (startTarget Φ s) a u

/-- The derivation from the root through a start value `a` and a derivation `u` below it has weight
`π(a)·Π ω₀(u)` under the table `ω₀` completed by the start law `π`. -/
theorem prob_rootTable_rootNode (ω₀ : (replicateGraph G Φ).ProdFun) (a : Φ s)
    (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    (rootNode G Φ s a u).prob (rootTable G Φ s π ω₀) = π a * u.prob ω₀ := by
  have h : (rootNode G Φ s a u).uses = ⟨none, a⟩ ::ₘ u.uses.map fun v => ⟨some v.1, v.2⟩ :=
    uses_of_addStartRoot_eq_some _ (addStartRoot_rootNode G Φ s a u)
  rw [Derivation.prob_eq, h, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
  rfl

variable {G Φ s π} in
/-- A weight table is the completion by its start law of its values below the root. -/
theorem eq_rootTable_of_isWeightTableOn {ω : (rootedCopy G Φ s).ProdFun}
    (hω : IsWeightTableOn G Φ s π ω) :
    ω = rootTable G Φ s π (fun x e => ω (some x) e) := by
  funext x p
  cases x with
  | none => exact hω.root_eq p
  | some x => rfl

variable {G Φ s π} in
/-- Under a weight table with start law `π`, a derivation from the root through a start value `a`
and a derivation `u` of the replicating duplication has weight `π(a)` times the weight of `u` under
the values of the table below the root. -/
theorem prob_rootNode_of_isWeightTableOn {ω : (rootedCopy G Φ s).ProdFun}
    (hω : IsWeightTableOn G Φ s π ω) (a : Φ s)
    (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    (rootNode G Φ s a u).prob ω = π a * u.prob (fun x e => ω (some x) e) := by
  conv_lhs => rw [eq_rootTable_of_isWeightTableOn hω]
  exact prob_rootTable_rootNode G Φ s π _ a u

/-- The derivation from the root through a start value `a` and a derivation `u` below it has one
node more than `u`. -/
theorem nodeCount_rootNode (a : Φ s) (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    DerivationLaw.nodeCount (rootNode G Φ s a u) = DerivationLaw.nodeCount u + 1 := by
  have h : (rootNode G Φ s a u).uses = ⟨none, a⟩ ::ₘ u.uses.map fun v => ⟨some v.1, v.2⟩ :=
    uses_of_addStartRoot_eq_some _ (addStartRoot_rootNode G Φ s a u)
  rw [← Derivation.card_uses, ← Derivation.card_uses, h, Multiset.card_cons, Multiset.card_map]

/-- **A sum over the derivations of the rooted labelled copy from the root** is a sum over every
start value and the derivations of the duplication below it, when the start has a value. -/
theorem tsum_rootedCopy (H : (rootedCopy G Φ s).Derivation none → ℝ≥0∞) :
    ∑' T, H T = ∑ a : Φ s,
      ∑' u : (replicateGraph G Φ).Derivation (startTarget Φ s a), H (rootNode G Φ s a u) := by
  let f : (Σ a : Φ s, (replicateGraph G Φ).Derivation (startTarget Φ s a)) →
      (rootedCopy G Φ s).Derivation none := fun x => rootNode G Φ s x.1 x.2
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun T => ?_⟩
    · have hx := addStartRoot_rootNode G Φ s x.1 x.2
      have hy := addStartRoot_rootNode G Φ s y.1 y.2
      change (replicateGraph G Φ).addStartRoot (startTarget Φ s) (f x) rfl = some x at hx
      change (replicateGraph G Φ).addStartRoot (startTarget Φ s) (f y) rfl = some y at hy
      rw [h, hy] at hx
      exact (Option.some_injective _ hx).symm
    · have hT := isSome_addStartRoot G Φ s T
      refine ⟨_, addStartRoot_injective (G := replicateGraph G Φ) (startTarget Φ s) _ T
        (addStartRoot_rootNode G Φ s _ _) (Option.some_get hT).symm⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq H, ENNReal.tsum_sigma', tsum_fintype]
  rfl

/-- **Sums over the live part are sums over the rooted labelled copy**: for a
nonnegative table and a formed live part, a sum over the derivations of the live part from the
root of a function of their reading in the rooted labelled copy times their weight is the sum over
the derivations of the rooted labelled copy of the function times the weight. -/
theorem tsum_liveLift (ω : (rootedCopy G Φ s).ProdFun)
    (hω : ∀ x (p : (rootedCopy G Φ s).Production x), 0 ≤ ω x p)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (H : (rootedCopy G Φ s).Derivation none → ℝ≥0∞) :
    ∑' t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
        H (liveLift G Φ s ω hr t) * ENNReal.ofReal (t.prob (liveTable G Φ s ω hr)) =
      ∑' T, H T * ENNReal.ofReal (T.prob ω) := by
  classical
  set c := (rootedCopy G Φ s).restrictToKeptCoarsening ((rootedCopy G Φ s).supportMask ω) none hr
  have hval : ∀ t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
      H (c.forget _ t) * ENNReal.ofReal ((c.forget _ t).prob ω) =
        H (liveLift G Φ s ω hr t) * ENNReal.ofReal (t.prob (liveTable G Φ s ω hr)) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c (liveStart G Φ s ω hr) t
    rw [Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine ((rootedCopy G Φ s).injective_restrictToKeptCoarsening_forget _ none hr
    (liveStart G Φ s ω hr)).tsum_eq (f := fun T => H T * ENNReal.ofReal (T.prob ω))
    fun T hT => ?_
  have hpos : T.prob ω ≠ 0 := by
    intro h0
    exact hT (by simp only [h0, ENNReal.ofReal_zero, mul_zero])
  exact (rootedCopy G Φ s).exists_restrictToKeptCoarsening_forget_eq _ none hr T
    (liveStart G Φ s ω hr).2
    (uses_mem_keptProductiveMask_supportMask hω T hpos)

/-- **The entry conditions of the labelled-copy door for a completed table.** Let
`π` be a nonnegative start law summing to one and `ω₀` a nonnegative table on the replicating
duplication, with tree total one and a finite size-weighted total at every start copy of positive
mass. Let `I` be a set of copies containing those start copies, closed under the productions of
positive weight, on which the tree total of `ω₀` does not vanish. Then the completed table has a
nonzero tree total at every copy the root reaches through productions of positive weight, and its
live part is formed with a finite size-weighted total of its live table from the live start. -/
theorem liveConditions_rootTable (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {ω₀ : (replicateGraph G Φ).ProdFun} (hω₀ : ∀ x e, 0 ≤ ω₀ x e) (I : Set (Σ R : V, Φ R))
    (hIs : ∀ a, 0 < π a → (⟨s, a⟩ : Σ R : V, Φ R) ∈ I)
    (hIstep : ∀ x ∈ I, ∀ e : (replicateGraph G Φ).Production x, 0 < ω₀ x e →
      ∀ y, (replicateGraph G Φ).mult x e y ≠ 0 → y ∈ I)
    (hIZ : ∀ x ∈ I, NamedLaw.treeTotal ω₀ x ≠ 0)
    (hZ : ∀ a, 0 < π a → NamedLaw.treeTotal ω₀ ⟨s, a⟩ = 1)
    (hS : ∀ a, 0 < π a → NamedLaw.sizeTotal ω₀ ⟨s, a⟩ ≠ ⊤) :
    (∀ x, CountFlow.UsedReaches (rootedCopy G Φ s)
        (fun T q => q ∈ (rootedCopy G Φ s).supportMask (rootTable G Φ s π ω₀) T) none x →
      NamedLaw.treeTotal (rootTable G Φ s π ω₀) x ≠ 0) ∧
    ∃ hr : (rootedCopy G Φ s).IsMaskProductive
        ((rootedCopy G Φ s).supportMask (rootTable G Φ s π ω₀)) none,
      NamedLaw.sizeTotal (liveTable G Φ s (rootTable G Φ s π ω₀) hr)
        (liveStart G Φ s (rootTable G Φ s π ω₀) hr) ≠ ⊤ := by
  set ω := rootTable G Φ s π ω₀ with hωdef
  have hω : IsWeightTableOn G Φ s π ω := isWeightTableOn_rootTable G Φ s π hω₀ hπ0
  have hωnn := rootTable_nonneg G Φ s π hπ0 hω₀
  have hroot : NamedLaw.treeTotal ω none = 1 := by
    rw [treeTotal_root G Φ s π hω]
    simp_rw [hωdef, treeTotal_rootTable_some G Φ s π hω₀]
    rw [← ENNReal.ofReal_one, ← hπ1, ENNReal.ofReal_sum_of_nonneg fun a _ => hπ0 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (hπ0 a).lt_or_eq with h | h
    · rw [hZ a h, mul_one]
    · rw [← h, ENNReal.ofReal_zero, zero_mul]
  have hlive : ∀ x, CountFlow.UsedReaches (rootedCopy G Φ s)
      (fun T q => q ∈ (rootedCopy G Φ s).supportMask ω T) none x →
      NamedLaw.treeTotal ω x ≠ 0 := by
    intro x hx
    rcases reach_rootTable_mem G Φ s π I hIs hIstep hx with rfl | ⟨y, hy, rfl⟩
    · rw [hroot]
      exact one_ne_zero
    · change NamedLaw.treeTotal (rootTable G Φ s π ω₀) (some y) ≠ 0
      rw [treeTotal_rootTable_some G Φ s π hω₀]
      exact hIZ y hy
  have hr := (rootedCopy G Φ s).isMaskProductive_of_treeTotal_ne_zero
    ω (by rw [hroot]; exact one_ne_zero)
  refine ⟨hlive, hr, ?_⟩
  rw [sizeTotal_liveTable_liveStart G Φ s ω hωnn hr, NamedLaw.sizeTotal, tsum_rootedCopy G Φ s]
  refine ENNReal.sum_ne_top.2 fun a _ => ?_
  have hterm : ∀ u : (replicateGraph G Φ).Derivation (startTarget Φ s a),
      (DerivationLaw.nodeCount (rootNode G Φ s a u) : ℝ≥0∞) *
        ENNReal.ofReal ((rootNode G Φ s a u).prob ω) =
      ENNReal.ofReal (π a) * ((DerivationLaw.nodeCount u : ℝ≥0∞) *
        ENNReal.ofReal (u.prob ω₀) + ENNReal.ofReal (u.prob ω₀)) := by
    intro u
    rw [nodeCount_rootNode, hωdef, prob_rootTable_rootNode, ENNReal.ofReal_mul (hπ0 _)]
    push_cast
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hω₀]
  rcases (hπ0 a).lt_or_eq with h | h
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hS a h, ?_⟩)
    exact ne_of_eq_of_ne (hZ a h) ENNReal.one_ne_top
  · rw [← h, ENNReal.ofReal_zero, zero_mul]
    exact ENNReal.zero_ne_top

/-- The derivation from the root through a start value `a` and a derivation `u` below it forgets to
the forgotten `u`. -/
theorem forget_rootNode (a : Φ s) (u : (replicateGraph G Φ).Derivation (startTarget Φ s a)) :
    forget G Φ s (rootNode G Φ s a u) = eraseValues u := by
  unfold forget rootStep
  rw [Option.get_of_eq_some _ (addStartRoot_rootNode G Φ s a u)]

open Classical in
/-- **The draw law of a completed table is the mixture of its fibre weights.** Let
`π` be a nonnegative start law summing to one and `ω₀` a nonnegative table on the
replicating duplication, with tree total one and a finite size-weighted total at every start copy
of positive mass. Then the live part of the completed table is formed, its named law is proper,
its draw law is a probability law, and the draw law gives `τ` the mass
`Σ_a π(a)·Σ_{u ↦ τ} Π ω₀(u)`. Nothing is asked of the copies below the start: the table may reach
copies of tree total zero through productions of positive weight. -/
theorem drawLaw_rootTable (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a, π a = 1)
    {ω₀ : (replicateGraph G Φ).ProdFun} (hω₀ : ∀ x e, 0 ≤ ω₀ x e)
    (hZ : ∀ a, 0 < π a → NamedLaw.treeTotal ω₀ ⟨s, a⟩ = 1)
    (hS : ∀ a, 0 < π a → NamedLaw.sizeTotal ω₀ ⟨s, a⟩ ≠ ⊤) :
    ∃ (hr : (rootedCopy G Φ s).IsMaskProductive
        ((rootedCopy G Φ s).supportMask (rootTable G Φ s π ω₀)) none)
      (hQ : (livePart G Φ s (rootTable G Φ s π ω₀) hr).IsProperLaw
        (liveRows G Φ s (rootTable G Φ s π ω₀) hr)),
      IsProbabilityMeasure (drawLaw G Φ s (rootTable G Φ s π ω₀) hr hQ) ∧
      ∀ τ : G.Derivation s, drawLaw G Φ s (rootTable G Φ s π ω₀) hr hQ {τ} =
        ∑ a, ENNReal.ofReal (π a) *
          ∑' u : (replicateGraph G Φ).Derivation ⟨s, a⟩,
            if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob ω₀) else 0 := by
  set ω := rootTable G Φ s π ω₀ with hωdef
  have hω : IsWeightTableOn G Φ s π ω := isWeightTableOn_rootTable G Φ s π hω₀ hπ0
  have hωnn := rootTable_nonneg G Φ s π hπ0 hω₀
  have hroot : NamedLaw.treeTotal ω none = 1 := by
    rw [treeTotal_root G Φ s π hω]
    simp_rw [hωdef, treeTotal_rootTable_some G Φ s π hω₀]
    rw [← ENNReal.ofReal_one, ← hπ1, ENNReal.ofReal_sum_of_nonneg fun a _ => hπ0 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (hπ0 a).lt_or_eq with h | h
    · rw [hZ a h, mul_one]
    · rw [← h, ENNReal.ofReal_zero, zero_mul]
  have hsize : NamedLaw.sizeTotal ω none ≠ ⊤ := by
    rw [NamedLaw.sizeTotal, tsum_rootedCopy G Φ s]
    refine ENNReal.sum_ne_top.2 fun a _ => ?_
    have hterm : ∀ u : (replicateGraph G Φ).Derivation (startTarget Φ s a),
        (DerivationLaw.nodeCount (rootNode G Φ s a u) : ℝ≥0∞) *
          ENNReal.ofReal ((rootNode G Φ s a u).prob ω) =
        ENNReal.ofReal (π a) * ((DerivationLaw.nodeCount u : ℝ≥0∞) *
          ENNReal.ofReal (u.prob ω₀) + ENNReal.ofReal (u.prob ω₀)) := by
      intro u
      rw [nodeCount_rootNode, hωdef, prob_rootTable_rootNode, ENNReal.ofReal_mul (hπ0 _)]
      push_cast
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, TreeSystem.tsum_ofReal_prob_eq_treeTotal _ hω₀]
    rcases (hπ0 a).lt_or_eq with h | h
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hS a h, ?_⟩)
      exact ne_of_eq_of_ne (hZ a h) ENNReal.one_ne_top
    · rw [← h, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_ne_top
  obtain ⟨hr, hQ, hprob, hsing, -, -⟩ :=
    drawLaw_theory G Φ s π ω hω (by rw [hroot]; exact one_ne_zero) hsize
  refine ⟨hr, hQ, hprob, fun τ => ?_⟩
  rw [hsing τ, hroot, ENNReal.toReal_one]
  have hlift := tsum_liveLift G Φ s ω hωnn hr
    (fun T => if forget G Φ s T = τ then 1 else 0)
  have hl : ∀ t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
      (if liveForget G Φ s ω hr t = τ then
        ENNReal.ofReal (t.prob (liveTable G Φ s ω hr) / 1) else 0) =
      (if forget G Φ s (liveLift G Φ s ω hr t) = τ then 1 else 0) *
        ENNReal.ofReal (t.prob (liveTable G Φ s ω hr)) := fun t => by
    rw [div_one]
    split_ifs <;> simp_all [liveForget]
  simp_rw [hl]
  rw [hlift, tsum_rootedCopy G Φ s]
  simp_rw [forget_rootNode, hωdef, prob_rootTable_rootNode]
  have hinner : ∀ a : Φ s,
      ∑' u : (replicateGraph G Φ).Derivation (startTarget Φ s a),
        (if (eraseValues u : G.Derivation s) = τ then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (π a * u.prob ω₀) =
      ENNReal.ofReal (π a) * ∑' u : (replicateGraph G Φ).Derivation ⟨s, a⟩,
        if (eraseValues u : G.Derivation s) = τ then ENNReal.ofReal (u.prob ω₀) else 0 := by
    intro a
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hπ0 _)]
    split_ifs <;> simp only [one_mul, zero_mul, mul_zero] <;> first | rfl | contradiction
  exact Fintype.sum_congr _ _ hinner

end LabeledCopy

end PricedGrammars
