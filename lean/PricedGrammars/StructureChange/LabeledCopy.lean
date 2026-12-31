/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.StructureChange.ReplicatingAnnotation
public import PricedGrammars.StructureChange.SupportRestriction
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The rooted labelled copy with a start law, and its draw law

Give every rule `R` of a grammar `G` a finite nonempty set of values `Φ R`, fix a start `s` and a
*start law* `π` on `Φ s`. The *rooted labelled copy* is the replicating duplication
`ReplicatingDuplication.replicateGraph G Φ` (every rule copied once per value, every production
replicated once per value tuple on its child occurrences) with a fresh root `none` carrying one
production, at cost `0`, towards the copy `⟨s, a⟩` for every value `a` of the start. A *weight
table on the labelled copy* is a nonnegative weight table `ω` on the rooted labelled copy whose root
row is `π`: the start law is the root row and the support selects. Its *live part* is the
restriction of the copy along the support of `ω` (the productions of positive weight) at the root:
it is formed when the root derives within the support, and keeps the copies reached from the root
through productions of positive weight whose every child can finish, each with those productions;
`ω > 0` on every production it keeps. *Forgetting* drops the root and sends every copy to its rule
and every replicated production to its base production; a derivation from the root has exactly one
node more than its image. The *draw law* of `ω` is the image under forgetting of the named law of
`ω` on its live part (the named rows, `Skeleton.namedRows`), from the root.

## Main definitions

* `LabeledCopy.startTarget Φ s` — the copy `⟨s, a⟩` a root production references.
* `LabeledCopy.rootedCopy G Φ s` — the rooted labelled copy, a grammar on
  `Option (Σ R, Φ R)` with root `none`.
* `LabeledCopy.IsWeightTableOn` — a weight table on the rooted labelled copy whose root row is `π`.
* `LabeledCopy.rootTable` — a weight table on the replicating duplication completed by `π` at the
  root.
* `LabeledCopy.IsStartRefused` — a start law with no positive value.
* `LabeledCopy.IsLiveRefused` — the root does not derive within the support of `ω`.
* `LabeledCopy.livePart`, `LabeledCopy.liveStart` — the live part of `ω` (the restriction along
  its support at the root, `Skeleton.productiveSupport`) and its start (the root).
* `LabeledCopy.liveTable`, `LabeledCopy.liveRows` — `ω` read on its live part, and its named
  law there.
* `LabeledCopy.rootStep`, `LabeledCopy.forget` — the root step of a derivation from the root,
  and forgetting on the rooted labelled copy.
* `LabeledCopy.liveLift`, `LabeledCopy.liveForget` — a derivation of the live part read in the
  rooted labelled copy, and forgetting on the live part.
* `LabeledCopy.drawLaw` — the draw law of a weight table, a measure on the derivations of `G`
  from `s`.

## Main results

* `LabeledCopy.exists_pos_of_sum_eq_one` — a start law summing to one gives some value positive
  mass; `LabeledCopy.exists_root_pos` — so the root row of its completion is positive somewhere;
  `LabeledCopy.not_isStartRefused_iff` — a start law is not refused exactly when some value has
  positive mass.
* `LabeledCopy.isWeightTableOn_rootTable` — the completion by `π` of a nonnegative table is a
  weight table on the labelled copy, for a nonnegative `π`.
* `LabeledCopy.reach_rootTable_mem` — if a set of copies contains every start copy of positive
  start mass and is closed under the productions of positive weight, every rule the root reaches
  through the productions of positive weight of the completed table is the root or a copy in the
  set.
* `LabeledCopy.exists_pos_of_isMaskProductive`, `LabeledCopy.isLiveRefused_of_root_nonpos` — a
  formed live part gives some start value positive weight at the root; a root row with no positive
  weight refuses the live part.
* `LabeledCopy.isLiveRefused_iff` — the live part is refused exactly when the tree total at the root
  is zero.
* `LabeledCopy.liveTable_pos`, `LabeledCopy.isPreconditioned_livePart` — `ω` is strictly
  positive on the live part, which is preconditioned at the root.
* `LabeledCopy.isProperLaw_and_isSubcriticalLaw_liveRows` — on the live part, a size-weighted
  total finite at the root makes the named law proper and subcritical.
* `LabeledCopy.nodeCount_forget`, `LabeledCopy.nodeCount_liveForget` — a derivation from the
  root has one node more than its image under forgetting (on the live part too).
* `LabeledCopy.drawLaw_eq_map` — the draw law is the push-forward under forgetting of the
  derivation measure of the named law on the live part, from the root.
* `LabeledCopy.drawLaw_singleton` — when the named law on the live part is subcritical, the mass
  of a derivation `τ` of `G` is the sum, over the derivations of the live part forgetting to `τ`,
  of their probabilities under the named law.
* `LabeledCopy.isProbabilityMeasure_drawLaw` — when the named law on the live part is proper and
  subcritical, the draw law is a probability law.

## Modeling decisions

* **The value sets.** `Φ` is a family of finite types with decidable equality, all nonempty (the
  replicating duplication is formed only then); nothing forces `Φ s` to be a singleton, the root
  choosing the start value.
* **The root and its productions.** The rooted labelled copy is `Skeleton.addStart` over the
  replicating duplication, with production type `Φ s` at the root: one production per start
  value, each referencing `⟨s, a⟩` once, its `cost` field `0`. The copy does not depend on the
  start law; a start value of start mass zero is a root production of weight zero, outside the
  support.
* **The start law.** `π : Φ s → ℝ` is a bare function, read as the root row of a weight table
  (`IsWeightTableOn`, `rootTable`); nonnegativity and summing to one are hypotheses of the lemmas
  that need them. A start law with no positive value (`IsStartRefused`) leaves a root row with no
  positive weight, which refuses the live part (`isLiveRefused_of_root_nonpos`); the copy itself
  is not changed.
* **Weight tables.** A weight table on the labelled copy is a production function of the rooted
  labelled copy, nonnegative, with the value `π a` at the root production of every `a`
  (`IsWeightTableOn`); so `π` is nonnegative at every value. Its tree total, size-weighted total
  and named law on the live part are `NamedLaw.treeTotal`, `NamedLaw.sizeTotal` and
  `Skeleton.namedRows` of `liveTable`.
* **Live part.** The live part of `ω` is `Skeleton.productiveSupport ω r hr`, the restriction
  `Skeleton.restrictToKept` along the plain family `Skeleton.supportMask ω` at the root, formed
  under the proof `hr` that the root derives within that family (`IsLiveRefused` is its negation);
  `liveTable` is `Skeleton.supportTable`. No masked skeleton is formed. A copy reached only through
  productions of zero weight, or only through productions with a child from which no derivation
  finishes within the support, is not in it; `ω > 0` on every production it keeps. Every rule of
  it has a production and it is productive and preconditioned at the root
  (`Skeleton.restrictToKept_isPreconditioned_productive`), so no hypothesis of that kind is
  asked. Its derivations are read in the rooted labelled copy by the coarsening
  `Skeleton.restrictToKeptCoarsening` (`liveLift`).
* **Reach through the support.** The rules the root reaches through the productions of positive
  weight are read by `CountFlow.UsedReaches` along `Skeleton.supportMask ω`; no masked skeleton is
  formed for them.
* **Forgetting.** `forget` takes the root step (`Skeleton.addStartRoot`, a production of
  the root and the derivation of the replicating duplication below it) and erases the values
  below with `ReplicatingAnnotation.eraseValues`; `liveForget` first reads a derivation of the
  live part in the rooted labelled copy (`liveLift`).
* **The draw law.** `drawLaw` is `Measure.map liveForget` of `Skeleton.derivationMeasure`
  of `liveRows`, from the root. Properness of `liveRows` is an argument, as
  `Skeleton.derivationMeasure` takes it (`isProperLaw_and_isSubcriticalLaw_liveRows`
  supplies it); without subcriticality the derivation measure, hence the draw law, is the zero
  measure (its junk value). Nothing is installed: the draw law is a law the drawing layer draws
  from.

## Scope

This module defines the objects and proves the size relation of forgetting, the push-forward
form of the draw law, its point masses as fibre sums of the named law's probabilities, that it is
a probability law under proper subcritical named rows, that those rows are proper and subcritical
on the live part with a size-weighted total finite at the root, and when the live part is refused.
It does not express the point masses through the weights and the tree total, does not compute the
expected size of the draw law, and does not identify any particular draw law with a law defined
elsewhere.

## Tags

replicating duplication, start law, weight table, named law, push-forward, forgetting
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace LabeledCopy

open Skeleton ReplicatingDuplication ReplicatingAnnotation GrammarCoarsening

/-- A start law summing to one gives some start value positive mass. -/
theorem exists_pos_of_sum_eq_one {ι : Type*} [Fintype ι] {π : ι → ℝ} (h1 : ∑ a, π a = 1) :
    ∃ a, 0 < π a := by
  by_contra h
  push Not at h
  have : ∑ a, π a ≤ 0 := Finset.sum_nonpos fun a _ => h a
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] (s : V) (π : Φ s → ℝ)

/-! ### The rooted labelled copy -/

/-- The copy `⟨s, a⟩` of the start at a start value `a`, the child of its root production. -/
def startTarget (a : Φ s) : Σ R : V, Φ R := ⟨s, a⟩

variable [∀ R, Nonempty (Φ R)]

/-- **The rooted labelled copy** `Ĝ^Φ`: the replicating duplication of `G` by `Φ` with a fresh
root `none` whose productions are the start values `a`, every one of them, each referencing the
copy `⟨s, a⟩` once, at cost `0`. The start law is not part of the copy: it is the root row of a
weight table on it. -/
noncomputable def rootedCopy : Skeleton (Option (Σ R : V, Φ R)) :=
  (replicateGraph G Φ).addStart (startTarget Φ s)

/-! ### Weight tables on the labelled copy -/

/-- **A weight table on the rooted labelled copy**: a nonnegative weight on every production of
the rooted labelled copy whose value at the root production of every start value `a` is its start
mass `π a` (so the start law is nonnegative at every value). -/
structure IsWeightTableOn (ω : (rootedCopy G Φ s).ProdFun) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ x (p : (rootedCopy G Φ s).Production x), 0 ≤ ω x p
  /-- The root row is the start law. -/
  root_eq : ∀ a : Φ s, ω none a = π a

/-- **The completion of a weight table by the start law**: the table `ω₀` of the replicating
duplication at the copies, and the start mass `π a` at the root production of every start
value `a`. -/
noncomputable def rootTable (ω₀ : (replicateGraph G Φ).ProdFun) : (rootedCopy G Φ s).ProdFun :=
  (replicateGraph G Φ).addStartProdFun (startTarget Φ s) ω₀ π

/-- The completion of a nonnegative table by a nonnegative start law is a weight table on the
copy. -/
theorem isWeightTableOn_rootTable {ω₀ : (replicateGraph G Φ).ProdFun}
    (hω₀ : ∀ x (p : (replicateGraph G Φ).Production x), 0 ≤ ω₀ x p) (hπ : ∀ a, 0 ≤ π a) :
    IsWeightTableOn G Φ s π (rootTable G Φ s π ω₀) where
  nonneg
    | none, a => hπ a
    | some x, p => hω₀ x p
  root_eq _ := rfl

/-- **A start law with no positive value**: the start law is refused at the labelled-copy door. -/
def IsStartRefused {ι : Type} (π : ι → ℝ) : Prop := ∀ a, π a ≤ 0

/-- A start law is not refused exactly when some start value has positive mass. -/
theorem not_isStartRefused_iff {ι : Type} (π : ι → ℝ) : ¬ IsStartRefused π ↔ ∃ a, 0 < π a := by
  simp [IsStartRefused]

/-- **A start law summing to one leaves the root row of its completion positive somewhere.** -/
theorem exists_root_pos (ω₀ : (replicateGraph G Φ).ProdFun) (h1 : ∑ a, π a = 1) :
    ∃ a, 0 < rootTable G Φ s π ω₀ none a :=
  exists_pos_of_sum_eq_one h1

/-! ### The live part of a weight table -/

/-- **The live part of a weight table is refused**: the root does not derive within the
productions of positive weight. -/
def IsLiveRefused (ω : (rootedCopy G Φ s).ProdFun) : Prop :=
  ¬ (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none

/-- **The live part of a weight table** `ω`, formed when the root derives within the productions
of positive weight (`hr`): the restriction of the rooted labelled copy along the support of `ω`
at the root, which keeps the copies reached from the root through productions of positive weight
whose every child can finish, each with those productions. -/
noncomputable abbrev livePart (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    Skeleton {x // x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none
      hr} :=
  productiveSupport ω _ hr

/-- The root, as the start of the live part of `ω`. Here the live part is formed: the root derives
within the productions of positive weight. -/
noncomputable abbrev liveStart (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    {x // x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr} :=
  (rootedCopy G Φ s).keptStart _ none hr

/-- **The weight table read on its live part**: the weight of every kept production. Here the live
part is formed: the root derives within the productions of positive weight. -/
noncomputable abbrev liveTable (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    (livePart G Φ s ω hr).ProdFun :=
  supportTable ω hr

/-- **The named law of a weight table on its live part**: the rows of the named law of the table
read on the live part. Here the live part is formed: the root derives within the productions of
positive weight. JUNK VALUE: the junk of `Skeleton.namedRows` (`0` at a rule whose tree total is
infinite). -/
noncomputable abbrev liveRows (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    (livePart G Φ s ω hr).ProdFun :=
  (livePart G Φ s ω hr).namedRows (liveTable G Φ s ω hr)

/-- The weight table is strictly positive on every production its live part keeps. Here the live
part is formed: the root derives within the productions of positive weight. -/
theorem liveTable_pos (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (x : {x // x ∈ (rootedCopy G Φ s).keptReachSet ((rootedCopy G Φ s).supportMask ω) none hr})
    (p : (livePart G Φ s ω hr).Production x) :
    0 < liveTable G Φ s ω hr x p :=
  supportTable_pos ω hr x p

/-- The live part is preconditioned at the root. -/
theorem isPreconditioned_livePart (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    (livePart G Φ s ω hr).IsPreconditioned (liveStart G Φ s ω hr) :=
  (restrictToKept_isPreconditioned_productive _ _ hr).1

/-- **The named law on the live part, with a size-weighted total finite at the root, is proper and
subcritical.** Here the live part is formed: the root derives within the productions of positive
weight. -/
theorem isProperLaw_and_isSubcriticalLaw_liveRows (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hsize : NamedLaw.sizeTotal (liveTable G Φ s ω hr) (liveStart G Φ s ω hr) ≠ ⊤) :
    (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr) ∧
      (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr) := by
  obtain ⟨hpre, hG⟩ := restrictToKept_isPreconditioned_productive _ _ hr
  have hpos := liveTable_pos G Φ s ω hr
  have h := NamedLaw.door_of_start hG hpre hpos hsize
  obtain ⟨-, -, hP, -, hsub, -⟩ := NamedLaw.door hG hpos h
  exact ⟨hP, hsub⟩

/-- A formed live part gives some start value positive weight at the root. -/
theorem exists_pos_of_isMaskProductive (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none) :
    ∃ a, 0 < ω none a := by
  cases hr with
  | step p hp _ => exact ⟨p, ((rootedCopy G Φ s).mem_supportMask ω p).1 hp⟩

/-- **A root row with no positive weight refuses the live part.** -/
theorem isLiveRefused_of_root_nonpos (ω : (rootedCopy G Φ s).ProdFun)
    (h : ∀ a, ω none a ≤ 0) : IsLiveRefused G Φ s ω := fun hr => by
  obtain ⟨a, ha⟩ := exists_pos_of_isMaskProductive G Φ s ω hr
  exact absurd (h a) (not_le.2 ha)

/-- **A derivation of the live part read in the rooted labelled copy**: the same derivation, from
the root, with its rules and productions read in the rooted labelled copy. Here the live part is
formed: the root derives within the productions of positive weight. -/
noncomputable def liveLift (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr)) :
    (rootedCopy G Φ s).Derivation none :=
  ((rootedCopy G Φ s).restrictToKeptCoarsening _ none hr).forget _ t

/-! ### Forgetting -/

/-- A derivation from the root of the rooted labelled copy has a root step (the start has a value).
-/
theorem isSome_addStartRoot (τ : (rootedCopy G Φ s).Derivation none) :
    ((replicateGraph G Φ).addStartRoot (startTarget Φ s) τ rfl).isSome := by
  cases τ with
  | node i ch => rfl

/-- **The live part is refused exactly when the tree total at the root is zero**, for any weight
table on the rooted labelled copy. -/
theorem isLiveRefused_iff (ω : (rootedCopy G Φ s).ProdFun) :
    IsLiveRefused G Φ s ω ↔ NamedLaw.treeTotal ω none = 0 := by
  unfold IsLiveRefused
  rw [(rootedCopy G Φ s).isMaskProductive_support_iff ω none, not_not]

/-- **The root step** of a derivation from the root of the rooted labelled copy: its start value `a`
and the derivation of the replicating duplication below it, from the copy `⟨s, a⟩`. -/
noncomputable def rootStep (τ : (rootedCopy G Φ s).Derivation none) :
    Σ a : Φ s, (replicateGraph G Φ).Derivation (startTarget Φ s a) :=
  ((replicateGraph G Φ).addStartRoot (startTarget Φ s) τ rfl).get
    (isSome_addStartRoot G Φ s τ)

/-- **Forgetting** on the rooted labelled copy: a derivation from the root goes to the derivation
of `G` from `s` obtained by dropping the root and sending every copy to its rule and every
replicated production to its base production. -/
noncomputable def forget (τ : (rootedCopy G Φ s).Derivation none) : G.Derivation s :=
  eraseValues (rootStep G Φ s τ).2

/-- **A derivation from the root of the rooted labelled copy has one node more than its image under
forgetting.** -/
theorem nodeCount_forget (τ : (rootedCopy G Φ s).Derivation none) :
    DerivationLaw.nodeCount τ = DerivationLaw.nodeCount (forget G Φ s τ) + 1 := by
  have h := uses_of_addStartRoot_eq_some (G := replicateGraph G Φ) (startTarget Φ s)
    (Option.some_get (isSome_addStartRoot G Φ s τ)).symm
  have e : DerivationLaw.nodeCount (forget G Φ s τ) =
      DerivationLaw.nodeCount (rootStep G Φ s τ).2 :=
    (congrArg DerivationLaw.nodeCount (forget_eraseCoarsening _).symm).trans
      (Coarsening.nodeCount_forget _ _)
  rw [e, ← Derivation.card_uses, ← Derivation.card_uses, rootStep]
  exact (congrArg Multiset.card h).trans (by rw [Multiset.card_cons, Multiset.card_map])

/-- **Forgetting on the live part**: a derivation of the live part from the root, read in the rooted
labelled copy and forgotten there. Here the live part is formed: the root derives within the
productions of positive weight. -/
noncomputable def liveForget (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr)) : G.Derivation s :=
  forget G Φ s (liveLift G Φ s ω hr t)

/-- **A derivation of the live part from the root has one node more than its image under
forgetting.** Here the live part is formed: the root derives within the productions of positive
weight. -/
theorem nodeCount_liveForget (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr)) :
    DerivationLaw.nodeCount t = DerivationLaw.nodeCount (liveForget G Φ s ω hr t) + 1 :=
  (Coarsening.nodeCount_forget ((rootedCopy G Φ s).restrictToKeptCoarsening _ none hr) t).symm.trans
    (nodeCount_forget G Φ s (liveLift G Φ s ω hr t))

/-! ### The draw law -/

/-- **The draw law** of a weight table `ω` on the rooted labelled copy: the image under forgetting
of the derivation law, from the root, of the named law of `ω` on its live part. The live part is
assumed formed and the named law proper (both arguments); it is the zero measure when the named
law is not subcritical. -/
noncomputable def drawLaw (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr)) : Measure (G.Derivation s) :=
  Measure.map (liveForget G Φ s ω hr)
    ((livePart G Φ s ω hr).derivationMeasure _ hQ (liveStart G Φ s ω hr))

/-- The draw law is the push-forward under forgetting of the derivation measure of the named law on
the live part, from the root. Here the live part is formed (the root derives within the productions
of positive weight) and the named law on it is proper. -/
theorem drawLaw_eq_map (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr)) :
    drawLaw G Φ s ω hr hQ = Measure.map (liveForget G Φ s ω hr)
      ((livePart G Φ s ω hr).derivationMeasure _ hQ (liveStart G Φ s ω hr)) :=
  rfl

open Classical in
/-- **The mass of a derivation is a fibre sum**: when the named law on the live part is subcritical,
the draw law gives `τ` the sum, over the derivations of the live part from the root that forget to
`τ`, of their probabilities under the named law. Here the live part is formed (the root derives
within the productions of positive weight) and the named law on it is proper. -/
theorem drawLaw_singleton (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) (τ : G.Derivation s) :
    drawLaw G Φ s ω hr hQ {τ} =
      ∑' t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
        if liveForget G Φ s ω hr t = τ then ENNReal.ofReal (t.prob (liveRows G Φ s ω hr))
        else 0 := by
  rw [drawLaw, Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete),
    SizeEquipartition.derivationMeasure_eq_tsum hQ hsub]
  refine tsum_congr fun t => ?_
  simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]

/-- **The draw law is a probability law** when the named law on the live part is proper and
subcritical. Here the live part is formed: the root derives within the productions of positive
weight. -/
theorem isProbabilityMeasure_drawLaw (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) :
    IsProbabilityMeasure (drawLaw G Φ s ω hr hQ) := by
  have := isProbabilityMeasure_derivationMeasure hQ hsub (liveStart G Φ s ω hr)
  exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable

section

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
  [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (π : Φ s → ℝ)

/-- **The reach of a completed table stays in a closed set of copies**: if a set `I` of copies
contains every start copy of positive start mass and is closed under the productions of positive
weight of `ω₀`, every rule the root of the rooted labelled copy reaches through the productions of
positive weight of the completed table is the root or a copy in `I`. -/
theorem reach_rootTable_mem {ω₀ : (replicateGraph G Φ).ProdFun} (I : Set (Σ R : V, Φ R))
    (hIs : ∀ a, 0 < π a → (⟨s, a⟩ : Σ R : V, Φ R) ∈ I)
    (hIstep : ∀ x ∈ I, ∀ e : (replicateGraph G Φ).Production x, 0 < ω₀ x e →
      ∀ y, (replicateGraph G Φ).mult x e y ≠ 0 → y ∈ I)
    {x : Option (Σ R : V, Φ R)} (hx : CountFlow.UsedReaches (rootedCopy G Φ s)
      (fun T q => q ∈ (rootedCopy G Φ s).supportMask (rootTable G Φ s π ω₀) T) none x) :
    x = none ∨ ∃ y ∈ I, x = some y := by
  induction hx with
  | refl => exact Or.inl rfl
  | @step T S _ q hq hm ih =>
    right
    rcases ih with rfl | ⟨y, hy, rfl⟩
    · refine ⟨⟨s, q⟩, hIs _ (((rootedCopy G Φ s).mem_supportMask
        (rootTable G Φ s π ω₀) q).1 hq), ?_⟩
      by_contra hne
      exact hm (if_neg hne)
    · cases S with
      | none => exact absurd rfl hm
      | some z =>
        exact ⟨z, hIstep y hy q (((rootedCopy G Φ s).mem_supportMask
          (rootTable G Φ s π ω₀) q).1 hq) z hm, rfl⟩

end

end LabeledCopy

end PricedGrammars
