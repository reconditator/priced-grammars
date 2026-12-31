/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeEmphasis
public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.DepthLimit
public import PricedGrammars.StructureChange.Duplication
public import PricedGrammars.StructureChange.Factoring

/-!
# The production correspondence of each change of skeleton

Every change of skeleton in this library is a construction on `Skeleton`, and each
construction says, production by production, where a production of the new skeleton comes from.
This file reads that off as a `ProdCorrespondence` for every construction:

* the six elementary operations — adding productions at existing rules (`ChangeRecord.unmask`),
  grafting fresh rules (`ChangeRecord.reinstateRules`, a fresh start `Skeleton.addStart`,
  a disjoint sum `Skeleton.sigmaGraph`), duplicating a rule
  (`Skeleton.duplicate`), merging (`Merge`), masking (`Skeleton.maskSub`, in
  `ChangeEmphasis`) and pruning to the reach of a start (`Skeleton.precondition`, in
  `ChangeEmphasis`; a change of start alone changes no skeleton);
* the composite changes — a split, a replicating duplication (annotation), a lift, the
  restriction to the productive part, a union, a composition, the constrained grammar of a tree
  automaton, the replication by the depths, the grow, full and ramped skeletons, and the
  factoring of a production through a fresh rule.

Under an addition or a graft an old production comes from itself and an added or grafted one is
new; under a duplication or a replication a copy comes from its original; under a merge an image
comes from every production it identifies; under a mask, a pruning or a restriction a surviving
production comes from itself. A composite change's correspondence is the composite of its
steps' where the construction is a composite of other steps, with an unfolding lemma giving
the resulting pairs directly.

## Main definitions

* `ProdCorrespondence.add`, `ProdCorrespondence.graft`, `ProdCorrespondence.addStart`,
  `ProdCorrespondence.sigmaSummand` — additions and grafts.
* `ProdCorrespondence.duplication`, `ProdCorrespondence.split`, `ProdCorrespondence.merge`,
  `ProdCorrespondence.annotation` — duplication, split, merge, replicating duplication.
* `ProdCorrespondence.lift` — the lift of a set of blocks; the lifted productions are new.
* `ProdCorrespondence.restrictToProductive` — the restriction to the productive part at a
  productive start; `ProdCorrespondence.productiveRestriction` — the restriction to the productive
  part without a start; `ProdCorrespondence.restrictToKept` — the restriction along a kept family.
* `ProdCorrespondence.unionSummand`, `ProdCorrespondence.compose` — a union seen from one summand,
  and a composition seen from the outer grammar.
* `ProdCorrespondence.constrain` — the constrained grammar of a tree automaton.
* `ProdCorrespondence.grow`, `ProdCorrespondence.full`, `ProdCorrespondence.rampedGrow`,
  `ProdCorrespondence.rampedFull` — depth limits.
* `ProdCorrespondence.factoring` — the factoring of a production through a fresh rule.

## Main results

Unfolding lemmas for each correspondence (which productions are paired, which are new), and
`ProdCorrespondence.duplication_eq_ofCoarsening` tying the correspondence of a duplication to
the forgetting arrow of the construction.

## Modeling decisions

* **Read off the construction.** Each correspondence is a function of the construction
  this library defines for that change; nothing here re-models a change. A composite construction
  gets the composite of its steps' correspondences (`comp`).
* **Replicas and copies come from their original.** Under a replicating duplication every
  replica `(p, c)` comes from `p` (the production map of the erasing arrow); under a duplication
  every copy of a production comes from that production (the production map of the forgetting
  arrow).
* **The factored production is new.** Factoring replaces the production `p` by a production with a
  different body (an addition followed by a mask of `p`), so the factored production and the one
  production of the fresh rule are both new; every other production comes from itself.
* **A composition.** A production of the outer grammar referencing the replaced rule has its body
  changed (an addition followed by a mask), so it is new; the inner grammar's productions are
  grafted, so new; every other outer production comes from itself.
* **A graft.** `ChangeRecord.reinstateRules` also carries references from old productions into
  the fresh rules (`RuleRecord.out`); it is a graft when those are zero. The correspondence pairs
  every old production with itself either way; it is the graft's correspondence on records with
  `out = 0`.
* **Ramped skeletons.** A production of a ramped skeleton at the summand of bound `K` comes from
  the production it copies at that bound; the fresh start productions are new.

## Scope

Objects and unfolding lemmas only. Nothing here reads a charge, proves that an emphasis vanishes
or is one-valued under any family, or proves anything about pricing, derivations or laws. No
correspondence is claimed to be independent of the construction it is read off. A fresh start
(`addStart`, hence a union's and the constrained grammar's) takes a nonempty index type, the
replication by value sets (`annotation`) a value at every rule, and the constrained grammar a
nonempty state type.

## Tags

structure change, production correspondence, duplication, merge, annotation, lift, mask,
restriction, union, composition, constraint, depth limit, factoring
-/

@[expose] public section

namespace PricedGrammars

namespace ProdCorrespondence

open GrammarCoarsening Skeleton

/-! ### Additions and grafts -/

section AddGraft

variable {U : Type} [Fintype U] (H : Skeleton U)

/-- **The correspondence of an addition** of the recorded productions `r` at the rules of `H`
(`ChangeRecord.unmask`): an old production with itself; an added production is new. -/
def add (r : ChangeRecord.DeletedProductions U) : ProdCorrespondence H (ChangeRecord.unmask H r) :=
  ofImage fun e => ⟨e.1, Sum.inl e.2⟩

/-- Unfolding the correspondence of an addition. -/
@[simp]
theorem add_pairs (r : ChangeRecord.DeletedProductions U) (e' : Prods (ChangeRecord.unmask H r))
    (e : Prods H) :
    (add H r).Pairs e' e ↔ (⟨e.1, Sum.inl e.2⟩ : Prods (ChangeRecord.unmask H r)) = e' :=
  Iff.rfl

/-- **The correspondence of a graft** of the recorded rules `r` (`ChangeRecord.reinstateRules`):
an old production with itself; a production of a grafted rule is new. -/
def graft {D : Type} [Fintype D] (r : ChangeRecord.RuleRecord H D) :
    ProdCorrespondence H (ChangeRecord.reinstateRules H r) :=
  ofImage fun e => ⟨Sum.inl e.1, e.2⟩

/-- Unfolding the correspondence of a graft. -/
@[simp]
theorem graft_pairs {D : Type} [Fintype D] (r : ChangeRecord.RuleRecord H D)
    (e' : Prods (ChangeRecord.reinstateRules H r)) (e : Prods H) :
    (graft H r).Pairs e' e ↔ (⟨Sum.inl e.1, e.2⟩ : Prods (ChangeRecord.reinstateRules H r)) = e' :=
  Iff.rfl

end AddGraft

section FreshStart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The correspondence of a fresh start** (`Skeleton.addStart`): an old production with
itself; a production of the fresh start rule is new. -/
def addStart {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V) :
    ProdCorrespondence G (G.addStart target) :=
  ofImage fun e => ⟨some e.1, e.2⟩

/-- Unfolding the correspondence of a fresh start. -/
@[simp]
theorem addStart_pairs {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)
    (e' : Prods (G.addStart target)) (e : Prods G) :
    (addStart G target).Pairs e' e ↔ (⟨some e.1, e.2⟩ : Prods (G.addStart target)) = e' :=
  Iff.rfl

end FreshStart

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]
  (G : ∀ i, Skeleton (V i))

/-- **The correspondence of a summand in a disjoint sum** (`Skeleton.sigmaGraph`): a
production of `G i` with itself; the other summands' productions are grafted, so new. -/
def sigmaSummand (i : ι) : ProdCorrespondence (G i) (sigmaGraph G) :=
  ofImage fun e => ⟨⟨i, e.1⟩, e.2⟩

/-- Unfolding the correspondence of a summand. -/
@[simp]
theorem sigmaSummand_pairs (i : ι) (e' : Prods (sigmaGraph G)) (e : Prods (G i)) :
    (sigmaSummand G i).Pairs e' e ↔ (⟨⟨i, e.1⟩, e.2⟩ : Prods (sigmaGraph G)) = e' := Iff.rfl

/-- **The correspondence of a union seen from the summand `G i`** (`Skeleton.unionGraph`):
the disjoint sum, then the fresh start. A production of `G i` comes from itself; the other
summands' productions and the fresh start productions are new. -/
def unionSummand [Nonempty ι] [∀ i, DecidableEq (V i)] (s : ∀ i, V i) (i : ι) :
    ProdCorrespondence (G i) (unionGraph G s) :=
  (sigmaSummand G i).comp (addStart (sigmaGraph G) (unionTarget s))

/-- Unfolding the correspondence of a union seen from a summand. -/
@[simp]
theorem unionSummand_pairs [Nonempty ι] [∀ i, DecidableEq (V i)] (s : ∀ i, V i) (i : ι)
    (e' : Prods (unionGraph G s)) (e : Prods (G i)) :
    (unionSummand G s i).Pairs e' e ↔
      (⟨some ⟨i, e.1⟩, e.2⟩ : Prods (unionGraph G s)) = e' := by
  constructor
  · rintro ⟨e₁, h₂, h₁⟩
    obtain rfl := (sigmaSummand_pairs G i e₁ e).1 h₁
    exact (addStart_pairs _ _ e' _).1 h₂
  · rintro rfl
    exact ⟨⟨⟨i, e.1⟩, e.2⟩, rfl, rfl⟩

end Sigma

/-! ### Duplication, split, merge, annotation -/

section Duplication

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (A : V) (F : Type*)
  [Fintype F] [DecidableEq F]

/-- **The correspondence of a duplication** of `A` by the copy set `F` and the occurrence
assignment `(featOut, featSelf)` (`Skeleton.duplicate`): a production of a copy with the
production of `A` it copies, and every other production with itself — the production map of the
forgetting arrow `duplicationCoarsening`. -/
noncomputable def duplication
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    ProdCorrespondence G (G.duplicate A F featOut featSelf) :=
  ofMap fun e => ⟨forgetCopies A F e.1, e.2⟩

/-- Unfolding the correspondence of a duplication. -/
@[simp]
theorem duplication_pairs
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (e' : Prods (G.duplicate A F featOut featSelf)) (e : Prods G) :
    (duplication G A F featOut featSelf).Pairs e' e ↔
      (⟨forgetCopies A F e'.1, e'.2⟩ : Prods G) = e := Iff.rfl

/-- The correspondence of a duplication is that of its forgetting arrow. -/
theorem duplication_eq_ofCoarsening
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    duplication G A F featOut featSelf =
      ofCoarsening (G.duplicationCoarsening A F featOut featSelf) := rfl

/-- **The correspondence of a split** by the occurrence feature `feat` (`Skeleton.split`):
the duplication whose self-assignment reads the occurrence alone. -/
noncomputable def split (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F) :
    ProdCorrespondence G (G.split A F feat) :=
  duplication G A F feat fun p x _ => feat A p x

/-- Unfolding the correspondence of a split. -/
@[simp]
theorem split_pairs (feat : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (e' : Prods (G.split A F feat)) (e : Prods G) :
    (split G A F feat).Pairs e' e ↔ (⟨forgetCopies A F e'.1, e'.2⟩ : Prods G) = e := Iff.rfl

end Duplication

section Merge

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {s : V}
  {H : Skeleton W}

/-- **The correspondence of a merge** `μ` of `G` onto `H` (`Merge`): a production of `H`
comes from every production of `G` that `μ` sends to it (`merge_pairs`). -/
def merge (μ : Merge G s H) : ProdCorrespondence G H :=
  ofCoarseningImage μ.toCoarsening

/-- Unfolding the correspondence of a merge. -/
@[simp]
theorem merge_pairs (μ : Merge G s H) (e' : Prods H) (e : Prods G) :
    (merge μ).Pairs e' e ↔ μ.imgProd e = e' := Iff.rfl

end Merge

section Annotation

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (Φ : V → Type)
  [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)]

/-- **The correspondence of a replicating duplication** by the value sets `Φ`
(`ReplicatingDuplication.replicateGraph`): a replica `(p, c)` at a copy `(R, j)` with the
production `p` of `R` it replicates. -/
def annotation : ProdCorrespondence G (ReplicatingDuplication.replicateGraph G Φ) :=
  ofMap fun e => ⟨e.1.1, e.2.1⟩

/-- Unfolding the correspondence of a replicating duplication. -/
@[simp]
theorem annotation_pairs (e' : Prods (ReplicatingDuplication.replicateGraph G Φ)) (e : Prods G) :
    (annotation G Φ).Pairs e' e ↔ (⟨e'.1.1, e'.2.1⟩ : Prods G) = e := Iff.rfl

end Annotation

/-! ### Lift -/

section Lift

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (ℬ : BlockLift.BlockSet G)

/-- **The correspondence of a lift** of the blocks `ℬ` (`BlockLift.liftGraph`): a base production
with itself; a lifted production is new. -/
noncomputable def lift : ProdCorrespondence G (BlockLift.liftGraph G ℬ) :=
  ofImage fun e => ⟨e.1, Sum.inl e.2⟩

/-- Unfolding the correspondence of a lift. -/
@[simp]
theorem lift_pairs (e' : Prods (BlockLift.liftGraph G ℬ)) (e : Prods G) :
    (lift G ℬ).Pairs e' e ↔ (⟨e.1, Sum.inl e.2⟩ : Prods (BlockLift.liftGraph G ℬ)) = e' :=
  Iff.rfl

/-- A lifted production is new. -/
theorem isNew_lift_inr (R : V) (β : BlockLift.blocksAt G ℬ R) :
    (lift G ℬ).IsNew ⟨R, Sum.inr β⟩ := by
  rintro ⟨S, p⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  exact Sum.inl_ne_inr (eq_of_heq h)

end Lift

/-! ### Restriction to the productive part -/

section Restriction

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The correspondence of the restriction to the productive part at a productive start `s`**
(`Skeleton.restrictToProductive`): a kept production of a surviving rule with itself. -/
noncomputable def restrictToProductive (s : V) (hs : G.IsProductive s) :
    ProdCorrespondence G (G.restrictToProductive s hs) :=
  ofMap fun e => ⟨e.1.1, e.2.1⟩

/-- Unfolding the correspondence of the restriction to the productive part at a productive start. -/
@[simp]
theorem restrictToProductive_pairs (s : V) (hs : G.IsProductive s)
    (e' : Prods (G.restrictToProductive s hs)) (e : Prods G) :
    (restrictToProductive G s hs).Pairs e' e ↔ (⟨e'.1.1, e'.2.1⟩ : Prods G) = e := Iff.rfl

/-- **The correspondence of the restriction to the productive part without a start**
(`Skeleton.productiveRestriction`): a kept production of a productive rule with itself. -/
noncomputable def productiveRestriction : ProdCorrespondence G G.productiveRestriction :=
  ofMap fun e => ⟨e.1.1, e.2.1⟩

/-- Unfolding the correspondence of the restriction to the productive part without a start. -/
@[simp]
theorem productiveRestriction_pairs (e' : Prods G.productiveRestriction) (e : Prods G) :
    (productiveRestriction G).Pairs e' e ↔ (⟨e'.1.1, e'.2.1⟩ : Prods G) = e := Iff.rfl

/-- **The correspondence of the restriction along a kept family `K` at a start `s` that derives
within `K`** (`Skeleton.restrictToKept`): a kept production of a surviving rule with itself. -/
noncomputable def restrictToKept (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) : ProdCorrespondence G (G.restrictToKept K s hs) :=
  ofMap fun e => ⟨e.1.1, e.2.1⟩

/-- Unfolding the correspondence of the restriction along a kept family at a start that derives
within it. -/
@[simp]
theorem restrictToKept_pairs (K : ∀ R, Finset (G.Production R)) (s : V)
    (hs : G.IsMaskProductive K s) (e' : Prods (G.restrictToKept K s hs)) (e : Prods G) :
    (restrictToKept G K s hs).Pairs e' e ↔ (⟨e'.1.1, e'.2.1⟩ : Prods G) = e := Iff.rfl

end Restriction

/-! ### Composition -/

section Compose

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- The origin of a production of the composition `G₁[X := s₂]`: a production of `G₁`
referencing no `X` comes from itself; a redirected production (it referenced `X`) and a
production of `G₂` have none. -/
def composeProdOrigin : Prods (composeGraph G₁ X G₂ s₂) → Option (Prods G₁)
  | ⟨.inl R, p⟩ => if G₁.mult R.1 p X = 0 then some ⟨R.1, p⟩ else none
  | ⟨.inr _, _⟩ => none

/-- **The correspondence of a composition** `G₁[X := s₂]` (`Skeleton.composeGraph`), seen
from `G₁`: a production referencing no `X` with itself; a redirected production and a production
of `G₂` are new. -/
def compose : ProdCorrespondence G₁ (composeGraph G₁ X G₂ s₂) :=
  ofPartialMap (composeProdOrigin G₁ X G₂ s₂)

/-- Unfolding the correspondence of a composition. -/
@[simp]
theorem compose_pairs (e' : Prods (composeGraph G₁ X G₂ s₂)) (e : Prods G₁) :
    (compose G₁ X G₂ s₂).Pairs e' e ↔ composeProdOrigin G₁ X G₂ s₂ e' = some e := Iff.rfl

/-- A production of `G₁` referencing no `X` comes from itself under a composition. -/
theorem composeProdOrigin_inl_of_mult_eq_zero (R : {R : V₁ // R ≠ X}) (p : G₁.Production R.1)
    (h : G₁.mult R.1 p X = 0) :
    composeProdOrigin G₁ X G₂ s₂ ⟨.inl R, p⟩ = some ⟨R.1, p⟩ := by
  simp [composeProdOrigin, h]

end Compose

/-! ### The constrained grammar of a tree automaton -/

section Constrain

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The correspondence of the constrained grammar** of the tree automaton `𝒜` at the start `s`
(`TreeAutomaton.constrainedGrammar`, formed when the constraint is not refused, `hs`): the
replication by the states, the fresh start with one production per state, and the restriction
along the transitions (the kept family `TreeAutomaton.constraintKept`). A kept production `(p, c)`
at a surviving state copy `(R, q)` comes from `p`; a fresh start production is new. -/
noncomputable def constrain (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    ProdCorrespondence G (𝒜.constrainedGrammar s hs) :=
  ((annotation G fun _ => Q).comp
    (addStart (ReplicatingDuplication.replicateGraph G fun _ => Q)
      (TreeAutomaton.stateTarget s))).comp
    (restrictToKept _ (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs))

/-- A production at a surviving state copy of the constrained grammar comes from the production it
replicates. Here the constraint by the automaton is not refused at the start. -/
@[simp]
theorem constrain_pairs_some (s : V) (hs : ¬ 𝒜.IsConstrainRefused s) (x : Σ _ : V, Q)
    (hx : some x ∈ (TreeAutomaton.productStart G Q s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (p : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩) (e : Prods G) :
    (constrain 𝒜 s hs).Pairs ⟨⟨some x, hx⟩, p⟩ e ↔ (⟨x.1, p.1.1⟩ : Prods G) = e := by
  constructor
  · rintro ⟨e₂, h₂, e₁, h₁, h₀⟩
    obtain rfl := (restrictToKept_pairs _ _ _ _ _ e₂).1 h₂
    have key := congrArg (fun z : Prods (TreeAutomaton.productStart G Q s) =>
      match z with
      | ⟨none, _⟩ => none
      | ⟨some y, q⟩ => some (⟨y.1, q.1⟩ : Prods G)) ((addStart_pairs _ _ _ _).1 h₁)
    have key' : (⟨e₁.1.1, e₁.2.1⟩ : Prods G) = ⟨x.1, p.1.1⟩ := Option.some.inj key
    obtain rfl := (annotation_pairs _ _ _ e).1 h₀
    exact key'.symm
  · rintro rfl
    exact ⟨⟨some x, p.1⟩, rfl, ⟨x, p.1⟩, rfl, rfl⟩

end Constrain

/-! ### Depth limits -/

section Depth

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

variable (s : V) (K : ℕ) [NeZero K]

/-- **The correspondence of the grow skeleton** `G^{≤K}` (`Skeleton.growGrammar`): the replication
by the depths, then the restriction along the depth kept set from the start at depth `0`. A kept
production at a surviving copy `(R, d)` comes from the production of `R` it replicates. Here the
bound `K` is positive, and the grow skeleton is not refused at it. -/
noncomputable def grow (hs : ¬ G.IsGrowRefused s K) : ProdCorrespondence G (G.growGrammar s K hs) :=
  (annotation G fun _ => Fin K).comp
    (restrictToKept _ (G.depthMask K) (depthStart s K) (G.isMaskProductive_of_not_isGrowRefused hs))

/-- Unfolding the correspondence of the grow skeleton. Here the bound `K` is positive, and the grow
skeleton is not refused at it. -/
@[simp]
theorem grow_pairs (hs : ¬ G.IsGrowRefused s K) (e' : Prods (G.growGrammar s K hs))
    (e : Prods G) :
    (grow G s K hs).Pairs e' e ↔ (⟨e'.1.1.1, G.depthForgetProduction e'.2.1⟩ : Prods G) = e := by
  constructor
  · rintro ⟨e₁, h₂, h₁⟩
    obtain rfl := (restrictToKept_pairs _ _ _ _ _ e₁).1 h₂
    exact (annotation_pairs G _ _ e).1 h₁
  · rintro rfl
    exact ⟨⟨e'.1.1, e'.2.1⟩, rfl, rfl⟩

/-- **The correspondence of the full skeleton** `G^{=K}` (`Skeleton.fullGrammar`): the replication
by the depths, then the restriction along the full kept set from the start at depth `0`. Here the
bound `K` is positive, and the full skeleton is not refused at it. -/
noncomputable def full (hs : ¬ G.IsFullRefused s K) : ProdCorrespondence G (G.fullGrammar s K hs) :=
  (annotation G fun _ => Fin K).comp
    (restrictToKept _ (G.fullMask K) (depthStart s K) (G.isMaskProductive_of_not_isFullRefused hs))

/-- Unfolding the correspondence of the full skeleton. Here the bound `K` is positive, and the full
skeleton is not refused at it. -/
@[simp]
theorem full_pairs (hs : ¬ G.IsFullRefused s K) (e' : Prods (G.fullGrammar s K hs))
    (e : Prods G) :
    (full G s K hs).Pairs e' e ↔ (⟨e'.1.1.1, e'.2.1.1⟩ : Prods G) = e := by
  constructor
  · rintro ⟨e₁, h₂, h₁⟩
    obtain rfl := (restrictToKept_pairs _ _ _ _ _ e₁).1 h₂
    exact (annotation_pairs G _ _ e).1 h₁
  · rintro rfl
    exact ⟨⟨e'.1.1, e'.2.1⟩, rfl, rfl⟩

end Depth

section Ramp

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (K₁ K₂ : ℕ)
  [NeZero K₁]

section Grow

variable (hle : K₁ ≤ K₂) (hr : ¬ G.IsGrowRefused s K₁)

/-- The origin of a production of the ramped grow skeleton: at the summand of bound `K` the
production of `G` it copies; none at the fresh start. Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp,
and the grow skeleton is not refused at `K₁`. -/
noncomputable def rampedGrowOrigin : Prods (G.rampedGrow s K₁ K₂ hle hr) → Option (Prods G)
  | ⟨none, _⟩ => none
  | ⟨some ⟨_, x⟩, p⟩ => some ⟨x.1.1, G.depthForgetProduction p.1⟩

/-- **The correspondence of the ramped grow skeleton** over `K₁ ≤ K ≤ K₂` (`Skeleton.rampedGrow`):
at the summand of bound `K`, the grow correspondence at `K`; the fresh start productions are new.
Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp, and the grow skeleton is not refused at `K₁`. -/
noncomputable def rampedGrow : ProdCorrespondence G (G.rampedGrow s K₁ K₂ hle hr) :=
  ofPartialMap (rampedGrowOrigin G s K₁ K₂ hle hr)

/-- A production of the ramped grow skeleton at the summand of bound `K` is paired as the grow
correspondence at `K` pairs it. Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp, and the grow skeleton
is not refused at `K₁`. -/
theorem rampedGrow_pairs_some (i : Fin (K₂ + 1 - K₁))
    (x : G.GrowRule s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
    (p : (G.growGrammar s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i)).Production x)
    (e : Prods G) :
    (rampedGrow G s K₁ K₂ hle hr).Pairs ⟨some ⟨i, x⟩, p⟩ e ↔
      (grow G s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i)).Pairs ⟨x, p⟩ e := by
  simp only [rampedGrow, ofPartialMap_pairs, grow_pairs, rampedGrowOrigin, Option.some.injEq]

/-- A fresh start production of the ramped grow skeleton is new. Here `1 ≤ K₁ ≤ K₂` are the bounds
of the ramp, and the grow skeleton is not refused at `K₁`. -/
theorem isNew_rampedGrow_none (p : (G.rampedGrow s K₁ K₂ hle hr).Production none) :
    (rampedGrow G s K₁ K₂ hle hr).IsNew ⟨none, p⟩ := by
  rw [rampedGrow, isNew_ofPartialMap_iff]
  rfl

end Grow

section Full

variable (hle : K₁ ≤ K₂) (hr : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc K₁ K₂ → ¬ G.IsFullRefused s K)

/-- The origin of a production of the ramped full skeleton: at the summand of bound `K` the
production of `G` it copies; none at the fresh start. Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp,
and the full skeleton is refused at no bound from `K₁` to `K₂`. -/
noncomputable def rampedFullOrigin : Prods (G.rampedFull s K₁ K₂ hle hr) → Option (Prods G)
  | ⟨none, _⟩ => none
  | ⟨some ⟨_, x⟩, p⟩ => some ⟨x.1.1, p.1.1⟩

/-- **The correspondence of the ramped full skeleton** over `K₁ ≤ K ≤ K₂` (`Skeleton.rampedFull`):
at the summand of bound `K`, the full correspondence at `K`; the fresh start productions are new.
Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp, and the full skeleton is refused at no bound from
`K₁` to `K₂`. -/
noncomputable def rampedFull : ProdCorrespondence G (G.rampedFull s K₁ K₂ hle hr) :=
  ofPartialMap (rampedFullOrigin G s K₁ K₂ hle hr)

/-- A production of the ramped full skeleton at the summand of bound `K` is paired as the full
correspondence at `K` pairs it. Here `1 ≤ K₁ ≤ K₂` are the bounds of the ramp, and the full skeleton
is refused at no bound from `K₁` to `K₂`. -/
theorem rampedFull_pairs_some (i : Fin (K₂ + 1 - K₁))
    (x : G.FullRule s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
    (p : (G.fullGrammar s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i))).Production x)
    (e : Prods G) :
    (rampedFull G s K₁ K₂ hle hr).Pairs ⟨some ⟨i, x⟩, p⟩ e ↔
      (full G s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i))).Pairs ⟨x, p⟩ e := by
  simp only [rampedFull, ofPartialMap_pairs, full_pairs, rampedFullOrigin, Option.some.injEq]

/-- A fresh start production of the ramped full skeleton is new. Here `1 ≤ K₁ ≤ K₂` are the bounds
of the ramp, and the full skeleton is refused at no bound from `K₁` to `K₂`. -/
theorem isNew_rampedFull_none (p : (G.rampedFull s K₁ K₂ hle hr).Production none) :
    (rampedFull G s K₁ K₂ hle hr).IsNew ⟨none, p⟩ := by
  rw [rampedFull, isNew_ofPartialMap_iff]
  rfl

end Full

end Ramp

/-! ### Factoring -/

section Factoring

variable {V : Type*} [Fintype V] {G : Skeleton V} (f : G.Factoring)

open Classical in
/-- The origin of a production of the factored skeleton: a production other than the factored
one comes from itself; the factored production and the fresh production have none. -/
noncomputable def factoringOrigin : Prods f.graph → Option (Prods G)
  | ⟨none, _⟩ => none
  | ⟨some R, p⟩ => if f.IsFactored R p then none else some ⟨R, p⟩

/-- **The correspondence of a factoring** (`Skeleton.Factoring.graph`): every production
other than the factored one with itself; the factored production (its body changed) and the one
production of the fresh rule are new. -/
noncomputable def factoring : ProdCorrespondence G f.graph :=
  ofPartialMap (factoringOrigin f)

/-- A production other than the factored one comes exactly from itself. -/
theorem factoring_pairs_of_not_isFactored {R : V} (p : G.Production R) (h : ¬ f.IsFactored R p)
    (e : Prods G) : (factoring f).Pairs ⟨some R, f.oldProduction p⟩ e ↔ (⟨R, p⟩ : Prods G) = e := by
  simp only [factoring, ofPartialMap_pairs, factoringOrigin, Factoring.oldProduction, if_neg h,
    Option.some.injEq]

/-- The factored production is new. -/
theorem isNew_factoring_factored : (factoring f).IsNew ⟨some f.rule, f.oldProduction f.prod⟩ := by
  rw [factoring, isNew_ofPartialMap_iff]
  simp [factoringOrigin, Factoring.oldProduction, f.isFactored_self]

/-- The production of the fresh rule is new. -/
theorem isNew_factoring_fresh : (factoring f).IsNew ⟨none, f.freshProduction⟩ := by
  rw [factoring, isNew_ofPartialMap_iff]
  rfl

end Factoring

end ProdCorrespondence

end PricedGrammars
