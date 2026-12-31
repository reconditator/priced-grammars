/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarProduct
public import PricedGrammars.StructureChange.KeptRestriction

/-!
# Synchronized grammars

A *synchronizer* of a grammar `G` over a finite state type `Q` attaches to every copy `⟨R, q⟩`
(`q : Q`) and every production `p` of `R` a finite set of *labels*; a label names a state at every
reference of `p` and carries a nonnegative surcharge. The *synchronised skeleton* has the copies
as rules and, at `⟨R, q⟩`, one production `⟨p, l⟩` per production `p` of `R` and label `l`, whose
child at a reference of `p` is the copy of the rule there at the state `l` names. A kept family
`κ` of its productions and a start copy `x₀` give the *synchronised grammar*: the restriction of the
synchronised skeleton along `κ` at `x₀` (`Skeleton.restrictToKept`), whose copies are those
reached from `x₀` along kept productions all of whose copies derive within `κ`. A *run* of the
labels on a derivation `τ` of `G` puts a kept label at every node, at the root one of the copy it
starts from and at each child one of the copy its parent's label names there.

The constraint by a tree automaton, the grow depth limit and the full depth limit are kept sets of
one synchronizer, the state synchronizer (`SynchronizedState`). The product of two grammars along a
synchronisation corresponds to the *product synchronizer* defined here at its paired labels, up to
renaming its rules (that renaming is not proved here).

## Main definitions

* `Skeleton.Synchronizer` — the labels, the states they name, the surcharges.
* `Synchronizer.graph`, `Synchronizer.atStart` — the synchronised skeleton and the synchronised
  grammar at a start copy.
* `Synchronizer.LabelsTotal` — every production carries a label at every copy.
* `Synchronizer.ref`, `Synchronizer.keptRef` — the references of a synchronised production
  matched with those of the production of `G` it synchronises.
* `Synchronizer.Run` — a run of the labels on a derivation of `G` from a state.
* `Synchronizer.runEquiv` — the derivations of the synchronised grammar as derivations of `G` with
  a run (`Synchronizer.toRun`, `Synchronizer.ofRun`); `Synchronizer.forget` forgets the labels;
  `Synchronizer.carry` carries a production function of `G` onto the synchronised grammar.
* `Skeleton.restrictDerivEquiv` — the derivations of the restriction to the productive part
  as the derivations of the skeleton.
* `Synchronization.synchronizer`, `Synchronization.synchronizerKept` — the product synchronizer
  (every production of the second grammar a label) and its paired labels.

## Main results

* `Synchronizer.runEquiv_theory` — for a start copy `x₀` at which the
  synchronised grammar is not refused: from every copy, the derivations of the synchronised
  grammar correspond one to one with the pairs (derivation of `G` from its rule, run on it from
  its state), by forgetting the labels, keeping the node count and the accumulated value of every
  production function carried from `G`.
* `Synchronizer.atStart_refusal` — the synchronised grammar at `x₀` is
  refused iff no derivation of `G` from the rule of `x₀` has a run from its state; otherwise it is
  preconditioned at `x₀` and productive. Every copy of it keeps a production
  (`Skeleton.restrictToKept_prod_nonempty`).
* `Synchronizer.isMaskProductive_of_run`, `Synchronizer.nonempty_run_of_isMaskProductive` — a copy
  derives within `κ` iff some derivation of `G` from its rule has a run from its state.
* `Synchronizer.run_subsingleton` — runs are unique when every production keeps at most one label
  at every copy.
* `Synchronizer.atStart_size` — at most `|Q|` copies of each rule, and at most as many productions
  over `p` at a copy as `p` has labels there.
* `Synchronizer.graph_prod_nonempty` — every copy of the synchronised skeleton keeps a production,
  because every production carries a label at every copy (the field `labelsTotal` of a
  synchronizer).

## Modeling decisions

* **Labels are data.** A run is a type, not a proposition: a derivation may carry several runs, so
  the correspondence is an equivalence with pairs (derivation, run), and uniqueness is a separate
  statement where it holds.
* **References.** The reference `⟨S, i⟩` of `p` is matched with a reference of `⟨p, l⟩` to the copy
  `⟨S, next l ⟨S, i⟩⟩` by enumerating the fibres of the labelling of references by copies
  (`Synchronizer.ref`), exactly as the replicating duplication matches its references; for the state
  synchronizer the two matchings coincide definitionally (`SynchronizedState`).
* **The start hypothesis.** The synchronised grammar is formed only at a start copy that derives
  within `κ` in the synchronised skeleton (`IsMaskProductive`): `atStart`, `carry`, `forget` and
  every statement about them take that hypothesis. At a start copy that does not derive within `κ`
  no synchronised grammar is formed; `atStart_refusal` says when this happens.
* **Forgetting** reads a derivation of the synchronised grammar in the synchronised skeleton and
  forgets its labels there (`forgetDeriv`, `Option`-valued); on the synchronised grammar it
  is always defined (`forgetDeriv_eq_toRun`) and equal to the correspondence
  (`forget_eq_runEquiv`).
* **Carried production functions.** `carry x₀ hr f` gives every production `⟨p, l⟩` the value of
  `p`; `derivCharge_runEquiv` holds for every real production function `f` on `G`, in particular
  for a charge carried by copying. The surcharges of the synchronised skeleton (the `cost` field)
  are the labels' own and are not what `carry` reads.
* **The product synchronizer**'s surcharge is `1 + cost p₁ + cost p₂`, the product's own. Its
  labels are all the productions of the second grammar; the kept family `synchronizerKept`, not
  the labels, selects the pairs the synchronisation pairs. A label it does not pair names the
  copy's own second rule at every reference, a filler no run along `synchronizerKept` reads.
* **Labels at every copy.** A synchronizer carries the field `labelsTotal`, and `LabelsTotal` is the
  predicate that field proves; `graph_prod_nonempty` reads the field and takes no hypothesis.

## Scope

* For the product synchronizer only the definition, its paired labels and its labelling of every
  production are given here: the isomorphism of its skeleton with the pair graph and the description
  of its runs as the derivations of the second grammar synchronised with a derivation of the first
  are in `SynchronizedProduct` (`Synchronization.product_skeletonIso_atStart`,
  `Synchronization.nonempty_runEquiv_synced`), and no uniqueness is claimed for it.
* Run uniqueness is proved here only under the hypothesis of `run_subsingleton` (at most one kept
  label per production); the criteria at the constraint's and the depth limits' kept sets are in
  `SynchronizedState`.
* The size statements are upper bounds on rule and production counts; no size-weighted total, no
  law and no pricing of the synchronised grammar is treated here. The probability of one
  derivation at carried rows (`Synchronizer.prob_carry_runEquiv`), the run-mass size bound and the
  synchronised total probability are in `SynchronizedLaw`.
* The correspondence needs a start copy that derives within `κ`; the
  hypothesis is used.
* `Skeleton.restrictDerivEquiv` and the reading of a kept subgraph (`derivCharge_maskForget`) are
  general statements about any skeleton; the synchronised grammar does not use them.

## Tags

synchronizer, synchronised grammar, run, product, derivation, bijection
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

variable {V : Type} [Fintype V]

/-- **A synchronizer** of `G` over a state type `Q`: at every copy `⟨R, q⟩` and production `p` of
`R`, a finite set of labels; a label names the state at every reference of `p`, and the surcharge
of the synchronised production. -/
structure Synchronizer (G : Skeleton V) (Q : Type) where
  /-- The labels of `p` at the copy `x`. -/
  Label : ∀ x : (Σ _ : V, Q), G.Production x.1 → Type
  /-- Finitely many labels. -/
  fin : ∀ x p, Fintype (Label x p)
  /-- Every production carries a label at every copy. -/
  labelsTotal : ∀ x p, Nonempty (Label x p)
  /-- The state a label puts at each reference. -/
  next : ∀ x p, Label x p → (Σ S : V, Fin (G.mult x.1 p S)) → Q
  /-- The surcharge of a synchronised production. -/
  cost : ∀ x (p : G.Production x.1), Label x p → ℝ
  /-- Surcharges are nonnegative. -/
  cost_nonneg : ∀ x p l, 0 ≤ cost x p l

attribute [instance] Synchronizer.labelsTotal

/-- **Every production carries a label at every copy**: at every copy `⟨R, q⟩` every production of
`R` has at least one label. Every synchronizer has the property by its field `labelsTotal`. -/
def Synchronizer.LabelsTotal {G : Skeleton V} {Q : Type} (𝒮 : G.Synchronizer Q) : Prop :=
  ∀ x p, Nonempty (𝒮.Label x p)

section Restriction

variable {W : Type} [Fintype W] (H : Skeleton W)

/-- A derivation of the skeleton, from a rule of the restriction to the productive part at an
unrefused start, is the reading of a derivation of the restriction. -/
private theorem exists_restrictCoarsening_forget_eq {s : W} (hs : H.IsProductive s) :
    ∀ {R : W} (σ : H.Derivation R) (hR : R ∈ H.productiveReachSet s hs),
      ∃ t : (H.restrictToProductive s hs).Derivation ⟨R, hR⟩,
        (H.restrictCoarsening s hs).forget _ t = σ := by
  intro R σ
  induction σ with
  | @node R p ch ih =>
    intro hR
    have hp : p ∈ H.productiveMask R := (H.mem_productiveMask).2 fun S hS => by
      obtain ⟨k⟩ : Nonempty (Fin (H.mult R p S)) :=
        Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hS)
      exact H.isProductive_of_derivation (ch S k)
    have hmem : ∀ S (k : Fin (H.mult R p S)), S ∈ H.productiveReachSet s hs := fun S k =>
      (H.mem_productiveReachSet hs).2 (((H.mem_productiveReachSet hs).1 hR).step p hp
        fun h0 => (Fin.cast h0 k).elim0)
    choose σ hσ using fun S k => ih S k (hmem S k)
    refine ⟨.node (⟨p, hp⟩ : (H.restrictToProductive s hs).Production ⟨R, hR⟩)
      fun S' k' => σ S'.1 k', ?_⟩
    exact congrArg (Derivation.node p) (funext fun S => funext fun k => hσ S k)

/-- **The derivations of the restriction to the productive part** at an unrefused start `s`, from
any of its rules `x`, are the derivations of the skeleton from `x`, by reading a derivation of the
restriction in the skeleton. -/
noncomputable def restrictDerivEquiv {s : W} (hs : H.IsProductive s) {x : W}
    (h : x ∈ H.productiveReachSet s hs) :
    (H.restrictToProductive s hs).Derivation ⟨x, h⟩ ≃ H.Derivation x :=
  Equiv.ofBijective
    (fun t => (H.restrictCoarsening s _).forget ⟨x, h⟩ t)
    ⟨fun _ _ he => (H.restrictCoarsening s _).forget_inj (fun _ _ _ h => Subtype.ext h) _ _ he,
      fun σ => by exact exists_restrictCoarsening_forget_eq H _ σ h⟩

/-- The derivation `restrictDerivEquiv` reads is the skeleton's reading of the derivation. Here the
restriction to the productive part is taken at an unrefused start. -/
theorem restrictDerivEquiv_apply {s : W} (hs : H.IsProductive s) {x : W}
    (h : x ∈ H.productiveReachSet s hs)
    (t : (H.restrictToProductive s hs).Derivation ⟨x, h⟩) :
    H.restrictDerivEquiv hs h t = (H.restrictCoarsening s hs).forget ⟨x, h⟩ t :=
  rfl

/-- Reading a derivation of a kept subgraph in the skeleton keeps its accumulated charge. -/
theorem derivCharge_maskForget (A : H.KeptSet) (f : H.ProdFun) :
    ∀ {R : W} (τ : (H.maskSub A).Derivation R) {σ : H.Derivation R},
      H.maskForget A τ = some σ →
        BlockLift.derivCharge (fun R (e : (H.maskSub A).Production R) => f R e.1) τ =
          BlockLift.derivCharge f σ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro σ hσ
    simp only [maskForget] at hσ
    split_ifs at hσ with hs
    cases hσ
    rw [BlockLift.derivCharge_node, BlockLift.derivCharge_node]
    congr 1
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k _ =>
      ih S k (Option.some_get _).symm

end Restriction

namespace Synchronizer

variable {G : Skeleton V} {Q : Type} [Fintype Q] [DecidableEq Q] (𝒮 : G.Synchronizer Q)

/-- The labels of a production at a copy form a finite type. -/
instance instFintypeLabel (x : Σ _ : V, Q) (p : G.Production x.1) : Fintype (𝒮.Label x p) := 𝒮.fin x
    p

/-- **The synchronised skeleton**: rules the copies `⟨R, q⟩`, productions `⟨p, l⟩` with `l` a
label, the child at a reference of `p` the copy of its rule at the state the label names there. -/
def graph : Skeleton (Σ _ : V, Q) where
  Production x := Σ p : G.Production x.1, 𝒮.Label x p
  eFin _ := inferInstance
  nonempty _ := ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩
  mult x e y := (Finset.univ.filter fun i : Fin (G.mult x.1 e.1 y.1) =>
    𝒮.next x e.1 e.2 ⟨y.1, i⟩ = y.2).card
  cost x e := 𝒮.cost x e.1 e.2
  cost_nonneg x e := 𝒮.cost_nonneg x e.1 e.2

/-- **The synchronised skeleton keeps a production at every copy**, because every production carries
a label at every copy (the field `labelsTotal` of a synchronizer). -/
theorem graph_prod_nonempty (x : Σ _ : V, Q) :
    Nonempty (𝒮.graph.Production x) := by
  obtain ⟨p⟩ := G.nonempty x.1
  obtain ⟨l⟩ := 𝒮.labelsTotal x p
  exact ⟨⟨p, l⟩⟩

/-- **The synchronised grammar at a start copy**: the restriction of the synchronised skeleton
along the kept family `κ` at the start copy `x₀`, formed when the restriction there is not refused
(the start copy derives within `κ`). Every copy of it keeps a production
(`restrictToKept_prod_nonempty`). -/
noncomputable abbrev atStart (κ : ∀ x, Finset (𝒮.graph.Production x)) (x₀ : Σ _ : V, Q)
    (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    Skeleton {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs} :=
  𝒮.graph.restrictToKept κ x₀ hs

variable (κ : ∀ x, Finset (𝒮.graph.Production x))

/-- **A run** of the synchronizer on a derivation `τ` of `G` from `R`, from the state `q`, inside
the kept set `κ`: at every node a kept label of the copy, the children running from the states it
names. -/
def Run : ∀ (R : V), G.Derivation R → Q → Type
  | R, .node p ch, q => Σ' (l : 𝒮.Label ⟨R, q⟩ p) (_ : (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R,
      q⟩),
      ∀ (S : V) (i : Fin (G.mult R p S)), Run S (ch S i) (𝒮.next ⟨R, q⟩ p l ⟨S, i⟩)

/-- Assembling a node of a run from its children. -/
theorem sigma_node_eq {R : V} {q : Q} (p : G.Production R) (l : 𝒮.Label ⟨R, q⟩ p)
    (hl : (⟨p, l⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ κ ⟨R, q⟩)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (r : ∀ S i, 𝒮.Run κ S (ch S i) (𝒮.next ⟨R, q⟩ p l ⟨S, i⟩))
    (C : ∀ S (i : Fin (G.mult R p S)),
      Σ τ : G.Derivation S, 𝒮.Run κ S τ (𝒮.next ⟨R, q⟩ p l ⟨S, i⟩))
    (hC : ∀ S i, C S i = ⟨ch S i, r S i⟩) :
    (⟨.node p fun S i => (C S i).1, ⟨l, hl, fun S i => (C S i).2⟩⟩ :
        Σ τ : G.Derivation R, 𝒮.Run κ R τ q) = ⟨.node p ch, ⟨l, hl, r⟩⟩ := by
  have : C = fun S i => ⟨ch S i, r S i⟩ := funext fun S => funext fun i => hC S i
  subst this; rfl

variable [DecidableEq V]

/-- **The references of a synchronised production** matched with those of the production it
synchronises: the reference `⟨S, i⟩` of `p` is a reference of `⟨p, l⟩` to the copy of `S` at the
state `l` names there. -/
noncomputable def ref (x : Σ _ : V, Q) (p : G.Production x.1) (l : 𝒮.Label x p) :
    (Σ S : V, Fin (G.mult x.1 p S)) ≃ Σ y : (Σ _ : V, Q), Fin (𝒮.graph.mult x ⟨p, l⟩ y) :=
  (fiberFinEquiv (ReplicatingDuplication.refLabel G (fun _ => Q) p (𝒮.next x p l))).trans
    (Equiv.sigmaCongrRight fun y => finCongr
      (ReplicatingDuplication.card_labelFiber G (fun _ => Q) p (𝒮.next x p l) y.1 y.2))

omit [DecidableEq V] in
/-- **A run lies within `κ`**: the copy it starts from derives within the kept family `κ` in the
synchronised skeleton. -/
theorem isMaskProductive_of_run : ∀ (R : V) (τ : G.Derivation R) (q : Q), 𝒮.Run κ R τ q →
    𝒮.graph.IsMaskProductive κ ⟨R, q⟩ := by
  classical
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q r
    obtain ⟨l, hl, rs⟩ := r
    refine .step ⟨p, l⟩ hl fun z hz => ?_
    obtain ⟨k⟩ : Nonempty (Fin (𝒮.graph.mult ⟨R, q⟩ ⟨p, l⟩ z)) :=
      Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hz)
    have hz' : ((𝒮.ref ⟨R, q⟩ p l) ((𝒮.ref ⟨R, q⟩ p l).symm ⟨z, k⟩)).1 = z :=
      congrArg Sigma.fst ((𝒮.ref ⟨R, q⟩ p l).apply_symm_apply ⟨z, k⟩)
    exact hz' ▸ ih _ _ _ (rs _ _)

omit [DecidableEq V] in
/-- **A copy deriving within the kept family `κ` carries a run**: some derivation of `G` from its
rule has a run from its state. -/
theorem nonempty_run_of_isMaskProductive {x : Σ _ : V, Q}
    (h : 𝒮.graph.IsMaskProductive κ x) :
    Nonempty (Σ τ : G.Derivation x.1, 𝒮.Run κ x.1 τ x.2) := by
  classical
  induction h with
  | @step x e hp _ ih =>
    obtain ⟨p, l⟩ := e
    have c : ∀ j : Σ S : V, Fin (G.mult x.1 p S),
        Σ τ : G.Derivation j.1, 𝒮.Run κ j.1 τ (𝒮.next x p l j) := fun j =>
      Classical.choice (ih _ fun h0 => (Fin.cast h0 (𝒮.ref x p l j).2).elim0)
    exact ⟨⟨.node p fun S i => (c ⟨S, i⟩).1, ⟨l, hp, fun S i => (c ⟨S, i⟩).2⟩⟩⟩

omit [DecidableEq V] in
/-- **The production a run applies is a kept productive production**: the production `⟨p, l⟩` of the
run's root label lies in the kept family `κ` and every copy it references derives within `κ`. -/
theorem mem_keptProductiveMask_of_run {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {q : Q}
    (r : 𝒮.Run κ R (.node p ch) q) :
    (⟨p, r.1⟩ : 𝒮.graph.Production ⟨R, q⟩) ∈ 𝒮.graph.keptProductiveMask κ ⟨R, q⟩ := by
  classical
  refine (𝒮.graph.mem_keptProductiveMask κ).2 ⟨r.2.1, fun z hz => ?_⟩
  obtain ⟨k⟩ : Nonempty (Fin (𝒮.graph.mult ⟨R, q⟩ ⟨p, r.1⟩ z)) :=
    Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hz)
  have hz' : ((𝒮.ref ⟨R, q⟩ p r.1) ((𝒮.ref ⟨R, q⟩ p r.1).symm ⟨z, k⟩)).1 = z :=
    congrArg Sigma.fst ((𝒮.ref ⟨R, q⟩ p r.1).apply_symm_apply ⟨z, k⟩)
  exact hz' ▸ 𝒮.isMaskProductive_of_run κ _ _ _ (r.2.2 _ _)

/-- **The references of a production of the synchronised grammar** matched with those of the
production of `G` it synchronises (`ref`, then the matching of the restriction along the kept family
`κ`). -/
noncomputable def keptRef {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs})
    (e : (𝒮.atStart κ x₀ hs).Production y) :
    (Σ S : V, Fin (G.mult y.1.1 e.1.1 S)) ≃
      Σ z : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
        hs},
        Fin ((𝒮.atStart κ x₀ hs).mult y e z) :=
  (𝒮.ref y.1 e.1.1 e.1.2).trans ((𝒮.graph.restrictToKeptCoarsening κ x₀ _).ref y e)

/-- **The run of a derivation of the synchronised grammar**: the derivation of `G` it forgets to,
and its labels. -/
noncomputable def toRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}},
      (𝒮.atStart κ x₀ hs).Derivation y → Σ τ : G.Derivation y.1.1, 𝒮.Run κ y.1.1 τ y.1.2
  | y, .node e ch =>
      ⟨.node e.1.1 fun S i =>
          (toRun hs (ch (𝒮.keptRef κ hs y e ⟨S, i⟩).1 (𝒮.keptRef κ hs y e ⟨S, i⟩).2)).1,
        ⟨e.1.2, ((𝒮.graph.mem_keptProductiveMask κ).1 e.2).1, fun S i =>
          (toRun hs (ch (𝒮.keptRef κ hs y e ⟨S, i⟩).1 (𝒮.keptRef κ hs y e ⟨S, i⟩).2)).2⟩⟩

/-- **The derivation of the synchronised grammar carried by a run** on a derivation `τ` of `G`:
every node `p` of `τ` at the copy `⟨R, q⟩` becomes the production `⟨p, l⟩` of its label. -/
noncomputable def ofRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ (R : V) (τ : G.Derivation R) (q : Q), 𝒮.Run κ R τ q →
      ∀ h : (⟨R, q⟩ : Σ _ : V, Q) ∈ 𝒮.graph.keptReachSet κ x₀
        hs,
        (𝒮.atStart κ x₀ hs).Derivation ⟨⟨R, q⟩, h⟩
  | R, .node p ch, q, r, h =>
      .node ⟨⟨p, r.1⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch r⟩ fun z i =>
        relabel (congrArg Sigma.fst ((𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
            ⟨⟨p, r.1⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch r⟩).apply_symm_apply ⟨z, i⟩))
          (ofRun hs _ (ch _ ((𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
              ⟨⟨p, r.1⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch r⟩).symm ⟨z, i⟩).2) _
            (r.2.2 _ _)
            ((𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
              ⟨⟨p, r.1⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch r⟩)
              ((𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
                ⟨⟨p, r.1⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch r⟩).symm ⟨z, i⟩)).1.2)

/-- Reading a family of derivations through an equivalence and back. -/
theorem relabel_symm_apply {W : Type} [Fintype W] {H : Skeleton W} {A : Type}
    {B : W → Type} (e : A ≃ Σ y, B y) (F : ∀ a, H.Derivation (e a).1) (a : A) :
    relabel (congrArg Sigma.fst (e.apply_symm_apply ⟨(e a).1, (e a).2⟩))
      (F (e.symm ⟨(e a).1, (e a).2⟩)) = F a := by
  have key : ∀ b (_ : b = a) (h : (e b).1 = (e a).1), relabel h (F b) = F a := by
    rintro _ rfl _; rfl
  exact key _ (e.symm_apply_apply a) _

/-- Relabelling a child along an equality of references. -/
theorem relabel_ref {W : Type} [Fintype W] {H : Skeleton W} {B : W → Type}
    (ch : ∀ y, B y → H.Derivation y) {z w : Σ y, B y} (hz : z = w) (h : z.1 = w.1) :
    relabel h (ch z.1 z.2) = ch w.1 w.2 := by
  subst hz; rfl

/-- **Reading a run back**: the run of the derivation a run carries is the run itself. Here the
synchronised grammar is taken at an unrefused start copy. -/
theorem toRun_ofRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ (R : V) (τ : G.Derivation R) (q : Q) (r : 𝒮.Run κ R τ q) h,
      𝒮.toRun κ hs (𝒮.ofRun κ hs R τ q r h) = ⟨τ, r⟩ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q r h
    obtain ⟨l, hl, rs⟩ := r
    refine 𝒮.sigma_node_eq κ p l hl ch rs _ fun S i => ?_
    have hc := relabel_symm_apply (𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
      ⟨⟨p, l⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch ⟨l, hl, rs⟩⟩)
      (fun j => 𝒮.ofRun κ hs j.1 (ch j.1 j.2) _ (rs j.1 j.2)
        ((𝒮.keptRef κ hs ⟨⟨R, q⟩, h⟩
          ⟨⟨p, l⟩, 𝒮.mem_keptProductiveMask_of_run κ p ch ⟨l, hl, rs⟩⟩) j).1.2) ⟨S, i⟩
    exact (congrArg (𝒮.toRun κ hs) hc).trans (ih S i _ (rs S i) _)

/-- **Reading a derivation back**: for a derivation `t` of the synchronised grammar, the derivation
carried by the run of `t` is `t`. Here the synchronised grammar is taken at an unrefused start copy.
-/
theorem ofRun_toRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}}
      (t : (𝒮.atStart κ x₀ hs).Derivation y),
      𝒮.ofRun κ hs y.1.1 (𝒮.toRun κ hs t).1 y.1.2 (𝒮.toRun κ hs t).2
        y.2 = t := by
  intro y t
  induction t with
  | @node y e ch ih =>
    obtain ⟨⟨p, l⟩, he⟩ := e
    change Derivation.node _ _ = _
    congr 1
    funext z i
    have h1 := ih (𝒮.keptRef κ hs y ⟨⟨p, l⟩, he⟩
      ((𝒮.keptRef κ hs y ⟨⟨p, l⟩, he⟩).symm ⟨z, i⟩)).1
      (𝒮.keptRef κ hs y ⟨⟨p, l⟩, he⟩ ((𝒮.keptRef κ hs y ⟨⟨p, l⟩, he⟩).symm ⟨z, i⟩)).2
    refine (congrArg (relabel _) h1).trans ?_
    exact relabel_ref ch ((𝒮.keptRef κ hs y ⟨⟨p, l⟩, he⟩).apply_symm_apply ⟨z, i⟩) _

/-- **Forgetting the labels** of a derivation of the synchronised skeleton: every copy goes to its
rule and every production `⟨p, l⟩` to `p`. -/
noncomputable def forgetDeriv :
    ∀ {x : Σ _ : V, Q}, 𝒮.graph.Derivation x → Option (G.Derivation x.1)
  | x, .node e ch =>
      if h : ∀ j : Σ S : V, Fin (G.mult x.1 e.1 S),
          (forgetDeriv (ch (𝒮.ref x e.1 e.2 j).1 (𝒮.ref x e.1 e.2 j).2)).isSome then
        some (.node e.1 fun S i =>
          (forgetDeriv (ch (𝒮.ref x e.1 e.2 ⟨S, i⟩).1 (𝒮.ref x e.1 e.2 ⟨S, i⟩).2)).get
            (h ⟨S, i⟩))
      else none

/-- **Forgetting the synchronisation** of a derivation of the synchronised grammar from a copy
`x`: its reading in the synchronised skeleton, with every copy sent to its rule and every
production `⟨p, l⟩` to `p` (`forgetDeriv`); always defined (`forget_eq_runEquiv`). -/
noncomputable def forget {x₀ x : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) : Option (G.Derivation x.1) :=
  𝒮.forgetDeriv ((𝒮.graph.restrictToKeptCoarsening κ x₀ _).forget ⟨x, h⟩ t)

/-- **Forgetting reads the run**: the reading of a derivation of the synchronised grammar in the
synchronised skeleton forgets to the derivation of `G` its run lies on. Here the synchronised
grammar is taken at an unrefused start copy. -/
theorem forgetDeriv_eq_toRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}}
      (t : (𝒮.atStart κ x₀ hs).Derivation y),
      𝒮.forgetDeriv ((𝒮.graph.restrictToKeptCoarsening κ x₀ _).forget y t) =
        some (𝒮.toRun κ hs t).1 := by
  intro y t
  induction t with
  | @node y e ch ih =>
    rw [Coarsening.forget_node, forgetDeriv]
    split_ifs with hc
    · refine congrArg some (congrArg (Derivation.node _) (funext fun S => funext fun i => ?_))
      exact Option.some_inj.1 ((Option.some_get _).trans (ih _ _))
    · exact absurd (fun j => Option.isSome_iff_exists.2 ⟨_, ih _ _⟩) hc

/-- **The correspondence (runs)**: on `G`, at an unrefused start copy `x₀`, the
derivations of the synchronised grammar from any of its copies `x` are exactly the derivations of
`G` from the rule of `x` paired with a run on them from the state of `x`. -/
noncomputable def runEquiv {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs) :
    (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩ ≃ Σ τ : G.Derivation x.1, 𝒮.Run κ x.1 τ x.2 where
  toFun t := 𝒮.toRun κ hs t
  invFun r := 𝒮.ofRun κ hs x.1 r.1 x.2 r.2 h
  left_inv t := 𝒮.ofRun_toRun κ hs t
  right_inv r := 𝒮.toRun_ofRun κ hs x.1 r.1 x.2 r.2 h

/-- **Forgetting is the first component of the derivation correspondence.** Here the synchronised
grammar is taken at an unrefused start copy. -/
theorem forget_eq_runEquiv {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) :
    𝒮.forget κ hs h t = some (𝒮.runEquiv κ hs h t).1 :=
  𝒮.forgetDeriv_eq_toRun κ hs t

omit [DecidableEq V] in
/-- **A production function of `G` carried onto the synchronised grammar**: every production
`⟨p, l⟩` of a copy carries the value of `p`. -/
def carry (x₀ : Σ _ : V, Q) (hs : 𝒮.graph.IsMaskProductive κ x₀) (f : G.ProdFun) :
    (𝒮.atStart κ x₀ hs).ProdFun :=
  fun y e => f y.1.1 e.1.1

/-- Reading the run of a derivation of the synchronised grammar keeps its accumulated value under a
carried production function. Here the synchronised grammar is taken at an unrefused start copy. -/
theorem derivCharge_toRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (f : G.ProdFun) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}}
      (t : (𝒮.atStart κ x₀ hs).Derivation y),
      BlockLift.derivCharge (𝒮.carry κ x₀ hs f) t =
        BlockLift.derivCharge f (𝒮.toRun κ hs t).1 := by
  intro y t
  induction t with
  | @node y e ch ih =>
    change _ + _ = f y.1.1 e.1.1 + _
    congr 1
    have e' := Fintype.sum_equiv (𝒮.keptRef κ hs y e)
      (fun j => BlockLift.derivCharge f
        (𝒮.toRun κ hs (ch (𝒮.keptRef κ hs y e j).1 (𝒮.keptRef κ hs y e j).2)).1)
      (fun z => BlockLift.derivCharge (𝒮.carry κ x₀ hs f) (ch z.1 z.2))
      fun j => (ih _ _).symm
    rw [Fintype.sum_sigma, Fintype.sum_sigma] at e'
    exact e'.symm

/-- Reading the run of a derivation of the synchronised grammar keeps its node count. Here the
synchronised grammar is taken at an unrefused start copy. -/
theorem nodeCount_toRun {x₀ : Σ _ : V, Q} (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    ∀ {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}}
      (t : (𝒮.atStart κ x₀ hs).Derivation y),
      DerivationLaw.nodeCount t = DerivationLaw.nodeCount (𝒮.toRun κ hs t).1 := by
  intro y t
  induction t with
  | @node y e ch ih =>
    change 1 + _ = 1 + _
    congr 1
    have e' := Fintype.sum_equiv (𝒮.keptRef κ hs y e)
      (fun j => DerivationLaw.nodeCount
        (𝒮.toRun κ hs (ch (𝒮.keptRef κ hs y e j).1 (𝒮.keptRef κ hs y e j).2)).1)
      (fun z => DerivationLaw.nodeCount (ch z.1 z.2))
      fun j => (ih _ _).symm
    exact e'.symm

/-- **The correspondence keeps the accumulated charge**: a derivation of the synchronised grammar
accumulates, under a carried production function, what the derivation of `G` it forgets to
accumulates. Here the synchronised grammar is taken at an unrefused start copy. -/
theorem derivCharge_runEquiv {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) (f : G.ProdFun) :
    BlockLift.derivCharge (𝒮.carry κ x₀ hs f) t =
      BlockLift.derivCharge f (𝒮.runEquiv κ hs h t).1 :=
  𝒮.derivCharge_toRun κ hs f t

/-- **The correspondence keeps the node count**: a derivation of the synchronised grammar has as
many nodes as the derivation of `G` it forgets to. Here the synchronised grammar is taken at an
unrefused start copy. -/
theorem nodeCount_runEquiv {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs)
    (t : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩) :
    DerivationLaw.nodeCount t = DerivationLaw.nodeCount (𝒮.runEquiv κ hs h t).1 :=
  𝒮.nodeCount_toRun κ hs t

/-- **Derivations are derivations of `G` with a run** (the correspondence and what it keeps). At an
unrefused start `x₀`, the derivations of the synchronised grammar from any of
its copies `x` correspond one to one with the pairs of a derivation of `G` from the rule of `x` and
a run on it from the state of `x`; the correspondence is forgetting the labels, and it keeps the
node count and the accumulated charge of every carried production function. -/
theorem runEquiv_theory {x₀ : Σ _ : V, Q}
    (hs : 𝒮.graph.IsMaskProductive κ x₀) {x : Σ _ : V, Q}
    (h : x ∈ 𝒮.graph.keptReachSet κ x₀ hs) :
    ∃ e : (𝒮.atStart κ x₀ hs).Derivation ⟨x, h⟩ ≃ Σ τ : G.Derivation x.1, 𝒮.Run κ x.1 τ x.2,
      ∀ t, 𝒮.forget κ hs h t = some (e t).1 ∧
        DerivationLaw.nodeCount t = DerivationLaw.nodeCount (e t).1 ∧
        ∀ f : G.ProdFun, BlockLift.derivCharge (𝒮.carry κ x₀ hs f) t =
          BlockLift.derivCharge f (e t).1 :=
  ⟨𝒮.runEquiv κ hs h, fun t => ⟨𝒮.forget_eq_runEquiv κ hs h t,
    𝒮.nodeCount_runEquiv κ hs h t, fun f => 𝒮.derivCharge_runEquiv κ hs h t f⟩⟩

omit [DecidableEq V] in
/-- **Not derivable within the kept family `κ` exactly when nothing is synchronised**: on `G`, the
start copy `x₀` does not derive within `κ` iff no derivation of `G` from the rule of `x₀` has a run
from its state. -/
theorem not_isMaskProductive_iff_isEmpty (x₀ : Σ _ : V, Q) :
    ¬ 𝒮.graph.IsMaskProductive κ x₀ ↔ IsEmpty (Σ τ : G.Derivation x₀.1, 𝒮.Run κ x₀.1 τ x₀.2) :=
  ⟨fun h => ⟨fun r => h (𝒮.isMaskProductive_of_run κ x₀.1 r.1 x₀.2 r.2)⟩,
    fun h hg => h.false (𝒮.nonempty_run_of_isMaskProductive κ hg).some⟩

omit [DecidableEq V] in
/-- **Refusal of the synchronised grammar, and its charge-free clauses.** On `G`, the synchronised
grammar at a start copy `x₀` is not formed (the start copy does not derive within the kept family
`κ`) iff no derivation of `G` from the rule of `x₀` has a run from its state; otherwise it is
preconditioned at `x₀` and productive. -/
theorem atStart_refusal (x₀ : Σ _ : V, Q) :
    (¬ 𝒮.graph.IsMaskProductive κ x₀ ↔
      IsEmpty (Σ τ : G.Derivation x₀.1, 𝒮.Run κ x₀.1 τ x₀.2)) ∧
    (∀ hs : 𝒮.graph.IsMaskProductive κ x₀,
      (𝒮.atStart κ x₀ hs).IsPreconditioned (𝒮.graph.keptStart κ x₀
          hs) ∧
        (𝒮.atStart κ x₀ hs).Productive) :=
  ⟨𝒮.not_isMaskProductive_iff_isEmpty κ x₀,
    fun hs => 𝒮.graph.restrictToKept_isPreconditioned_productive κ
      hs⟩

omit [DecidableEq V] in
/-- **Runs are unique when kept labels are**: if at every copy each production keeps at most one
label, a derivation has at most one run from each state. -/
theorem run_subsingleton (hκ : ∀ x p (l l' : 𝒮.Label x p), (⟨p, l⟩ : 𝒮.graph.Production x) ∈ κ x →
      (⟨p, l'⟩ : 𝒮.graph.Production x) ∈ κ x → l = l') :
    ∀ (R : V) (τ : G.Derivation R) (q : Q), Subsingleton (𝒮.Run κ R τ q) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q
    constructor
    rintro ⟨l, hl, rs⟩ ⟨l', hl', rs'⟩
    obtain rfl := hκ ⟨R, q⟩ p l l' hl hl'
    obtain rfl : rs = rs' := funext fun S => funext fun i => (ih S i _).elim _ _
    rfl

omit [DecidableEq V] in
/-- **At most `|Q|` copies of each rule** survive in the synchronised grammar, `Q` being the state
type. Here the synchronised grammar is taken at an unrefused start copy. -/
theorem card_copies_le (x₀ : Σ _ : V, Q) (hs : 𝒮.graph.IsMaskProductive κ x₀) (R : V) :
    Nat.card {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs} // y.1.1 = R} ≤
      Fintype.card Q := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun y => y.1.1.2) fun y y' hy => ?_
  obtain ⟨⟨⟨R₁, q₁⟩, h₁⟩, rfl⟩ := y
  obtain ⟨⟨⟨R₂, q₂⟩, h₂⟩, hR⟩ := y'
  simp only at hR hy
  subst hR hy
  rfl

omit [DecidableEq V] in
/-- **At most as many productions over a production `p` of `G` at a copy as `p` has labels there**
in the synchronised grammar. Here the synchronised grammar is taken at an unrefused start copy. -/
theorem card_productions_le (x₀ : Σ _ : V, Q) (hs : 𝒮.graph.IsMaskProductive κ x₀)
    (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
      hs}) (p : G.Production y.1.1) :
    Nat.card {e : (𝒮.atStart κ x₀ hs).Production y // e.1.1 = p} ≤
      Fintype.card (𝒮.Label y.1 p) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (Equiv.sigmaSubtype p)]
  refine Nat.card_le_card_of_injective (fun e => ⟨e.1.1, e.2⟩) fun e e' he => ?_
  have he' := congrArg Subtype.val he
  exact Subtype.ext (Subtype.ext he')

omit [DecidableEq V] in
/-- **The size of the synchronised grammar**: at most `|Q|` copies of each rule, `Q` being the state
type, and at most as many productions over each production `p` of `G` at a copy as `p` has labels
there. Here the synchronised grammar is taken at an unrefused start copy. -/
theorem atStart_size (x₀ : Σ _ : V, Q) (hs : 𝒮.graph.IsMaskProductive κ x₀) :
    (∀ R : V,
      Nat.card {y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
        hs} // y.1.1 = R} ≤
        Fintype.card Q) ∧
    ∀ (y : {x // x ∈ 𝒮.graph.keptReachSet κ x₀
        hs}) (p : G.Production y.1.1),
      Nat.card {e : (𝒮.atStart κ x₀ hs).Production y // e.1.1 = p} ≤
        Fintype.card (𝒮.Label y.1 p) :=
  ⟨𝒮.card_copies_le κ x₀ hs, 𝒮.card_productions_le κ x₀ hs⟩

end Synchronizer

/-! ### The product synchronizer -/

section Product

variable {V₂ : Type} [Fintype V₂] [DecidableEq V₂] {G : Skeleton V}

/-- **The product synchronizer** of a synchronisation of `G` with `G₂`, over the rules of `G₂`: a
label of `p₁` at `⟨R₁, R₂⟩` is any production `p₂` of `R₂`; a label the synchronisation pairs with
`p₁` puts at a reference of `p₁` the rule at the matched reference of `p₂`, one it does not pair
puts `R₂` there (a filler no run along `synchronizerKept` reads); the pair is charged
`1 + cost p₁ + cost p₂`. The paired labels are the kept family `synchronizerKept`. -/
noncomputable def Synchronization.synchronizer {G₂ : Skeleton V₂}
    (sy : G.Synchronization G₂) : G.Synchronizer V₂ where
  Label x _ := G₂.Production x.2
  fin x _ := G₂.eFin x.2
  labelsTotal _ _ := inferInstance
  next x p₁ p₂ j := (sy.refEquiv p₁ p₂).elim x.2 fun σ => (σ j).1
  cost x p₁ p₂ := 1 + G.cost x.1 p₁ + G₂.cost x.2 p₂
  cost_nonneg x p₁ p₂ := by
    have := G.cost_nonneg x.1 p₁
    have := G₂.cost_nonneg x.2 p₂
    linarith

/-- **The paired labels**, the kept family of the product synchronizer: at a copy, the productions
`⟨p₁, p₂⟩` of its skeleton whose label `p₂` the synchronisation pairs with `p₁`. -/
noncomputable def Synchronization.synchronizerKept {G₂ : Skeleton V₂}
    (sy : G.Synchronization G₂) (x : Σ _ : V, V₂) : Finset (sy.synchronizer.graph.Production x) :=
  letI := sy.synchronizer.graph.eFin x
  Finset.univ.filter fun e => (sy.refEquiv e.1 e.2).isSome

/-- Membership in the paired labels. -/
theorem Synchronization.mem_synchronizerKept {G₂ : Skeleton V₂} (sy : G.Synchronization G₂)
    {x : Σ _ : V, V₂} (e : sy.synchronizer.graph.Production x) :
    e ∈ sy.synchronizerKept x ↔ (sy.refEquiv e.1 e.2).isSome := by
  simp [Synchronization.synchronizerKept]

omit [DecidableEq V₂] in
/-- In the product synchronizer, a label `p₂` paired with a production `p₁` puts at a reference of
`p₁` the rule at the matched reference of `p₂`. -/
theorem Synchronization.synchronizer_next_of_isSome {G₂ : Skeleton V₂}
    (sy : G.Synchronization G₂) (x : Σ _ : V, V₂) (p₁ : G.Production x.1)
    (p₂ : G₂.Production x.2) (h : (sy.refEquiv p₁ p₂).isSome) (j : G.ChildRef p₁) :
    sy.synchronizer.next x p₁ p₂ j = (sy.pairRef (R := (x.1, x.2)) (p₁, p₂) h j).1 :=
  sy.elim_refEquiv_eq_pairRef (R := (x.1, x.2)) (p₁, p₂) h x.2 j

end Product

end Skeleton

end PricedGrammars

namespace PricedGrammars.Skeleton.Synchronizer

section

open PricedGrammars PricedGrammars.Skeleton
    PricedGrammars.Skeleton.Synchronizer
variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type} [Fintype Q]
  [DecidableEq Q] (𝒮 : G.Synchronizer Q) (κ : ∀ x, Finset (𝒮.graph.Production x))

end

end PricedGrammars.Skeleton.Synchronizer
