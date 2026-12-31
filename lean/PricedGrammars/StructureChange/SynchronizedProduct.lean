/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Synchronized

/-!
# The product grammar as a synchronised grammar

The product of two grammars `G₁` and `G₂` along a synchronisation and the product synchroniser's
synchronised grammar along its paired labels (`Synchronization.synchronizer` at
`Synchronization.synchronizerKept`) are the same grammar up to renaming its rules: a pair of rules
`(R₁, R₂)` is the copy `⟨R₁, R₂⟩`, and a pair production `(p₁, p₂)` is the production `p₁`
carrying the label `p₂`. The pair graph is the synchroniser's skeleton under that renaming, the
paired family going to the paired labels, and the restriction along them at the start pair is
carried along the renaming. The runs of the product synchronizer along its paired labels on a
derivation of `G₁` are the derivations of `G₂` synchronised with it.

## Main definitions

* `SkeletonIso.precondition` — an isomorphism of skeletons with starts, restricted to the
  preconditioned skeletons at the two starts.
* `SkeletonIso.restrictToKept` — an isomorphism of skeletons with starts carrying one kept family
  onto another, restricted to the restrictions along them at the two starts
  (`SkeletonIso.isMaskProductive_start`: the image start then derives within the image family).
* `Synchronization.pairGraphIso` — the pair graph as the product synchroniser's skeleton.
* `Synchronization.runNodeEquiv`, `Synchronization.runSyncedEquiv` — the runs of the product
  synchronizer along its paired labels on a derivation of `G₁` as the derivations of `G₂`
  synchronised with it.

## Main results

* `SkeletonIso.isMaskProductive_map`, `isMaskProductive_of_map`, `mem_keptProductiveMask_map`,
  `mem_keptReachSet_map` — an isomorphism carrying one kept family onto another carries and
  reflects deriving within it, the kept productive productions and the rules of the restriction.
* `Synchronization.synchronizer_graph_mult`, `pairGraphIso_kept` — the multiplicity of a pair of
  productions is that of its synchronised production; the renaming carries the paired family onto
  the paired labels.
* `Synchronization.product_skeletonIso_atStart` — for every synchronisation and every unrefused
  start pair `(s₁, s₂)` (whose start copy then derives within the paired labels,
  `Synchronization.synchronizer_isMaskProductive`), an isomorphism of skeletons start
  to start from the product onto the product synchroniser's synchronised grammar at `⟨s₁, s₂⟩`
  along its paired labels, renaming the rule `(R₁, R₂)` as `⟨R₁, R₂⟩` and the pair production
  `(p₁, p₂)` as `p₁` with the label `p₂`.
* `Synchronization.nonempty_runEquiv_synced` — along the paired labels: on
  every derivation `τ₁` of `G₁` and from every rule `R₂` of `G₂`, the runs are in bijection with
  the derivations of `G₂` from `R₂` synchronised with `τ₁`.

That an isomorphism of skeletons carries and reflects productive rules
(`Skeleton.SkeletonIso.isProductive_map`, `Skeleton.SkeletonIso.isProductive_of_map`)
is proved in `PricedGrammars.Skeleton.GrammarIso`.

## Modeling decisions

* **Renaming.** The product's rules are pairs `V₁ × V₂`, the synchroniser's copies the dependent
  pairs `Σ _ : V₁, V₂`; the renaming is `Equiv.sigmaEquivProd` read backwards, so the rule and
  production maps hold definitionally and the statement has them as equalities of dependent pairs.
* **The paired labels** are the kept family of the product synchronizer: its labels are every
  production of `G₂`, and the kept family keeps those the synchronisation pairs. The product is the
  restriction of the pair graph along the paired family, so the restriction along the paired
  labels is met from it by one renaming carrying one family onto the other
  (`SkeletonIso.restrictToKept`).
* **Restriction carried generically.** The restriction along a kept family keeps the rules reached
  from the start through kept productive productions, each with those productions; an
  isomorphism of skeletons with starts carrying the kept families carries these rules and
  productions. The restriction is formed only at a start deriving within the family, so the
  isomorphism is stated at an unrefused start pair.
* **Runs are data.** The run correspondence is an equivalence of types, built node by node: a run
  at a node chooses a production `p₂` paired with `p₁`, and its children are read through the
  reference bijection of the pair.

## Scope

* The isomorphism is stated only for the synchronised grammar along the paired labels; the
  synchronised grammars of other kept sets of the product synchronizer are not compared with any
  product.
* No uniqueness of runs is claimed here.
* No charge, law or pricing is transported here: the isomorphism carries the surcharge field, and
  any naming-invariant family's pricing is read through `SkeletonIso` results elsewhere.
* `SkeletonIso.precondition` is not used by the product statements of this module.

## Tags

product of grammars, synchronizer, synchronised grammar, run, isomorphism, renaming
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace SkeletonIso

variable {V W : Type*} [Fintype V] [Fintype W] {G : Skeleton V} {H : Skeleton W}
  {s : V} {t : W}

/-- **An isomorphism of skeletons with starts restricts to the preconditioned skeletons**: the
rules reachable from the start correspond. -/
def precondition (e : G.SkeletonIso H s t) :
    (G.precondition s).SkeletonIso (H.precondition t) (G.reachStart s) (H.reachStart t) where
  ruleEquiv := e.ruleEquiv.subtypeEquiv fun R => by
    rw [mem_reachSet, mem_reachSet]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := e.reach_map h
      rwa [e.ruleEquiv_start] at h'
    · have h' := e.reach_symm (R := s) (S' := e.ruleEquiv R) (by rwa [e.ruleEquiv_start])
      rwa [Equiv.symm_apply_apply] at h'
  ruleEquiv_start := Subtype.ext e.ruleEquiv_start
  productionEquiv R := e.productionEquiv R.1
  mult_eq R p S := e.mult_eq R.1 p S.1
  cost_eq R p := e.cost_eq R.1 p

section Kept

variable {K : ∀ R, Finset (G.Production R)} {K' : ∀ R, Finset (H.Production R)}

/-- **An isomorphism carrying one kept family onto another carries deriving within it.** -/
theorem isMaskProductive_map (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R) {R : V}
    (h : G.IsMaskProductive K R) : H.IsMaskProductive K' (e.ruleEquiv R) := by
  induction h with
  | @step R p hp _ ih =>
    refine .step (e.productionEquiv R p) ((hK R p).2 hp) fun S' hm => ?_
    obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
    exact ih S (by rwa [e.mult_eq] at hm)

/-- **An isomorphism carrying one kept family onto another reflects deriving within it.** -/
theorem isMaskProductive_of_map (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R) {R : V}
    (h : H.IsMaskProductive K' (e.ruleEquiv R)) : G.IsMaskProductive K R := by
  suffices key : ∀ R', H.IsMaskProductive K' R' → G.IsMaskProductive K (e.ruleEquiv.symm R') by
    simpa using key _ h
  intro R' h'
  induction h' with
  | @step R' p' hp' _ ih =>
    obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
    rw [Equiv.symm_apply_apply]
    refine .step ((e.productionEquiv R).symm p')
      ((hK R _).1 (by rwa [Equiv.apply_symm_apply])) fun S hm => ?_
    have h1 := ih (e.ruleEquiv S) (by rwa [← e.mult_eq, Equiv.apply_symm_apply] at hm)
    simpa using h1

/-- An isomorphism carrying one kept family onto another carries the kept productive
productions. -/
theorem mem_keptProductiveMask_map (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R) {R : V}
    (p : G.Production R) :
    e.productionEquiv R p ∈ H.keptProductiveMask K' (e.ruleEquiv R) ↔
      p ∈ G.keptProductiveMask K R := by
  simp only [mem_keptProductiveMask, hK]
  refine and_congr_right fun _ => ⟨fun h S hm => e.isMaskProductive_of_map hK
    (h (e.ruleEquiv S) (by rwa [e.mult_eq])), fun h S' hm => ?_⟩
  obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
  exact e.isMaskProductive_map hK (h S (by rwa [e.mult_eq] at hm))

/-- **An isomorphism of skeletons with starts carrying one kept family onto another carries a
start deriving within it.** -/
theorem isMaskProductive_start (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R)
    (hs : G.IsMaskProductive K s) : H.IsMaskProductive K' t :=
  e.ruleEquiv_start ▸ e.isMaskProductive_map hK hs

/-- An isomorphism of skeletons with starts carrying one kept family onto another carries the rules
of the restriction along it. Here the start derives within the kept family. -/
theorem mem_keptReachSet_map (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R)
    (hs : G.IsMaskProductive K s) (R : V) :
    e.ruleEquiv R ∈ H.keptReachSet K' t (e.isMaskProductive_start hK hs) ↔
      R ∈ G.keptReachSet K s hs := by
  rw [mem_keptReachSet, mem_keptReachSet]
  constructor
  · suffices key : ∀ R', CountFlow.UsedReaches H (fun T q => q ∈ H.keptProductiveMask K' T) t R' →
        CountFlow.UsedReaches G (fun T q => q ∈ G.keptProductiveMask K T) s
          (e.ruleEquiv.symm R') by
      intro h
      simpa using key _ h
    intro R' h
    induction h with
    | refl =>
      have h0 : e.ruleEquiv.symm t = s := e.ruleEquiv.symm_apply_eq.2 e.ruleEquiv_start.symm
      rw [h0]
      exact .refl
    | @step T' S' _ q' hq' hm ih =>
      obtain ⟨T, rfl⟩ := e.ruleEquiv.surjective T'
      obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
      rw [Equiv.symm_apply_apply] at ih ⊢
      refine ih.step ((e.productionEquiv T).symm q')
        ((e.mem_keptProductiveMask_map hK _).1 (by rwa [Equiv.apply_symm_apply])) ?_
      rwa [← e.mult_eq, Equiv.apply_symm_apply]
  · intro h
    induction h with
    | refl =>
      rw [e.ruleEquiv_start]
      exact .refl
    | @step T S _ q hq hm ih =>
      exact ih.step (e.productionEquiv T q) ((e.mem_keptProductiveMask_map hK q).2 hq)
        (by rwa [e.mult_eq])

/-- **An isomorphism of skeletons with starts carrying one kept family onto another restricts to
the restrictions along them**, start to start. -/
noncomputable def restrictToKept (e : G.SkeletonIso H s t)
    (hK : ∀ R p, e.productionEquiv R p ∈ K' (e.ruleEquiv R) ↔ p ∈ K R)
    (hs : G.IsMaskProductive K s) :
    (G.restrictToKept K s hs).SkeletonIso (H.restrictToKept K' t (e.isMaskProductive_start hK hs))
      (G.keptStart K s hs) (H.keptStart K' t (e.isMaskProductive_start hK hs)) where
  ruleEquiv := e.ruleEquiv.subtypeEquiv fun R => (e.mem_keptReachSet_map hK hs R).symm
  ruleEquiv_start := Subtype.ext e.ruleEquiv_start
  productionEquiv R := (e.productionEquiv R.1).subtypeEquiv fun p =>
    (e.mem_keptProductiveMask_map hK p).symm
  mult_eq R p S := e.mult_eq R.1 p.1 S.1
  cost_eq R p := e.cost_eq R.1 p.1

end Kept

end SkeletonIso

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] {G₁ : Skeleton V₁}
  {G₂ : Skeleton V₂}

section Iso

variable [DecidableEq V₁] [DecidableEq V₂] (sy : G₁.Synchronization G₂)

/-- The multiplicity of a pair of productions at a pair of rules in the pair graph is that of its
synchronised production at the corresponding copy. -/
theorem synchronizer_graph_mult (R : V₁ × V₂) (x : sy.pairGraph.Production R) (S : V₁ × V₂) :
    sy.synchronizer.graph.mult ⟨R.1, R.2⟩ ⟨x.1, x.2⟩ ⟨S.1, S.2⟩ = sy.pairGraph.mult R x S := by
  refine (ReplicatingDuplication.card_labelFiber G₁ (fun _ => V₂) x.1
    (fun j => (sy.refEquiv x.1 x.2).elim R.2 fun σ => (σ j).1) S.1 S.2).symm.trans ?_
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun j => ?_)
  simp only [ReplicatingDuplication.refLabel, Sigma.mk.inj_iff, heq_eq_eq, Prod.ext_iff]

/-- **The pair graph is the product synchronizer's skeleton**, up to renaming the pairs of rules
`(R₁, R₂)` as copies `⟨R₁, R₂⟩`: a pair of productions `(p₁, p₂)` is the production `p₁` with the
label `p₂`. -/
noncomputable def pairGraphIso (s₁ : V₁) (s₂ : V₂) :
    sy.pairGraph.SkeletonIso sy.synchronizer.graph (s₁, s₂) ⟨s₁, s₂⟩ where
  ruleEquiv := (Equiv.sigmaEquivProd V₁ V₂).symm
  ruleEquiv_start := rfl
  productionEquiv _ :=
    { toFun x := ⟨x.1, x.2⟩
      invFun e := (e.1, e.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  mult_eq R x S := sy.synchronizer_graph_mult R x S
  cost_eq _ _ := rfl

/-- The renaming of the pair graph onto the product synchronizer's skeleton carries the paired
family onto the paired labels. -/
theorem pairGraphIso_kept (s₁ : V₁) (s₂ : V₂) (R : V₁ × V₂) (x : sy.pairGraph.Production R) :
    (sy.pairGraphIso s₁ s₂).productionEquiv R x ∈
        sy.synchronizerKept ((sy.pairGraphIso s₁ s₂).ruleEquiv R) ↔ x ∈ sy.pairedKept R := by
  rw [sy.mem_synchronizerKept, sy.mem_pairedKept]
  exact Iff.rfl

/-- **An unrefused product start pair is an unrefused start copy** of the product synchronizer
along its paired labels: the start pair derives within the paired family, so its copy derives
within the paired labels. -/
theorem synchronizer_isMaskProductive (s₁ : V₁) (s₂ : V₂)
    (hr : ¬ sy.IsProductRefused s₁ s₂) :
    sy.synchronizer.graph.IsMaskProductive sy.synchronizerKept ⟨s₁, s₂⟩ :=
  (sy.pairGraphIso s₁ s₂).isMaskProductive_start (sy.pairGraphIso_kept s₁ s₂)
    ((sy.not_isProductRefused_iff s₁ s₂).mp hr)

/-- **The product is the product synchroniser's synchronised grammar** along its paired labels, at
the start copy of an unrefused start pair: an isomorphism of skeletons start to start renaming
each rule `(R₁, R₂)` as `⟨R₁, R₂⟩` and each pair production `(p₁, p₂)` as `p₁` with the label
`p₂`. -/
theorem product_skeletonIso_atStart (s₁ : V₁) (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂) :
    ∃ e : (sy.product s₁ s₂ hr).SkeletonIso
        (sy.synchronizer.atStart sy.synchronizerKept ⟨s₁, s₂⟩
          (sy.synchronizer_isMaskProductive s₁ s₂ hr))
        (sy.productStart s₁ s₂ hr)
        (sy.synchronizer.graph.keptStart sy.synchronizerKept ⟨s₁, s₂⟩
          (sy.synchronizer_isMaskProductive s₁ s₂ hr)),
      (∀ y, (e.ruleEquiv y).1 = ⟨y.1.1, y.1.2⟩) ∧
      ∀ y (x : (sy.product s₁ s₂ hr).Production y),
        (⟨(e.ruleEquiv y).1.1, (e.productionEquiv y x).1.1⟩ : Σ R, G₁.Production R) =
          ⟨y.1.1, x.1.1⟩ ∧
        (⟨(e.ruleEquiv y).1.2, (e.productionEquiv y x).1.2⟩ : Σ R, G₂.Production R) =
          ⟨y.1.2, x.1.2⟩ :=
  ⟨(sy.pairGraphIso s₁ s₂).restrictToKept (sy.pairGraphIso_kept s₁ s₂)
      ((sy.not_isProductRefused_iff s₁ s₂).mp hr),
    fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

end Iso

section Runs

variable [DecidableEq V₂] (sy : G₁.Synchronization G₂)

/-- One node of the run correspondence: given the correspondence at every child of a node `p₁`
from every state, the runs along the paired labels on the node are the derivations of `G₂`
synchronised with it. -/
noncomputable def runNodeEquiv {R₁ : V₁} (p₁ : G₁.Production R₁)
    (ch₁ : ∀ S, Fin (G₁.mult R₁ p₁ S) → G₁.Derivation S) (R₂ : V₂)
    (E : ∀ S i T, sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i) T ≃
      {τ₂ : G₂.Derivation T // Derivation.Synced sy (ch₁ S i) τ₂}) :
    sy.synchronizer.Run sy.synchronizerKept R₁ (.node p₁ ch₁) R₂ ≃
      {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy (.node p₁ ch₁) τ₂} :=
  let L := {p₂ : G₂.Production R₂ // (sy.refEquiv p₁ p₂).isSome}
  let σ : ∀ l : L, G₁.ChildRef p₁ ≃ G₂.ChildRef l.1 := fun l => (sy.refEquiv p₁ l.1).get l.2
  let e₀ : sy.synchronizer.Run sy.synchronizerKept R₁ (.node p₁ ch₁) R₂ ≃
      Σ l : L, ∀ S i, sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i)
        (sy.synchronizer.next ⟨R₁, R₂⟩ p₁ l.1 ⟨S, i⟩) :=
    { toFun r := ⟨⟨r.1, (sy.mem_synchronizerKept _).1 r.2.1⟩, r.2.2⟩
      invFun r := ⟨r.1.1, (sy.mem_synchronizerKept _).2 r.1.2, r.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let e₁ : (Σ l : L, ∀ S i, sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i)
        (sy.synchronizer.next ⟨R₁, R₂⟩ p₁ l.1 ⟨S, i⟩)) ≃
      Σ l : L, ∀ S i, sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i) (σ l ⟨S, i⟩).1 :=
    Equiv.sigmaCongrRight fun l => Equiv.piCongrRight fun S => Equiv.piCongrRight fun i =>
      Equiv.cast (congrArg (sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i))
        (sy.synchronizer_next_of_isSome ⟨R₁, R₂⟩ p₁ l.1 l.2 ⟨S, i⟩))
  let e₂ : (Σ l : L, ∀ S i,
      sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i) (σ l ⟨S, i⟩).1) ≃
      Σ l : L, {c₂ : ∀ k : G₂.ChildRef l.1, G₂.Derivation k.1 //
        ∀ j : G₁.ChildRef p₁, Derivation.Synced sy (ch₁ j.1 j.2) (c₂ (σ l j))} :=
    Equiv.sigmaCongrRight fun l =>
      (Equiv.piCurry fun S i =>
          sy.synchronizer.Run sy.synchronizerKept S (ch₁ S i) (σ l ⟨S, i⟩).1).symm.trans <|
        (Equiv.piCongrRight fun j => E j.1 j.2 _).trans <|
        Equiv.subtypePiEquivPi.symm.trans <|
        Equiv.subtypeEquiv (Equiv.piCongrLeft (fun k => G₂.Derivation k.1) (σ l)) fun c => by
          simp only [Equiv.piCongrLeft_apply_apply]
  let e₃ : (Σ l : L, {c₂ : ∀ k : G₂.ChildRef l.1, G₂.Derivation k.1 //
        ∀ j : G₁.ChildRef p₁, Derivation.Synced sy (ch₁ j.1 j.2) (c₂ (σ l j))}) ≃
      {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy (.node p₁ ch₁) τ₂} :=
    { toFun x := ⟨.node x.1.1 fun S i => x.2.1 ⟨S, i⟩, ⟨x.1.2, x.2.2⟩⟩
      invFun := fun ⟨τ₂, h⟩ => match τ₂, h with
        | .node p₂ ch₂, h => ⟨⟨p₂, h.fst⟩, ⟨fun k => ch₂ k.1 k.2, h.snd⟩⟩
      left_inv := by rintro ⟨⟨p₂, h⟩, c₂, hc⟩; rfl
      right_inv := by
        rintro ⟨τ₂, h⟩
        cases τ₂ with
        | node p₂ ch₂ => rfl }
  e₀.trans (e₁.trans (e₂.trans e₃))

/-- **The runs of the product synchronizer are the synchronised derivations**: along
the paired labels, the runs on a derivation `τ₁` of `G₁` from the state `R₂` are the
derivations of `G₂` from `R₂` synchronised with `τ₁`; at every node the label is the paired
production of `G₂`, and the children follow the reference bijection. -/
noncomputable def runSyncedEquiv :
    ∀ (R₁ : V₁) (τ₁ : G₁.Derivation R₁) (R₂ : V₂),
      sy.synchronizer.Run sy.synchronizerKept R₁ τ₁ R₂ ≃
        {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy τ₁ τ₂}
  | _, .node p₁ ch₁, R₂ => sy.runNodeEquiv p₁ ch₁ R₂ fun S i T =>
      runSyncedEquiv _ (ch₁ S i) T

/-- **The runs of the product synchronizer are the synchronised derivations** (as a statement):
along the paired labels, on every derivation `τ₁` of `G₁` and from every
state `R₂`, the runs are in bijection with the derivations of `G₂` from `R₂` synchronised with
`τ₁`. -/
theorem nonempty_runEquiv_synced :
    ∀ (R₁ : V₁) (τ₁ : G₁.Derivation R₁) (R₂ : V₂),
      Nonempty (sy.synchronizer.Run sy.synchronizerKept R₁ τ₁ R₂ ≃
        {τ₂ : G₂.Derivation R₂ // Derivation.Synced sy τ₁ τ₂}) :=
  fun R₁ τ₁ R₂ => ⟨sy.runSyncedEquiv R₁ τ₁ R₂⟩

end Runs

end Synchronization

end Skeleton

end PricedGrammars
