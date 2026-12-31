/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.ConstrainedForgetBijection
public import PricedGrammars.StructureChange.ConstraintProduct
import PricedGrammars.Classical.Combinatorics.SigmaFiberSum
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.IteratedConstraint

/-!
# The iterated constraint and the product constraint agree below the fresh roots

Constraining a grammar `G` by a deterministic bottom-up tree automaton `𝒜` gives `G_𝒜` (formed
when the constraint is not refused, `hs`); reading a second automaton `ℬ` on it (`readOn`) and
constraining again gives the iterated constraint. Constraining `G` once by the product `𝒜 × ℬ`
gives the product constraint `G_{𝒜×ℬ}`. This file proves that the replicating duplications the two
are built on are one skeleton up to the renaming of copies `⟨⟨R, q⟩, q′⟩ ↦ ⟨R, (q, q′)⟩`; that
the two constrained grammars agree from every reached copy below the fresh roots, where the
iterated constraint has two fresh layers and the product constraint one; which start productions
the fresh layers keep; and that forgetting the states, twice on one side and once on the other, is
a bijection onto the same set of derivations of `G`. Every grammar `G` and every pair of automata
with nonempty state sets (the replicating duplication and the fresh start are formed over a
nonempty state set) is covered; the statements on the constrained grammars take the proofs that
they are formed.

## Main definitions

* `TreeAutomaton.iterStateIso` — the isomorphism of skeletons between the replicating duplication
  by `Q₂` of the replicating duplication of `G` by `Q₁` and the replicating duplication of `G` by
  `Q₁ × Q₂`, rooted at any copy.
* `TreeAutomaton.iterKeptProductionEquiv` — the bijection between the productions of the
  iterated constraint at a reached copy `⟨⟨some x, hx⟩, q′⟩` and the productions of `G_{𝒜×ℬ}` at
  `⟨x.1, (x.2, q′)⟩`.
* `TreeAutomaton.iterRestrictAgreement` — the agreement of the iterated constraint from a reached
  copy `⟨⟨some x, hx⟩, q′⟩` with `G_{𝒜×ℬ}` from `⟨x.1, (x.2, q′)⟩`.

## Main results

* `TreeAutomaton.iterProductionEquiv_mult`, `TreeAutomaton.exists_iterStateIso` — the renaming keeps
  multiplicities and surcharges: the two replicating duplications are isomorphic skeletons along
  `TreeAutomaton.iterRuleEquiv` and `TreeAutomaton.iterProductionEquiv`, rooted at every copy, and
  the renaming matches the transitions of `𝒜` and `ℬ` with those of `𝒜 × ℬ`.
* `TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn` — a copy reached below the fresh roots
  of the iterated constraint has its renamed copy reached in `G_{𝒜×ℬ}`.
* `TreeAutomaton.iterConstrainedProductionRaw_kept`,
  `TreeAutomaton.iterConstrainedProductionRaw_injective`,
  `TreeAutomaton.exists_iterRestrictAgreement`, `TreeAutomaton.iterRestrictAgreement_rootEquiv` —
  below the fresh roots the productions of the two constrained grammars correspond along the
  renaming, and the two agree (rules reached, productions, multiplicities, surcharges), the
  agreement carrying `TreeAutomaton.iterKeptProductionEquiv` at the reached copy.
* `TreeAutomaton.isMaskProductive_readOn_productStart_none_iff`, `TreeAutomaton.iter_fresh_layers`
  — the fresh layers: a start production of either constrained grammar, and a production of the
  second layer of the iterated constraint, exists, among the accepting states, exactly at the states
  or state pairs to which some derivation of `G` from the start evaluates (with acceptance by `𝒜` on
  the first layer of the iterated constraint).
* `TreeAutomaton.not_isConstrainRefused_readOn_of_isAcceptedBy` — a derivation accepted by
  both automata makes the iterated constraint formed.
* `TreeAutomaton.iterConstrainedForget_isSome`, `TreeAutomaton.iterConstrainedForget_injective`,
  `TreeAutomaton.exists_iterConstrainedForget_eq` — forgetting the states
  twice is defined everywhere, and injective and onto the derivations
  accepted by both automata.
* `TreeAutomaton.nodeCount_iterConstrainedForget`,
  `TreeAutomaton.exists_evalState_derivCharge_iterConstrainedForget` — it removes two nodes, and
  takes the two fresh-root charges off the inherited charge.
* `TreeAutomaton.prodConstrainedForget_isSome`, `TreeAutomaton.exists_prodConstrainedForget_eq`
  — the same for the product constraint, with one node and one fresh-root charge read through
  `TreeAutomaton.constrainedForget_injective`, `TreeAutomaton.nodeCount_constrainedForget` and
  `TreeAutomaton.exists_evalState_derivCharge_constrainedForget` at `𝒜 × ℬ`.

## Modeling decisions

* **The isomorphism is data, on the replicating duplications.** `iterStateIso` has the renaming
  maps as its fields, so its rule and production maps are `TreeAutomaton.iterRuleEquiv` and
  `TreeAutomaton.iterProductionEquiv` by definition; a multiplicity of the iterated side counts
  references through `ReplicatingDuplication.refEquiv`. Every copy there has every production of
  its rule; the transitions of the automata are kept families on them, and the renaming carries
  them (`TreeAutomaton.iterProductionEquiv_mem_transitionMask_iff`).
* **Both constrained grammars are compared as formed.** Below the fresh roots the iterated
  constraint is compared with `G_{𝒜×ℬ}` itself, at reached copies; a production is read through
  the product skeleton with the fresh start (`iterConstrainedProductionRaw`), and the copies that
  derive within the transitions correspond by `isMaskProductive_readOn_productStart_some_iff` and
  `isMaskProductive_prod_productStart_some_iff`. The statements on `G_{𝒜×ℬ}` take the proof `hs₂`
  that it is formed; it also follows from the proof `hs'` for the iterated constraint
  (`TreeAutomaton.isConstrainRefused_readOn_iff`), and is kept as a binder since it names the
  grammar. The correspondence of productions and the agreement are chosen from the theorems that
  state them (`iterConstrainedProductionRaw_kept`, `exists_iterRestrictAgreement`), and are read
  through `iterKeptProductionEquiv_apply_val` and `iterRestrictAgreement_rootEquiv`.
* **Forgetting twice.** The outer layer is the forgetting at `ℬ` read on `G_𝒜`, through the
  lemmas `constrainedForget_isSome`, `constrainedForget_injective`,
  `exists_constrainedForget_eq`,
  `TreeAutomaton.nodeCount_constrainedForget`, `derivCharge_constrainedForget`; the inner layer is
  the forgetting at `𝒜` (`constrainedForget_injective` and its companions).

## Scope

Skeleton, productivity and derivation statements only: no share vector, pricing or law appears.
The two constrained grammars are not isomorphic as wholes (the fresh layers differ); they are
compared from reached copies below the fresh roots and on the productions of the fresh layers.
Every statement naming `G_𝒜` takes the proof `hs` that it is formed (or derives it from an
accepted derivation), and so does every statement naming the iterated constraint or
`G_{𝒜×ℬ}`.

## Tags

tree automaton, product automaton, iterated constraint, skeleton isomorphism, agreement,
forgetful map
-/
@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-- A fresh start production, of a skeleton with a fresh start, that the kept family keeps is
kept-productive along the family iff the rule it references derives within the family. -/
private theorem mem_keptProductiveMask_addStart_none_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) {ι : Type} [Fintype ι] [Nonempty ι] (target : ι → V)
    (K : ∀ R, Finset ((G.addStart target).Production R)) (i : ι) (hi : i ∈ K none) :
    i ∈ (G.addStart target).keptProductiveMask K none ↔
      (G.addStart target).IsMaskProductive K (some (target i)) := by
  refine ⟨fun h => ((mem_keptProductiveMask _ _).1 h).2 _ ?_,
    fun h => (mem_keptProductiveMask _ _).2 ⟨hi, fun S hS => ?_⟩⟩
  · rw [addStart_mult_none, if_pos rfl]
    exact one_ne_zero
  · rw [addStart_mult_none] at hS
    split_ifs at hS with hSi
    · exact hSi ▸ h
    · exact absurd rfl hS

/-- An agreement from a map of rules, with a bijection of the productions at each rule, that is
injective, transports multiplicities and surcharges, and sends no reference outside its image, on
the rules reached from a rule `R₀`. -/
noncomputable def reachAgreementOfReach {W W' : Type} [Fintype W] [Fintype W']
    {H : Skeleton W} {H' : Skeleton W'} (R₀ : W) (f : W → W')
    (e : ∀ u, H.Reach R₀ u → (H.Production u ≃ H'.Production (f u)))
    (hf : ∀ u v, H.Reach R₀ u → H.Reach R₀ v → f u = f v → u = v)
    (hmult : ∀ u (hu : H.Reach R₀ u) (p : H.Production u) v, H.Reach R₀ v →
      H'.mult (f u) (e u hu p) (f v) = H.mult u p v)
    (hout : ∀ u (hu : H.Reach R₀ u) (p : H.Production u) T, H'.mult (f u) (e u hu p) T ≠ 0 →
      ∃ v, H.mult u p v ≠ 0 ∧ f v = T)
    (hcost : ∀ u (hu : H.Reach R₀ u) (p : H.Production u),
      H'.cost (f u) (e u hu p) = H.cost u p) :
    H.ReachAgreement H' R₀ (f R₀) :=
  have fwd : ∀ S, H.Reach R₀ S → H'.Reach (f R₀) (f S) := by
    intro S h
    induction h with
    | refl => exact CountFlow.UsedReaches.refl
    | @step T U hT q _ hm ih =>
      exact ih.step (e T hT q) trivial (by
        rw [hmult T hT q U (hT.step q trivial hm)]
        exact hm)
  have bwd : ∀ S', H'.Reach (f R₀) S' → ∃ S, H.Reach R₀ S ∧ f S = S' := by
    intro S' h
    induction h with
    | refl => exact ⟨R₀, CountFlow.UsedReaches.refl, rfl⟩
    | @step T' U' _ q _ hm ih =>
      obtain ⟨T, hT, rfl⟩ := ih
      have hm' : H'.mult (f T) (e T hT ((e T hT).symm q)) U' ≠ 0 := by
        rw [Equiv.apply_symm_apply]
        exact hm
      obtain ⟨v, hv, rfl⟩ := hout T hT _ U' hm'
      exact ⟨v, hT.step _ trivial hv, rfl⟩
  { ruleEquiv := Equiv.ofBijective (fun S => ⟨f S.1, fwd S.1 S.2⟩)
      ⟨fun S T h => Subtype.ext (hf S.1 T.1 S.2 T.2 (congrArg Subtype.val h)), fun S' => by
        obtain ⟨S, hS, hR⟩ := bwd S'.1 S'.2
        exact ⟨⟨S, hS⟩, Subtype.ext hR⟩⟩
    ruleEquiv_root := rfl
    productionEquiv S := e S.1 S.2
    mult_eq S p T := hmult S.1 S.2 p T.1 T.2
    cost_eq S p := hcost S.1 S.2 p }

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q₁ Q₂ : Type}
  [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]
  (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂)

/-- The renaming keeps multiplicities: the occurrences of a child copy `⟨⟨S, k⟩, k′⟩` in a
production of the replicating duplication by `Q₂` of the replicating duplication of `G` by `Q₁`
are the occurrences of `⟨S, (k, k′)⟩` in the renamed production of the replicating duplication of
`G` by `Q₁ × Q₂`. -/
theorem iterProductionEquiv_mult (x : Σ _ : (Σ _ : V, Q₁), Q₂)
    (f : (ReplicatingDuplication.replicateGraph
      (ReplicatingDuplication.replicateGraph G fun _ => Q₁) fun _ => Q₂).Production x)
    (y : Σ _ : (Σ _ : V, Q₁), Q₂) :
    (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂).mult (iterRuleEquiv x)
        (iterProductionEquiv G x f) (iterRuleEquiv y) =
      (ReplicatingDuplication.replicateGraph
        (ReplicatingDuplication.replicateGraph G fun _ => Q₁) fun _ => Q₂).mult x f y := by
  obtain ⟨⟨R, q⟩, q'⟩ := x
  obtain ⟨⟨S, k⟩, k'⟩ := y
  obtain ⟨⟨p, c⟩, c'⟩ := f
  change (Finset.univ.filter fun i : Fin (G.mult R p S) =>
      (c ⟨S, i⟩, c' (ReplicatingDuplication.refEquiv G _ ⟨R, q⟩ ⟨p, c⟩ ⟨S, i⟩)) = (k, k')).card =
    (Finset.univ.filter fun j : Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q₁).mult
        ⟨R, q⟩ ⟨p, c⟩ ⟨S, k⟩) => c' ⟨⟨S, k⟩, j⟩ = k').card
  rw [Finset.card_filter_fin_eq_card_sigma (fun T => G.mult R p T) S
      (fun z => (c z, c' (ReplicatingDuplication.refEquiv G _ ⟨R, q⟩ ⟨p, c⟩ z)) = (k, k')),
    Finset.card_filter_fin_eq_card_sigma
      (fun y => (ReplicatingDuplication.replicateGraph G fun _ => Q₁).mult ⟨R, q⟩ ⟨p, c⟩ y)
      ⟨S, k⟩ (fun w => c' w = k')]
  refine Fintype.card_congr ((ReplicatingDuplication.refEquiv G _ ⟨R, q⟩ ⟨p, c⟩).subtypeEquiv
    fun z => ?_)
  obtain ⟨T, i⟩ := z
  change (T = S ∧ (c ⟨T, i⟩, _) = (k, k')) ↔ ((⟨T, c ⟨T, i⟩⟩ : Σ _ : V, Q₁) = ⟨S, k⟩ ∧ _)
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact ⟨by rw [h₁], h₂⟩
  · rintro ⟨h, h₂⟩
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj h
    exact ⟨rfl, Prod.ext (eq_of_heq h₁) h₂⟩

variable (G) in
/-- **The renaming is an isomorphism of skeletons**: the replicating duplication by `Q₂` of the
replicating duplication of `G` by `Q₁`, and the replicating duplication of `G` by `Q₁ × Q₂`,
rooted at any copy `x` and its renaming, with the rule map `TreeAutomaton.iterRuleEquiv` and the
production map `TreeAutomaton.iterProductionEquiv`; multiplicities and surcharges are kept. -/
noncomputable def iterStateIso (x : Σ _ : (Σ _ : V, Q₁), Q₂) :
    (ReplicatingDuplication.replicateGraph (ReplicatingDuplication.replicateGraph G fun _ => Q₁)
        fun _ => Q₂).SkeletonIso (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂) x
      (iterRuleEquiv x) where
  ruleEquiv := iterRuleEquiv
  ruleEquiv_start := rfl
  productionEquiv := iterProductionEquiv G
  mult_eq := iterProductionEquiv_mult
  cost_eq _ _ := rfl

variable (G) in
/-- The production map of `iterStateIso` is the renaming of productions. -/
@[simp]
theorem iterStateIso_productionEquiv (x : Σ _ : (Σ _ : V, Q₁), Q₂) :
    (iterStateIso G x).productionEquiv = iterProductionEquiv G := rfl

variable (G) in
/-- **The two replicating duplications are one skeleton, along the renaming**: at every copy `x`
there is an isomorphism of skeletons rooted at `x` and its renaming whose rule map is
`TreeAutomaton.iterRuleEquiv` and whose production map is `TreeAutomaton.iterProductionEquiv`;
and, for every pair of automata, the renaming carries the transitions of `𝒜` and of `ℬ` read on
the duplication by `Q₁` onto those of `𝒜 × ℬ` (a renamed production is a transition of the
product exactly when the production it comes from is a transition of both), so the isomorphism
matches the transition kept families of the two state grammars. -/
theorem exists_iterStateIso :
    (∀ x : Σ _ : (Σ _ : V, Q₁), Q₂,
      ∃ e : (ReplicatingDuplication.replicateGraph
          (ReplicatingDuplication.replicateGraph G fun _ => Q₁) fun _ => Q₂).SkeletonIso
          (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂) x (iterRuleEquiv x),
        (∀ y, e.ruleEquiv y = iterRuleEquiv y) ∧
        ∀ y (f : (ReplicatingDuplication.replicateGraph
            (ReplicatingDuplication.replicateGraph G fun _ => Q₁) fun _ => Q₂).Production y),
          (⟨e.ruleEquiv y, e.productionEquiv y f⟩ :
              Σ z, (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂).Production z) =
            ⟨iterRuleEquiv y, iterProductionEquiv G y f⟩) ∧
    ∀ (𝒜 : G.TreeAutomaton Q₁) (ℬ : G.TreeAutomaton Q₂) x e,
      iterProductionEquiv G x e ∈ (𝒜.prod ℬ).transitionMask (iterRuleEquiv x) ↔
        e.1 ∈ 𝒜.transitionMask x.1 ∧ e ∈ (ℬ.readOnState Q₁).transitionMask x :=
  ⟨fun x => ⟨iterStateIso G x, fun _ => rfl, fun _ _ => rfl⟩,
    fun 𝒜 ℬ => 𝒜.iterProductionEquiv_mem_transitionMask_iff ℬ⟩

/-! ### The productions below the fresh roots -/

variable (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)

/-- The renaming of a production of the iterated constraint below its fresh roots keeps the
multiplicity towards every copy of a rule of `G_𝒜`, the grammar constrained by `𝒜`, below its fresh
start. Here neither the constraint by `𝒜` nor the iterated constraint is refused. -/
theorem iterConstrainedProductionRaw_mult
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩)
    (y : Σ _ : V, Q₁)
    (hy : some y ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (k' : Q₂) :
    (productStart G (Q₁ × Q₂) s).mult (some ⟨x.1, (x.2, q')⟩)
        (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 (some ⟨y.1, (y.2, k')⟩) =
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).mult
        (some ⟨⟨some x, hx⟩, q'⟩) e.1 (some ⟨⟨some y, hy⟩, k'⟩) :=
  iterProductionEquiv_mult ⟨x, q'⟩ _ ⟨y, k'⟩

/-- A production of the iterated constraint below its fresh roots is renamed to a kept productive
production of the product skeleton with the fresh start. -/
private theorem iterConstrainedProductionRaw_mem
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩) :
    (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 ∈
      (productStart G (Q₁ × Q₂) s).keptProductiveMask ((𝒜.prod ℬ).constraintKept s)
        (some ⟨x.1, (x.2, q')⟩) := by
  refine (mem_keptProductiveMask _ _).2
    ⟨(𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).2, fun S hS => ?_⟩
  obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s _ hS
  have hm := productStart_mult_ne_zero s e.1.1.1 z
  have hy := 𝒜.constrainedGrammar_child_mem s hs _ e.1.1
    ⟨some ⟨z.1, e.1.1.1.2 z⟩, ⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have h₁ := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs' x hx q' hx' e
    ⟨z.1, e.1.1.1.2 z⟩ hy ((𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1.2 z).2
  have h₂ := ((mem_keptProductiveMask _ _).1 e.2).2 _ (h₁ ▸ hS)
  exact (𝒜.isMaskProductive_prod_productStart_some_iff ℬ s z.1 _ _).2
    ((𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s hs _ hy _).1 h₂)

/-- Every production of the product skeleton with the fresh start that is kept productive for
`𝒜 × ℬ`, at the renamed copy of a rule of the iterated constraint below its fresh roots, is the
renaming of a production of the iterated constraint. Here neither the constraint by `𝒜` nor the
iterated constraint is refused. -/
private theorem exists_iterConstrainedProductionRaw_eq
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e' : (productStart G (Q₁ × Q₂) s).Production (some ⟨x.1, (x.2, q')⟩))
    (he' : e' ∈ (productStart G (Q₁ × Q₂) s).keptProductiveMask ((𝒜.prod ℬ).constraintKept s)
      (some ⟨x.1, (x.2, q')⟩)) :
    ∃ e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩,
      (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 = e' := by
  obtain ⟨f, hf⟩ : ∃ f, iterProductionEquiv G ⟨x, q'⟩ f = e' :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have hgen : ∀ y : Σ _ : (Σ _ : V, Q₁), Q₂,
      (ReplicatingDuplication.replicateGraph (ReplicatingDuplication.replicateGraph G
        fun _ => Q₁) fun _ => Q₂).mult ⟨x, q'⟩ f y ≠ 0 →
        ∃ τ : G.Derivation y.1.1, 𝒜.evalState τ = some y.1.2 ∧ ℬ.evalState τ = some y.2 := by
    intro y hy
    rw [← iterProductionEquiv_mult, hf] at hy
    exact (𝒜.isMaskProductive_prod_productStart_some_iff ℬ s _ _ _).1
      (((mem_keptProductiveMask _ _).1 he').2 _ hy)
  have hT := ((mem_keptProductiveMask _ _).1 he').1
  rw [← hf] at hT
  obtain ⟨hT₁, hT₂⟩ := (𝒜.iterProductionEquiv_mem_transitionMask_iff ℬ ⟨x, q'⟩ f).1 hT
  obtain ⟨f₀, c⟩ := f
  have hf₀ : f₀ ∈ (productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s) (some x) := by
    refine (mem_keptProductiveMask _ _).2 ⟨hT₁, fun S hS => ?_⟩
    obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s _ hS
    have hsum := ReplicatingDuplication.sum_replicateGraph_mult
      (ReplicatingDuplication.replicateGraph G fun _ => Q₁) (fun _ => Q₂) x q' f₀ c
      ⟨z.1, f₀.2 z⟩
    obtain ⟨k', -, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne hS)
    obtain ⟨τ, hτ, -⟩ := hgen ⟨⟨z.1, f₀.2 z⟩, k'⟩ hk'
    exact (𝒜.isMaskProductive_productStart_some_iff_exists s _ _).2 ⟨τ, hτ⟩
  let g : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩ := ⟨f₀, hf₀⟩
  let c' : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs) (fun _ => Q₂) g :=
    fun w =>
      match w with
      | ⟨⟨none, _⟩, i⟩ => absurd i.2 (Nat.not_lt_zero _)
      | ⟨⟨some y, _⟩, i⟩ => c ⟨y, i⟩
  let e₁ : (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).Production
      (some ⟨⟨some x, hx⟩, q'⟩) := ⟨g, c'⟩
  have he₁ : e₁ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptProductiveMask
      ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) (some ⟨⟨some x, hx⟩, q'⟩) := by
    refine (mem_keptProductiveMask _ _).2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hT₂).2⟩, fun S hS => ?_⟩
    obtain ⟨z, rfl⟩ :=
      exists_of_productStart_mult_ne_zero (𝒜.constrainedStart s hs) e₁ hS
    obtain ⟨⟨_ | y, hy⟩, i⟩ := z
    · exact absurd i.2 (Nat.not_lt_zero _)
    · have hm := productStart_mult_ne_zero (𝒜.constrainedStart s hs) e₁
        ⟨⟨some y, hy⟩, i⟩
      obtain ⟨τ, hτ₁, hτ₂⟩ := hgen ⟨y, c ⟨y, i⟩⟩ hm
      exact (𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s hs y hy _).2 ⟨τ, hτ₁, hτ₂⟩
  exact ⟨⟨e₁, he₁⟩, hf⟩

/-- The renaming of the productions of the iterated constraint below its fresh roots is injective on
the underlying productions of the product skeleton with the fresh start. Here neither the constraint
by `𝒜` nor the iterated constraint is refused. -/
theorem iterConstrainedProductionRaw_injective
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs')) :
    Function.Injective fun e => (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 := by
  intro e₁ e₂ h
  have h' := (iterProductionEquiv G ⟨x, q'⟩).injective h
  obtain ⟨⟨⟨f₁, hf₁⟩, c₁⟩, hk₁⟩ := e₁
  obtain ⟨⟨⟨f₂, hf₂⟩, c₂⟩, hk₂⟩ := e₂
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj h'
  have hc' : c₁ = c₂ := by
    funext w
    obtain ⟨⟨_ | y, hy⟩, i⟩ := w
    · exact absurd i.2 (Nat.not_lt_zero _)
    · exact congrFun (eq_of_heq hc) ⟨y, i⟩
  cases hc'
  rfl

/-- **A copy reached below the fresh roots of the iterated constraint is reached in the product
constraint**: if the copy `((R, q), q′)` is a rule of the iterated constraint, the copy
`(R, (q, q′))` is a rule of the grammar constrained by `𝒜 × ℬ`. Here none of the constraint by `𝒜`,
the iterated constraint and the product constraint is refused. -/
theorem mem_reachSet_prod_of_mem_reachSet_readOn (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)) :
    some ⟨x.1, (x.2, q')⟩ ∈ (productStart G (Q₁ × Q₂) s).keptReachSet
      ((𝒜.prod ℬ).constraintKept s) none
      ((𝒜.prod ℬ).isMaskProductive_of_not_isConstrainRefused hs₂) := by
  rw [mem_keptReachSet] at h₁ ⊢
  suffices key : ∀ Y, CountFlow.UsedReaches
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs))
      (fun T q => q ∈ (productStart (𝒜.constrainedGrammar s hs) Q₂
        (𝒜.constrainedStart s hs)).keptProductiveMask
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) T) none Y →
      (∀ q'' : Q₂, Y = some ⟨𝒜.constrainedStart s hs, q''⟩ → q'' ∈ ℬ.accepting) ∧
      ∀ (y : Σ _ : V, Q₁) (hy : some y ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s)
          none (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
        (q'' : Q₂), Y = some ⟨⟨some y, hy⟩, q''⟩ →
        CountFlow.UsedReaches (productStart G (Q₁ × Q₂) s)
          (fun T q => q ∈ (productStart G (Q₁ × Q₂) s).keptProductiveMask
            ((𝒜.prod ℬ).constraintKept s) T) none
          (some ⟨y.1, (y.2, q'')⟩) from (key _ h₁).2 x hx q' rfl
  have hne : ∀ (y : Σ _ : V, Q₁) (hy : some y ∈ (productStart G Q₁ s).keptReachSet
      (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
      (q₀ q'' : Q₂), (some ⟨⟨some y, hy⟩, q₀⟩ : Option (Σ _ : 𝒜.ConstrainedRule s hs, Q₂)) ≠
        some ⟨𝒜.constrainedStart s hs, q''⟩ := fun y hy q₀ q'' h => by
    have h' := congrArg (Option.map fun z => z.1.1) h
    simp [constrainedStart, keptStart] at h'
  intro Y hY
  induction hY with
  | refl => exact ⟨fun _ h => absurd h (by simp), fun _ _ _ h => absurd h (by simp)⟩
  | @step T Y hT e hk hm ih =>
    rcases T with _ | ⟨⟨_ | y₀, hy₀⟩, q₀⟩
    · have hY : Y = some ⟨𝒜.constrainedStart s hs, e⟩ := by
        by_contra hne
        exact hm (by change (if Y = some _ then 1 else 0) = 0; exact if_neg hne)
      subst hY
      refine ⟨fun q'' h => ?_, fun y hy q'' h => absurd h.symm (hne y hy q'' e)⟩
      obtain rfl : e = q'' := eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
      exact ((mem_keptProductiveMask _ _).1 hk).1
    · obtain ⟨i, c'⟩ := e
      have hk' := (mem_keptProductiveMask _ _).1 hk
      have hgen := hk'.2 Y hm
      obtain ⟨⟨⟨S, hS⟩, j⟩, hYz⟩ := exists_of_productStart_mult_ne_zero
        (𝒜.constrainedStart s hs) _ hm
      have hS' : S = some ⟨s, i.1⟩ := by
        by_contra hne'
        have hj : j.1 < if S = some ⟨s, i.1⟩ then 1 else 0 := j.2
        rw [if_neg hne'] at hj
        exact Nat.not_lt_zero _ hj
      subst hS'
      have hj1 : j.1 < 1 := lt_of_lt_of_eq j.2 (if_pos rfl)
      obtain rfl : j = Fin.cast (if_pos rfl).symm (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 hj1)
      have hstep : c' ⟨⟨some ⟨s, i.1⟩, hS⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩ = q₀ :=
        (Finset.mem_filter.1 hk'.1).2
      have hY : Y = some ⟨⟨some ⟨s, i.1⟩, hS⟩, q₀⟩ :=
        hYz.trans (congrArg _ (congrArg _ hstep))
      subst hY
      refine ⟨fun q'' h => absurd h (hne _ _ _ _), fun y hy q'' h => ?_⟩
      have h' := Option.some.inj h
      simp only [Sigma.mk.injEq, Subtype.mk.injEq, Option.some.injEq, heq_eq_eq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      have hq₀ : q₀ ∈ ℬ.accepting := ih.1 q₀ rfl
      obtain ⟨τ, h1, h2⟩ :=
        (𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s hs ⟨s, i.1⟩ hS q₀).1 hgen
      have hpg := (𝒜.isMaskProductive_prod_productStart_some_iff ℬ s s i.1 q₀).2 ⟨τ, h1, h2⟩
      let j : Q₁ × Q₂ := (i.1, q₀)
      have hjk : j ∈ (𝒜.prod ℬ).constraintKept s none :=
        Finset.mem_product.2 ⟨((mem_keptProductiveMask _ _).1 i.2).1, hq₀⟩
      have hj : j ∈ (productStart G (Q₁ × Q₂) s).keptProductiveMask
          ((𝒜.prod ℬ).constraintKept s) none :=
        (mem_keptProductiveMask_addStart_none_iff _ _ _ j hjk).2 hpg
      refine CountFlow.UsedReaches.refl.step j hj fun h0 =>
          one_ne_zero (((𝒜.prod ℬ).constrainedGrammar_mult_none_self s hs₂ ⟨j, hj⟩).symm.trans h0)
    · obtain ⟨z, hYz⟩ := exists_of_productStart_mult_ne_zero
        (𝒜.constrainedStart s hs) e hm
      rcases z with ⟨⟨_ | y', hy'⟩, k⟩
      · exact absurd k.2 (Nat.not_lt_zero _)
      · subst hYz
        refine ⟨fun q'' h => absurd h (hne _ _ _ _), fun y hy q'' h => ?_⟩
        have h' := Option.some.inj h
        simp only [Sigma.mk.injEq, Subtype.mk.injEq, Option.some.injEq, heq_eq_eq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        have hT' := ((productStart (𝒜.constrainedGrammar s hs) Q₂
          (𝒜.constrainedStart s hs)).mem_keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)).2 hT
        have hmult := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs₁ y₀ hy₀ q₀ hT' ⟨e, hk⟩
          y' hy' (e.2 ⟨⟨some y', hy'⟩, k⟩)
        exact (ih.2 y₀ hy₀ q₀ rfl).step
          (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ y₀ hy₀ q₀ hT' ⟨e, hk⟩).1
          (𝒜.iterConstrainedProductionRaw_mem ℬ s hs hs₁ y₀ hy₀ q₀ hT' ⟨e, hk⟩)
          fun h0 => hm (hmult.symm.trans h0)

/-- **Below the fresh roots, the productions correspond along the renaming**: when the constraint by
`𝒜`, the iterated constraint and the product constraint are formed (`hs`, `hs'`, `hs₂`), at every
reached copy `⟨⟨some x, hx⟩, q′⟩` of the iterated constraint, every production is renamed to a
production of `G_{𝒜×ℬ}` at the renamed copy `⟨x.1, (x.2, q′)⟩`, a rule of it by
`TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn`, and every production there is so renamed.
-/
theorem iterConstrainedProductionRaw_kept
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) :
    ∀ (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s)
        none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
      (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
        (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs')),
      (∀ e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
          ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩,
        ∃ e' : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production ⟨some ⟨x.1, (x.2, q')⟩,
            𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs' hs₂ hx'⟩,
          e'.1 = (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1) ∧
      ∀ e' : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production ⟨some ⟨x.1, (x.2, q')⟩,
          𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs' hs₂ hx'⟩,
        ∃ e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
            ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩,
          e'.1 = (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 :=
  fun x hx q' hx' =>
    ⟨fun e => ⟨⟨_, 𝒜.iterConstrainedProductionRaw_mem ℬ s hs hs' x hx q' hx' e⟩, rfl⟩,
      fun e' => (𝒜.exists_iterConstrainedProductionRaw_eq ℬ s hs hs' x hx q' hx' e'.1 e'.2).imp
        fun _ h => h.symm⟩

/-- **The productions below the fresh roots correspond**: when the constraint by `𝒜`, the iterated
constraint and the product constraint are formed (`hs`, `hs'`, `hs₂`), the renaming is a bijection
from the productions of the iterated constraint at a reached copy `⟨⟨some x, hx⟩, q′⟩` onto the
productions of the product constraint `G_{𝒜×ℬ}` at the renamed copy `⟨x.1, (x.2, q′)⟩`, a rule of it
by `TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn`; on the underlying productions it is the
renaming (`iterKeptProductionEquiv_apply_val`). -/
noncomputable def iterKeptProductionEquiv
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs')) :
    ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
        ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩ ≃
      ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production
        ⟨some ⟨x.1, (x.2, q')⟩,
          𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs' hs₂ hx'⟩ :=
  Equiv.ofBijective
    (fun e => ((𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').1 e).choose)
    ⟨fun a b h => 𝒜.iterConstrainedProductionRaw_injective ℬ s hs hs' x hx q' hx'
        ((((𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').1
          a).choose_spec.symm.trans (congrArg Subtype.val h)).trans
          ((𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').1 b).choose_spec),
      fun e' => by
        obtain ⟨e, he⟩ := (𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').2 e'
        exact ⟨e, Subtype.ext
          (((𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').1
            e).choose_spec.trans he.symm)⟩⟩

/-- The production correspondence is the renaming on the underlying productions of the product
skeleton with the fresh start. Here none of the constraint by `𝒜`, the iterated constraint and the
product constraint is refused. -/
@[simp]
theorem iterKeptProductionEquiv_apply_val
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩) :
    (𝒜.iterKeptProductionEquiv ℬ s hs hs' hs₂ x hx q' hx' e).1 =
      (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 :=
  ((𝒜.iterConstrainedProductionRaw_kept ℬ s hs hs' hs₂ x hx q' hx').1 e).choose_spec

/-! ### The agreement below the fresh roots -/

/-- The renaming of the copies of the iterated construction: `((R, q), q′)` to `(R, (q, q′))`; the
fresh layers to the fresh start. Here the constraint by `𝒜` is not refused. -/
def iterBelowRename :
    Option (Σ _ : 𝒜.ConstrainedRule s hs, Q₂) → Option (Σ _ : V, Q₁ × Q₂)
  | some ⟨⟨some z, _⟩, k⟩ => some ⟨z.1, (z.2, k)⟩
  | _ => none

/-- The renaming sends the rules reached in the iterated constraint to rules reached in the product
constraint. Here none of the constraint by `𝒜`, the iterated constraint and the product constraint
is refused. -/
theorem iterBelowRename_mem
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) :
    ∀ R ∈ (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁),
      𝒜.iterBelowRename s hs R ∈ (productStart G (Q₁ × Q₂) s).keptReachSet
        ((𝒜.prod ℬ).constraintKept s) none
        ((𝒜.prod ℬ).isMaskProductive_of_not_isConstrainRefused hs₂)
  | some ⟨⟨some z, hz⟩, k⟩, h => 𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs z hz k hs₁ hs₂ h
  | none, _ => ((𝒜.prod ℬ).constrainedStart s hs₂).2
  | some ⟨⟨none, _⟩, _⟩, _ => ((𝒜.prod ℬ).constrainedStart s hs₂).2

/-- The renaming of the rules of the iterated constraint into the rules of the product constraint.
Here none of the constraint by `𝒜`, the iterated constraint and the product constraint is refused.
-/
def iterBelowMap
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (R : (𝒜.readOn ℬ s hs).ConstrainedRule (𝒜.constrainedStart s hs) hs₁) :
    (𝒜.prod ℬ).ConstrainedRule s hs₂ :=
  ⟨𝒜.iterBelowRename s hs R.1, 𝒜.iterBelowRename_mem ℬ s hs hs₁ hs₂ R.1 R.2⟩

/-- The rules of the iterated constraint reached from a copy below its fresh roots are copies below
its fresh roots. Here neither the constraint by `𝒜` nor the iterated constraint is refused. -/
theorem iter_reach_below
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁))
    (R : (𝒜.readOn ℬ s hs).ConstrainedRule (𝒜.constrainedStart s hs) hs₁)
    (hR : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Reach ⟨_, h₁⟩ R) :
    ∃ (z : Σ _ : V, Q₁) (hz : some z ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s)
        none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (k : Q₂),
      R.1 = some ⟨⟨some z, hz⟩, k⟩ := by
  induction hR with
  | refl => exact ⟨x, hx, q', rfl⟩
  | @step T U _ p _ hm ih =>
    obtain ⟨z, hz, k, hT⟩ := ih
    obtain ⟨T, hT'⟩ := T
    dsimp only at hT
    subst hT
    obtain ⟨⟨⟨_ | y, hy⟩, i⟩, hU⟩ :=
      exists_of_productStart_mult_ne_zero (𝒜.constrainedStart s hs) p.1
        (show (productStart (𝒜.constrainedGrammar s hs) Q₂
            (𝒜.constrainedStart s hs)).mult _ p.1 U.1 ≠ 0 from hm)
    · exact absurd i.2 (Nat.not_lt_zero _)
    · exact ⟨y, hy, _, hU⟩

/-- The renaming of productions at the rules reached from a copy below the fresh roots. Here none of
the constraint by `𝒜`, the iterated constraint and the product constraint is refused. -/
noncomputable def iterBelowEquiv
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)) :
    ∀ R, ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Reach ⟨_, h₁⟩ R →
      (((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Production R ≃
        ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production (𝒜.iterBelowMap ℬ s hs hs₁ hs₂ R))
  | ⟨some ⟨⟨some z, hz⟩, k⟩, h⟩, _ => 𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k h
  | ⟨none, _⟩, hR => False.elim (by
      obtain ⟨_, _, _, h'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hR
      simp at h')
  | ⟨some ⟨⟨none, _⟩, _⟩, _⟩, hR => False.elim (by
      obtain ⟨_, _, _, h'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hR
      simp at h')

/-- **The iterated constraint agrees with the product constraint below a reached copy**: when the
constraint by `𝒜` and both of these are formed (`hs`, `hs₁`, `hs₂`), there is an agreement of the
iterated constraint `(G_𝒜)_{ℬ^𝒜}` from a reached copy `((R, q), q′)` with `G_{𝒜×ℬ}` from the renamed
copy `(R, (q, q′))` (a rule of it by `TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn`) whose
bijection of the productions at that copy is `TreeAutomaton.iterKeptProductionEquiv`. -/
theorem exists_iterRestrictAgreement
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)) :
    ∃ a : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).ReachAgreement
        ((𝒜.prod ℬ).constrainedGrammar s hs₂) ⟨_, h₁⟩
        ⟨some ⟨x.1, (x.2, q')⟩,
          𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs₁ hs₂ h₁⟩,
      ∀ e, a.rootEquiv e = 𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ x hx q' h₁ e :=
  ⟨reachAgreementOfReach _ (𝒜.iterBelowMap ℬ s hs hs₁ hs₂)
      (𝒜.iterBelowEquiv ℬ s hs hs₁ hs₂ x hx q' h₁)
      (by
        rintro ⟨u, hu1⟩ ⟨v, hv1⟩ hu hv huv
        obtain ⟨⟨z1, z2⟩, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
        obtain ⟨⟨y1, y2⟩, hy, k', hv'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hv
        dsimp only at hu' hv'
        subst hu' hv'
        have h : (some ⟨z1, (z2, k)⟩ : Option (Σ _ : V, Q₁ × Q₂)) = some ⟨y1, (y2, k')⟩ :=
          congrArg Subtype.val huv
        simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl)
      (by
        rintro ⟨u, hu1⟩ hu p ⟨v, hv1⟩ hv
        obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
        obtain ⟨y, hy, k', hv'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hv
        dsimp only at hu' hv'
        subst hu' hv'
        have h := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs₁ z hz k hu1 p y hy k'
        rw [← iterKeptProductionEquiv_apply_val (hs₂ := hs₂)] at h
        exact h)
      (by
        rintro ⟨u, hu1⟩ hu p ⟨T, hT1⟩ hT
        obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
        dsimp only at hu'
        subst hu'
        have hS : (productStart G (Q₁ × Q₂) s).mult (some ⟨z.1, (z.2, k)⟩)
            (𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ z hz k hu1 p).1 T ≠ 0 := by
          have hT' : (productStart G (Q₁ × Q₂) s).mult (some ⟨z.1, (z.2, k)⟩)
              (𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k hu1 p).1 T ≠ 0 := hT
          rwa [iterKeptProductionEquiv_apply_val] at hT'
        obtain ⟨w, rfl⟩ := exists_of_productStart_mult_ne_zero s _ hS
        have hm := productStart_mult_ne_zero s p.1.1.1 w
        have hy := 𝒜.constrainedGrammar_child_mem s hs _ p.1.1
          ⟨some ⟨w.1, p.1.1.1.2 w⟩, ⟨0, Nat.pos_of_ne_zero hm⟩⟩
        have h₁' := 𝒜.iterConstrainedProductionRaw_mult ℬ s hs hs₁ z hz k hu1 p
          ⟨w.1, p.1.1.1.2 w⟩ hy ((𝒜.iterConstrainedProductionRaw ℬ s hs hs₁ z hz k hu1 p).1.2 w).2
        have hm' := h₁' ▸ hS
        have hv := ((productStart (𝒜.constrainedGrammar s hs) Q₂
            (𝒜.constrainedStart s hs)).mem_keptReachSet
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
          ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)).2
          ((((productStart (𝒜.constrainedGrammar s hs) Q₂
              (𝒜.constrainedStart s hs)).mem_keptReachSet
            ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
            ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)).1 hu1).step
            p.1 p.2 hm')
        exact ⟨⟨_, hv⟩, hm', rfl⟩)
      (by
        rintro ⟨u, hu1⟩ hu p
        obtain ⟨z, hz, k, hu'⟩ := 𝒜.iter_reach_below ℬ s hs hs₁ x hx q' h₁ _ hu
        dsimp only at hu'
        subst hu'
        change (productStart G (Q₁ × Q₂) s).cost _
          (𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ z hz k hu1 p).1 = _
        rw [iterKeptProductionEquiv_apply_val]
        rfl), fun _ => rfl⟩

/-- **The iterated constraint agrees with the product constraint below a reached copy**: when the
constraint by `𝒜` and both of these are formed (`hs`, `hs₁`, `hs₂`), the iterated constraint
`(G_𝒜)_{ℬ^𝒜}` from a reached copy `((R, q), q′)` agrees with `G_{𝒜×ℬ}` from the renamed copy
`(R, (q, q′))` (a rule of it by `TreeAutomaton.mem_reachSet_prod_of_mem_reachSet_readOn`): the rules
reached correspond along the renaming, with their productions, multiplicities and surcharges; at
that copy the productions correspond by `TreeAutomaton.iterKeptProductionEquiv`
(`iterRestrictAgreement_rootEquiv`). -/
noncomputable def iterRestrictAgreement
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁)) :
    ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).ReachAgreement
      ((𝒜.prod ℬ).constrainedGrammar s hs₂) ⟨_, h₁⟩
      ⟨some ⟨x.1, (x.2, q')⟩,
        𝒜.mem_reachSet_prod_of_mem_reachSet_readOn ℬ s hs x hx q' hs₁ hs₂ h₁⟩ :=
  (𝒜.exists_iterRestrictAgreement ℬ s hs hs₁ hs₂ x hx q' h₁).choose

/-- **At the reached copy, the agreement is the production correspondence**: the bijection of the
productions of `⟨⟨some x, hx⟩, q′⟩` that `iterRestrictAgreement` carries is
`TreeAutomaton.iterKeptProductionEquiv`. Here none of the constraint by `𝒜`, the iterated constraint
and the product constraint is refused. -/
theorem iterRestrictAgreement_rootEquiv
    (hs₁ : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (h₁ : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs₁))
    (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs₁).Production
      ⟨_, h₁⟩) :
    (𝒜.iterRestrictAgreement ℬ s hs hs₁ hs₂ x hx q' h₁).rootEquiv e =
      𝒜.iterKeptProductionEquiv ℬ s hs hs₁ hs₂ x hx q' h₁ e :=
  (𝒜.exists_iterRestrictAgreement ℬ s hs hs₁ hs₂ x hx q' h₁).choose_spec e

/-! ### The fresh layers -/

/-- **The copy `⟨s_𝒜, q′⟩` of the iterated construction derives within its transitions iff some
derivation of `G` from `s` is accepted by `𝒜` and evaluates to `q′` under `ℬ`.** Here `s_𝒜` is the
fresh start of the grammar constrained by `𝒜`, and the constraint by `𝒜` is not refused. -/
theorem isMaskProductive_readOn_productStart_none_iff (q' : Q₂) :
    (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).IsMaskProductive
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
        (some ⟨𝒜.constrainedStart s hs, q'⟩) ↔
      ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ ℬ.evalState τ = some q' := by
  rw [isMaskProductive_productStart_some_iff_exists]
  constructor
  · rintro ⟨τ', hτ'⟩
    cases τ' with
    | node i ch =>
      obtain ⟨τ, hτ, hacc⟩ := 𝒜.constrainedForget_isSome s hs (.node i ch)
      exact ⟨τ, hacc, (𝒜.evalState_readOn ℬ s hs hτ).symm.trans hτ'⟩
  · rintro ⟨τ, hA, hB⟩
    obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hA
    exact ⟨τ', (𝒜.evalState_readOn ℬ s hs hτ').trans hB⟩

/-- **The fresh layers of the iterated constraint and of the product constraint**, read on their
start productions. When the constraint by `𝒜` and both of these are formed (`hs`, `hs'`, `hs₂`), for
accepting states `q` of `𝒜` and `q′` of `ℬ`: the iterated constraint has a start production `q′` iff
some derivation from `s` is accepted by `𝒜` and evaluates to `q′` under `ℬ`; its copy `⟨s_𝒜, q′⟩` of
the fresh start `s_𝒜` of `G_𝒜` is a rule with a production over the fresh production `q` of `G_𝒜`
iff some derivation evaluates to `q` under `𝒜` and to `q′` under `ℬ`; and `G_{𝒜×ℬ}` has the start
production `(q, q′)` iff the same. -/
theorem iter_fresh_layers
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (hs₂ : ¬ (𝒜.prod ℬ).IsConstrainRefused s) :
    (∀ q' ∈ ℬ.accepting,
      (∃ e₁ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
          ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs'), e₁.1 = q') ↔
        ∃ τ : G.Derivation s, 𝒜.IsAcceptedBy τ ∧ ℬ.evalState τ = some q') ∧
    ∀ q ∈ 𝒜.accepting, ∀ q' ∈ ℬ.accepting,
      ((∃ (h : some ⟨𝒜.constrainedStart s hs, q'⟩ ∈
            (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
              ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
              ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
          (e₂ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
            ⟨some ⟨𝒜.constrainedStart s hs, q'⟩, h⟩), e₂.1.1.1 = q) ↔
        ∃ τ : G.Derivation s, 𝒜.evalState τ = some q ∧ ℬ.evalState τ = some q') ∧
      ((∃ e : ((𝒜.prod ℬ).constrainedGrammar s hs₂).Production
          ((𝒜.prod ℬ).constrainedStart s hs₂), e.1 = (q, q')) ↔
        ∃ τ : G.Derivation s, 𝒜.evalState τ = some q ∧ ℬ.evalState τ = some q') := by
  have hB := fun (i : Q₂)
      (hi : i ∈ (𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs) none) =>
    mem_keptProductiveMask_addStart_none_iff
      (ReplicatingDuplication.replicateGraph (𝒜.constrainedGrammar s hs) fun _ => Q₂)
      (stateTarget (𝒜.constrainedStart s hs))
      ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) i hi
  have hP := fun (i : Q₁ × Q₂) (hi : i ∈ (𝒜.prod ℬ).constraintKept s none) =>
    mem_keptProductiveMask_addStart_none_iff
      (ReplicatingDuplication.replicateGraph G fun _ => Q₁ × Q₂) (stateTarget s)
      ((𝒜.prod ℬ).constraintKept s) i hi
  refine ⟨fun q' hq' => ⟨?_, fun h => ?_⟩, fun q hq q' hq' => ⟨⟨?_, fun h => ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact (𝒜.isMaskProductive_readOn_productStart_none_iff ℬ s hs i).1
      ((hB i ((mem_keptProductiveMask _ _).1 hi).1).1 hi)
  · exact ⟨⟨q', (hB q' hq').2 ((𝒜.isMaskProductive_readOn_productStart_none_iff ℬ s hs q').2 h)⟩,
      rfl⟩
  · rintro ⟨-, ⟨⟨i, c⟩, hk⟩, rfl⟩
    have hk' := (mem_keptProductiveMask _ _).1 hk
    have hm := productStart_mult_ne_zero (𝒜.constrainedStart s hs) ⟨i, c⟩
      ⟨⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
        ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩,
        Fin.cast (𝒜.constrainedGrammar_mult_none_self s hs i).symm 0⟩
    obtain ⟨τ, h₁, h₂⟩ := (𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s hs _ _ _).1
      (hk'.2 _ hm)
    exact ⟨τ, h₁, h₂.trans (congrArg some (Finset.mem_filter.1 hk'.1).2)⟩
  · obtain ⟨τ, h₁, h₂⟩ := h
    let i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs) :=
      ⟨q, (mem_keptProductiveMask_addStart_none_iff _ _ _ q hq).2
        ((𝒜.isMaskProductive_productStart_some_iff_exists s s q).2 ⟨τ, h₁⟩)⟩
    let e : (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).Production
        (some ⟨𝒜.constrainedStart s hs, q'⟩) := ⟨i, fun _ => q'⟩
    have he : e ∈ (productStart (𝒜.constrainedGrammar s hs) Q₂
        (𝒜.constrainedStart s hs)).keptProductiveMask
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
        (some ⟨𝒜.constrainedStart s hs, q'⟩) := by
      refine (mem_keptProductiveMask _ _).2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun S hS => ?_⟩
      obtain ⟨⟨⟨T, hT'⟩, j⟩, rfl⟩ :=
        exists_of_productStart_mult_ne_zero (𝒜.constrainedStart s hs) e hS
      have hT : T = some ⟨s, q⟩ := by
        by_contra hne
        have hj : j.1 < if T = some ⟨s, q⟩ then 1 else 0 := j.2
        rw [if_neg hne] at hj
        exact Nat.not_lt_zero _ hj
      subst hT
      exact (𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s hs ⟨s, q⟩ hT' q').2 ⟨τ, h₁, h₂⟩
    have hk₀ : q' ∈
        (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptProductiveMask
          ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none :=
      (hB q' hq').2 ((𝒜.isMaskProductive_readOn_productStart_none_iff ℬ s hs q').2
        ⟨τ, ⟨q, hq, h₁⟩, h₂⟩)
    have hreach := ((productStart (𝒜.constrainedGrammar s hs) Q₂
        (𝒜.constrainedStart s hs)).mem_keptReachSet
      ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs))
      ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs')).2
      (CountFlow.UsedReaches.refl.step q' hk₀ fun h0 => one_ne_zero
        (((𝒜.readOn ℬ s hs).constrainedGrammar_mult_none_self _ hs' ⟨q', hk₀⟩).symm.trans
          h0))
    exact ⟨hreach, ⟨e, he⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, hiq⟩
    have hg := (hP i ((mem_keptProductiveMask _ _).1 hi).1).1 hi
    cases hiq
    exact (𝒜.isMaskProductive_prod_productStart_some_iff ℬ s s q q').1 hg
  · intro h
    exact ⟨⟨(q, q'), (hP _ (Finset.mem_product.2 ⟨hq, hq'⟩)).2
      ((𝒜.isMaskProductive_prod_productStart_some_iff ℬ s s q q').2 h)⟩, rfl⟩

/-! ### Forgetting twice -/

/-- **A derivation accepted by both automata makes the iterated constraint formed**: `G_𝒜` is
formed, and the iterated constraint is not refused. -/
theorem not_isConstrainRefused_readOn_of_isAcceptedBy {τ : G.Derivation s}
    (hA : 𝒜.IsAcceptedBy τ) (hB : ℬ.IsAcceptedBy τ) :
    ¬ (𝒜.readOn ℬ s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)).IsConstrainRefused
      (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)) := by
  obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hA
  exact (𝒜.readOn ℬ s _).not_isConstrainRefused_of_isAcceptedBy
    ((𝒜.isAcceptedBy_readOn_iff ℬ s _ hτ').2 hB)

/-- **Forgetting the states twice is defined everywhere.** For a constraint by `𝒜` and an iterated
constraint that are not refused, forgetting the states of `ℬ` read on `G_𝒜` and then those of `𝒜`
sends every derivation of the iterated constraint from its fresh start to a derivation of `G` from
`s` accepted by `𝒜` and by `ℬ`. -/
theorem iterConstrainedForget_isSome
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (τ'' : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Derivation
        ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs')) :
    ∃ τ, ((𝒜.readOn ℬ s hs).constrainedForget (𝒜.constrainedStart s hs) hs' τ'').bind
          (𝒜.constrainedForget s hs) = some τ ∧
      𝒜.IsAcceptedBy τ ∧ ℬ.IsAcceptedBy τ := by
  obtain ⟨τ', h', hacc'⟩ := (𝒜.readOn ℬ s hs).constrainedForget_isSome _ hs' τ''
  obtain ⟨τ, h, hacc⟩ := 𝒜.constrainedForget_isSome s hs τ'
  exact ⟨τ, by rw [h']; exact h, hacc, (𝒜.isAcceptedBy_readOn_iff ℬ s hs h).1 hacc'⟩

/-- **Forgetting the states twice is injective**. Here neither the constraint by `𝒜` nor the
iterated constraint is refused. -/
theorem iterConstrainedForget_injective
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    {τ₁ τ₂ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Derivation
      ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs')} {τ : G.Derivation s}
    (h₁ : ((𝒜.readOn ℬ s hs).constrainedForget (𝒜.constrainedStart s hs) hs' τ₁).bind
      (𝒜.constrainedForget s hs) = some τ)
    (h₂ : ((𝒜.readOn ℬ s hs).constrainedForget (𝒜.constrainedStart s hs) hs' τ₂).bind
      (𝒜.constrainedForget s hs) = some τ) :
    τ₁ = τ₂ := by
  obtain ⟨a₁, ha₁, h₁'⟩ := Option.bind_eq_some_iff.1 h₁
  obtain ⟨a₂, ha₂, h₂'⟩ := Option.bind_eq_some_iff.1 h₂
  obtain rfl := 𝒜.constrainedForget_injective s hs h₁' h₂'
  exact (𝒜.readOn ℬ s hs).constrainedForget_injective _ hs' ha₁ ha₂

/-- **Forgetting the states twice is onto the derivations accepted by both automata**: such a
derivation makes both constraints formed (`not_isConstrainRefused_readOn_of_isAcceptedBy`) and is
the image of a derivation of the iterated constraint from its fresh start. -/
theorem exists_iterConstrainedForget_eq
    (τ : G.Derivation s) (hA : 𝒜.IsAcceptedBy τ) (hB : ℬ.IsAcceptedBy τ) :
    ∃ τ'' : ((𝒜.readOn ℬ s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)).constrainedGrammar
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA))
        (𝒜.not_isConstrainRefused_readOn_of_isAcceptedBy ℬ s hA hB)).Derivation
        ((𝒜.readOn ℬ s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)).constrainedStart
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA))
          (𝒜.not_isConstrainRefused_readOn_of_isAcceptedBy ℬ s hA hB)),
      ((𝒜.readOn ℬ s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)).constrainedForget
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA))
          (𝒜.not_isConstrainRefused_readOn_of_isAcceptedBy ℬ s hA hB) τ'').bind
        (𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_isAcceptedBy hA)) = some τ := by
  obtain ⟨τ', hτ'⟩ := 𝒜.exists_constrainedForget_eq s τ hA
  obtain ⟨τ'', h''⟩ := (𝒜.readOn ℬ s _).exists_constrainedForget_eq _ τ'
    ((𝒜.isAcceptedBy_readOn_iff ℬ s _ hτ').2 hB)
  exact ⟨τ'', by rw [h'']; exact hτ'⟩

/-- **Forgetting the states twice removes the two fresh roots**: a derivation of the iterated
constraint has two more nodes than its image. Here neither the constraint by `𝒜` nor the iterated
constraint is refused. -/
theorem nodeCount_iterConstrainedForget
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    {τ'' : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Derivation
      ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs')} {τ : G.Derivation s}
    (h : ((𝒜.readOn ℬ s hs).constrainedForget (𝒜.constrainedStart s hs) hs' τ'').bind
      (𝒜.constrainedForget s hs) = some τ) :
    DerivationLaw.nodeCount τ'' = DerivationLaw.nodeCount τ + 2 := by
  obtain ⟨τ', h', hτ⟩ := Option.bind_eq_some_iff.1 h
  rw [(𝒜.readOn ℬ s hs).nodeCount_constrainedForget _ hs' h',
    𝒜.nodeCount_constrainedForget s hs hτ]

/-- **Forgetting the states twice takes the two fresh-root charges off the accumulated charge**: for
a constraint by `𝒜` and an iterated constraint that are not refused, the inherited charge of a
derivation of the iterated constraint is the charge of its image plus the two fresh-root charges,
read at the states its image evaluates to. The start-row functions `γ₀`, `γ₀'` are defined on every
state; their values off the accepting states are read by no kept production. -/
theorem exists_evalState_derivCharge_iterConstrainedForget
    (γ : G.ProdFun)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    {τ'' : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Derivation
        ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs')}
    {τ : G.Derivation s}
    (h : ((𝒜.readOn ℬ s hs).constrainedForget (𝒜.constrainedStart s hs) hs' τ'').bind
        (𝒜.constrainedForget s hs) = some τ)
    (γ₀ : Q₁ → ℝ) (γ₀' : Q₂ → ℝ) :
    ∃ (q : {q : Q₁ // q ∈ 𝒜.accepting}) (q' : {q' : Q₂ // q' ∈ (𝒜.readOn ℬ s hs).accepting}),
      𝒜.evalState τ = some q.1 ∧ ℬ.evalState τ = some q'.1 ∧
      BlockLift.derivCharge ((𝒜.readOn ℬ s hs).constrainedCharge (𝒜.constrainedStart s hs) hs'
          (𝒜.constrainedCharge s hs γ γ₀) γ₀') τ'' =
        γ₀' q'.1 + γ₀ q.1 + BlockLift.derivCharge γ τ := by
  obtain ⟨τ', h', hτ⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, hq, hcq⟩ := 𝒜.exists_evalState_derivCharge_constrainedForget s hs γ hτ γ₀
  obtain ⟨q', ⟨σ, hσT, hσ⟩, hch⟩ := (𝒜.readOn ℬ s hs).derivCharge_constrainedForget _ hs'
    (𝒜.constrainedCharge s hs γ γ₀) γ₀' h'
  obtain ⟨τ₀, h₀, q₀, -, -⟩ :=
    (𝒜.readOn ℬ s hs).constrainedForget_isSome _ hs' τ''
  rw [h'] at h₀
  cases h₀
  have he : (𝒜.readOn ℬ s hs).evalState τ' = some q'.1 :=
    hσ ▸ (𝒜.readOn ℬ s hs).evalState_forget_replicate _ σ hσT
  refine ⟨q, q', hq, (𝒜.evalState_readOn ℬ s hs hτ).symm.trans he, ?_⟩
  change BlockLift.derivCharge ((𝒜.readOn ℬ s hs).constrainedProdFun _ hs'
    (𝒜.constrainedCharge s hs γ γ₀) γ₀') τ'' = _
  rw [hch, hcq, add_assoc]

/-- **The product constraint's forgetting is defined everywhere, with values accepted by both
automata**: for a product constraint that is not refused, every derivation of `G_{𝒜×ℬ}` from its
fresh start is forgotten to a derivation of `G` from `s` accepted by `𝒜` and by `ℬ`. -/
theorem prodConstrainedForget_isSome
    (hrefuse : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (τ' : ((𝒜.prod ℬ).constrainedGrammar s hrefuse).Derivation
        ((𝒜.prod ℬ).constrainedStart s hrefuse)) :
    ∃ τ, (𝒜.prod ℬ).constrainedForget s hrefuse τ' = some τ ∧
      𝒜.IsAcceptedBy τ ∧ ℬ.IsAcceptedBy τ :=
  ((𝒜.prod ℬ).constrainedForget_isSome s hrefuse τ').imp fun _ h =>
    ⟨h.1, (𝒜.isAcceptedBy_prod_iff ℬ _).1 h.2⟩

/-- **The product constraint's forgetting is onto the derivations accepted by both automata**:
such a derivation makes the product constraint formed and is the image of
a derivation of it from its fresh start. -/
theorem exists_prodConstrainedForget_eq
    (τ : G.Derivation s) (hA : 𝒜.IsAcceptedBy τ) (hB : ℬ.IsAcceptedBy τ) :
    ∃ τ' : ((𝒜.prod ℬ).constrainedGrammar s ((𝒜.prod ℬ).not_isConstrainRefused_of_isAcceptedBy
        ((𝒜.isAcceptedBy_prod_iff ℬ τ).2 ⟨hA, hB⟩))).Derivation
        ((𝒜.prod ℬ).constrainedStart s ((𝒜.prod ℬ).not_isConstrainRefused_of_isAcceptedBy
          ((𝒜.isAcceptedBy_prod_iff ℬ τ).2 ⟨hA, hB⟩))),
      (𝒜.prod ℬ).constrainedForget s ((𝒜.prod ℬ).not_isConstrainRefused_of_isAcceptedBy
        ((𝒜.isAcceptedBy_prod_iff ℬ τ).2 ⟨hA, hB⟩)) τ' = some τ :=
  (𝒜.prod ℬ).exists_constrainedForget_eq s τ ((𝒜.isAcceptedBy_prod_iff ℬ τ).2 ⟨hA, hB⟩)

end TreeAutomaton

end Skeleton

end PricedGrammars
