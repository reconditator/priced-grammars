/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.ComponentSystems
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.Classical.Order.SetoidCard
import PricedGrammars.Diversity.DiversityMaskedBase
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.StructureChange.BisimulationMergeComponents
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# Copies in distinct components move the pricing of a contract family

The **component-spread family** charges a production `p` of a rule `R` with `γ(p) = 1/(1 + k(p))`,
`k(p)` the number of distinct components of the dependency graph, other than the component of `R`,
that hold a child of `p`. It satisfies the contract of a cost family on every type of rules
(skeleton ticket, locality, naming invariance, merge invariance) and is component-supplied. On
the skeleton `s → ⟨A⟩⟨A⟩ | b`, `A → a | a'`, the split of `A` by reference is cut-preserving and
puts its two copies, both reached from the start, in distinct components; the charge of
`s → ⟨A⟩⟨A⟩` moves from `1/2` to `1/3`, and the base row of `s` moves from `(2/3, 1/3)` to
`(3/4, 1/4)`. The same pair of productions, with the same surcharge and the same reference count but
two charges, shows that the family is no function of the surcharge and the reference count. The
witness guards the hypothesis of `Skeleton.duplicate_familyBase_of_oneComponent` that the reached
copies share one component: without it, a family satisfying the contract does not carry its base
through the duplication.

## Main definitions

* `ComponentSpreadWitness.charge` — the component-spread charge `1/(1 + k(p))` on any skeleton.
* `ComponentSpreadWitness.family` — the component-spread family on every type of rules.
* `ComponentSpreadWitness.componentSupply` — its component supply: equal shares and the supplier
  that
  returns the charge whatever the state.
* `ComponentSpreadWitness.grammar`, `ComponentSpreadWitness.refFeat`,
  `ComponentSpreadWitness.selfFeat` —
  the witness skeleton `s → ⟨A⟩⟨A⟩ | b`, `A → a | a'` and its split by reference.

## Main results

* `ComponentSpreadWitness.satisfiesContract`,
  `ComponentSpreadWitness.family_nonempty_componentSupply` — the component-spread family satisfies
  the contract and has a component supply on every type of rules; merge invariance
  (`ComponentSpreadWitness.isMergeInvariant`) is read along merges fusing no components,
  locality (`ComponentSpreadWitness.isLocal`) along agreements of the reachable sub-skeletons,
  both on productive skeletons as the contract states them.
* `ComponentSpreadWitness.grammar_isSplit_selfFeat`,
  `ComponentSpreadWitness.grammar_isAdmissibleGrammar`,
  `ComponentSpreadWitness.duplicationMerge_isCutPreserving`,
  `ComponentSpreadWitness.inr_mem_reachSet`,
  `ComponentSpreadWitness.inr_one_not_mem_component_inr_zero` — the split by reference is a split,
  the witness skeleton is admissible from `s` at the component-spread charge, forgetting the copies
  is cut-preserving, and the two copies are reached from the start and lie in distinct components.
* `ComponentSpreadWitness.grammar_charge_zero_zero`, `ComponentSpreadWitness.prec_charge_start_zero`
  and their companions, `ComponentSpreadWitness.grammar_solvedCharge_zero`,
  `ComponentSpreadWitness.grammar_baseRows_zero_zero`,
  `ComponentSpreadWitness.grammar_baseRows_zero_one`,
  `ComponentSpreadWitness.prec_solvedCharge_start`,
  `ComponentSpreadWitness.prec_baseRows_start_zero`,
  `ComponentSpreadWitness.prec_baseRows_start_one` and the rows of the other rules — the
  component-spread charges, base solved charges and base rows of the witness and of its split
  preconditioned at the start, in closed form;
  `ComponentSpreadWitness.prec_baseRows_start_one_ne` — the base row of `s` at `s → b` moves from
  `1/3` to `1/4`.
* `ComponentSpreadWitness.not_exists_dataCharge` — two productions with surcharge `0` and two
  references each (`ComponentSpreadWitness.grammar_sum_mult_zero_zero`,
  `ComponentSpreadWitness.prec_sum_mult_start_zero`) are charged `1/2` and `1/3`, so no function
  of (surcharge, reference count) gives the component-spread charge on every skeleton of rules in
  `Type`.

## Modeling decisions

* **Components and children.** Components are `Condensation.component`; a child of `p` is a rule `S`
  with `mult R p S ≠ 0`. The charge counts the components, not the children: two children in one
  component count once.
* **The component supply ignores the state**: its supplier returns the component-spread
  charge, so it reads below trivially, and the assembled supplied charge is the charge itself.
* **The split** is the duplication `Skeleton.duplicate` of `A` into two copies, reference `0` to
  `A` going to copy `0` and every other reference to `A` to copy `1`; `A` occurs in none of its own
  productions, so its self-assignment is never read and is the identity on copies. The changed
  skeleton is read preconditioned at its start, as admissibility is read.
* **The base** is `PricingReadout.familyReadout` and `PricingReadout.familyBaseRows`: the cut
  pricing at the family's charge and equal shares. All three skeletons involved are acyclic, so the
  cut skeleton references nothing and the base is in closed form
  (`PricingReadout.familyReadout_solvedCharge_of_forall_isAcyclicComponent` and
  `PricingReadout.familyBaseRows_of_forall_isAcyclicComponent`, in `FamilyBaseReadout`); that
  forgetting the
  copies is cut-preserving is read from
  `GrammarCoarsening.Coarsening.isCutPreserving_of_forall_isAcyclicComponent`
  (in `BisimulationMergeComponents`).
* **Pricing coordinates only.** The rows compared are pricing outputs at the family's charge;
  nothing edits a row.

## Scope

One family and one skeleton serve as the witness. They show that a family satisfying the contract
and component-supplied can move the base pricing when a cut-preserving split puts reached copies in
distinct components; nothing is claimed about which other families or splits move it. The closed
forms of the base used here hold only for skeletons all of whose components are acyclic.
`ComponentSpreadWitness.not_exists_dataCharge` excludes a function of (surcharge, reference count)
over skeletons with rules in `Type`; other universes are not addressed.

## Tags

cost family, contract, merge invariance, locality, component supply, duplication, split,
cut-preserving, witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ComponentSpreadWitness

open Skeleton Condensation

/-- **The component-spread charge** on a skeleton: a production `p` of a rule `R` gets
`1/(1 + k(p))`, `k(p)` the number of distinct components other than the component of `R` that hold a
child of `p` (components are `Condensation.component`, children the rules with `mult ≠ 0`). -/
noncomputable def charge {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) : G.ProdFun := fun R p =>
  1 / (1 + (((Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ Condensation.component G R).image
    (Condensation.component G)).card : ℝ))

universe u

/-- **The component-spread family** on every type of rules: its charge is
`ComponentSpreadWitness.charge`. -/
noncomputable def family : UniformCostFamily.{u} where
  family _ _ _ :=
    { charge := fun G => charge G }

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The component-spread charge is positive on every production. -/
theorem charge_pos (G : Skeleton V) : G.IsPositiveCharge (charge G) :=
  fun _ _ => by unfold charge; positivity

/-- The component-spread charge is read off the number of components, other than the rule's own,
that hold a child: two productions whose counts agree carry one charge. -/
theorem charge_eq_of_card_eq {V' : Type*} [Fintype V'] [DecidableEq V'] (G : Skeleton V)
    (G' : Skeleton V') {R : V} (p : G.Production R) {R' : V'} (p' : G'.Production R')
    (h : ((Finset.univ.filter fun S => G'.mult R' p' S ≠ 0 ∧ S ∉ component G' R').image
        (component G')).card =
      ((Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ component G R).image (component G)).card)
          :
    charge G' R' p' = charge G R p := by
  unfold charge
  rw [h]

/-- **The component-spread family is local**: the components holding the children of a production of
`R` are read on the sub-skeleton reachable from `R`, which an agreement matches component by
component. -/
theorem isLocal : family.{u}.IsLocal := by
  classical
  intro V _ _ V' _ _ G G' _ _ R R' a p
  change charge G' R' (a.rootEquiv p) = charge G R p
  rw [a.apply_rootEquiv (charge G')]
  apply charge_eq_of_card_eq
  set r := G.reachRoot R
  let As : Finset {S // G.Reach R S} :=
    Finset.univ.filter fun S => G.mult R p S.1 ≠ 0 ∧ S.1 ∉ component G R
  have hA : (Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ component G R) =
      As.image Subtype.val := by
    ext S
    constructor
    · intro h
      have hS : G.Reach R S :=
        CountFlow.UsedReaches.step CountFlow.UsedReaches.refl p trivial (Finset.mem_filter.1 h).2.1
      exact Finset.mem_image.2 ⟨⟨S, hS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 h).2⟩, rfl⟩
    · intro h
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hS).2⟩
  have hB : (Finset.univ.filter fun S' =>
      G'.mult (a.ruleEquiv r).1 (a.productionEquiv r p) S' ≠ 0 ∧ S' ∉ component G' (a.ruleEquiv
          r).1) =
      As.image fun S => (a.ruleEquiv S).1 := by
    ext S'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, As]
    constructor
    · rintro ⟨hm, hc⟩
      have hS' : G'.Reach R' S' :=
        CountFlow.UsedReaches.step (a.ruleEquiv r).2 (a.productionEquiv r p) (by trivial) hm
      refine ⟨a.ruleEquiv.symm ⟨S', hS'⟩, ⟨?_, ?_⟩, by simp⟩
      · have := a.mult_eq r p (a.ruleEquiv.symm ⟨S', hS'⟩)
        rw [Equiv.apply_symm_apply] at this
        rwa [← this]
      · rw [a.mem_component_iff_of_reach r, Equiv.apply_symm_apply]
        exact hc
    · rintro ⟨S, ⟨hm, hc⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [a.mult_eq r p S]
        exact hm
      · rw [← a.mem_component_iff_of_reach r]
        exact hc
  rw [hA, hB, Finset.image_image, Finset.image_image]
  refine Finset.card_image_eq_card_image_of_iff As _ _ fun x _ y _ => ?_
  simp only [Function.comp_apply]
  rw [component_eq_component_iff, component_eq_component_iff]
  exact (a.mem_component_iff_of_reach x y).symm

/-- **The component-spread family is merge invariant**: a merge fusing no components sends the
children of a production lying outside its component onto those of the image production, and matches
their components one for one. -/
theorem isMergeInvariant : family.{u}.IsMergeInvariant := by
  intro V _ _ V' _ _ G G' s s' _ _ μ hμ R p
  change charge G' (μ.vmap R) (μ.emap R p) = charge G R p
  apply charge_eq_of_card_eq
  have hB : (Finset.univ.filter fun S' =>
      G'.mult (μ.vmap R) (μ.emap R p) S' ≠ 0 ∧ S' ∉ component G' (μ.vmap R)) =
      (Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ component G R).image μ.vmap := by
    ext S'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨S, rfl, hS⟩ := μ.toCoarsening.exists_mult_ne_zero_of_mult_ne_zero p hm
      exact ⟨S, ⟨hS, fun h => hc ((hμ R S).1 h)⟩, rfl⟩
    · rintro ⟨S, ⟨hm, hc⟩, rfl⟩
      exact ⟨μ.toCoarsening.mult_vmap_ne_zero p hm, fun h => hc ((hμ R S).2 h)⟩
  rw [hB, Finset.image_image]
  refine Finset.card_image_eq_card_image_of_iff _ _ _ fun x _ y _ => ?_
  simp only [Function.comp_apply]
  rw [component_eq_component_iff, component_eq_component_iff]
  exact (hμ x y).symm

/-- **The component-spread family has the skeleton ticket on every type of rules**: its charge is
positive on every production. -/
theorem hasSkeletonTickets : family.{u}.HasSkeletonTickets :=
  fun _ _ _ G s _ _ => (charge_pos G).isActiveCharge s

/-- **The component-spread family satisfies the contract of a cost family**: ticket, locality,
naming invariance and merge invariance. -/
theorem satisfiesContract : family.{u}.SatisfiesContract :=
  ⟨hasSkeletonTickets, isLocal, isLocal.isNamingInvariant, isMergeInvariant⟩

/-- **The component supply of the component-spread family** on rules of one type: frozen equal
shares, and the supplier that returns the component-spread charge whatever the state it
is given. -/
noncomputable def componentSupply (W : Type u) [Fintype W] [DecidableEq W] :
    (family.{u}.family W).ComponentSupply where
  shares G := G.equalShares
  shares_isShareVector _ := isShareVector_equalShares
  supply G _ := charge G
  readsBelow _ _ _ _ _ _ := rfl
  charge_eq G := (G.suppliedCharge_eq (fun _ => charge G) G.equalShares).symm

/-- **The component-spread family is component-supplied** on every type of rules. -/
theorem family_nonempty_componentSupply (W : Type u) [Fintype W] [DecidableEq W] :
    Nonempty (family.{u}.family W).ComponentSupply :=
  ⟨componentSupply W⟩

/-! ### Acyclic skeletons -/

/-- On a skeleton all of whose components are acyclic, the component-spread charge of a production
is `1/(1 + k)`, `k` the number of distinct rules it references. -/
theorem charge_of_forall_isAcyclicComponent (G : Skeleton V)
    (hac : ∀ S, IsAcyclicComponent G S) (R : V) (p : G.Production R) :
    charge G R p = 1 / (1 + ((Finset.univ.filter fun S => G.mult R p S ≠ 0).card : ℝ)) := by
  unfold charge
  have hset : (Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ component G R) =
      Finset.univ.filter fun S => G.mult R p S ≠ 0 := by
    refine Finset.filter_congr fun S _ => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [(hac R).1, Finset.mem_singleton]
    rintro rfl
    exact (hac S).2 ⟨p, h⟩
  rw [hset, Finset.card_image_of_injOn]
  intro x _ y _ hxy
  have h : component G x = component G y := hxy
  rw [(hac x).1, (hac y).1] at h
  exact Finset.singleton_injective h

/-- A production that references no rule carries component-spread charge `1`. -/
theorem charge_of_forall_mult_eq_zero (G : Skeleton V) {R : V} (p : G.Production R)
    (h : ∀ S, G.mult R p S = 0) : charge G R p = 1 := by
  unfold charge
  have hset : (Finset.univ.filter fun S => G.mult R p S ≠ 0 ∧ S ∉ component G R) = ∅ :=
    Finset.filter_false_of_mem fun S _ hS => hS.1 (h S)
  rw [hset]
  simp

/-! ### The witness: two copies of an acyclic rule in distinct components -/

/-- **The witness skeleton** `s → ⟨A⟩⟨A⟩ | b`, `A → a | a'`: rule `0` is `s`, rule `1` is `A`;
production `0` of `s` holds two references to `A`, every other production is terminal; zero
surcharge. -/
def grammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ p = 0 ∧ S = 1 then 2 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The split by reference**: reference `0` to `A` in a production goes to the copy `A_0`, every
other reference to `A` to the copy `A_1`. -/
def refFeat (R : Fin 2) (p : grammar.Production R)
    (x : Σ S : Fin 2, Fin (grammar.mult R p S)) : Fin 2 :=
  if x.2.val = 0 then 0 else 1

/-- **The self-assignment** of the split: `A` occurs in none of its own productions, so it is
never read; it is the identity on copies. -/
def selfFeat (p : grammar.Production 1)
    (_x : Σ S : Fin 2, Fin (grammar.mult 1 p S)) (j : Fin 2) : Fin 2 := j

/-- The multiplicities of the witness skeleton. -/
theorem grammar_mult (R p S : Fin 2) :
    grammar.mult R p S = if R = 0 ∧ p = 0 ∧ S = 1 then 2 else 0 := rfl

/-- The duplicated witness: `s → ⟨A_0⟩⟨A_1⟩ | b`, `A_0 → a | a'`, `A_1 → a | a'`. -/
noncomputable abbrev dup : Skeleton (SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)) :=
  grammar.duplicate 1 (Fin 2) refFeat selfFeat

/-- The start of the duplicated witness. -/
abbrev dupS : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2) :=
  dupStart 1 (Fin 2) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)

/-- The preconditioned duplicated witness, on the rules reached from its start. -/
noncomputable abbrev prec : Skeleton {R // R ∈ dup.reachSet dupS} := dup.precondition dupS

/-- The start of the preconditioned duplicated witness. -/
noncomputable abbrev precS : {R // R ∈ dup.reachSet dupS} := dup.reachStart dupS

/-- A multiplicity of the witness skeleton off the reference of `s`'s production `0` to `A`
vanishes. -/
theorem grammar_mult_eq_zero {R p S : Fin 2} (h : ¬ (R = 0 ∧ p = 0 ∧ S = 1)) :
    grammar.mult R p S = 0 :=
  if_neg h

/-- A reference of the witness skeleton is the reference of production `0` of `s` to `A`. -/
theorem grammar_eq_of_mult_ne_zero {R p S : Fin 2} (h : grammar.mult R p S ≠ 0) :
    R = 0 ∧ p = 0 ∧ S = 1 := by
  rw [grammar_mult] at h
  by_contra hc
  exact h (if_neg hc)

/-- No rule of the witness skeleton reaches itself. -/
theorem grammar_not_reach (R : Fin 2) : ¬ Condensation.ReachByStep grammar R R := by
  have key : ∀ {R S : Fin 2}, Condensation.ReachByStep grammar R S → R = 0 ∧ S = 1 := by
    intro R S h
    induction h with
    | single h =>
      obtain ⟨p, hp⟩ := h
      exact ⟨(grammar_eq_of_mult_ne_zero hp).1, (grammar_eq_of_mult_ne_zero hp).2.2⟩
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := h
      exact absurd ((grammar_eq_of_mult_ne_zero hp).1) (by rw [ih.2]; decide)
  intro h
  exact absurd ((key h).1.symm.trans (key h).2) (by decide)

/-- Every component of the witness skeleton is acyclic. -/
theorem grammar_isAcyclicComponent (R : Fin 2) : IsAcyclicComponent grammar R :=
  (isAcyclicComponent_iff_not_reach_self grammar R).2 (grammar_not_reach R)

/-- **The witness skeleton is admissible** at the component-spread charge, from its start `s`. -/
theorem grammar_isAdmissibleGrammar : grammar.IsAdmissibleGrammar 0 (charge grammar) where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 2) trivial
        (by decide)
  productive _ := .step (1 : Fin 2) fun S h => absurd (by rw [grammar_mult]; simp) h
  activeCharge := (charge_pos grammar).isActiveCharge 0

/-- A multiplicity of the duplicated witness vanishes when the multiplicity between the forgotten
rules in the witness skeleton does. -/
theorem dup_mult_eq_zero {R : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)} (p : dup.Production R)
    (S : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2))
    (h : grammar.mult (forgetCopies 1 (Fin 2) R) p (forgetCopies 1 (Fin 2) S) = 0) :
    dup.mult R p S = 0 := by
  by_contra hne
  exact (grammar.duplicationCoarsening 1 (Fin 2) refFeat selfFeat).mult_vmap_ne_zero p hne h

/-- Production `0` of the start of the duplicated witness holds one reference to each copy. -/
theorem dup_mult_start_inr (j : Fin 2) : dup.mult dupS (0 : Fin 2) (Sum.inr j) = 1 := by
  fin_cases j <;> decide

/-- Every component of the duplicated witness is acyclic. -/
theorem dup_isAcyclicComponent (R : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)) :
    IsAcyclicComponent dup R :=
  (isAcyclicComponent_iff_not_reach_self dup R).2 fun h => grammar_not_reach (forgetCopies 1 (Fin 2)
      R)
    ((grammar.duplicationCoarsening 1 (Fin 2) refFeat selfFeat).reach_vmap h)

/-- Both copies are reached from the start of the duplicated witness. -/
theorem inr_mem_reachSet (j : Fin 2) : (Sum.inr j : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)) ∈
    dup.reachSet dupS :=
  dup.mem_reachSet.2 (CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (0 : Fin 2) trivial
    (by rw [dup_mult_start_inr]; exact one_ne_zero))

/-- Every component of the preconditioned duplicated witness is acyclic. -/
theorem prec_isAcyclicComponent (R : {R // R ∈ dup.reachSet dupS}) : IsAcyclicComponent prec R :=
  (isAcyclicComponent_iff_not_reach_self prec R).2 fun h =>
    (isAcyclicComponent_iff_not_reach_self dup R.1).1 (dup_isAcyclicComponent R.1)
      (chargedReach_of_reach_precondition dup dupS h)

/-- A rule of the preconditioned duplicated witness other than its start is a copy. -/
theorem exists_inr_of_ne (R : {R // R ∈ dup.reachSet dupS}) (h : R ≠ precS) :
    ∃ j : Fin 2, R.1 = Sum.inr j := by
  obtain ⟨R, hR⟩ := R
  rcases R with ⟨v, hv⟩ | j
  · refine absurd (Subtype.ext ?_) h
    change (Sum.inl ⟨v, hv⟩ : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)) = dupS
    fin_cases v
    · rfl
    · exact absurd rfl hv
  · exact ⟨j, rfl⟩

/-- The rules referenced by production `0` of the start of the preconditioned duplicated
witness are the two copies. -/
theorem prec_filter_start :
    (Finset.univ.filter fun S => prec.mult precS (0 : Fin 2) S ≠ 0) =
      ({⟨Sum.inr 0, inr_mem_reachSet 0⟩, ⟨Sum.inr 1, inr_mem_reachSet 1⟩} :
        Finset {R // R ∈ dup.reachSet dupS}) := by
  ext ⟨S, hS⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Subtype.mk.injEq]
  rcases S with ⟨v, hv⟩ | j
  · have h0 : prec.mult precS (0 : Fin 2) ⟨Sum.inl ⟨v, hv⟩, hS⟩ = 0 :=
      dup_mult_eq_zero (R := dupS) (0 : Fin 2) (Sum.inl ⟨v, hv⟩)
        (if_neg fun h => hv (by simpa using h.2.2))
    simp [h0]
  · have h1 : prec.mult precS (0 : Fin 2) ⟨Sum.inr j, hS⟩ = 1 := dup_mult_start_inr j
    rw [h1]
    fin_cases j <;> simp

/-! ### The charges, the base solved charges and the base rows of the witness -/

/-- The component-spread charge of `s → ⟨A⟩⟨A⟩`: one component other than `s`'s holds a child. -/
theorem grammar_charge_zero_zero : charge grammar 0 (0 : Fin 2) = 1 / 2 := by
  refine (charge_of_forall_isAcyclicComponent grammar grammar_isAcyclicComponent 0 (0 : Fin
      2)).trans ?_
  have h : (Finset.univ.filter fun S => grammar.mult 0 (0 : Fin 2) S ≠ 0).card = 1 := by decide
  rw [h]
  norm_num

/-- The component-spread charge of `s → b` is `1`. -/
theorem grammar_charge_zero_one : charge grammar 0 (1 : Fin 2) = 1 :=
  charge_of_forall_mult_eq_zero grammar (R := 0) (1 : Fin 2) fun _ =>
    grammar_mult_eq_zero fun h => absurd h.2.1 (by decide)

/-- The component-spread charge of every production of `A` on the witness skeleton is `1`. -/
theorem grammar_charge_one (p : grammar.Production 1) : charge grammar 1 p = 1 :=
  charge_of_forall_mult_eq_zero grammar p fun _ =>
    grammar_mult_eq_zero fun h => absurd h.1 (by decide)

/-- The component-spread charge of `s → ⟨A_0⟩⟨A_1⟩` on the preconditioned duplicated witness: two
components other than the start's hold a child. -/
theorem prec_charge_start_zero : charge prec precS (0 : Fin 2) = 1 / 3 := by
  refine (charge_of_forall_isAcyclicComponent prec prec_isAcyclicComponent precS (0 : Fin 2)).trans
      ?_
  rw [prec_filter_start, Finset.card_pair (by simp)]
  norm_num

/-- The component-spread charge of `s → b` on the preconditioned duplicated witness is `1`. -/
theorem prec_charge_start_one : charge prec precS (1 : Fin 2) = 1 :=
  charge_of_forall_mult_eq_zero prec (R := precS) (1 : Fin 2) fun S =>
    dup_mult_eq_zero (R := dupS) (1 : Fin 2) S.1
      (grammar_mult_eq_zero fun h => absurd h.2.1 (by decide))

/-- Every production of a copy carries component-spread charge `1` on the preconditioned duplicated
witness. -/
theorem prec_charge_of_ne (R : {R // R ∈ dup.reachSet dupS}) (h : R ≠ precS) (p : prec.Production R)
    :
    charge prec R p = 1 := by
  obtain ⟨j, hj⟩ := exists_inr_of_ne R h
  obtain ⟨R, hR⟩ := R
  subst hj
  refine charge_of_forall_mult_eq_zero prec p fun S => dup_mult_eq_zero (R := Sum.inr j) p S.1 ?_
  by_contra hm
  exact absurd (grammar_eq_of_mult_ne_zero hm).1 (by simp)

/-- **The base readout of the witness skeleton at a rule**, read off the charges `a`, `b` of its
two productions: solved charge `2/(1/a + 1/b)` and row
`((1/a)/(1/a + 1/b), (1/b)/(1/a + 1/b))`. -/
theorem grammar_readout (L : Fin 2) (a b : ℝ) (ha : charge grammar L (0 : Fin 2) = a)
    (hb : charge grammar L (1 : Fin 2) = b) :
    (PricingReadout.familyReadout (family.{0}.family (Fin 2)) grammar).solvedCharge L =
      2 / (1 / a + 1 / b) ∧
    PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar L (0 : Fin 2) =
      1 / a / (1 / a + 1 / b) ∧
    PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar L (1 : Fin 2) =
      1 / b / (1 / a + 1 / b) := by
  subst ha hb
  refine ⟨(PricingReadout.familyReadout_solvedCharge_of_forall_isAcyclicComponent _
      grammar grammar_isAcyclicComponent
    (charge_pos grammar) L).trans ?_,
    (PricingReadout.familyBaseRows_of_forall_isAcyclicComponent _ grammar grammar_isAcyclicComponent
      (charge_pos grammar) L (0 : Fin 2)).trans ?_,
    (PricingReadout.familyBaseRows_of_forall_isAcyclicComponent _ grammar grammar_isAcyclicComponent
      (charge_pos grammar) L (1 : Fin 2)).trans ?_⟩
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ q : Fin 2, (1 : ℝ) / charge grammar L q = _
    rw [Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  all_goals
    change _ / ∑ q : Fin 2, (1 : ℝ) / charge grammar L q = _
    rw [Fin.sum_univ_two]
    rfl

/-- **The base readout of the preconditioned duplicated witness at a rule**, read off the
component-spread charges `a`, `b` of its two productions: solved charge `2/(1/a + 1/b)` and row
`((1/a)/(1/a + 1/b), (1/b)/(1/a + 1/b))`. -/
theorem prec_readout (L : {R // R ∈ dup.reachSet dupS}) (a b : ℝ)
    (ha : charge prec L (0 : Fin 2) = a) (hb : charge prec L (1 : Fin 2) = b) :
    (PricingReadout.familyReadout (family.{0}.family _) prec).solvedCharge L = 2 / (1 / a + 1 / b)
        ∧
    PricingReadout.familyBaseRows (family.{0}.family _) prec L (0 : Fin 2) =
      1 / a / (1 / a + 1 / b) ∧
    PricingReadout.familyBaseRows (family.{0}.family _) prec L (1 : Fin 2) =
      1 / b / (1 / a + 1 / b) := by
  subst ha hb
  refine ⟨(PricingReadout.familyReadout_solvedCharge_of_forall_isAcyclicComponent _ prec
      prec_isAcyclicComponent
    (charge_pos prec) L).trans ?_,
    (PricingReadout.familyBaseRows_of_forall_isAcyclicComponent _ prec prec_isAcyclicComponent
      (charge_pos prec) L (0 : Fin 2)).trans ?_,
    (PricingReadout.familyBaseRows_of_forall_isAcyclicComponent _ prec prec_isAcyclicComponent
      (charge_pos prec) L (1 : Fin 2)).trans ?_⟩
  · change ((Fintype.card (Fin 2) : ℕ) : ℝ) / ∑ q : Fin 2, (1 : ℝ) / charge prec L q = _
    rw [Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  all_goals
    change _ / ∑ q : Fin 2, (1 : ℝ) / charge prec L q = _
    rw [Fin.sum_univ_two]
    rfl

/-! ### The witness, assembled -/

/-- **The split by reference of the witness skeleton is a split**: the self-assignment of `A` is
never read, since `A` occurs in none of its own productions. -/
theorem grammar_isSplit_selfFeat : grammar.IsSplit 1 selfFeat :=
  fun p x _ _ => absurd (lt_of_lt_of_eq x.2.isLt
    (grammar_mult_eq_zero (R := 1) (p := p) (S := x.1) fun h => absurd h.1 (by decide)))
    (Nat.not_lt_zero _)

/-- **Forgetting the copies is cut-preserving**: the merge of the split witness back onto
`s → ⟨A⟩⟨A⟩ | b` preserves the cut. -/
theorem duplicationMerge_isCutPreserving :
    (grammar.duplicationMerge 1 (Fin 2) refFeat selfFeat
      (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)).IsCutPreserving :=
  GrammarCoarsening.Coarsening.isCutPreserving_of_forall_isAcyclicComponent _
    grammar_isAcyclicComponent

/-- **The two copies lie in distinct components** of the duplicated witness. -/
theorem inr_one_not_mem_component_inr_zero :
    (Sum.inr 1 : SplitGrammar.SplitRule (Fin 2) 1 (Fin 2)) ∉ component dup (Sum.inr 0) := by
  rw [(dup_isAcyclicComponent _).1, Finset.mem_singleton]
  simp

/-- The base solved charge of `A` on the witness skeleton is `1`. -/
theorem grammar_solvedCharge_one :
    (PricingReadout.familyReadout (family.{0}.family (Fin 2)) grammar).solvedCharge 1 = 1 :=
  (grammar_readout 1 1 1 (grammar_charge_one (0 : Fin 2))
    (grammar_charge_one (1 : Fin 2))).1.trans (by norm_num)

/-- The base solved charge of `s` on the witness skeleton is `2/3`. -/
theorem grammar_solvedCharge_zero :
    (PricingReadout.familyReadout (family.{0}.family (Fin 2)) grammar).solvedCharge 0 = 2 / 3 :=
  (grammar_readout 0 (1 / 2) 1 grammar_charge_zero_zero
    grammar_charge_zero_one).1.trans (by norm_num)

/-- The base row of `s` on the witness skeleton gives `s → ⟨A⟩⟨A⟩` the probability `2/3`. -/
theorem grammar_baseRows_zero_zero :
    PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar 0 (0 : Fin 2) = 2 / 3 :=
  (grammar_readout 0 (1 / 2) 1 grammar_charge_zero_zero
    grammar_charge_zero_one).2.1.trans (by norm_num)

/-- The base row of `s` on the witness skeleton gives `s → b` the probability `1/3`. -/
theorem grammar_baseRows_zero_one :
    PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar 0 (1 : Fin 2) = 1 / 3 :=
  (grammar_readout 0 (1 / 2) 1 grammar_charge_zero_zero
    grammar_charge_zero_one).2.2.trans (by norm_num)

/-- The base row of `A` on the witness skeleton is `(1/2, 1/2)`. -/
theorem grammar_baseRows_one (p : grammar.Production 1) :
    PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar 1 p = 1 / 2 := by
  have g1 := grammar_readout 1 1 1 (grammar_charge_one (0 : Fin 2))
    (grammar_charge_one (1 : Fin 2))
  fin_cases p
  · exact g1.2.1.trans (by norm_num)
  · exact g1.2.2.trans (by norm_num)

/-- The base solved charge of the start on the preconditioned duplicated witness, at the
component-spread charge, is `1/2`. -/
theorem prec_solvedCharge_start :
    (PricingReadout.familyReadout (family.{0}.family _) prec).solvedCharge precS = 1 / 2 :=
  (prec_readout precS (1 / 3) 1 prec_charge_start_zero
    prec_charge_start_one).1.trans (by norm_num)

/-- Every copy has base solved charge `1` on the preconditioned duplicated witness, at the
component-spread charge. -/
theorem prec_solvedCharge_of_ne (R : {R // R ∈ dup.reachSet dupS}) (h : R ≠ precS) :
    (PricingReadout.familyReadout (family.{0}.family _) prec).solvedCharge R = 1 :=
  (prec_readout R 1 1 (prec_charge_of_ne R h (0 : Fin 2))
    (prec_charge_of_ne R h (1 : Fin 2))).1.trans (by norm_num)

/-- The base row of the start on the preconditioned duplicated witness gives `s → ⟨A_0⟩⟨A_1⟩` the
probability `3/4`. -/
theorem prec_baseRows_start_zero :
    PricingReadout.familyBaseRows (family.{0}.family _) prec precS (0 : Fin 2) = 3 / 4 :=
  (prec_readout precS (1 / 3) 1 prec_charge_start_zero
    prec_charge_start_one).2.1.trans (by norm_num)

/-- The base row of the start on the preconditioned duplicated witness gives `s → b` the probability
`1/4`. -/
theorem prec_baseRows_start_one :
    PricingReadout.familyBaseRows (family.{0}.family _) prec precS (1 : Fin 2) = 1 / 4 :=
  (prec_readout precS (1 / 3) 1 prec_charge_start_zero
    prec_charge_start_one).2.2.trans (by norm_num)

/-- The base row of every copy on the preconditioned duplicated witness, at the component-spread
charge, is `(1/2, 1/2)`. -/
theorem prec_baseRows_of_ne (R : {R // R ∈ dup.reachSet dupS}) (p : prec.Production R)
    (h : R ≠ precS) :
    PricingReadout.familyBaseRows (family.{0}.family _) prec R p = 1 / 2 := by
  have pR := prec_readout R 1 1 (prec_charge_of_ne R h (0 : Fin 2))
    (prec_charge_of_ne R h (1 : Fin 2))
  fin_cases p
  · exact pR.2.1.trans (by norm_num)
  · exact pR.2.2.trans (by norm_num)

/-- **The pricing moves**: the base row of `s` at `s → b` is `1/4` after the split and `1/3` before
it (`ComponentSpreadWitness.prec_baseRows_start_one`,
`ComponentSpreadWitness.grammar_baseRows_zero_one`). -/
theorem prec_baseRows_start_one_ne :
    PricingReadout.familyBaseRows (family.{0}.family _) prec precS (1 : Fin 2) ≠
      PricingReadout.familyBaseRows (family.{0}.family (Fin 2)) grammar 0 (1 : Fin 2) := by
  rw [prec_baseRows_start_one, grammar_baseRows_zero_one]
  norm_num

/-- The production `s → ⟨A⟩⟨A⟩` of the witness skeleton carries surcharge `0`. -/
theorem grammar_cost_zero_zero : grammar.cost 0 (0 : Fin 2) = 0 := rfl

/-- The production `s → ⟨A_0⟩⟨A_1⟩` of the preconditioned duplicated witness carries surcharge `0`.
-/
theorem prec_cost_start_zero : prec.cost precS (0 : Fin 2) = 0 := rfl

/-- The production `s → ⟨A⟩⟨A⟩` of the witness skeleton has two references. -/
theorem grammar_sum_mult_zero_zero : ∑ S, grammar.mult 0 (0 : Fin 2) S = 2 := by decide

/-- The production `s → ⟨A_0⟩⟨A_1⟩` of the preconditioned duplicated witness has two references. -/
theorem prec_sum_mult_start_zero : ∑ S, prec.mult precS (0 : Fin 2) S = 2 := by
  rw [← Finset.sum_filter_ne_zero, prec_filter_start, Finset.sum_pair (by simp)]
  change dup.mult dupS (0 : Fin 2) (Sum.inr 0) + dup.mult dupS (0 : Fin 2) (Sum.inr 1) = 2
  rw [dup_mult_start_inr, dup_mult_start_inr]

/-- **The component-spread family is no data-charge family**: no function of the surcharge and the
reference count gives the component-spread charge on every skeleton with rules in `Type`, since `s →
⟨A⟩⟨A⟩` on the witness and `s → ⟨A_0⟩⟨A_1⟩` on the preconditioned duplicated witness have surcharge
`0` and two references each, yet are charged `1/2` and `1/3`. -/
theorem not_exists_dataCharge :
    ¬ ∃ φ : ℝ → ℕ → ℝ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : Skeleton W) (R : W)
        (p : H.Production R),
      (family.{0}.family W).charge H R p = φ (H.cost R p) (∑ S, H.mult R p S) := by
  rintro ⟨φ, hφ⟩
  have e1 : (1 : ℝ) / 2 = φ 0 2 :=
    grammar_charge_zero_zero.symm.trans ((hφ (Fin 2) grammar 0 (0 : Fin 2)).trans
      (congrArg₂ φ rfl grammar_sum_mult_zero_zero))
  have e2 : (1 : ℝ) / 3 = φ 0 2 :=
    prec_charge_start_zero.symm.trans ((hφ _ prec precS (0 : Fin 2)).trans
      (congrArg₂ φ rfl prec_sum_mult_start_zero))
  norm_num at e1 e2
  linarith

end ComponentSpreadWitness

end PricedGrammars
