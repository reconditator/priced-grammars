/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Skeleton.NodeSubtree
import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata

/-!
# Sibling mutual information: two sub-derivations hanging from one selected node

A law `μ` on the derivations from a start `s`, a production `p` of a rule `R`, two references
`i ≠ j` of `p` (a reference is a child rule `S` with an index below `c_p(S)`) and two real functions
`f`, `g` of derivations: the *sibling mutual information* is the mutual information between `f` of
the sub-derivation at reference `i` and `g` of the sub-derivation at reference `j` of a selected
node applying `p`, under `μ` conditioned on the event that the selected node exists and applies `p`.
The node is chosen by a *selection* that reads only the part of the derivation outside the subtree
of the node it selects: replacing what hangs below the selected node (keeping its production) never
changes the selection. The first node applying `p` in depth-first pre-order is one; so is the root.

## Main definitions

The addresses `Skeleton.Derivation.subAt` and `Skeleton.Derivation.replaceAt` are in
`PricedGrammars.Skeleton.NodeSubtree`.

* `Skeleton.Derivation.preorderFirst` — the address of the first node applying a production
  `p` in depth-first pre-order.
* `Skeleton.NodeSelection` — a selection of at most one node per derivation from `s`, with
  the property that it reads only the outside of the selected subtree.
* `Skeleton.preorderSelection`, `Skeleton.rootSelection` — the pre-order-first node
  applying `p`, and the root, as selections.
* `Skeleton.selectedApplies` — the event that the selected node exists and applies `p`.
* `Skeleton.selectedChild` — the sub-derivation at a reference of the selected node.
* `SiblingInformation.mutualInfo` — the mutual information of two real random variables:
  the Kullback–Leibler divergence of their joint law from the product of their laws.
* `Skeleton.siblingMutualInfo` — the sibling mutual information of a law on derivations.

## Main results

Structural equations of the addresses, and the readings that certify the objects:

* `Skeleton.Derivation.subAt_cons_ref` — a step into a reference of a node.
* `Skeleton.Derivation.replaceAt_self`, `Skeleton.Derivation.replaceAt_replaceAt` —
  the address calculus of replacement (with `Skeleton.Derivation.subAt_replaceAt`, proved in
  `PricedGrammars.Skeleton.NodeSubtree`).
* `Skeleton.Derivation.weight_replaceAt` — the weight factors through any sub-derivation,
  with a factor that reads only the outside of the address.
* `Skeleton.Derivation.preorderFirst_subAt` — the node the pre-order search returns applies
  `p`; `Skeleton.Derivation.isSome_preorderFirst_iff` — the search succeeds exactly when
  some node applies `p`, so `Skeleton.selectedApplies_preorderSelection` — the event of the
  pre-order selection is the event that the derivation applies `p` somewhere.
* `Skeleton.Derivation.preorderFirst_replaceAt` — **the pre-order search reads only the
  outside of the node it finds**: replacing the sub-derivation below the found node by one with the
  same root production leaves the search result unchanged.
* `Skeleton.selectedChild_eq_of_subAt` — on the event, the sub-derivation at reference `(S, k)` of
  the selected node is its `k`-th child of rule `S`.

Two facts on a mixture `a·ρ₁ + b·ρ₂` of two measures:

* `SiblingInformation.mutualInfo_mix_pos` — at `a, b ≠ 0`, `a + b = 1` and probability measures
  `ρ₁`, `ρ₂`: two real variables independent under each component, whose probabilities of the
  value `1` differ between the components, have positive mutual information under the mixture;
  behind it, `SiblingInformation.mix_mul_ne`: at positive `a`, `b` with `a + b = 1`, `x₁ ≠ x₂`
  and `y₁ ≠ y₂`, `a·x₁y₁ + b·x₂y₂ ≠ (a·x₁ + b·x₂)(a·y₁ + b·y₂)`.
* `SiblingInformation.cond_add_smul` — conditioning a mixture of two finite measures on a
  measurable event gives the mixture of the conditioned measures, with the posterior proportions.

## Modeling decisions

* **Addresses.** A node is addressed by the list of steps from the root, each step `(S, k)` naming
  the reference `(S, k)` of the production at the current node (`k < c_p(S)`); `subAt` returns
  `none` at an address that leaves the derivation. The `DerivationNodes.Node` names the
  nodes of one fixed derivation; addresses are used here because a selection must compare nodes of
  two different derivations (before and after a replacement).
* **The selection reads only the outside.** `NodeSelection` asks: whenever the selection returns an
  address at which the derivation has a node applying some production `q`, replacing the offspring
  of that node by any other offspring of `q` returns the same address. The selected node may apply
  any production; the conditioning event asks that it applies `p`. An order that visits children
  first reads the subtree and is not of this kind.
* **Pre-order.** `preorderFirst p` visits a node before its descendants and the children of a node
  in one fixed order of its references (Lean's `Finset.toList` of their type: any fixed order gives
  a depth-first pre-order). Equality of productions is decided classically.
* **Sub-derivations as dependent pairs.** `selectedChild` returns a derivation together with its
  rule, `Σ T, Derivation T`, so `f` and `g` are real functions of derivations from any rule.
  JUNK VALUE: the whole derivation `⟨s, τ⟩` where there is no selected node or the reference is not
  in the derivation — off the conditioning event, where the conditioned law gives no mass.
* **Mutual information** is Mathlib's `InformationTheory.klDiv` of the joint law of `(X, Y)` from
  the product of the laws of `X` and `Y`, in `[0, ∞]`; the laws are `Measure.map` images (every
  function of a derivation is measurable: the σ-algebra on derivations is discrete). Conditioning is
  Mathlib's `ProbabilityTheory.cond`. JUNK VALUE: `0` when the conditioning event is null (the
  conditioned measure is then zero, and so are both laws).
* **Measurement only.** Nothing here forms a grammar law or edits rows: the law `μ` is an
  argument (a priced grammar's derivation law, a cut law, an empirical law).

## Scope

Objects, their structural equations, the fact that the pre-order search is a selection of the kind
required, the reading at the selected references, and the two facts on mixtures (positivity only, no
value or lower bound of the mutual information). Nothing here proves that under a priced grammar the
sub-derivations at two references of the selected node are independent or distributed as the laws
from their rules, that the sibling mutual information vanishes there, any bound on the plug-in value
of a corpus, or that mutual information is symmetric or zero exactly at independence.

## Tags

mutual information, sibling, subtree, selection rule, stopping node, pre-order, independence,
empirical law, corpus
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

/-! ### Mutual information -/

namespace SiblingInformation

/-- **The mutual information** of two real random variables `X`, `Y` under a measure `ν`: the
Kullback–Leibler divergence (Mathlib's `klDiv`) of the joint law of `(X, Y)` from the product of
the laws of `X` and `Y`, in `[0, ∞]`. JUNK VALUE: the laws are `Measure.map` images, the zero
measure off almost-everywhere measurability. -/
noncomputable def mutualInfo {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X Y : Ω → ℝ) : ℝ≥0∞ :=
  InformationTheory.klDiv (ν.map fun ω => (X ω, Y ω)) ((ν.map X).prod (ν.map Y))

/-- Unfolding the mutual information. -/
lemma mutualInfo_eq {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (X Y : Ω → ℝ) :
    mutualInfo ν X Y
      = InformationTheory.klDiv (ν.map fun ω => (X ω, Y ω)) ((ν.map X).prod (ν.map Y)) := rfl

end SiblingInformation

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Addresses in a derivation -/

namespace Derivation

variable {G : Skeleton V}

/-- A step into a reference of a node. -/
lemma subAt_cons_ref {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    (S : V) (k : Fin (G.mult R p S)) (a : List (V × ℕ)) :
    (Derivation.node p ch).subAt ((S, k.val) :: a) = (ch S k).subAt a := by
  rw [subAt_cons_node, dif_pos k.isLt]

end Derivation

/-! ### The first node applying a production, in depth-first pre-order -/

namespace Derivation

variable {G : Skeleton V}

open scoped Classical in
/-- **The first node applying `p`** in depth-first pre-order: the empty address when the root
applies `p`, and otherwise the first address, over the references of the root production in one
fixed order (Lean's `Finset.toList`), found by the same search in the child at that reference;
`none` when no node applies `p`. Equality of productions is decided classically. -/
noncomputable def preorderFirst {R : V} (p : G.Production R) :
    ∀ {T : V}, G.Derivation T → Option (List (V × ℕ))
  | T, .node q ch =>
      if (⟨T, q⟩ : Σ U : V, G.Production U) = ⟨R, p⟩ then some []
      else (Finset.univ : Finset (Σ S : V, Fin (G.mult T q S))).toList.findSome? fun c =>
        (preorderFirst p (ch c.1 c.2)).map ((c.1, c.2.val) :: ·)

open scoped Classical in
/-- The search at a node: the node itself when it applies `p`, else the first reference whose
child's search succeeds. -/
lemma preorderFirst_node {R : V} (p : G.Production R) {T : V} (q : G.Production T)
    (ch : ∀ S, Fin (G.mult T q S) → G.Derivation S) :
    preorderFirst p (Derivation.node q ch)
      = if (⟨T, q⟩ : Σ U : V, G.Production U) = ⟨R, p⟩ then some []
        else (Finset.univ : Finset (Σ S : V, Fin (G.mult T q S))).toList.findSome? fun c =>
          (preorderFirst p (ch c.1 c.2)).map ((c.1, c.2.val) :: ·) := by
  rw [preorderFirst]

/-- **The node the pre-order search returns applies `p`.** -/
theorem preorderFirst_subAt {R : V} (p : G.Production R) {T : V} (τ : G.Derivation T) :
    ∀ {a : List (V × ℕ)}, preorderFirst p τ = some a →
      ∃ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S,
        τ.subAt a = some ⟨R, Derivation.node p ch⟩ := by
  induction τ with
  | node q ch ih =>
    intro a ha
    rw [preorderFirst_node] at ha
    split_ifs at ha with hroot
    · cases ha
      obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.mp hroot
      cases hq
      exact ⟨ch, subAt_nil _⟩
    · obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some ha
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨ch', hch'⟩ := ih c.1 c.2 ha'
      exact ⟨ch', by rw [subAt_cons_ref]; exact hch'⟩

/-- **The search succeeds exactly when some node applies `p`.** -/
theorem isSome_preorderFirst_iff {R : V} (p : G.Production R) {T : V} (τ : G.Derivation T) :
    (preorderFirst p τ).isSome ↔ (⟨R, p⟩ : Σ U : V, G.Production U) ∈ τ.uses := by
  induction τ with
  | node q ch ih =>
    rw [preorderFirst_node, uses_node, Multiset.mem_cons]
    split_ifs with hroot
    · simp [hroot]
    · rw [List.findSome?_isSome_iff, Multiset.mem_sum]
      simp only [Finset.mem_toList, Finset.mem_univ, true_and, Option.isSome_map, ih]
      constructor
      · rintro ⟨c, hc⟩
        exact Or.inr ⟨c, hc⟩
      · rintro (h | ⟨c, hc⟩)
        · exact absurd h.symm hroot
        · exact ⟨c, hc⟩

variable [DecidableEq V]

/-- **The pre-order search reads only the outside of the node it finds.** If the search returns
the address `a`, and the node at `a` applies `q` with offspring `ch`, then replacing that offspring
by any other offspring `ch'` of `q` leaves the search result at `a`. -/
theorem preorderFirst_replaceAt {R : V} (p : G.Production R) {T : V} (τ : G.Derivation T) :
    ∀ {a : List (V × ℕ)}, preorderFirst p τ = some a →
      ∀ (U : V) (q : G.Production U) (ch ch' : ∀ S, Fin (G.mult U q S) → G.Derivation S),
        τ.subAt a = some ⟨U, Derivation.node q ch⟩ →
          preorderFirst p (τ.replaceAt a ⟨U, Derivation.node q ch'⟩) = some a := by
  induction τ with
  | node q0 ch0 ih =>
    intro a ha U q ch ch' hsub
    rw [preorderFirst_node] at ha
    split_ifs at ha with hroot
    · cases ha
      rw [subAt_nil, Option.some.injEq] at hsub
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hsub
      have h3 := eq_of_heq h2
      injection h3 with _ hq _
      subst hq
      rw [replaceAt_nil_self, preorderFirst_node, if_pos hroot]
    · obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some ha
      obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp hc
      rw [subAt_cons_ref] at hsub
      rw [replaceAt_cons_node, preorderFirst_node, if_neg hroot, ← ha]
      congr 1
      funext d
      by_cases hd : d.1 = c.1 ∧ d.2.val = c.2.val
      · obtain ⟨d1, d2⟩ := d
        obtain ⟨c1, c2⟩ := c
        obtain ⟨hd1, hd2⟩ := hd
        dsimp only at hd1 hd2
        subst hd1
        have : d2 = c2 := Fin.ext hd2
        subst this
        simp only [and_self, if_true]
        rw [ih d1 d2 ha' U q ch ch' hsub, ha']
      · simp only [if_neg hd]

end Derivation

/-! ### Selections that read only the outside of the selected subtree -/

section Selection

variable [DecidableEq V]

/-- **A node selection** on the derivations from `s` that reads only the outside of the selected
subtree: at most one address per derivation, such that whenever the selected node applies a
production `q`, replacing its offspring by any other offspring of `q` selects the same address. -/
structure NodeSelection (G : Skeleton V) (s : V) where
  /-- The address of the selected node, if any. -/
  select : G.Derivation s → Option (List (V × ℕ))
  /-- The selection is unchanged when the offspring of the selected node is replaced. -/
  reads_outside : ∀ (τ : G.Derivation s) (a : List (V × ℕ)), select τ = some a →
    ∀ (T : V) (q : G.Production T) (ch ch' : ∀ S, Fin (G.mult T q S) → G.Derivation S),
      τ.subAt a = some ⟨T, Derivation.node q ch⟩ →
        select (τ.replaceAt a ⟨T, Derivation.node q ch'⟩) = some a

/-- **The pre-order selection**: the first node applying `p` in depth-first pre-order, a selection
that reads only the outside of the selected subtree (`Derivation.preorderFirst_replaceAt`). -/
noncomputable def preorderSelection (G : Skeleton V) (s : V) {R : V} (p : G.Production R) :
    G.NodeSelection s where
  select := Derivation.preorderFirst p
  reads_outside τ _ ha T q ch ch' hsub :=
    Derivation.preorderFirst_replaceAt p τ ha T q ch ch' hsub

/-- The pre-order selection selects the pre-order-first node applying `p`. -/
@[simp]
lemma preorderSelection_select (G : Skeleton V) (s : V) {R : V} (p : G.Production R) :
    (G.preorderSelection s p).select = Derivation.preorderFirst p := rfl

/-- **The root selection**: the root of every derivation. -/
def rootSelection (G : Skeleton V) (s : V) : G.NodeSelection s where
  select _ := some []
  reads_outside _ _ h _ _ _ _ _ := h

/-- The root selection selects the root. -/
@[simp]
lemma rootSelection_select (G : Skeleton V) (s : V) (τ : G.Derivation s) :
    (G.rootSelection s).select τ = some [] := rfl

variable (G : Skeleton V) {s : V}

/-- **The event that the selected node exists and applies `p`.** -/
def selectedApplies (sel : G.NodeSelection s) {R : V} (p : G.Production R) : Set (G.Derivation s) :=
  {τ | ∃ a, sel.select τ = some a ∧
    ∃ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S, τ.subAt a = some ⟨R, .node p ch⟩}

/-- Membership in the event. -/
lemma mem_selectedApplies (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    (τ : G.Derivation s) :
    τ ∈ G.selectedApplies sel p ↔ ∃ a, sel.select τ = some a ∧
      ∃ ch : ∀ S, Fin (G.mult R p S) → G.Derivation S, τ.subAt a = some ⟨R, .node p ch⟩ :=
  Iff.rfl

variable (s) in
/-- **The event of the pre-order selection is the event that some node applies `p`.** -/
theorem selectedApplies_preorderSelection {R : V} (p : G.Production R) :
    G.selectedApplies (G.preorderSelection s p) p
      = {τ | (⟨R, p⟩ : Σ U : V, G.Production U) ∈ τ.uses} := by
  ext τ
  simp only [mem_selectedApplies, preorderSelection_select, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, -⟩
    rw [← Derivation.isSome_preorderFirst_iff, ha]
    rfl
  · intro h
    rw [← Derivation.isSome_preorderFirst_iff, Option.isSome_iff_exists] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha, Derivation.preorderFirst_subAt p τ ha⟩

/-- **The sub-derivation at a reference of the selected node**, with its rule. JUNK VALUE: the whole
derivation `⟨s, τ⟩` when no node is selected or the reference is not in the derivation. -/
def selectedChild (sel : G.NodeSelection s) {R : V} {p : G.Production R}
    (c : Σ S : V, Fin (G.mult R p S)) (τ : G.Derivation s) : Σ T : V, G.Derivation T :=
  ((sel.select τ).bind fun a => τ.subAt (a ++ [(c.1, c.2.val)])).getD ⟨s, τ⟩

/-- **Where the selected node applies a production `p`, the reference `(S, k)` of the selected node
carries its `k`-th child of rule `S`.** -/
theorem selectedChild_eq_of_subAt (sel : G.NodeSelection s) {R : V} {p : G.Production R}
    (c : Σ S : V, Fin (G.mult R p S)) {τ : G.Derivation s} {a : List (V × ℕ)}
    (ha : sel.select τ = some a) {ch : ∀ S, Fin (G.mult R p S) → G.Derivation S}
    (hsub : τ.subAt a = some ⟨R, .node p ch⟩) :
    G.selectedChild sel c τ = ⟨c.1, ch c.1 c.2⟩ := by
  rw [selectedChild, ha, Option.bind_some, Derivation.subAt_append, hsub, Option.bind_some,
    Derivation.subAt_cons_ref, Derivation.subAt_nil, Option.getD_some]

/-! ### The sibling mutual information -/

/-- **The sibling mutual information** `MI_μ(p; i, j; f, g)` of a law `μ` on the derivations from
`s`: the mutual information between `f` of the sub-derivation at reference `i` and `g` of the
sub-derivation at reference `j` of the node chosen by the selection `sel`, under `μ` conditioned on
the event that the selected node exists and applies `p`. In `[0, ∞]`. JUNK VALUE: `0` when the event
is `μ`-null. -/
noncomputable def siblingMutualInfo (μ : Measure (G.Derivation s)) (sel : G.NodeSelection s)
    {R : V} (p : G.Production R) (i j : Σ S : V, Fin (G.mult R p S))
    (f g : (Σ T : V, G.Derivation T) → ℝ) : ℝ≥0∞ :=
  SiblingInformation.mutualInfo (ProbabilityTheory.cond μ (G.selectedApplies sel p))
    (fun τ => f (G.selectedChild sel i τ)) (fun τ => g (G.selectedChild sel j τ))

/-- Unfolding the sibling mutual information. -/
lemma siblingMutualInfo_eq (μ : Measure (G.Derivation s)) (sel : G.NodeSelection s)
    {R : V} (p : G.Production R) (i j : Σ S : V, Fin (G.mult R p S))
    (f g : (Σ T : V, G.Derivation T) → ℝ) :
    G.siblingMutualInfo μ sel p i j f g
      = SiblingInformation.mutualInfo (ProbabilityTheory.cond μ (G.selectedApplies sel p))
          (fun τ => f (G.selectedChild sel i τ)) (fun τ => g (G.selectedChild sel j τ)) := rfl

section

open PricedGrammars.Skeleton.Derivation
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}

/-- **Replacing twice at one address is replacing once, by the second replacement**, for
replacements from the rule of the sub-derivation at that address. -/
theorem Derivation.replaceAt_replaceAt (a : List (V × ℕ)) :
    ∀ {T : V} (τ : G.Derivation T) {U : V} {σ : G.Derivation U}, τ.subAt a = some ⟨U, σ⟩ →
      ∀ σ' σ'' : G.Derivation U,
        (τ.replaceAt a ⟨U, σ'⟩).replaceAt a ⟨U, σ''⟩ = τ.replaceAt a ⟨U, σ''⟩ := by
  induction a with
  | nil =>
    intro T τ U σ h σ' σ''
    rw [subAt_nil, Option.some.injEq] at h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp h
    rw [replaceAt_nil_self, replaceAt_nil_self]
  | cons st a ih =>
    intro T τ U σ h σ' σ''
    obtain ⟨S, k⟩ := st
    cases τ with
    | node q ch =>
      rw [subAt_cons_node] at h
      split_ifs at h with hk
      rw [replaceAt_cons_node, replaceAt_cons_node, replaceAt_cons_node]
      congr 1
      funext S' i
      split_ifs with hc
      · obtain ⟨rfl, hi⟩ := hc
        obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
        exact ih _ h σ' σ''
      · rfl

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}

/-- **Replacing by the sub-derivation already there changes nothing.** -/
theorem Derivation.replaceAt_self (a : List (V × ℕ)) :
    ∀ {T : V} (τ : G.Derivation T) {U : V} {σ : G.Derivation U}, τ.subAt a = some ⟨U, σ⟩ →
      τ.replaceAt a ⟨U, σ⟩ = τ := by
  induction a with
  | nil =>
    intro T τ U σ h
    rw [subAt_nil, Option.some.injEq] at h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h2
    exact replaceAt_nil_self τ τ
  | cons st a ih =>
    intro T τ U σ h
    obtain ⟨S, k⟩ := st
    cases τ with
    | node q ch =>
      rw [subAt_cons_node] at h
      split_ifs at h with hk
      rw [replaceAt_cons_node]
      congr 1
      funext S' i
      split_ifs with hc
      · obtain ⟨rfl, hi⟩ := hc
        obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
        exact ih _ h
      · rfl

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {s : V}

/-- **The weight of a derivation factors through any of its sub-derivations.** If the
sub-derivation at the address `a` is `σ`, there is a factor `K` (the weight of everything outside
`a`) with `derivMass τ = K · derivMass σ`, and replacing `σ` by any `σ'` from the same rule gives
weight
`K · derivMass σ'`: the factor reads only the outside of the address. -/
theorem Derivation.weight_replaceAt (L : DerivationLaw.ProperLaw G) (a : List (V × ℕ)) :
    ∀ {T : V} (τ : G.Derivation T) {U : V} {σ : G.Derivation U}, τ.subAt a = some ⟨U, σ⟩ →
      ∃ K : ℝ≥0∞, DerivationLaw.derivMass L τ = K * DerivationLaw.derivMass L σ ∧
        ∀ σ' : G.Derivation U,
          DerivationLaw.derivMass L (τ.replaceAt a ⟨U, σ'⟩) =
            K * DerivationLaw.derivMass L σ' := by
  induction a with
  | nil =>
    intro T τ U σ h
    rw [subAt_nil, Option.some.injEq] at h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h2
    exact ⟨1, (one_mul _).symm, fun σ' => by rw [replaceAt_nil_self, one_mul]⟩
  | cons st a ih =>
    intro T τ U σ h
    obtain ⟨S, k⟩ := st
    cases τ with
    | node q ch =>
      rw [subAt_cons_node] at h
      split_ifs at h with hk
      obtain ⟨K, hK, hK'⟩ := ih _ h
      set c0 : Σ S' : V, Fin (G.mult T q S') := ⟨S, ⟨k, hk⟩⟩ with hc0
      refine ⟨L.productionLaw T q *
        (∏ c ∈ Finset.univ.erase c0, DerivationLaw.derivMass L (ch c.1 c.2)) * K, ?_, ?_⟩
      · rw [DerivationLaw.weight_node, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c0), hK]
        ring
      · intro σ'
        rw [replaceAt_cons_node, DerivationLaw.weight_node,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ c0)]
        have hrest : ∀ c ∈ Finset.univ.erase c0,
            DerivationLaw.derivMass L
                (if c.1 = S ∧ c.2.val = k then (ch c.1 c.2).replaceAt a ⟨U, σ'⟩ else ch c.1 c.2) =
              DerivationLaw.derivMass L (ch c.1 c.2) := by
          intro c hc
          rw [if_neg]
          rintro ⟨h1, h2⟩
          obtain ⟨c1, c2⟩ := c
          dsimp only at h1 h2
          subst h1
          exact (Finset.mem_erase.mp hc).1 (by rw [hc0]; congr; exact Fin.ext h2)
        rw [Finset.prod_congr rfl hrest, if_pos ⟨rfl, rfl⟩, hK' σ']
        ring

end

end

end

end

end Selection

end Skeleton

open ProbabilityTheory in
/-- The real identity behind the covariance of a two-component mixture: with positive coefficients
summing to one, `a·x₁y₁ + b·x₂y₂ − (a x₁ + b x₂)(a y₁ + b y₂) = ab(x₁ − x₂)(y₁ − y₂)` is nonzero
when both differences are. -/
theorem SiblingInformation.mix_mul_ne {a b x₁ x₂ y₁ y₂ : ℝ} (ha : (0 : ℝ) < a) (hb : (0 : ℝ) < b)
    (hab : a + b = (1 : ℝ)) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) : a * (x₁ * y₁) + b * (x₂ * y₂) ≠ (a * x₁
    + b * x₂) * (a * y₁ + b * y₂) := by
  intro h
  have hk : a * b * ((x₁ - x₂) * (y₁ - y₂)) = 0 := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    linear_combination h
  rcases mul_eq_zero.mp hk with h0 | h0
  · exact (mul_pos ha hb).ne' h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hx (sub_eq_zero.mp h1)
    · exact hy (sub_eq_zero.mp h1)

open ProbabilityTheory in
/-- **A mixture of two product laws has dependent coordinates.** Under `a·ρ₁ + b·ρ₂` with
`a, b ≠ 0`, `a + b = 1`, two real variables independent under each of the probability measures
`ρ₁`, `ρ₂`, whose probabilities of the value `1` differ between `ρ₁` and `ρ₂`, have positive mutual
information. -/
theorem SiblingInformation.mutualInfo_mix_pos {Ω : Type*} [MeasurableSpace Ω]
    {ρ₁ ρ₂ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ρ₁]
    [MeasureTheory.IsProbabilityMeasure ρ₂] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h₁ : ProbabilityTheory.IndepFun X Y ρ₁) (h₂ : ProbabilityTheory.IndepFun X Y ρ₂)
    {a b : ENNReal} (ha : a ≠ (0 : ENNReal)) (hb : b ≠ (0 : ENNReal)) (hab : a + b = (1 : ENNReal))
    (hx : (ρ₁ : Set Ω → ENNReal) (X ⁻¹' {(1 : ℝ)}) ≠ (ρ₂ : Set Ω → ENNReal) (X ⁻¹' {(1 : ℝ)}))
    (hy : (ρ₁ : Set Ω → ENNReal) (Y ⁻¹' {(1 : ℝ)}) ≠ (ρ₂ : Set Ω → ENNReal) (Y ⁻¹' {(1 : ℝ)})) : (0
    : ENNReal) < PricedGrammars.SiblingInformation.mutualInfo (a • ρ₁ + b • ρ₂) X Y := by
  have ha1 : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb1 : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  set ν := a • ρ₁ + b • ρ₂ with hν
  have hνS : ∀ S, ν S = a * ρ₁ S + b * ρ₂ S := fun S => by
    simp [hν, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have : IsProbabilityMeasure ν := ⟨by rw [hνS]; simp [hab]⟩
  have : IsProbabilityMeasure (ν.map fun ω => (X ω, Y ω)) :=
    Measure.isProbabilityMeasure_map (hX.prodMk hY).aemeasurable
  have : IsProbabilityMeasure (ν.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsProbabilityMeasure (ν.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  rw [mutualInfo_eq, pos_iff_ne_zero, Ne, InformationTheory.klDiv_eq_zero_iff]
  intro h
  have h11 := congrArg (fun m : Measure (ℝ × ℝ) => m {((1 : ℝ), (1 : ℝ))}) h
  rw [Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply hX (measurableSet_singleton _),
    Measure.map_apply hY (measurableSet_singleton _)] at h11
  have hpre : (fun ω => (X ω, Y ω)) ⁻¹' ({1} ×ˢ {1}) = X ⁻¹' {1} ∩ Y ⁻¹' {1} := by
    ext ω
    simp
  rw [hpre, hνS, hνS, hνS,
    h₁.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    h₂.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (measurableSet_singleton _)] at h11
  have hr := congrArg ENNReal.toReal h11
  simp only [ENNReal.toReal_mul] at hr
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
  simp only [ENNReal.toReal_mul] at hr
  refine mix_mul_ne (ENNReal.toReal_pos ha ha1) (ENNReal.toReal_pos hb hb1) ?_ ?_ ?_ hr
  · rw [← ENNReal.toReal_add ha1 hb1, hab, ENNReal.toReal_one]
  · exact fun e => hx ((ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp e)
  · exact fun e => hy ((ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp e)

section

open PricedGrammars.SiblingInformation ProbabilityTheory

/-- **The conditioned mixture is a mixture of the conditioned laws**: conditioning the mixture
`ν = a·μ₁ + b·μ₂` of finite measures on a measurable event `A` gives the conditioned laws mixed at
the posterior proportions `a·μ₁(A)/ν(A)` and `b·μ₂(A)/ν(A)`. -/
theorem SiblingInformation.cond_add_smul {Ω : Type*} [MeasurableSpace Ω] (μ₁ μ₂ : Measure Ω)
    [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (a b : ℝ≥0∞) {A : Set Ω} (hA : MeasurableSet A) :
    (a • μ₁ + b • μ₂)[|A] =
      (((a • μ₁ + b • μ₂) A)⁻¹ * a * μ₁ A) • μ₁[|A] +
        (((a • μ₁ + b • μ₂) A)⁻¹ * b * μ₂ A) • μ₂[|A] := by
  ext T _
  rw [cond_apply hA]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [← cond_mul_eq_inter hA T μ₁, ← cond_mul_eq_inter hA T μ₂]
  ring

end

end PricedGrammars
