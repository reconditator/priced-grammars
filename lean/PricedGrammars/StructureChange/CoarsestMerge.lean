/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Skeleton.GrammarIso


/-!
# Twin rules, the coarsest merge, and the merged grammar

Two rules of a grammar are *twins* under an equivalence `E` on its rules when their productions
pair one for one, each pair with the same surcharge and the same number of references to every
`E`-class. The *coarsest merge* is the greatest equivalence in which the start is a class alone
and every two related rules are twins under it. It is the classical minimisation of a grammar by
partition refinement: begin with every rule in one class, split every class whose members are not
twins under the current partition (and put the start alone), and repeat until nothing splits.

Here the splitting is a monotone map on the complete lattice of equivalences on the rules, and
the coarsest merge is its greatest fixed point (Knaster–Tarski). The *component-respecting*
variant adds "in the same component of the dependency graph" to the splitting. For every
equivalence that is a post-fixed point of the splitting, the *merged grammar* has the classes as
rules, the productions of a chosen representative with their surcharges, and references counted per
class; sending a rule to its class is a merge of skeletons onto it.

## Main definitions

* `Skeleton.classProfile` — how many references of a production fall in each class.
* `Skeleton.Twins` — a bijection of productions keeping surcharge and class profile.
* `Skeleton.twinSplit`, `Skeleton.twinSplitHom` — one splitting round: the start
  alone, any other two rules related when twins; as a monotone map on equivalences.
* `Skeleton.coarsestMerge` — the greatest fixed point of the splitting.
* `Skeleton.splitRound` — the `n`-th round of splitting from the one-class partition.
* `Skeleton.componentSetoid` — lying in the same component of the dependency graph.
* `Skeleton.twinSplitInComponents`, `Skeleton.coarsestMergeInComponents` — the
  component-respecting splitting and its greatest fixed point.
* `Skeleton.twinQuotient` — the merged grammar of an equivalence.
* `Skeleton.twinQuotientMerge` — for a post-fixed equivalence, the class map as a merge of
  skeletons onto the merged grammar.

## Main results

* `Skeleton.Twins.refl`, `Twins.symm`, `Twins.trans`, `Twins.mono` — twins form an
  equivalence, and twins under a finer equivalence are twins under any coarser one
  (`classProfile_eq_sum`: coarse class counts are sums of fine ones).
* `Skeleton.le_twinSplit_iff` — the post-fixed equivalences are exactly those in which the
  start is alone and related rules are twins.
* `Skeleton.twinSplit_coarsestMerge`, `le_coarsestMerge`, `coarsestMerge_le_twinSplit` — the
  fixed-point equation and maximality.
* `Skeleton.coarsestMerge_start_iff` — the start's class is a singleton.
* `Skeleton.coarsestMergeInComponents_le` — the component-respecting merge is finer.
* `Skeleton.twinQuotientMerge_vmap` — the rule map of the merge is the class map.
* `Skeleton.classProfile_eq_sum_mult` — a class profile is the sum of the multiplicities
  over the rules of the class.

## Modeling decisions

* Productions carry no tokens and no order of references; a production is compared by its
  surcharge and its class profile only. The merged grammar's reference bijection is assembled from
  the fibres of the labelling of a production's references by class
  (`GrammarCoarsening.fiberFinEquiv`).
* The merged grammar keeps every production of the representative, with its surcharge; identical
  productions are not collapsed. `QuotientGrammar.quotientGraph` collapses them and drops the
  surcharge, so it is not used.
* The finiteness of the classes is an instance argument of the merged grammar, so any `Fintype`
  instance on the quotient may be used.
* The splitting is iterated from the one-class partition `⊤`; its first round already puts the start
  alone.
* The bound on the rounds is not proved here: it is the generic one for any monotone map on the
  equivalences of a finite type (`Setoid.iterate_top_eq_gfp`, `Setoid.natCard_quotient_lt_of_lt`
  in `PricedGrammars.Classical.Order.SetoidCard`).

## Scope

Definitions and the lemmas that certify them. Nothing here bounds the number of splitting rounds,
or proves that the coarsest one factors through every merge, uniqueness or minimality, that the
component-respecting merge fuses no components, admissibility of the merged grammar, or any
pricing statement.

## Tags

bisimulation, partition refinement, minimisation, merge, greatest fixed point, quotient grammar
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

universe u

variable {V : Type u} [Fintype V] (G : Skeleton V)

/-! ### Class profiles and twins -/

open Classical in
/-- The **class profile** of a production `p` of `R` under an equivalence `E` on the rules: at a
class `t`, the number of references of `p` whose rule lies in `t`. Total; no junk values. -/
noncomputable def classProfile (E : Setoid V) (R : V) (p : G.Production R) (t : Quotient E) : ℕ :=
  Fintype.card {x : Σ S : V, Fin (G.mult R p S) // Quotient.mk E x.1 = t}

open Classical in
/-- The coarse class profile at a coarse class is the sum of the fine class profile over the
fine classes inside it. -/
theorem classProfile_eq_sum {E E' : Setoid V} (hle : E ≤ E') (R : V) (p : G.Production R)
    (t' : Quotient E') :
    G.classProfile E' R p t' =
      ∑ t : Quotient E with Quotient.map' id hle t = t', G.classProfile E R p t := by
  classical
  unfold classProfile
  simp only [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : (Σ S : V, Fin (G.mult R p S)) =>
    (Quotient.mk E x.1)) (t := Finset.univ.filter fun t => Quotient.map' id hle t = t')]
  · refine Finset.sum_congr rfl fun t ht => ?_
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← ht, ← h]
      rfl
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx]
    rfl

/-- Two rules are **twins under `E`** when some bijection of their productions pairs every
production with one of the same surcharge and the same class profile under `E`. -/
def Twins (E : Setoid V) (R R' : V) : Prop :=
  ∃ e : G.Production R ≃ G.Production R', ∀ p, G.cost R' (e p) = G.cost R p ∧
    G.classProfile E R' (e p) = G.classProfile E R p

namespace Twins

variable {G}

/-- Every rule is its own twin. -/
theorem refl (E : Setoid V) (R : V) : G.Twins E R R :=
  ⟨Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

/-- Twins are symmetric. -/
theorem symm {E : Setoid V} {R R' : V} (h : G.Twins E R R') : G.Twins E R' R := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun p => ?_⟩
  have := he (e.symm p)
  simp only [Equiv.apply_symm_apply] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- Twins are transitive. -/
theorem trans {E : Setoid V} {R R' R'' : V} (h : G.Twins E R R') (h' : G.Twins E R' R'') :
    G.Twins E R R'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun p => ⟨(he' (e p)).1.trans (he p).1, (he' (e p)).2.trans (he p).2⟩⟩

/-- Twins under a finer equivalence are twins under any coarser one. -/
theorem mono {E E' : Setoid V} (hle : E ≤ E') {R R' : V} (h : G.Twins E R R') :
    G.Twins E' R R' := by
  classical
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun p => ⟨(he p).1, ?_⟩⟩
  funext t'
  rw [G.classProfile_eq_sum hle, G.classProfile_eq_sum hle]
  exact Finset.sum_congr rfl fun t _ => congrFun (he p).2 t

end Twins

/-! ### The splitting and the coarsest merge -/

variable (s : V)

/-- **One splitting round** under `E`: the start is related to itself only, and any two other
rules are related when they are twins under `E`. -/
def twinSplit (E : Setoid V) : Setoid V where
  r R R' := R = R' ∨ (R ≠ s ∧ R' ≠ s ∧ G.Twins E R R')
  iseqv := by
    refine ⟨fun R => Or.inl rfl, ?_, ?_⟩
    · rintro R R' (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1, h3.symm⟩
    · rintro R R' R'' (h | ⟨h1, h2, h3⟩) (h' | ⟨h1', h2', h3'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2', h3'⟩
      · subst h'; exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2', h3.trans h3'⟩

/-- The splitting round is monotone: a coarser equivalence splits less. -/
theorem twinSplit_mono {E E' : Setoid V} (hle : E ≤ E') : G.twinSplit s E ≤ G.twinSplit s E' := by
  intro R R' h
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3.mono hle⟩

/-- The splitting round as a monotone map on the complete lattice of equivalences on the rules. -/
def twinSplitHom : Setoid V →o Setoid V where
  toFun := G.twinSplit s
  monotone' _ _ hle := G.twinSplit_mono s hle

/-- **The coarsest merge**: the greatest fixed point of the splitting, the greatest equivalence
on the rules in which the start is alone and related rules are twins under it. -/
def coarsestMerge : Setoid V := OrderHom.gfp (G.twinSplitHom s)

/-- The post-fixed points of the splitting are exactly the equivalences in which the start is a
class alone and every two related rules are twins under the equivalence. -/
theorem le_twinSplit_iff (E : Setoid V) :
    E ≤ G.twinSplit s E ↔ (∀ R : V, E R s → R = s) ∧ ∀ R R' : V, E R R' → G.Twins E R R' := by
  constructor
  · intro h
    refine ⟨fun R hR => ?_, fun R R' hR => ?_⟩
    · rcases h hR with h | ⟨-, h2, -⟩
      · exact h
      · exact absurd rfl h2
    · rcases h hR with h | ⟨-, -, h3⟩
      · subst h; exact Twins.refl E R
      · exact h3
  · rintro ⟨hs, ht⟩ R R' hR
    by_cases h : R = R'
    · exact Or.inl h
    · refine Or.inr ⟨fun hRs => h ?_, fun hR's => h ?_, ht R R' hR⟩
      · subst hRs; exact (hs R' (E.symm hR)).symm
      · subst hR's; exact hs R hR

/-- In a post-fixed equivalence, related rules are twins. -/
theorem twins_of_le_twinSplit {E : Setoid V} (hE : E ≤ G.twinSplit s E) {R R' : V}
    (h : E R R') : G.Twins E R R' :=
  ((G.le_twinSplit_iff s E).1 hE).2 R R' h

/-- In a post-fixed equivalence, only the start is related to the start. -/
theorem eq_of_le_twinSplit {E : Setoid V} (hE : E ≤ G.twinSplit s E) {R : V} (h : E R s) :
    R = s :=
  ((G.le_twinSplit_iff s E).1 hE).1 R h

/-- **The fixed-point equation** of the coarsest merge. -/
theorem twinSplit_coarsestMerge : G.twinSplit s (G.coarsestMerge s) = G.coarsestMerge s :=
  OrderHom.map_gfp (G.twinSplitHom s)

/-- The coarsest merge is a post-fixed point of the splitting. -/
theorem coarsestMerge_le_twinSplit : G.coarsestMerge s ≤ G.twinSplit s (G.coarsestMerge s) :=
  (G.twinSplit_coarsestMerge s).ge

/-- **Every post-fixed equivalence lies below the coarsest merge.** -/
theorem le_coarsestMerge {E : Setoid V} (h : E ≤ G.twinSplit s E) : E ≤ G.coarsestMerge s :=
  OrderHom.le_gfp (G.twinSplitHom s) h

/-- Rules related by the coarsest merge are twins under it. -/
theorem Twins.of_coarsestMerge {R R' : V} (h : G.coarsestMerge s R R') :
    G.Twins (G.coarsestMerge s) R R' :=
  G.twins_of_le_twinSplit s (G.coarsestMerge_le_twinSplit s) h

/-- **The start's class is a singleton** in the coarsest merge. -/
theorem coarsestMerge_start_iff (R : V) : G.coarsestMerge s R s ↔ R = s := by
  constructor
  · exact G.eq_of_le_twinSplit s (G.coarsestMerge_le_twinSplit s)
  · intro h; subst h; exact (G.coarsestMerge _).iseqv.refl _

/-! ### The rounds of splitting -/

/-- The **`n`-th round of splitting**, iterated from the one-class partition `⊤`. -/
def splitRound (n : ℕ) : Setoid V := (G.twinSplitHom s)^[n] ⊤

/-! ### The component-respecting variant -/

section Components

variable [DecidableEq V]

/-- Two rules are related when they lie in the same component of the dependency graph
(`Condensation.component`). -/
def componentSetoid : Setoid V where
  r R S := S ∈ Condensation.component G R
  iseqv := by
    refine ⟨fun R => Condensation.mem_component_self G R, fun {R S} h => ?_, fun {R S T} h h' => ?_⟩
    · rw [Condensation.component_eq_of_mem G h]; exact Condensation.mem_component_self G R
    · rw [Condensation.component_eq_of_mem G h] at h'; exact h'

/-- **The component-respecting splitting round**: a splitting round, and moreover in the same
component of the dependency graph. -/
def twinSplitInComponents (E : Setoid V) : Setoid V := G.twinSplit s E ⊓ G.componentSetoid

/-- The component-respecting splitting round as a monotone map on equivalences. -/
def twinSplitInComponentsHom : Setoid V →o Setoid V where
  toFun := G.twinSplitInComponents s
  monotone' _ _ hle := inf_le_inf_right _ (G.twinSplit_mono s hle)

/-- **The component-respecting coarsest merge**: the greatest fixed point of the
component-respecting splitting. -/
def coarsestMergeInComponents : Setoid V := OrderHom.gfp (G.twinSplitInComponentsHom s)

/-- The post-fixed points of the component-respecting splitting are the post-fixed points of the
splitting whose classes lie inside components of the dependency graph. -/
theorem le_twinSplitInComponents_iff (E : Setoid V) :
    E ≤ G.twinSplitInComponents s E ↔ E ≤ G.twinSplit s E ∧ E ≤ G.componentSetoid :=
  le_inf_iff

/-- The fixed-point equation of the component-respecting coarsest merge. -/
theorem twinSplitInComponents_coarsestMergeInComponents :
    G.twinSplitInComponents s (G.coarsestMergeInComponents s) = G.coarsestMergeInComponents s :=
  OrderHom.map_gfp (G.twinSplitInComponentsHom s)

/-- Every post-fixed point of the component-respecting splitting lies below the
component-respecting coarsest merge. -/
theorem le_coarsestMergeInComponents {E : Setoid V} (h : E ≤ G.twinSplitInComponents s E) :
    E ≤ G.coarsestMergeInComponents s :=
  OrderHom.le_gfp (G.twinSplitInComponentsHom s) h

/-- The component-respecting coarsest merge is a post-fixed point of the splitting. -/
theorem coarsestMergeInComponents_le_twinSplit :
    G.coarsestMergeInComponents s ≤ G.twinSplit s (G.coarsestMergeInComponents s) :=
  ((G.le_twinSplitInComponents_iff s _).1
    (G.twinSplitInComponents_coarsestMergeInComponents s).ge).1

/-- The classes of the component-respecting coarsest merge lie inside components of the dependency
graph. -/
theorem coarsestMergeInComponents_le_componentSetoid :
    G.coarsestMergeInComponents s ≤ G.componentSetoid :=
  ((G.le_twinSplitInComponents_iff s _).1
    (G.twinSplitInComponents_coarsestMergeInComponents s).ge).2

/-- **The component-respecting coarsest merge is finer than the coarsest merge.** -/
theorem coarsestMergeInComponents_le : G.coarsestMergeInComponents s ≤ G.coarsestMerge s :=
  G.le_coarsestMerge s (G.coarsestMergeInComponents_le_twinSplit s)

/-- The start's class is a singleton in the component-respecting coarsest merge. -/
theorem coarsestMergeInComponents_start_iff (R : V) :
    G.coarsestMergeInComponents s R s ↔ R = s := by
  constructor
  · exact G.eq_of_le_twinSplit s (G.coarsestMergeInComponents_le_twinSplit s)
  · intro h; subst h; exact (G.coarsestMergeInComponents _).iseqv.refl _

end Components

/-! ### The merged grammar and the merge onto it -/

/-- **The merged grammar** of an equivalence `E` on the rules: its rules are the classes; the
productions of a class are those of its chosen representative `Quotient.out`, with their
surcharges; a production references each class as often as the representative's production
has references in it (`classProfile`). Junk values: for an `E` that is not a post-fixed point
of the splitting, the members of a class need not be twins and the representative is an
arbitrary choice; the grammar is still defined, but the class map need not be a merge. -/
noncomputable def twinQuotient (E : Setoid V) [Fintype (Quotient E)] :
    Skeleton (Quotient E) where
  Production c := G.Production c.out
  eFin c := G.eFin c.out
  nonempty _ := inferInstance
  mult c p d := G.classProfile E c.out p d
  cost c p := G.cost c.out p
  cost_nonneg c p := G.cost_nonneg c.out p

section Quotient

variable (E : Setoid V) [Fintype (Quotient E)]

variable {E}

omit [Fintype (Quotient E)] in
/-- In a post-fixed equivalence, a rule and the representative of its class are twins. -/
theorem twins_out (hE : E ≤ G.twinSplit s E) (R : V) : G.Twins E R (Quotient.mk E R).out :=
  G.twins_of_le_twinSplit s hE (E.symm (Quotient.mk_out R))

/-- The production map of the merge at a rule: a chosen twin bijection onto the productions of
the representative of its class. -/
noncomputable def twinQuotientEquiv (hE : E ≤ G.twinSplit s E) (R : V) :
    G.Production R ≃ (G.twinQuotient E).Production (Quotient.mk E R) :=
  Classical.choose (G.twins_out s hE R)

/-- The production map of the merge keeps surcharge and class profile. -/
theorem twinQuotientEquiv_spec (hE : E ≤ G.twinSplit s E) (R : V) (p : G.Production R) :
    (G.twinQuotient E).cost (Quotient.mk E R) (G.twinQuotientEquiv s hE R p) = G.cost R p ∧
      (G.twinQuotient E).mult (Quotient.mk E R) (G.twinQuotientEquiv s hE R p) =
        G.classProfile E R p :=
  Classical.choose_spec (G.twins_out s hE R) p

/-- **The merge onto the merged grammar**: for a post-fixed equivalence `E`, sending a rule to
its class, each production through a twin bijection onto the representative's productions, and
each reference through the fibres of the labelling of references by class, is a merge of
skeletons with the start alone over its class. -/
noncomputable def twinQuotientMerge (hE : E ≤ G.twinSplit s E) :
    G.SkeletonMerge (G.twinQuotient E) s (Quotient.mk E s) := by
  classical
  exact
  { vmap := Quotient.mk E
    emap := fun R => G.twinQuotientEquiv s hE R
    ref := fun R p =>
      (Equiv.sigmaCongrRight fun c => finCongr (by
        rw [congrFun (G.twinQuotientEquiv_spec s hE R p).2 c]
        unfold classProfile
        exact Fintype.card_congr (Equiv.refl _))).trans
        (fiberFinEquiv fun x : Σ S : V, Fin (G.mult R p S) => Quotient.mk E x.1).symm
    ref_fst := fun R p x => by
      simp only [Equiv.trans_apply]
      rw [label_fiberFinEquiv_symm (fun x : Σ S : V, Fin (G.mult R p S) => Quotient.mk E x.1)]
      rfl
    vmap_surjective := Quotient.mk_surjective
    vmap_start := rfl
    start_fiber := fun R h => G.eq_of_le_twinSplit s hE (Quotient.exact h)
    emap_bijective := fun R => (G.twinQuotientEquiv s hE R).bijective
    cost_eq := fun R p => (G.twinQuotientEquiv_spec s hE R p).1 }

/-- The rule map of the merge onto the merged grammar is the class map. -/
theorem twinQuotientMerge_vmap (hE : E ≤ G.twinSplit s E) :
    (G.twinQuotientMerge s hE).vmap = Quotient.mk E := rfl

end Quotient

end Skeleton

open Classical in
/-- **A class profile is a sum of multiplicities**: the number of references of a production in a
class is the sum of its multiplicities at the rules of the class. -/
theorem Skeleton.classProfile_eq_sum_mult {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (E : Setoid V) (R : V) (p : G.Production R)
    (t : Quotient E) : G.classProfile E R p t = ∑ S, if ⟦S⟧ = t then G.mult R p S else (0 : ℕ) := by
  unfold classProfile
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

end PricedGrammars
