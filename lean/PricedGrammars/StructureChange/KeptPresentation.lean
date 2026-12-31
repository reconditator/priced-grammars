/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.GrammarOps
public import PricedGrammars.StructureChange.KeptRestriction

/-!
# Presenting a kept family: the restriction along it and the library's restrictions

A skeleton `H` on the rules of `P` whose productions at every rule are, one to one and with the same
references and costs, the productions of a kept family `K` of `P` *presents* `K`. Restricting `H` to
its productive part at a start is then, as a skeleton isomorphism keeping the start, the restriction
of `P` along `K`. The restriction to the productive part and a masked skeleton restricted to its
productive part are instances.

## Main results

* `Skeleton.KeptPresentation` — a presentation of a kept family; `isProductive_iff`: productive in
  the presenting skeleton is deriving within the kept family; `mem_productiveMask_iff`,
  `usedReaches_iff`, `mem_reachSet_iff_usedReaches`, `mem_reachSet_iff`, `restrictProdEquiv`.
* `Skeleton.KeptPresentation.restrictIso` — the restriction to the productive part of a presenting
  skeleton, at a start productive in it, is the restriction along the kept family, start to start.
* `Skeleton.univPresentation`, `Skeleton.restrictToProductiveIso`,
  `Skeleton.isMaskProductive_univ_iff` (of `PricedGrammars.StructureChange.KeptRestriction`) — at a
  productive start, the restriction to the productive part is the restriction along every
  production, and their productive parts agree.
* `Skeleton.restrictToProductiveSelfIso` — on a preconditioned productive skeleton the restriction
  to the productive part keeps every rule and every production.
* `Skeleton.maskPresentation` — a masked skeleton presents its kept set.
* `Skeleton.maskStepIso` — unrefused, the mask as one step (`maskStep`, the restriction along a
  kept set) is the masked skeleton preconditioned at the start, start to start;
  `usedReaches_keptProductiveMask_iff_of_not_isMaskRefused`,
  `mem_keptProductiveMask_iff_of_not_isMaskRefused`: unrefused, the restriction prunes by reach
  only.
* `Skeleton.prob_restrictToKeptCoarsening_forget` — the likelihood of a derivation of the
  restriction along `K`, read in `G`, is its likelihood under the rows read on the restriction.

## Modeling decisions

* A presentation is data (the production correspondence) with two equations, not a proposition: the
  isomorphisms are built from it.
* The isomorphisms are `SkeletonIso`s keeping the start, so every statement made through an
  isomorphism of rooted skeletons carries across.

## Scope

This module states the presentation and its consequences, the instances at every production and
at a kept set, the mask as one step read as the preconditioned masked skeleton, and the
likelihood of a derivation read through the coarsening onto `G`. Nothing here restates these
objects through the isomorphisms.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-! ### The bridge: a skeleton presenting a kept family -/

section Presentation

variable {V : Type*} [Fintype V]

/-- **A presentation of the kept family `K` of `P` by the skeleton `H`** (on the same rules): the
productions of `H` at `R` are, one to one, the productions of `K R`, with the same references
and costs. A masked skeleton presents its mask (`maskPresentation`). -/
structure KeptPresentation (H P : Skeleton V) (K : ∀ R, Finset (P.Production R)) where
  /-- The productions of `H` are the kept productions of `P`. -/
  prodEquiv : ∀ R, H.Production R ≃ {p : P.Production R // p ∈ K R}
  /-- With the same references. -/
  mult_eq : ∀ R (p : H.Production R) S, H.mult R p S = P.mult R (prodEquiv R p).1 S
  /-- And the same costs. -/
  cost_eq : ∀ R (p : H.Production R), H.cost R p = P.cost R (prodEquiv R p).1

namespace KeptPresentation

variable {H P : Skeleton V} {K : ∀ R, Finset (P.Production R)} (e : KeptPresentation H P K)
include e

/-- **Productive in the presenting skeleton is deriving within the kept family.** -/
theorem isProductive_iff {R : V} : H.IsProductive R ↔ P.IsMaskProductive K R := by
  constructor
  · intro h
    induction h with
    | @step R p _ ih =>
      exact .step (e.prodEquiv R p).1 (e.prodEquiv R p).2 fun S hS => ih S (by rwa [e.mult_eq])
  · intro h
    induction h with
    | @step R p hp _ ih =>
      refine .step ((e.prodEquiv R).symm ⟨p, hp⟩) fun S hS => ih S ?_
      rwa [e.mult_eq, Equiv.apply_symm_apply] at hS

/-- The productive productions of `H` are the kept productive productions of `P`. Here the skeleton
`H` presents the kept family `K` of the skeleton `P`. -/
theorem mem_productiveMask_iff {R : V} (p : H.Production R) :
    p ∈ H.productiveMask R ↔ (e.prodEquiv R p).1 ∈ P.keptProductiveMask K R := by
  rw [H.mem_productiveMask, P.mem_keptProductiveMask]
  simp only [e.mult_eq, e.isProductive_iff, (e.prodEquiv R p).2, true_and]

/-- **The presenting skeleton reaches what the kept family reaches.** -/
theorem usedReaches_iff {s R : V} :
    CountFlow.UsedReaches H (fun T q => q ∈ H.productiveMask T) s R ↔
      CountFlow.UsedReaches P (fun T q => q ∈ P.keptProductiveMask K T) s R := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q hq hm ih =>
      exact ih.step (e.prodEquiv _ q).1 ((e.mem_productiveMask_iff q).1 hq) (by rwa [← e.mult_eq])
  · intro h
    induction h with
    | refl => exact .refl
    | @step T S _ q hq hm ih =>
      have hk : q ∈ K T := (P.mem_keptProductiveMask K).1 hq |>.1
      refine ih.step ((e.prodEquiv T).symm ⟨q, hk⟩) ?_ ?_
      · rw [e.mem_productiveMask_iff, Equiv.apply_symm_apply]; exact hq
      · rwa [e.mult_eq, Equiv.apply_symm_apply]

/-- **Reach in the presenting skeleton is reach along the kept family**: `s` reaches `R` in `H`
exactly when it reaches `R` in `P` through a chain of productions of `K`. Here the skeleton `H`
presents the kept family `K` of the skeleton `P`. -/
theorem mem_reachSet_iff_usedReaches {s R : V} :
    R ∈ H.reachSet s ↔ CountFlow.UsedReaches P (fun T q => q ∈ K T) s R := by
  rw [mem_reachSet]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ q _ hm ih =>
      exact ih.step (e.prodEquiv _ q).1 (e.prodEquiv _ q).2 (by rwa [← e.mult_eq])
  · intro h
    induction h with
    | refl => exact .refl
    | @step T S _ q hq hm ih =>
      exact ih.step ((e.prodEquiv T).symm ⟨q, hq⟩) trivial
        (by rwa [e.mult_eq, Equiv.apply_symm_apply])

/-- The rules of the restriction of a presenting skeleton to its productive part, at a start
productive in it, are the rules of the restriction along the kept family it presents. -/
theorem mem_reachSet_iff {s : V} (hs : H.IsProductive s) {R : V} :
    R ∈ H.productiveReachSet s hs ↔ R ∈ P.keptReachSet K s (e.isProductive_iff.1 hs) := by
  rw [H.mem_productiveReachSet, P.mem_keptReachSet, e.usedReaches_iff]

/-- The productions of a rule in the two restrictions correspond: the productive productions of a
presenting skeleton, and the kept productive productions of the kept family it presents. -/
def restrictProdEquiv (R : V) :
    {p : H.Production R // p ∈ H.productiveMask R} ≃
      {p : P.Production R // p ∈ P.keptProductiveMask K R} where
  toFun p := ⟨(e.prodEquiv R p.1).1, (e.mem_productiveMask_iff p.1).1 p.2⟩
  invFun q := ⟨(e.prodEquiv R).symm ⟨q.1, ((P.mem_keptProductiveMask K).1 q.2).1⟩, by
    rw [e.mem_productiveMask_iff, Equiv.apply_symm_apply]; exact q.2⟩
  left_inv p := by ext; simp
  right_inv q := by ext; simp

/-- **The restriction to the productive part of a presenting skeleton is the restriction along the
kept family**, as a skeleton isomorphism keeping the start. Here the start is productive in the
presenting skeleton. -/
noncomputable def restrictIso (s : V) (hs : H.IsProductive s) :
    SkeletonIso (H.restrictToProductive s hs) (P.restrictToKept K s (e.isProductive_iff.1 hs))
      (H.restrictStart s hs) (P.keptStart K s (e.isProductive_iff.1 hs)) where
  ruleEquiv := Equiv.subtypeEquivRight fun _ => e.mem_reachSet_iff hs
  ruleEquiv_start := rfl
  productionEquiv R := e.restrictProdEquiv R.1
  mult_eq R p S := (e.mult_eq R.1 p.1 S.1).symm
  cost_eq R p := (e.cost_eq R.1 p.1).symm

end KeptPresentation

end Presentation

/-! ### Instance: the restriction to the productive part, along every production -/

section Productive

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- `G` presents its family of every production. -/
def univPresentation : KeptPresentation G G (fun _ => Finset.univ) where
  prodEquiv _ := (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).symm
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **`restrictToProductive` is the restriction along every production**, start to start, at a
productive start. -/
noncomputable def restrictToProductiveIso (s : V) (hs : G.IsProductive s) :
    SkeletonIso (G.restrictToProductive s hs)
      (G.restrictToKept (fun _ => Finset.univ) s ((G.isMaskProductive_univ_iff).2 hs))
      (G.restrictStart s hs) (G.keptStart _ s ((G.isMaskProductive_univ_iff).2 hs)) :=
  G.univPresentation.restrictIso s hs

/-- **The restriction to the productive part is the identity on a preconditioned productive
skeleton**: every rule and every production is kept, start to start. -/
noncomputable def restrictToProductiveSelfIso (s : V) (hpre : G.IsPreconditioned s)
    (hprod : G.Productive) :
    SkeletonIso (G.restrictToProductive s (hprod s)) G (G.restrictStart s (hprod s)) s where
  ruleEquiv := Equiv.subtypeUnivEquiv fun R => by
    refine (G.mem_productiveReachSet (hprod s)).2 ?_
    induction hpre R with
    | refl => exact .refl
    | step _ q _ hm ih => exact ih.step q (G.mem_productiveMask.2 fun S _ => hprod S) hm
  ruleEquiv_start := rfl
  productionEquiv _ := Equiv.subtypeUnivEquiv fun _ => G.mem_productiveMask.2 fun S _ => hprod S
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **A masked skeleton presents its mask**: the productions of `maskSub A` are those of the kept
set `A`. -/
def maskPresentation (A : G.KeptSet) : KeptPresentation (G.maskSub A) G A where
  prodEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end Productive

/-! ### The mask as one step is the masked skeleton, preconditioned -/

section MaskStep

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Unrefused, the restriction along `K` prunes by reach only**: a rule reached along the kept
productive productions is a rule reached along the productions of `K`, and conversely, when the
mask is not refused. -/
theorem usedReaches_keptProductiveMask_iff_of_not_isMaskRefused
    (K : ∀ R, Finset (G.Production R)) {s : V} (h : ¬ G.IsMaskRefused K s) {R : V} :
    CountFlow.UsedReaches G (fun T q => q ∈ G.keptProductiveMask K T) s R ↔
      CountFlow.UsedReaches G (fun T q => q ∈ K T) s R := by
  constructor
  · exact CountFlow.UsedReaches.mono fun T q hq => ((G.mem_keptProductiveMask K).1 hq).1
  · intro hR
    induction hR with
    | refl => exact .refl
    | @step T S hT q hq hm ih =>
      refine ih.step q ((G.mem_keptProductiveMask K).2 ⟨hq, fun S' hS' => ?_⟩) hm
      exact by_contra fun hg => h ⟨S', hT.step q hq hS', hg⟩

/-- **Unrefused, every kept production of a reached rule is productive within `K`.** -/
theorem mem_keptProductiveMask_iff_of_not_isMaskRefused
    (K : ∀ R, Finset (G.Production R)) {s : V} (h : ¬ G.IsMaskRefused K s) {R : V}
    (hR : CountFlow.UsedReaches G (fun T q => q ∈ K T) s R) (p : G.Production R) :
    p ∈ G.keptProductiveMask K R ↔ p ∈ K R := by
  refine ⟨fun hp => ((G.mem_keptProductiveMask K).1 hp).1, fun hp => ?_⟩
  exact (G.mem_keptProductiveMask K).2
    ⟨hp, fun S hS => by_contra fun hg => h ⟨S, hR.step p hp hS, hg⟩⟩

/-- **The mask as one step is the masked skeleton, preconditioned**: unrefused, the restriction
along a kept set `K` at `s` is, as a skeleton isomorphism keeping the start, the masked skeleton
`maskSub K` restricted to the rules it reaches from `s`. The rules correspond through the
presentation of `K` by `maskSub K` (`maskPresentation`); the productions are the same, since
unrefused every kept production of a reached rule is productive within `K`. -/
noncomputable def maskStepIso (K : G.KeptSet) (s : V) (h : ¬ G.IsMaskRefused K s) :
    SkeletonIso (G.maskStep K s h) ((G.maskSub K).precondition s)
      (G.keptStart K s (G.isMaskProductive_of_not_isMaskRefused K h))
      ((G.maskSub K).reachStart s) where
  ruleEquiv := Equiv.subtypeEquivRight fun _ => by
    rw [G.mem_keptReachSet, G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused K h,
      (G.maskPresentation K).mem_reachSet_iff_usedReaches]
  ruleEquiv_start := rfl
  productionEquiv R := Equiv.subtypeEquivRight fun p =>
    G.mem_keptProductiveMask_iff_of_not_isMaskRefused K h
      ((G.usedReaches_keptProductiveMask_iff_of_not_isMaskRefused K h).1
        ((G.mem_keptReachSet K _).1 R.2)) p
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

end MaskStep

/-! ### Reading a derivation of the restriction along `K` in `G` -/

section Coarsening

variable {V : Type*} [Fintype V] (G : Skeleton V) (K : ∀ R, Finset (G.Production R)) (s : V)
  (hs : G.IsMaskProductive K s)

private theorem map_finsetSum {α β ι : Type*} (f : α → β) (s : Finset ι)
    (g : ι → Multiset α) : Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) :=
  map_sum (Multiset.mapAddMonoidHom f) g s

private theorem relabel_uses {U S : V} (h : U = S) (t : G.Derivation U) :
    (GrammarCoarsening.relabel h t).uses = t.uses := by
  subst h; rfl

/-- The productions applied by the image of a derivation under the forgetting of a coarsening are
the images of those the derivation applies. -/
private theorem forget_uses {V' : Type*} [Fintype V'] {G' : Skeleton V'}
    (c : GrammarCoarsening.Coarsening G' G) :
    ∀ (R' : V') (t' : G'.Derivation R'), (c.forget R' t').uses = t'.uses.map c.imgProd := by
  intro R' t'
  induction t' with
  | @node R' p' ch' ih =>
    rw [GrammarCoarsening.Coarsening.forget_node]
    simp only [Skeleton.Derivation.uses, Multiset.map_cons,
      map_finsetSum]
    congr 1
    simp only [relabel_uses]
    exact (Equiv.sum_comp (c.ref R' p') fun y => (c.forget y.1 (ch' y.1 y.2)).uses).trans
      (Finset.sum_congr rfl fun y _ => ih y.1 y.2)

/-- **The likelihood of a derivation of the restriction along `K`, read in `G`**, under rows `Q` of
`G`, is its likelihood under the rows of `Q` read on the restriction. Here the start `s` derives
within the kept family `K`. -/
theorem prob_restrictToKeptCoarsening_forget (Q : G.ProdFun)
    {R : {R : V // R ∈ G.keptReachSet K s hs}} (t : (G.restrictToKept K s hs).Derivation R) :
    ((G.restrictToKeptCoarsening K s hs).forget R t).prob Q = t.prob (G.keptProdFun K s hs Q) := by
  rw [Derivation.prob_eq, Derivation.prob_eq, forget_uses,
    Multiset.map_map]
  rfl

end Coarsening

end Skeleton

end PricedGrammars
