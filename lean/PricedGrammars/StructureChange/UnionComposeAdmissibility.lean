/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.PreconditionAdmissible
public import PricedGrammars.StructureChange.GrammarOps

/-!
# The union and the composition of grammars: the skeleton clauses and the agreements

The union of grammars `G i` with starts `s i` adds a fresh start rule over their disjoint sum; the
composition `G₁[X := s₂]` redirects the references of `G₁` to `X` towards the start `s₂` of `G₂`.
This file proves the charge-free admissibility clauses of the results and the agreements through
which a component keeps its sub-skeletons: the union of a nonempty family of
productive grammars each preconditioned at its start is productive and preconditioned
at the fresh start; every component agrees with the union from each of its rules;
the composition of two productive grammars is productive, so its
preconditioning at its start passes the charge-free clauses; `G₂` agrees with the
composition from each of its rules; and a rule of `G₁` that does not reach `X` agrees with its
copy in the composition.

## Main definitions

* `Skeleton.ReachAgreement.ofEmbedding` — the agreement given by an injective map of rules
  with bijections of the productions that transport multiplicities and surcharges and send no
  reference outside the image.
* `Skeleton.ReachAgreement.trans` — two agreements chained.
* `Skeleton.unionAgreement` — a component agrees with the union from each of its rules.
* `Skeleton.composeAgreementRight`, `Skeleton.composeAgreementLeft` — `G₂` agrees
  with the composition from each of its rules; a rule of `G₁` not reaching `X` agrees with its
  copy.

## Main results

* `Skeleton.unionGraph_isPreconditioned`, `unionGraph_productive` —
  the charge-free clauses of the union.
* `Skeleton.composeGraph_productive`,
  `composeGraph_precondition_isPreconditioned_productive` — the charge-free clauses of the
  composition and of its preconditioning at its start.

## Modeling decisions

* **A nonempty family.** The union is formed over a nonempty index type (`[Nonempty ι]`, the
  hypothesis of `Skeleton.unionGraph`): the fresh start has one production per component.
* **Agreements from embeddings.** The rule bijection of `ofEmbedding` is formed by
  `Equiv.ofBijective` from the image map; its value at a rule is the image of that rule by
  definition, and the production bijections are the given ones. Reachability and productivity
  along such a map are another module's lemmas (`Skeleton.reach_map_of_embedding`,
  `Skeleton.exists_of_reach_map_embedding`, `Skeleton.isProductive_map_of_embedding`,
  of `ReachProductivity`), used here.
* **A rule of `G₁` in the composition** is read through the preconditioning of `G₁` at it: the
  rules it reaches avoid `X`, so they embed into the left summand of the composition; the
  agreement is the chain of the preconditioning agreement and that embedding.
* **General universes.** The rules of the components and of the two grammars of a composition may
  live in any universes.

## Scope

Only the charge-free clauses and the agreements. Nothing here states the charge clause of
admissibility, compares a pricing, or reads a derivation law.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

/-! ### Agreements from embeddings -/

section Embedding

universe u v w

variable {V : Type u} [Fintype V] {V' : Type v} [Fintype V'] {G : Skeleton V}
  {G' : Skeleton V'} (f : V → V') (e : ∀ u, G.Production u ≃ G'.Production (f u))

/-- **The agreement given by an embedding**: an injective map `f` of rules with bijections of the
productions that transport multiplicities and surcharges and send no reference outside the image
makes `G` from a rule `R₀` agree with `G'` from `f R₀`. -/
noncomputable def ReachAgreement.ofEmbedding (hf : Function.Injective f)
    (hmult : ∀ u (p : G.Production u) v, G'.mult (f u) (e u p) (f v) = G.mult u p v)
    (hout : ∀ u (p : G.Production u) T, G'.mult (f u) (e u p) T ≠ 0 → ∃ v, f v = T)
    (hcost : ∀ u (p : G.Production u), G'.cost (f u) (e u p) = G.cost u p) (R₀ : V) :
    G.ReachAgreement G' R₀ (f R₀) where
  ruleEquiv := Equiv.ofBijective
    (fun S => ⟨f S.1, reach_map_of_embedding f e hmult S.2⟩)
    ⟨fun S T h => Subtype.ext (hf (congrArg Subtype.val h)), fun S' => by
      obtain ⟨S, hS, hR⟩ := exists_of_reach_map_embedding f e hmult hout S'.2
      exact ⟨⟨S, hR⟩, Subtype.ext hS⟩⟩
  ruleEquiv_root := rfl
  productionEquiv S := e S.1
  mult_eq S p T := hmult S.1 p T.1
  cost_eq S p := hcost S.1 p

variable {V'' : Type w} [Fintype V''] {G'' : Skeleton V''}

/-- **Two agreements chained**: `G` from `R₀` agrees with `G'` from `R₀'`, which agrees with
`G''` from `R₀''`. -/
def ReachAgreement.trans {R₀ : V} {R₀' : V'} {R₀'' : V''} (a : G.ReachAgreement G' R₀ R₀')
    (b : G'.ReachAgreement G'' R₀' R₀'') : G.ReachAgreement G'' R₀ R₀'' where
  ruleEquiv := a.ruleEquiv.trans b.ruleEquiv
  ruleEquiv_root := by
    have h : a.ruleEquiv (G.reachRoot R₀) = G'.reachRoot R₀' := Subtype.ext a.ruleEquiv_root
    simp only [Equiv.trans_apply, h]
    exact b.ruleEquiv_root
  productionEquiv S := (a.productionEquiv S).trans (b.productionEquiv (a.ruleEquiv S))
  mult_eq S p T :=
    (b.mult_eq (a.ruleEquiv S) (a.productionEquiv S p) (a.ruleEquiv T)).trans (a.mult_eq S p T)
  cost_eq S p := (b.cost_eq (a.ruleEquiv S) (a.productionEquiv S p)).trans (a.cost_eq S p)

end Embedding

/-! ### The union -/

section Union

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- A production of a rule of a component references only rules of that component. -/
theorem exists_of_unionGraph_mult_ne_zero (i : ι) (R : V i) (p : (G i).Production R)
    (T : Option (Σ j, V j)) (h : (unionGraph G s).mult (some ⟨i, R⟩) p T ≠ 0) :
    ∃ S : V i, some ⟨i, S⟩ = T := by
  rcases T with _ | ⟨j, S⟩
  · exact absurd rfl h
  · by_cases hj : j = i
    · subst hj
      exact ⟨S, rfl⟩
    · exact absurd (sigmaGraph_mult_of_ne G hj R p S) h

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
/-- The rules of a component embed into the union. -/
theorem unionEmbedding_injective (i : ι) :
    Function.Injective (fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) := by
  intro R S h
  simpa using h

/-- **A component agrees with the union** from each of its rules. -/
noncomputable def unionAgreement (i : ι) (R : V i) :
    (G i).ReachAgreement (unionGraph G s) R (some ⟨i, R⟩) :=
  ReachAgreement.ofEmbedding (G := G i) (G' := unionGraph G s)
    (fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) (fun _ => Equiv.refl _)
    (unionEmbedding_injective i) (fun R p S => sigmaGraph_mult_self G i R p S)
    (fun R p T h => exists_of_unionGraph_mult_ne_zero G s i R p T h) (fun _ _ => rfl) R

/-- A rule reachable in a component is reachable from the corresponding rule of the union. -/
theorem unionGraph_reach_of_reach (i : ι) {R S : V i} (h : (G i).Reach R S) :
    (unionGraph G s).Reach (some ⟨i, R⟩) (some ⟨i, S⟩) :=
  reach_map_of_embedding (G := G i) (G' := unionGraph G s)
    (fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) (fun _ => Equiv.refl _)
    (fun R p S => sigmaGraph_mult_self G i R p S) h

/-- **The union is preconditioned at the fresh start**, when every component is preconditioned
at its start. -/
theorem unionGraph_isPreconditioned (h : ∀ i, (G i).IsPreconditioned (s i)) :
    (unionGraph G s).IsPreconditioned none := by
  intro x
  rcases x with _ | ⟨i, R⟩
  · exact CountFlow.UsedReaches.refl
  · have h0 : (unionGraph G s).Reach none (some ⟨i, s i⟩) :=
      CountFlow.UsedReaches.refl.step (show (unionGraph G s).Production none from i) trivial
        (((addStart_mult_none (sigmaGraph G) (unionTarget s) i _).trans
          (if_pos rfl)).trans_ne one_ne_zero)
    exact CountFlow.UsedReaches.trans h0 (unionGraph_reach_of_reach G s i (h i R))

/-- **The union is productive**, when every component is productive. -/
theorem unionGraph_productive (h : ∀ i, (G i).Productive) : (unionGraph G s).Productive := by
  have hsome : ∀ (i : ι) (R : V i), (unionGraph G s).IsProductive (some ⟨i, R⟩) := fun i R =>
    isProductive_map_of_embedding (G := G i) (G' := unionGraph G s)
      (fun R : V i => (some ⟨i, R⟩ : Option (Σ j, V j))) (fun _ => Equiv.refl _)
      (fun R p S => sigmaGraph_mult_self G i R p S)
      (fun R p T h => exists_of_unionGraph_mult_ne_zero G s i R p T h) (h i R)
  intro x
  rcases x with _ | ⟨i, R⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine .step (show (unionGraph G s).Production none from i) fun T hT => ?_
    have hmn : (unionGraph G s).mult none i T = if T = some ⟨i, s i⟩ then 1 else 0 :=
      addStart_mult_none (sigmaGraph G) (unionTarget s) i T
    rw [hmn] at hT
    by_cases hT' : T = some ⟨i, s i⟩
    · rw [hT']; exact hsome i (s i)
    · exact absurd (if_neg hT') hT
  · exact hsome i R

end Union

/-! ### The composition -/

section Composition

variable {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- A production of a rule of `G₂` in the composition references only rules of `G₂`. -/
theorem exists_of_composeGraph_mult_inr_ne_zero (R : V₂) (p : G₂.Production R)
    (T : {R : V₁ // R ≠ X} ⊕ V₂) (h : (composeGraph G₁ X G₂ s₂).mult (.inr R) p T ≠ 0) :
    ∃ S : V₂, Sum.inr S = T := by
  rcases T with S | S
  · exact absurd rfl h
  · exact ⟨S, rfl⟩

/-- **`G₂` agrees with the composition** from each of its rules. -/
noncomputable def composeAgreementRight (R : V₂) :
    G₂.ReachAgreement (composeGraph G₁ X G₂ s₂) R (Sum.inr R) :=
  ReachAgreement.ofEmbedding (G := G₂) (G' := composeGraph G₁ X G₂ s₂)
    (fun R : V₂ => (Sum.inr R : {R : V₁ // R ≠ X} ⊕ V₂)) (fun _ => Equiv.refl _)
    Sum.inr_injective (fun _ _ _ => rfl)
    (fun R p T h => exists_of_composeGraph_mult_inr_ne_zero G₁ X G₂ s₂ R p T h)
    (fun _ _ => rfl) R

/-- The rule `s₂` of `G₂` is productive in the composition when it is productive in `G₂`; more
generally productivity of `G₂` lifts. -/
theorem composeGraph_isProductive_inr {R : V₂} (h : G₂.IsProductive R) :
    (composeGraph G₁ X G₂ s₂).IsProductive (Sum.inr R) :=
  isProductive_map_of_embedding (G := G₂) (G' := composeGraph G₁ X G₂ s₂)
    (fun R : V₂ => (Sum.inr R : {R : V₁ // R ≠ X} ⊕ V₂)) (fun _ => Equiv.refl _)
    (fun _ _ _ => rfl) (fun R p T h => exists_of_composeGraph_mult_inr_ne_zero G₁ X G₂ s₂ R p T h)
    h

/-- **The composition is productive** when both grammars are. -/
theorem composeGraph_productive (h₁ : G₁.Productive) (h₂ : G₂.Productive) :
    (composeGraph G₁ X G₂ s₂).Productive := by
  have key : ∀ {R : V₁}, G₁.IsProductive R → ∀ hR : R ≠ X,
      (composeGraph G₁ X G₂ s₂).IsProductive (Sum.inl ⟨R, hR⟩) := by
    intro R h
    induction h with
    | @step R p _ ih =>
      intro hR
      refine .step (show (composeGraph G₁ X G₂ s₂).Production (Sum.inl ⟨R, hR⟩) from p) fun T hT
          => ?_
      rcases T with S | S
      · exact ih S.1 hT S.2
      · rw [composeGraph_mult_inl_inr] at hT
        by_cases hS : S = s₂
        · subst hS
          exact composeGraph_isProductive_inr G₁ X G₂ S (h₂ S)
        · exact absurd (if_neg hS) hT
  intro x
  rcases x with R | R
  · exact key (h₁ R.1) R.2
  · exact composeGraph_isProductive_inr G₁ X G₂ s₂ (h₂ R)

/-- **The preconditioned composition passes the charge-free clauses**: at its start, the composition
`G₁[X := s₂]` of two productive grammars, preconditioned, is preconditioned at its start rule, and
is productive. Here the start of `G₁` is not the substituted rule `X`. -/
theorem composeGraph_precondition_isPreconditioned_productive (s₁ : V₁) (hX : s₁ ≠ X)
    (hp₁ : G₁.Productive) (hp₂ : G₂.Productive) :
    ((composeGraph G₁ X G₂ s₂).precondition (composeStart X s₁ hX)).IsPreconditioned
        ((composeGraph G₁ X G₂ s₂).reachStart (composeStart X s₁ hX)) ∧
    ((composeGraph G₁ X G₂ s₂).precondition (composeStart X s₁ hX)).Productive :=
  ⟨(composeGraph G₁ X G₂ s₂).isPreconditioned_precondition _,
    (composeGraph G₁ X G₂ s₂).productive_precondition _ fun R _ =>
      composeGraph_productive G₁ X G₂ s₂ hp₁ hp₂ R⟩

omit [DecidableEq V₁] in
/-- A rule reachable from a rule `R₀` of `G₁` that does not reach a rule `X` is not `X`. -/
theorem ne_of_reach_of_not_reach {R₀ : V₁} (hR₀ : ¬ G₁.Reach R₀ X) {S : V₁}
    (hS : G₁.Reach R₀ S) : S ≠ X := by
  rintro rfl
  exact hR₀ hS

/-- The embedding of the rules reachable from a rule `R₀` of `G₁` not reaching the substituted rule
`X` into the composition. -/
def composeLeftEmbed {R₀ : V₁} (hR₀ : ¬ G₁.Reach R₀ X) (u : {S : V₁ // S ∈ G₁.reachSet R₀}) :
    {R : V₁ // R ≠ X} ⊕ V₂ :=
  Sum.inl ⟨u.1, ne_of_reach_of_not_reach G₁ X hR₀ (G₁.mem_reachSet.1 u.2)⟩

/-- A production of a rule reachable from `R₀` (not reaching `X`) references in the composition
only images of rules reachable from `R₀`. -/
theorem exists_of_composeLeftEmbed_mult_ne_zero {R₀ : V₁} (hR₀ : ¬ G₁.Reach R₀ X)
    (u : {S : V₁ // S ∈ G₁.reachSet R₀}) (p : (G₁.precondition R₀).Production u)
    (T : {R : V₁ // R ≠ X} ⊕ V₂)
    (h : (composeGraph G₁ X G₂ s₂).mult (composeLeftEmbed G₁ X hR₀ u) p T ≠ 0) :
    ∃ v, composeLeftEmbed G₁ X hR₀ v = T := by
  rcases T with S | S
  · refine ⟨⟨S.1, G₁.mem_reachSet.2
      (G₁.reach_of_reach_of_mult_ne_zero (G₁.mem_reachSet.1 u.2) p h)⟩, rfl⟩
  · exfalso
    change (if S = s₂ then G₁.mult u.1 p X else 0) ≠ 0 at h
    by_cases hS : S = s₂
    · rw [if_pos hS] at h
      exact hR₀ (G₁.reach_of_reach_of_mult_ne_zero (G₁.mem_reachSet.1 u.2) p h)
    · exact h (if_neg hS)

omit [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] in
/-- The embedding of the rules reachable from a rule `R₀` of `G₁` not reaching the substituted rule
`X` into the composition is injective. -/
theorem composeLeftEmbed_injective {R₀ : V₁} (hR₀ : ¬ G₁.Reach R₀ X) :
    Function.Injective (composeLeftEmbed (V₂ := V₂) G₁ X hR₀) := by
  intro u v h
  simp only [composeLeftEmbed, Sum.inl.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- **A rule of `G₁` not reaching the substituted rule `X` agrees with its copy in the
composition.** -/
noncomputable def composeAgreementLeft (R₀ : V₁) (h : R₀ ≠ X) (hR₀ : ¬ G₁.Reach R₀ X) :
    G₁.ReachAgreement (composeGraph G₁ X G₂ s₂) R₀ (Sum.inl ⟨R₀, h⟩) :=
  (G₁.preconditionAgreement R₀ (G₁.reachStart R₀)).trans
    (ReachAgreement.ofEmbedding (G := G₁.precondition R₀) (G' := composeGraph G₁ X G₂ s₂)
      (composeLeftEmbed G₁ X hR₀) (fun _ => Equiv.refl _) (composeLeftEmbed_injective G₁ X hR₀)
      (fun _ _ _ => rfl)
      (fun u p T h => exists_of_composeLeftEmbed_mult_ne_zero G₁ X G₂ s₂ hR₀ u p T h)
      (fun _ _ => rfl) (G₁.reachStart R₀))

open scoped BigOperators in
/-- **An agreement read back and then forward along a second agreement from the same root**
sends the image of a root production under the first to its image under the second. -/
theorem ReachAgreement.rootEquiv_symm_trans {V : Type*} [Fintype V] {V' : Type*} [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {R₀ : V} {R₀' : V'} {W : Type*} [Fintype W] {H : PricedGrammars.Skeleton W}
    {u : W} (a : H.ReachAgreement G u R₀) (a' : H.ReachAgreement G' u R₀') (p : H.Production u) :
    ((a.symm.trans a').rootEquiv : G.Production R₀ → G'.Production R₀') ((a.rootEquiv : H.Production
        u → G.Production R₀) p)
    = (a'.rootEquiv : H.Production u → G'.Production R₀') p := by
  have hρ : a.ruleEquiv.symm (G.reachRoot R₀) = H.reachRoot u := by
    rw [Equiv.symm_apply_eq]
    exact (Subtype.ext a.ruleEquiv_root).symm
  have key : ∀ (ρ : {S : W // H.Reach u S}), ρ = H.reachRoot u →
      ∀ c : G.Production (a.ruleEquiv ρ).1, c ≍ a.productionEquiv (H.reachRoot u) p →
        a'.productionEquiv ρ ((a.productionEquiv ρ).symm c) ≍ a'.productionEquiv (H.reachRoot u) p
            := by
    rintro ρ rfl c hc
    rw [eq_of_heq hc, Equiv.symm_apply_apply]
  apply eq_of_heq
  simp only [rootEquiv, ReachAgreement.trans, ReachAgreement.symm, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.cast_apply]
  refine (cast_heq _ _).trans (HEq.trans (key _ hρ _ ?_) (cast_heq _ _).symm)
  exact (cast_heq _ _).trans (cast_heq _ _)

end Composition

end Skeleton

end PricedGrammars
