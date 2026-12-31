/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.UnitEliminationChains
import Mathlib.Data.Set.Finite.List
import PricedGrammars.StructureChange.InlineCarriedLaw
import PricedGrammars.StructureChange.UnitEliminationChainRun

/-!
# Unit-production elimination: the order of the inlinings does not matter

Unit-production elimination inlines, one at a time and in any order, the marked one-reference
productions of the current skeleton, until none is left. Every production of a reached skeleton
contracts a chain of productions of the starting grammar `G`. Read on the chains, the end is
determined by `G` and its marks alone: the productions of a rule `R` in an end skeleton are, one
for one, the chains that start at `R`, follow marked productions from the rule each one references,
and close at an unmarked production. So two complete runs end in skeletons that agree up to the
names of the productions.

The chains also count the steps. A step uses up the marked chain that its production contracts, and
no later production contracts it again; so a run has at most as many steps as there are chains of
marked productions, and there are finitely many when the unit relation has no cycle.

## Main definitions

* `Skeleton.IsUnitChain G U R l` — `l` is a chain of `G` from `R`: a nonempty list of productions
  whose first is a production of `R`, each production but the last is marked, and each one stands
  at a rule that the one before references.
* `Skeleton.completeUnitChains G U R` — the chains from `R` that end at an unmarked production.
* `Skeleton.markedUnitChains G U` — the chains, from any rule, all of whose productions are marked.

## Main results

* `Skeleton.unitElimChain_run_isUnitChain` — with one-reference marks, every production of a reached
  skeleton at `R` contracts a chain from `R`.
* `Skeleton.unitElimChain_end_bijOn` — with one-reference marks, at a reached state without marks,
  the productions of `R` correspond one for one to the complete chains from `R`.
* `Skeleton.unitElimChain_end_exists_equiv`, `Skeleton.unitElim_end_exists_equiv` — with
  one-reference marks, any two reached states without marks agree up to the names of their
  productions: the same surcharges, the same references and, with chains, the same chains.
* `Skeleton.unitElim_run_length_le_encard` — with one-reference marks, a run of `n` steps has `n`
  at most the number of marked chains.
* `Skeleton.finite_markedUnitChains` — with an acyclic unit relation the marked chains are finitely
  many.
* `Skeleton.unitElim_run_length_le_ncard` — so then `n` is at most a finite number read on `G`.

## Modeling decisions

* **A chain is a list of named productions** `Σ R, G.Production R`. The chain a production of the
  current skeleton contracts is `ProdChain.toList` of the chain carried by the run.
* **"Up to the names of the productions"** is a bijection between the productions of each rule that
  keeps the surcharge and the number of references to every rule. The rules are those of `G`
  throughout, since a step keeps every rule.
* **A chain is counted once.** A marked chain is a nonempty list, so it determines the rule it
  starts from; counting lists counts the pairs of a rule and a chain from it.
* **Acyclicity is asked only of the finite count.** Two complete runs agree whether or not the unit
  relation has a cycle, at rules the start does not reach as well as at those it reaches.

## Scope

The bound counts the steps of a run from above; no least number is given here, and the lengths of
two complete runs are not compared. The tree maps of two runs are not compared either.

## Tags

unit production, inlining, chain, confluence, number of steps
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V]

/-! ### Chains of productions from a rule -/

/-- **A chain of `G` from `R`** under the marks `U`: one production of `R`, or a marked production
of `R` followed by a chain from a rule it references. -/
inductive IsUnitChain (G : Skeleton V) (U : Set (Σ R : V, G.Production R)) :
    V → List (Σ R : V, G.Production R) → Prop
  /-- A single production of `R` is a chain from `R`. -/
  | single {R : V} (p : G.Production R) : IsUnitChain G U R [⟨R, p⟩]
  /-- A marked production of `R` followed by a chain from a rule it references. -/
  | cons {R X : V} {p : G.Production R} {l : List (Σ R : V, G.Production R)}
      (hp : (⟨R, p⟩ : Σ R', G.Production R') ∈ U) (hX : G.mult R p X ≠ 0)
      (hl : IsUnitChain G U X l) : IsUnitChain G U R (⟨R, p⟩ :: l)

/-- **The complete chains from `R`**: the chains from `R` whose last production is not marked. -/
def completeUnitChains (G : Skeleton V) (U : Set (Σ R : V, G.Production R)) (R : V) :
    Set (List (Σ R : V, G.Production R)) :=
  {l | IsUnitChain G U R l ∧ ∀ e ∈ l.getLast?, e ∉ U}

/-- **The marked chains**: the chains, from any rule, all of whose productions are marked. -/
def markedUnitChains (G : Skeleton V) (U : Set (Σ R : V, G.Production R)) :
    Set (List (Σ R : V, G.Production R)) :=
  {l | (∃ R, IsUnitChain G U R l) ∧ ∀ e ∈ l, e ∈ U}

variable {G : Skeleton V} {U : Set (Σ R : V, G.Production R)}

theorem IsUnitChain.ne_nil {R : V} {l : List (Σ R : V, G.Production R)}
    (h : IsUnitChain G U R l) : l ≠ [] := by
  cases h <;> exact List.cons_ne_nil _ _

/-- A chain from `R` begins with a production of `R`, which ends it or is marked and followed by a
chain from a rule it references. -/
theorem isUnitChain_cons_iff {R : V} {e : Σ R : V, G.Production R}
    {l : List (Σ R : V, G.Production R)} :
    IsUnitChain G U R (e :: l) ↔ e.1 = R ∧
      (l = [] ∨ e ∈ U ∧ ∃ X, G.mult e.1 e.2 X ≠ 0 ∧ IsUnitChain G U X l) := by
  constructor
  · intro h
    cases h with
    | single p => exact ⟨rfl, .inl rfl⟩
    | cons hp hX hl => exact ⟨rfl, .inr ⟨hp, _, hX, hl⟩⟩
  · obtain ⟨S, p⟩ := e
    rintro ⟨rfl, rfl | ⟨hp, X, hX, hl⟩⟩
    · exact .single p
    · exact .cons hp hX hl

/-- Two chains join when the last production of the first is marked and references the rule from
which the second starts. -/
theorem IsUnitChain.append {R X : V} {l l' : List (Σ R : V, G.Production R)}
    {f : Σ R : V, G.Production R} (h : IsUnitChain G U R (l ++ [f])) (hf : f ∈ U)
    (hX : G.mult f.1 f.2 X ≠ 0) (h' : IsUnitChain G U X l') :
    IsUnitChain G U R ((l ++ [f]) ++ l') := by
  induction l generalizing R with
  | nil => exact isUnitChain_cons_iff.2 ⟨(isUnitChain_cons_iff.1 h).1, .inr ⟨hf, X, hX, h'⟩⟩
  | cons e l ih =>
    obtain ⟨he, h0 | ⟨hU, Y, hY, hl⟩⟩ := isUnitChain_cons_iff.1 h
    · exact absurd h0 (by simp)
    · exact isUnitChain_cons_iff.2 ⟨he, .inr ⟨hU, Y, hY, ih hl⟩⟩

/-- When a chain is cut after a production `f` that references no rule but `X`, and productions are
left after the cut, these are a chain from `X` and `f` is marked. -/
theorem IsUnitChain.of_append {R X : V} {l l' : List (Σ R : V, G.Production R)}
    {f : Σ R : V, G.Production R} (h : IsUnitChain G U R ((l ++ [f]) ++ l')) (hl' : l' ≠ [])
    (hX : ∀ Y, G.mult f.1 f.2 Y ≠ 0 → Y = X) : f ∈ U ∧ IsUnitChain G U X l' := by
  induction l generalizing R with
  | nil =>
    obtain ⟨-, h0 | ⟨hU, Y, hY, hl⟩⟩ := isUnitChain_cons_iff.1 h
    · exact absurd h0 hl'
    · exact ⟨hU, hX Y hY ▸ hl⟩
  | cons e l ih =>
    obtain ⟨-, h0 | ⟨-, Y, -, hl⟩⟩ := isUnitChain_cons_iff.1 h
    · exact absurd h0 (by simp)
    · exact ih hl

/-- The productions of a chain before its last one are marked. -/
theorem IsUnitChain.mem_of_append {R : V} {l l' : List (Σ R : V, G.Production R)}
    (h : IsUnitChain G U R (l ++ l')) (hl' : l' ≠ []) : ∀ e ∈ l, e ∈ U := by
  induction l generalizing R with
  | nil => exact fun _ he => absurd he List.not_mem_nil
  | cons a l ih =>
    intro e he
    obtain ⟨-, h0 | ⟨hU, Y, -, hl⟩⟩ := isUnitChain_cons_iff.1 h
    · exact absurd (List.append_eq_nil_iff.1 h0).2 hl'
    · rcases List.mem_cons.1 he with rfl | he
      · exact hU
      · exact ih hl e he

theorem ProdChain.toList_eq_init_append (c : G.ProdChain) : c.toList = c.init ++ [c.last] := rfl

/-- A chain of productions is determined by its list. -/
theorem ProdChain.toList_injective :
    Function.Injective (ProdChain.toList : G.ProdChain → List (Σ R : V, G.Production R)) := by
  rintro ⟨i, l⟩ ⟨i', l'⟩ h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  obtain rfl : i = i' := h1
  obtain rfl : l = l' := (List.cons.inj h2).1
  rfl

/-! ### The marked chains are finitely many when the unit relation is acyclic -/

/-- The rules along a chain from `R` after the first lie strictly below `R` in the unit relation. -/
theorem IsUnitChain.transGen_of_mem_tail {R : V} {l : List (Σ R : V, G.Production R)}
    (h : IsUnitChain G U R l) :
    ∀ e ∈ l.tail, Relation.TransGen (UnitRel G U) R e.1 := by
  induction h with
  | single p => exact fun _ he => absurd he List.not_mem_nil
  | @cons R X p l hp hX hl ih =>
    intro e he
    have hRX : UnitRel G U R X := ⟨p, hp, hX⟩
    cases hl with
    | single q =>
      rw [List.mem_singleton.1 he]
      exact .single hRX
    | cons hq hY hl' =>
      rcases List.mem_cons.1 he with rfl | he
      · exact .single hRX
      · exact Relation.TransGen.head hRX (ih e he)

/-- **With an acyclic unit relation the marked chains are finitely many**: no chain passes a rule
twice. -/
theorem finite_markedUnitChains (G : Skeleton V) (U : Set (Σ R : V, G.Production R))
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) :
    (markedUnitChains G U).Finite := by
  have hnodup : ∀ {R : V} {l : List (Σ R : V, G.Production R)}, IsUnitChain G U R l →
      (l.map Sigma.fst).Nodup := by
    intro R l h
    induction h with
    | single p => exact List.nodup_singleton _
    | @cons R X p l hp hX hl ih =>
      refine List.nodup_cons.2 ⟨fun hmem => ?_, ih⟩
      obtain ⟨e, he, heR⟩ := List.mem_map.1 hmem
      have h := (IsUnitChain.cons hp hX hl).transGen_of_mem_tail e he
      rw [heR] at h
      exact hacyc _ h
  refine (List.finite_length_le (Σ R : V, G.Production R) (Fintype.card V)).subset ?_
  rintro l ⟨⟨R, h⟩, -⟩
  have := (hnodup h).length_le_card
  rwa [List.length_map] at this

/-! ### What the chains of a run are -/

variable [DecidableEq V]

/-- **Every production of a reached skeleton contracts a chain from its rule**, when the marks are
one-reference productions. -/
theorem unitElimChain_run_isUnitChain (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (e : y.1.1.Production R), IsUnitChain G U R (y.2 R e).toList := by
  intro y hy
  induction hy with
  | refl => exact fun R p => .single p
  | @tail x y hx hst ih =>
    have hinv := unitElimChain_run_invariant G s U hU x hx
    obtain ⟨ι, hι, rfl⟩ := hst
    intro R e
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
    · exact ih R q
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
      obtain rfl := eq_of_heq h
      obtain ⟨-, p2, -, p4⟩ := hinv ι.rule ι.prod
      change IsUnitChain G U ι.rule (ι.stepChains x.2 ι.rule (ι.liftedProduction z)).toList
      rw [ι.stepChains_liftedProduction, ProdChain.toList_append]
      refine (ih ι.rule ι.prod).append (p2.1 hι) ?_ (ih ι.target z)
      exact (p4 ι.target).symm.trans_ne (Fin.pos ι.ref).ne'

/-- **One step moves the initial segments.** Let the step inline the production `p` of `R₀` at a
reference to `X`, and let `l` be a list of productions of `G`. The chain of a production of the new
skeleton is an initial segment of `l` exactly when the production is a kept one whose chain was an
initial segment of `l`, or is lifted from a production `z` of `X` such that the chain of `p`
followed by that of `z` is an initial segment of `l`. -/
theorem stepChains_isPrefix_iff {s : V} (x : UnitElimChainState G s) (ι : x.1.1.InlineSite)
    {R : V} (e : ι.graph.Production R) (l : List (Σ R : V, G.Production R)) :
    (ι.stepChains x.2 R e).toList <+: l ↔
      (∃ (q : x.1.1.Production R)
        (hq : (⟨R, q⟩ : Σ R', x.1.1.Production R') ≠ ⟨ι.rule, ι.prod⟩),
        e = ι.baseProduction q hq ∧ (x.2 R q).toList <+: l) ∨
      ∃ z : x.1.1.Production ι.target,
        (⟨R, e⟩ : Σ R', ι.graph.Production R') = ⟨ι.rule, ι.liftedProduction z⟩ ∧
          (x.2 ι.rule ι.prod).toList ++ (x.2 ι.target z).toList <+: l := by
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨z, hz⟩
  · constructor
    · exact fun h => .inl ⟨q, hq, rfl, h⟩
    · rintro (⟨q', hq', he, h⟩ | ⟨z, hz, -⟩)
      · obtain rfl := ι.baseProduction_injective hq hq' he
        exact h
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
        exact absurd (eq_of_heq h) (ι.baseProduction_ne_liftedProduction hq z)
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
    obtain rfl := eq_of_heq h
    rw [ι.stepChains_liftedProduction, ProdChain.toList_append]
    constructor
    · exact fun h => .inr ⟨z, rfl, h⟩
    · rintro (⟨q', hq', he, -⟩ | ⟨z', hz', h⟩)
      · exact absurd he.symm (ι.baseProduction_ne_liftedProduction hq' z)
      · obtain ⟨-, h'⟩ := Sigma.mk.inj_iff.1 hz'
        rwa [ι.liftedProduction_injective (eq_of_heq h')]

/-- **At most one production of each rule of a reached skeleton contracts an initial segment** of a
given list. -/
theorem unitElimChain_run_prefix_unique (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V) (l : List (Σ R : V, G.Production R)) (e e' : y.1.1.Production R),
        (y.2 R e).toList <+: l → (y.2 R e').toList <+: l → e = e' := by
  intro y hy
  induction hy with
  | refl =>
    rintro R l p p' ⟨t, rfl⟩ ⟨t', h⟩
    have h1 : (⟨R, p'⟩ : Σ R', G.Production R') = ⟨R, p⟩ := (List.cons.inj h).1
    exact (eq_of_heq (Sigma.mk.inj_iff.1 h1).2).symm
  | @tail x y hx hst ih =>
    obtain ⟨ι, hι, rfl⟩ := hst
    intro R l e e' he he'
    rcases (stepChains_isPrefix_iff x ι e l).1 he with ⟨q, hq, rfl, h⟩ | ⟨z, hz, h⟩ <;>
      rcases (stepChains_isPrefix_iff x ι e' l).1 he' with ⟨q', hq', rfl, h'⟩ | ⟨z', hz', h'⟩
    · obtain rfl := ih R l q q' h h'
      rfl
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hz'
      exact absurd (congrArg _ (ih _ l q ι.prod h ((List.prefix_append _ _).trans h'))) hq
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hz
      exact absurd (congrArg _ (ih _ l q' ι.prod h' ((List.prefix_append _ _).trans h))) hq'
    · obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 hz
      obtain ⟨-, hz'⟩ := Sigma.mk.inj_iff.1 hz'
      obtain rfl := eq_of_heq hz
      obtain rfl := eq_of_heq hz'
      obtain ⟨t, rfl⟩ := h
      rw [List.append_assoc, List.prefix_append_right_inj] at h'
      rw [ih ι.target _ z z' (List.prefix_append _ _) h']

/-- **Every complete chain keeps an initial segment**: at a reached state, some production of `R`
contracts an initial segment of any given complete chain from `R`, when the marks are
one-reference productions. -/
theorem unitElimChain_run_exists_prefix (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) :
    ∀ y : UnitElimChainState G s,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y →
      ∀ (R : V), ∀ l ∈ completeUnitChains G U R,
        ∃ e : y.1.1.Production R, (y.2 R e).toList <+: l := by
  intro y hy
  induction hy with
  | refl =>
    rintro R l ⟨h, -⟩
    cases h with
    | single p => exact ⟨p, List.prefix_rfl⟩
    | cons hp _ _ => exact ⟨_, List.prefix_append [_] _⟩
  | @tail x y hx hst ih =>
    have hinv := unitElimChain_run_invariant G s U hU x hx
    obtain ⟨ι, hι, rfl⟩ := hst
    rintro R l hl
    obtain ⟨q, hq⟩ := ih R l hl
    by_cases hne : (⟨R, q⟩ : Σ R', x.1.1.Production R') = ⟨ι.rule, ι.prod⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hne
      obtain rfl := eq_of_heq h
      obtain ⟨-, p2, -, p4⟩ := hinv ι.rule ι.prod
      have hlast : (x.2 ι.rule ι.prod).last ∈ U := p2.1 hι
      obtain ⟨t, rfl⟩ := hq
      have ht : t ≠ [] := by
        rintro rfl
        exact hl.2 (x.2 ι.rule ι.prod).last
          (by simp [ProdChain.toList_eq_init_append]) hlast
      have hone : ∑ S, x.1.1.mult ι.rule ι.prod S = 1 := by
        simp only [p4]
        exact hU _ hlast
      have hX : ∀ Y, G.mult (x.2 ι.rule ι.prod).last.1 (x.2 ι.rule ι.prod).last.2 Y ≠ 0 →
          Y = ι.target := by
        intro Y hY
        by_contra hYX
        have h0 := (p4 Y).symm
        rw [ι.mult_prod_of_sum_eq_one hone, if_neg (Ne.symm hYX)] at h0
        exact hY h0
      have hc := hl.1.of_append ht hX
      have hct : t ∈ completeUnitChains G U ι.target :=
        ⟨hc.2, fun e he => hl.2 e (by rw [List.getLast?_append_of_ne_nil _ ht]; exact he)⟩
      obtain ⟨z, hz⟩ := ih ι.target t hct
      exact ⟨ι.liftedProduction z, (stepChains_isPrefix_iff x ι _ _).2
        (.inr ⟨z, rfl, (List.prefix_append_right_inj _).2 hz⟩)⟩
    · exact ⟨ι.baseProduction q hne, hq⟩

/-! ### The end skeleton -/

/-- **The end skeleton is read on `G`**: with one-reference marks, at a reached state without marks,
the productions of `R` correspond one for one to the complete chains from `R`, each to the chain it
contracts. -/
theorem unitElimChain_end_bijOn (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (y : UnitElimChainState G s)
    (hy : Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y)
    (hend : y.1.2.1 = ∅) (R : V) :
    Set.BijOn (fun e : y.1.1.Production R => (y.2 R e).toList) Set.univ
      (completeUnitChains G U R) := by
  have hinv := unitElimChain_run_invariant G s U hU y hy
  have hlast : ∀ e : y.1.1.Production R, (y.2 R e).last ∉ U := fun e he => by
    have h := (hinv R e).2.1.2 he
    rw [hend] at h
    exact h
  refine ⟨fun e _ => ⟨unitElimChain_run_isUnitChain G s U hU y hy R e, fun f hf => ?_⟩,
    fun e _ e' _ h => unitElimChain_run_prefix_unique G s U y hy R _ e e' List.prefix_rfl
      (by rw [show (y.2 R e).toList = (y.2 R e').toList from h]), fun l hl => ?_⟩
  · change f ∈ (y.2 R e).toList.getLast? at hf
    rw [ProdChain.toList_eq_init_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.mem_some_iff] at hf
    exact hf ▸ hlast e
  · obtain ⟨e, t, rfl⟩ := unitElimChain_run_exists_prefix G s U hU y hy R l hl
    refine ⟨e, Set.mem_univ _, ?_⟩
    by_contra hne
    have ht : t ≠ [] := fun h => hne (by simp [h])
    exact hlast e (hl.1.mem_of_append ht _ (by simp [ProdChain.toList_eq_init_append]))

/-- **Two complete runs end in the same skeleton up to names, chains included**: with
one-reference marks, between the productions of any two reached states without marks there is a
bijection, rule by rule, that keeps the chain, the surcharge and the references of every
production. -/
theorem unitElimChain_end_exists_equiv (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (y y' : UnitElimChainState G s)
    (hy : Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y)
    (hy' : Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) y')
    (hend : y.1.2.1 = ∅) (hend' : y'.1.2.1 = ∅) :
    ∃ σ : ∀ R : V, y.1.1.Production R ≃ y'.1.1.Production R,
      ∀ (R : V) (e : y.1.1.Production R), y'.2 R (σ R e) = y.2 R e ∧
        y'.1.1.cost R (σ R e) = y.1.1.cost R e ∧
        ∀ S : V, y'.1.1.mult R (σ R e) S = y.1.1.mult R e S := by
  have h := unitElimChain_end_bijOn G s U hU y hy hend
  have h' := unitElimChain_end_bijOn G s U hU y' hy' hend'
  have hinv := unitElimChain_run_invariant G s U hU y hy
  have hinv' := unitElimChain_run_invariant G s U hU y' hy'
  have hex : ∀ (R : V) (e : y.1.1.Production R), ∃ e' : y'.1.1.Production R,
      y'.2 R e' = y.2 R e := fun R e => by
    obtain ⟨e', -, he'⟩ := (h' R).surjOn ((h R).mapsTo (Set.mem_univ e))
    exact ⟨e', ProdChain.toList_injective he'⟩
  choose σ hσ using hex
  have hbij : ∀ R, Function.Bijective (σ R) := fun R => by
    refine ⟨fun e e₁ he => (h R).injOn (Set.mem_univ _) (Set.mem_univ _) ?_, fun e' => ?_⟩
    · rw [← hσ, ← hσ, he]
    · obtain ⟨e, -, he⟩ := (h R).surjOn ((h' R).mapsTo (Set.mem_univ e'))
      refine ⟨e, (h' R).injOn (Set.mem_univ _) (Set.mem_univ _) ?_⟩
      rw [hσ]
      exact he
  refine ⟨fun R => Equiv.ofBijective (σ R) (hbij R), fun R e => ⟨hσ R e, ?_, fun S => ?_⟩⟩
  · change y'.1.1.cost R (σ R e) = _
    rw [(hinv' R _).2.2.1, (hinv R e).2.2.1]
    change (y'.2 R (σ R e)).sum G.cost = _
    rw [hσ]
    rfl
  · change y'.1.1.mult R (σ R e) S = _
    rw [(hinv' R _).2.2.2, (hinv R e).2.2.2, hσ]

/-- Every state that a run of steps reaches is reached, with some chains, by a run of steps with
chains. -/
theorem exists_unitElimChain_run {s : V} {y : UnitElimState G s}
    (hy : Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y) :
    ∃ c : ∀ R : V, y.1.Production R → G.ProdChain,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) ⟨y, c⟩ := by
  induction hy with
  | refl => exact ⟨_, .refl⟩
  | tail _ hst ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨ι, hι, rfl⟩ := hst
    exact ⟨_, hc.tail ⟨ι, hι, rfl⟩⟩

/-- **Two complete runs end in the same skeleton up to names**: with one-reference marks, between
the productions of any two reached states without marks there is a bijection, rule by rule, that
keeps the surcharge and the references of every production. -/
theorem unitElim_end_exists_equiv (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (y y' : UnitElimState G s)
    (hy : Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y)
    (hy' : Relation.ReflTransGen (UnitElimStep G s) ⟨G, U, id⟩ y')
    (hend : y.2.1 = ∅) (hend' : y'.2.1 = ∅) :
    ∃ σ : ∀ R : V, y.1.Production R ≃ y'.1.Production R,
      ∀ (R : V) (e : y.1.Production R), y'.1.cost R (σ R e) = y.1.cost R e ∧
        ∀ S : V, y'.1.mult R (σ R e) S = y.1.mult R e S := by
  obtain ⟨c, hc⟩ := exists_unitElimChain_run hy
  obtain ⟨c', hc'⟩ := exists_unitElimChain_run hy'
  obtain ⟨σ, hσ⟩ := unitElimChain_end_exists_equiv G s U hU ⟨y, c⟩ ⟨y', c'⟩ hc hc' hend hend'
  exact ⟨σ, fun R e => (hσ R e).2⟩

/-! ### The number of steps -/

/-- The marked chains with an initial segment among the chains of a state. -/
def openUnitChains (U : Set (Σ R : V, G.Production R)) {s : V} (x : UnitElimChainState G s) :
    Set (List (Σ R : V, G.Production R)) :=
  {l | l ∈ markedUnitChains G U ∧ ∃ (R : V) (e : x.1.1.Production R), (x.2 R e).toList <+: l}

/-- **A step uses up a marked chain**: with one-reference marks, at a reached state, some marked
chain, that of the inlined production, had an initial segment among the chains of the state, and has
none after the step; no other chain gains one. -/
theorem insert_openUnitChains_subset (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) {s : V}
    {x y : UnitElimChainState G s}
    (hx : Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) x)
    (hxy : UnitElimChainStep G s x y) :
    ∃ l ∉ openUnitChains U y, insert l (openUnitChains U y) ⊆ openUnitChains U x := by
  have hinv := unitElimChain_run_invariant G s U hU x hx
  have hch := unitElimChain_run_isUnitChain G s U hU x hx
  obtain ⟨ι, hι, rfl⟩ := hxy
  refine ⟨(x.2 ι.rule ι.prod).toList, ?_, Set.insert_subset ⟨⟨⟨_, hch _ _⟩, ?_⟩, _, _,
    List.prefix_rfl⟩ ?_⟩
  · rintro ⟨-, R, e, he⟩
    rcases (stepChains_isPrefix_iff x ι e _).1 he with ⟨q, hq, rfl, h⟩ | ⟨z, -, t, h⟩
    · have hne := (hch R q).ne_nil
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨t, ht⟩ := h
      have hR : R = ι.rule := by
        have h1 := hch R q
        have h2 := hch ι.rule ι.prod
        rw [← ht] at h2
        rw [hal] at h1 h2
        exact (isUnitChain_cons_iff.1 h1).1.symm.trans (isUnitChain_cons_iff.1 h2).1
      subst hR
      exact hq (congrArg _ (unitElimChain_run_prefix_unique G s U x hx _ _ q ι.prod ⟨t, ht⟩
        List.prefix_rfl))
    · have := congrArg List.length h
      have h0 := List.length_pos_iff.2 (hch ι.target z).ne_nil
      simp only [List.length_append] at this
      omega
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact (hinv ι.rule ι.prod).1 f hf
    · rw [List.mem_singleton.1 hf]
      exact (hinv ι.rule ι.prod).2.1.1 hι
  · rintro l ⟨hl, R, e, he⟩
    rcases (stepChains_isPrefix_iff x ι e _).1 he with ⟨q, hq, rfl, h⟩ | ⟨z, -, h⟩
    · exact ⟨hl, R, q, h⟩
    · exact ⟨hl, _, _, (List.prefix_append _ _).trans h⟩

/-- **A run has at most as many steps as there are marked chains**, when the marks are
one-reference productions: `n` steps need `n` marked chains, the chains the inlined productions
contract. -/
theorem unitElim_run_length_le_encard (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1) (n : ℕ)
    (x : ℕ → UnitElimState G s) (h0 : x 0 = ⟨G, U, id⟩)
    (hx : ∀ i < n, UnitElimStep G s (x i) (x (i + 1))) :
    (n : ℕ∞) ≤ (markedUnitChains G U).encard := by
  have key : ∀ k ≤ n, ∃ c : ∀ R : V, (x k).1.Production R → G.ProdChain,
      Relation.ReflTransGen (UnitElimChainStep G s) (unitElimChainInit G s U) ⟨x k, c⟩ ∧
        (k : ℕ∞) + (openUnitChains U ⟨x k, c⟩).encard ≤ (markedUnitChains G U).encard := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [h0]
      refine ⟨_, .refl, ?_⟩
      rw [Nat.cast_zero, zero_add]
      exact Set.encard_le_encard fun _ h => h.1
    | succ k ih =>
      intro hk
      obtain ⟨c, hc, hle⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨ι, hι, hy⟩ := hx k hk
      rw [hy]
      have hst : UnitElimChainStep G s ⟨x k, c⟩
          ⟨⟨ι.graph, inlineMarks ι (x k).2.1, fun τ => ι.contract ((x k).2.2 τ)⟩,
            ι.stepChains c⟩ := ⟨ι, hι, rfl⟩
      refine ⟨ι.stepChains c, hc.tail hst, le_trans ?_ hle⟩
      obtain ⟨l, hl, hsub⟩ := insert_openUnitChains_subset hU hc hst
      have h1 := Set.encard_le_encard hsub
      rw [Set.encard_insert_of_notMem hl] at h1
      rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1]
      gcongr
  obtain ⟨c, -, hc⟩ := key n le_rfl
  exact le_self_add.trans hc

/-- **The number of steps of unit-production elimination is bounded on `G`**: with one-reference
marks and an acyclic unit relation, a run has at most as many steps as `G` has chains of marked
productions, a finite number (`Skeleton.finite_markedUnitChains`). -/
theorem unitElim_run_length_le_ncard (G : Skeleton V) (s : V)
    (U : Set (Σ R : V, G.Production R)) (hU : ∀ e ∈ U, ∑ S, G.mult e.1 e.2 S = 1)
    (hacyc : ∀ R : V, ¬ Relation.TransGen (UnitRel G U) R R) (n : ℕ)
    (x : ℕ → UnitElimState G s) (h0 : x 0 = ⟨G, U, id⟩)
    (hx : ∀ i < n, UnitElimStep G s (x i) (x (i + 1))) :
    n ≤ (markedUnitChains G U).ncard := by
  have h := unitElim_run_length_le_encard G s U hU n x h0 hx
  rw [← (finite_markedUnitChains G U hacyc).cast_ncard_eq] at h
  exact_mod_cast h

end Skeleton

end PricedGrammars
