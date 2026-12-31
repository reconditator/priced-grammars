/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Classical.Computability.LocalRecursion

/-!
# Which rules the start reaches, on a computable presentation

On a family of countable skeletons with a computable presentation, the triples of a parameter
`a`, a start rule `s` and a rule `R` that `s` reaches in `G a` form a recursively enumerable
predicate: a machine lists the rules reached in at most `n` reference steps, for `n = 0, 1, …`,
and halts when `R` appears. The preconditioned skeleton at `s` keeps every reference of every
reached rule, so preconditioning changes the rule set only; that rule set is what this module
reads.

## Main results

* `CountableSkeleton.ComputablePresentation.refs_iff_mem_flatten`: on a computable presentation,
  `R` references `S` in `G a` exactly when `S` lies on one of the reference lists of `R`.
* `CountableSkeleton.ComputablePresentation.rePred_reach`: "`s` reaches `R` in `G a`" is a
  recursively enumerable predicate of the triple `(a, s, R)`, on every computable presentation.
* `CountableSkeleton.mapDomain_precondition_mult`: on any countable skeleton, at a rule reached
  from `s`, the references of a production in the preconditioned skeleton, read back on the
  ambient rules, are its references in the skeleton.

## Modeling decisions

* Reachability is the library's `CountableSkeleton.Reach`, the reflexive-transitive closure of
  the references, and the preconditioned skeleton is `CountableSkeleton.precondition`, whose rules
  are the subtype of the rules reached from `s`.
* The presentation is `CountableSkeleton.ComputablePresentation`: finitely many productions at
  every rule, each read as its list of references, computable jointly in the parameter and the
  rule. The start is an argument of the predicate, so the statement is uniform in the start.

## Scope

* `rePred_reach` is one-sided: it says that reaching is semi-decidable, not that it is
  decidable. That no machine decides it uniformly in the parameter on the target chains is
  `CountableSkeleton.ReachHaltingWitness.not_computablePred_mem_reachSet_targetChain`.
* `mapDomain_precondition_mult` concerns the references of the preconditioned skeleton; the
  preconditioned skeleton's rule type is a subtype that depends on the parameter, and no
  computable presentation of the preconditioned family is formed here.
* Skeletons with infinitely many productions at a rule are in no presented family and are not
  treated.

## Tags

countable skeleton, computable presentation, reachability, recursively enumerable, precondition
-/

@[expose] public section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **Preconditioning keeps the references of a reached rule**: at a rule `R` reached from `s`,
a production's references in the preconditioned skeleton, read back on the ambient rules, are its
references in the skeleton, since every rule it references is reached from `s` too. -/
theorem mapDomain_precondition_mult (G : CountableSkeleton V) (s : V)
    (R : {R : V // G.Reach s R}) (p : (G.precondition s).Production R) :
    ((G.precondition s).mult R p).mapDomain Subtype.val = G.mult R.1 p := by
  ext S
  by_cases hS : G.Reach s S
  · rw [show S = (⟨S, hS⟩ : {R : V // G.Reach s R}).1 from rfl,
      Finsupp.mapDomain_apply Subtype.val_injective]
    exact precondition_mult_apply G s R p ⟨S, hS⟩
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨T, rfl⟩; exact hS T.2)]
    by_contra h
    exact hS (R.2.tail ⟨p, Ne.symm h⟩)

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

/-- On a computable presentation, `R` references `S` in `G a` exactly when `S` lies on one of
the reference lists of `R`. -/
theorem refs_iff_mem_flatten (P : ComputablePresentation G) (a : α) (R S : V) :
    (G a).Refs R S ↔ S ∈ (P.refLists a R).flatten := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨P.prodRefList a R p, List.get_mem _ _, (P.mult_ne_zero_iff p S).1 hp⟩
  · rintro ⟨L, hL, hS⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hL
    refine ⟨(P.prodEquiv a R).symm i, (P.mult_ne_zero_iff _ S).2 ?_⟩
    rwa [prodRefList, Equiv.apply_symm_apply]

open Computable in
/-- **Reaching is semi-decidable** on a computable presentation, uniformly in the parameter and
the start: the triples of a parameter `a`, a start `s` and a rule `R` that `s` reaches in `G a`
form a recursively enumerable predicate. -/
theorem rePred_reach (P : ComputablePresentation G) :
    REPred fun q : α × V × V ↦ (G q.1).Reach q.2.1 q.2.2 := by
  classical
  let step : α → List V → List V := fun a L ↦ L ++ L.flatMap fun T ↦ (P.refLists a T).flatten
  let st : α → V → ℕ → List V := fun a s n ↦
    Nat.rec (motive := fun _ ↦ List V) [s] (fun _ L ↦ step a L) n
  have hst : ∀ a s n, st a s (n + 1) = step a (st a s n) := fun _ _ _ ↦ rfl
  have hmem : ∀ a s R, (G a).Reach s R ↔ ∃ n, R ∈ st a s n := by
    intro a s R
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, List.mem_singleton_self s⟩
      | tail _ hTR ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n + 1, ?_⟩
        rw [hst]
        exact List.mem_append_right _
          (List.mem_flatMap.2 ⟨_, hn, (P.refs_iff_mem_flatten a _ _).1 hTR⟩)
    · rintro ⟨n, hn⟩
      induction n generalizing R with
      | zero =>
        rw [List.mem_singleton.1 hn]
        exact Relation.ReflTransGen.refl
      | succ n ih =>
        rw [hst] at hn
        rcases List.mem_append.1 hn with h | h
        · exact ih R h
        · obtain ⟨T, hT, hTR⟩ := List.mem_flatMap.1 h
          exact (ih T hT).tail ((P.refs_iff_mem_flatten a T R).2 hTR)
  have hstep : Computable₂ step :=
    (list_append.comp snd (list_flatMap snd ((Primrec.list_flatten.to_comp.comp
      (P.computable_rows.comp (fst.comp fst) snd)).to₂))).to₂
  have hcomp : Computable fun q : (α × V × V) × ℕ ↦ st q.1.1 q.1.2.1 q.2 :=
    nat_rec snd (list_cons.comp (fst.comp (snd.comp fst)) (const []))
      (hstep.comp (fst.comp (fst.comp fst)) (snd.comp snd)).to₂
  have hdec : Computable fun q : (α × V × V) × ℕ ↦
      (st q.1.1 q.1.2.1 q.2).any fun T ↦ decide (T = q.1.2.2) :=
    list_any hcomp (Primrec.eq.decide.to_comp.comp snd (snd.comp (snd.comp (fst.comp fst)))).to₂
  have hp : Partrec₂ (fun q n ↦ Part.some ((st q.1 q.2.1 n).any fun T ↦ decide (T = q.2.2)) :
      α × V × V → ℕ →. Bool) := hdec.partrec.to₂
  refine (Partrec.rfind hp).dom_re.of_eq fun q ↦ ?_
  refine Nat.rfind_dom.trans ((hmem q.1 q.2.1 q.2.2).trans ?_).symm
  refine exists_congr fun n ↦ ⟨fun h ↦ ⟨Part.mem_some_iff.2
    (List.any_eq_true.2 ⟨_, h, decide_eq_true rfl⟩).symm, fun _ ↦ trivial⟩, fun h ↦ ?_⟩
  obtain ⟨T, hT, hTe⟩ := List.any_eq_true.1 (Part.mem_some_iff.1 h.1).symm
  rwa [of_decide_eq_true hTe] at hT

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
