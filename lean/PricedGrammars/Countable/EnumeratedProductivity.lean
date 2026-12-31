/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.RefutableProjection

/-!
# Productivity is recursively enumerable on an enumerated presentation

On an enumerated presentation (`CountableSkeleton.EnumeratedPresentation`) a rule may have
infinitely many productions. A finite derivation that shows a rule productive uses finitely many
productions, so it already shows the rule productive in a finite skeleton: at stage `N` keep the
productions numbered at most `N`, and give every number with no production the one reference to
its own rule (a self-loop, which shows nothing productive). These finite skeletons form one
computable presentation over the pairs of a parameter and a stage, where productivity is
recursively enumerable; a rule is productive exactly when it is productive at some stage, so
productivity is recursively enumerable on the enumerated presentation, uniformly in the parameter
and the rule.

## Main definitions

* `CountableSkeleton.EnumeratedPresentation.loopCutSkeleton` — the skeleton at a parameter and a
  stage `N`: the productions numbered at most `N`, a self-loop at every number with no production.
* `CountableSkeleton.EnumeratedPresentation.loopCutPresentation` — its computable presentation
  over the pairs of a parameter and a stage.

## Main results

* `CountableSkeleton.EnumeratedPresentation.isProductive_iff_exists_loopCutSkeleton` — a rule is
  productive exactly when it is productive in the skeleton at some stage.
* `CountableSkeleton.EnumeratedPresentation.rePred_isProductive` — the pairs of a parameter `a`
  and a rule productive in `G a` form a recursively enumerable predicate. No hypothesis on the
  presentation beyond its definition.

## Modeling decisions

* **A self-loop, not a terminal production, in the gaps.** The cut skeleton of
  `CountableSkeleton.EnumeratedPresentation.cutSkeleton` fills a number with no production by a
  production with no reference, which would make every rule productive at every stage; the
  self-loop `R → R` keeps productivity exactly that of the kept productions.

## Scope

* One-sided: only the recursive enumerability of productivity is stated; on the code chains the
  gate is as hard as the halting problem
  (`CountableSkeleton.EnumeratedHaltingWitness.enumerated_codeChain_gate_halting`).
* The productivity of every rule of a skeleton is not treated here.

## Tags

enumerated presentation, productive rule, recursively enumerable, rule cut
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

namespace EnumeratedPresentation

variable {V : Type*} {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-- **The loop cut skeleton** at a parameter and a stage `N`: at every rule the productions are
the numbers `k ≤ N`; the number `k` carries the references of the `k`-th production where there
is one, and otherwise one reference to the rule itself. -/
abbrev loopCutSkeleton (q : α × ℕ) : CountableSkeleton V where
  Production _ := Fin (q.2 + 1)
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R k := if h : (E.enum q.1 (R, k)).isSome then
    (G q.1).mult R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else Finsupp.single R 1

/-- **The computable presentation of the loop cut skeletons**, over the pairs of a parameter and a
stage. -/
def loopCutPresentation : ComputablePresentation E.loopCutSkeleton where
  refLists q R := (List.range (q.2 + 1)).map fun k ↦ (E.enum q.1 (R, k)).getD [R]
  computable_rows := by
    refine Computable.list_map (Primrec.list_range.to_comp.comp
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) ?_
    exact (Computable.option_getD (E.computable_enum.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
      (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
        (Computable.const []))).to₂
  prodEquiv q R := finCongr (by simp)
  mult_eq q R (k : Fin (q.2 + 1)) := by
    change (if h : (E.enum q.1 (R, k)).isSome then
      (G q.1).mult R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else Finsupp.single R 1) = _
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    change _ = (List.map (fun S ↦ Finsupp.single S 1) ((E.enum q.1 (R, (k : ℕ))).getD [R])).sum
    split_ifs with h
    · rw [E.mult_eq, Equiv.apply_symm_apply]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
      simp [hl]
    · have hn : E.enum q.1 (R, (k : ℕ)) = none := Option.not_isSome_iff_eq_none.1 (by simpa using h)
      rw [hn]
      simp

/-- Productivity in the loop cut skeleton rises with the stage. -/
theorem IsProductive.loopCutSkeleton_mono {a : α} {N N' : ℕ} (hN : N ≤ N') {R : V}
    (h : (E.loopCutSkeleton (a, N)).IsProductive R) :
    (E.loopCutSkeleton (a, N')).IsProductive R := by
  induction h with
  | step k _ ih => exact .step (Fin.castLE (by omega) k) ih

/-- A rule productive in the loop cut skeleton at some stage is productive. -/
theorem IsProductive.of_loopCutSkeleton {a : α} {N : ℕ} {R : V}
    (h : (E.loopCutSkeleton (a, N)).IsProductive R) : (G a).IsProductive R := by
  induction h with
  | @step R k _ ih =>
    by_cases hs : (E.enum a (R, k)).isSome
    · refine .step ((E.prodEquiv a R).symm ⟨k, hs⟩) fun S hS ↦ ih S ?_
      simpa [hs] using hS
    · exact ih R (by simp [hs])

/-- A productive rule is productive in the loop cut skeleton at some stage. -/
theorem exists_isProductive_loopCutSkeleton {a : α} {R : V} (h : (G a).IsProductive R) :
    ∃ N, (E.loopCutSkeleton (a, N)).IsProductive R := by
  classical
  induction h with
  | @step R p _ ih =>
    choose! Nf hNf using ih
    set k : ℕ := (E.prodEquiv a R p : ℕ) with hk
    refine ⟨max k (((G a).mult R p).support.sup Nf), .step ⟨k, by omega⟩ fun S hS ↦ ?_⟩
    have hsome : (E.enum a (R, k)).isSome := (E.prodEquiv a R p).2
    have hmult : (E.loopCutSkeleton (a, max k (((G a).mult R p).support.sup Nf))).mult R
        ⟨k, by omega⟩ = (G a).mult R p := by
      simp only [dif_pos hsome]
      congr 1
      exact (E.prodEquiv a R).symm_apply_apply p
    rw [hmult] at hS
    exact IsProductive.loopCutSkeleton_mono E
      ((Finset.le_sup (Finsupp.mem_support_iff.2 hS)).trans (le_max_right _ _)) (hNf S hS)

/-- **A rule is productive exactly when it is productive in the loop cut skeleton at some
stage.** -/
theorem isProductive_iff_exists_loopCutSkeleton (a : α) (R : V) :
    (G a).IsProductive R ↔ ∃ N, (E.loopCutSkeleton (a, N)).IsProductive R :=
  ⟨E.exists_isProductive_loopCutSkeleton, fun ⟨_, h⟩ ↦ IsProductive.of_loopCutSkeleton E h⟩

/-- **Productivity is recursively enumerable on an enumerated presentation**, uniformly in the
parameter: the pairs of a parameter `a` and a rule productive in `G a` are recursively
enumerable, even where a rule has infinitely many productions. -/
theorem rePred_isProductive (E : EnumeratedPresentation G) :
    REPred fun q : α × V ↦ (G q.1).IsProductive q.2 := by
  have h := ComputablePresentation.rePred_isProductive E.loopCutPresentation
  have h' : REPred fun x : (α × V) × ℕ ↦ (E.loopCutSkeleton (x.1.1, x.2)).IsProductive x.1.2 :=
    h.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))
  exact (REPred.exists_of_prod (p := fun q N ↦ (E.loopCutSkeleton (q.1, N)).IsProductive q.2)
    h').of_eq fun q ↦ (E.isProductive_iff_exists_loopCutSkeleton q.1 q.2).symm

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
