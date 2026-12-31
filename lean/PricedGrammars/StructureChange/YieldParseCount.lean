/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.YieldImages
import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.StructureChange.ConstrainedGrammarAdmissible
import PricedGrammars.StructureChange.PairLabelSynchronizer

/-!
# When a word has finitely many parses

A grammar with bodies `β` sends each derivation to its word. A rule lies on a yield-neutral cycle
when it returns to itself along steps whose other references can all yield the empty word. This
module shows that a word has finitely many parses exactly when no rule visited by a parse of it lies
on a yield-neutral cycle, and, for a word in the language of a grammar, exactly when
its parse forest has an acyclic reach.

## Main results

* `PricedGrammars.StructureChange.PairLabelSynchronizer`'s `Skeleton.Body.fill_eq_of_forall_ne` —
  a body whose other positions fill to the empty word fills to the word at the remaining child
  reference.
* `Skeleton.BodyAssignment.YieldNeutralStep.exists_lift`,
  `Skeleton.BodyAssignment.exists_lift_of_transGen` — along yield-neutral steps every derivation
  lifts to a strictly larger one with the same word.
* `Skeleton.BodyAssignment.infinite_stringObs_of_visit` — a derivation visiting a rule on a
  yield-neutral cycle shares its word with infinitely many derivations from its root.
* `Skeleton.BodyAssignment.yieldNeutralStep_of_length_eq` — a child as long as its parent makes
  the step to it yield-neutral.
* `Skeleton.BodyAssignment.nodeCount_le_of_not_onYieldNeutralCycle` — a derivation visiting no
  rule on a yield-neutral cycle has at most `(1 + B)^((|V| − |A|) + (|V| + 1)·|w|)` nodes, `w` its
  word, `B` the total number of references and `A` a set of rules leading to its root by
  yield-neutral steps.
* `Skeleton.BodyAssignment.parseCount_ne_top_iff` — the cycle form, for every grammar with
  bodies.
* `Skeleton.BodyAssignment.productive_parseForest`,
  `Skeleton.BodyAssignment.parseCount_ne_top_iff_isAcyclicBelow` — the parse forest of a word in
  the language of a grammar is productive, and the forest form.

## Modeling decisions

* The number of parses is `BodyAssignment.parseCount`, the cardinality in `ℕ∞` of the parses, so
  "finitely many" is `≠ ⊤`. A rule of a parse is a rule it visits (`Derivation.visitCount`); the
  root of a derivation is visited, leaves included.
* Yield-neutral steps and cycles are `BodyAssignment.YieldNeutralStep` and
  `BodyAssignment.OnYieldNeutralCycle`, read syntactically on the bodies.
* `Derivation.pos_visitCount_node_iff` and `Derivation.visitCount_root_pos` are stated for rule
  types in every universe.

## Scope

* The cycle form holds for every grammar with bodies; no admissibility is assumed.
* The forest form asks a word in the language, a rule type `V : Type` and tokens with
  decidable equality, the setting in which the parse forest is defined.
* The size bound is crude; no sharp bound on the number of parses is claimed.

## Tags

parse count, ambiguity, yield-neutral cycle, pumping, parse forest
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*}

namespace Body

variable {R : V} {p : G.Production R}

end Body

namespace BodyAssignment

variable (β : G.BodyAssignment T)

/-- **A yield-neutral step lifts derivations without changing their word**: along a
yield-neutral step from `X` to `Y`, every derivation from `Y` is the child at the chosen reference
of a larger derivation from `X` with the same yield, the other references holding derivations of the
empty word. -/
theorem YieldNeutralStep.exists_lift {β : G.BodyAssignment T} {X Y : V}
    (h : β.YieldNeutralStep X Y) :
    ∃ φ : G.Derivation Y → G.Derivation X, ∀ σ, β.yield (φ σ) = β.yield σ ∧
      DerivationLaw.nodeCount σ < DerivationLaw.nodeCount (φ σ) := by
  classical
  obtain ⟨p, i, hp⟩ := h
  have hin : ∀ (S : V) (j : Fin (G.mult X p S)), (⟨S, j⟩ : Σ S, Fin (G.mult X p S)) ≠ ⟨Y, i⟩ →
      β.InLanguage S [] := by
    intro S j hne
    obtain ⟨y, hy, hlang⟩ := hp _ ((β.body p).ref_mem_items ⟨S, j⟩)
      fun h => hne (BodyItem.ref.inj h)
    simp only [BodyItem.ref?, Option.some.injEq] at hy
    subst hy
    exact hlang
  let ch : G.Derivation Y → ∀ S, Fin (G.mult X p S) → G.Derivation S := fun σ S j =>
    if hj : (⟨S, j⟩ : Σ S, Fin (G.mult X p S)) = ⟨Y, i⟩ then
      cast (congrArg G.Derivation (congrArg Sigma.fst hj).symm) σ
    else (hin S j hj).choose
  refine ⟨fun σ => .node p (ch σ), fun σ => ⟨?_, ?_⟩⟩
  · rw [yield_node, (β.body p).fill_eq_of_forall_ne _ ⟨Y, i⟩]
    · simp [ch]
    · intro x hx hne
      obtain ⟨y, hy, -⟩ := hp x hx hne
      cases x with
      | token a => simp [BodyItem.ref?] at hy
      | ref z =>
        simp only [BodyItem.ref?, Option.some.injEq] at hy
        subst hy
        have hz : z ≠ ⟨Y, i⟩ := fun h => hne (h ▸ rfl)
        simp only [BodyItem.fill, ch, dif_neg hz]
        exact (hin z.1 z.2 hz).choose_spec
  · rw [DerivationLaw.nodeCount_node]
    have hle := Finset.single_le_sum (f := fun c : Σ S, Fin (G.mult X p S) =>
      DerivationLaw.nodeCount (ch σ c.1 c.2)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨Y, i⟩)
    have hch : ch σ Y i = σ := by simp [ch]
    simp only at hle
    rw [hch] at hle
    omega

/-- **A chain of yield-neutral steps lifts derivations without changing their word.** -/
theorem exists_lift_of_transGen {X Y : V} (h : Relation.TransGen β.YieldNeutralStep X Y) :
    ∃ φ : G.Derivation Y → G.Derivation X, ∀ σ, β.yield (φ σ) = β.yield σ ∧
      DerivationLaw.nodeCount σ < DerivationLaw.nodeCount (φ σ) := by
  induction h with
  | single hst => exact hst.exists_lift
  | tail _ hst ih =>
    obtain ⟨φ₁, h₁⟩ := ih
    obtain ⟨φ₂, h₂⟩ := hst.exists_lift
    exact ⟨φ₁ ∘ φ₂, fun σ => ⟨(h₁ _).1.trans (h₂ σ).1, (h₂ σ).2.trans (h₁ _).2⟩⟩

/-- **Pumping a yield-neutral cycle**: a derivation from a rule on a yield-neutral cycle shares
its word with infinitely many derivations from that rule. -/
theorem infinite_stringObs_of_onYieldNeutralCycle {R : V} (hR : β.OnYieldNeutralCycle R)
    (τ : G.Derivation R) : (β.stringObs R (β.yield τ)).Infinite := by
  obtain ⟨φ, hφ⟩ := β.exists_lift_of_transGen hR
  have hyield : ∀ n, β.yield (φ^[n] τ) = β.yield τ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', (hφ _).1, ih]
  have hsize : StrictMono fun n => DerivationLaw.nodeCount (φ^[n] τ) :=
    strictMono_nat_of_lt_succ fun n => by
      simp only [Function.iterate_succ_apply']
      exact (hφ _).2
  exact Set.infinite_of_injective_forall_mem (fun a b hab => hsize.injective (by simp [hab]))
    hyield

section Visits

variable [DecidableEq V]

/-- **A rule is visited by a derivation with root production `p` of `X`** exactly when it is `X`
or it is visited by one of the children. -/
theorem _root_.PricedGrammars.Skeleton.Derivation.pos_visitCount_node_iff (r : V) {X : V}
    (p : G.Production X) (ch : ∀ S, Fin (G.mult X p S) → G.Derivation S) :
    0 < (Derivation.node p ch).visitCount r ↔
      r = X ∨ ∃ c : Σ S, Fin (G.mult X p S), 0 < (ch c.1 c.2).visitCount r := by
  simp only [Derivation.visitCount, Derivation.labels_node, Multiset.count_cons,
    Multiset.count_sum', Nat.pos_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff,
    Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, not_and_or, not_forall]
  by_cases h : r = X <;> simp [h]

/-- The root rule of a derivation is visited by it. -/
theorem _root_.PricedGrammars.Skeleton.Derivation.visitCount_root_pos {X : V}
    (τ : G.Derivation X) : 0 < τ.visitCount X := by
  cases τ with
  | node p ch => exact (Derivation.pos_visitCount_node_iff X p ch).2 (Or.inl rfl)

/-- **A parse visiting a rule on a yield-neutral cycle has infinitely many companions**: if a
derivation from `X` visits a rule lying on a yield-neutral cycle, infinitely many derivations from
`X` share its word. -/
theorem infinite_stringObs_of_visit {R : V} (hR : β.OnYieldNeutralCycle R) :
    ∀ {X : V} (τ : G.Derivation X), 0 < τ.visitCount R → (β.stringObs X (β.yield τ)).Infinite := by
  classical
  intro X τ hτ
  induction τ with
  | @node X p ch ih =>
    rcases (Derivation.pos_visitCount_node_iff R p ch).1 hτ with hRX | ⟨c, hc⟩
    · subst hRX
      exact β.infinite_stringObs_of_onYieldNeutralCycle hR _
    · let up : G.Derivation c.1 → G.Derivation X := fun σ => .node p fun S j =>
        if hj : (⟨S, j⟩ : Σ S, Fin (G.mult X p S)) = c then
          cast (congrArg G.Derivation (congrArg Sigma.fst hj).symm) σ
        else ch S j
      have hup_inj : Function.Injective up := by
        intro σ₁ σ₂ h
        simp only [up, Derivation.node.injEq, heq_eq_eq, true_and] at h
        have := congrFun (congrFun h c.1) c.2
        simpa using this
      have hup_yield : ∀ σ ∈ β.stringObs c.1 (β.yield (ch c.1 c.2)),
          up σ ∈ β.stringObs X (β.yield (.node p ch)) := by
        intro σ hσ
        simp only [mem_stringObs] at hσ ⊢
        simp only [up, yield_node]
        congr 1
        funext S j
        by_cases hj : (⟨S, j⟩ : Σ S, Fin (G.mult X p S)) = c
        · subst hj
          simpa using hσ
        · simp [hj]
      exact ((ih c.1 c.2 hc).image hup_inj.injOn).mono
        (Set.image_subset_iff.2 hup_yield)

omit [DecidableEq V] in
/-- **A child's word is at most its parent's**: the yield of a child standing at a reference of the
root production is no longer than the yield of the derivation. -/
theorem length_yield_child_le {X : V} (p : G.Production X)
    (ch : ∀ S, Fin (G.mult X p S) → G.Derivation S) (c : Σ S, Fin (G.mult X p S)) :
    (β.yield (ch c.1 c.2)).length ≤ (β.yield (.node p ch)).length := by
  rw [yield_node, Body.fill, List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map_of_mem ((β.body p).ref_mem_items c))

omit [DecidableEq V] in
/-- **A child as long as its parent makes a yield-neutral step**: if the child at the reference
`⟨S, i⟩` of the root production of a derivation from `X` yields a word as long as the derivation's,
every other position of the body is a reference whose child yields the empty word, so the step from
`X` to `S` is yield-neutral. -/
theorem yieldNeutralStep_of_length_eq {X : V} (p : G.Production X)
    (ch : ∀ S, Fin (G.mult X p S) → G.Derivation S) (c : Σ S, Fin (G.mult X p S))
    (h : (β.yield (ch c.1 c.2)).length = (β.yield (.node p ch)).length) :
    β.YieldNeutralStep X c.1 := by
  classical
  refine ⟨p, c.2, fun x hx hne => ?_⟩
  set g : G.BodyItem T p → ℕ := fun x => (x.fill fun S j => β.yield (ch S j)).length with hg
  have hmem := (β.body p).ref_mem_items c
  have hsum : g (.ref c) + g x ≤ ((β.body p).items.map g).sum := by
    rw [← List.sum_map_erase g hmem]
    exact Nat.add_le_add_left (List.le_sum_of_mem (List.mem_map_of_mem
      (List.mem_erase_of_ne hne |>.2 hx))) _
  have hlen : (β.yield (.node p ch)).length = ((β.body p).items.map g).sum := by
    rw [yield_node, Body.fill, List.length_flatMap]
  have hgc : g (.ref c) = (β.yield (ch c.1 c.2)).length := rfl
  have hx0 : g x = 0 := by omega
  cases x with
  | token a => simp [hg, BodyItem.fill] at hx0
  | ref y =>
    refine ⟨y, rfl, ch y.1 y.2, ?_⟩
    simpa [hg, BodyItem.fill] using hx0

/-- **Parses avoiding yield-neutral cycles have bounded size.** For a derivation from `X` visiting
no rule on a yield-neutral cycle and a set `A` of rules each leading to `X` by yield-neutral steps,
the number of nodes is at most `(1 + B)^((|V| − |A|) + (|V| + 1)·|w|)`, `w` the yield and `B` the
total number of references of all productions. -/
theorem nodeCount_le_of_not_onYieldNeutralCycle :
    ∀ {X : V} (τ : G.Derivation X) (A : Finset V),
      (∀ a ∈ A, Relation.TransGen β.YieldNeutralStep a X) →
      (∀ R, 0 < τ.visitCount R → ¬ β.OnYieldNeutralCycle R) →
      DerivationLaw.nodeCount τ ≤ (1 + (∑ R, ∑ p : G.Production R, ∑ S, G.mult R p S)) ^
        ((Fintype.card V - A.card) + (Fintype.card V + 1) * (β.yield τ).length) := by
  intro X τ
  induction τ with
  | @node X p ch ih =>
    intro A hA hvis
    set B := (∑ R, ∑ p : G.Production R, ∑ S, G.mult R p S) with hB
    set C := 1 + B with hC
    set n := (β.yield (.node p ch)).length with hn
    set e := (Fintype.card V - A.card) + (Fintype.card V + 1) * n with he
    have hXA : X ∉ A := fun hX => hvis X (Derivation.visitCount_root_pos _) (hA X hX)
    have hAc : A.card < Fintype.card V := Finset.card_lt_univ_of_notMem hXA
    have hC1 : 1 ≤ C := by omega
    have hchild_vis : ∀ (c : Σ S, Fin (G.mult X p S)) (R : V), 0 < (ch c.1 c.2).visitCount R →
        ¬ β.OnYieldNeutralCycle R := fun c R hR =>
      hvis R ((Derivation.pos_visitCount_node_iff R p ch).2 (Or.inr ⟨c, hR⟩))
    have hchild : ∀ c : Σ S, Fin (G.mult X p S),
        DerivationLaw.nodeCount (ch c.1 c.2) ≤ C ^ (e - 1) := by
      intro c
      have hle := β.length_yield_child_le p ch c
      by_cases heq : (β.yield (ch c.1 c.2)).length = n
      · have hstep := β.yieldNeutralStep_of_length_eq p ch c heq
        have hA' : ∀ a ∈ insert X A, Relation.TransGen β.YieldNeutralStep a c.1 := by
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha
          · exact .single hstep
          · exact .tail (hA a ha) hstep
        refine (ih c.1 c.2 (insert X A) hA' (hchild_vis c)).trans
          (Nat.pow_le_pow_right (by omega) ?_)
        rw [Finset.card_insert_of_notMem hXA, heq]
        omega
      · have hlt : (β.yield (ch c.1 c.2)).length + 1 ≤ n := by omega
        refine (ih c.1 c.2 ∅ (by simp) (hchild_vis c)).trans
          (Nat.pow_le_pow_right (by omega) ?_)
        have hmul := Nat.mul_le_mul_left (Fintype.card V + 1) hlt
        rw [Finset.card_empty, Nat.sub_zero]
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    have hcard : Fintype.card (Σ S, Fin (G.mult X p S)) ≤ B := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.single_le_sum (f := fun p : G.Production X => ∑ S, G.mult X p S)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
        (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, ∑ S, G.mult R p S)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ X))
    have he1 : 1 ≤ e := by omega
    have hsum : ∑ c : Σ S, Fin (G.mult X p S), DerivationLaw.nodeCount (ch c.1 c.2) ≤
        B * C ^ (e - 1) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun c _ => hchild c).trans ?_
      rw [smul_eq_mul, Finset.card_univ]
      exact Nat.mul_le_mul_right _ hcard
    have hpow : 1 ≤ C ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    rw [DerivationLaw.nodeCount_node]
    calc 1 + ∑ c : Σ S, Fin (G.mult X p S), DerivationLaw.nodeCount (ch c.1 c.2)
        ≤ C ^ (e - 1) + B * C ^ (e - 1) := Nat.add_le_add hpow hsum
      _ = C ^ e := by
        rw [show C ^ e = C ^ (e - 1 + 1) by rw [Nat.sub_add_cancel he1], pow_succ, hC]
        ring

/-- **Finitely many parses, the cycle form.** A word has finitely many parses from `s` exactly
when no rule visited by a parse of it lies on a yield-neutral cycle. Stated for every grammar with
bodies. -/
theorem parseCount_ne_top_iff (s : V) (w : List T) :
    β.parseCount s w ≠ ⊤ ↔
      ∀ τ ∈ β.stringObs s w, ∀ R, 0 < τ.visitCount R → ¬ β.OnYieldNeutralCycle R := by
  rw [parseCount, Set.encard_ne_top_iff]
  constructor
  · intro hfin τ hτ R hR hcyc
    have := β.infinite_stringObs_of_visit hcyc τ hR
    rw [mem_stringObs] at hτ
    rw [hτ] at this
    exact this hfin
  · intro h
    refine (DerivationLaw.GradedCensusStratum.finite_nodeCount_le
      ((1 + (∑ R, ∑ p : G.Production R, ∑ S, G.mult R p S)) ^
        ((Fintype.card V - (∅ : Finset V).card) + (Fintype.card V + 1) * w.length)) s).subset
      fun τ hτ => ?_
    have hb := β.nodeCount_le_of_not_onYieldNeutralCycle τ ∅ (by simp) (h τ hτ)
    rw [mem_stringObs] at hτ
    rw [hτ] at hb
    exact hb

end Visits

section Forest

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {T : Type*} [DecidableEq T]
  (β : G.BodyAssignment T)

/-- **The parse forest of a word in the language is productive**: on a grammar, for
a word in the language of `s`, every rule of the parse forest, formed under the proof
`not_isConstrainRefused_sentenceChecker` that CONSTRAIN is not refused, has a complete
derivation. -/
theorem productive_parseForest {s : V} {w : List T} (hw : β.InLanguage s w) :
    (β.parseForest s w (β.not_isConstrainRefused_sentenceChecker hw)).Productive :=
  ((((TokenChecker.sentenceChecker w).yieldAutomaton β).constrained_admissible s).2
    (β.not_isConstrainRefused_sentenceChecker hw)).1.2

/-- **Finitely many parses, the forest form.** On a grammar, a word in the language
of `s` has finitely many parses exactly when the parse forest of the word, formed under the proof
that CONSTRAIN is not refused, has an acyclic reach from its start. -/
theorem parseCount_ne_top_iff_isAcyclicBelow {s : V} {w : List T}
    (hw : β.InLanguage s w) :
    β.parseCount s w ≠ ⊤ ↔
      Condensation.IsAcyclicBelow
        (β.parseForest s w (β.not_isConstrainRefused_sentenceChecker hw))
        (β.parseForestStart s w (β.not_isConstrainRefused_sentenceChecker hw)) := by
  rw [β.parseCount_eq_card_parseForest hw,
    Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent,
    ← DerivationCount.finite_derivation_iff_acyclicBelow
      ((absorbing_iff_productive _).2 (β.productive_parseForest hw)), ← lt_top_iff_ne_top,
    ENat.card_lt_top]

end Forest

end BodyAssignment

end Skeleton

end PricedGrammars
