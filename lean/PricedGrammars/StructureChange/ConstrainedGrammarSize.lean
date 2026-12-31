/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarOps

/-!
# The size of the grammar constrained by a tree automaton

Constraining a grammar `G` by a deterministic bottom-up tree automaton with states `Q` copies every
rule `R` as `⟨R, q⟩` and every production `p` as `⟨p, c⟩`, `c` a state tuple on the child
occurrences of `p`, keeping `⟨p, c⟩` at `⟨R, q⟩` only when the transition sends `(p, c)` to `q`.
This file bounds the result: at most `|Q|` rules over each rule, and at most
`|Q| ^ (number of child occurrences of p)` productions over each production `p`, summed over the
copies; where the surviving copies read only child states of a set `B`, `|B|` replaces `|Q|`.

## Main results

* `TreeAutomaton.card_copies_reachSet_le` — the rules of the constrained grammar lying over a
  rule `R` number at most `|Q|`.
* `TreeAutomaton.sum_card_constrainedGrammar_production_le_of_forall_mem` — if every state tuple
  that the transition sends to a state of a surviving copy of `R` takes its values in `B`, the
  productions of the copies of `R` lying over `p` number at most `|B| ^ Σ_S c_p(S)`.
* `TreeAutomaton.sum_card_constrainedGrammar_production_le` — the productions of the copies of `R`
  in the constrained grammar lying over `p` number at most `|Q| ^ Σ_S c_p(S)`.

## Modeling decisions

* **Each value tuple determines its copy.** The automaton is deterministic, so a state tuple `c`
  on `p` is kept at exactly one copy, `⟨R, step R p c⟩`; the bound counts value tuples.

## Scope

Upper bounds only, on the constrained grammar of a constraint that is not refused (`hs`);
whether they are attained is not stated here, and nothing is said about how many copies survive
the restriction beyond the bound.

## Tags

tree automaton, constraint, size bound, state grammar
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **At most `|Q|` rules of the constrained grammar lie over each rule.** Here `Q` is the set of
states of the tree automaton `𝒜`, whose constraint is not refused at the start `s`. -/
theorem card_copies_reachSet_le (s R : V) (hs : ¬ 𝒜.IsConstrainRefused s) :
    Fintype.card {x : 𝒜.ConstrainedRule s hs // ∃ q : Q, x.1 = some ⟨R, q⟩} ≤
      Fintype.card Q := by
  classical
  refine Fintype.card_le_of_injective (fun x => Classical.choose x.2) ?_
  intro x y hxy
  have hx := Classical.choose_spec x.2
  have hy := Classical.choose_spec y.2
  simp only at hxy
  rw [hxy] at hx
  exact Subtype.ext (Subtype.ext (hx.trans hy.symm))

open scoped Classical in
/-- **At most `|B| ^ Σ_S c_p(S)` productions of the constrained grammar lie over a production `p`**,
summed over the copies of its rule `R` that are rules of the constrained grammar, when every state
tuple on `p` that the transition sends to the state of such a copy takes its values in the set `B`
of states. Here `c_p(S)` is the number of references of `p` to `S`, and the constraint of the tree
automaton `𝒜` is not refused at the start `s`. -/
theorem sum_card_constrainedGrammar_production_le_of_forall_mem (s R : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (p : G.Production R) (B : Finset Q)
    (hB : ∀ q, some ⟨R, q⟩ ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs) →
      ∀ c : ReplicatingDuplication.ValueTuple G (fun _ => Q) p, 𝒜.step R p c = q → ∀ x, c x ∈ B) :
    ∑ q : {q : Q // some ⟨R, q⟩ ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)},
      Fintype.card {e : (𝒜.constrainedGrammar s hs).Production ⟨some ⟨R, q.1⟩, q.2⟩ //
        e.1.1 = p} ≤
      B.card ^ (∑ S : V, G.mult R p S) := by
  classical
  rw [← Fintype.card_sigma, ← Finset.prod_pow_eq_pow_sum]
  have hcard : Fintype.card (ReplicatingDuplication.ValueTuple G (fun _ => B) p) =
      ∏ S : V, B.card ^ G.mult R p S := by
    rw [ReplicatingDuplication.card_valueTuple G (fun _ => B) p, Fintype.card_coe]
  have hstep : ∀ x : Σ q : {q : Q // some ⟨R, q⟩ ∈ (productStart G Q s).keptReachSet
        (𝒜.constraintKept s) none (𝒜.isMaskProductive_of_not_isConstrainRefused hs)},
      {e : (𝒜.constrainedGrammar s hs).Production ⟨some ⟨R, q.1⟩, q.2⟩ // e.1.1 = p},
      𝒜.step R p (x.2.2 ▸ x.2.1.1.2 : ReplicatingDuplication.ValueTuple G (fun _ => Q) p) =
        x.1.1 := by
    rintro ⟨⟨q, m⟩, ⟨⟨⟨p', c⟩, h⟩, hp⟩⟩
    simp only at hp
    subst hp
    exact (𝒜.mem_transitionMask R q p' c).1 ((Skeleton.mem_keptProductiveMask _ _).1 h).1
  rw [← hcard]
  refine Fintype.card_le_of_injective (fun x z =>
    (⟨(x.2.2 ▸ x.2.1.1.2 : ReplicatingDuplication.ValueTuple G (fun _ => Q) p) z,
      hB x.1.1 x.1.2 _ (hstep x) z⟩ : B)) ?_
  intro x y hxy
  have hc : (x.2.2 ▸ x.2.1.1.2 : ReplicatingDuplication.ValueTuple G (fun _ => Q) p) =
      (y.2.2 ▸ y.2.1.1.2 : ReplicatingDuplication.ValueTuple G (fun _ => Q) p) :=
    funext fun z => congrArg Subtype.val (congrFun hxy z)
  have hq : x.1.1 = y.1.1 := (hstep x).symm.trans ((congrArg _ hc).trans (hstep y))
  obtain ⟨⟨q, m₁⟩, ⟨⟨⟨p₁, c₁⟩, h₁⟩, hp₁⟩⟩ := x
  obtain ⟨⟨q', m₂⟩, ⟨⟨⟨p₂, c₂⟩, h₂⟩, hp₂⟩⟩ := y
  simp only at hp₁ hp₂ hq hc
  subst hp₁ hp₂ hq
  simp only at hc
  subst hc
  rfl

open scoped Classical in
/-- **At most `|Q| ^ Σ_S c_p(S)` productions of the constrained grammar lie over a production `p`**,
summed over the copies of its rule that are rules of the constrained grammar. Here `c_p(S)` is the
number of references of `p` to `S`, and `Q` is the set of states of the tree automaton `𝒜`, whose
constraint is not refused at the start `s`. -/
theorem sum_card_constrainedGrammar_production_le (s R : V)
    (hs : ¬ 𝒜.IsConstrainRefused s) (p : G.Production R) :
    ∑ q : {q : Q // some ⟨R, q⟩ ∈ (productStart G Q s).keptReachSet (𝒜.constraintKept s) none
        (𝒜.isMaskProductive_of_not_isConstrainRefused hs)},
      Fintype.card {e : (𝒜.constrainedGrammar s hs).Production ⟨some ⟨R, q.1⟩, q.2⟩ //
        e.1.1 = p} ≤
      Fintype.card Q ^ (∑ S : V, G.mult R p S) :=
  𝒜.sum_card_constrainedGrammar_production_le_of_forall_mem s R hs p Finset.univ
    fun _ _ _ _ _ => Finset.mem_univ _

end TreeAutomaton

end Skeleton

end PricedGrammars
