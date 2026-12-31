/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.PosteriorForest
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The best parse: the first derivation of the probability order on the constrained forest

Let `G` be admissible with start `s` at a charge `γ`, `P` its pricing at a share vector `m`, and
`𝒜` an automaton whose accepted set from `s` is a nonempty set `O`, finite or infinite. On the
preconditioned constrained grammar `G_𝒜` at the posterior rows, the derivation at position `0` of
the probability order exists, and it forgets to a derivation of `O` of positive mass that is most
probable in `O`: the maximum of `P` over `O` exists and is attained there.

## Main results

* `Skeleton.TreeAutomaton.constrainedForest_bestParse` — admissible `G`, share vector `m`,
  `[Nonempty Q]`, accepted set a nonempty `O`, any canonical order: some derivation `t` of `G_𝒜`
  has probability rank `0` at the posterior rows, and it forgets to `τ ∈ O` with `0 < P(τ)` and
  `P(σ) ≤ P(τ)` for every `σ ∈ O`.

## Modeling decisions

* The forest, its start, the posterior rows and the forgetting are those of
  `Skeleton.TreeAutomaton.constrainedForest_enumeration_theory`; the probability order is
  `SizeEnumeration.probRank` at the posterior rows, ties broken by the canonical order `o`.
* Masses are `Derivation.prob` in `ℝ`; "most probable in `O`" is the inequality against every
  member of `O`, so the maximum is stated through the derivation attaining it.

## Scope

Stated for a non-refused automaton (the accepted set is nonempty) at an admissible grammar and a
share vector, on the pricing's own arm. The derivation of rank `0` is unique for the fixed canonical
order (`SizeEnumeration.injective_probRank`); another most probable member of `O`, if any, is not
ruled out.

## Tags

best parse, Viterbi, probability order, posterior, constrained grammar
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

/-- **The best parse is the first derivation of the probability order.** At an admissible grammar
priced at a share vector, for an automaton whose accepted set is a nonempty `O` and any canonical
order on the constrained forest, the derivation of probability rank `0` at the posterior rows
exists and forgets to a member of `O` of positive mass that is most probable in `O`. -/
theorem constrainedForest_bestParse {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒜 : G.TreeAutomaton Q) {O : Set (G.Derivation s)} (hO : {τ | 𝒜.IsAcceptedBy τ} = O)
    (hne : O.Nonempty)
    (o : SizeEnumeration.EnumOrder
      (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne))) :
    ∃ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)).Derivation
        (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      SizeEnumeration.probRank o (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
          hne)
          (G.chart γ m)) t = 0 ∧
      ∃ τ : G.Derivation s,
        𝒜.constrainedForget s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) t = some τ ∧
        τ ∈ O ∧ 0 < τ.prob (G.chart γ m) ∧
        ∀ σ ∈ O, σ.prob (G.chart γ m) ≤ τ.prob (G.chart γ m) := by
  obtain ⟨F, -, hF, hFs⟩ := 𝒜.exists_forget_constrainedForest s hO hne
  obtain ⟨-, -, -, -, -, hP, hmass, hinj, hfin, hinf, hk, -⟩ :=
    constrainedForest_enumeration_theory G s γ m hadm hm 𝒜 hO hne o
  obtain ⟨hP', hPO, -⟩ := 𝒜.prob_conditionalRows_eq_div s γ m hadm hm hO hne
  have h0 : ∃ t : (𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
      hne)).Derivation
      (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)),
      SizeEnumeration.probRank o (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO
          hne)
        (G.chart γ m)) t = 0 := by
    obtain ⟨σ₀, hσ₀⟩ := hne
    obtain ⟨t₀, -⟩ := hFs σ₀ hσ₀
    rcases finite_or_infinite
        ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩)).Derivation
          (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩))) with h | h
    · have : Nonempty
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩))) := ⟨t₀⟩
      have h0 : (0 : ℕ) ∈ Set.Iio (Nat.card
          ((𝒜.constrainedGrammar s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩)).Derivation
            (𝒜.constrainedStart s (𝒜.not_isConstrainRefused_of_setOf_eq s hO ⟨σ₀, hσ₀⟩)))) :=
        Nat.card_pos
      rw [← hfin h] at h0
      exact h0
    · exact hinf h 0
  obtain ⟨t, ht⟩ := h0
  have hpos := (drawnChart_safe hadm false hm).2.1
  rw [drawnChart_false] at hpos
  refine ⟨t, ht, F t, (hF t).1, (hF t).2, RootConditioning.prob_pos hpos _, fun σ hσ => ?_⟩
  obtain ⟨t', rfl⟩ := hFs σ hσ
  have hle : t'.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne)
        (G.chart γ m)) ≤
      t.prob (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ
          m)) := by
    by_cases h : SizeEnumeration.probRank o
        (𝒜.conditionalRows s (𝒜.not_isConstrainRefused_of_setOf_eq s hO hne) (G.chart γ m)) t' = 0
    · rw [hinj (h.trans ht.symm)]
    · exact hk 1 t t' (by omega) (by omega)
  rw [(hmass t' _ (hF t').1).2, (hmass t _ (hF t).1).2] at hle
  exact (div_le_div_iff_of_pos_right hPO).1 hle

end TreeAutomaton

end Skeleton

end PricedGrammars
