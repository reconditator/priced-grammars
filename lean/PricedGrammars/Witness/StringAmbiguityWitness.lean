/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Witness.TwoLeafWitness
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Witness.MixtureSiblingWitness

/-!
# Shares are not identifiable from token strings: an ambiguous witness

On the one-rule grammar `s → ⟨⟩ | ⟨⟩` (`ReplicatingDivergenceWitness.divGraph`, two productions
with no child occurrence) read with the same one-token body `a` on both productions, every
derivation yields the word `a`, and `a` has two distinct derivations. At every positive charge,
every share vector gives `a` probability one and every two share vectors give every word the
same probability, while distinct share vectors give distinct derivation laws. Strings therefore
do not identify shares in general; ambiguity of the grammar is the obstruction.

## Main results

* `StringAmbiguityWitness.strings_not_identifiable` — on `s → a | a` over any token type: such a
  body assignment exists; for every such body assignment the word `a` is in the language, its
  string observation is every derivation and contains two distinct derivations, and at every
  positive charge every share vector gives `a` probability one, any two share vectors give
  every word the same probability, and distinct share vectors give distinct derivation laws.

## Modeling decisions

* **The probability of a word** is `BodyAssignment.stringProb`, the mass of the word's string
  observation under the derivation law `repricedMeasure` of the pricing at the charge and the
  share vector (the full arm). No law on strings is formed and no probability is edited.
* **The bodies** are given by their words; the token type and the token are arbitrary.
* **Ambiguity** is two distinct derivations in the string observation of `a`.

## Scope

* This is a labelled witness on one hand-built grammar: it shows that the identifiability of
  shares from derivations does not pass to strings without a hypothesis excluding ambiguity.
  No general statement on which grammars identify shares from strings is made here.
* Only the full arm is treated.

## Tags

identifiability, string observation, ambiguous grammar, share vector, witness
-/

@[expose] public section

open scoped ENNReal

open MeasureTheory

namespace PricedGrammars

namespace StringAmbiguityWitness

open Skeleton ReplicatingDivergenceWitness

/-- **Shares are not identifiable from strings.** On `s → a | a` (both productions of
`divGraph` read the token `a`), such bodies exist over every token type; for every such body
assignment the word `a` is in the language, every derivation yields it and two distinct
derivations do, and at every positive charge every share vector gives `a` probability one, any
two share vectors give every word the same probability, and distinct share vectors give
distinct derivation laws. -/
theorem strings_not_identifiable {T : Type*} (a : T) :
    (∃ β : divGraph.BodyAssignment T,
      ∀ p, (β.body (R := ()) p).word = [.token a]) ∧
    ∀ β : divGraph.BodyAssignment T,
      (∀ p, (β.body (R := ()) p).word = [.token a]) →
      β.InLanguage () [a] ∧ β.stringObs () [a] = Set.univ ∧
        (∃ τ ∈ β.stringObs () [a], ∃ τ' ∈ β.stringObs () [a], τ ≠ τ') ∧
        ∀ γ : divGraph.ProdFun,
          divGraph.IsPositiveCharge γ →
          ∀ m m' : divGraph.ProdFun,
            divGraph.IsShareVector m →
            divGraph.IsShareVector m' →
            β.stringProb γ m () [a] = 1 ∧
              (∀ w : List T, β.stringProb γ m () w = β.stringProb γ m' () w) ∧
              (m ≠ m' → divGraph.repricedMeasure γ m () ≠
                divGraph.repricedMeasure γ m' ()) := by
  refine ⟨?_, fun β hβ => ?_⟩
  · let b : ∀ p : divGraph.Production (), divGraph.Body T p := fun _ =>
      { items := [.token a]
        mem_refs := by
          rintro ⟨⟨⟩, ⟨i, hi⟩⟩
          exact absurd hi (Nat.not_lt_zero i)
        ordered := .nil }
    exact ⟨⟨fun {R} p => match R, p with | (), p => b p⟩, fun _ => rfl⟩
  have hitems : ∀ p, (β.body (R := ()) p).items = [.token a] := by
    intro p
    have hp := hβ p
    erw [Body.word_eq, List.map_eq_singleton_iff] at hp
    obtain ⟨x, hx, hxa⟩ := hp
    cases x with
    | token t => cases hxa; exact hx
    | ref x => cases hxa
  have hall : ∀ τ : divGraph.Derivation (), β.yield τ = [a] := by
    intro τ
    cases τ with
    | node p ch =>
      erw [BodyAssignment.yield_node, Body.fill_eq, hitems p]
      rfl
  have hobs : β.stringObs () [a] = Set.univ :=
    Set.eq_univ_of_forall fun τ => hall τ
  have hobs' : ∀ w : List T, w ≠ [a] → β.stringObs () w = ∅ := fun w hw =>
    Set.eq_empty_of_forall_notMem fun τ hτ => hw (hτ.symm.trans (hall τ))
  let τ0 : divGraph.Derivation () := .node (0 : Fin 2) fun _ i => i.elim0
  let τ1 : divGraph.Derivation () := .node (1 : Fin 2) fun _ i => i.elim0
  have hne : τ0 ≠ τ1 := fun h => absurd (Derivation.node.inj h).1 (by decide)
  refine ⟨⟨τ0, hall τ0⟩, hobs, ⟨τ0, hobs ▸ trivial, τ1, hobs ▸ trivial, hne⟩,
    fun γ hγ m m' hm hm' => ?_⟩
  have hadm : divGraph.IsAdmissibleGrammar () γ :=
    divGraph_isAdmissibleGrammar.of_isPositiveCharge hγ
  have hgated : ∀ {k : divGraph.ProdFun}, divGraph.IsShareVector k →
      (divGraph.cutIf false).IsGatedClosedShare k := fun hk =>
    IsGatedClosedShare.of_pos MixtureSiblingWitness.divGraph_productive hk.1 hk.2
  have hlaw : ∀ {k : divGraph.ProdFun}, divGraph.IsShareVector k →
      divGraph.repricedMeasure γ k () = divGraph.shareLaw false γ k () := fun {k} hk => by
    have h := (Corpus.drawnChart_eq_repricedOutput divGraph () γ hadm false (hgated hk)).1
    exact congrArg (fun Q => divGraph.rowsMeasure Q ()) h.symm
  have hprob : ∀ {k : divGraph.ProdFun}, divGraph.IsShareVector k →
      divGraph.repricedMeasure γ k () Set.univ = 1 := fun {k} hk => by
    have := isProbabilityMeasure_shareLaw hadm false hk ()
    rw [hlaw hk]
    exact measure_univ
  have hone : ∀ {k : divGraph.ProdFun}, divGraph.IsShareVector k →
      β.stringProb γ k () [a] = 1 := fun {k} hk => by
    rw [BodyAssignment.stringProb_eq, hobs]
    exact hprob hk
  refine ⟨hone hm, fun w => ?_, fun hmm h => hmm ?_⟩
  · by_cases hw : w = [a]
    · rw [hw, hone hm, hone hm']
    · rw [BodyAssignment.stringProb_eq, BodyAssignment.stringProb_eq, hobs' w hw,
        measure_empty, measure_empty]
  · rw [hlaw hm, hlaw hm'] at h
    have hid := shareLaw_identifiability divGraph () γ hadm false
    have hR := ((hid.1 m m' (hgated hm) (hgated hm')).1 h) () (hid.2 m hm ())
    funext R p
    exact hR p

end StringAmbiguityWitness

end PricedGrammars
