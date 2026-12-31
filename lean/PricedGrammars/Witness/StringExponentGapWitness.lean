/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Witness.DiscoveryRatioJumpWitness
import PricedGrammars.StructureChange.YieldLengthExponent

/-!
# Witness: a string exponent strictly below the discovery exponent

On the one-rule skeleton `A → a⟨A⟩ | b⟨A⟩ | e` (`SlopeGapWitness.skeleton`: two stays repeating
the rule once, one exit) at the unit charge and shares `(9/8, 9/8, 3/4)`, the pricing outputs
`(1/4, 1/4, 1/2)` and the discovery exponent is `1/2`. Read the grammar with both stays yielding
the same word `a⟨A⟩` and the exit yielding `e`: the derivation with `j` stays yields `a^j e`, so
the `2^j` derivations with `j` stays merge into one word of length `j + 1`. The yield is then a
function of its length and the string exponent — the exponent of the image law of the yield map —
is `0`. The inequality between the string exponent and the discovery exponent can be strict.

## Main definitions

* `PricedGrammars.StringExponentGap.stayBody`, `PricedGrammars.StringExponentGap.exitBody`,
  `PricedGrammars.StringExponentGap.bodies` — the bodies `a⟨A⟩` of the stays and `e` of the exit.

## Main results

* `PricedGrammars.StringExponentGap.fill_of_word_token_ref`,
  `PricedGrammars.StringExponentGap.fill_of_word_token` — on any skeleton, a body reading a token
  then one reference fills to the token followed by that reference's word, and a body reading one
  token fills to that token.
* `PricedGrammars.StringExponentGap.yield_word` — the derivation spelled by `j` stays yields
  `a^j e`.
* `PricedGrammars.StringExponentGap.yield_eq_of_length` — on the witness the yield is a function
  of its length.
* `PricedGrammars.StringExponentGap.string_exponent_gap_witness` — the priced grammar and the
  bodies exist, and at every such priced grammar and bodies the discovery exponent is `1/2` and
  the string exponent is `0`.

## Modeling decisions

* **The skeleton and the pricing** are `SlopeGapWitness.skeleton` with the unit charge
  and the shares `(9/8, 9/8, 3/4)`, whose pricing output and discovery exponent are read from
  `PricedGrammars.DiscoveryRatioJump`.
* **The bodies are given by their words** (`Skeleton.Body.word`) over any token type `T` and
  tokens `a`, `e`, equal or not; the theorem holds at every body assignment with those words.
* **`List T`** carries any measurable structure with measurable singletons.

## Scope

This is a witness on one skeleton at one charge and one share vector: it shows that the bound of
the string exponent by the discovery exponent can be strict, nothing more.

## Tags

witness, yield, string exponent, discovery exponent
-/
@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace StringExponentGap

open Skeleton SlopeGapWitness

section Bodies

variable {V : Type*} [Fintype V] {G : Skeleton V} {T : Type*} {R : V} {p : G.Production R}

/-- A body reading a token and then one reference fills to the token followed by the word at that
reference. -/
theorem fill_of_word_token_ref (b : G.Body T p) {a : T} {S₀ : V}
    (h : b.word = [.token a, .ref S₀]) (f : ∀ S, Fin (G.mult R p S) → List T) {w : List T}
    (hf : ∀ S i, f S i = w) : b.fill f = a :: w := by
  rw [Body.word_eq, List.map_eq_cons_iff] at h
  obtain ⟨i₁, l₁, hl, h₁, h'⟩ := h
  rw [List.map_eq_cons_iff] at h'
  obtain ⟨i₂, l₂, hl₁, h₂, h''⟩ := h'
  rw [List.map_eq_nil_iff] at h''
  subst h''
  rw [Body.fill_eq, hl, hl₁]
  cases i₁ with
  | token a' =>
    cases i₂ with
    | token b' => exact absurd h₂ (by simp [BodyItem.symbol])
    | ref x =>
      simp only [BodyItem.symbol, BodySymbol.token.injEq] at h₁
      subst h₁
      simp [BodyItem.fill, hf]
  | ref x => exact absurd h₁ (by simp [BodyItem.symbol])

/-- A body reading one token fills to that token. -/
theorem fill_of_word_token (b : G.Body T p) {e : T} (h : b.word = [.token e])
    (f : ∀ S, Fin (G.mult R p S) → List T) : b.fill f = [e] := by
  rw [Body.word_eq, List.map_eq_cons_iff] at h
  obtain ⟨i₁, l₁, hl, h₁, h'⟩ := h
  rw [List.map_eq_nil_iff] at h'
  subst h'
  rw [Body.fill_eq, hl]
  cases i₁ with
  | token a' =>
    simp only [BodyItem.symbol, BodySymbol.token.injEq] at h₁
    subst h₁
    simp [BodyItem.fill]
  | ref x => exact absurd h₁ (by simp [BodyItem.symbol])

end Bodies

variable {T : Type*}

/-- **The yield of the witness**: with both stays reading `a⟨A⟩` and the exit reading `e`, the
derivation spelled by a word of `j` stays yields `a^j e`. -/
theorem yield_word (β : skeleton.BodyAssignment T) {a e : T}
    (h0 : (β.body (R := ()) 0).word = [.token a, .ref ()])
    (h1 : (β.body (R := ()) 1).word = [.token a, .ref ()])
    (h2 : (β.body (R := ()) 2).word = [.token e]) (l : List (Fin 2)) :
    β.yield (DiscoveryRatioJump.word l) = List.replicate l.length a ++ [e] := by
  induction l with
  | nil =>
    rw [DiscoveryRatioJump.word, β.yield_node]
    simpa using fill_of_word_token _ h2 _
  | cons x l ih =>
    rw [DiscoveryRatioJump.word, β.yield_node, List.length_cons, List.replicate_succ,
      List.cons_append, ← ih]
    fin_cases x
    · exact fill_of_word_token_ref _ h0 _ fun _ _ => rfl
    · exact fill_of_word_token_ref _ h1 _ fun _ _ => rfl

/-- **On the witness the yield is a function of its length**: `a^j e` is the word of length
`j + 1`. -/
theorem yield_eq_of_length (β : skeleton.BodyAssignment T) {a e : T}
    (h0 : (β.body (R := ()) 0).word = [.token a, .ref ()])
    (h1 : (β.body (R := ()) 1).word = [.token a, .ref ()])
    (h2 : (β.body (R := ()) 2).word = [.token e]) (τ : skeleton.Derivation ()) :
    β.yield τ = (fun n => List.replicate (n - 1) a ++ [e]) (β.yield τ).length := by
  obtain ⟨l, rfl⟩ := DiscoveryRatioJump.word_surjective τ
  rw [yield_word β h0 h1 h2]
  simp

/-- **The body of a stay of the witness**: the token `a` followed by the one reference. -/
def stayBody (a : T) (p : skeleton.Production ()) (hp : p.val ≤ 1) : skeleton.Body T p where
  items := [.token a, .ref ⟨(), ⟨0, by simp [hp]⟩⟩]
  mem_refs := by
    rintro ⟨⟨⟩, k⟩
    have hk : k.val = 0 := by
      have := k.isLt
      simp only [skeleton, hp, if_true] at this
      omega
    simp only [List.filterMap_cons, BodyItem.ref?, List.filterMap_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
  ordered := by
    simp only [List.filterMap_cons, BodyItem.ref?, List.filterMap_nil]
    simp

/-- **The body of the exit of the witness**: the token `e`. -/
def exitBody (e : T) (p : skeleton.Production ()) (hp : ¬ p.val ≤ 1) : skeleton.Body T p where
  items := [.token e]
  mem_refs := by
    rintro ⟨⟨⟩, k⟩
    have := k.isLt
    simp only [skeleton, hp, if_false] at this
    omega
  ordered := by
    simp only [List.filterMap_cons, BodyItem.ref?, List.filterMap_nil]
    simp

/-- **The bodies of the witness**: both stays read `a⟨A⟩`, the exit reads `e`. -/
def bodies (a e : T) : skeleton.BodyAssignment T where
  body {R} p := match R with
    | () => if hp : p.val ≤ 1 then stayBody a p hp else exitBody e p hp

/-- **A string exponent strictly below the discovery exponent.** On `A → a⟨A⟩ | b⟨A⟩ | e` at the
unit charge and shares `(9/8, 9/8, 3/4)` (outputs `(1/4, 1/4, 1/2)`), read with both stays
yielding `a⟨A⟩` and the exit yielding `e`: such a priced grammar and such bodies exist, the
discovery exponent is `1/2`, and the image exponent of the yield map is `0`. -/
theorem string_exponent_gap_witness [MeasurableSpace (List T)]
    [MeasurableSingletonClass (List T)] (a e : T) :
    (∃ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge ∧ P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) ∧
    (∃ β : skeleton.BodyAssignment T,
      (β.body (R := ()) 0).word = [.token a, .ref ()] ∧
        (β.body (R := ()) 1).word = [.token a, .ref ()] ∧
        (β.body (R := ()) 2).word = [.token e]) ∧
    ∀ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge →
      (P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) →
      ∀ β : skeleton.BodyAssignment T,
        (β.body (R := ()) 0).word = [.token a, .ref ()] →
        (β.body (R := ()) 1).word = [.token a, .ref ()] →
        (β.body (R := ()) 2).word = [.token e] →
        P.discoveryExponent () = 1 / 2 ∧
          Occupancy.lawExponent ((P.derivationMeasure ()).map (β.yield (R := ()))) = 0 := by
  refine ⟨DiscoveryRatioJump.exists_pricedGrammar, ⟨bodies a e, rfl, rfl, rfl⟩,
    fun P hc hs β h0 h1 h2 => ⟨?_, ?_⟩⟩
  · exact (DiscoveryRatioJump.discovery_ratio_jump_witness.2.2 P hc hs).2.2.2.2.1
  · rw [P.derivationMeasure_eq]
    exact BodyAssignment.lawExponent_map_yield_eq_zero_of_length
      (Or.inl ⟨P, rfl⟩) _ () β (fun n => List.replicate (n - 1) a ++ [e])
      (yield_eq_of_length β h0 h1 h2)

end StringExponentGap

end PricedGrammars
