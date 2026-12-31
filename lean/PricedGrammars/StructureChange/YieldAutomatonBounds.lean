/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.YieldAutomatonInstances

/-!
# How many reachable effects the yield automaton has

The reachable effects of a token checker's yield automaton (`TokenChecker.reachableEffects`) are the
effects of the yields of the derivations of a grammar carrying bodies: the maps `K → K` the yields
actually produce. This file bounds their number for the three concrete checkers and for any
checker, on every grammar carrying bodies.

## Main results

* `TokenChecker.ncard_reachableEffects_sentenceChecker_le` — for the sentence checker of a word of
  `n` tokens, at most `n(n + 1)/2 + 2`: a word's effect is the identity (the empty word), the dead
  map (a word spelt from no position of the sentence), or the effect of a factor `w[i, j)`, `i < j`.
* `TokenChecker.ncard_reachableEffects_prefixChecker_le` — for the prefix checker of `u`, at most
  `|u|(|u| + 1)/2 + 2`: the identity, one map per factor of `u` ending before the end of `u`, and,
  for every other word, one map per least position from which the rest of `u` begins the word.
* `TokenChecker.ncard_reachableEffects_tokenWindowChecker_le` — for the window checker `[a, b]`, at
  most `b + 2`: the effect depends only on the length capped at `b + 1`.
* `TokenChecker.ncard_reachableEffects_le` — for any checker with `|K|` states, at most `|K|^|K|`.

## Modeling decisions

* **Counting.** The reachable effects are a set of maps, counted by `Set.ncard` (finite, the type of
  maps being finite); each bound is proved by covering the set with the ranges of maps out of a
  finite index type (pairs `i < j` of positions, positions, lengths) and counting the index type.
  The effects of the sentence and prefix checkers on a word are read from
  `PricedGrammars.StructureChange.YieldAutomatonInstances`
  (`TokenChecker.effect_sentenceChecker_eq_none_of_not_prefix`,
  `TokenChecker.effect_prefixChecker_eq_some`).
* **Every grammar.** No hypothesis on the grammar is read.

## Scope

The bounds are upper bounds only and are not claimed sharp. Whether a grammar realises every map
counted is not addressed here; a checker that needs every map `K → K` is in
`PricedGrammars.Witness.YieldAutomatonWitness`.

## Tags

token checker, yield automaton, reachable effects, sentence, prefix, window
-/

@[expose] public section

namespace PricedGrammars

namespace TokenChecker

open Skeleton

variable {T : Type*} {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Any checker's reachable effects**: at most `|K|^|K|`, the number of maps `K → K`, for a
checker with the finite state type `K`. -/
theorem ncard_reachableEffects_le (β : G.BodyAssignment T) {K : Type} [Fintype K]
    (𝒟 : TokenChecker T K) :
    (𝒟.reachableEffects β).ncard ≤ Fintype.card K ^ Fintype.card K := by
  classical
  calc (𝒟.reachableEffects β).ncard ≤ Nat.card (K → K) := Set.ncard_le_card _
    _ = Fintype.card K ^ Fintype.card K := by rw [Nat.card_eq_fintype_card, Fintype.card_fun]

/-- **The token-length window's reachable effects**: at most `b + 2` for the window `[a, b]`, the
effect of a word depending only on its length capped at `b + 1`. -/
theorem ncard_reachableEffects_tokenWindowChecker_le (β : G.BodyAssignment T) (a b : ℕ) :
    ((tokenWindowChecker (T := T) a b).reachableEffects β).ncard ≤ b + 2 := by
  let g : Fin (b + 2) → Fin (b + 2) → Fin (b + 2) := fun n k => ⟨min (k + n) (b + 1), by omega⟩
  have hsub : (tokenWindowChecker (T := T) a b).reachableEffects β ⊆ Set.range g := by
    rintro f ⟨⟨R, τ⟩, rfl⟩
    refine ⟨⟨min (β.yield τ).length (b + 1), by omega⟩, ?_⟩
    funext k
    apply Fin.ext
    simp only [g, effect_tokenWindowChecker_val]
    omega
  calc _ ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (Set.finite_range g)
    _ ≤ Fintype.card (Fin (b + 2)) := ProbabilityTheory.ncard_range_le_card g
    _ = b + 2 := Fintype.card_fin _

section Sentence

variable [DecidableEq T] (w : List T)

/-- **The sentence instance's reachable effects**: at most `n(n + 1)/2 + 2` for a sentence of `n`
tokens — the identity, the dead map, and one map per factor `w[i, j)` with `i < j`. -/
theorem ncard_reachableEffects_sentenceChecker_le (β : G.BodyAssignment T) :
    ((sentenceChecker w).reachableEffects β).ncard ≤ w.length * (w.length + 1) / 2 + 2 := by
  classical
  let g : {x : Fin (w.length + 1) × Fin (w.length + 1) // x.1 < x.2} →
      Option (Fin (w.length + 1)) → Option (Fin (w.length + 1)) :=
    fun x => (sentenceChecker w).effect ((w.drop x.1.1).take (x.1.2 - x.1.1))
  have hkey : ∀ u : List T, (sentenceChecker w).effect u ∈
      ({id, fun _ => none} : Set (Option (Fin (w.length + 1)) → Option (Fin (w.length + 1)))) ∪
        Set.range g := by
    intro u
    by_cases hu : u = []
    · subst hu
      exact Or.inl (Or.inl rfl)
    by_cases h : ∃ i : Fin (w.length + 1), u <+: w.drop i
    · obtain ⟨i, hi⟩ := h
      have hlen := hi.length_le
      have hpos : 0 < u.length := List.length_pos_iff.2 hu
      simp only [List.length_drop] at hlen
      refine Or.inr ⟨⟨(i, ⟨i + u.length, by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩, ?_⟩
      simp only [g]
      congr 1
      rw [show (i : ℕ) + u.length - i = u.length by omega]
      exact (List.prefix_iff_eq_take.1 hi).symm
    · push Not at h
      exact Or.inl (Or.inr (effect_sentenceChecker_eq_none_of_not_prefix w u h))
  have hsub : (sentenceChecker w).reachableEffects β ⊆
      ({id, fun _ => none} : Set (Option (Fin (w.length + 1)) → Option (Fin (w.length + 1)))) ∪
        Set.range g := by
    rintro f ⟨⟨R, τ⟩, rfl⟩
    exact hkey _
  have hcard : Fintype.card {x : Fin (w.length + 1) × Fin (w.length + 1) // x.1 < x.2} =
      w.length * (w.length + 1) / 2 := by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
      Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  calc _ ≤ (({id, fun _ => none} : Set (Option (Fin (w.length + 1)) →
          Option (Fin (w.length + 1)))) ∪ Set.range g).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.finite_range g))
    _ ≤ ({id, fun _ => none} : Set (Option (Fin (w.length + 1)) →
          Option (Fin (w.length + 1)))).ncard + (Set.range g).ncard := Set.ncard_union_le _ _
    _ ≤ 2 + w.length * (w.length + 1) / 2 := by
        gcongr
        · exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
        · exact hcard ▸ ProbabilityTheory.ncard_range_le_card g
    _ = w.length * (w.length + 1) / 2 + 2 := Nat.add_comm _ _

end Sentence

section Prefix

variable [DecidableEq T] (u : List T)

/-- **The prefix instance's reachable effects**: at most `|u|(|u| + 1)/2 + 2` for the prefix `u` —
the identity, one map per factor `u[i, j)` with `i < j < |u|`, and one map per least position `c`
from which the rest of `u` begins the word. -/
theorem ncard_reachableEffects_prefixChecker_le (β : G.BodyAssignment T) :
    ((prefixChecker u).reachableEffects β).ncard ≤ u.length * (u.length + 1) / 2 + 2 := by
  classical
  let g : {x : Fin u.length × Fin u.length // x.1 < x.2} →
      Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)) :=
    fun x => (prefixChecker u).effect ((u.drop x.1.1).take (x.1.2 - x.1.1))
  let Φ : Fin (u.length + 1) → Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)) :=
    fun c k => k.bind fun i =>
      if c ≤ i ∧ u.drop i <+: u.drop c then some (Fin.last _) else none
  have hkey : ∀ v : List T, (prefixChecker u).effect v ∈
      ({id} : Set (Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)))) ∪
        Set.range g ∪ Set.range Φ := by
    intro v
    by_cases hv : v = []
    · subst hv
      exact Or.inl (Or.inl rfl)
    by_cases h : ∃ i : ℕ, v <+: u.drop i ∧ i + v.length < u.length
    · obtain ⟨i, hi, hlen⟩ := h
      have hpos : 0 < v.length := List.length_pos_iff.2 hv
      refine Or.inl (Or.inr
        ⟨⟨(⟨i, by omega⟩, ⟨i + v.length, hlen⟩), Fin.mk_lt_mk.2 (by omega)⟩, ?_⟩)
      simp only [g]
      congr 1
      rw [show i + v.length - i = v.length by omega]
      exact (List.prefix_iff_eq_take.1 hi).symm
    · push Not at h
      let S := Finset.univ.filter fun i : Fin (u.length + 1) => u.drop i <+: v
      have hS : S.Nonempty := ⟨Fin.last _, by simp [S]⟩
      have hc : u.drop (S.min' hS) <+: v := (Finset.mem_filter.1 (S.min'_mem hS)).2
      refine Or.inr ⟨S.min' hS, ?_⟩
      funext k
      rcases k with _ | i
      · exact (effect_prefixChecker_none u v).symm
      · simp only [Φ, Option.bind_some]
        cases he : (prefixChecker u).effect v (some i) with
        | none =>
          rw [if_neg]
          rintro ⟨-, hic⟩
          have := (effect_prefixChecker_eq_last_iff u v i).2 (hic.trans hc)
          rw [he] at this
          exact absurd this (by simp)
        | some j =>
          have hj : j = Fin.last _ := by
            rcases effect_prefixChecker_eq_some u v i j he with hj | ⟨hiv, hj⟩
            · exact hj
            · exact Fin.ext (le_antisymm (Fin.le_last j) (hj ▸ h i hiv))
          · subst hj
            have hiv := (effect_prefixChecker_eq_last_iff u v i).1 he
            have hmin : S.min' hS ≤ i := S.min'_le i (by simp [S, hiv])
            rw [if_pos ⟨hmin, List.prefix_of_prefix_length_le hiv hc (by
              simp only [List.length_drop]
              have : (S.min' hS : ℕ) ≤ i := hmin
              omega)⟩]
  have hsub : (prefixChecker u).reachableEffects β ⊆
      ({id} : Set (Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)))) ∪
        Set.range g ∪ Set.range Φ := by
    rintro f ⟨⟨R, τ⟩, rfl⟩
    exact hkey _
  have hcard : Fintype.card {x : Fin u.length × Fin u.length // x.1 < x.2} =
      u.length.choose 2 := by
    rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  have harith : 1 + u.length.choose 2 + (u.length + 1) = u.length * (u.length + 1) / 2 + 2 := by
    have h : (u.length + 1).choose 2 = u.length + u.length.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [Nat.choose_two_right (u.length + 1), Nat.add_sub_cancel, Nat.mul_comm] at h
    omega
  calc _ ≤ (({id} : Set (Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)))) ∪
          Set.range g ∪ Set.range Φ).ncard :=
        Set.ncard_le_ncard hsub
          (((Set.toFinite _).union (Set.finite_range g)).union (Set.finite_range Φ))
    _ ≤ (({id} : Set (Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)))) ∪
          Set.range g).ncard + (Set.range Φ).ncard := Set.ncard_union_le _ _
    _ ≤ ({id} : Set (Option (Fin (u.length + 1)) → Option (Fin (u.length + 1)))).ncard +
          (Set.range g).ncard + (Set.range Φ).ncard := by
        gcongr
        exact Set.ncard_union_le _ _
    _ ≤ 1 + u.length.choose 2 + (u.length + 1) := by
        gcongr
        · rw [Set.ncard_singleton]
        · exact hcard ▸ ProbabilityTheory.ncard_range_le_card g
        · exact (ProbabilityTheory.ncard_range_le_card Φ).trans (Fintype.card_fin _).le
    _ = _ := harith

end Prefix

end TokenChecker

end PricedGrammars
