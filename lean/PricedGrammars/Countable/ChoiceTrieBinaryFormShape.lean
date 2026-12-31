/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryForm
public import PricedGrammars.Countable.ChoiceTrieInlining
import PricedGrammars.Countable.BinaryFormShape

/-!
# The shape of the binary form along a prefix code: original rules, killed region, helpers

The binary form of a countable skeleton along a prefix code is the binarised choice trie
`binarize (choiceTrie C)`; its original rules are the roots `(R, [])`, read in the binarised
skeleton as `Sum.inl '' C.trieCore` (finitely many on finitely many rules, as the image of a
range; no separate statement is made here). This module proves its shape: outside the original
rules lie the helper rules of the tries and the factor rules of the combs, along which every
reference climbs (the word of a helper grows by one letter, a comb steps to its next factor rule),
so no cycle avoids the original rules and the killed region at the original rules has no cycle;
and a rule with infinitely many productions gives, by a binary-branching argument, an infinite path
of helpers in the killed region, so infinitely many rules.

## Main results

* `PricedGrammars.CountableSkeleton.PrefixCode.choiceTrie_mult_ne_zero` — a reference of the
  choice trie is a root, or the one child one letter below.
* `PricedGrammars.CountableSkeleton.PrefixCode.not_transGen_refs_outside_trieCore` — no rule
  reaches itself through references outside the original rules; every prefix code.
* `PricedGrammars.CountableSkeleton.PrefixCode.not_transGen_killedRegion_binarize_choiceTrie` —
  the killed region at the original rules has no cycle; every prefix code.
* `PricedGrammars.CountableSkeleton.PrefixCode.exists_killedRegion_chain_binarize_choiceTrie` —
  a rule with infinitely many productions gives an injective sequence of rules from its root, each
  referencing the next in the killed region: an infinite descending chain.
* `PricedGrammars.CountableSkeleton.PrefixCode.infinite_factorRule_choiceTrie` — a rule with
  infinitely many productions gives the binary form infinitely many rules.

## Modeling decisions

* The original rules are `Sum.inl '' C.trieCore`, the roots of the choice trie as rules of the
  binarised skeleton; the killed region is `CountableSkeleton.killedRegion` at that set.
* The climbing is measured by twice the length of a helper's word, and, on a factor rule, that
  plus one plus its index in the comb.

## Scope

* The acyclicity statements hold on every countable skeleton and every prefix code.
* The descending chain is the path of helpers below a root along which infinitely many codewords
  continue; it is not claimed unique.

## Tags

binary form, choice trie, prefix code, killed region, core rule set
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace PrefixCode

variable (C : G.PrefixCode)

/-- **The references of the choice trie**: a rule referenced by a production of the trie is a root,
or the production is a pass whose one child sits one letter below. -/
theorem choiceTrie_mult_ne_zero {r : C.TrieRule} (q : (choiceTrie C).Production r)
    {S : C.TrieRule} (h : (choiceTrie C).mult r q S ≠ 0) :
    S ∈ C.trieCore ∨
      ((choiceTrie C).mult r q = Finsupp.single S 1 ∧ S.2.1.length = r.2.1.length + 1) := by
  classical
  have hroot : ∀ (p : G.Production r.1), ((G.mult r.1 p).mapDomain C.root) S ≠ 0 →
      S ∈ C.trieCore := fun p hS => by
    by_contra hc
    exact hS (Finsupp.mapDomain_of_notMem_range _ _ hc)
  rcases q with b | p
  · by_cases hb : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
    · rw [choiceTrie_mult, C.trieMult_inl_of_code_eq r b hb.choose_spec] at h
      exact Or.inl (hroot _ h)
    · rw [choiceTrie_mult, C.trieMult_inl_of_not r b hb, Finsupp.single_apply] at h
      by_cases hS : (⟨r.1, r.2.1 ++ [b.1], C.isNode_append b.2 hb⟩ : C.TrieRule) = S
      · subst hS
        refine Or.inr ⟨by rw [choiceTrie_mult, C.trieMult_inl_of_not r b hb], ?_⟩
        simp
      · exact absurd (if_neg hS) h
  · exact Or.inl (hroot p.1 h)

/-- **The references outside the original rules climb**: along a reference of the binary form
to a rule outside the original rules, twice the word length (plus one plus the comb index on a
factor rule) rises. -/
theorem lt_of_refs_binarize_choiceTrie {a b : (choiceTrie C).FactorRule}
    (h : (binarize (choiceTrie C)).Refs a b)
    (hb : b ∉ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule)) :
    Sum.elim (fun r : C.TrieRule => 2 * r.2.1.length)
        (fun f => 2 * f.1.2.1.length + 1 + f.2.2.1) a <
      Sum.elim (fun r : C.TrieRule => 2 * r.2.1.length)
        (fun f => 2 * f.1.2.1.length + 1 + f.2.2.1) b := by
  classical
  obtain ⟨p, hp⟩ := h
  rcases a with r | ⟨r, q, j, hj⟩
  · rcases binarize_mult_inl_ne_zero (H := choiceTrie C) p hp with ⟨S, rfl, hS⟩ | ⟨hj, rfl⟩
    · rcases C.choiceTrie_mult_ne_zero p hS with hS' | ⟨-, hl⟩
      · exact absurd ⟨S, hS', rfl⟩ hb
      · simp only [Sum.elim_inl, hl]
        omega
    · simp
  · rcases binarize_mult_inr_ne_zero (H := choiceTrie C) q hj p hp with ⟨S, rfl, hS⟩ | ⟨hj', rfl⟩
    · rcases C.choiceTrie_mult_ne_zero q hS with hS' | ⟨hbody, -⟩
      · exact absurd ⟨S, hS', rfl⟩ hb
      · have h1 := length_refList (G := choiceTrie C) (R := r) q
        have h2 : (choiceTrie C).refCount q = 1 := by simp [refCount, hbody]
        omega
    · simp only [Sum.elim_inr]
      omega

/-- **No cycle avoids the original rules**: no rule of the binary form along a prefix code reaches
itself through references to rules outside the original rules. -/
theorem not_transGen_refs_outside_trieCore (a : (choiceTrie C).FactorRule) :
    ¬ Relation.TransGen (fun a b => (binarize (choiceTrie C)).Refs a b ∧
      b ∉ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule)) a a := by
  intro h
  have key : ∀ {a b}, Relation.TransGen (fun a b => (binarize (choiceTrie C)).Refs a b ∧
      b ∉ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule)) a b →
      Sum.elim (fun r : C.TrieRule => 2 * r.2.1.length)
          (fun f => 2 * f.1.2.1.length + 1 + f.2.2.1) a <
        Sum.elim (fun r : C.TrieRule => 2 * r.2.1.length)
          (fun f => 2 * f.1.2.1.length + 1 + f.2.2.1) b := by
    intro a b h
    induction h with
    | single hab => exact C.lt_of_refs_binarize_choiceTrie hab.1 hab.2
    | tail _ hbc ih => exact ih.trans (C.lt_of_refs_binarize_choiceTrie hbc.1 hbc.2)
  exact lt_irrefl _ (key h)

/-- **The killed region has no cycle**: no rule of the binary form along a prefix code reaches
itself in the killed region at the original rules. -/
theorem not_transGen_killedRegion_binarize_choiceTrie (a : (choiceTrie C).FactorRule) :
    ¬ Relation.TransGen ((binarize (choiceTrie C)).killedRegion
      (Sum.inl '' C.trieCore)).Refs a a := by
  intro h
  have key : ∀ x y, ((binarize (choiceTrie C)).killedRegion (Sum.inl '' C.trieCore)).Refs x y →
      (binarize (choiceTrie C)).Refs x y ∧
        y ∉ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule) := by
    intro x y hxy
    obtain ⟨q, hq⟩ := hxy
    rw [killedRegion_mult_apply] at hq
    by_cases hy : y ∈ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule)
    · rw [if_pos hy] at hq
      exact absurd rfl hq
    · rw [if_neg hy] at hq
      exact ⟨⟨q, hq⟩, hy⟩
  have lift : ∀ {x y}, Relation.TransGen ((binarize (choiceTrie C)).killedRegion
      (Sum.inl '' C.trieCore)).Refs x y →
      Relation.TransGen (fun a b => (binarize (choiceTrie C)).Refs a b ∧
        b ∉ (Sum.inl '' C.trieCore : Set (choiceTrie C).FactorRule)) x y := by
    intro x y hxy
    induction hxy with
    | single hab => exact .single (key _ _ hab)
    | tail _ hbc ih => exact ih.tail (key _ _ hbc)
  exact C.not_transGen_refs_outside_trieCore a (lift h)

/-- A word below which infinitely many codewords of `R` continue is not itself a codeword
(`CountableSkeleton.PrefixCode.not_code_eq_of_infinite`) and has a letter below which infinitely
many continue. -/
theorem exists_infinite_append {R : V} {w : List Bool}
    (hw : {p : G.Production R | w <+: C.code R p}.Infinite) :
    ∃ b : Bool, {p : G.Production R | w ++ [b] <+: C.code R p}.Infinite := by
  have hsub : {p : G.Production R | w <+: C.code R p} ⊆ {p | C.code R p = w} ∪
      ({p | w ++ [false] <+: C.code R p} ∪ {p | w ++ [true] <+: C.code R p}) := by
    intro p hp
    rcases List.eq_or_exists_append_singleton_prefix hp with h | ⟨b, hb⟩
    · exact Or.inl h
    · cases b
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr hb)
  have hfin : {p : G.Production R | C.code R p = w}.Finite :=
    Set.Subsingleton.finite fun p hp p' hp' => C.injective R (hp.trans hp'.symm)
  rcases Set.infinite_union.mp (hw.mono hsub) with h | h
  · exact absurd hfin h
  · rcases Set.infinite_union.mp h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

/-- A word below which infinitely many codewords continue is no codeword. -/
theorem not_code_eq_of_infinite {R : V} {w : List Bool}
    (hw : {p : G.Production R | w <+: C.code R p}.Infinite) : ¬ ∃ p, C.code R p = w := by
  rintro ⟨p₀, hp₀⟩
  refine hw ((Set.finite_singleton p₀).subset fun p hp => ?_)
  exact (C.code_eq_of_prefix (hp₀ ▸ hp : C.code R p₀ <+: C.code R p)).symm

/-- A word below which infinitely many codewords continue is a node of the trie. -/
theorem isNode_of_infinite {R : V} {w : List Bool}
    (hw : {p : G.Production R | w <+: C.code R p}.Infinite) : C.IsNode R w := by
  obtain ⟨p, hp⟩ := hw.nonempty
  exact Or.inr ⟨p, hp, fun h => C.not_code_eq_of_infinite hw ⟨p, h.symm⟩⟩

/-- **A path along which infinitely many codewords continue**: below the root of a row with
infinitely many productions there is a sequence of words, one letter longer at each step, each
continued by infinitely many codewords (a binary-branching argument). -/
theorem exists_infinite_word_chain {R : V} (hR : Infinite (G.Production R)) :
    ∃ w : ℕ → List Bool, w 0 = [] ∧ ∀ k, (w k).length = k ∧
      {p : G.Production R | w k <+: C.code R p}.Infinite ∧ ∃ b : Bool, w (k + 1) = w k ++ [b] := by
  let Fert := {w : List Bool // {p : G.Production R | w <+: C.code R p}.Infinite}
  have h0 : {p : G.Production R | ([] : List Bool) <+: C.code R p}.Infinite := by
    simpa using Set.infinite_univ (α := G.Production R)
  choose bit hbit using fun w : Fert => C.exists_infinite_append w.2
  let step : Fert → Fert := fun w => ⟨w.1 ++ [bit w], hbit w⟩
  let seq : ℕ → Fert := fun k => step^[k] ⟨[], h0⟩
  have hseq : ∀ k, seq (k + 1) = step (seq k) := fun k =>
    Function.iterate_succ_apply' step k _
  have hlen : ∀ k, (seq k).1.length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hseq]; simp [step, ih]
  exact ⟨fun k => (seq k).1, rfl, fun k => ⟨hlen k, (seq k).2, bit (seq k), by
    change (seq (k + 1)).1 = _
    rw [hseq]⟩⟩

/-- **A rule with infinitely many productions gives an infinite descending chain of helpers**: below
the root of a rule with infinitely many productions, a path of helpers along which infinitely many
codewords continue gives an injective sequence of rules of the binary form, from the root, each
referencing the next in the killed region at the original rules. -/
theorem exists_killedRegion_chain_binarize_choiceTrie {R : V} (hR : Infinite (G.Production R)) :
    ∃ f : ℕ → (choiceTrie C).FactorRule, Function.Injective f ∧ f 0 = Sum.inl (C.root R) ∧
      ∀ k, ((binarize (choiceTrie C)).killedRegion (Sum.inl '' C.trieCore)).Refs (f k)
        (f (k + 1)) := by
  classical
  obtain ⟨w, hw0, hw⟩ := C.exists_infinite_word_chain hR
  let f : ℕ → (choiceTrie C).FactorRule := fun k =>
    Sum.inl ⟨R, w k, C.isNode_of_infinite (hw k).2.1⟩
  refine ⟨f, fun k l hkl => ?_, by simp only [f, hw0]; rfl, fun k => ?_⟩
  · have h := congrArg (fun a : (choiceTrie C).FactorRule => Sum.elim
      (fun r : C.TrieRule => r.2.1.length) (fun _ => 0) a) hkl
    simpa [f, (hw _).1] using h
  · -- the pass at `w k` towards the next letter
    obtain ⟨b₀, hb₀⟩ := (hw k).2.2
    have hfert : {p : G.Production R | w k ++ [b₀] <+: C.code R p}.Infinite :=
      hb₀ ▸ (hw (k + 1)).2.1
    obtain ⟨p, hp⟩ := hfert.nonempty
    have hnot : ¬ ∃ p, C.code R p = w k ++ [b₀] := C.not_code_eq_of_infinite hfert
    let r : C.TrieRule := ⟨R, w k, C.isNode_of_infinite (hw k).2.1⟩
    let b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p} := ⟨b₀, p, hp⟩
    let q : (choiceTrie C).Production r := Sum.inl b
    have hbody : (choiceTrie C).mult r q =
        Finsupp.single (⟨R, w k ++ [b₀], C.isNode_append b.2 hnot⟩ : C.TrieRule) 1 :=
      C.trieMult_inl_of_not r b hnot
    have hsize : (refList (G := choiceTrie C) (R := r) q).length = 1 := by
      rw [length_refList]
      simp [refCount, hbody]
    have hnext : f (k + 1) =
        Sum.inl (⟨R, w k ++ [b₀], C.isNode_append b.2 hnot⟩ : C.TrieRule) := by
      simp only [f, hb₀]
    refine ⟨(q : (binarize (choiceTrie C)).Production (Sum.inl r)), ?_⟩
    have hk := killedRegion_mult_apply (G := binarize (choiceTrie C)) (Sum.inl '' C.trieCore)
      (Sum.inl r) q (f (k + 1))
    rw [hk, if_neg, hnext]
    · change (if h : 3 ≤ (refList (G := choiceTrie C) (R := r) q).length then _ else
        ((choiceTrie C).mult r q).mapDomain Sum.inl) _ ≠ 0
      rw [dif_neg (by omega), hbody, Finsupp.mapDomain_single]
      simp
    · rintro ⟨t, ht, hte⟩
      rw [hnext, Sum.inl.injEq] at hte
      subst hte
      rw [mem_trieCore_iff] at ht
      simp at ht

/-- **A rule with infinitely many productions gives infinitely many rules** to the binary form along
a prefix code: the choice trie has infinitely many rules, its helpers below that row. -/
theorem infinite_factorRule_choiceTrie {R : V} (hR : Infinite (G.Production R)) :
    Infinite (choiceTrie C).FactorRule := by
  obtain ⟨w, -, hw⟩ := C.exists_infinite_word_chain hR
  refine Infinite.of_injective (fun k => (Sum.inl ⟨R, w k, C.isNode_of_infinite (hw k).2.1⟩ :
    (choiceTrie C).FactorRule)) fun k l hkl => ?_
  have h := congrArg (fun a : (choiceTrie C).FactorRule => Sum.elim
    (fun r : C.TrieRule => r.2.1.length) (fun _ => 0) a) hkl
  simpa [(hw _).1] using h

end PrefixCode

end CountableSkeleton

end PricedGrammars
