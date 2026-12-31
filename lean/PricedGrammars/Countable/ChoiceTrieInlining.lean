/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChoiceTrie
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.SkeletonRuleIso
import PricedGrammars.Classical.Analysis.ENNRealElementary
import PricedGrammars.Classical.Data.FinsuppList

/-!
# Inlining undoes GROUP along a choice trie

The choice trie of a prefix code (`CountableSkeleton.choiceTrie`) replaces the productions of every
rule by a binary trie: from `R` the binary choices spelling the codeword of `p` lead to `p`'s
references. Inline the trie onto its roots `(R, [])`: a block at `R` is the path of choices to one
production, and its core-rule leaves are that production's references. So the trie inlined onto its
roots is the skeleton again, block for production, references for references. The rows the trie
carries from a row function `Q` — at the node `w` the choice `b` has the prefix-mass ratio
`M(w ++ [b])/M(w)`, with `M(w) = Σ_{w ≤ c(p)} Q(p|R)` — telescope along the path: the block law of
the block of `p` is `Q(p|R)/Σ_q Q(q|R)` where the row total is finite, the row itself for a law. The
accumulated charge of the block of `p` is its path charge (`PrefixCode.pathCharge`): `γ(p)` plus the
helper charges of the helper rules it passes.

## Main definitions

* `CountableSkeleton.PrefixCode.trieCore` — the roots `(R, [])` of the choice trie.
* `CountableSkeleton.PrefixCode.prefixMass` — the mass `M(w)` of the productions whose codeword
  extends `w`.
* `CountableSkeleton.PrefixCode.trieRows` — the rows the trie carries from a row function.
* `CountableSkeleton.PrefixCode.trieProduction` — the production a block reaches.
* `CountableSkeleton.PrefixCode.trieBlockEquiv` — the productions of `R` and the blocks at its root.
* `CountableSkeleton.PrefixCode.trieInlineIso` — the isomorphism of `G` with the choice trie inlined
  onto its roots.

## Main results

* `CountableSkeleton.PrefixCode.blockMult_trieBlockEquiv` — the references of the block of `p` are
  `p`'s.
* `CountableSkeleton.PrefixCode.blockLaw_trieBlockEquiv` — the block law of the carried rows is
  `Q(p|R)/Σ_q Q(q|R)` where the row total is finite; the row itself for a law.
* `CountableSkeleton.PrefixCode.accumulatedCharge_trieBlockEquiv` — the accumulated charge of the
  block of `p` is its path charge; any charge, any helper charges.

## Modeling decisions

* The rows the trie carries divide in `[0, ∞]`: where `M(w) = 0` the junk value `0/0 = 0` stands
  on a rule no derivation of positive mass reaches. They are the row data of the trie, not an
  operation on a law.

## Scope

Only the inlining onto all roots is stated; the binary form of a skeleton (the trie followed by
FACTOR) is read through it in a separate module, and the derivations of the trie are in
`PricedGrammars.Countable.ChoiceTrieDerivations`.

## Tags

countable skeleton, grouping, choice trie, prefix code, inlining, block, isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

namespace PrefixCode

variable {V : Type*} {G : CountableSkeleton V} (C : G.PrefixCode)

/-! ### The roots and the killed region -/

/-- **The roots** `(R, [])` of the choice trie, standing for the rules of `G`. -/
abbrev trieCore : Set C.TrieRule := Set.range C.root

/-- **The killed region of the choice trie at its roots.** -/
abbrev trieKilled : CountableSkeleton C.TrieRule := (choiceTrie C).killedRegion C.trieCore

theorem mem_trieCore_iff (r : C.TrieRule) : r ∈ C.trieCore ↔ r.2.1 = [] := by
  constructor
  · rintro ⟨R, rfl⟩
    rfl
  · obtain ⟨R, w, hw⟩ := r
    rintro (rfl : w = [])
    exact ⟨R, rfl⟩

theorem root_mem_trieCore (R : V) : C.root R ∈ C.trieCore := ⟨R, rfl⟩

/-- The rule of the trie one choice below a node, for a choice that completes no codeword. -/
def next (r : C.TrieRule) (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) : C.TrieRule :=
  ⟨r.1, r.2.1 ++ [b.1], C.isNode_append b.2 h⟩

theorem next_notMem_trieCore (r : C.TrieRule) (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) : C.next r b h ∉ C.trieCore := by
  rw [mem_trieCore_iff]
  simp [next]

open Classical in
theorem mapDomain_root_filter (R : V) (p : G.Production R) :
    ((G.mult R p).mapDomain C.root).filter (· ∉ C.trieCore) = 0 := by
  ext r
  rw [Finsupp.filter_apply]
  by_cases h : r ∈ C.trieCore
  · rw [if_neg (not_not.2 h)]
    rfl
  · rw [if_pos h]
    exact Finsupp.mapDomain_of_notMem_range _ _ h

open Classical in
theorem mapDomain_root_filter_mem (R : V) (p : G.Production R) :
    ((G.mult R p).mapDomain C.root).filter (· ∈ C.trieCore) = (G.mult R p).mapDomain C.root := by
  ext r
  rw [Finsupp.filter_apply]
  split_ifs with h
  · rfl
  · exact (Finsupp.mapDomain_of_notMem_range _ _ h).symm

/-- A binary choice at a node, read as a production of the choice trie. -/
abbrev choice {r : C.TrieRule} (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) :
    (choiceTrie C).Production r := Sum.inl b

/-- The production of a codeword-root, read as a production of the choice trie. -/
abbrev codewordRoot {r : C.TrieRule} (p : {p : G.Production r.1 // C.code r.1 p = r.2.1}) :
    (choiceTrie C).Production r := Sum.inr p

theorem choice_or_codewordRoot {r : C.TrieRule} (q : (choiceTrie C).Production r) :
    (∃ b, q = C.choice b) ∨ ∃ p, q = C.codewordRoot p := by
  rcases q with b | p
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨p, rfl⟩

/-- A choice that completes a codeword has no child in the killed region. -/
theorem killed_mult_choice_of_code_eq (r : C.TrieRule)
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) {p : G.Production r.1}
    (hp : C.code r.1 p = r.2.1 ++ [b.1]) :
    C.trieKilled.mult r (C.choice b) = 0 := by
  classical
  change ((choiceTrie C).mult r (Sum.inl b)).filter (· ∉ C.trieCore) = 0
  rw [choiceTrie_mult, C.trieMult_inl_of_code_eq r b hp]
  exact C.mapDomain_root_filter _ _

/-- A choice that stops short of a codeword has its one child at the next rule. -/
theorem killed_mult_choice_of_not (r : C.TrieRule)
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) :
    C.trieKilled.mult r (C.choice b) = Finsupp.single (C.next r b h) 1 := by
  classical
  change ((choiceTrie C).mult r (Sum.inl b)).filter (· ∉ C.trieCore) = _
  rw [choiceTrie_mult, C.trieMult_inl_of_not r b h]
  ext x
  rw [Finsupp.filter_apply]
  by_cases hx : x ∈ C.trieCore
  · rw [if_neg (not_not.2 hx), Finsupp.single_apply, if_neg]
    rintro rfl
    exact C.next_notMem_trieCore r b h hx
  · rw [if_pos hx]
    rfl

/-- A codeword-root has no child in the killed region. -/
theorem killed_mult_codewordRoot (r : C.TrieRule)
    (p : {p : G.Production r.1 // C.code r.1 p = r.2.1}) :
    C.trieKilled.mult r (C.codewordRoot p) = 0 := by
  classical
  change ((choiceTrie C).mult r (Sum.inr p)).filter (· ∉ C.trieCore) = 0
  exact C.mapDomain_root_filter _ _

theorem killed_mult_next_pos (r : C.TrieRule)
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) :
    0 < C.trieKilled.mult r (C.choice b) (C.next r b h) := by
  rw [C.killed_mult_choice_of_not r b h]
  simp

/-! ### The production a block reaches -/

open Classical in
/-- **The production a block reaches**: the codeword completed by the last choice of its path, or
the production of a codeword-root. -/
def trieProduction : ∀ {r : C.TrieRule}, C.trieKilled.Derivation r → G.Production r.1
  | r, .node (.inl b) ch =>
      if h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] then h.choose
      else trieProduction (r := C.next r b h) (ch (C.next r b h) ⟨0, C.killed_mult_next_pos r b h⟩)
  | _, .node (.inr p) _ => p.1

open Classical in
theorem trieProduction_choice {r : C.TrieRule}
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (ch : ∀ x, Fin (C.trieKilled.mult r (C.choice b) x) → C.trieKilled.Derivation x) :
    C.trieProduction (.node (C.choice b) ch) =
      if h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] then h.choose
      else C.trieProduction (r := C.next r b h)
        (ch (C.next r b h) ⟨0, C.killed_mult_next_pos r b h⟩) := by
  rw [trieProduction]

theorem trieProduction_choice_of_code_eq {r : C.TrieRule}
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) {p : G.Production r.1}
    (hp : C.code r.1 p = r.2.1 ++ [b.1])
    (ch : ∀ x, Fin (C.trieKilled.mult r (C.choice b) x) → C.trieKilled.Derivation x) :
    C.trieProduction (.node (C.choice b) ch) = p := by
  have h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] := ⟨p, hp⟩
  rw [trieProduction_choice]
  exact (dif_pos h).trans (C.injective _ (h.choose_spec.trans hp.symm))

theorem trieProduction_choice_of_not {r : C.TrieRule}
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1])
    (ch : ∀ x, Fin (C.trieKilled.mult r (C.choice b) x) → C.trieKilled.Derivation x) :
    C.trieProduction (.node (C.choice b) ch) =
      C.trieProduction (r := C.next r b h)
        (ch (C.next r b h) ⟨0, C.killed_mult_next_pos r b h⟩) := by
  rw [trieProduction_choice]
  exact dif_neg h

theorem trieProduction_codewordRoot {r : C.TrieRule}
    (p : {p : G.Production r.1 // C.code r.1 p = r.2.1})
    (ch : ∀ x, Fin (C.trieKilled.mult r (C.codewordRoot p) x) → C.trieKilled.Derivation x) :
    C.trieProduction (.node (C.codewordRoot p) ch) = p.1 := by
  rw [trieProduction]

/-- **The node of a block is a prefix of the codeword it reaches.** -/
theorem prefix_trieProduction {r : C.TrieRule} (τ : C.trieKilled.Derivation r) :
    r.2.1 <+: C.code r.1 (C.trieProduction τ) := by
  induction τ with
  | @node r q ch ih =>
    rcases C.choice_or_codewordRoot q with ⟨b, rfl⟩ | ⟨p, rfl⟩
    · by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
      · obtain ⟨p, hp⟩ := h
        rw [C.trieProduction_choice_of_code_eq b hp, hp]
        exact List.prefix_append _ _
      · rw [C.trieProduction_choice_of_not b h]
        exact (List.prefix_append _ _).trans (ih (C.next r b h) ⟨0, C.killed_mult_next_pos r b h⟩)
    · rw [C.trieProduction_codewordRoot p, p.2]

/-- At a choice, the codeword reached extends the node by that choice. -/
theorem prefix_trieProduction_choice {r : C.TrieRule}
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (ch : ∀ x, Fin (C.trieKilled.mult r (C.choice b) x) → C.trieKilled.Derivation x) :
    r.2.1 ++ [b.1] <+: C.code r.1 (C.trieProduction (.node (C.choice b) ch)) := by
  by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
  · obtain ⟨p, hp⟩ := h
    rw [C.trieProduction_choice_of_code_eq b hp, hp]
  · rw [C.trieProduction_choice_of_not b h]
    exact C.prefix_trieProduction (r := C.next r b h) _

theorem fin_eq_zero_of_killed_mult_choice {r : C.TrieRule}
    {b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}}
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1])
    (i : Fin (C.trieKilled.mult r (C.choice b) (C.next r b h))) :
    i = ⟨0, C.killed_mult_next_pos r b h⟩ :=
  Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_eq i.2 (by rw [C.killed_mult_choice_of_not r b h]; simp)))

theorem eq_next_of_killed_mult_choice {r : C.TrieRule}
    {b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}} {x : C.TrieRule}
    (hx : 0 < C.trieKilled.mult r (C.choice b) x) :
    ∃ h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1], x = C.next r b h := by
  classical
  by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
  · obtain ⟨p, hp⟩ := h
    rw [C.killed_mult_choice_of_code_eq r b hp] at hx
    exact absurd hx (lt_irrefl 0)
  · refine ⟨h, ?_⟩
    rw [C.killed_mult_choice_of_not r b h, Finsupp.single_apply] at hx
    split_ifs at hx with hx'
    · exact hx'.symm
    · exact absurd hx (lt_irrefl 0)

/-- **A block is determined by the production it reaches.** -/
theorem trieProduction_injective {r : C.TrieRule} :
    Function.Injective (C.trieProduction (r := r)) := by
  intro τ
  induction τ with
  | @node r q ch ih =>
    intro τ' hτ
    rcases τ' with ⟨q', ch'⟩
    rcases C.choice_or_codewordRoot q with ⟨b, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases C.choice_or_codewordRoot q' with ⟨b', rfl⟩ | ⟨p', rfl⟩
    · have hb : b = b' := Subtype.ext (List.eq_of_append_singleton_prefix
        ((C.prefix_trieProduction_choice b ch).trans (by rw [hτ]))
        (C.prefix_trieProduction_choice b' ch'))
      subst hb
      congr 1
      funext x i
      obtain ⟨h, rfl⟩ := C.eq_next_of_killed_mult_choice i.pos
      obtain rfl := C.fin_eq_zero_of_killed_mult_choice h i
      refine ih _ _ ?_
      rw [← C.trieProduction_choice_of_not b h, ← C.trieProduction_choice_of_not b h, hτ]
    · exfalso
      have h1 := C.prefix_trieProduction_choice b ch
      rw [hτ, C.trieProduction_codewordRoot p'] at h1
      have h2 := h1.length_le
      rw [p'.2, List.length_append] at h2
      simp at h2
    · exfalso
      have h1 := C.prefix_trieProduction_choice b' ch'
      rw [← hτ, C.trieProduction_codewordRoot p] at h1
      have h2 := h1.length_le
      rw [p.2, List.length_append] at h2
      simp at h2
    · rw [C.trieProduction_codewordRoot, C.trieProduction_codewordRoot] at hτ
      obtain rfl : p = p' := Subtype.ext hτ
      congr 1
      funext x i
      have := i.pos
      rw [C.killed_mult_codewordRoot r p] at this
      exact absurd this (lt_irrefl 0)

/-- **Every production is reached from every node on the way to it.** -/
theorem exists_trieProduction_eq (R : V) (p : G.Production R) :
    ∀ n (w : List Bool) (hw : C.IsNode R w), (C.code R p).length - w.length = n →
      w <+: C.code R p → ∃ τ : C.trieKilled.Derivation ⟨R, w, hw⟩, C.trieProduction τ = p := by
  classical
  intro n
  induction n with
  | zero =>
    intro w hw hn hpre
    have hw' : C.code R p = w :=
      (hpre.eq_of_length (by have := hpre.length_le; omega)).symm
    refine ⟨.node (G := C.trieKilled) (C.codewordRoot (r := ⟨R, w, hw⟩) ⟨p, hw'⟩) fun x i =>
      absurd i.pos (by rw [C.killed_mult_codewordRoot]; exact lt_irrefl 0), ?_⟩
    exact C.trieProduction_codewordRoot _ _
  | succ n ih =>
    intro w hw hn hpre
    obtain ⟨b, hwb⟩ : ∃ b, w ++ [b] <+: C.code R p := by
      rcases List.eq_or_exists_append_singleton_prefix hpre with h | h
      · rw [h] at hn
        omega
      · exact h
    let bs : {b : Bool // ∃ p, (⟨R, w, hw⟩ : C.TrieRule).2.1 ++ [b] <+: C.code R p} :=
      ⟨b, p, hwb⟩
    by_cases hc : ∃ p', C.code R p' = w ++ [b]
    · obtain ⟨p', hp'⟩ := hc
      obtain rfl : p' = p := C.code_eq_of_prefix (hp' ▸ hwb)
      refine ⟨.node (G := C.trieKilled) (C.choice bs) fun x i =>
        absurd i.pos (by rw [C.killed_mult_choice_of_code_eq ⟨R, w, hw⟩ bs hp']; exact lt_irrefl 0),
        ?_⟩
      exact C.trieProduction_choice_of_code_eq (r := ⟨R, w, hw⟩) bs hp' _
    · obtain ⟨τ₁, hτ₁⟩ : ∃ τ : C.trieKilled.Derivation (C.next ⟨R, w, hw⟩ bs hc),
          C.trieProduction τ = p := ih (w ++ [b]) (C.isNode_append bs.2 hc)
        (by simp only [List.length_append, List.length_singleton]; omega) hwb
      refine ⟨.node (G := C.trieKilled) (C.choice bs) fun x i =>
        if hx : x = C.next ⟨R, w, hw⟩ bs hc then hx ▸ τ₁
        else False.elim (by
          obtain ⟨_, h'⟩ := C.eq_next_of_killed_mult_choice i.pos
          exact hx h'), ?_⟩
      rw [C.trieProduction_choice_of_not (r := ⟨R, w, hw⟩) bs hc]
      dsimp only
      rw [dif_pos rfl]
      exact hτ₁

/-! ### The blocks at a root -/

/-- The rules of `G` and the roots of the trie. -/
def trieRuleEquiv : V ≃ C.trieCore :=
  Equiv.ofInjective C.root fun _ _ h => congrArg Sigma.fst h

theorem coe_trieRuleEquiv (R : V) : (C.trieRuleEquiv R : C.TrieRule) = C.root R := rfl

theorem exists_block (R : V) (p : G.Production R) :
    ∃ τ : (choiceTrie C).Block C.trieCore (C.root R), C.trieProduction τ = p :=
  C.exists_trieProduction_eq R p _ [] (Or.inl rfl) rfl List.nil_prefix

/-- **The productions of a rule are the blocks at its root**: every block is the path of choices
to one production. -/
def trieBlockEquiv (R : V) : G.Production R ≃ (choiceTrie C).Block C.trieCore (C.root R) where
  toFun p := Classical.choose (C.exists_block R p)
  invFun τ := C.trieProduction τ
  left_inv p := Classical.choose_spec (C.exists_block R p)
  right_inv _ := C.trieProduction_injective (Classical.choose_spec (C.exists_block R _))

theorem trieProduction_trieBlockEquiv (R : V) (p : G.Production R) :
    C.trieProduction (C.trieBlockEquiv R p) = p := (C.trieBlockEquiv R).left_inv p

/-! ### References -/

open Classical in
/-- **The references of a block are the references of the production it reaches**, read at the
roots. -/
theorem blockMult_eq_trieProduction {r : C.TrieRule} (τ : C.trieKilled.Derivation r) :
    (choiceTrie C).blockMult C.trieCore τ = (G.mult r.1 (C.trieProduction τ)).mapDomain C.root := by
  induction τ with
  | @node r q ch ih =>
    rcases C.choice_or_codewordRoot q with ⟨b, rfl⟩ | ⟨p, rfl⟩
    · by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
      · obtain ⟨p, hp⟩ := h
        rw [blockMult_node, sum_children_of_mult_eq_zero (K := C.trieKilled) (C.choice b)
          (C.killed_mult_choice_of_code_eq r b hp), add_zero, choiceTrie_mult,
          C.trieMult_inl_of_code_eq r b hp, C.mapDomain_root_filter_mem,
          C.trieProduction_choice_of_code_eq b hp]
      · have hk := C.killed_mult_choice_of_not r b h
        rw [blockMult_node, sum_children_of_mult_eq_single (K := C.trieKilled) (C.choice b) hk,
          choiceTrie_mult, C.trieMult_inl_of_not r b h, C.trieProduction_choice_of_not b h]
        refine (congrArg₂ (· + ·) ?_ (ih _ _)).trans (zero_add _)
        ext x
        rw [Finsupp.filter_apply]
        split_ifs with hx
        · rw [Finsupp.single_apply, if_neg]
          · rfl
          rintro rfl
          exact C.next_notMem_trieCore r b h hx
        · rfl
    · rw [blockMult_node, sum_children_of_mult_eq_zero (K := C.trieKilled) (C.codewordRoot p)
        (C.killed_mult_codewordRoot r p), add_zero, C.trieProduction_codewordRoot]
      exact C.mapDomain_root_filter_mem _ _

/-- **The references of the block of `p` are `p`'s references**, read at the roots. -/
theorem blockMult_trieBlockEquiv (R : V) (p : G.Production R) :
    (choiceTrie C).blockMult C.trieCore (C.trieBlockEquiv R p) = (G.mult R p).mapDomain C.root := by
  rw [C.blockMult_eq_trieProduction, C.trieProduction_trieBlockEquiv]
  rfl

/-! ### The rows the trie carries -/

open Classical in
/-- **The prefix mass** `M(w) = Σ_{w ≤ c(p)} Q(p|R)`: the mass of the productions of `R` whose
codeword extends `w`. -/
def prefixMass (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (w : List Bool) : ℝ≥0∞ :=
  ∑' p, if w <+: C.code R p then Q R p else 0

/-- **The rows the trie carries** from a row function `Q`: at the node `w` of `R`'s trie the choice
`b` has `M(w ++ [b])/M(w)`, a codeword-root `Q(p|R)/M(w)`. The quotients are in `[0, ∞]`: `0/0` and
`a/∞` read `0`. -/
def trieRows (Q : ∀ R, G.Production R → ℝ≥0∞) : ∀ r, (choiceTrie C).Production r → ℝ≥0∞ :=
  fun r q => match q with
  | Sum.inl b => C.prefixMass Q r.1 (r.2.1 ++ [b.1]) / C.prefixMass Q r.1 r.2.1
  | Sum.inr p => Q r.1 p.1 / C.prefixMass Q r.1 r.2.1

theorem trieRows_choice (Q : ∀ R, G.Production R → ℝ≥0∞) (r : C.TrieRule)
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) :
    C.trieRows Q r (C.choice b) =
      C.prefixMass Q r.1 (r.2.1 ++ [b.1]) / C.prefixMass Q r.1 r.2.1 := rfl

theorem trieRows_codewordRoot (Q : ∀ R, G.Production R → ℝ≥0∞) (r : C.TrieRule)
    (p : {p : G.Production r.1 // C.code r.1 p = r.2.1}) :
    C.trieRows Q r (C.codewordRoot p) = Q r.1 p.1 / C.prefixMass Q r.1 r.2.1 := rfl

theorem prefixMass_nil (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    C.prefixMass Q R [] = ∑' p, Q R p := by
  simp [prefixMass]

theorem prefixMass_code (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (p : G.Production R) :
    C.prefixMass Q R (C.code R p) = Q R p := by
  rw [prefixMass, tsum_eq_single p]
  · rw [if_pos (List.prefix_refl _)]
  · intro p' hp'
    rw [if_neg]
    exact fun h => hp' (C.code_eq_of_prefix h).symm

theorem le_prefixMass (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} {w : List Bool}
    {p : G.Production R} (h : w <+: C.code R p) : Q R p ≤ C.prefixMass Q R w := by
  classical
  refine le_trans ?_ (ENNReal.le_tsum p)
  rw [if_pos h]

theorem prefixMass_anti (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V} {w w' : List Bool}
    (h : w <+: w') : C.prefixMass Q R w' ≤ C.prefixMass Q R w := by
  classical
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases h' : w' <+: C.code R p
  · rw [if_pos h', if_pos (h.trans h')]
  · rw [if_neg h']
    simp

/-- **The carried rows telescope along a block**: from a node `w` of finite prefix mass, the mass
of a block is `Q(p|R)/M(w)`, `p` the production it reaches. -/
theorem derivMass_trieRows (Q : ∀ R, G.Production R → ℝ≥0∞) {r : C.TrieRule}
    (τ : C.trieKilled.Derivation r) (hr : C.prefixMass Q r.1 r.2.1 ≠ ⊤) :
    C.trieKilled.derivMass (C.trieRows Q) τ =
      Q r.1 (C.trieProduction τ) / C.prefixMass Q r.1 r.2.1 := by
  induction τ with
  | @node r q ch ih =>
    rcases C.choice_or_codewordRoot q with ⟨b, rfl⟩ | ⟨p, rfl⟩
    · by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
      · obtain ⟨p, hp⟩ := h
        rw [derivMass_node, prod_children_of_mult_eq_zero (K := C.trieKilled) (C.choice b)
          (C.killed_mult_choice_of_code_eq r b hp), mul_one, trieRows_choice,
          C.trieProduction_choice_of_code_eq b hp, ← hp, C.prefixMass_code]
      · have hk := C.killed_mult_choice_of_not r b h
        rw [derivMass_node, prod_children_of_mult_eq_single (K := C.trieKilled) (C.choice b) hk,
          trieRows_choice, C.trieProduction_choice_of_not b h]
        have hle : C.prefixMass Q r.1 (r.2.1 ++ [b.1]) ≤ C.prefixMass Q r.1 r.2.1 :=
          C.prefixMass_anti Q (List.prefix_append _ _)
        rw [ih _ _ (ne_top_of_le_ne_top hr hle)]
        exact ENNReal.div_mul_div_cancel_of_le
          (C.le_prefixMass Q (C.prefix_trieProduction (r := C.next r b h) _)) hle hr
    · rw [derivMass_node, prod_children_of_mult_eq_zero (K := C.trieKilled) (C.codewordRoot p)
        (C.killed_mult_codewordRoot r p), mul_one, trieRows_codewordRoot,
        C.trieProduction_codewordRoot]

/-- **The block law of the carried rows** at the block of `p` is `Q(p|R)/Σ_q Q(q|R)`, where the row
total is finite. -/
theorem blockLaw_trieBlockEquiv (Q : ∀ R, G.Production R → ℝ≥0∞) {R : V}
    (hR : ∑' p, Q R p ≠ ⊤) (p : G.Production R) :
    (choiceTrie C).blockLaw (C.trieRows Q) C.trieCore (C.root R) (C.trieBlockEquiv R p) =
      Q R p / ∑' q, Q R q := by
  have hR' : C.prefixMass Q R [] ≠ ⊤ := by rwa [C.prefixMass_nil]
  rw [blockLaw, C.derivMass_trieRows Q _ hR', C.trieProduction_trieBlockEquiv]
  exact congrArg _ (C.prefixMass_nil Q R)

/-- **For a law, the block law of the carried rows is the row.** -/
theorem blockLaw_trieBlockEquiv_of_properLaw (Q : G.ProperLaw) (R : V) (p : G.Production R) :
    (choiceTrie C).blockLaw (C.trieRows Q.rows) C.trieCore (C.root R) (C.trieBlockEquiv R p) =
      Q.rows R p := by
  rw [C.blockLaw_trieBlockEquiv Q.rows (by rw [Q.tsum_rows R]; exact ENNReal.one_ne_top),
    Q.tsum_rows R, div_one]

/-! ### Charges -/

theorem trieCharge_choice_of_not (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (r : C.TrieRule) (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) :
    C.trieCharge γ c r (C.choice b) = c r.1 (r.2.1 ++ [b.1]) := by
  unfold trieCharge
  exact dif_neg h

/-- **The accumulated charge of a block** from the node `w`: the charge of the production reached
plus the helper charges of the helper rules passed below `w`. -/
theorem accumulatedCharge_trieCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    {r : C.TrieRule} (τ : C.trieKilled.Derivation r) :
    Derivation.accumulatedCharge (G := C.trieKilled) (C.trieCharge γ c) τ =
      ((γ r.1 (C.trieProduction τ) + ∑ k ∈ Finset.Ico (r.2.1.length + 1)
        (C.code r.1 (C.trieProduction τ)).length,
          c r.1 ((C.code r.1 (C.trieProduction τ)).take k) : ℝ≥0) : ℝ≥0∞) := by
  induction τ with
  | @node r q ch ih =>
    rcases C.choice_or_codewordRoot q with ⟨b, rfl⟩ | ⟨p, rfl⟩
    · by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
      · obtain ⟨p, hp⟩ := h
        rw [Derivation.accumulatedCharge_node, sum_children_of_mult_eq_zero (K := C.trieKilled)
          (C.choice b) (C.killed_mult_choice_of_code_eq r b hp), add_zero,
          C.trieCharge_inl_of_code_eq γ c r b hp, C.trieProduction_choice_of_code_eq b hp, hp,
          Finset.Ico_eq_empty (by simp)]
        simp
      · have hk := C.killed_mult_choice_of_not r b h
        rw [Derivation.accumulatedCharge_node,
          sum_children_of_mult_eq_single (K := C.trieKilled) (C.choice b) hk,
          C.trieCharge_choice_of_not γ c r b h, ih, C.trieProduction_choice_of_not b h]
        set p := C.trieProduction (r := C.next r b h) (ch (C.next r b h)
          ⟨0, C.killed_mult_next_pos r b h⟩)
        dsimp only [next]
        rw [List.length_append, List.length_singleton]
        have hpre : r.2.1 ++ [b.1] <+: C.code r.1 p := C.prefix_trieProduction (r := C.next r b h) _
        have hne : r.2.1 ++ [b.1] ≠ C.code r.1 p := fun he => h ⟨p, he.symm⟩
        have hlt : r.2.1.length + 1 < (C.code r.1 p).length := by
          have h1 := hpre.length_le
          simp only [List.length_append, List.length_singleton] at h1
          rcases h1.lt_or_eq with h1 | h1
          · exact h1
          · exact absurd (hpre.eq_of_length (by simpa using h1)) hne
        have htake : (C.code r.1 p).take (r.2.1.length + 1) = r.2.1 ++ [b.1] := by
          rw [List.prefix_iff_eq_take.1 hpre]
          simp
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, htake, ← ENNReal.coe_add]
        congr 1
        ring
    · rw [Derivation.accumulatedCharge_node, sum_children_of_mult_eq_zero (K := C.trieKilled)
        (C.codewordRoot p) (C.killed_mult_codewordRoot r p), add_zero,
        C.trieProduction_codewordRoot, p.2, Finset.Ico_eq_empty (by simp)]
      simp [trieCharge]

/-- **The accumulated charge of the block of `p` is its path charge**: `γ(p)` plus the helper
charges of the helper rules on the path to `p`. -/
theorem accumulatedCharge_trieBlockEquiv (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (R : V) (p : G.Production R) :
    Derivation.accumulatedCharge (G := C.trieKilled) (C.trieCharge γ c) (C.trieBlockEquiv R p) =
      C.pathCharge γ c R p := by
  rw [C.accumulatedCharge_trieCharge, C.trieProduction_trieBlockEquiv]
  rfl

/-! ### The isomorphism -/

theorem nonempty_trieBlock : ∀ r : C.trieCore, Nonempty ((choiceTrie C).Block C.trieCore r)
  | ⟨_, R, rfl⟩ => ⟨C.trieBlockEquiv R (Classical.arbitrary _)⟩

/-- **Inlining undoes GROUP along a choice trie**: `G` is isomorphic to its choice trie inlined
onto the roots, production `p` to the path of choices to `p`, references for references. -/
def trieInlineIso : SkeletonRuleIso G ((choiceTrie C).inlineOnto C.trieCore C.nonempty_trieBlock) :=
  SkeletonRuleIso.ofMultEq C.trieRuleEquiv (fun R => C.trieBlockEquiv R) fun R p S => by
    change (choiceTrie C).blockMult C.trieCore (C.trieBlockEquiv R p) (C.root S) = G.mult R p S
    rw [blockMult_trieBlockEquiv, Finsupp.mapDomain_apply fun _ _ h => congrArg Sigma.fst h]

theorem trieInlineIso_ruleEquiv (R : V) :
    (C.trieInlineIso.ruleEquiv R : C.TrieRule) = C.root R := rfl

theorem trieInlineIso_productionEquiv (R : V) (p : G.Production R) :
    C.trieInlineIso.productionEquiv R p = C.trieBlockEquiv R p := rfl

/-- **Inlining undoes GROUP along a choice trie, whole.** For a law `Q` and every charge `γ` with
helper charges `c`, the isomorphism carries the block law of the rows the trie carries back to
`Q`, and the accumulated charge of the block of `p` is its path charge. -/
theorem trieInline_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (R : V) (p : G.Production R) :
    (choiceTrie C).blockLaw (C.trieRows Q.rows) C.trieCore (C.root R)
        (C.trieInlineIso.productionEquiv R p) = Q.rows R p ∧
      ((choiceTrie C).inlineOntoCharge (C.trieCharge γ c) C.trieCore
        (C.trieInlineIso.ruleEquiv R) (C.trieInlineIso.productionEquiv R p) : ℝ≥0∞) =
        C.pathCharge γ c R p :=
  ⟨C.blockLaw_trieBlockEquiv_of_properLaw Q R p, by
    rw [coe_inlineOntoCharge]
    exact C.accumulatedCharge_trieBlockEquiv γ c R p⟩

end PrefixCode

end CountableSkeleton

end PricedGrammars

end
