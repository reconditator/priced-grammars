/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryForm
public import PricedGrammars.Countable.ChoiceTrieInlining
public import PricedGrammars.Countable.SkeletonRuleIsoInlining
import PricedGrammars.Countable.ChoiceChainLaw

/-!
# The choice chain is the trie of the unary code

GROUP iterated along an enumeration `p_0, p_1, …` of the productions of a rule
(`CountableSkeleton.choiceChain`) is the choice trie (`CountableSkeleton.choiceTrie`) of the unary
code `p_k ↦ 1^k 0`: the node `1^k` is the chain rule `(R, k)`, the choice `0` at it is the choice of
`p_k`, the choice `1` the pass to `(R, k + 1)`. The isomorphism carries the rows the trie carries to
the chain's rows (the prefix mass of `1^k` is the tail `Σ_{j ≥ k} Q(p_j|R)`) and the trie's charge
to the chain's. Through it, inlining the choice chain onto the rules `(R, 0)` undoes GROUP: block
for production, references for references, the block law of the chain's rows is the row of a law,
and the accumulated charge of the block of `p` is its path charge in the unary code.

## Main definitions

* `CountableSkeleton.ProductionEnumeration.index` — the position of a production among the
  productions of its rule.
* `CountableSkeleton.ProductionEnumeration.unaryCode` — the prefix code `p_k ↦ 1^k 0`.
* `CountableSkeleton.ProductionEnumeration.unaryHelperCharge` — a helper charge of the chain read on
  the nodes of the trie.
* `CountableSkeleton.ProductionEnumeration.chainTrieIso` — the isomorphism of the trie of the unary
  code with the choice chain.
* `CountableSkeleton.ProductionEnumeration.chainInlineIso` — the isomorphism of `G` with the choice
  chain inlined onto the rules `(R, 0)`.

## Main results

* `CountableSkeleton.ProductionEnumeration.chainRows_chainTrieIso`,
  `CountableSkeleton.ProductionEnumeration.chainCharge_chainTrieIso` — rows and charges correspond.
* `CountableSkeleton.ProductionEnumeration.chainInline_readings` — for a law, the block law of the
  chain's rows is the row, and the accumulated charge is the unary path charge; any charge, any
  helper charges.

## Modeling decisions

* The rule bijection sends the trie node `(R, w)` to the chain rule `(R, |w|)`; every node of the
  unary trie is `1^k` with `k` below the row length.

## Scope

The finite GROUP step (`PricedGrammars.Skeleton.Grouping`) is not related here to the chain.

## Tags

countable skeleton, grouping, choice chain, choice trie, unary code, isomorphism
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

/-! ### Unary words -/

/-- **The unary word** `1^k 0`. -/
def unaryWord (k : ℕ) : List Bool := List.replicate k true ++ [false]

theorem length_unaryWord (k : ℕ) : (unaryWord k).length = k + 1 := by simp [unaryWord]

theorem false_notMem_replicate (k : ℕ) : false ∉ List.replicate k true := by simp

theorem replicate_ne_unaryWord (m k : ℕ) : List.replicate m true ≠ unaryWord k := by
  intro h
  have : false ∈ List.replicate m true := by rw [h, unaryWord]; simp
  exact false_notMem_replicate m this

/-- The prefixes of `1^k 0` are the words `1^m`, `m ≤ k`, and `1^k 0` itself. -/
theorem prefix_unaryWord_iff {w : List Bool} {k : ℕ} :
    w <+: unaryWord k ↔ w = unaryWord k ∨ (w.length ≤ k ∧ w = List.replicate w.length true) := by
  rw [unaryWord, List.prefix_concat_iff, List.prefix_replicate_iff]

theorem unaryWord_prefix_iff {k j : ℕ} : unaryWord k <+: unaryWord j ↔ k = j := by
  constructor
  · intro h
    rcases prefix_unaryWord_iff.1 h with h | ⟨-, h⟩
    · simpa [length_unaryWord] using congrArg List.length h
    · exact absurd h.symm (replicate_ne_unaryWord _ _)
  · rintro rfl
    exact List.prefix_refl _

theorem replicate_prefix_unaryWord_iff {m k : ℕ} :
    List.replicate m true <+: unaryWord k ↔ m ≤ k := by
  rw [prefix_unaryWord_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact absurd h (replicate_ne_unaryWord _ _)
    · simpa using h
  · intro h
    exact Or.inr ⟨by simpa using h, by simp⟩

namespace ProductionEnumeration

variable {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration)

/-- **The position of a production** in the enumeration of the productions of its rule. -/
def index {R : V} (p : G.Production R) : ℕ := ((e.enum R).symm p).1

theorem index_enum (R : V) (k : {k : ℕ // (k : ℕ∞) < e.len R}) : e.index (e.enum R k) = k.1 := by
  simp [index]

theorem index_lt {R : V} (p : G.Production R) : (e.index p : ℕ∞) < e.len R :=
  ((e.enum R).symm p).2

theorem index_injective (R : V) : Function.Injective (e.index (R := R)) := fun _ _ h =>
  (e.enum R).symm.injective (Subtype.ext h)

/-- **The unary code** `p_k ↦ 1^k 0` of a production enumeration. -/
def unaryCode : G.PrefixCode where
  code _ p := unaryWord (e.index p)
  injective R _ _ h :=
    e.index_injective R (by simpa [length_unaryWord] using congrArg List.length h)
  isPrefixFree _ := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    change unaryWord (e.index p) = unaryWord (e.index q)
    rw [unaryWord_prefix_iff.1 h]

theorem unaryCode_code (R : V) (p : G.Production R) :
    e.unaryCode.code R p = unaryWord (e.index p) := rfl

/-- **The nodes of the unary trie** are the words `1^m` with `m` below the row length. -/
theorem isNode_unaryCode_iff {R : V} {w : List Bool} :
    e.unaryCode.IsNode R w ↔ (w.length : ℕ∞) < e.len R ∧ w = List.replicate w.length true := by
  constructor
  · rintro (rfl | ⟨p, hp, hne⟩)
    · exact ⟨by simpa using e.len_pos R, rfl⟩
    · rw [unaryCode_code] at hp hne
      rcases prefix_unaryWord_iff.1 hp with h | ⟨h1, h2⟩
      · exact absurd h hne
      · exact ⟨lt_of_le_of_lt (by exact_mod_cast h1) (e.index_lt p), h2⟩
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨e.enum R ⟨w.length, h1⟩, ?_, ?_⟩
    · change w <+: unaryWord (e.index (e.enum R ⟨w.length, h1⟩))
      rw [e.index_enum]
      nth_rewrite 1 [h2]
      exact List.prefix_append _ _
    · change w ≠ unaryWord (e.index (e.enum R ⟨w.length, h1⟩))
      rw [e.index_enum]
      intro h
      have := congrArg List.length h
      simp [length_unaryWord] at this

/-- **The rule bijection** of the unary trie with the choice chain: the node `(R, w)` to the chain
rule `(R, |w|)`. -/
def trieChainRuleEquiv : e.unaryCode.TrieRule ≃ e.ChainRule where
  toFun r := ⟨r.1, r.2.1.length, (e.isNode_unaryCode_iff.1 r.2.2).1⟩
  invFun r := ⟨r.1, List.replicate r.2.1 true,
    e.isNode_unaryCode_iff.2 ⟨by simpa using r.2.2, by simp⟩⟩
  left_inv r := by
    obtain ⟨R, w, hw⟩ := r
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (e.isNode_unaryCode_iff.1 hw).2.symm))
  right_inv r := by
    obtain ⟨R, k, hk⟩ := r
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp)))

theorem trieChainRuleEquiv_root (R : V) : e.trieChainRuleEquiv (e.unaryCode.root R) = e.start R :=
  rfl

theorem exists_replicate (r : e.unaryCode.TrieRule) :
    (r.2.1.length : ℕ∞) < e.len r.1 ∧ r.2.1 = List.replicate r.2.1.length true :=
  e.isNode_unaryCode_iff.1 r.2.2

theorem code_ne_node (r : e.unaryCode.TrieRule) (p : G.Production r.1) :
    e.unaryCode.code r.1 p ≠ r.2.1 := by
  rw [unaryCode_code, (e.exists_replicate r).2]
  exact (replicate_ne_unaryWord _ _).symm

theorem lt_len_of_true_choice (r : e.unaryCode.TrieRule)
    (h : ∃ p, r.2.1 ++ [true] <+: e.unaryCode.code r.1 p) :
    ((r.2.1.length + 1 : ℕ) : ℕ∞) < e.len r.1 := by
  obtain ⟨p, hp⟩ := h
  have hp' : List.replicate (r.2.1.length + 1) true <+: unaryWord (e.index p) := by
    rw [List.replicate_succ', ← (e.exists_replicate r).2]
    exact hp
  exact lt_of_le_of_lt (by exact_mod_cast replicate_prefix_unaryWord_iff.1 hp') (e.index_lt p)

theorem code_enum_length (r : e.unaryCode.TrieRule) :
    e.unaryCode.code r.1 (e.enum r.1 ⟨r.2.1.length, (e.exists_replicate r).1⟩) =
      r.2.1 ++ [false] := by
  rw [unaryCode_code, e.index_enum, unaryWord, ← (e.exists_replicate r).2]

theorem not_code_eq_true (r : e.unaryCode.TrieRule) :
    ¬ ∃ p, e.unaryCode.code r.1 p = r.2.1 ++ [true] := by
  rintro ⟨p, hp⟩
  rw [unaryCode_code, unaryWord] at hp
  have := (List.append_inj' hp rfl).2
  simp at this

/-- The productions of a node of the unary trie read in the choice chain: the choice `0` is the
choice of the production at the node's position, the choice `1` the pass. -/
def toChainProduction (r : e.unaryCode.TrieRule) :
    (choiceTrie e.unaryCode).Production r → (choiceChain e).Production (e.trieChainRuleEquiv r)
  | Sum.inl ⟨true, h⟩ => some ⟨(), e.lt_len_of_true_choice r h⟩
  | Sum.inl ⟨false, _⟩ => none
  | Sum.inr _ => none

theorem toChainProduction_bijective (r : e.unaryCode.TrieRule) :
    Function.Bijective (e.toChainProduction r) := by
  constructor
  · rintro (⟨b, hb⟩ | p) (⟨b', hb'⟩ | p') h
    · cases b <;> cases b' <;> first | rfl | exact absurd h (by simp [toChainProduction])
    · exact absurd p'.2 (e.code_ne_node r _)
    · exact absurd p.2 (e.code_ne_node r _)
    · exact absurd p.2 (e.code_ne_node r _)
  · rintro (_ | u)
    · refine ⟨Sum.inl ⟨false, e.enum r.1 ⟨r.2.1.length, (e.exists_replicate r).1⟩, ?_⟩, rfl⟩
      rw [e.code_enum_length]
    · refine ⟨Sum.inl ⟨true, e.enum r.1 ⟨r.2.1.length + 1, u.2⟩, ?_⟩, rfl⟩
      rw [unaryCode_code, e.index_enum, unaryWord, List.replicate_succ',
        ← (e.exists_replicate r).2]
      exact List.prefix_append _ _

theorem start_eq_comp_root :
    (e.start : V → e.ChainRule) = e.trieChainRuleEquiv ∘ e.unaryCode.root := rfl

/-- **The choice chain is the choice trie of the unary code**: rule `(R, w)` to `(R, |w|)`, choice
`0` to the choice of the production at that position, choice `1` to the pass, references for
references. -/
def chainTrieIso : SkeletonRuleIso (choiceTrie e.unaryCode) (choiceChain e) :=
  SkeletonRuleIso.ofMultEq e.trieChainRuleEquiv
    (fun r => Equiv.ofBijective _ (e.toChainProduction_bijective r)) fun r q S => by
    rcases q with ⟨b, hb⟩ | p
    · cases b with
      | false =>
        change (G.mult _ (e.chosen (e.trieChainRuleEquiv r))).mapDomain e.start
          (e.trieChainRuleEquiv S) = _
        rw [e.unaryCode.choiceTrie_mult, e.unaryCode.trieMult_inl_of_code_eq r ⟨false, hb⟩
          (e.code_enum_length r), start_eq_comp_root, Finsupp.mapDomain_comp,
          Finsupp.mapDomain_apply e.trieChainRuleEquiv.injective]
        rfl
      | true =>
        have hn := e.not_code_eq_true r
        rw [e.unaryCode.choiceTrie_mult, e.unaryCode.trieMult_inl_of_not r ⟨true, hb⟩ hn]
        have key : (⟨r.1, r.2.1.length + 1, e.lt_len_of_true_choice r hb⟩ : e.ChainRule) =
            e.trieChainRuleEquiv ⟨r.1, r.2.1 ++ [true], e.unaryCode.isNode_append hb hn⟩ :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext (by simp [trieChainRuleEquiv])))
        have h2 : Finsupp.single (⟨r.1, r.2.1 ++ [true], e.unaryCode.isNode_append hb hn⟩ :
            e.unaryCode.TrieRule) 1 S = Finsupp.single (e.trieChainRuleEquiv ⟨r.1, r.2.1 ++ [true],
              e.unaryCode.isNode_append hb hn⟩) 1 (e.trieChainRuleEquiv S) := by
          rw [← Finsupp.mapDomain_single (f := ⇑e.trieChainRuleEquiv),
            Finsupp.mapDomain_apply e.trieChainRuleEquiv.injective]
        refine Eq.trans ?_ h2.symm
        exact congrArg (fun a => Finsupp.single a 1 (e.trieChainRuleEquiv S)) key
    · exact absurd p.2 (e.code_ne_node r _)

theorem chainTrieIso_ruleEquiv (r : e.unaryCode.TrieRule) :
    e.chainTrieIso.ruleEquiv r = e.trieChainRuleEquiv r := rfl

/-! ### Rows and charges -/

/-- **The prefix mass of `1^k` is the tail** `Σ_{j ≥ k} Q(p_j|R)`. -/
theorem prefixMass_replicate (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (k : ℕ) :
    e.unaryCode.prefixMass Q R (List.replicate k true) = rowTail e Q R k := by
  classical
  rw [rowTail_eq_tsum_ite, PrefixCode.prefixMass]
  refine (Equiv.tsum_eq (e.enum R) (fun p => if List.replicate k true <+: e.unaryCode.code R p
    then Q R p else 0)).symm.trans (tsum_congr fun j => ?_)
  simp only [unaryCode_code, e.index_enum, replicate_prefix_unaryWord_iff]

/-- **The rows correspond**: the chain's rows are the rows the unary trie carries. -/
theorem chainRows_chainTrieIso (Q : ∀ R, G.Production R → ℝ≥0∞) (r : e.unaryCode.TrieRule)
    (q : (choiceTrie e.unaryCode).Production r) :
    chainRows e Q (e.chainTrieIso.ruleEquiv r) (e.chainTrieIso.productionEquiv r q) =
      e.unaryCode.trieRows Q r q := by
  have hw := (e.exists_replicate r).2
  have hM : e.unaryCode.prefixMass Q r.1 r.2.1 = rowTail e Q r.1 r.2.1.length := by
    have := e.prefixMass_replicate Q r.1 r.2.1.length
    rwa [← hw] at this
  rcases q with ⟨b, hb⟩ | p
  · cases b with
    | false =>
      change Q r.1 (e.chosen (e.trieChainRuleEquiv r)) / rowTail e Q r.1 r.2.1.length =
        e.unaryCode.prefixMass Q r.1 (r.2.1 ++ [false]) / e.unaryCode.prefixMass Q r.1 r.2.1
      rw [← e.code_enum_length r, PrefixCode.prefixMass_code, hM]
      rfl
    | true =>
      change rowTail e Q r.1 (r.2.1.length + 1) / rowTail e Q r.1 r.2.1.length =
        e.unaryCode.prefixMass Q r.1 (r.2.1 ++ [true]) / e.unaryCode.prefixMass Q r.1 r.2.1
      have hM1 : e.unaryCode.prefixMass Q r.1 (r.2.1 ++ [true]) =
          rowTail e Q r.1 (r.2.1.length + 1) := by
        have := e.prefixMass_replicate Q r.1 (r.2.1.length + 1)
        rwa [List.replicate_succ', ← hw] at this
      rw [hM1, hM]
  · exact absurd p.2 (e.code_ne_node r _)

/-- **A helper charge of the chain read on the unary trie**: the pass into the node `1^m` is the
pass at the chain rule `(R, m − 1)`. Only the length `m` of the word is read; where `m − 1` is not
below the number of productions of `R` the value is `0`. -/
def unaryHelperCharge (c : e.ChainRule → ℝ≥0) (R : V) (w : List Bool) : ℝ≥0 :=
  if h : ((w.length - 1 : ℕ) : ℕ∞) < e.len R then c ⟨R, w.length - 1, h⟩ else 0

/-- **The charges correspond**: the chain's charge with helper charges `c` is the trie's charge
with the helper charges `c` read on the nodes. -/
theorem chainCharge_chainTrieIso (γ : ∀ R, G.Production R → ℝ≥0) (c : e.ChainRule → ℝ≥0)
    (r : e.unaryCode.TrieRule) (q : (choiceTrie e.unaryCode).Production r) :
    chainCharge e γ c (e.chainTrieIso.ruleEquiv r) (e.chainTrieIso.productionEquiv r q) =
      e.unaryCode.trieCharge γ (e.unaryHelperCharge c) r q := by
  rcases q with ⟨b, hb⟩ | p
  · cases b with
    | false =>
      change γ r.1 (e.chosen (e.trieChainRuleEquiv r)) = _
      exact (e.unaryCode.trieCharge_inl_of_code_eq γ _ r ⟨false, hb⟩
        (e.code_enum_length r)).symm
    | true =>
      change c (e.trieChainRuleEquiv r) = _
      rw [e.unaryCode.trieCharge_choice_of_not γ _ r ⟨true, hb⟩ (e.not_code_eq_true r)]
      have hlen : (r.2.1 ++ [true]).length - 1 = r.2.1.length := by simp
      unfold unaryHelperCharge
      rw [dif_pos (by rw [hlen]; exact (e.exists_replicate r).1)]
      congr 1
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hlen.symm))
  · exact absurd p.2 (e.code_ne_node r _)

/-! ### Inlining undoes GROUP along the chain -/

theorem mem_range_start_iff (r : e.unaryCode.TrieRule) :
    e.chainTrieIso.ruleEquiv r ∈ Set.range e.start ↔ r ∈ e.unaryCode.trieCore := by
  rw [PrefixCode.mem_trieCore_iff]
  constructor
  · rintro ⟨R, hR⟩
    have := congrArg (fun x : e.ChainRule => x.2.1) hR
    simp only [ProductionEnumeration.start, chainTrieIso_ruleEquiv, trieChainRuleEquiv,
      Equiv.coe_fn_mk] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  · intro h
    refine ⟨r.1, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    simp [ProductionEnumeration.start, chainTrieIso_ruleEquiv, trieChainRuleEquiv, h]

theorem nonempty_chainBlock :
    ∀ R : Set.range e.start, Nonempty ((choiceChain e).Block (Set.range e.start) R)
  | ⟨_, R, rfl⟩ => ⟨e.chainTrieIso.blockEquiv e.mem_range_start_iff (e.unaryCode.root R)
      (e.unaryCode.trieBlockEquiv R (Classical.arbitrary _))⟩

/-- **Inlining undoes GROUP along the choice chain**: `G` is isomorphic to its choice chain inlined
onto the rules `(R, 0)`, production `p_k` to the block of `k` passes and the choice of `p_k`. -/
def chainInlineIso :
    SkeletonRuleIso G ((choiceChain e).inlineOnto (Set.range e.start) e.nonempty_chainBlock) :=
  e.unaryCode.trieInlineIso.trans
    (e.chainTrieIso.inlineOntoIso e.mem_range_start_iff _ e.nonempty_chainBlock)

theorem coe_chainInlineIso_ruleEquiv (R : V) :
    (e.chainInlineIso.ruleEquiv R : e.ChainRule) = e.start R := rfl

/-- **Inlining undoes GROUP along the choice chain, whole.** For a law `Q`, every charge `γ` and
helper charges `c`, the block law of the chain's rows at the block of `p` is `Q(p|R)`, and its
accumulated charge is the path charge of `p` in the unary code. -/
theorem chainInline_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : e.ChainRule → ℝ≥0) (R : V) (p : G.Production R) :
    (choiceChain e).blockLaw (chainRows e Q.rows) (Set.range e.start) (e.start R)
        (e.chainInlineIso.productionEquiv R p) = Q.rows R p ∧
      ((choiceChain e).inlineOntoCharge (chainCharge e γ c) (Set.range e.start)
        (e.chainInlineIso.ruleEquiv R) (e.chainInlineIso.productionEquiv R p) : ℝ≥0∞) =
        e.unaryCode.pathCharge γ (e.unaryHelperCharge c) R p := by
  refine ⟨(e.chainTrieIso.blockLaw_blockEquiv e.mem_range_start_iff
    (e.chainRows_chainTrieIso Q.rows) _).trans
      (e.unaryCode.trieInline_readings Q γ (e.unaryHelperCharge c) R p).1, ?_⟩
  refine (congrArg ENNReal.ofNNReal (e.chainTrieIso.inlineOntoCharge_blockEquiv
    e.mem_range_start_iff (e.chainCharge_chainTrieIso γ c) _ _)).trans ?_
  exact (e.unaryCode.trieInline_readings Q γ (e.unaryHelperCharge c) R p).2

end ProductionEnumeration

end CountableSkeleton

end PricedGrammars

end
