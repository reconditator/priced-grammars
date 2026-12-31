/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinarizeInlining
public import PricedGrammars.Countable.BinaryFormShape
public import PricedGrammars.Countable.ChoiceChainTrie

/-!
# Inlining onto the core rule set undoes the binary form

The binary form of a skeleton is GROUP taken to the limit along a choice trie (the enumeration
chain is the trie of the unary code) followed by FACTOR on every production. Inline the binarised
skeleton onto the original rules `inl a` of a set `W₀`: by inlining twice is inlining once, this is
FACTOR undone at all original rules (`CountableSkeleton.factorInlineIso`) followed by inlining
onto `W₀`. So inlining the binary form onto its core rule set gives back the skeleton: block for
original production, references for references, and the block law of the rows the binary form
carries is the row of a law. The accumulated charge of a block is the accumulated charge of the
corresponding block of the GROUP layer under its charge plus the helper charges of the comb.

## Main definitions

* `CountableSkeleton.binarizeInlineIso` — for any skeleton `H` and set `W₀` of its rules, each with
  a block at `W₀`, the grammar `H` inlined onto `W₀` and the binarised skeleton inlined onto the
  original rules of `W₀`.
* `CountableSkeleton.ProductionEnumeration.binaryFormInlineIso` — `G` and its binary form (along a
  production enumeration) inlined onto the core rule set.
* `CountableSkeleton.PrefixCode.trieBinaryInlineIso` — `G` and the binarised choice trie of a
  prefix code inlined onto its roots.

## Main results

* `CountableSkeleton.blockLaw_binarizeInlineIso`,
  `CountableSkeleton.inlineOntoCharge_binarizeInlineIso` — block law and accumulated charge through
  `CountableSkeleton.binarizeInlineIso`; any row function, any charge, any helper charges.
* `CountableSkeleton.ProductionEnumeration.binaryFormInline_readings` — for a law `Q`: the block law
  at the core rule set of the rows the binary form carries is `Q`; the accumulated charge of the
  block of `p` is its unary path charge under the charge with the comb's helper charges added.
* `CountableSkeleton.PrefixCode.trieBinaryInline_readings` — the same along any prefix code.

## Modeling decisions

* The core rule set of a binarised skeleton is a set `V₂` of its rules described by membership
  (`x ∈ V₂ ↔ x = inl a` with `a ∈ W₀`), so that the binary form's own `binaryCore` is used as it
  stands.

## Scope

* The expected charge of the binary form under the carried law, and its identification with the
  visit-weighted mean path charges of the rows, are not stated here.
* The rows the binary form carries are the row data of the binary form, not an operation on a law:
  the statements read the given law back through the inlining.

## Tags

countable skeleton, binary form, grouping, factoring, inlining, isomorphism, block law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

section Generic

variable {W : Type*} {H : CountableSkeleton W} {W₀ : Set W}
  (hneH : ∀ a : W₀, Nonempty (H.Block W₀ a)) {V₂ : Set H.FactorRule}
  (hV₂ : ∀ x, x ∈ V₂ ↔ ∃ a ∈ W₀, x = Sum.inl a)

include hV₂ in
theorem subset_factorCore : V₂ ⊆ factorCore H := fun x hx => by
  obtain ⟨a, -, rfl⟩ := (hV₂ x).1 hx
  exact ⟨a, rfl⟩

include hV₂ in
theorem factorInlineIso_mem_iff (a : W) :
    (factorInlineIso H).ruleEquiv a ∈ {k : factorCore H | ↑k ∈ V₂} ↔ a ∈ W₀ := by
  change Sum.inl a ∈ V₂ ↔ a ∈ W₀
  rw [hV₂]
  constructor
  · rintro ⟨a', ha', h⟩
    rwa [Sum.inl_injective h]
  · exact fun ha => ⟨a, ha, rfl⟩

include hneH hV₂ in
theorem nonempty_binarizeBlock : ∀ x : V₂, Nonempty ((binarize H).Block V₂ x) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, rfl⟩ := (hV₂ x).1 hx
  exact (hneH ⟨a, ha⟩).map fun b =>
    (binarize H).inlineOntoBlockEquiv (subset_factorCore hV₂) nonempty_factorBlock
      ((factorInlineIso H).ruleEquiv a)
      ((factorInlineIso H).blockEquiv (factorInlineIso_mem_iff hV₂) a b)

/-- **Inlining the binarised skeleton onto original rules undoes FACTOR**: for every set `W₀` of
rules of `H`, each with a block at `W₀`, the grammar `H` inlined onto `W₀` and the binarised
skeleton inlined onto the original rules of `W₀`, block for block. -/
def binarizeInlineIso :
    SkeletonRuleIso (H.inlineOnto W₀ hneH)
      ((binarize H).inlineOnto V₂ (nonempty_binarizeBlock hneH hV₂)) :=
  ((factorInlineIso H).inlineOntoIso (factorInlineIso_mem_iff hV₂) hneH
    ((binarize H).nonempty_inlineOnto_block (subset_factorCore hV₂) nonempty_factorBlock
      (nonempty_binarizeBlock hneH hV₂))).trans
    (twiceInlineIso (subset_factorCore hV₂) nonempty_factorBlock
      (nonempty_binarizeBlock hneH hV₂))

theorem coe_binarizeInlineIso_ruleEquiv (a : W₀) :
    ((binarizeInlineIso hneH hV₂).ruleEquiv a : H.FactorRule) = Sum.inl (a : W) := rfl

/-- **The block law is kept**: where every rule of `W₀` has a block, at the set `V₂` of the original
rules of `W₀` the block law of the rows FACTOR carries is the block law at `W₀` of the rows; any row
function. -/
theorem blockLaw_binarizeInlineIso (Q : ∀ a, H.Production a → ℝ≥0∞) (a : W₀)
    (b : H.Block W₀ a) :
    (binarize H).blockLaw (binarizeRows Q) V₂ ((binarizeInlineIso hneH hV₂).ruleEquiv a)
        ((binarizeInlineIso hneH hV₂).productionEquiv a b) = H.blockLaw Q W₀ a b :=
  ((binarize H).blockLaw_inlineOntoBlockEquiv (subset_factorCore hV₂) nonempty_factorBlock
    (binarizeRows Q) _).trans
    ((factorInlineIso H).blockLaw_blockEquiv (factorInlineIso_mem_iff hV₂)
      (fun a q => blockLaw_factorBlock Q a q) b)

/-- **The accumulated charge** at the set `V₂` of the original rules of `W₀` under the binarised
charge is the accumulated charge at `W₀` under the charge with the helper charges of each
production's comb added; any charge, any helper charges. Here every rule of `W₀` has a block. -/
theorem inlineOntoCharge_binarizeInlineIso (γ : ∀ a, H.Production a → ℝ≥0)
    (c : H.FactorRule → ℝ≥0) (a : W₀) (b : H.Block W₀ a) :
    (binarize H).inlineOntoCharge (binarizeCharge H γ c) V₂
        ((binarizeInlineIso hneH hV₂).ruleEquiv a)
        ((binarizeInlineIso hneH hV₂).productionEquiv a b) =
      H.inlineOntoCharge (fun a q => γ a q + factorHelperCharge c a q) W₀ a b :=
  ((binarize H).inlineOntoCharge_inlineOntoBlockEquiv (subset_factorCore hV₂)
    nonempty_factorBlock (binarizeCharge H γ c) _ _).trans
    ((factorInlineIso H).inlineOntoCharge_blockEquiv (factorInlineIso_mem_iff hV₂)
      (fun a q => by
        rw [← ENNReal.coe_inj, coe_inlineOntoCharge]
        exact accumulatedCharge_factorBlock γ c a q) a b)

end Generic

/-! ### The binary form along a production enumeration -/

namespace ProductionEnumeration

variable {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration)

theorem mem_binaryCore_iff (x : (choiceChain e).FactorRule) :
    x ∈ binaryCore e ↔ ∃ a ∈ Set.range e.start, x = Sum.inl a := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨e.start R, ⟨R, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨R, rfl⟩, rfl⟩
    exact ⟨R, rfl⟩

/-- **Inlining onto the core rule set undoes the binary form**: `G` is isomorphic to its binary
form inlined onto the core rule set, production `p_k` to the block of `k` passes, the choice of
`p_k` and its comb, references for references. -/
def binaryFormInlineIso :
    SkeletonRuleIso G ((binaryForm e).inlineOnto (binaryCore e)
      (nonempty_binarizeBlock e.nonempty_chainBlock e.mem_binaryCore_iff)) :=
  e.chainInlineIso.trans (binarizeInlineIso e.nonempty_chainBlock e.mem_binaryCore_iff)

theorem coe_binaryFormInlineIso_ruleEquiv (R : V) :
    (e.binaryFormInlineIso.ruleEquiv R : (choiceChain e).FactorRule) = Sum.inl (e.start R) :=
  rfl

/-- **The helper charges of the comb of `p`** in the binary form: those of the comb of the choice
of `p` at its chain rule. -/
def combCharge (c : (choiceChain e).FactorRule → ℝ≥0) (R : V) (p : G.Production R) : ℝ≥0 :=
  factorHelperCharge c ⟨R, e.index p, e.index_lt p⟩ (none : (choiceChain e).Production _)

theorem chainCharge_add_factorHelperCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (c₀ : e.ChainRule → ℝ≥0) (c : (choiceChain e).FactorRule → ℝ≥0) (r : e.ChainRule)
    (q : (choiceChain e).Production r) :
    chainCharge e γ c₀ r q + factorHelperCharge c r q =
      chainCharge e (fun R p => γ R p + e.combCharge c R p) c₀ r q := by
  obtain ⟨R, k, hk⟩ := r
  rcases q with _ | u
  · have h : (⟨R, e.index (e.enum R ⟨k, hk⟩), e.index_lt _⟩ : e.ChainRule) = ⟨R, k, hk⟩ :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext (e.index_enum R _)))
    change γ R (e.enum R ⟨k, hk⟩) + factorHelperCharge c ⟨R, k, hk⟩ none =
      γ R (e.enum R ⟨k, hk⟩) + factorHelperCharge c ⟨R, e.index (e.enum R ⟨k, hk⟩), _⟩ none
    rw [h]
  · have h1 : (refList (G := choiceChain e) (R := ⟨R, k, hk⟩) (some u)).length = 1 :=
      (length_refList (G := choiceChain e) (R := ⟨R, k, hk⟩) (some u)).trans
        (by simp [refCount, choiceChain_mult_some])
    have h0 : factorHelperCharge c ⟨R, k, hk⟩ (some u) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [Finset.mem_Ico] at hj
        omega
    change c₀ ⟨R, k, hk⟩ + factorHelperCharge c ⟨R, k, hk⟩ (some u) = c₀ ⟨R, k, hk⟩
    rw [h0, add_zero]

/-- **Inlining onto the core rule set undoes the binary form, whole.** For a law `Q`, every
charge `γ`, pass helper charges `c₀` and factor helper charges `c`: corresponding productions have
corresponding references; the block law at the core rule set of the rows the binary form carries is
`Q`; and the accumulated charge of the block of `p` is its unary path charge under the charge
`γ + (helper charges of the comb)`. -/
theorem binaryFormInline_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c₀ : e.ChainRule → ℝ≥0) (c : (choiceChain e).FactorRule → ℝ≥0) (R : V)
    (p : G.Production R) :
    (∀ S, ((binaryForm e).inlineOnto (binaryCore e) _).mult (e.binaryFormInlineIso.ruleEquiv R)
        (e.binaryFormInlineIso.productionEquiv R p) (e.binaryFormInlineIso.ruleEquiv S) =
        G.mult R p S) ∧
      (binaryForm e).blockLaw (binarizeRows (chainRows e Q.rows)) (binaryCore e)
        (Sum.inl (e.start R)) (e.binaryFormInlineIso.productionEquiv R p) = Q.rows R p ∧
      ((binaryForm e).inlineOntoCharge (binarizeCharge (choiceChain e) (chainCharge e γ c₀) c)
        (binaryCore e) (e.binaryFormInlineIso.ruleEquiv R)
        (e.binaryFormInlineIso.productionEquiv R p) : ℝ≥0∞) =
        e.unaryCode.pathCharge (fun R p => γ R p + e.combCharge c R p) (e.unaryHelperCharge c₀)
          R p := by
  refine ⟨e.binaryFormInlineIso.mult_eq R p, ?_, ?_⟩
  · exact (blockLaw_binarizeInlineIso e.nonempty_chainBlock e.mem_binaryCore_iff
      (chainRows e Q.rows) _ _).trans
      (e.chainInline_readings Q (fun _ _ => 0) (fun _ => 0) R p).1
  · refine (congrArg ENNReal.ofNNReal (inlineOntoCharge_binarizeInlineIso e.nonempty_chainBlock
      e.mem_binaryCore_iff (chainCharge e γ c₀) c _ _)).trans ?_
    have hfun : (fun a q => chainCharge e γ c₀ a q + factorHelperCharge c a q) =
        chainCharge e (fun R p => γ R p + e.combCharge c R p) c₀ :=
      funext fun a => funext fun q => e.chainCharge_add_factorHelperCharge γ c₀ c a q
    rw [hfun]
    exact (e.chainInline_readings Q _ c₀ R p).2

/-- **At a rule with infinitely many productions the pass chain of the binary form is an infinite
descending chain**: in the killed region at the core rule set each helper references the next, and
no rule lies on a cycle (every component is trivial). -/
theorem binaryForm_descendingPassChain {R : V} (hR : e.len R = ⊤) :
    (∀ k : ℕ, ((binaryForm e).killedRegion (binaryCore e)).Refs
      (Sum.inl ⟨R, k, by simp [hR]⟩) (Sum.inl ⟨R, k + 1, by simp [hR]⟩)) ∧
    ∀ a, ¬ Relation.TransGen ((binaryForm e).killedRegion (binaryCore e)).Refs a a := by
  classical
  constructor
  · intro k
    have hk1 : ((k + 1 : ℕ) : ℕ∞) < e.len R := by simp [hR]
    have hnot : (Sum.inl ⟨R, k + 1, hk1⟩ : (choiceChain e).FactorRule) ∉ binaryCore e := by
      rintro ⟨R', h⟩
      have := congrArg (fun x : e.ChainRule => x.2.1) (Sum.inl_injective h)
      simp [ProductionEnumeration.start] at this
    let u : (choiceChain e).Production ⟨R, k, by simp [hR]⟩ := some ⟨(), hk1⟩
    have h1 : (refList (G := choiceChain e) (R := ⟨R, k, by simp [hR]⟩) u).length = 1 :=
      (length_refList (G := choiceChain e) (R := ⟨R, k, by simp [hR]⟩) u).trans
        (by simp [u, refCount, choiceChain_mult_some])
    refine ⟨toKilled (H := choiceChain e) u, ?_⟩
    rw [killedRegion_mult_apply (G := binaryForm e) _ _ (toKilled (H := choiceChain e) u),
      if_neg hnot, binarize_mult_inl, dif_neg (by rw [h1]; omega),
      Finsupp.mapDomain_apply Sum.inl_injective]
    simp [u, choiceChain_mult_some]
  · intro a h
    have key : ∀ x y, ((binaryForm e).killedRegion (binaryCore e)).Refs x y →
        (binaryForm e).Refs x y ∧ y ∉ binaryCore e := by
      intro x y hxy
      obtain ⟨q, hq⟩ := hxy
      rw [killedRegion_mult_apply] at hq
      by_cases hy : y ∈ binaryCore e
      · rw [if_pos hy] at hq
        exact absurd rfl hq
      · rw [if_neg hy] at hq
        exact ⟨⟨q, hq⟩, hy⟩
    have lift : ∀ {x y}, Relation.TransGen ((binaryForm e).killedRegion (binaryCore e)).Refs x y →
        Relation.TransGen (fun a b => (binaryForm e).Refs a b ∧ b ∉ binaryCore e) x y := by
      intro x y hxy
      induction hxy with
      | single hab => exact .single (key _ _ hab)
      | tail _ hbc ih => exact ih.tail (key _ _ hbc)
    exact not_transGen_refs_outside_binaryCore e a (lift h)

end ProductionEnumeration

/-! ### The binary form along a prefix code -/

namespace PrefixCode

variable {V : Type*} {G : CountableSkeleton V} (C : G.PrefixCode)

theorem mem_image_trieCore_iff (x : (choiceTrie C).FactorRule) :
    x ∈ Sum.inl '' C.trieCore ↔ ∃ a ∈ C.trieCore, x = Sum.inl a :=
  ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- **The binarised choice trie has at most two productions per rule.** -/
theorem natCard_production_binarize_choiceTrie_le_two (r : (choiceTrie C).FactorRule) :
    Nat.card ((binarize (choiceTrie C)).Production r) ≤ 2 := by
  refine (natCard_production_binarize_le r).trans ?_
  rcases r with r | f
  · exact C.natCard_production_choiceTrie_le_two r
  · simp

/-- **The binarised choice trie has at most two references per production.** -/
theorem refCount_binarize_choiceTrie_le_two (r : (choiceTrie C).FactorRule)
    (p : (binarize (choiceTrie C)).Production r) : (binarize (choiceTrie C)).refCount p ≤ 2 :=
  refCount_binarize_le_two r p

/-- **Inlining onto the roots undoes the binarised choice trie**: `G` is isomorphic to the
binarised choice trie of a prefix code inlined onto its roots, production `p` to the path of choices
to `p` with the comb of its last choice. -/
def trieBinaryInlineIso :
    SkeletonRuleIso G ((binarize (choiceTrie C)).inlineOnto (Sum.inl '' C.trieCore)
      (nonempty_binarizeBlock C.nonempty_trieBlock C.mem_image_trieCore_iff)) :=
  C.trieInlineIso.trans (binarizeInlineIso C.nonempty_trieBlock C.mem_image_trieCore_iff)

/-- **Inlining onto the roots undoes the binarised choice trie, whole.** For a law `Q`, every
charge `γ`, trie helper charges `c` and factor helper charges `c'`: corresponding productions have
corresponding references; the block law at the roots of the rows the binarised trie carries is `Q`;
and the accumulated charge of the block of `p` is that of the trie's block of `p` under the trie's
charge with the comb's helper charges added. -/
theorem trieBinaryInline_readings (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0) (R : V)
    (p : G.Production R) :
    (∀ S, ((binarize (choiceTrie C)).inlineOnto (Sum.inl '' C.trieCore) _).mult
        (C.trieBinaryInlineIso.ruleEquiv R) (C.trieBinaryInlineIso.productionEquiv R p)
        (C.trieBinaryInlineIso.ruleEquiv S) = G.mult R p S) ∧
      (binarize (choiceTrie C)).blockLaw (binarizeRows (C.trieRows Q.rows))
        (Sum.inl '' C.trieCore) (Sum.inl (C.root R)) (C.trieBinaryInlineIso.productionEquiv R p) =
        Q.rows R p ∧
      (binarize (choiceTrie C)).inlineOntoCharge
        (binarizeCharge (choiceTrie C) (C.trieCharge γ c) c') (Sum.inl '' C.trieCore)
        (C.trieBinaryInlineIso.ruleEquiv R) (C.trieBinaryInlineIso.productionEquiv R p) =
        (choiceTrie C).inlineOntoCharge
          (fun a q => C.trieCharge γ c a q + factorHelperCharge c' a q) C.trieCore
          (C.trieInlineIso.ruleEquiv R) (C.trieInlineIso.productionEquiv R p) :=
  ⟨C.trieBinaryInlineIso.mult_eq R p,
    (blockLaw_binarizeInlineIso C.nonempty_trieBlock C.mem_image_trieCore_iff
      (C.trieRows Q.rows) _ _).trans (C.trieInline_readings Q (fun _ _ => 0) (fun _ _ => 0) R p).1,
    inlineOntoCharge_binarizeInlineIso C.nonempty_trieBlock C.mem_image_trieCore_iff _ c' _ _⟩

end PrefixCode

end CountableSkeleton

end PricedGrammars

end
