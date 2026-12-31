/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryForm

/-!
# The shape of the binary form: a core rule set and acyclic combs

In the binary form of `G` (`CountableSkeleton.binaryForm`) the rules standing for the rules of `G`
— the rules `(R, 0)` of the choice chain, not factored — form a set `V₀` with one rule per rule of
`G`, finite when `G` has finitely many rules. Every other rule is a helper of a choice chain or a
factor rule, and the references between rules outside `V₀` climb a pass chain: along them the
position in the chain, then the position in the factored body, strictly increases. So no cycle
avoids `V₀`: in the killed region every rule is a trivial component, and every cycle of the binary
form passes through `V₀`. A rule with infinitely many productions makes the rule set infinite: the
property of having finitely many rules is lost.

## Main results

* `CountableSkeleton.binaryCore_finite` — finitely many rules of `G` give a finite `V₀`.
* `CountableSkeleton.not_transGen_refs_outside_binaryCore` — no rule reaches itself through rules
  outside `V₀`: the region outside `V₀` has no cycle.
* `CountableSkeleton.infinite_factorRule_binaryForm` — a rule with infinitely many productions gives
  the binary form infinitely many rules.

## Modeling decisions

* `V₀` is `CountableSkeleton.binaryCore e`, the image of the rules `(R, 0)`; a reference "outside
  `V₀`" is `Refs a b` with `b ∉ V₀`.
* The pass chain is read through a rank: `2k` at the helper `(R, k)`, `2k + 1 + j` at the `j`-th
  factor rule of the choice at `(R, k)`.

## Scope

* That inlining onto `V₀` undoes the binary form (an isomorphism, block for original production,
  law kept) is not stated here.
* Combs are described by the absence of cycles outside `V₀`; their finer shape (one-way pass chains,
  binary trees hanging off them) is not stated as a declaration.

## Tags

countable skeleton, binary form, core rule set, killed region, acyclic
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration)

section Binarize

variable {W : Type*} {H : CountableSkeleton W}

theorem mem_refList_iff {R : W} (p : H.Production R) (S : W) :
    S ∈ refList p ↔ H.mult R p S ≠ 0 := by
  unfold refList
  rw [Multiset.mem_toList, Finsupp.mem_toMultiset, Finsupp.mem_support_iff]

/-- **The references of an original production of the binarised skeleton**: its own references,
or the first factor rule. -/
theorem binarize_mult_inl_ne_zero {R : W} (p : H.Production R) {b : H.FactorRule}
    (h : (binarize H).mult (.inl R) p b ≠ 0) :
    (∃ S, b = .inl S ∧ H.mult R p S ≠ 0) ∨ ∃ hj, b = .inr ⟨R, p, 1, hj⟩ := by
  classical
  change (if h : 3 ≤ (refList p).length then
      Finsupp.single (Sum.inl ((refList p)[0]'(by omega)) : H.FactorRule) 1 +
        Finsupp.single (Sum.inr ⟨R, p, 1, le_rfl, by omega⟩ : H.FactorRule) 1
    else (H.mult R p).mapDomain Sum.inl) b ≠ 0 at h
  split_ifs at h with h3
  · rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply] at h
    by_cases h1 : (Sum.inl ((refList p)[0]'(by omega)) : H.FactorRule) = b
    · exact Or.inl ⟨_, h1.symm, (mem_refList_iff p _).1 (List.getElem_mem _)⟩
    · by_cases h2 : (Sum.inr ⟨R, p, 1, le_rfl, by omega⟩ : H.FactorRule) = b
      · exact Or.inr ⟨⟨le_rfl, by omega⟩, h2.symm⟩
      · simp [h1, h2] at h
  · rcases b with S | f
    · rw [Finsupp.mapDomain_apply Sum.inl_injective] at h
      exact Or.inl ⟨S, rfl, h⟩
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h
      exact absurd rfl h

/-- **The references of a factor rule**: a reference of the factored production, or the next
factor rule. -/
theorem binarize_mult_inr_ne_zero {R : W} (p : H.Production R) {j : ℕ}
    (hj : 1 ≤ j ∧ j + 2 ≤ (refList p).length) (u : Unit) {b : H.FactorRule}
    (h : (binarize H).mult (.inr ⟨R, p, j, hj⟩) u b ≠ 0) :
    (∃ S, b = .inl S ∧ H.mult R p S ≠ 0) ∨ ∃ hj', b = .inr ⟨R, p, j + 1, hj'⟩ := by
  classical
  change ((Finsupp.single (Sum.inl ((refList p)[j]'(by omega)) : H.FactorRule) 1 +
      (if h : j + 3 ≤ (refList p).length then
        Finsupp.single (Sum.inr ⟨R, p, j + 1, by omega, by omega⟩ : H.FactorRule) 1
      else Finsupp.single (Sum.inl ((refList p)[j + 1]'(by omega)) : H.FactorRule) 1) :
        H.FactorRule →₀ ℕ)) b ≠ 0 at h
  rw [Finsupp.add_apply, Finsupp.single_apply] at h
  by_cases h1 : (Sum.inl ((refList p)[j]'(by omega)) : H.FactorRule) = b
  · exact Or.inl ⟨_, h1.symm, (mem_refList_iff p _).1 (List.getElem_mem _)⟩
  · rw [if_neg h1, zero_add] at h
    split_ifs at h with h3
    · rw [Finsupp.single_apply] at h
      by_cases h2 : (Sum.inr ⟨R, p, j + 1, by omega, by omega⟩ : H.FactorRule) = b
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2.symm⟩
      · simp [h2] at h
    · rw [Finsupp.single_apply] at h
      by_cases h2 : (Sum.inl ((refList p)[j + 1]'(by omega)) : H.FactorRule) = b
      · exact Or.inl ⟨_, h2.symm, (mem_refList_iff p _).1 (List.getElem_mem _)⟩
      · simp [h2] at h

end Binarize

/-- **The core rule set of the binary form**: the rules `(R, 0)` standing for the rules of `G`. -/
def binaryCore : Set (choiceChain e).FactorRule := Set.range fun R => Sum.inl (e.start R)

/-- **Finitely many rules give a finite core rule set.** -/
theorem binaryCore_finite [Finite V] : (binaryCore e).Finite := Set.finite_range _

/-- The rank along which the references outside the core rule set climb. -/
def binaryRank : (choiceChain e).FactorRule → ℕ
  | .inl r => 2 * r.2.1
  | .inr f => 2 * f.1.2.1 + 1 + f.2.2.1

/-- **The references of the choice chain**: a choice references rules `(S, 0)`, a pass the next
helper. -/
theorem choiceChain_mult_ne_zero {r : e.ChainRule} (p : (choiceChain e).Production r)
    {b : e.ChainRule} (h : (choiceChain e).mult r p b ≠ 0) :
    (∃ T, b = e.start T) ∨ ∃ hk, b = ⟨r.1, r.2.1 + 1, hk⟩ := by
  classical
  cases p with
  | none =>
    rw [choiceChain_mult_none] at h
    have hb := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h)
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hb
    exact Or.inl ⟨T, rfl⟩
  | some u =>
    rw [choiceChain_mult_some, Finsupp.single_apply] at h
    by_cases h1 : (⟨r.1, r.2.1 + 1, u.2⟩ : e.ChainRule) = b
    · exact Or.inr ⟨u.2, h1.symm⟩
    · simp [h1] at h

theorem start_mem_binaryCore (T : V) : (Sum.inl (e.start T) : (choiceChain e).FactorRule) ∈
    binaryCore e := ⟨T, rfl⟩

/-- **The references outside the core rule set climb**: a reference from `a` to a rule `b`
outside `V₀` raises the rank. -/
theorem binaryRank_lt_of_refs {a b : (choiceChain e).FactorRule} (h : (binaryForm e).Refs a b)
    (hb : b ∉ binaryCore e) : binaryRank e a < binaryRank e b := by
  classical
  obtain ⟨p, hp⟩ := h
  rcases a with r | ⟨r, q, j, hj⟩
  · rcases binarize_mult_inl_ne_zero (H := choiceChain e) p hp with ⟨S, rfl, hS⟩ | ⟨hj, rfl⟩
    · rcases choiceChain_mult_ne_zero e p hS with ⟨T, rfl⟩ | ⟨hk, rfl⟩
      · exact absurd (start_mem_binaryCore e T) hb
      · simp [binaryRank]
    · simp [binaryRank]
  · rcases binarize_mult_inr_ne_zero (H := choiceChain e) q hj p hp with ⟨S, rfl, hS⟩ | ⟨hj', rfl⟩
    · cases q with
      | none =>
        rcases choiceChain_mult_ne_zero e none hS with ⟨T, rfl⟩ | ⟨hk, rfl⟩
        · exact absurd (start_mem_binaryCore e T) hb
        · rw [choiceChain_mult_none] at hS
          have hb' := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hS)
          obtain ⟨T, -, hT⟩ := Finset.mem_image.1 hb'
          exact absurd (congrArg (fun c : e.ChainRule => c.2.1) hT) (by simp
              [ProductionEnumeration.start])
      | some u =>
        have h1 := length_refList (G := choiceChain e) (R := r) (some u)
        have h2 : (choiceChain e).refCount (R := r) (some u) = 1 := by
          simp [refCount, choiceChain_mult_some]
        omega
    · simp [binaryRank]

/-- **No cycle avoids the core rule set**: no rule of the binary form reaches itself through
references to rules outside `V₀`; every rule outside `V₀` is a trivial component of the killed
region. -/
theorem not_transGen_refs_outside_binaryCore (a : (choiceChain e).FactorRule) :
    ¬Relation.TransGen (fun a b => (binaryForm e).Refs a b ∧ b ∉ binaryCore e) a a := by
  intro h
  have key : ∀ {a b}, Relation.TransGen
      (fun a b => (binaryForm e).Refs a b ∧ b ∉ binaryCore e) a b →
      binaryRank e a < binaryRank e b := by
    intro a b h
    induction h with
    | single hab => exact binaryRank_lt_of_refs e hab.1 hab.2
    | tail _ hbc ih => exact ih.trans (binaryRank_lt_of_refs e hbc.1 hbc.2)
  exact lt_irrefl _ (key h)

/-- **The property of having finitely many rules is lost**: a rule with infinitely many productions
gives the binary form infinitely many rules. -/
theorem infinite_factorRule_binaryForm {R : V} (hR : e.len R = ⊤) :
    Infinite (choiceChain e).FactorRule := by
  refine Infinite.of_injective (fun k : ℕ => (Sum.inl ⟨R, k, by simp [hR]⟩ :
    (choiceChain e).FactorRule)) fun k l hkl => ?_
  simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hkl
  exact congrArg Subtype.val hkl

end CountableSkeleton

end PricedGrammars

end
