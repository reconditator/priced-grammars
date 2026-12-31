/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus

/-!
# An unseen production at a rule with infinitely many productions: the estimates are not share
profiles

A corpus is finitely many finished derivations, so it applies finitely many productions of each
rule. At a visited rule with infinitely many productions some production has count zero. There
the share map at the corpus counts gives that production share zero, whatever the state it is
read at, so neither the plug-in estimate nor the pooled estimate is a share profile (a share
profile is strictly positive on every production).

## Main results

* `CountableSkeleton.Derivation.finite_useCount_ne_zero` — a derivation uses finitely many
  productions of each rule; no hypothesis.
* `CountableSkeleton.Corpus.finite_count_ne_zero` — a corpus uses finitely many productions of each
  rule; no hypothesis.
* `CountableSkeleton.Corpus.exists_count_eq_zero` — at a rule with infinitely many productions a
  corpus has a production of count zero; no other hypothesis.
* `CountableSkeleton.Corpus.not_isShareProfile_plugInEstimate` — at a visited rule with infinitely
  many productions, neither estimate of the corpus is a share profile, at every charge and every
  base.

## Modeling decisions

* **The two estimates** are `CountableSkeleton.Corpus.plugInEstimate` and
  `CountableSkeleton.Corpus.pooledEstimate`: the share map at counts
  (`CountableSkeleton.shareAtCounts`) at the corpus counts, read at the least solution of the
  count system and at the pooled subtree charge. At a visited rule both are a count times an
  expected charge over a normalising series, so a production of count zero gets share zero.
* **Visited** means a nonzero rule count `CountableSkeleton.Corpus.ruleCount`; at an unvisited
  rule the estimates read the base, which may be a share profile.
* **A rule with infinitely many productions** is the instance `Infinite (G.Production R)`.

## Scope

* At a positive charge and a closed base profile the estimates remain closed share profiles
  (`CountableSkeleton.Corpus.isClosedShareProfile_plugInEstimate`,
  `CountableSkeleton.Corpus.pooledEstimate_isClosedShareProfile`); only strict positivity fails.
* Nothing is said here about the limit of the estimates as the corpus grows.

## Tags

corpus, counts, unseen production, rule with infinitely many productions, plug-in estimate, pooled
estimate, share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace Derivation

/-- **A derivation uses finitely many productions of each rule.** -/
theorem finite_useCount_ne_zero (R : V) {s : V} (τ : G.Derivation s) :
    {p : G.Production R | τ.useCount p ≠ 0}.Finite := by
  classical
  induction τ with
  | @node U q ch ih =>
    have h1 : {p : G.Production R | (⟨U, q⟩ : Σ T, G.Production T) = ⟨R, p⟩}.Finite := by
      refine Set.Subsingleton.finite fun p1 h1 p2 h2 => ?_
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((Set.mem_ofPred_eq ▸ h1).symm.trans h2)).2
    refine (h1.union ((G.mult U q).support.finite_toSet.biUnion
      fun S _ => Set.finite_iUnion fun i => ih S i)).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq, useCount_eq_nodeSum, nodeSum_node', root_node] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      useCount_eq_nodeSum]
    by_contra hcon
    push Not at hcon
    refine hp ?_
    simp only [hcon.1, ↓reduceIte, zero_add]
    exact Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => hcon.2 S hS i

end Derivation

namespace Corpus

variable {s : V} (c : G.Corpus s)

/-- A corpus uses finitely many productions of each rule. -/
theorem finite_count_ne_zero (R : V) : {p | c.count R p ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun i => Derivation.finite_useCount_ne_zero R (c.tree i)).subset ?_
  intro p hp
  rw [Set.mem_ofPred_eq, count_apply] at hp
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact Set.mem_iUnion.2 ⟨i, (mul_ne_zero_iff.1 hi).2⟩

/-- **A corpus leaves a production unseen at every rule with infinitely many productions**: at a
rule with infinitely many productions some production has count zero. -/
theorem exists_count_eq_zero (R : V) [Infinite (G.Production R)] : ∃ p, c.count R p = 0 := by
  have hfin : {p : G.Production R | c.count R p ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i => Derivation.finite_useCount_ne_zero R (c.tree i)).subset ?_
    intro p hp
    rw [Set.mem_ofPred_eq, count_apply] at hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Set.mem_iUnion.mpr ⟨i, right_ne_zero_of_mul hi⟩
  obtain ⟨p, hp⟩ := hfin.exists_notMem
  exact ⟨p, by simpa using hp⟩

/-- **Neither estimate of a corpus is a share profile at a visited rule with infinitely many
productions**: at a visited rule with infinitely many productions, the plug-in estimate and the
pooled estimate each give share zero to an unseen production, at every charge and every base
(`CountableSkeleton.Corpus.plugInEstimate_eq_zero_and_pooledEstimate_eq_zero`). -/
theorem not_isShareProfile_plugInEstimate (γ : ∀ R, G.Production R → ℝ≥0)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) {R : V} (hR : c.ruleCount R ≠ 0)
    [Infinite (G.Production R)] :
    ¬ G.IsShareProfile (c.plugInEstimate γ m0) ∧ ¬ G.IsShareProfile (c.pooledEstimate γ m0) := by
  obtain ⟨p, hp⟩ := c.exists_count_eq_zero R
  have key : ∀ x, ¬ G.IsShareProfile (G.shareAtCounts γ m0 x c.count) := by
    intro x h
    have h0 := (h.1 R p).1
    rw [shareAtCounts, if_neg (show G.ruleMass c.count R ≠ 0 from hR), hp, zero_mul,
      ENNReal.zero_div] at h0
    exact lt_irrefl 0 h0
  exact ⟨key _, key _⟩

end Corpus

end CountableSkeleton

end PricedGrammars

end
