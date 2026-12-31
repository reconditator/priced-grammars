/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.Countable.FragmentSkeleton
import PricedGrammars.Countable.FragmentLiftCount

/-!
# The base law's divergence from a lift at countably many blocks

A lift of a countable skeleton `G` is a fragment system on all rules holding every one-node
fragment, together with any set of further fragments (the lifted blocks), countably many or not.
Its derivations expand onto those of `G` (`CountableSkeleton.fragmentExpand`), and the block-free
embedding reads a derivation of `G` in the lift with one-node fragments only; expanding the
embedding gives the derivation back. Hence, for a law table `P` on the derivations of `G` and a
law table `μ` on those of the lift, both of finite total, the divergence of `P` from the
expansion's image of `μ` is at most the divergence of the embedding's image of `P` from `μ`, in
`[0, ∞]`: the data-processing inequality along the expansion.

## Main definitions

* `CountableSkeleton.FragmentSystem.oneNodeEmbed` — the block-free embedding of the derivations of
  `G` into those of a lift.

## Main results

* `CountableSkeleton.FragmentSystem.fragmentExpand_oneNodeEmbed` — the expansion undoes the
  block-free embedding.
* `CountableSkeleton.FragmentSystem.discDiv_coverSum_fragmentExpand_le` — the data-processing
  inequality `KL(P ‖ (ex)_* μ) ≤ KL(ι_* P ‖ μ)` in `[0, ∞]`, at any set of lifted fragments.
* `CountableSkeleton.FragmentSystem.lift_countable_blocks` — the count of lift derivations over a
  base derivation and the data-processing inequality together.

## Modeling decisions

* **Laws as tables.** A law on the countable set of derivations is its table of point masses;
  images along a map are fibre sums (`InformationTheory.coverSum`) and the divergence is
  `InformationTheory.discDiv`. The tables need only finite totals.
* **The embedding reads holes in the system's enumeration.** The children of the one-node
  fragment of `p` at a rule are numbered by the fragment's own enumeration of its holes; the
  embedding places at each hole the derivation at the reference of `p` it stands for.

## Scope

The sharper right end and the sandwich of the reverse divergence (through the entropy and the
expected base size) are not stated here; neither is the visit-weighted form of the right side.

## Tags

countable skeleton, lift, fragment, relative entropy, data processing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

universe u v

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

namespace FragmentSystem

variable (K : G.FragmentSystem Set.univ)
  (hK : ∀ R, ∀ p : G.Production R, ⟨R, Fragment.ofProduction p⟩ ∈ K.frags)

/-- **The block-free embedding**: a derivation of `G` read in the lift with one-node fragments only.
Here the fragment system is on all rules and holds every one-node fragment. -/
def oneNodeEmbed : ∀ {R : V}, G.Derivation R → (fragmentSkeleton K).Derivation ⟨R, trivial⟩
  | R, .node p ch => .node ⟨Fragment.ofProduction p, hK R p⟩ fun S j =>
      oneNodeEmbed (ch S.1 (Fin.cast (congrArg (G.mult R p)
        (((Fragment.ofProduction p).holeEquiv S.1).symm j).2)
        (((Fragment.ofProduction p).holeEquiv S.1).symm j).1.1.2))

/-- **The expansion undoes the block-free embedding.** Here the fragment system holds every one-node
fragment. -/
theorem fragmentExpand_oneNodeEmbed {R : V} (τ : G.Derivation R) :
    fragmentExpand K (oneNodeEmbed K hK τ) = τ := by
  induction τ with
  | node p ch ih =>
    rw [oneNodeEmbed, fragmentExpand_node]
    change Derivation.node (G := G) p _ = Derivation.node p ch
    congr 1
    funext T i
    change fragmentExpand K (oneNodeEmbed K hK _) = _
    rw [ih]
    have aux : ∀ (y : {s : (Fragment.ofProduction p).Hole //
        (Fragment.ofProduction p).holeRule s = T})
        (_ : y = ⟨⟨⟨⟨T, Fragment.mem_support_of_fin i⟩, i⟩, PUnit.unit⟩, rfl⟩)
        (h : G.mult _ p y.1.1.1.1 = G.mult _ p T), ch T (Fin.cast h y.1.1.2) = ch T i := by
      rintro _ rfl h
      rfl
    exact aux _ (Equiv.symm_apply_apply _ _) _

open InformationTheory in
/-- **The base law's divergence from the lift's image is at most the lift's divergence from the
embedded base law**: for law tables `P` on the derivations of `G` and `μ` on those of a lift, of
finite totals, `KL(P ‖ (ex)_* μ) ≤ KL(ι_* P ‖ μ)` in `[0, ∞]`, at any set of lifted fragments. -/
theorem discDiv_coverSum_fragmentExpand_le {R : V} (P : G.Derivation R → ℝ≥0∞)
    (μ : (fragmentSkeleton K).Derivation ⟨R, trivial⟩ → ℝ≥0∞) (hP : ∑' σ, P σ ≠ ⊤)
    (hμ : ∑' τ, μ τ ≠ ⊤) :
    discDiv P (coverSum μ (fragmentExpand K)) ≤ discDiv (coverSum P (oneNodeEmbed K hK)) μ := by
  classical
  have hcov : ∀ {α β : Type _} (Q : α → ℝ≥0∞) (f : α → β) (b : β),
      coverSum Q f b = ∑' a, Q a * if f a = b then 1 else 0 := by
    intro α β Q f b
    rw [coverSum, show (∑' a : {x : α // f x = b}, Q a) = ∑' a : ({x | f x = b} : Set α), Q a
      from rfl, tsum_subtype]
    exact tsum_congr fun a => by by_cases h : f a = b <;> simp [h]
  have hι : coverSum (coverSum P (oneNodeEmbed K hK)) (fragmentExpand K) = P := by
    funext σ
    rw [hcov, tsum_coverSum_mul]
    simp only [fragmentExpand_oneNodeEmbed, mul_ite, mul_one, mul_zero]
    exact tsum_ite_eq σ P
  calc discDiv P (coverSum μ (fragmentExpand K))
      = discDiv (coverSum (coverSum P (oneNodeEmbed K hK)) (fragmentExpand K))
          (coverSum μ (fragmentExpand K)) := by rw [hι]
    _ ≤ discDiv (coverSum P (oneNodeEmbed K hK)) μ :=
        discDiv_coverSum_le _ _ _ (by rw [tsum_coverSum]; exact hP) hμ

open InformationTheory in
/-- **A lift at countably many blocks.** For a lift of `G` (a system on all rules holding every
one-node fragment, with any further fragments): a derivation `σ` of `G` has finitely many
derivations of the lift over it, at most `2^{|σ|−1}`; and for law tables of finite totals the
data-processing inequality `KL(P ‖ (ex)_* μ) ≤ KL(ι_* P ‖ μ)` holds in `[0, ∞]`. -/
theorem lift_countable_blocks {R : V} :
    (∀ τ : G.Derivation R,
      Finite {d : (fragmentSkeleton K).Derivation ⟨R, trivial⟩ // fragmentExpand K d = τ} ∧
        Nat.card {d : (fragmentSkeleton K).Derivation ⟨R, trivial⟩ // fragmentExpand K d = τ} ≤
          2 ^ (τ.nodeCount - 1)) ∧
    (∀ (P : G.Derivation R → ℝ≥0∞) (μ : (fragmentSkeleton K).Derivation ⟨R, trivial⟩ → ℝ≥0∞),
      ∑' σ, P σ ≠ ⊤ → ∑' τ, μ τ ≠ ⊤ →
      discDiv P (coverSum μ (fragmentExpand K)) ≤ discDiv (coverSum P (oneNodeEmbed K hK)) μ) :=
  ⟨fun τ => card_fragmentExpand_fiber_le K (R := ⟨R, trivial⟩) τ,
    fun P μ hP hμ => discDiv_coverSum_fragmentExpand_le K hK P μ hP hμ⟩

end FragmentSystem

end CountableSkeleton

end PricedGrammars

end
