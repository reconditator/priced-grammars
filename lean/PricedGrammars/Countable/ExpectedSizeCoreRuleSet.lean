/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.LastVisitFactorization
import PricedGrammars.Countable.InexactnessResidual
import PricedGrammars.Countable.InliningMeans

/-!
# Finite expected size, read at a core rule set

For a proper law `Q` and a set `V₀` of rules, the expected size at a rule of `V₀` is the potential,
under the first-entrance means `M^{V₀}`, of the expected block sizes `d^{V₀}` (the expected charge
of the piece at the unit charge): the reduced size means. On the rules of `V₀` "finite expected
size" is therefore "the reduced size means are finite". At EVERY rule it is so when every rule is
reached from `V₀`: then a rule `T` reached from `S ∈ V₀` with positive mean `M_Q^n(S, T)` has
`𝔼|τ_S| ≥ M_Q^n(S, T)·𝔼|τ_T|`. Without that hypothesis the equivalence fails: a rule nothing in `V₀`
reaches carries its own expected size.

## Main results

* `CountableSkeleton.expectedSize_ne_top_iff_potential_firstEntranceKernel` — a proper law, a
  set `V₀` from which every rule is reached with a positive mean (`Σ_n M_Q^n(S, T) ≠ 0` for some
  `S ∈ V₀`): the expected size is finite at every rule iff the reduced size means
  `Σ_n (M^{V₀})^n d^{V₀}` are finite at every rule of `V₀`.
* `CountableSkeleton.expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach` — the same
  for a strictly positive law, every rule reachable in the skeleton from a rule of `V₀`.
* `CountableSkeleton.expectedSize_ne_top_iff_potential_firstEntranceKernel_of_isIrreducible` —
  the same at an irreducible mean matrix and any nonempty `V₀`.
* `CountableSkeleton.expectedSize_ne_top_iff_expectedCharge_inlineOnto` — with a block at each rule
  of `V₀`, row mass one of `Q` there and every rule reached from `V₀` with a positive mean, the
  expected size is finite at every rule iff the expected size of the inlined law on the inlined
  grammar (the size as the summed unit charge) is finite at every rule of `V₀`.

## Modeling decisions

* **The reduced size means** are `NonnegKernel.potential` of
  `NonnegKernel.firstEntranceKernel (meanMatrix Q) V₀` at `pieceExpectedCharge unitCharge Q V₀`, in
  `[0, ∞]`; with unfinished mass they count the nodes of infinite pieces as the first-entrance means
  do. Where `Q` has row mass one on `V₀` they are the expected sizes of the inlined grammar.
* **Reached from `V₀`** is read on the law: the tree-law visitation `Σ_n M_Q^n` is nonzero from some
  rule of `V₀`; for a strictly positive law it is reachability in the skeleton
  (`CountableSkeleton.treeLawVisitation_ne_zero_iff_reach`).

## Scope

* The reach hypothesis is needed for the direction "reduced size means finite ⇒ finite
  everywhere", and "every rule reaches `V₀`" does not replace it:
  `CountableSkeleton.ExpectedSizeReachWitness.expectedSize_reach_witness` (a critical rule that
  reaches the core rule set but is not reached from it).
* Computability and arithmetical degrees are not treated.

## Tags

countable skeleton, core rule set, inlining, expected size, first-entrance kernel, potential
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finite expected size at every rule is finiteness of the reduced size means**, for a proper law
and a set `V₀` from which every rule is reached with a positive mean: the expected size is finite at
every rule iff `Σ_n (M^{V₀})^n d^{V₀}` is finite at every rule of `V₀`. Here the reduced size means
are taken at the unit charge. -/
theorem expectedSize_ne_top_iff_potential_firstEntranceKernel (Q : G.ProperLaw) (V₀ : Set V)
    (hreach : ∀ T, ∃ S ∈ V₀, (G.meanMatrix Q.rows).green S T ≠ 0) :
    (∀ R, G.expectedSize Q.rows R ≠ ⊤) ↔
      ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).potential
        (G.pieceExpectedCharge G.unitCharge Q.rows V₀) R ≠ ⊤ := by
  constructor
  · intro h R
    rw [← expectedSize_eq_potential_firstEntranceKernel V₀ Q R]
    exact h R
  · intro h T
    obtain ⟨S, hS, hST⟩ := hreach T
    obtain ⟨n, hn⟩ : ∃ n, (G.meanMatrix Q.rows ^ n) S T ≠ 0 := by
      by_contra hcon
      exact hST (ENNReal.tsum_eq_zero.2 fun n => not_not.1 fun h => hcon ⟨n, h⟩)
    have hSf : G.expectedSize Q.rows S ≠ ⊤ := by
      rw [expectedSize_eq_potential_firstEntranceKernel V₀ Q ⟨S, hS⟩]
      exact h ⟨S, hS⟩
    have hle := NonnegKernel.mul_evalENNReal_rowSumSeries_le (G.meanMatrix Q.rows) n S T 1
    rw [one_pow, mul_one, ← NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries,
      ← NonnegKernel.potential_one_eq_evalENNReal_rowSumSeries] at hle
    intro htop
    have hT : G.expectedSize Q.rows T = (G.meanMatrix Q.rows).potential 1 T := rfl
    rw [hT] at htop
    rw [htop, ENNReal.mul_top hn, top_le_iff] at hle
    exact hSf hle

/-- **For a strictly positive law, reach in the skeleton suffices**: if every rule is reachable from
a rule of `V₀`, the expected size is finite at every rule iff the reduced size means are finite at
every rule of `V₀`. Here the reduced size means are taken at the unit charge. -/
theorem expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (V₀ : Set V) (hreach : ∀ T, ∃ S ∈ V₀, G.Reach S T) :
    (∀ R, G.expectedSize Q.rows R ≠ ⊤) ↔
      ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).potential
        (G.pieceExpectedCharge G.unitCharge Q.rows V₀) R ≠ ⊤ :=
  expectedSize_ne_top_iff_potential_firstEntranceKernel Q V₀ fun T => by
    obtain ⟨S, hS, h⟩ := hreach T
    exact ⟨S, hS, (treeLawVisitation_ne_zero_iff_reach hQ S T).2 h⟩

/-- **At an irreducible mean matrix every nonempty `V₀` reads finite expected size**: for a proper
law, the expected size is finite at every rule iff the reduced size means are finite at every rule
of `V₀`. Here the reduced size means are taken at the unit charge. -/
theorem expectedSize_ne_top_iff_potential_firstEntranceKernel_of_isIrreducible (Q : G.ProperLaw)
    (hK : (G.meanMatrix Q.rows).IsIrreducible) {V₀ : Set V} (hV₀ : V₀.Nonempty) :
    (∀ R, G.expectedSize Q.rows R ≠ ⊤) ↔
      ∀ R : V₀, ((G.meanMatrix Q.rows).firstEntranceKernel V₀).potential
        (G.pieceExpectedCharge G.unitCharge Q.rows V₀) R ≠ ⊤ := by
  obtain ⟨S, hS⟩ := hV₀
  refine expectedSize_ne_top_iff_potential_firstEntranceKernel Q V₀ fun T => ⟨S, hS, ?_⟩
  obtain ⟨n, hn⟩ := hK.exists_pow_apply_ne_zero S T
  intro h0
  exact hn (ENNReal.tsum_eq_zero.1 h0 n)

/-- **Finite expected size is read on the inlined grammar** where a proper law has row mass one on
`V₀`: with a block at each rule of `V₀` and every rule reached from `V₀` with a positive mean, the
expected size is finite at every rule iff the expected size of the inlined law on the inlined
grammar (its summed unit charge) is finite at every rule of `V₀`. -/
theorem expectedSize_ne_top_iff_expectedCharge_inlineOnto (Q : G.ProperLaw) (V₀ : Set V)
    (hne : ∀ R : V₀, Nonempty (G.Block V₀ R)) (hrm : ∀ R : V₀, G.rowMass Q.rows V₀ R = 1)
    (hreach : ∀ T, ∃ S ∈ V₀, (G.meanMatrix Q.rows).green S T ≠ 0) :
    (∀ R, G.expectedSize Q.rows R ≠ ⊤) ↔
      ∀ R : V₀, (G.inlineOnto V₀ hne).expectedCharge (G.inlineOntoCharge G.unitCharge V₀)
        (fun R blk => G.blockLaw Q.rows V₀ R blk) R ≠ ⊤ := by
  rw [expectedSize_ne_top_iff_potential_firstEntranceKernel Q V₀ hreach]
  refine forall_congr' fun R => ?_
  rw [← expectedSize_eq_potential_firstEntranceKernel V₀ Q R,
    expectedSize_eq_expectedCharge_inlineOnto V₀ hne Q hrm R]

end CountableSkeleton

end PricedGrammars

end
