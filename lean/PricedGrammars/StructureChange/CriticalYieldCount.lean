/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
public import PricedGrammars.StructureChange.YieldLengthExponent
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.Census.SizeTailReducible

/-!
# The number of distinct words among `N` draws over a one-token alphabet, at a critical law

At a proper finishing law of spectral radius one in which no critical class reaches another, the
number of distinct derivations among `N` draws can be of order `N / √(ln N)`
(`PricedGrammars.Skeleton.exists_distinctCount_between_div_sqrt_log`). Over a one-token alphabet a
word is its length, and its length is at most linear in the size of the derivation; so the
derivations of size at most `M` have at most a constant times `M` words, and few of `N` draws have a
size above `N^{2/3}`. The number of distinct words is then at most of order `N^{2/3}`.

## Main results

* `PricedGrammars.Skeleton.BodyAssignment.encard_image_yield_le_of_unit` — over a one-token alphabet
  the derivations of size at most `M` have at most `(m + 1)(M + 1)` words, `m` the body length
  bound.
* `PricedGrammars.Skeleton.BodyAssignment.exists_distinctCount_yield_le_rpow_of_unit` — at such a
  law, the number of distinct words over a one-token alphabet among `N` draws is at most
  `C N^{2/3}`, in mean and almost surely, from some `N` on.

## Modeling decisions

* The one-token alphabet is the token type `Unit`, and a word is a list of tokens.
* The rule the derivations start from need not reach a critical class.

## Scope

An upper bound; the order of the number of distinct words is not claimed.

## Tags

yield, one-token alphabet, distinct count, critical law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Filter Topology
open PricedGrammars.DepthTail
open scoped ENNReal

namespace PricedGrammars.Skeleton.BodyAssignment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Over a one-token alphabet small derivations have few words**: the derivations of size at most
`M` have at most `(m + 1)(M + 1)` words, `m` the body length bound of the assignment. -/
theorem encard_image_yield_le_of_unit (β : G.BodyAssignment Unit) (R : V) (M : ℕ) :
    (β.yield (R := R) '' {τ | DerivationLaw.nodeCount τ ≤ M}).encard
      ≤ (β.bodyLengthBound + 1 : ℕ) * (M + 1) := by
  classical
  have hsub : β.yield (R := R) '' {τ | DerivationLaw.nodeCount τ ≤ M}
      ⊆ ↑((Finset.range (β.bodyLengthBound * M + 1)).image fun n => List.replicate n ()) := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(β.yield τ).length, ?_, ?_⟩)
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le
        ((β.length_yield_le τ).trans (Nat.mul_le_mul_left _ hτ)))
    · exact List.length_injective List.length_replicate
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  have h : ((Finset.range (β.bodyLengthBound * M + 1)).image fun n => List.replicate n ()).card
      ≤ (β.bodyLengthBound + 1) * (M + 1) :=
    Finset.card_image_le.trans (by rw [Finset.card_range]; nlinarith)
  exact_mod_cast h

variable [DecidableEq V] {Q : G.ProdFun}

/-- **The number of distinct words over a one-token alphabet at a critical law.** Let `Q` be a
proper finishing law of spectral radius one in which no critical class reaches another. For every
rule `R` and every body assignment over a one-token alphabet there is `C > 0` such that, from some
`N` on, the number of distinct words among `N` independent derivations from `R` is at most
`C N^{2/3}`: in mean, and almost surely along one infinite sequence of draws. -/
theorem exists_distinctCount_yield_le_rpow_of_unit (hQ : G.IsProperLaw Q)
    (hfin : ∀ R, DerivationLaw.mass (G.rowsLaw Q hQ) R = 1)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (R : V) (β : G.BodyAssignment Unit) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ N : ℕ in atTop, ∫ ω, ((distinctCount (β.yield ∘ ω) : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure)
            ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
          (CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hfin R).toMeasure),
        ∀ᶠ N : ℕ in atTop, distinctCountUpto N (β.yield ∘ ω) ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨u, v, ut, vt, h⟩ := exists_perronPairs_and_entranceVectors hQ hfin hrad hnc
  have ht := tendsto_sqrt_mul_measureReal_lt_nodeCount hQ hfin hrad hnc
    (fun C hC => (h C hC).1) (fun C hC => (h C hC).2.1) (fun C hC => (h C hC).2.2) R
  simp only [Real.sqrt_eq_rpow (Nat.cast _)] at ht
  have key := eventually_distinctCount_comp_le_rpow (by norm_num) (by norm_num) ht
    (β.yield (R := R)) (β.encard_image_yield_le_of_unit R)
  rwa [show (1 : ℝ) / (1 + 1 / 2) = 2 / 3 by norm_num] at key

end PricedGrammars.Skeleton.BodyAssignment
