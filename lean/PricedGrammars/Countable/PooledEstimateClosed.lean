/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
import PricedGrammars.Countable.CorpusCountSystemFinite
import PricedGrammars.Countable.ShareAtCountsClosed

/-!
# The two estimates are closed share profiles on every skeleton

The share map at counts of a corpus has, at a visited rule, the denominator
`Σ_q cnt(q)·γ_x(q)`. It is finite at every state `x` finite on the visited rules: the charge part
is at most the weighted total charge of the corpus, and the reference part is at most
`Σ_S cnt(S)·x(S)`, because the counted inflow into a rule is at most its count. The pooled subtree
charge is finite on the visited rules, so the pooled estimate is a closed share profile at a
positive charge and a closed base profile, with no condition on the references of the skeleton.

At a bare count vector `N` (no corpus), the plug-in estimate is the share map at counts read at the
least solution of the count system (`CountableSkeleton.countSystemShares`); it is a closed share
profile at a positive charge and a closed base profile when the rule totals are finite and the least
solution is finite at the rules of nonzero total.

## Main results

* `CountableSkeleton.Corpus.tsum_count_mul_prodCharge_ne_top` — the denominator is finite at
  every state finite on the visited rules.
* `CountableSkeleton.Corpus.pooledEstimate_isClosedShareProfile`,
  `CountableSkeleton.Corpus.pooledEstimate_isShareProfile` — the pooled estimate of a corpus at a
  positive charge and a closed base profile (for the second, a share-profile base and every
  production of a visited rule observed), on every skeleton.
* `CountableSkeleton.countSystemShares_isClosedShareProfile`,
  `CountableSkeleton.countSystemShares_isShareProfile` — the plug-in estimate at a count vector with
  finite rule totals whose count system has a least solution finite at the rules of nonzero total,
  at a positive charge and a closed base profile (for the second, a share-profile base and a nonzero
  count at every production of a rule of nonzero total).

## Modeling decisions

* Counts, shares and states are valued in `[0, ∞]`, charges in `[0, ∞)`.
* The pooled estimate pools the subtree charges of the corpus derivations, so it is stated at a
  corpus; the plug-in estimate reads only the counts, so it is stated at a count vector.

## Scope

* At a bare count vector the finiteness of the least solution of the count system is a hypothesis;
  at the counts of a corpus it holds (`CountableSkeleton.Corpus.countSystemSolution_ne_top`).
* The estimates at a nonnegative function in place of the charge that is not positive are not
  treated.

## Tags

count vector, share map, plug-in estimate, pooled estimate, closed share profile, corpus
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-- At a positive charge the denominator `Σ_q N(q)·γ_x(q)` is positive at a rule of nonzero
total, at every count vector and state. -/
theorem tsum_mul_prodCharge_ne_zero (hγ : G.IsPositiveCharge γ) (x : V → ℝ≥0∞)
    {N : ∀ R, G.Production R → ℝ≥0∞} {R : V} (hR : G.ruleMass N R ≠ 0) :
    ∑' q, N R q * G.prodCharge γ x q ≠ 0 := by
  intro h0
  refine hR (ENNReal.tsum_eq_zero.mpr fun q => ?_)
  refine (mul_eq_zero.mp (ENNReal.tsum_eq_zero.mp h0 q)).resolve_right fun h => ?_
  have hle := le_prodCharge γ x q
  rw [h, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at hle
  exact (hγ R q).ne' hle

/-- **The plug-in estimate at a count vector is a closed share profile** at a positive charge and a
closed base profile, when the rule totals are finite and the least solution of the count system is
finite at the rules of nonzero total. -/
theorem countSystemShares_isClosedShareProfile (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsClosedShareProfile m0)
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R, G.ruleMass N R ≠ ⊤)
    (hx : ∀ R, G.ruleMass N R ≠ 0 → G.countSystemSolution γ N R ≠ ⊤) :
    G.IsClosedShareProfile (G.countSystemShares γ m0 N) :=
  isClosedShareProfile_shareAtCounts hm0 (fun _ hR => tsum_mul_prodCharge_ne_zero hγ _ hR)
    fun R hR => by
      rw [← isCountSystemSolution_countSystemSolution γ N R hR (hN R)]
      exact ENNReal.mul_ne_top (hN R) (hx R hR)

/-- **The plug-in estimate at a count vector is a share profile** at a positive charge and a
share-profile base, when the rule totals are finite, the least solution of the count system is
finite at the rules of nonzero total, and every production of such a rule has a nonzero count. -/
theorem countSystemShares_isShareProfile (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsShareProfile m0)
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R, G.ruleMass N R ≠ ⊤)
    (hx : ∀ R, G.ruleMass N R ≠ 0 → G.countSystemSolution γ N R ≠ ⊤)
    (hobs : ∀ R, G.ruleMass N R ≠ 0 → ∀ p, N R p ≠ 0) :
    G.IsShareProfile (G.countSystemShares γ m0 N) :=
  isShareProfile_shareAtCounts hm0
    (fun R hR p => mul_ne_zero (hobs R hR p)
      ((ENNReal.coe_pos.mpr (hγ R p)).trans_le (le_prodCharge γ _ p)).ne')
    fun R hR => by
      rw [← isCountSystemSolution_countSystemSolution γ N R hR (hN R)]
      exact ENNReal.mul_ne_top (hN R) (hx R hR)

namespace Corpus

variable {s : V} (c : G.Corpus s)

/-- **The denominator of the share map at counts of a corpus is finite** at every rule, at every
state finite on the visited rules. -/
theorem tsum_count_mul_prodCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {x : V → ℝ≥0∞}
    (hx : ∀ S, c.ruleCount S ≠ 0 → x S ≠ ⊤) (R : V) :
    ∑' q, c.count R q * G.prodCharge γ x q ≠ ⊤ := by
  simp_rw [prodCharge_eq_tsum, mul_add]
  rw [ENNReal.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · exact ne_top_of_le_ne_top (c.tsum_tsum_count_mul_ne_top γ)
      (ENNReal.le_tsum (f := fun R => ∑' p, c.count R p * (γ R p : ℝ≥0∞)) R)
  · refine ne_top_of_le_ne_top (c.tsum_ruleCount_mul_ne_top hx) ?_
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine ENNReal.tsum_le_tsum fun S => ?_
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    calc ∑' q, c.count R q * (G.mult R q S : ℝ≥0∞) = G.meanMatrix c.count R S :=
          (meanMatrix_apply _ R S).symm
      _ ≤ G.countInflow c.count S := ENNReal.le_tsum (f := fun T => G.meanMatrix c.count T S) R
      _ ≤ c.ruleCount S := by
          rw [ruleCount, c.conservesFlow S]
          exact le_add_self

/-- The pooled subtree charge is finite at every visited rule. -/
theorem pooledCharge_ne_top (γ : ∀ R, G.Production R → ℝ≥0) {S : V} (hS : c.ruleCount S ≠ 0) :
    c.pooledCharge γ S ≠ ⊤ :=
  ENNReal.div_ne_top (c.subtreeCharge_ne_top γ S) hS

/-- **The pooled estimate of a corpus is a closed share profile** at a positive charge and a closed
base profile, on every skeleton. -/
theorem pooledEstimate_isClosedShareProfile (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsClosedShareProfile m0) :
    G.IsClosedShareProfile (c.pooledEstimate γ m0) :=
  isClosedShareProfile_shareAtCounts hm0 (fun _ hR => tsum_mul_prodCharge_ne_zero hγ _ hR)
    fun R _ => c.tsum_count_mul_prodCharge_ne_top γ (fun _ hS => c.pooledCharge_ne_top γ hS) R

/-- **The pooled estimate of a corpus is a share profile** at a positive charge and a share-profile
base when every production of every visited rule is observed, on every skeleton. -/
theorem pooledEstimate_isShareProfile (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsShareProfile m0)
    (hobs : ∀ R, c.ruleCount R ≠ 0 → ∀ p, c.count R p ≠ 0) :
    G.IsShareProfile (c.pooledEstimate γ m0) :=
  isShareProfile_shareAtCounts hm0
    (fun R hR p => mul_ne_zero (hobs R hR p)
      ((ENNReal.coe_pos.mpr (hγ R p)).trans_le (le_prodCharge γ _ p)).ne')
    fun R _ => c.tsum_count_mul_prodCharge_ne_top γ (fun _ hS => c.pooledCharge_ne_top γ hS) R

end Corpus

end CountableSkeleton

end PricedGrammars
