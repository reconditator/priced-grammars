/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PooledEqPlugIn
import PricedGrammars.Countable.CorpusCountSystemFinite

/-!
# The share map at counts gives closed share profiles

The share map at counts `𝔪_x[N]` (`CountableSkeleton.shareAtCounts`) reads, at a rule of nonzero
count mass, the row `N(p)·γ_x(p)/Σ_q N(q)·γ_x(q)`, and the base shares `m⁰` elsewhere. When the
denominator is positive and finite at every rule of nonzero mass, each such row sums to one, so the
share map at counts sends a closed base profile to a closed share profile, and a share profile to a
share profile when every production of a rule of nonzero mass has a nonzero term.

For a corpus at a positive charge the denominators of the plug-in estimate are positive (a visited
rule has an observed production, of positive charge) and finite (the count system's least solution
is finite at the visited rules), so the plug-in estimate is a closed share profile at every closed
base profile, and a share profile when, besides, the base is one and every production of every
visited rule is observed. On a tree of references the pooled estimate is the plug-in estimate, so
it is a closed share profile too.

## Main results

* `CountableSkeleton.isClosedShareProfile_shareAtCounts`,
  `CountableSkeleton.isShareProfile_shareAtCounts` — the share map at counts, at any count vector,
  charge and state: at a closed base profile, under positive finite denominators at the rules of
  nonzero mass, a closed share profile; at a share-profile base, under finite denominators and a
  nonzero term at every production of those rules, a share profile.
* `CountableSkeleton.Corpus.isClosedShareProfile_plugInEstimate`,
  `CountableSkeleton.Corpus.isShareProfile_plugInEstimate` — a corpus at a positive charge, at a
  closed base profile for the first, and at a share-profile base with every production of every
  visited rule observed for the second.
* `CountableSkeleton.Corpus.isClosedShareProfile_pooledEstimate` — the first of these for the pooled
  estimate, on a tree of references (`CountableSkeleton.IsReferenceTree`).

## Modeling decisions

* Shares, counts and states are valued in `[0, ∞]`, charges in `[0, ∞)` (`ℝ≥0`); a row sums to
  one as a series (`CountableSkeleton.shareScale`).
* The estimates are the share map at counts at the corpus counts: rows read from the counts, at the
  visited rules, and the base profile elsewhere.

## Scope

* The pooled estimate is treated on a tree of references only, where it is the plug-in estimate;
  on every skeleton it is treated in `PricedGrammars.Countable.PooledEstimateClosed`.
* The statements that a corpus estimate is a share profile, closed or not, assume a charge positive
  on every production; the estimates at a nonnegative function in place of the charge that is not
  positive are not treated.

## Tags

count vector, share map, plug-in estimate, pooled estimate, closed share profile, corpus
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The share map at counts is a closed share profile** at a closed base profile, when at every
rule of nonzero count mass the denominator `Σ_q N(q)·γ_x(q)` is positive and finite. -/
theorem isClosedShareProfile_shareAtCounts {γ : ∀ R, G.Production R → ℝ≥0}
    {m0 : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hm0 : G.IsClosedShareProfile m0)
    (hD0 : ∀ R, G.ruleMass N R ≠ 0 → ∑' q, N R q * G.prodCharge γ x q ≠ 0)
    (hDtop : ∀ R, G.ruleMass N R ≠ 0 → ∑' q, N R q * G.prodCharge γ x q ≠ ⊤) :
    G.IsClosedShareProfile (G.shareAtCounts γ m0 x N) := by
  intro R
  rw [shareScale_apply]
  by_cases hR : G.ruleMass N R = 0
  · simp only [shareAtCounts, hR, if_true]
    exact hm0 R
  · simp only [shareAtCounts, hR, if_false]
    simp_rw [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    exact ENNReal.div_self (hD0 R hR) (hDtop R hR)

/-- **The share map at counts is a share profile** at a share-profile base, when at every rule of
nonzero count mass the denominator is finite and every production has a nonzero term
`N(p)·γ_x(p)`. -/
theorem isShareProfile_shareAtCounts {γ : ∀ R, G.Production R → ℝ≥0}
    {m0 : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {N : ∀ R, G.Production R → ℝ≥0∞}
    (hm0 : G.IsShareProfile m0)
    (hpos : ∀ R, G.ruleMass N R ≠ 0 → ∀ p, N R p * G.prodCharge γ x p ≠ 0)
    (hDtop : ∀ R, G.ruleMass N R ≠ 0 → ∑' q, N R q * G.prodCharge γ x q ≠ ⊤) :
    G.IsShareProfile (G.shareAtCounts γ m0 x N) := by
  have hD0 : ∀ R, G.ruleMass N R ≠ 0 → ∑' q, N R q * G.prodCharge γ x q ≠ 0 := fun R hR h0 => by
    obtain ⟨p⟩ := G.nonempty R
    exact hpos R hR p (ENNReal.tsum_eq_zero.mp h0 p)
  refine ⟨fun R p => ?_, isClosedShareProfile_shareAtCounts hm0.2 hD0 hDtop⟩
  by_cases hR : G.ruleMass N R = 0
  · simp only [shareAtCounts, hR, if_true]
    exact hm0.1 R p
  · simp only [shareAtCounts, hR, if_false]
    refine ⟨ENNReal.div_pos (hpos R hR p) (hDtop R hR), ENNReal.div_ne_top ?_ (hD0 R hR)⟩
    exact ne_top_of_le_ne_top (hDtop R hR)
      (ENNReal.le_tsum (f := fun q => N R q * G.prodCharge γ x q) p)

namespace Corpus

variable {s : V} (c : G.Corpus s) {γ : ∀ R, G.Production R → ℝ≥0}

/-- At a positive charge, the denominator of the share map at counts of a corpus is positive at
every visited rule, at every state. -/
theorem tsum_count_mul_prodCharge_ne_zero (hγ : G.IsPositiveCharge γ) (x : V → ℝ≥0∞) {R : V}
    (hR : c.ruleCount R ≠ 0) : ∑' q, c.count R q * G.prodCharge γ x q ≠ 0 := by
  intro h0
  refine hR (ENNReal.tsum_eq_zero.mpr fun q => ?_)
  have hq := ENNReal.tsum_eq_zero.mp h0 q
  refine (mul_eq_zero.mp hq).resolve_right fun h => ?_
  have hle := le_prodCharge γ x q
  rw [h, nonpos_iff_eq_zero, ENNReal.coe_eq_zero] at hle
  exact (hγ R q).ne' hle

/-- The denominator of the plug-in estimate of a corpus is finite at every visited rule: it is the
rule count times the least solution of the count system
(`CountableSkeleton.isCountSystemSolution_countSystemSolution`). -/
theorem tsum_count_mul_prodCharge_countSystemSolution_ne_top {R : V} (hR : c.ruleCount R ≠ 0) :
    ∑' q, c.count R q * G.prodCharge γ (G.countSystemSolution γ c.count) q ≠ ⊤ := by
  rw [← isCountSystemSolution_countSystemSolution γ c.count R hR (c.ruleCount_ne_top R)]
  exact ENNReal.mul_ne_top (c.ruleCount_ne_top R) (c.countSystemSolution_ne_top γ hR)

/-- **The plug-in estimate of a corpus is a closed share profile** at a positive charge and a
closed base profile: at a visited rule the row `cnt(p)·γ_x(p)/Σ_q cnt(q)·γ_x(q)` sums to one. -/
theorem isClosedShareProfile_plugInEstimate (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsClosedShareProfile m0) :
    G.IsClosedShareProfile (c.plugInEstimate γ m0) :=
  isClosedShareProfile_shareAtCounts hm0
    (fun _ hR => c.tsum_count_mul_prodCharge_ne_zero hγ _ hR)
    (fun _ hR => c.tsum_count_mul_prodCharge_countSystemSolution_ne_top hR)

/-- **The plug-in estimate of a corpus is a share profile** at a positive charge and a share-profile
base when every production of every visited rule is observed. -/
theorem isShareProfile_plugInEstimate (hγ : G.IsPositiveCharge γ)
    {m0 : ∀ R, G.Production R → ℝ≥0∞} (hm0 : G.IsShareProfile m0)
    (hobs : ∀ R, c.ruleCount R ≠ 0 → ∀ p, c.count R p ≠ 0) :
    G.IsShareProfile (c.plugInEstimate γ m0) := by
  refine isShareProfile_shareAtCounts hm0 (fun R hR p => mul_ne_zero (hobs R hR p) ?_)
    (fun _ hR => c.tsum_count_mul_prodCharge_countSystemSolution_ne_top hR)
  exact (ENNReal.coe_pos.mpr (hγ R p)).trans_le (le_prodCharge γ _ p) |>.ne'

/-- **On a tree of references the pooled estimate is a closed share profile** at a positive charge
and a closed base profile. -/
theorem isClosedShareProfile_pooledEstimate (hT : G.IsReferenceTree s)
    (hγ : G.IsPositiveCharge γ) {m0 : ∀ R, G.Production R → ℝ≥0∞}
    (hm0 : G.IsClosedShareProfile m0) : G.IsClosedShareProfile (c.pooledEstimate γ m0) := by
  rw [c.pooledEstimate_eq_plugInEstimate γ hT]
  exact c.isClosedShareProfile_plugInEstimate hγ hm0

end Corpus

end CountableSkeleton

end PricedGrammars
