/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.ChargedOperator.StepAtSharesPersistence

/-!
# Gated points of the closed share simplex

A point `m̄` of the closed share simplex of a skeleton is consumed, by the closed-face
theory, through three separate hypotheses: it is nonnegative at every production, it is
share-normalized (`∑_{p ∈ out(R)} m̄_p = n_R` at every rule), and the skeleton kept by its
surviving support, `maskSub (supportOf m̄ _)`, is productive. This module names that bundle
and gives four ways to obtain it.

## Main definitions

* `Skeleton.IsGatedClosedShare` — nonnegative, share-normalized, and with a productive
  surviving support.

## Main results

* `Skeleton.IsGatedClosedShare.of_fixedPointAtShares` — a nonnegative share-normalized point whose
  operator at the unit charge has a nonnegative fixed point is gated.
* `Skeleton.IsGatedClosedShare.of_pos` — on a productive skeleton, a strictly positive
  share-normalized point is gated: the open simplex sits inside the gated closed one.
* `Skeleton.isGatedClosedShare_mix` — a mixture `(1 − ϑ)·M + ϑ·m'` of a gated point `M`
  and a closed share vector `m'` with `0 ≤ ϑ < 1` is gated, and positive wherever `M` is.
* `Skeleton.IsGatedClosedShare.of_support` — a closed share vector positive exactly where a gated
  one is positive is gated.

## Modeling decisions

The bundle is a `structure` in `Prop` whose three fields are spelled exactly as the
closed-face lemmas take their hypotheses: `∀ R p, 0 ≤ m̄ R p`,
`G.IsShareNormalized m̄`, and `(G.maskSub (G.supportOf m̄ _)).Productive`. The support is the
`Finset`-valued mask `supportMask`, read as a kept set (`supportOf`) through the second field:
share-normalization keeps a positive share at every rule
(`IsShareNormalized.isKeptSet_supportMask`), so the masked subgraph is formed only on a support
that empties no rule, and productivity is asked of it. The mixture statement is proved
directly, its productivity clause by mask monotonicity (`Skeleton.productive_maskSub_mono`).

## Scope

No closed-face result (a limit, a fixed point, a blow-up) is restated at a gated point here: the
module packages the three hypotheses and proves when they hold, nothing more. A blow-up of the least
fixed point of the charged operator would need the negation of the third field
(`Skeleton.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub` asks it), so it never applies to
a gated point. The inclusion of the open simplex is stated under ambient productivity, which is the
hypothesis under which the positive system has a fixed point
(`Skeleton.isFixedPointAtShares_stepChargedLfpAtShares`).

## Tags

skeleton, share simplex, closed face, support, productivity
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- A **gated point of the closed share simplex**: shares that are nonnegative at every
production, share-normalized at every rule, and whose surviving support keeps a
productive subgraph. -/
structure IsGatedClosedShare (G : Skeleton V) (mbar : ∀ R, G.Production R → ℝ) : Prop where
  /-- The shares are nonnegative at every production. -/
  nonneg : ∀ R p, 0 ≤ mbar R p
  /-- The shares are share-normalized: they sum to the production count at every rule. -/
  share : G.IsShareNormalized mbar
  /-- The subgraph kept by the surviving support, a kept set by share-normalization, is
  productive. -/
  productive : (G.maskSub (G.supportOf mbar share.isKeptSet_supportMask)).Productive

namespace IsGatedClosedShare

variable {G : Skeleton V} {mbar : ∀ R, G.Production R → ℝ}

/-- A nonnegative share-normalized point whose operator at the unit charge admits a nonnegative
fixed point is gated. -/
theorem of_fixedPointAtShares (hmbar : ∀ R p, 0 ≤ mbar R p) (hshare : G.IsShareNormalized mbar)
    {y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyfix : ∀ R, G.PhiAtShares mbar y R = y R) :
    G.IsGatedClosedShare mbar :=
  ⟨hmbar, hshare, G.productive_maskSub_of_fixedPointAtShares mbar hmbar hshare hy hyfix⟩

/-- **The open simplex is gated.** On a productive skeleton, strictly positive share-normalized
shares (a share vector) form a gated point of the closed simplex. -/
theorem of_pos (hG : G.Productive) (hm : ∀ R p, 0 < mbar R p)
    (hshare : G.IsShareNormalized mbar) : G.IsGatedClosedShare mbar :=
  of_fixedPointAtShares (fun R p =>
      (hm R p).le) hshare (G.zero_le_stepChargedLfpAtShares mbar hm)
    (G.isFixedPointAtShares_stepChargedLfpAtShares mbar hm hG)

end IsGatedClosedShare

open scoped ENNReal in
/-- **Mixtures of a gated closed share vector with a closed share vector** at a weight `0 ≤ ϑ < 1`
on the second are gated closed share vectors, with support containing that of the first. -/
theorem isGatedClosedShare_mix {V : Type*} [Fintype V]
    (H : PricedGrammars.Skeleton V) {M m' : H.ProdFun} (hM : H.IsGatedClosedShare M)
    (hm' : H.IsClosedShare m') {ϑ : ℝ} (h0 : (0 : ℝ) ≤ ϑ) (h1 : ϑ < (1 : ℝ)) : H.IsGatedClosedShare
    (((1 : ℝ) - ϑ) • M + ϑ • m') ∧ ∀ (R : V) (p : H.Production R), (0 : ℝ) < M R p → (0 : ℝ) < (((1
        : ℝ) -
    ϑ) • M + ϑ • m') R p := by
  have hpos : ∀ R (p : H.Production R), 0 < M R p → 0 < ((1 - ϑ) • M + ϑ • m') R p :=
    fun R p hp => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h1) hp) (mul_nonneg h0 (hm'.1 R p))
  have hshare : H.IsShareNormalized ((1 - ϑ) • M + ϑ • m') := fun R => by
    change ∑ p, ((1 - ϑ) * M R p + ϑ * m' R p) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM.share R, hm'.2 R]
    ring
  refine ⟨⟨fun R p => add_nonneg (mul_nonneg (sub_nonneg.2 h1.le) (hM.nonneg R p))
      (mul_nonneg h0 (hm'.1 R p)), hshare, ?_⟩, hpos⟩
  refine H.productive_maskSub_mono (fun R p hp => ?_) hM.productive
  exact (H.mem_supportMask _ p).2 (hpos R p ((H.mem_supportMask M p).1 hp))

end Skeleton

end PricedGrammars

namespace PricedGrammars

namespace Skeleton

/-- **The gate reads the support only**: a closed share vector with the support of a gated closed
share vector is gated. -/
theorem IsGatedClosedShare.of_support {V : Type*} [Fintype V] {H : Skeleton V} {m m' : H.ProdFun}
    (hm : H.IsGatedClosedShare m) (hm' : H.IsClosedShare m')
    (h : ∀ R p, 0 < m' R p ↔ 0 < m R p) : H.IsGatedClosedShare m' := by
  have hmask : H.supportMask m' = H.supportMask m := by
    funext R
    ext p
    rw [mem_supportMask, mem_supportMask]
    exact h R p
  have h1 := (H.maskProductive_iff_maskSub_productive
    (H.supportOf m hm.share.isKeptSet_supportMask)).2
    hm.productive
  rw [coe_supportOf, ← hmask] at h1
  exact ⟨hm'.1, hm'.2,
    (H.maskProductive_iff_maskSub_productive
      (H.supportOf m' hm'.2.isKeptSet_supportMask)).1 h1⟩

end Skeleton

end PricedGrammars
