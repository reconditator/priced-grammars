/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PricedGrammars.Countable.Skeleton

/-!
# Shares on a countable skeleton: unnormalised shares, the share scale, share profiles

Unnormalised shares give every production a positive finite share `m_p > 0`, with no normalisation.
At a rule with countably many productions their sum, the *share scale* `ms_R(m) = Σ_{p ∈ out(R)}
m_p`, lies in `(0, ∞]`. A *share profile* is the case of share scale one at every rule: a strictly
positive probability vector on every row. A *closed share profile* allows zero shares.

## Main definitions

* `CountableSkeleton.IsUnnormalizedShares` — `0 < m_p < ∞` at every production.
* `CountableSkeleton.shareScale` — `ms_R(m) = ∑' p, m_p`.
* `CountableSkeleton.IsShareProfile`, `CountableSkeleton.IsShareProfile.toPMF` — unnormalised
  shares of share scale one at every rule, and the row they give as a `PMF` on the productions.
* `CountableSkeleton.IsClosedShareProfile` — shares summing to one at every rule, zeros allowed.

## Main results

* `CountableSkeleton.IsShareProfile.isUnnormalizedShares` — a share profile is unnormalised shares
  (the first component of the predicate).
* `CountableSkeleton.isShareProfile_pmf` — strictly positive `PMF`s on the rows form a share
  profile.
* `CountableSkeleton.shareScale_pos` — unnormalised shares have positive share scale at every
  rule (rows are nonempty).
* `CountableSkeleton.IsClosedShareProfile.exists_ne_zero` — a closed share profile has nonempty
  support at every rule.

## Modeling decisions

* **Shares in `[0, ∞]`.** Shares are `ℝ≥0∞`-valued, so that the share scale is a `tsum` with no
  summability side condition and takes the value `⊤` on a row whose shares do not sum.
* **The profile is a predicate on shares.** `IsShareProfile m` is `IsUnnormalizedShares m` together
  with `shareScale m R = 1` at every rule, so that every object defined at unnormalised shares (the
  charged operator, its fixed points, the pricing output) is read at a profile with no coercion; the
  row of a profile as a `PMF` is `IsShareProfile.toPMF`, whose values are the shares themselves.
* **Normalisation by one, not by the production count.** A profile sums to one on every row; on
  a rule with finitely many productions the share vector of a finite skeleton is the profile scaled
  by the production count.

## Scope

The base profile (a profile chosen as extra data) and the link to share vectors of a finite
skeleton are not defined here. No charge, charged operator or law is read.

## Tags

countable skeleton, unnormalised shares, share scale, share profile, closed profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **Unnormalised shares**: a share `0 < m_p < ∞` at every production, with no normalisation. -/
def IsUnnormalizedShares (m : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  ∀ R (p : G.Production R), 0 < m R p ∧ m R p ≠ ⊤

/-- The **share scale** `ms_R(m) = Σ_{p ∈ out(R)} m_p ∈ [0, ∞]` of shares at a rule: the shares
measured against one. The finite library measures them against the production count
(`Skeleton.shareScale`); the two agree at the passed shares
(`Skeleton.shareScale_toCountableShares`). -/
def shareScale (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ := ∑' p, m R p

/-- A **share profile**: unnormalised shares of share scale one at every rule, i.e. a strictly
positive probability vector on every row. -/
def IsShareProfile (m : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  G.IsUnnormalizedShares m ∧ ∀ R, G.shareScale m R = 1

/-- A **closed share profile**: shares summing to one at every rule, zero shares allowed. -/
def IsClosedShareProfile (m : ∀ R, G.Production R → ℝ≥0∞) : Prop := ∀ R, G.shareScale m R = 1

variable {G}

/-- Unfolding the share scale. -/
theorem shareScale_apply (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.shareScale m R = ∑' p, m R p := rfl

/-- **Unnormalised shares have positive share scale** at every rule. -/
theorem shareScale_pos {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (R : V) :
    0 < G.shareScale m R := by
  obtain ⟨p⟩ := G.nonempty R
  exact (hm R p).1.trans_le (ENNReal.le_tsum p)

/-- A share profile is unnormalised shares. -/
theorem IsShareProfile.isUnnormalizedShares {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsShareProfile m) : G.IsUnnormalizedShares m :=
  h.1

/-- A share profile is a closed share profile. -/
theorem IsShareProfile.isClosedShareProfile {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsShareProfile m) : G.IsClosedShareProfile m :=
  h.2

/-- The row of a closed share profile at a rule, as a probability mass function on the rule's
productions; its values are the shares. -/
def IsClosedShareProfile.toPMF {m : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsClosedShareProfile m)
    (R : V) : PMF (G.Production R) :=
  ⟨m R, ENNReal.summable.hasSum_iff.mpr (h R)⟩

/-- The row of a share profile at a rule, as a probability mass function on the rule's
productions; its values are the shares. -/
def IsShareProfile.toPMF {m : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsShareProfile m) (R : V) :
    PMF (G.Production R) :=
  h.isClosedShareProfile.toPMF R

/-- The row of a closed share profile reads its shares. -/
@[simp]
theorem IsClosedShareProfile.toPMF_apply {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsClosedShareProfile m) (R : V) (p : G.Production R) : h.toPMF R p = m R p := rfl

/-- The row of a share profile reads its shares. -/
@[simp]
theorem IsShareProfile.toPMF_apply {m : ∀ R, G.Production R → ℝ≥0∞} (h : G.IsShareProfile m)
    (R : V) (p : G.Production R) : h.toPMF R p = m R p := rfl

/-- **Strictly positive rows form a share profile**: a `PMF` on every row with positive values. -/
theorem isShareProfile_pmf (sp : ∀ R, PMF (G.Production R)) (hsp : ∀ R p, 0 < sp R p) :
    G.IsShareProfile fun R p => sp R p :=
  ⟨fun R p => ⟨hsp R p, PMF.apply_ne_top _ _⟩, fun R => PMF.tsum_coe (sp R)⟩

/-- A closed share profile has nonempty support at every rule. -/
theorem IsClosedShareProfile.exists_ne_zero {m : ∀ R, G.Production R → ℝ≥0∞}
    (h : G.IsClosedShareProfile m) (R : V) : ∃ p : G.Production R, m R p ≠ 0 := by
  by_contra hne
  push Not at hne
  have h1 := h R
  rw [shareScale_apply, ENNReal.tsum_eq_zero.mpr hne] at h1
  exact zero_ne_one h1

end CountableSkeleton

end PricedGrammars

end
