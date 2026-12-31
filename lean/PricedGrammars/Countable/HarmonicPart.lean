/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.DoobTransform
public import PricedGrammars.Countable.Law

/-!
# The harmonic part of a solved charge, exactness and the spine

At shares `m` and a vector `x`, the pricing output `P_x` has the charge per node `d_x` and the mean
matrix `M_x`. At every vector finite at every rule, at a charge positive on every production,
`d_x + M_x x = ms ⊙ x` with `ms_R` the share scale; at a profile (share scale one) `x` solves
`x = d_x + M_x x`, and the Riesz decomposition of `NonnegKernel` splits `x` into the expected
charge `Γ̄^γ_{P_x}` of the output and the *harmonic part* `𝔥 = lim_n M_x^n x`. The profile is
*exact* at `x` when `𝔥 = 0`. The *spine at `x`* is the Doob transform `𝔎_x = M_x(R,S)x(S)/x(R)`
of the mean matrix by `x`; it stops at `R` with probability `d_x(R)/x(R)`, and its *escape
probability* is `𝔥(R)/x(R)`, the mass of the transformed kernel that no number of steps
dissipates.

## Main definitions

* `CountableSkeleton.harmonicPart` — `𝔥 = ⨅ n, M_x^n x`, the harmonic part at `x`.
* `CountableSkeleton.IsExactAt`, `CountableSkeleton.IsExactProfile` — exactness at a fixed point,
  and at a profile's least fixed point.
* `CountableSkeleton.spineKernel` — the spine kernel `𝔎_x`, the Doob transform of `M_x` by `x`.
* `CountableSkeleton.spineKilling` — the killing `d_x(R)/x(R)` of the spine at a rule.
* `CountableSkeleton.escapeProbability` — the escape probability `esc(R) = 𝔥(R)/x(R)`.
* `CountableSkeleton.leastSpineKilling` — the least killing `𝔨_x = inf_R d_x(R)/x(R)`.

## Main results

* `CountableSkeleton.chargePerNode_add_meanMatrix_smul_pricingOutput` — at a charge positive on
  every production and `x` finite at every rule: `d_x(R) + (M_x x)(R) = ms_R(m)·x(R)`.
* `CountableSkeleton.eq_chargePerNode_add_meanMatrix_smul_pricingOutput` — under the same
  hypotheses at share scale one at every rule: `x = d_x + M_x x`.
* `CountableSkeleton.expectedCharge_add_harmonicPart` — under the same hypotheses:
  `x = Γ̄^γ_{P_x} + 𝔥`.
* `CountableSkeleton.tsum_spineKernel_add_spineKilling` — under the same hypotheses, at a rule
  where `x` is nonzero, the spine's row mass plus its killing is one.
* `CountableSkeleton.escapeProbability_eq_iInf` — for `x` positive and finite at every rule, the
  escape probability is the infimum over `n` of the mass of the `n`-th power of the spine kernel.

## Modeling decisions

* **The harmonic part as a decreasing limit.** `harmonicPart` is `NonnegKernel.harmonicPart` of
  `M_x` at `x`, a function into `[0, ∞]` with no subtraction; its identity with
  `x − Γ̄^γ_{P_x}` is `expectedCharge_add_harmonicPart`. At a profile `sp` with `Γ̄_sp` finite
  and positive, `𝔥_sp` is `harmonicPart` at `x = Γ̄_sp`.
* **Total definitions.** Every object is defined at every `m` and `x`; the harmonic part,
  the spine and its probabilities are the objects named at a share profile and a fixed point
  finite and positive at every rule, which the statements carry. Exactness is the predicate
  `𝔥 = 0` with no hypothesis bundled.
* **The spine is a kernel.** This module builds no path space: "the spine escapes" is read
  through its probability, the infimum of the row masses of the powers of the spine kernel; the
  killing is one minus the row sum of the spine kernel. The spine's path law is
  `CountableSkeleton.spinePathLaw`, under which the path never stops with this probability
  (`CountableSkeleton.IsSolvedCharge.spinePathLaw_escape_eq`).
* **The least killing is an infimum** in `[0, ∞]`, never assumed attained.

## Scope

Nothing here proves that `𝔥` is harmonic or finite, that exactness is equivalent to the least
solution or to `M_x^n x → 0`, any sufficient condition for exactness, or the escape bound by the
root-choice law. The identities assume a charge positive on every production and share scale
one at every rule (a profile); at other unnormalised shares `d_x + M_x x = ms ⊙ x` holds instead.

## Tags

countable skeleton, harmonic part, Riesz decomposition, exact profile, spine, Doob transform,
escape probability, killing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The harmonic part** `𝔥 = ⨅ n, M_x^n x` at a vector `x`, with `M_x` the mean matrix of the
pricing output at `x`: the part of `x` that the mean matrix never dissipates. At a profile and a
fixed point finite and positive at every rule it is `x − Γ̄^γ_{P_x}`
(`IsSolvedCharge.expectedCharge_add_harmonicPart`). -/
def harmonicPart (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  (G.meanMatrix (G.pricingOutput γ m x)).harmonicPart x

/-- The shares are **exact at `x`** when the harmonic part at `x` vanishes. -/
def IsExactAt (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : Prop :=
  G.harmonicPart γ m x = 0

/-- A profile is **exact** when the harmonic part at its least fixed point vanishes (read where
the least fixed point is finite and positive at every rule). -/
def IsExactProfile (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) : Prop :=
  G.IsExactAt γ m (G.chargedLfp γ m)

/-- **The spine kernel** `𝔎_x(R,S) = M_x(R,S)·x(S)/x(R)`: the Doob transform of the mean matrix of
the pricing output at `x` by `x`. Its row is zero at a rule where `x` is `0` or `∞`. -/
def spineKernel (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : NonnegKernel V :=
  (G.meanMatrix (G.pricingOutput γ m x)).doobTransform x

/-- **The killing of the spine** at a rule, `d_x(R)/x(R)`: the charge per node of the pricing output
at `x` over `x`. It is `0` at a rule where `x` is `0` or `∞`. -/
def spineKilling (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  G.chargePerNode γ (G.pricingOutput γ m x) R / x R

/-- **The escape probability** of the spine at a rule, `esc(R) = 𝔥(R)/x(R)`. It is `0` where `x(R)`
is `0` or `∞`. -/
def escapeProbability (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  G.harmonicPart γ m x R / x R

/-- **The spine's least killing** `𝔨_x = inf_R d_x(R)/x(R)`, an infimum in `[0, ∞]`. -/
def leastSpineKilling (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ R, G.spineKilling γ m x R

variable {G}

/-! ### The pricing output at a finite vector -/

/-- **The charge per node plus the mean matrix at the pricing output reproduce the share scale**: at
a charge positive on every production and `x` finite at every rule,
`d_x(R) + (M_x x)(R) = ms_R(m)·x(R)`. -/
theorem chargePerNode_add_meanMatrix_smul_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hfin : ∀ S, x S ≠ ⊤) (R : V) :
    (G.chargePerNode γ (G.pricingOutput γ m x) + G.meanMatrix (G.pricingOutput γ m x) • x) R =
      G.shareScale m R * x R := by
  have key : ∀ p : G.Production R,
      G.pricingOutput γ m x R p * G.prodCharge γ x p = m R p * x R := fun p =>
    ENNReal.div_mul_cancel (prodCharge_pos x (hγ R p)).ne' (prodCharge_ne_top γ hfin p)
  rw [Pi.add_apply, chargePerNode_apply, NonnegKernel.smul_apply]
  simp only [meanMatrix_apply]
  rw [ENNReal.tsum_tsum_mul_assoc, ← ENNReal.tsum_add, shareScale_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [← mul_add, ← key, prodCharge_eq_tsum]

/-- **At share scale one the vector solves its affine system**: at a charge positive on every
production, `x` finite at every rule and `ms_R(m) = 1` at every rule, `x = d_x + M_x x`. -/
theorem eq_chargePerNode_add_meanMatrix_smul_pricingOutput {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hfin : ∀ S, x S ≠ ⊤) :
    x = G.chargePerNode γ (G.pricingOutput γ m x) + G.meanMatrix (G.pricingOutput γ m x) • x := by
  funext R
  rw [chargePerNode_add_meanMatrix_smul_pricingOutput hγ hfin, hm R, one_mul]

/-! ### The harmonic part and exactness -/

theorem harmonicPart_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) :
    G.harmonicPart γ m x R = ⨅ n, (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R :=
  NonnegKernel.harmonicPart_apply _ _ _

/-- **The escape equation's split**: at a charge positive on every production, share scale one
at every rule and `x` finite at every rule, `x` is the expected charge of the pricing output at
`x` plus the harmonic part at `x` (the Riesz decomposition of `NonnegKernel`). -/
theorem expectedCharge_add_harmonicPart {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hfin : ∀ S, x S ≠ ⊤) :
    G.expectedCharge γ (G.pricingOutput γ m x) + G.harmonicPart γ m x = x :=
  NonnegKernel.potential_add_harmonicPart
    (eq_chargePerNode_add_meanMatrix_smul_pricingOutput hγ hm hfin)

theorem isExactAt_iff (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) : G.IsExactAt γ m x ↔ G.harmonicPart γ m x = 0 := Iff.rfl

theorem isExactProfile_iff (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.IsExactProfile γ m ↔ G.harmonicPart γ m (G.chargedLfp γ m) = 0 := Iff.rfl

/-! ### The spine -/

theorem spineKernel_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R S : V) :
    G.spineKernel γ m x R S = G.meanMatrix (G.pricingOutput γ m x) R S * x S / x R := rfl

theorem spineKilling_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) :
    G.spineKilling γ m x R = G.chargePerNode γ (G.pricingOutput γ m x) R / x R := rfl

theorem escapeProbability_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞) (R : V) :
    G.escapeProbability γ m x R = G.harmonicPart γ m x R / x R := rfl

/-- **The spine moves or stops**: at a charge positive on every production, share scale one at
every rule, `x` finite at every rule and nonzero at `R`, the spine kernel's row mass at `R` plus
its killing at `R` is one. -/
theorem tsum_spineKernel_add_spineKilling {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsClosedShareProfile m) (hfin : ∀ S, x S ≠ ⊤) {R : V} (h0 : x R ≠ 0) :
    ∑' S, G.spineKernel γ m x R S + G.spineKilling γ m x R = 1 :=
  NonnegKernel.tsum_doobTransform_add_div
    (eq_chargePerNode_add_meanMatrix_smul_pricingOutput hγ hm hfin) h0 (hfin R)

/-- **The escape probability is the mass the spine never loses**: for `x` positive and finite at
every rule, `esc(R)` is the infimum over `n` of the row mass at `R` of the `n`-th power of the
spine kernel. -/
theorem escapeProbability_eq_iInf {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} (hpos : ∀ S, x S ≠ 0)
    (hfin : ∀ S, x S ≠ ⊤) (R : V) :
    G.escapeProbability γ m x R = ⨅ n, ∑' S, (G.spineKernel γ m x ^ n) R S :=
  (NonnegKernel.iInf_tsum_doobTransform_pow hpos hfin R).symm

/-- The least killing lies below the killing at every rule. -/
theorem leastSpineKilling_le (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (x : V → ℝ≥0∞) (R : V) : G.leastSpineKilling γ m x ≤ G.spineKilling γ m x R :=
  iInf_le _ R

end CountableSkeleton

end PricedGrammars

end
