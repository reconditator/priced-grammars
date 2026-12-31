/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedWellPosed
public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedAtSharesWellPosed
import PricedGrammars.ChargedOperator.ChargedSubcritical
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# A nonnegative function in place of the charge: the pricing output at the fixed point

Put a nonnegative function `γ` on productions in place of the charge, on a productive skeleton,
and ask that `γ > 0` at every production that references no rule. Then at every share
vector the operator at shares has exactly one strictly positive fixed point `Γ` (and, under the
library's reading `0⁻¹ = 0` of a vanishing term, no other fixed point); at `Γ` every production
charge is positive, `Γ` is at least every `c` below `γ` on the productions that
reference no rule, the pricing output at `Γ` is a proper, strictly positive, subcritical law, and
`Γ` is that law's expected `γ`-charge (`expectedCharge`). Conversely a fixed point at which
every production charge is positive exists only if `γ > 0` at every production
that references no rule.

## Main results

* `isSubcriticalLaw_pricingOutput_of_noFreeDerivation` — `0 ≤ γ`, no free derivation, productive,
  a share vector, ANY strictly positive state: the pricing output is subcritical.
* `isPositiveLaw_pricingOutput_of_noFreeDerivation` — `0 ≤ γ`, no free derivation, positive
  shares, any strictly positive state: the pricing output is strictly positive.
* `isProperLaw_pricingOutput_of_noFreeDerivation` — `0 ≤ γ`, no free derivation, a share vector, a
  strictly positive fixed point: the pricing output is proper.
* `eq_expectedCharge_of_noFreeDerivation` — `0 ≤ γ`, no free derivation, a share vector, a
  strictly positive state at which the pricing output is subcritical: the state is the output's
  expected `γ`-charge.
* `existsUnique_isNonnegFixedPoint_pricingOutput_of_nonneg` — THE HEADLINE, in the plain
  hypotheses (`0 ≤ γ`, productive, `γ > 0` on the productions that reference no rule, a
  share vector): the fixed points are exactly one `Γ`, with every property listed above.
* `existsUnique_pos_isNonnegFixedPoint_of_nonneg` — the same hypotheses: exactly one
  strictly positive fixed point, and the same properties at it. This form counts strictly positive
  fixed points only, at which no vanishing term of the harmonic sum is met, so it does not depend
  on how such a term is read.
* `exists_isNonnegFixedPoint_prodCharge_pos_iff` — `0 ≤ γ`, productive, a share
  vector: a fixed point with every production charge positive exists iff
  `γ > 0` on the productions that reference no rule.
* `safe_pricingOutput_of_prodCharge_pos` — `0 ≤ γ`, productive, a share vector, a fixed
  point at which every production charge is positive: the pricing output there
  is proper, strictly positive and subcritical. It composes the three output statements above
  with `Skeleton.noFreeDerivation_of_prodCharge_pos` and
  `Skeleton.pos_of_isNonnegFixedPoint_of_noFreeDerivation`, as one statement whose
  hypotheses are the condition on production charges rather than the no-free-derivation condition.

## Modeling decisions

* This is a statement about the operator and its pricing output beyond the contract of the
  pricing, which requires a positive charge on every active production; it widens nothing that
  is priced. Here `γ` is a real function on productions with `0 ≤ γ`, and its value at a
  production that references a rule is any nonnegative number, zero included.
* The law is the pricing output `pricingOutput γ m Γ` at the fixed point, read off and nothing
  else; the shares enter as themselves.
* The plain hypotheses of the headline are the no-free-derivation condition written out
  (`Skeleton.noFreeDerivation_iff`).
* Two forms of the headline. `existsUnique_pos_isNonnegFixedPoint_of_nonneg` counts
  strictly positive fixed points, at which every production charge is
  positive, so it does not depend on how a vanishing term of the harmonic sum is read.
  `existsUnique_isNonnegFixedPoint_pricingOutput_of_nonneg` also excludes every other
  fixed point of the nonnegative orthant, under the library's reading `0⁻¹ = 0`.
* The headline holds on every skeleton meeting its hypotheses, with no start rule and no
  reachability assumption; its hypotheses are read on every production.

## Scope

* Finite skeletons; no countable statement is made.
* Every result assumes `0 ≤ γ`; a function with a negative value is not treated.
* The converse is about fixed points at which every production charge is
  positive. A fixed point that is merely strictly positive, with a vanishing production charge
  of some production, is not excluded by it.
* No statement here reads the fixed point back from a law (no two-sided correspondence beyond
  the positive charge), and no statement is made on the iteration, its convergence or its rate.

## Tags

charge, pricing output, subcritical, expected charge, share vector
-/

@[expose] public section

noncomputable section

namespace PricedGrammars
namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- At share-normalised shares, on a skeleton, at any state at which every production
charge is positive, the state is the affine image of itself under the
mean matrix of the pricing output, offset by its expected one-step `γ`. -/
theorem eq_chargePerNode_add_mulVec_pricingOutput {γ m : G.ProdFun}
    (hm : G.IsShareNormalized m) {v : V → ℝ}
    (hpay : ∀ R (p : G.Production R), 0 < G.prodCharge γ v p) :
    v = G.chargePerNode γ (G.pricingOutput γ m v)
      + (G.meanMatrix (G.pricingOutput γ m v)).mulVec v := by
  funext R
  have h1 := sum_chargedPAtShares_mul_prodCharge (γ := γ) (m := m) (x := v) (R := R)
    fun p => (hpay R p).ne'
  have h2 := sum_mul_prodCharge (G.pricingOutput γ m v) γ v R
  rw [hm R] at h1
  have hn : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  rw [Pi.add_apply, ← h2]
  simp only [pricingOutput]
  rw [h1, div_self hn, one_mul]

/-- **Strict positivity.** For a nonnegative `γ` without free derivations, at positive shares and
any strictly positive state, the pricing output is strictly positive. -/
theorem isPositiveLaw_pricingOutput_of_noFreeDerivation {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hm : G.IsUnnormalizedShares m) {v : V → ℝ} (hv : ∀ S, 0 < v S) :
    G.IsPositiveLaw (G.pricingOutput γ m v) := fun R p => by
  rw [pricingOutput_apply]
  have hn : (0 : ℝ) < G.n R := by
    exact_mod_cast G.n_pos R
  exact div_pos (mul_pos (hm R p) (hv R))
    (mul_pos hn (NoFreeDerivation.prodCharge_pos hγ hnfd hv p))

/-- **Subcriticality.** For a nonnegative `γ` without free derivations on a productive skeleton,
at a share vector and any strictly positive state, the pricing output is subcritical. By the
affine identity of the state and reachability of a production with positive `γ`. -/
theorem isSubcriticalLaw_pricingOutput_of_noFreeDerivation [DecidableEq V]
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hG : G.Productive) (hm : G.IsShareVector m) {v : V → ℝ} (hv : ∀ S, 0 < v S) :
    G.IsSubcriticalLaw (G.pricingOutput γ m v) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isSubcriticalLaw_of_isEmpty G _
  have hpay : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ v p :=
    fun R p => NoFreeDerivation.prodCharge_pos hγ hnfd hv p
  have hP := isPositiveLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm.1 hv
  obtain ⟨N, ε, hε, hreach⟩ :=
    exists_reach_uniform (G.meanMatrix_nonneg fun S q => (hP S q).le)
      (chargePerNode_nonneg hγ fun S q => (hP S q).le)
      (fun R => exists_pow_mulVec_chargePerNode_pos hγ hP
        (IsProductive.reachesCharged hγ hnfd (hG R)))
  exact spectralRadius_lt_one_of_affine_reach (G.meanMatrix_nonneg fun S q => (hP S q).le) hv
    (eq_chargePerNode_add_mulVec_pricingOutput hm.2 hpay) hε
    hreach

/-- **Properness.** For a nonnegative `γ` without free derivations, at a share vector, the
pricing output at a strictly positive fixed point is a proper law. -/
theorem isProperLaw_pricingOutput_of_noFreeDerivation
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hpos : ∀ R, 0 < Γ R) :
    G.IsProperLaw (G.pricingOutput γ m Γ) :=
  ⟨fun R p => (isPositiveLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm.1 hpos R p).le,
    fun _ => sum_chargedPAtShares hm.1 hΓ.2
      (fun _ p => NoFreeDerivation.prodCharge_pos hγ hnfd hpos p)⟩

/-- **The expected `γ`-charge.** For a nonnegative `γ` without free derivations, at a
share vector, a strictly positive state at which the pricing output is subcritical is the
expected `γ`-charge of a derivation drawn from that output. -/
theorem eq_expectedCharge_of_noFreeDerivation [DecidableEq V] {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hnfd : G.NoFreeDerivation γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hpos : ∀ R, 0 < Γ R)
    (hsub : G.IsSubcriticalLaw (G.pricingOutput γ m Γ)) :
    Γ = G.expectedCharge γ (G.pricingOutput γ m Γ) :=
  (G.affine_iff_eq_expectedCharge hsub Γ).mp fun R => congrFun
    (eq_chargePerNode_add_mulVec_pricingOutput hm.2
      fun _ p => NoFreeDerivation.prodCharge_pos hγ hnfd hpos p) R

/-- **The headline beyond the contract.** Let `γ ≥ 0` be a function on the productions of a
productive skeleton, positive at every production that references no rule, and `m`
a share vector. The fixed points of the operator at shares are exactly one `Γ`; `Γ` is strictly
positive, every production charge is positive at it, `Γ` is at least every
`c` below `γ` on the productions that reference no rule, and the pricing output at `Γ` is a
proper, strictly positive, subcritical law whose expected `γ`-charge is `Γ`. -/
theorem existsUnique_isNonnegFixedPoint_pricingOutput_of_nonneg [DecidableEq V]
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hG : G.Productive) (hfree : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → 0 < γ R p)
    (hm : G.IsShareVector m) :
    ∃ Γ, (∀ Γ', G.IsNonnegFixedPoint γ m Γ' ↔ Γ' = Γ) ∧ (∀ R, 0 < Γ R) ∧
      (∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p) ∧
      (∀ c : ℝ, (∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p) →
        ∀ R, c ≤ Γ R) ∧
      G.IsProperLaw (G.pricingOutput γ m Γ) ∧ G.IsPositiveLaw (G.pricingOutput γ m Γ) ∧
      G.IsSubcriticalLaw (G.pricingOutput γ m Γ) ∧
      Γ = G.expectedCharge γ (G.pricingOutput γ m Γ) := by
  have hnfd : G.NoFreeDerivation γ :=
    (noFreeDerivation_iff γ).mpr fun R p hp => (hfree R p hp).ne'
  have hsn := IsShareSubnormalized.of_isShareNormalized hm.2
  obtain ⟨Γ, hΓ, huniq⟩ :=
    existsUnique_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1 hsn
  have hpos := pos_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1 hΓ
  have hsc := isSubcriticalLaw_pricingOutput_of_noFreeDerivation hγ hnfd hG hm hpos
  exact ⟨Γ, fun Γ' => ⟨huniq Γ', fun h => h ▸ hΓ⟩, hpos,
    fun _ p => NoFreeDerivation.prodCharge_pos hγ hnfd hpos p,
    fun _ hc R => le_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1 hsn hc hΓ R,
    isProperLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm hΓ hpos,
    isPositiveLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm.1 hpos, hsc,
    eq_expectedCharge_of_noFreeDerivation hγ hnfd hm hpos hsc⟩

/-- **The headline beyond the contract, counting strictly positive fixed points.** Let `γ ≥ 0` be
a function on the productions of a productive skeleton, positive at every production
that references no rule, and `m` a share vector. The operator at shares has exactly one strictly
positive fixed point; at every strictly positive fixed point `Γ` every production charge is
positive (so no vanishing term of the harmonic sum is met), `Γ` is at least every
`c` below `γ` on the productions that reference no rule, and the pricing output at `Γ` is a
proper, strictly positive, subcritical law whose expected `γ`-charge is `Γ`.

Kept, though the proof does not read it: that `Γ` is strictly positive, in the second part. Every
nonnegative fixed point is, and the proof shows it. The part says it because at a strictly positive
state no production charge vanishes, and the operator does not depend on how `1/0` is read. -/
theorem existsUnique_pos_isNonnegFixedPoint_of_nonneg [DecidableEq V]
    {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hG : G.Productive) (hfree : ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → 0 < γ R p)
    (hm : G.IsShareVector m) :
    (∃! Γ, (∀ R, 0 < Γ R) ∧ G.IsNonnegFixedPoint γ m Γ) ∧
      ∀ Γ, (∀ R, 0 < Γ R) → G.IsNonnegFixedPoint γ m Γ →
        (∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p) ∧
        (∀ c : ℝ, (∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → c ≤ γ R p) →
          ∀ R, c ≤ Γ R) ∧
        G.IsProperLaw (G.pricingOutput γ m Γ) ∧ G.IsPositiveLaw (G.pricingOutput γ m Γ) ∧
        G.IsSubcriticalLaw (G.pricingOutput γ m Γ) ∧
        Γ = G.expectedCharge γ (G.pricingOutput γ m Γ) := by
  obtain ⟨Γ₀, hiff, hpos₀, h₀⟩ :=
    existsUnique_isNonnegFixedPoint_pricingOutput_of_nonneg hγ hG hfree hm
  refine ⟨⟨Γ₀, ⟨hpos₀, (hiff Γ₀).mpr rfl⟩, fun Γ hΓ => (hiff Γ).mp hΓ.2⟩, fun Γ _ hΓ => ?_⟩
  rw [(hiff Γ).mp hΓ]
  exact h₀

/-- **The boundary.** For `γ ≥ 0` on a productive skeleton, at a share vector, a
fixed point at which every production charge is positive exists if and only
if `γ > 0` at every production that references no rule. -/
theorem exists_isNonnegFixedPoint_prodCharge_pos_iff {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hG : G.Productive)
    (hm : G.IsShareVector m) :
    (∃ Γ, G.IsNonnegFixedPoint γ m Γ ∧ ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p)
      ↔ ∀ R (p : G.Production R), (∀ S, G.mult R p S = 0) → 0 < γ R p := by
  refine ⟨fun ⟨_, _, hpay⟩ _ _ hp => charge_pos_of_prodCharge_pos hpay hp, fun hfree => ?_⟩
  have hnfd : G.NoFreeDerivation γ :=
    (noFreeDerivation_iff γ).mpr fun R p hp => (hfree R p hp).ne'
  obtain ⟨Γ, hΓ, -⟩ := existsUnique_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1
    (IsShareSubnormalized.of_isShareNormalized hm.2)
  exact ⟨Γ, hΓ, fun _ p => NoFreeDerivation.prodCharge_pos hγ hnfd
    (pos_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1 hΓ) p⟩

/-- **The output is safe where every production charge pays.** On a productive skeleton,
at a share vector, for `γ ≥ 0`, the pricing output at a fixed point at which every production
charge is positive is proper, strictly positive and subcritical. -/
theorem safe_pricingOutput_of_prodCharge_pos [DecidableEq V] {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (hG : G.Productive)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hpay : ∀ R (p : G.Production R), 0 < G.prodCharge γ Γ p) :
    G.IsProperLaw (G.pricingOutput γ m Γ) ∧ G.IsPositiveLaw (G.pricingOutput γ m Γ) ∧
      G.IsSubcriticalLaw (G.pricingOutput γ m Γ) := by
  have hnfd := noFreeDerivation_of_prodCharge_pos hpay
  have hpos := pos_of_isNonnegFixedPoint_of_noFreeDerivation hγ hnfd hG hm.1 hΓ
  exact ⟨isProperLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm hΓ hpos,
    isPositiveLaw_pricingOutput_of_noFreeDerivation hγ hnfd hm.1 hpos,
    isSubcriticalLaw_pricingOutput_of_noFreeDerivation hγ hnfd hG hm hpos⟩

end Skeleton
end PricedGrammars
