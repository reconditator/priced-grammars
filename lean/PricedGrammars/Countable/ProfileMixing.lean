/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.CertifiedShareSets
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeTargets

/-!
# Mixtures and rule-by-rule assemblies of share profiles price safely

On a countable skeleton, a mixture `(1 − λ)·sp′ + λ·sp⁰` of two share profiles (`λ ∈ [0, 1]`) and a
rule-by-rule assembly `R ↦ sp_{a(R)}(R, ·)` of any family of share profiles are share profiles. This
module reads what the pricing gives at such a profile on a productive skeleton, at the two sizes the
countable theory has a safety statement for.

* **Finitely many rules, per-rule charge floor.** A rule may have infinitely many productions; every
  rule has a positive constant at most the charges of its productions. The mixture and the assembly
  have exactly one solved charge (the least fixed point `Γ̄`), are exact profiles, and their pricing
  output at `Γ̄` has spectral radius `ρ(M) < 1`: they price as on a finite grammar, margin included.
* **Any countable skeleton, charge floor.** One positive constant is at most every charge. The law
  priced at the least fixed point is a strictly positive probability row at every rule, has expected
  size from `R` at most `Γ̄(R)/γ_min`, finite expected size, and finishes.

## Main results

On a productive countable skeleton with finitely many rules, at a per-rule charge floor:
* `CountableSkeleton.mixture_safe_pricing_of_hasPerRuleChargeFloor` — two share profiles and
  `λ ≤ 1`: the mixture is a share profile, its solved charges are exactly `Γ̄`, it is exact, and
  `ρ(M) < 1`.
* `CountableSkeleton.rowAssembly_safe_pricing_of_hasPerRuleChargeFloor` — the same for the
  rule-by-rule assembly of any family of share profiles.

On a productive countable skeleton, at a charge floor:
* `CountableSkeleton.mixture_safe_pricing_of_hasChargeFloor` — two share profiles and `λ ≤ 1`:
  the mixture is a share profile, and its priced law is proper, strictly positive, of expected
  size at most `Γ̄(R)/γ_min` from `R`, of finite expected size, and finishing.
* `CountableSkeleton.rowAssembly_safe_pricing_of_hasChargeFloor` — the same for the rule-by-rule
  assembly of any family of share profiles.

## Modeling decisions

* The mixture is the share-function combination `(1 − λ) • sp′ + λ • sp⁰` with `λ ∈ [0, 1]` in
  `[0, ∞]`, as `CountableSkeleton.isShareProfile_mixture` has it; the assembly is
  `fun R p => sps (a R) R p` for a family `sps : ι → _` and a choice `a : V → ι`, as
  `CountableSkeleton.isShareProfile_rowAssembly` has it. Both combine shares; no law is formed
  from a law.
* Finitely many rules is `[Fintype V]` with `[DecidableEq V]` (the spectral radius is read on the
  real matrix `toMatrix M`); the per-rule charge floor gives a positive charge
  (`CountableSkeleton.HasPerRuleChargeFloor.isPositiveCharge`) and the positive rule floor at every
  profile (`CountableSkeleton.HasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile`).
* "Its solved charges are exactly `Γ̄`" is the equivalence `IsSolvedCharge γ m y ↔ y = Γ̄` for every
  `y`; exactness is `CountableSkeleton.IsExactProfile`.
* "Proper and strictly positive" are the row sums `Σ_p P(p|R) = 1` and `0 < P(p|R)` of
  `P = pricingOutput γ m Γ̄`; size and finishing are `expectedSize`, `HasFiniteExpectedSize`,
  `IsFinishing`.

## Scope

* At a charge floor on infinitely many rules nothing is claimed on a margin (`ρ(M) < 1`) or on
  exactness of a mixture or an assembly; whether a mixture of two bounded-charge profiles keeps
  the tangent margin positive is not decided here.
* Productivity is assumed throughout; the per-rule floor at the first size gives the positive charge
  that `CountableSkeleton.isExactProfile_of_finite_of_isPositiveCharge` asks, and the charge floor
  at the second is the floor of `CountableSkeleton.safe_pricing_finishing_of_hasChargeFloor`;
  neither is weakened here.

## Tags

countable skeleton, share profile, mixture, rule-by-rule assembly, per-rule charge floor, charge
floor, exact profile, spectral radius, finishing, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### Finitely many rules, per-rule charge floor -/

/-- **A mixture of two profiles prices as on a finite grammar**: on a productive skeleton with
finitely many rules, at a per-rule charge floor, the mixture `(1 − λ)·sp′ + λ·sp⁰` of two share
profiles (`λ ≤ 1`) is a share profile whose only solved charge is its least fixed point `Γ̄`; it is
exact, and its pricing output at `Γ̄` is subcritical, `ρ(M) < 1`. -/
theorem mixture_safe_pricing_of_hasPerRuleChargeFloor [Fintype V] [DecidableEq V]
    (hP : G.Productive) (hfl : G.HasPerRuleChargeFloor γ) {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞}
    (hsp' : G.IsShareProfile sp') (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam : lam ≤ 1) :
    G.IsShareProfile ((1 - lam) • sp' + lam • sp₀) ∧
    (∀ y : V → ℝ≥0∞, G.IsSolvedCharge γ ((1 - lam) • sp' + lam • sp₀) y ↔
      y = G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)) ∧
    G.IsExactProfile γ ((1 - lam) • sp' + lam • sp₀) ∧
    (G.meanMatrix (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)))).toMatrix.realRadius < 1 := by
  have hm := isShareProfile_mixture hsp' hsp₀ hlam
  have hγ := hfl.isPositiveCharge
  have hrf := hfl.hasPositiveRuleFloor_of_isShareProfile hm
  exact ⟨hm, fun _ => isSolvedCharge_iff_eq_chargedLfp_of_finite hP hγ hm hrf,
    isExactProfile_of_finite_of_isPositiveCharge hγ hm.1 (fun R => (hm.2 R).le),
    realRadius_chargedLfp_lt_one hP hγ hm hrf⟩

/-- **A rule-by-rule assembly of profiles prices as on a finite grammar**: on a productive
skeleton with finitely many rules, at a per-rule charge floor, the profile that takes at each rule
`R` the row of `sps (a R)` (any family of share profiles) is a share profile whose only solved
charge is its least fixed point `Γ̄`; it is exact, and its pricing output at `Γ̄` is subcritical,
`ρ(M) < 1`. -/
theorem rowAssembly_safe_pricing_of_hasPerRuleChargeFloor [Fintype V] [DecidableEq V]
    (hP : G.Productive) (hfl : G.HasPerRuleChargeFloor γ) {ι : Type*}
    {sps : ι → ∀ R, G.Production R → ℝ≥0∞} (hsps : ∀ i, G.IsShareProfile (sps i)) (a : V → ι) :
    G.IsShareProfile (fun R p => sps (a R) R p) ∧
    (∀ y : V → ℝ≥0∞, G.IsSolvedCharge γ (fun R p => sps (a R) R p) y ↔
      y = G.chargedLfp γ (fun R p => sps (a R) R p)) ∧
    G.IsExactProfile γ (fun R p => sps (a R) R p) ∧
    (G.meanMatrix (G.pricingOutput γ (fun R p => sps (a R) R p)
      (G.chargedLfp γ (fun R p => sps (a R) R p)))).toMatrix.realRadius < 1 := by
  have hm := isShareProfile_rowAssembly a hsps
  have hγ := hfl.isPositiveCharge
  have hrf := hfl.hasPositiveRuleFloor_of_isShareProfile hm
  exact ⟨hm, fun _ => isSolvedCharge_iff_eq_chargedLfp_of_finite hP hγ hm hrf,
    isExactProfile_of_finite_of_isPositiveCharge hγ hm.1 (fun R => (hm.2 R).le),
    realRadius_chargedLfp_lt_one hP hγ hm hrf⟩

/-! ### Any countable skeleton, charge floor -/

/-- **A mixture of two profiles prices a law that finishes**: on a productive skeleton at a charge
floor, the mixture `(1 − λ)·sp′ + λ·sp⁰` of two share profiles (`λ ≤ 1`) is a share profile, and
its law `P` priced at the least fixed point `Γ̄` is a strictly positive probability row at every
rule, has expected size from `R` at most `Γ̄(R)/γ_min`, has finite expected size, and finishes. -/
theorem mixture_safe_pricing_of_hasChargeFloor (hP : G.Productive) (hfl : G.HasChargeFloor γ)
    {sp' sp₀ : ∀ R, G.Production R → ℝ≥0∞} (hsp' : G.IsShareProfile sp')
    (hsp₀ : G.IsShareProfile sp₀) {lam : ℝ≥0∞} (hlam : lam ≤ 1) :
    G.IsShareProfile ((1 - lam) • sp' + lam • sp₀) ∧
    (∀ R, ∑' p, G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)) R p = 1) ∧
    (∀ R p, 0 < G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀)) R p) ∧
    (∀ R, G.expectedSize (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
        (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀))) R ≤
      G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀) R / G.leastCharge γ) ∧
    G.HasFiniteExpectedSize (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀))) ∧
    G.IsFinishing (G.pricingOutput γ ((1 - lam) • sp' + lam • sp₀)
      (G.chargedLfp γ ((1 - lam) • sp' + lam • sp₀))) := by
  have hm := isShareProfile_mixture hsp' hsp₀ hlam
  have h1 := safe_pricing_proper_of_hasChargeFloor hP hm hfl
  have h2 := safe_pricing_finishing_of_hasChargeFloor hP hm hfl
  exact ⟨hm, h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩

/-- **A rule-by-rule assembly of profiles prices a law that finishes**: on a productive skeleton
at a charge floor, the profile that takes at each rule `R` the row of `sps (a R)` (any family of
share profiles) is a share profile, and its law `P` priced at the least fixed point `Γ̄` is a
strictly positive probability row at every rule, has expected size from `R` at most
`Γ̄(R)/γ_min`, has finite expected size, and finishes. -/
theorem rowAssembly_safe_pricing_of_hasChargeFloor (hP : G.Productive)
    (hfl : G.HasChargeFloor γ) {ι : Type*} {sps : ι → ∀ R, G.Production R → ℝ≥0∞}
    (hsps : ∀ i, G.IsShareProfile (sps i)) (a : V → ι) :
    G.IsShareProfile (fun R p => sps (a R) R p) ∧
    (∀ R, ∑' p, G.pricingOutput γ (fun R p => sps (a R) R p)
      (G.chargedLfp γ (fun R p => sps (a R) R p)) R p = 1) ∧
    (∀ R p, 0 < G.pricingOutput γ (fun R p => sps (a R) R p)
      (G.chargedLfp γ (fun R p => sps (a R) R p)) R p) ∧
    (∀ R, G.expectedSize (G.pricingOutput γ (fun R p => sps (a R) R p)
        (G.chargedLfp γ (fun R p => sps (a R) R p))) R ≤
      G.chargedLfp γ (fun R p => sps (a R) R p) R / G.leastCharge γ) ∧
    G.HasFiniteExpectedSize (G.pricingOutput γ (fun R p => sps (a R) R p)
      (G.chargedLfp γ (fun R p => sps (a R) R p))) ∧
    G.IsFinishing (G.pricingOutput γ (fun R p => sps (a R) R p)
      (G.chargedLfp γ (fun R p => sps (a R) R p))) := by
  have hm := isShareProfile_rowAssembly a hsps
  have h1 := safe_pricing_proper_of_hasChargeFloor hP hm hfl
  have h2 := safe_pricing_finishing_of_hasChargeFloor hP hm hfl
  exact ⟨hm, h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩

end CountableSkeleton

end PricedGrammars
