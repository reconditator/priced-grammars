/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Finitely many rules: a per-rule charge floor is a charge floor

On a countable skeleton with finitely many rules, a charge with a floor at each rule (a positive
constant at most the charge of every production of that rule) has a charge floor: the least of the
rules' floors. A rule may have infinitely many productions. So every conclusion of the pricing under
a charge floor holds at a per-rule floor on finitely many rules: on a productive skeleton every
share profile `sp` prices a proper, strictly positive law that finishes, with expected size from `R`
at most `Γ̄_sp(R)/γ_min` and expected number of expansions from `R` at most `Γ̄_sp(R)/γ_min`.

## Main results

* `CountableSkeleton.HasPerRuleChargeFloor.hasChargeFloor_of_finite` — on finitely many rules a
  per-rule charge floor is a charge floor; no other hypothesis.

On a productive skeleton with finitely many rules, at a share profile and a charge with a
per-rule charge floor (each rule has countably many productions, possibly infinitely many):
* `CountableSkeleton.safe_pricing_proper_of_hasPerRuleChargeFloor` — `P_sp` is proper and
  strictly positive, with both contribution identities.
* `CountableSkeleton.safe_pricing_meanMatrix_of_hasPerRuleChargeFloor` — `Γ̄ = d + MΓ̄` with every
  term finite, `d ≥ γ_min`, the bounds on the entries and row sums of the mean matrix, and the
  convergence norm at most one at every rule.
* `CountableSkeleton.safe_pricing_finishing_of_hasPerRuleChargeFloor` — finite expected charge,
  expected size from `R` at most `Γ̄(R)/γ_min`, finite expected size, and finishing.
* `CountableSkeleton.safe_pricing_ranking_of_hasPerRuleChargeFloor` — the one-step drift and the
  expected number of nodes of a finite derivation from `R` at most `Γ̄(R)/γ_min`.

## Modeling decisions

* **Finitely many rules** is the instance `[Finite V]` on the rule type; the productions of each
  rule form a countable type, finite or infinite.
* **`γ_min`** is `CountableSkeleton.leastCharge`, the infimum of the charge over all productions;
  under the hypotheses here it is positive, at least the least of the rules' floors.
* The four corollaries are the statements of `PricedGrammars.Countable.PricedLawUnderFloor` read
  at the charge floor given by `HasPerRuleChargeFloor.hasChargeFloor_of_finite`.

## Scope

* Finitely many rules cannot be dropped: on the pass chain
  `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1` at the charge
  `CountableSkeleton.SolvedChargeContinuumWitness.passCharge c` (two productions per rule, every
  charge positive by `CountableSkeleton.SolvedChargeContinuumWitness.passCharge_pos`, so every
  rule has a floor), the least pricing of equal shares does not finish for `c > 2`
  (`SolvedChargeContinuumWitness.extinctionVector_pricingOutput_chargedLfp_lt_one`).
* The bounds divide by `γ_min`; under the positive rule floor alone, without a per-rule charge
  floor, nothing here is stated.

## Tags

countable skeleton, finitely many rules, charge floor, per-rule charge floor, pricing output,
finishing, expected size
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **On finitely many rules a per-rule charge floor is a charge floor**: the least of the rules'
floors is at most the charge of every production. -/
theorem HasPerRuleChargeFloor.hasChargeFloor_of_finite [Finite V]
    (h : G.HasPerRuleChargeFloor γ) : G.HasChargeFloor γ := by
  choose c hc hle using h
  obtain ⟨a, ha, hac⟩ := Finite.exists_pos_le_of_forall_pos hc
  exact ⟨a, ha, fun R p => (hac R).trans (hle R p)⟩

/-- **Every profile prices a proper, strictly positive law on finitely many rules under a per-rule
charge floor**: on a productive skeleton, at a share profile with `Γ̄ = Γ̄_sp` and `P = P_sp`,
`P` is a strictly positive probability row at every rule, `P(p|R)·Γ̄(p) = sp_p·Γ̄(R)` and
`Σ_p P(p|R)·Γ̄(p) = Γ̄(R)`. -/
theorem safe_pricing_proper_of_hasPerRuleChargeFloor [Finite V] (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasPerRuleChargeFloor γ) :
    (∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p = 1) ∧
    (∀ R p, 0 < G.pricingOutput γ m (G.chargedLfp γ m) R p) ∧
    (∀ R p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        G.prodCharge γ (G.chargedLfp γ m) p = m R p * G.chargedLfp γ m R) ∧
    ∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        G.prodCharge γ (G.chargedLfp γ m) p = G.chargedLfp γ m R :=
  safe_pricing_proper_of_hasChargeFloor hG hm hfl.hasChargeFloor_of_finite

/-- **The mean matrix of every profile on finitely many rules under a per-rule charge floor**: on
a productive skeleton, at a share profile with `Γ̄ = Γ̄_sp`, charge per node `d` and mean matrix `M`
of its pricing output: `Γ̄ = d + MΓ̄` with `Γ̄`, `d` and `MΓ̄` finite at every rule; `d ≥ γ_min`;
`M(R,S) ≤ Γ̄(R)/Γ̄(S)`; `Σ_S M(R,S) ≤ Γ̄(R)/γ_min`; `M^n(R,R) ≤ 1`; and the convergence norm of
`M` is at most one at every rule. -/
theorem safe_pricing_meanMatrix_of_hasPerRuleChargeFloor [Finite V] (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasPerRuleChargeFloor γ) :
    G.chargedLfp γ m =
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) +
          G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) •
            G.chargedLfp γ m ∧
    (∀ R, G.chargedLfp γ m R ≠ ⊤ ∧
      G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≠ ⊤ ∧
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) •
        G.chargedLfp γ m) R ≠ ⊤) ∧
    (∀ R, G.leastCharge γ ≤
      G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R) ∧
    (∀ R S, G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S ≤
      G.chargedLfp γ m R / G.chargedLfp γ m S) ∧
    (∀ R, ∑' S, G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S ≤
      G.chargedLfp γ m R / G.leastCharge γ) ∧
    (∀ n R, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n) R R ≤ 1) ∧
    ∀ R, NonnegKernel.convergenceNorm
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))) R ≤ 1 :=
  safe_pricing_meanMatrix_of_hasChargeFloor hG hm hfl.hasChargeFloor_of_finite

/-- **Every profile prices a law that finishes, on finitely many rules under a per-rule charge
floor**: on a productive skeleton, at a share profile with `Γ̄ = Γ̄_sp` and pricing output `P`:
the expected charge of `P` is at most `Γ̄` and finite, the expected size of `P` from `R` is at
most `Γ̄(R)/γ_min` and finite, and `P` finishes from every rule. -/
theorem safe_pricing_finishing_of_hasPerRuleChargeFloor [Finite V] (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasPerRuleChargeFloor γ) :
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) ≤
        G.chargedLfp γ m ∧
    G.HasFiniteExpectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) ∧
    (∀ R, G.expectedSize (G.pricingOutput γ m (G.chargedLfp γ m)) R ≤
      G.chargedLfp γ m R / G.leastCharge γ) ∧
    G.HasFiniteExpectedSize (G.pricingOutput γ m (G.chargedLfp γ m)) ∧
    G.IsFinishing (G.pricingOutput γ m (G.chargedLfp γ m)) :=
  safe_pricing_finishing_of_hasChargeFloor hG hm hfl.hasChargeFloor_of_finite

/-- **The ranking reading on finitely many rules under a per-rule charge floor**: on a productive
skeleton, at a share profile with `Γ̄ = Γ̄_sp`, pricing output `P` and charge per node `d`, the
expected sum of `Γ̄` over the references of the production drawn at an `R`-node is
`Γ̄(R) − d(R) ≤ Γ̄(R) − γ_min`, and the expected number of nodes of a finite derivation from `R`
is at most `Γ̄(R)/γ_min`. -/
theorem safe_pricing_ranking_of_hasPerRuleChargeFloor [Finite V] (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasPerRuleChargeFloor γ) :
    (∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.chargedLfp γ m S =
      G.chargedLfp γ m R -
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R) ∧
    (∀ R, G.chargedLfp γ m R -
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≤
      G.chargedLfp γ m R - G.leastCharge γ) ∧
    ∀ R, ∑' τ : G.Derivation R,
        G.derivMass (G.pricingOutput γ m (G.chargedLfp γ m)) τ * (τ.nodeCount : ℝ≥0∞) ≤
      G.chargedLfp γ m R / G.leastCharge γ :=
  safe_pricing_ranking_of_hasChargeFloor hG hm hfl.hasChargeFloor_of_finite

end CountableSkeleton

end PricedGrammars

end
