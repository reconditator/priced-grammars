/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.GradedMass

/-!
# The powered system's one-step recursion at a real order

The graded mass `derivMass L β R` — the total of the `β`-th powers of the probabilities of the
complete derivations from the rule `R` under the offspring law `L` — satisfies the same
one-step recursion the total mass does, with the probability of a production raised to the
order as its coefficient:

  `derivMass L β R = Σ_p (L.productionLaw R p) ^ β · Π_S (derivMass L β S) ^ c_p(S)`

at every rule, for every real order `β ≥ 0`. The whole-number case is
`PricedGrammars.DerivationLaw.derivMass_natCast`. The outer exponent stays the multiplicity, a
natural number: it counts occurrences of a reference in the production and is not an order.

## Main results

* `PricedGrammars.DerivationLaw.derivMass_rpow` — the recursion at
  a rule with productions, for every offspring law `L` and every real order `β` with
  `0 ≤ β`.

## Modeling decisions

* `L` is an arbitrary offspring law on the skeleton; nothing in the file asks it to be
  subcritical, strictly positive, or the output of a particular charge and share vector, so the
  recursion applies in particular to every law the pricing produces. `L.productionLaw R p` is the
  probability `L` gives the production `p` of `R`, and the probability of a complete derivation
  is the product of these over its internal nodes.
* Values live in `ℝ≥0∞`: the graded mass may be `⊤`, and the recursion holds as an identity of
  extended reals, with no finiteness hypothesis.

## Scope

* The hypothesis `0 ≤ β` in the recursion cannot simply be dropped. Below zero the `ENNReal`
  power sends `0` to `⊤`, so a production of probability zero contributes `⊤` to the sum on
  the right while contributing nothing on the left. A negative order would need a strict
  positivity hypothesis on the production probabilities instead; that statement is not made
  here.
* The file proves only the one-step recursion; it says nothing about which solution of the
  recursion the graded mass is, nor when it is finite.

## Tags

branching process, graded mass, one-step recursion, real order, power mean
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationLaw

open GradedMass

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **The ladder's closure equation at a real order at least zero**: the graded mass of a
rule with productions is the sum over its productions of the production's probability raised
to the order, times the product of the graded masses of the references, each raised to its
multiplicity in the production.

The hypothesis `0 ≤ β` is load-bearing: at a negative order a production of probability zero
raises to `⊤` on the right of the equation while contributing nothing on the left, and the
splitting of a power over a product fails with it. -/
theorem derivMass_rpow (L : ProperLaw G) {β : ℝ} (hβ : 0 ≤ β) {R : V}
    :
    GradedMass.derivMass L β R
      = ∑ p : G.Production R, (L.productionLaw R p) ^ β
          * ∏ S : V, (GradedMass.derivMass L β S) ^ (G.mult R p S) := by
  have key : ∑' w : G.Derivation R, (DerivationLaw.derivMass L w) ^ β
      = ∑ p : G.Production R, (L.productionLaw R p) ^ β
          * ∏ S : V, (∑' w : G.Derivation S, (DerivationLaw.derivMass L w) ^ β) ^ (G.mult R p S)
              := by
    refine tsum_derivation _ (fun _ w => (DerivationLaw.derivMass L w) ^ β)
      (fun p => (L.productionLaw R p) ^ β) ?_
    intro p ch
    change (L.productionLaw R p
      * ∏ c : Σ U : V, Fin (G.mult R p U), DerivationLaw.derivMass L (ch c.1 c.2)) ^ β = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.prod_rpow_of_nonneg hβ]
  rw [GradedMass.derivMass, key]
  exact Finset.sum_congr rfl fun p _ => congrArg _
    (Finset.prod_congr rfl fun S _ => by rw [GradedMass.derivMass])

end DerivationLaw

section

open MeasureTheory Filter
open scoped Topology

/-- **The powered sum of a node-multiplicative mass**: if the mass of a node applying `p` is a
nonnegative factor `c p` times the product of nonnegative masses `m'` of its children, the powered
sum of the masses over the derivations from `R` is `Σ_p c(p)^β · Π_U Y'_β(U)^{c_p(U)}`, with `Y'_β`
the powered sums of `m'`, at every real order `β`. -/
theorem Skeleton.tsum_ofReal_rpow_of_node {V : Type*} [Fintype V] {G : Skeleton V}
    {R : V} (m : G.Derivation R → ℝ) (m' : ∀ U, G.Derivation U → ℝ)
    (c : G.Production R → ℝ) (hc : ∀ p, 0 ≤ c p) (hm' : ∀ U x, 0 ≤ m' U x)
    (hm : ∀ p ch, m (.node p ch) = c p * ∏ o : Σ U, Fin (G.mult R p U), m' o.1 (ch o.1 o.2))
    (β : ℝ) :
    ∑' τ, ENNReal.ofReal (m τ) ^ β =
      ∑ p, ENNReal.ofReal (c p) ^ β * ∏ U, (∑' x, ENNReal.ofReal (m' U x) ^ β) ^ G.mult R p U := by
  refine DerivationLaw.tsum_derivation _
    (fun U x => ENNReal.ofReal (m' U x) ^ β) (fun p => ENNReal.ofReal (c p) ^ β) fun p ch => ?_
  rw [hm, ENNReal.ofReal_mul (hc p), ENNReal.ofReal_prod_of_nonneg (fun o _ => hm' _ _),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun o _ => ENNReal.ofReal_ne_top),
    ENNReal.prod_rpow_of_ne_top (fun o _ => ENNReal.ofReal_ne_top)]

end

end PricedGrammars
