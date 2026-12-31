/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Moments.ProductionAverages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.HomogeneousProductionCharge -- shake: keep (command)

/-!
# Per-rule central moments of a statistic, and the row variance as one

Per-rule averages of a statistic of the productions under a row `P` of reals: the `k`-th central
moment of a statistic on the productions of one rule, two identities for the assignment average
`pricedAvg`, and two facts about the row variance. On a row that sums to one, the
self-covariance `pricedCov` of `PricedGrammars.DerivationLaw.Moments.ProductionAverages` is
the second central moment
`productionCentralPow`; and on a strictly positive normalised row that variance is `0` exactly when
the
statistic is constant on the rule's productions.

## Main definitions

* `Skeleton.productionCentralPow` — `productionCentralPow P R f k = 𝔼_p[(f − 𝔼_p f)^k]`, the
  central
  moments of a statistic under the row.

## Main results

### Averaging identities

* `Skeleton.pricedCov_eq_pricedAvg_sub_mul` — when the assignment average of `f` is `c`,
  `Cov_p(f, g)` is the plain average of `(f − c)·g`; only the mean identity is assumed, no
  normalisation of the row.
* `Skeleton.pricedAvg_sub` — the assignment average respects differences.

### The row variance

* `Skeleton.pricedCov_self_eq_productionCentralPow` — on a row summing to one, the
  self-covariance
  of a statistic is its second central moment.
* `Skeleton.pricedCov_self_eq_zero_iff_of_pos` — on a strictly positive row summing to one,
  the self-covariance of a statistic vanishes exactly when the statistic takes the same value at
  every production of the rule.

## Modeling decisions

* A statistic is a real function on the productions `G.Production R` of one rule; `pricedAvg P R`
  averages it with the row `P R` as given. The results take an arbitrary rule type and an
  arbitrary real statistic; the row is an input, not a pricing output built here.
* The central moments are defined for an arbitrary real row, with no normalisation hypothesis; the
  row-variance results assume the row sums to one and, for the vanishing case, that it is
  strictly positive.

## Scope

* Only the second central moment is related to the covariance; no higher moment is related to
  another quantity, and no fourth-order source, cumulant of a derivation size, affine system or
  single-type closed form is defined or solved here.
* Since the row is not assumed normalised, `productionCentralPow` is a central moment in the
  probabilistic sense only when `P R` is a probability row.
* The vanishing case needs a strictly positive row: on a row with a zero entry the statistic is
  unconstrained at that production.

## Tags

branching process, row variance, central moment, covariance, assignment average, skeleton
-/

@[expose] public section
section CentralMoments

open scoped BigOperators

open Matrix
open PricedGrammars.Skeleton (homProdCharge)

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Per-rule central moments -/

section Central

variable (P : ∀ R, G.Production R → ℝ) (R : V)

/-- The `k`-th central moment of a statistic under the assignment,
`𝔼_p[(f − 𝔼_p f)^k]`. -/
noncomputable def productionCentralPow (f : G.Production R → ℝ) (k : ℕ) : ℝ :=
  G.pricedAvg P R (fun p => (f p - G.pricedAvg P R f) ^ k)

/-- **A covariance against a statistic of known mean is a plain average.** When
`𝔼_p[f] = c`, `Cov_p(f, g) = 𝔼_p[(f − c)·g]`, for every `g`. No normalization
of the assignment is needed — only the mean identity. -/
lemma pricedCov_eq_pricedAvg_sub_mul (f g : G.Production R → ℝ) (c : ℝ)
    (hc : G.pricedAvg P R f = c) :
    G.pricedCov P R f g = G.pricedAvg P R (fun p => (f p - c) * g p) := by
  rw [pricedCov, hc]
  simp only [pricedAvg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The assignment average respects differences. -/
lemma pricedAvg_sub (g₁ g₂ : G.Production R → ℝ) :
    G.pricedAvg P R (fun p => g₁ p - g₂ p)
      = G.pricedAvg P R g₁ - G.pricedAvg P R g₂ := by
  simp only [pricedAvg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

end Central

end Skeleton

end PricedGrammars

end CentralMoments

section RowVarianceIdentities

open scoped BigOperators ENNReal
open Matrix
open PricedGrammars.Skeleton (homProdCharge)

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The self-covariance as a central moment -/

section Affine

variable (P : ∀ R, G.Production R → ℝ) (R : V)

/-- **The self-covariance is the second central moment** on a normalized row:
the raw-versus-central bridge. -/
lemma pricedCov_self_eq_productionCentralPow (hnorm : ∑ p : G.Production R, P R p = 1)
    (f : G.Production R → ℝ) :
    G.pricedCov P R f f = G.productionCentralPow P R f 2 := by
  rw [productionCentralPow, pricedCov]
  have h : (fun p => (f p - G.pricedAvg P R f) ^ 2)
      = fun p => f p * f p + ((-(2 * G.pricedAvg P R f)) * f p
          + G.pricedAvg P R f ^ 2) := funext fun p => by ring
  rw [h, G.pricedAvg_add P R, G.pricedAvg_add P R,
    G.pricedAvg_const_mul P R, G.pricedAvg_const P R hnorm]
  ring

end Affine

/-! ### The degenerate case of the row variance -/

/-- **The vanishing case of the row variance.** Under a strictly positive normalised row the
variance of a statistic of the productions is `0` exactly when the statistic takes the same value
at every production of the rule. -/
theorem pricedCov_self_eq_zero_iff_of_pos (Q : ∀ R : V, G.Production R → ℝ) (R : V) (f :
    G.Production R → ℝ)
    (hQ : ∀ p : G.Production R, 0 < Q R p) (hnorm : ∑ p : G.Production R, Q R p = 1) :
    G.pricedCov Q R f f = 0 ↔ ∀ p q : G.Production R, f p = f q := by
  have hcentral : G.pricedCov Q R f f
      = ∑ p : G.Production R, Q R p * (f p - G.pricedAvg Q R f) ^ 2 :=
    G.pricedCov_self_eq_productionCentralPow Q R hnorm f
  rw [hcentral,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (hQ p).le (sq_nonneg _)]
  constructor
  · intro h p q
    have hval : ∀ r : G.Production R, f r = G.pricedAvg Q R f := by
      intro r
      have hr := (mul_eq_zero.mp (h r (Finset.mem_univ r))).resolve_left (hQ r).ne'
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hr)
    rw [hval p, hval q]
  · intro h p _
    have hmu : G.pricedAvg Q R f = f p := by
      rw [pricedAvg, Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) =>
        congrArg (Q R q * ·) (h q p), ← Finset.sum_mul, hnorm, one_mul]
    rw [hmu, sub_self]
    ring

end Skeleton

end PricedGrammars

end RowVarianceIdentities
