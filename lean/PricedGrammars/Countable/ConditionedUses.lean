/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.GenerationReadings

/-!
# The finished readings of a law that does not finish

A proper law `Q` from a rule `s` finishes with probability `q(s)`, its finishing probability at `s`.
Its derivation masses on the finished derivations are `q(s)` times those of its conditioned rows
`Q_fin(p|R) = Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)` (`CountableSkeleton.extinctionDualRows`), which
put mass one on the finished derivations from `s` when `q(s) > 0`. So every sum over the finished
derivations — the expected uses of a production, the expected visits, any statistic — is `q(s)`
times the same sum under the conditioned rows: a law that does not finish has the finished uses of
its conditioned law, scaled by its finishing probability.

## Main results

* `CountableSkeleton.tsum_derivMass_mul_eq_extinctionVector_mul` — for every proper law, every
  start and every function `r` of the finished derivations,
  `Σ_τ Q(τ)·r(τ) = q(s)·Σ_τ Q_fin(τ)·r(τ)`; no hypothesis.
* `CountableSkeleton.tsum_derivMass_extinctionDualRows_eq_one` — where `q(s) > 0`, the
  conditioned rows put mass one on the finished derivations from `s`.
* `CountableSkeleton.tsum_derivMass_mul_useCount_eq_extinctionVector_mul` — the finished uses:
  `Σ_τ Q(τ)·#_p(τ) = q(s)·Σ_τ Q_fin(τ)·#_p(τ)`, where `q(s) > 0` the second sum being an expectation
  under a law of mass one.

## Modeling decisions

* The conditioned rows `CountableSkeleton.extinctionDualRows` are read off the law's finishing
  probabilities; nothing is formed or installed. At a rule where `q` vanishes they read `0`, and no
  finished derivation through such a rule has mass under `Q`.
* Sums are in `[0, ∞]`; the identity needs no finiteness and no positivity of `q` at other rules.

## Scope

* The conditioned rows are a probability row only where `q` is positive; the identities here are
  read on the finished derivations from `s` and claim nothing about the tree law of the
  conditioned rows away from them.

## Tags

countable skeleton, finishing probability, conditioned law, expected uses, finished derivations
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A law's finished readings are its finishing probability times its conditioned law's**: for
every proper law `Q`, start `s` and function `r` of the finished derivations from `s`,
`Σ_τ Q(τ)·r(τ) = q(s)·Σ_τ Q_fin(τ)·r(τ)`. -/
theorem tsum_derivMass_mul_eq_extinctionVector_mul (Q : G.ProperLaw) {s : V}
    (r : G.Derivation s → ℝ≥0∞) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * r τ =
      G.extinctionVector Q.rows s *
        ∑' τ : G.Derivation s, G.derivMass (G.extinctionDualRows Q.rows) τ * r τ := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [derivMass_extinctionDualRows_eq_div, ← mul_assoc]
  congr 1
  have hle : G.derivMass Q.rows τ ≤ G.extinctionVector Q.rows s :=
    (ENNReal.le_tsum τ).trans_eq (tsum_derivMass Q.rows s)
  have htop : G.extinctionVector Q.rows s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q s)
  by_cases h0 : G.extinctionVector Q.rows s = 0
  · rw [h0, zero_mul]; exact le_antisymm (h0 ▸ hle) zero_le
  · rw [ENNReal.mul_div_cancel h0 htop]

/-- **The conditioned law finishes**: where the finishing probability `q(s)` is positive, the
conditioned rows put mass one on the finished derivations from `s`. -/
theorem tsum_derivMass_extinctionDualRows_eq_one (Q : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s ≠ 0) :
    ∑' τ : G.Derivation s, G.derivMass (G.extinctionDualRows Q.rows) τ = 1 := by
  have htop : G.extinctionVector Q.rows s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q s)
  simp_rw [derivMass_extinctionDualRows_eq_div, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_derivMass, ENNReal.mul_inv_cancel hs htop]

/-- **The finished uses of a law that does not finish**: for every proper law `Q`, start `s` and
production `p`, the expected number of uses of `p` over the finished derivations from `s` is
`q(s)` times the same under the conditioned rows; where `q(s) > 0` those rows put mass one on the
finished derivations from `s`, so the second factor is the expected uses of the conditioned law. -/
theorem tsum_derivMass_mul_useCount_eq_extinctionVector_mul (Q : G.ProperLaw) (s : V) {R : V}
    (p : G.Production R) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.useCount p =
        G.extinctionVector Q.rows s *
          ∑' τ : G.Derivation s, G.derivMass (G.extinctionDualRows Q.rows) τ * τ.useCount p ∧
      (G.extinctionVector Q.rows s ≠ 0 →
        ∑' τ : G.Derivation s, G.derivMass (G.extinctionDualRows Q.rows) τ = 1) :=
  ⟨tsum_derivMass_mul_eq_extinctionVector_mul Q _,
    tsum_derivMass_extinctionDualRows_eq_one Q⟩

end CountableSkeleton

end PricedGrammars
