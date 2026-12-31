/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.StructureChange.LiftBaseLawWitness

/-!
# Powered sums on the one-rule grammar `S → ⟨S⟩ | a`, in closed form

On the one-rule grammar `S → ⟨S⟩ | a` (`RigidSelfLoopWitness.skeleton`: the production `true` stays,
the production `false` exits) the derivations are the chains `aⁿ b` (`BlockLift.chainDeriv`),
and a row assignment `ω` gives the chain of `n` stays the product `ω(stay)ⁿ·ω(exit)`. Every sum
over derivations of a multiplicative weight is therefore a geometric series. This module records
the three closed forms: the weighted series of nonnegative weights, the powered sum of a row
assignment, and the two-law powered sum of two strictly positive row assignments.

The closed forms are read by the one-rule witness of
`PricedGrammars.DerivationLaw.Collision.PoweredEscort` (the escort is not the powered row
renormalised) and by `PricedGrammars.Witness.GeometricMixtureSelfLoopWitness` (the rows of the
geometric mixture are not the row-wise geometric mean).

## Main results

* `RigidSelfLoopWitness.tsum_ofReal_prob_eq_geometric` — for nonnegative weights `ω` with
  `ω(stay) < 1`, `Σ_τ ω(τ) = ω(exit)/(1 − ω(stay))`.
* `RigidSelfLoopWitness.poweredSum_eq_geometric` — for nonnegative rows `Q` with `Q(stay) < 1` and
  an order `β > 0`, `Y_β = Q(exit)^β/(1 − Q(stay)^β)`.
* `RigidSelfLoopWitness.twoLawPoweredSum_eq_geometric` — for strictly positive rows `P`, `Q` and an
  order `α` with `P(stay)^α·Q(stay)^{1−α} < 1`,
  `Z^{(α)} = P(exit)^α·Q(exit)^{1−α}/(1 − P(stay)^α·Q(stay)^{1−α})`.

## Modeling decisions

* **The skeleton is `RigidSelfLoopWitness.skeleton`**, a witness grammar with one rule; the
  enumeration of its derivations is the bijection `BlockLift.chainDeriv_bijective`, on a
  skeleton with the same fields.
* **Sums live in `[0, ∞]`** and are stated as `ENNReal.ofReal` of the real closed form; the
  hypotheses make the ratio of the closed form a finite nonnegative real.
* **The rows are any row assignments** with the stated signs: they need not be proper, so the
  weighted-series statement covers powered and mixed rows alike.

## Scope

These are closed forms on one witness skeleton only. The hypotheses `ω(stay) < 1`, `β > 0` and the
two-law bound are those under which the series are summed here; nothing is stated outside them.
Strict positivity of both rows in the two-law form is used to read every derivation's two
likelihoods as positive reals.

## Tags

one-rule grammar, geometric series, powered sum, two-law powered sum, witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace RigidSelfLoopWitness

open Skeleton

/-- **The weighted series of the one-rule grammar is geometric**: for nonnegative weights with
`ω(stay) < 1`, the chains `aⁿ b` carry `ω(stay)ⁿ·ω(exit)` and sum to `ω(exit)/(1 − ω(stay))`. -/
theorem tsum_ofReal_prob_eq_geometric (ω : skeleton.ProdFun) (h0 : ∀ p : Bool, 0 ≤ ω () p)
    (h1 : ω () true < 1) :
    ∑' τ : skeleton.Derivation (), ENNReal.ofReal (τ.prob ω)
      = ENNReal.ofReal (ω () false / (1 - ω () true)) := by
  change ∑' τ : BlockLift.stayWitness.Derivation (), ENNReal.ofReal (τ.prob ω) = _
  rw [← Equiv.tsum_eq (Equiv.ofBijective BlockLift.chainDeriv BlockLift.chainDeriv_bijective)]
  have hs : 0 < 1 - ω () true := sub_pos.2 h1
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((Equiv.ofBijective BlockLift.chainDeriv
      BlockLift.chainDeriv_bijective n).prob ω)
      = ENNReal.ofReal (ω () false) * ENNReal.ofReal (ω () true) ^ n := fun n => by
    have h := BlockLift.prob_chainDeriv ω n
    simp only [Equiv.ofBijective_apply]
    refine (congrArg ENNReal.ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (pow_nonneg (h0 true) n), ENNReal.ofReal_pow (h0 true), mul_comm]
  simp only [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_sub _ (h0 true), ENNReal.ofReal_one, div_eq_mul_inv]

/-- **The powered sum of the one-rule grammar**: for nonnegative rows with `Q(stay) < 1` and an
order `β > 0`, `Y_β = Q(exit)^β/(1 − Q(stay)^β)`. -/
theorem poweredSum_eq_geometric (Q : skeleton.ProdFun) (h0 : ∀ p : Bool, 0 ≤ Q () p)
    (h1 : Q () true < 1) {β : ℝ} (hβ : 0 < β) :
    skeleton.poweredSum Q β () = ENNReal.ofReal (Q () false ^ β / (1 - Q () true ^ β)) := by
  rw [← BranchingGap.sizeTransform_rpow_one (Q := Q) (fun _ p => h0 p) hβ.le,
    BranchingGap.sizeTransform_one]
  exact tsum_ofReal_prob_eq_geometric (fun R p => Q R p ^ β)
    (fun p => Real.rpow_nonneg (h0 p) β) (Real.rpow_lt_one (h0 true) h1 hβ)

/-- **The two-law powered sum of the one-rule grammar**: for strictly positive rows `P`, `Q` and an
order `α` with `P(stay)^α·Q(stay)^{1−α} < 1`,
`Z^{(α)} = P(exit)^α·Q(exit)^{1−α}/(1 − P(stay)^α·Q(stay)^{1−α})`. -/
theorem twoLawPoweredSum_eq_geometric (P Q : skeleton.ProdFun) (hP : ∀ p : Bool, 0 < P () p)
    (hQ : ∀ p : Bool, 0 < Q () p) (α : ℝ)
    (h1 : P () true ^ α * Q () true ^ (1 - α) < 1) :
    skeleton.twoLawPoweredSum P Q α ()
      = ENNReal.ofReal (P () false ^ α * Q () false ^ (1 - α)
          / (1 - P () true ^ α * Q () true ^ (1 - α))) := by
  have hP' : ∀ R (p : skeleton.Production R), 0 < P R p := fun _ p => hP p
  have hQ' : ∀ R (p : skeleton.Production R), 0 < Q R p := fun _ p => hQ p
  rw [twoLawPoweredSum_eq]
  have hterm : ∀ τ : skeleton.Derivation (),
      (if 0 < τ.prob P then ENNReal.ofReal (τ.prob P) ^ α * ENNReal.ofReal (τ.prob Q) ^ (1 - α)
        else 0)
        = ENNReal.ofReal (τ.prob (fun R p => P R p ^ α * Q R p ^ (1 - α))) := fun τ => by
    rw [if_pos (RootConditioning.prob_pos hP' τ), Derivation.prob_mul,
      Derivation.prob_rpow (fun R p => (hP' R p).le), Derivation.prob_rpow
        (fun R p => (hQ' R p).le), ENNReal.ofReal_mul (Real.rpow_nonneg
        (RootConditioning.prob_pos hP' τ).le α),
      ENNReal.ofReal_rpow_of_pos (RootConditioning.prob_pos hP' τ),
      ENNReal.ofReal_rpow_of_pos (RootConditioning.prob_pos hQ' τ)]
  rw [tsum_congr hterm]
  exact tsum_ofReal_prob_eq_geometric (fun R p => P R p ^ α * Q R p ^ (1 - α))
    (fun p => mul_nonneg (Real.rpow_nonneg (hP p).le α) (Real.rpow_nonneg (hQ p).le _)) h1

end RigidSelfLoopWitness

end PricedGrammars
