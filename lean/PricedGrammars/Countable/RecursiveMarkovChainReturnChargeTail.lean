/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainReturnTail
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
import PricedGrammars.DerivationLaw.TotalCharge.TotalChargeTail

/-!
# The tail of the total charge of a returning run

A run of a recursive Markov chain from the vertex `v` that returns by the outlet `x` is a derivation
from the returnable pair `(v, x)`, and its total charge is the sum of a charge over the nodes of
that derivation. On finitely many vertices, where the critical height `k` of the pair is at least
one and the charge is nonnegative, `t ^ (2 ^ (-k))` times the probability of returning by `x` at a
total charge above `t` converges, to a positive limit at a charge positive at every production;
where `k` is zero that probability is exponentially small in `t`. These are the exponents of the
return time.

## Main definitions

* `RecursiveMarkovChain.returnChargeConstant` — the limit constant of the tail of the total charge.

## Main results

* `RecursiveMarkovChain.tendsto_rpow_mul_returnCharge_tail` — at a nonnegative charge and a pair of
  critical height `k ≥ 1`, the probability of returning by `x` at a total charge above `t`, times
  `t ^ (2 ^ (-k))`, converges.
* `RecursiveMarkovChain.returnChargeConstant_pos` — at a charge positive at every production, and
  at critical height at least one, the limit is positive.
* `RecursiveMarkovChain.exists_exp_returnCharge_tail` — at critical height zero the tail is at most
  exponential.

## Modeling decisions

* The charge is a function on the productions at the returnable pairs, so it may read the outlet. It
  is nonnegative in the limit, positive where the limit is positive, and any real function in the
  exponential bound.
* The event is read on the derivations of the pair: each counts with the probability of returning by
  `x` times its probability under the pair law, which is the product of the probabilities of its
  steps.
* The chain is not asked to return with probability one.

## Scope

Finitely many vertices. The critical height is that of the return time and does not read the charge.
The tail summed over all outlets is not stated.

## Tags

recursive Markov chain, total charge, tail, returnable pair
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {V : Type} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Fintype V]

open scoped Classical in
variable (𝔠) in
/-- The **constant of the tail of the total charge** at a returnable pair: the probability of
returning by the outlet times the charge constant of the pair, over `Γ(1 - 2 ^ (-k))` with `k` the
critical height of the pair. It is read where `k ≥ 1`; at `k = 0` the formula gives `0`, `Γ(0)`
being `0` here. -/
def returnChargeConstant (γ : 𝔠.finiteReturnPairSkeleton.ProdFun) {v x : V}
    (h : 𝔠.CanReturnBy v x) : ℝ :=
  (𝔠.returnProb v x).toReal *
    (𝔠.finiteReturnPairSkeleton.chargeConstant 𝔠.finitePairLaw isProperLaw_finitePairLaw γ
      ⟨(v, x), h⟩ / Real.Gamma (1 - ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹))

/-- **The tail of the total charge of the returning runs.** On finitely many vertices, at a
nonnegative charge, where the critical height `k` of the returnable pair `(v, x)` is at least one,
`t ^ (2 ^ (-k))` times the probability of returning by `x` at a total charge above `t` converges as
`t` tends to infinity. -/
theorem tendsto_rpow_mul_returnCharge_tail {γ : 𝔠.finiteReturnPairSkeleton.ProdFun}
    (hγ : ∀ r p, 0 ≤ γ r p) {v x : V} (h : 𝔠.CanReturnBy v x) (hk : 1 ≤ 𝔠.returnHeight v x) :
    Tendsto (fun t : ℝ => t ^ ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹ * ((𝔠.returnProb v x).toReal *
      ∑' τ : 𝔠.finiteReturnPairSkeleton.Derivation ⟨(v, x), h⟩,
        if t < τ.pathStat γ then τ.prob 𝔠.finitePairLaw else 0)) atTop
      (𝓝 (𝔠.returnChargeConstant γ h)) := by
  classical
  have hh : 𝔠.returnHeight v x =
    𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := dif_pos h
  have key := (Skeleton.tendsto_rpow_mul_tail_pathStat
    (isProperLaw_finitePairLaw (𝔠 := 𝔠)) hγ (hh ▸ hk)).const_mul (𝔠.returnProb v x).toReal
  rw [extinctionVector_finitePairLaw, one_mul, ← hh] at key
  exact key.congr fun t => by ring

/-- **The constant is positive** at a charge that is positive at every production,
where the critical height of the pair is at least one. -/
theorem returnChargeConstant_pos {γ : 𝔠.finiteReturnPairSkeleton.ProdFun}
    (hγ : ∀ r p, 0 < γ r p) {v x : V} (h : 𝔠.CanReturnBy v x) (hk : 1 ≤ 𝔠.returnHeight v x) :
    0 < 𝔠.returnChargeConstant γ h := by
  classical
  have hh : 𝔠.returnHeight v x =
    𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := dif_pos h
  refine mul_pos (ENNReal.toReal_pos (returnProb_ne_zero_iff.2 h) (returnProb_ne_top _ _))
    (div_pos (Skeleton.chargeConstant_pos_of_one_le_criticalHeight isProperLaw_finitePairLaw
      (fun r p => (hγ r p).le) (fun C hC _ => ?_) (hh ▸ hk)) (Real.Gamma_pos_of_pos ?_))
  · obtain ⟨r, hr, p, hp, -⟩ :=
      Skeleton.exists_lt_one_of_isFinishingCriticalClass isProperLaw_finitePairLaw hC
    exact ⟨r, hr, p, hp, hγ r p⟩
  · have : ((2 : ℝ) ^ 𝔠.returnHeight v x)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))
    linarith

/-- **At critical height zero the total charge has an exponential tail**: the bound `K e ^ (-ε t)`
with one pair of constants for all such pairs, at every real charge. -/
theorem exists_exp_returnCharge_tail (γ : 𝔠.finiteReturnPairSkeleton.ProdFun) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, ∀ (v x : V) (h : 𝔠.CanReturnBy v x), 𝔠.returnHeight v x = 0 →
      ∀ t : ℝ, (𝔠.returnProb v x).toReal *
        (∑' τ : 𝔠.finiteReturnPairSkeleton.Derivation ⟨(v, x), h⟩,
          if t < τ.pathStat γ then τ.prob 𝔠.finitePairLaw else 0) ≤ K * Real.exp (-(ε * t)) := by
  classical
  obtain ⟨ε, hε, K, hK⟩ := Skeleton.exists_exp_tail_pathStat
    (isProperLaw_finitePairLaw (𝔠 := 𝔠)) γ
  refine ⟨ε, hε, K, fun v x h hk t => ?_⟩
  have hh : 𝔠.returnHeight v x =
    𝔠.finiteReturnPairSkeleton.criticalHeight 𝔠.finitePairLaw ⟨(v, x), h⟩ := dif_pos h
  refine le_trans (mul_le_of_le_one_left (tsum_nonneg fun τ => ?_) ?_)
    (hK ⟨(v, x), h⟩ (hh ▸ hk) t)
  · split_ifs
    · exact Skeleton.Derivation.prob_nonneg isProperLaw_finitePairLaw.1 τ
    · exact le_rfl
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((returnProb_le_one v x).trans_eq ENNReal.ofReal_one.symm)

end RecursiveMarkovChain

end PricedGrammars

end
