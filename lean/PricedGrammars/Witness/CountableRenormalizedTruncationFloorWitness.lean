/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleTruncationSurvivors
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Witness.CountablePassChainUniquenessWitness
import PricedGrammars.Witness.CountableRuleCutFloorWitness

/-!
# Witness: the rescaled cut at the survivors of the rule truncation without a charge floor

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩` at equal shares, with the charge one on `a` and
`c^{−n}` on the pass production of `R_n`, the rules are indexed by the naturals. At level `N` the
survivors of the rule truncation at a rule of index at most `N` are the productions that reference
no rule of index above `N`; the kept shares are divided by their share scale. For every
indexing with finite levels the least fixed points of these rescaled cuts tend, at every rule and
every `c > 0`, to the greatest fixed point of the charged operator. At `c > 2` that is above the
least fixed point at `R_0`; at `c ≤ 2` the two are one. With every rule at index `0` nothing is cut
and the value is the least fixed point at every level.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_chargedLfp_rescaled_survivors_gfp` —
  for every indexing with finite levels and every `c > 0`, the limit is the greatest fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_tendsto_chargedLfp_rescaled_survivors` — at
  `c > 2`, for every indexing with finite levels, the limit at `R_0` is not the least fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.tendsto_chargedLfp_rescaled_survivors_of_le_two` —
  at `0 < c ≤ 2`, for every indexing with finite levels, the limit is the least fixed point.
* `CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_rescaled_survivors_zero_index` — with
  every rule at index `0`, the value is the least fixed point at every level and every `c`.

## Modeling decisions

* The chain is `passChain 1` at the charge `passCharge c` and the share profile `halfShares`; an
  indexing is any map `e : ℕ → ℕ` on the rules, and its levels are finite when `{n | e n ≤ N}` is
  finite at every `N`. The survivors are `CountableSkeleton.truncationSurvivors`.
* **Reading backward.** At level `N` let `M` be the least `n` whose successor `R_{n+1}` has index
  above `N`. Where `R_0` has index at most `N`, the rows of `R_n`, `n < M`, are whole and `R_M`
  keeps `a` alone, at share one, so its value is `1`; the values at `R_n`, `n ≤ M`, are backward
  compositions of the real pricing step from `1`.

## Scope

This module is a witness: one hand-built chain grammar with infinitely many rules and one reference
in the pass production. It is not a result about every admissible grammar. An indexing that has
infinite levels and is not constantly `0` is not treated here.

## Tags

witness, countable skeleton, chain grammar, rule truncation, survivors, charge floor, greatest fixed
point
-/

@[expose] public section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0} {e : ℕ → ℕ}

/-- The terminal production of `R_n` on the pass/stop chain survives at level `N` exactly when `R_n`
has index at most `N`. -/
theorem false_mem_truncationSurvivors_iff {N n : ℕ} :
    (false : (passChain 1).Production n) ∈ (passChain 1).truncationSurvivors e N n ↔ e n ≤ N := by
  simp [truncationSurvivors]

/-- The pass production of `R_n` on the pass/stop chain survives at level `N` exactly when `R_n` and
`R_{n+1}` have index at most `N`. -/
theorem true_mem_truncationSurvivors_iff {N n : ℕ} :
    (true : (passChain 1).Production n) ∈ (passChain 1).truncationSurvivors e N n ↔
      e n ≤ N ∧ e (n + 1) ≤ N := by
  simp [truncationSurvivors, Finsupp.single_apply_ne_zero]

/-- Where `R_n` and `R_{n+1}` have index at most `N`, the rescaled shares of `R_n` at the survivors
are the equal shares. Here the chain is the pass/stop chain, and the shares before the cut are
equal. -/
theorem rescaled_survivors_eq_halfShares {N n : ℕ} (h : e n ≤ N) (h' : e (n + 1) ≤ N) :
    (fun p => (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) n p /
        (passChain 1).shareScale
          ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) n) =
      halfShares n := by
  have hk : (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) n =
      halfShares n := by
    funext b
    rw [keptShares_apply]
    refine Set.indicator_of_mem ?_ _
    cases b
    · exact false_mem_truncationSurvivors_iff.2 h
    · exact true_mem_truncationSurvivors_iff.2 ⟨h, h'⟩
  have hs : (passChain 1).shareScale
      ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) n = 1 := by
    rw [shareScale, hk]
    exact isShareProfile_halfShares.2 n
  funext b
  rw [hs, div_one, hk]

/-- Where `R_n` has index at most `N` and `R_{n+1}` above `N`, the charged operator at the rescaled
shares of the survivors is `1` at `R_n`, at every vector. Here the chain is the pass/stop chain with
the charge one on `a` and `c^{−n}` on the pass production of `R_n`, and the shares before the cut
are equal. -/
theorem chargedPhiAtShares_rescaled_survivors_eq_one {N n : ℕ} (h : e n ≤ N) (h' : N < e (n + 1))
    (x : ℕ → ℝ≥0∞) :
    (passChain 1).chargedPhiAtShares (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R) x n =
      1 := by
  have hf : (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) n false =
      2⁻¹ := by
    rw [keptShares_apply, Set.indicator_of_mem (false_mem_truncationSurvivors_iff.2 h)]
    rfl
  have ht : (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) n true =
      0 := by
    rw [keptShares_apply]
    exact Set.indicator_of_notMem
      (fun hm => absurd (true_mem_truncationSurvivors_iff.1 hm).2 (not_le.2 h')) _
  have hs : (passChain 1).shareScale
      ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) n = 2⁻¹ := by
    change ∑' b : Bool, _ = _
    rw [tsum_bool, hf, ht, add_zero]
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, tsum_bool, hf, ht, hs]
  simp only [passCharge]
  simp [ENNReal.div_self (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.mpr two_ne_zero)]

/-- **The rescaled cut at the survivors read backward**: where `R_0, …, R_M` have index at most `N`
and `R_{M+1}` above `N`, the least fixed point at `R_n`, `n ≤ M`, is `M − n` real pricing steps
backward from `1`. Here the chain is the pass/stop chain with the charge one on `a` and `c^{−n}` on
the pass production of `R_n`, the shares before the cut are equal, and `c > 0`. -/
theorem chargedLfp_rescaled_survivors_eq (hc : c ≠ 0) {N M : ℕ} (hM : ∀ k ≤ M, e k ≤ N)
    (hM' : N < e (M + 1)) {n : ℕ} (hn : n ≤ M) :
    (passChain 1).chargedLfp (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R) n =
      ENNReal.ofReal (realBack c 1 n (M - n) 1) := by
  set m : ℕ → Bool → ℝ≥0∞ := fun R p =>
    (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
      (passChain 1).shareScale
        ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R with hm
  have hz : (passChain 1).chargedPhiAtShares (passCharge c) m
      ((passChain 1).chargedLfp (passCharge c) m) = (passChain 1).chargedLfp (passCharge c) m :=
    OrderHom.map_lfp _
  refine eq_ofReal_realBack hc hz (N := M) (fun k hk => ?_) zero_le_one ?_ (M - n) n (by omega)
  · exact rescaled_survivors_eq_halfShares (hM k hk.le) (hM (k + 1) hk)
  · rw [← hz, hm, chargedPhiAtShares_rescaled_survivors_eq_one (hM M le_rfl) hM']
    simp

/-- **The rescaled cut at the survivors tends to the greatest fixed point**: on the pass/stop chain
at every `c > 0`, for every indexing of the rules with finite levels, the least fixed points at the
survivors' rescaled shares tend, at every rule, to the greatest fixed point of the charged operator.
Here the charge is one on `a` and `c^{−n}` on the pass production of `R_n`, and the shares before
the cut are equal. -/
theorem tendsto_chargedLfp_rescaled_survivors_gfp (hc : c ≠ 0)
    (he : ∀ N, {n | e n ≤ N}.Finite) (n : ℕ) :
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R) n)
      atTop (𝓝 (((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp n)) := by
  classical
  have hex : ∀ N, ∃ k, N < e (k + 1) := fun N => by
    by_contra hcon
    push Not at hcon
    exact Set.infinite_univ (((he N).preimage (Nat.succ_injective.injOn)).subset
      fun k _ => hcon k)
  let M : ℕ → ℕ := fun N => Nat.find (hex N)
  have hM' : ∀ N, N < e (M N + 1) := fun N => Nat.find_spec (hex N)
  have hM : ∀ N, e 0 ≤ N → ∀ k ≤ M N, e k ≤ N := fun N h0 k hk => by
    cases k with
    | zero => exact h0
    | succ k => exact not_lt.1 (Nat.find_min (hex N) hk)
  have hMt : Tendsto M atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop ((Finset.range (K + 1)).sup e)] with N hN
    refine (Nat.le_find_iff (hex N) K).2 fun k hk => not_lt.2 ?_
    exact (Finset.le_sup (f := e) (Finset.mem_range.2 (Nat.succ_lt_succ hk))).trans hN
  have h := ENNReal.tendsto_ofReal ((tendsto_realBack_toReal_gfp hc n).2.comp
    ((tendsto_sub_atTop_nat n).comp hMt))
  rw [ENNReal.ofReal_toReal ((isSolvedCharge_greatest hc).ne_top n)] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (e 0), hMt.eventually_ge_atTop n] with N h0 hn
  exact (chargedLfp_rescaled_survivors_eq hc (hM N h0) (hM' N) hn).symm

/-- **The rescaled cut at the survivors misses the least fixed point without a charge floor**: at
`c > 2`, for every indexing of the rules with finite levels, the least fixed points at the
survivors' rescaled shares do not tend to the least fixed point at `R_0`. Here the chain is the
pass/stop chain with the charge one on `a` and `c^{−n}` on the pass production of `R_n`, and the
shares before the cut are equal. -/
theorem not_tendsto_chargedLfp_rescaled_survivors (hc : 2 < c)
    (he : ∀ N, {n | e n ≤ N}.Finite) :
    ¬ Tendsto (fun N => (passChain 1).chargedLfp (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R) 0)
      atTop (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares 0)) := fun h =>
  (tendsto_gfp_ne_chargedLfp_frontKept hc).2.2.2.2.2.2.1.ne (tendsto_nhds_unique h
    (tendsto_chargedLfp_rescaled_survivors_gfp (by positivity) he 0))

/-- **At `0 < c ≤ 2` the rescaled cut at the survivors converges to the least fixed point**, at
every rule and for every indexing of the rules with finite levels: the least and the greatest fixed
point are one there. Here the chain is the pass/stop chain with the charge one on `a` and `c^{−n}`
on the pass production of `R_n`, and the shares before the cut are equal. -/
theorem tendsto_chargedLfp_rescaled_survivors_of_le_two (hc : c ≠ 0) (hc2 : c ≤ 2)
    (he : ∀ N, {n | e n ≤ N}.Finite) (n : ℕ) :
    Tendsto (fun N => (passChain 1).chargedLfp (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N) R p /
          (passChain 1).shareScale
            ((passChain 1).keptShares halfShares ((passChain 1).truncationSurvivors e N)) R) n)
      atTop (𝓝 ((passChain 1).chargedLfp (passCharge c) halfShares n)) := by
  rw [(chargedLfp_eq_gfp_iff (bs := 1) hc one_ne_zero).2 (by simpa using hc2)]
  exact tendsto_chargedLfp_rescaled_survivors_gfp hc he n

/-- **With every rule at index `0` nothing is cut**: the least fixed point at the survivors'
rescaled shares is the least fixed point at the equal shares, at every level and every `c`. Here the
chain is the pass/stop chain with the charge one on `a` and `c^{−n}` on the pass production of
`R_n`. -/
theorem chargedLfp_rescaled_survivors_zero_index (c : ℝ≥0) (N : ℕ) :
    (passChain 1).chargedLfp (passCharge c) (fun R p =>
        (passChain 1).keptShares halfShares
            ((passChain 1).truncationSurvivors (fun _ => 0) N) R p /
          (passChain 1).shareScale ((passChain 1).keptShares halfShares
            ((passChain 1).truncationSurvivors (fun _ => 0) N)) R) =
      (passChain 1).chargedLfp (passCharge c) halfShares :=
  congrArg _ (funext fun _ => rescaled_survivors_eq_halfShares (Nat.zero_le N) (Nat.zero_le N))

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
