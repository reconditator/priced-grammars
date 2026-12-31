/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.PerTreeRatioWitness
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Pseudo-shares are safe share vectors

The pseudo-shares `m̂^α|_R = (k_R·m̂|_R + α_R·m⁰|_R)/(k_R + α_R)` mix, rule by rule, the share row
of an estimate `m̂` with the share row of a base `m⁰`, with the per-rule weight `α_R/(k_R + α_R)` on
the base. With nonnegative counts `k`, positive masses `α`, a closed share vector `m̂` and a share
vector `m⁰`, the mixture is a strictly positive share vector. For the pseudo-share estimate of a
corpus (counts = the corpus rule counts) at an admissible grammar, on either arm, it therefore
prices safely, and at every rule the corpus never visits it equals the base shares. By contrast, on
the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε` the critical row `(1/2, 1/2)` is the drawn rows of no share
vector at any positive charge, on either arm.

## Main results

* `Skeleton.Corpus.pseudoEstimate_safe` — at an admissible grammar, on either arm, for every
  corpus, positive masses, a share vector `m⁰` and a closed share vector `m̂`: the pseudo-share
  estimate is strictly positive, a share vector, its from-zero solves on the priced
  skeleton are a fixed point, its drawn rows are proper, strictly positive and subcritical, and it
  equals `m⁰` at every unvisited rule.
* `Skeleton.Corpus.abs_pseudoEstimate_sub_base_le` — for every corpus, positive masses `α`, a share
  vector `m⁰` and a closed share vector `m̂`: at every production of a rule `R` the estimate differs
  from `m⁰` by at most `n_R·cnt(R)/(cnt(R) + α_R)`, with `n_R` the number of productions of `R` and
  `cnt(R)` its rule count.
* `BranchingDivergence.drawnChart_ne_half` — on `BranchingDivergence.treeSkeleton`, at every
  positive charge and share vector, on either arm, the drawn rows are not the constant row `1/2`.

## Modeling decisions

* **Shares, not rows.** The pseudo-shares mix two share ROWS with count-dependent weights; the
  drawn rows are only the output of the pricing at the mixed shares.
* **The mixture is a share vector** by `Skeleton.isShareVector_pseudoShares` (in
  `ShareEstimators`): for `0 ≤ k`, `0 < α`, `m̂` a closed share vector and `m⁰` a share vector.
* **Either estimate.** The estimate `m̂` is any closed share vector, which covers every estimate
  defined as a closed share vector.
* **The arm is a Boolean** `cut`, selecting the priced skeleton `cutIf cut`.

## Scope

* No size, consistency or limit statement for the pseudo-share estimate is made here.
* The contrast statement is for the one concrete skeleton `BranchingDivergence.treeSkeleton` only;
  it is a witness, and it says nothing about rows formed from counts beyond that the row
  `(1/2, 1/2)` is not a pricing output there (`BranchingDivergence.drawnChart_ne_half`).

## Tags

witness
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

namespace Corpus

variable [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The pseudo-share estimate is safe.** At an admissible grammar, on either arm, for every
corpus, positive masses, a share vector `m⁰` and a closed share vector `m̂`, the pseudo-share
estimate is strictly positive and a share vector, prices safely on the priced skeleton, and equals
`m⁰` at every rule the corpus does not visit. -/
theorem pseudoEstimate_safe (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (c : G.Corpus s) (α : V → ℝ)
    (hα : ∀ R, 0 < α R) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (mhat : G.ProdFun)
    (hmhat : G.IsClosedShare mhat) :
    (∀ R (p : G.Production R), 0 < c.pseudoEstimate α mhat m0 R p) ∧
    G.IsShareVector (c.pseudoEstimate α mhat m0) ∧
    ((G.cutIf cut).IsNonnegFixedPoint γ (c.pseudoEstimate α mhat m0)
        ((G.cutIf cut).chargedLfp γ (c.pseudoEstimate α mhat m0)) ∧
      G.IsProperLaw (G.drawnChart cut γ (c.pseudoEstimate α mhat m0)) ∧
      G.IsPositiveLaw (G.drawnChart cut γ (c.pseudoEstimate α mhat m0)) ∧
      G.IsSubcriticalLaw (G.drawnChart cut γ (c.pseudoEstimate α mhat m0))) ∧
    (∀ R, ¬ c.IsVisited R → ∀ p : G.Production R, c.pseudoEstimate α mhat m0 R p = m0 R p) := by
  have h : G.IsShareVector (c.pseudoEstimate α mhat m0) :=
    G.isShareVector_pseudoShares c.ruleCount_nonneg hα hmhat hm0
  refine ⟨h.1, h,
      ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp
          hadm.charge_pos h.1
    (G.cutIf_productive cut hadm.productive), drawnChart_safe hadm cut h⟩,
    fun R hR p => ?_⟩
  exact G.pseudoShares_of_count_eq_zero mhat m0
    (le_antisymm (not_lt.1 hR) (c.ruleCount_nonneg R)) (hα R).ne' p

/-- **At a rule with little data the pseudo-share estimate is near the base.** For every corpus,
positive masses `α`, a share vector `m⁰` and a closed share vector `m̂`, at every production of a
rule `R` the estimate differs from `m⁰` by at most `n_R · cnt(R)/(cnt(R) + α_R)`, with `n_R` the
number of productions of `R` and `cnt(R)` its rule count in the corpus. -/
theorem abs_pseudoEstimate_sub_base_le (c : G.Corpus s) {α : V → ℝ} (hα : ∀ R, 0 < α R)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {mhat : G.ProdFun} (hmhat : G.IsClosedShare mhat)
    (R : V) (p : G.Production R) :
    |c.pseudoEstimate α mhat m0 R p - m0 R p| ≤
      G.n R * (c.ruleCount R / (c.ruleCount R + α R)) := by
  have hk := c.ruleCount_nonneg R
  have hpos : 0 < c.ruleCount R + α R := by linarith [hα R]
  have hle : ∀ m : G.ProdFun, G.IsClosedShare m → m R p ≤ G.n R := fun m hm =>
    (Finset.single_le_sum (f := fun q => m R q) (fun q _ => hm.1 R q) (Finset.mem_univ p)).trans
      (hm.2 R).le
  have h1 := hle _ hmhat
  have h2 := hle _ hm0.isClosedShare
  have h3 := hmhat.1 R p
  have h4 := (hm0.1 R p).le
  rw [pseudoEstimate_eq, pseudoShares_apply,
    show (c.ruleCount R * mhat R p + α R * m0 R p) / (c.ruleCount R + α R) - m0 R p =
      (mhat R p - m0 R p) * (c.ruleCount R / (c.ruleCount R + α R)) by field_simp; ring,
    abs_mul, abs_of_nonneg (div_nonneg hk hpos.le)]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (div_nonneg hk hpos.le)

end Corpus

end Skeleton

namespace BranchingDivergence

open Skeleton

/-- **The critical row is no pricing output.** On the one-rule skeleton `A → ⟨A⟩⟨A⟩ | ε`, at every
positive charge and share vector, on either arm, the drawn rows are not the row `(1/2, 1/2)`:
its mean matrix is `(1)`, while drawn rows are subcritical. -/
theorem drawnChart_ne_half (cut : Bool) (γ m : treeSkeleton.ProdFun)
    (hγ : treeSkeleton.IsPositiveCharge γ) (hm : treeSkeleton.IsShareVector m) :
    treeSkeleton.drawnChart cut γ m ≠ fun _ _ => 1 / 2 := by
  intro h
  have hadm : treeSkeleton.IsAdmissibleGrammar () γ :=
    ⟨PooledWitness.isAdmissibleGrammar_unitCharge.preconditioned,
      treeSkeleton_productive, hγ.isActiveCharge ()⟩
  have hsub := (drawnChart_safe hadm cut hm).2.2
  rw [h] at hsub
  have hA : treeSkeleton.meanMatrix (fun _ _ => (1 / 2 : ℝ)) () () = 1 := by
    change ∑ p : Bool, (1 / 2 : ℝ) * ((if p then 2 else 0 : ℕ) : ℝ) = 1
    norm_num
  have hr := Matrix.spectralRadius_unit
    (A := treeSkeleton.meanMatrix (fun _ _ => (1 / 2 : ℝ))) (by rw [hA]; exact zero_le_one)
  unfold IsSubcriticalLaw at hsub
  rw [hr, hA, ENNReal.ofReal_one] at hsub
  exact lt_irrefl _ hsub

end BranchingDivergence

end PricedGrammars
