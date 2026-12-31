/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.Charge.CutSkeletonChoice

/-!
# The point floor of a derivation law

A derivation applies one production at every node, so its likelihood, when not zero, is at least
`δ^{|τ|}` when `δ ≥ 0` is a lower bound of the entries of the rows that are not zero. At proper,
strictly positive, subcritical rows of a grammar, there is `c ≥ 0` such that every derivation `τ`
from a rule `s` has mass at least `e^{-c·|τ|}`, `|τ|` its node count.

## Main results

* `Skeleton.pow_nodeCount_le_prob` — `δ ≥ 0` at most every nonzero entry of `P`: `δ^{|τ|} ≤ P(τ)` at
  every derivation `τ` of nonzero likelihood.
* `Skeleton.exists_pow_nodeCount_le_prob` — `P ≥ 0`: one such `δ` with `0 < δ ≤ 1` exists.
* `Skeleton.exists_neg_log_measure_singleton_le_mul_nodeCount` — at proper, strictly positive,
  subcritical rows there is `c ≥ 0` with `ln(1/P(τ)) ≤ c·|τ|` for every derivation `τ` from `s`,
  `|τ|` its node count.

## Modeling decisions

* `P(τ)` is the derivation measure of the rows at the singleton `{τ}`; the proof takes
  `c = |ln p_min|`, `p_min` the least production probability.

## Scope

* The bounds on the likelihood allow zero entries and rows that do not sum to one; the bound on the
  measure assumes strictly positive rows. The constant of the floor is not claimed sharp.

## Tags

derivation law, point mass, node count
-/

@[expose] public section

namespace PricedGrammars.Skeleton

/-- **A floor of the nonzero entries bounds the likelihood of a derivation below**: if `0 ≤ δ` and
`δ ≤ P(p)` wherever `P(p) ≠ 0`, every derivation `τ` of nonzero likelihood has `δ^{|τ|} ≤ P(τ)`. -/
theorem pow_nodeCount_le_prob {V : Type*} [Fintype V] {G : Skeleton V} {P : G.ProdFun} {δ : ℝ}
    (hδ : 0 ≤ δ) (hle : ∀ R p, P R p ≠ 0 → δ ≤ P R p) {R : V} (τ : G.Derivation R)
    (hτ : τ.prob P ≠ 0) : δ ^ DerivationLaw.nodeCount τ ≤ τ.prob P := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.prob_node] at hτ ⊢
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hτ
    rw [DerivationLaw.nodeCount_node, pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
    exact mul_le_mul (hle R p h1) (Finset.prod_le_prod (fun _ _ => pow_nonneg hδ _) fun o _ =>
      ih o.1 o.2 (Finset.prod_ne_zero_iff.1 h2 o (Finset.mem_univ o)))
      (Finset.prod_nonneg fun _ _ => pow_nonneg hδ _) (hδ.trans (hle R p h1))

/-- **A derivation of nonzero likelihood is at least exponentially likely in its number of nodes**:
at `P ≥ 0` one constant `δ` with `0 < δ ≤ 1` serves every derivation from every rule. -/
theorem exists_pow_nodeCount_le_prob {V : Type*} [Fintype V] {G : Skeleton V} {P : G.ProdFun}
    (hP : ∀ R p, 0 ≤ P R p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {R : V} (τ : G.Derivation R), τ.prob P ≠ 0 →
      δ ^ DerivationLaw.nodeCount τ ≤ τ.prob P := by
  classical
  obtain ⟨δ, hδ, hδ1, hle⟩ := G.exists_pos_le_of_pos
    (f := fun R p => if P R p = 0 then 1 else P R p) fun R p => by
      split_ifs with h
      exacts [one_pos, (hP R p).lt_of_ne' h]
  refine ⟨δ, hδ, hδ1, fun τ hτ => pow_nodeCount_le_prob hδ.le (fun R p h => ?_) τ hτ⟩
  simpa only [if_neg h] using hle R p

open MeasureTheory in
open PricedGrammars.Condensation in
open scoped ENNReal in
/-- **The point floor.** At proper, strictly positive, subcritical rows of a grammar, there is
`c ≥ 0` with `ln(1/P(τ)) ≤ c·|τ|` for every derivation `τ` from `s`, `P(τ)` its mass under the
derivation law and `|τ|` its node count. -/
theorem exists_neg_log_measure_singleton_le_mul_nodeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (s : V) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) : ∃ c, (0 :
    ℝ) ≤ c ∧ ∀ (τ : G.Derivation s), -Real.log ((G.derivationMeasure P hPp s : Set (G.Derivation s)
    → ENNReal) {τ}).toReal ≤ c * (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ℝ) := by
  have : Nonempty ((R : V) × G.Production R) := by
    have hcard : 0 < Fintype.card (G.Production s) := Nat.pos_of_ne_zero (G.n_ne_zero s)
    obtain ⟨p⟩ := Fintype.card_pos_iff.1 hcard
    exact ⟨⟨s, p⟩⟩
  obtain ⟨x, hx⟩ := Finite.exists_min (fun e : (R : V) × G.Production R => P e.1 e.2)
  set pm : ℝ := P x.1 x.2 with hpm
  have hpm0 : 0 < pm := hPpos x.1 x.2
  refine ⟨|Real.log pm|, abs_nonneg _, fun τ => ?_⟩
  have hle := pow_nodeCount_le_prob hpm0.le (fun T q _ => hx ⟨T, q⟩) τ
    (RootConditioning.prob_pos hPpos τ).ne'
  rw [RootConditioning.derivationMeasure_singleton G hPp hPsub τ,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hPp.1 τ)]
  have h1 := Real.log_le_log (pow_pos hpm0 _) hle
  rw [Real.log_pow] at h1
  have h2 : -((DerivationLaw.nodeCount τ : ℝ) * Real.log pm) ≤
      |Real.log pm| * DerivationLaw.nodeCount τ := by
    rw [← mul_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Nat.cast_nonneg _)
  linarith

end PricedGrammars.Skeleton
