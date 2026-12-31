/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Where the tree-law visitation of a row assignment lives

The tree-law visitation `Gr_Q(s, ·) = Σ_k (M_Qᵀ)^k·e_s` of rows `Q` from a start `s` (the
`Skeleton.treeLawVisitation`) counts, rule by rule, the expected number of nodes of a derivation
from `s`. This file determines its support: it is nonnegative, it is carried by every set of rules
that contains the start and is closed under the references of the productions `Q` charges with
positive probability, and at strictly positive proper subcritical rows it is positive exactly on
the rules reachable from `s`.

## Main results

* `Skeleton.treeLawVisitation_eq_zero_of_closed` — the tree-law visitation vanishes off every set
  that contains the start and is closed under the references of the productions of positive
  probability.
* `Skeleton.treeLawVisitation_eq_zero_of_not_mem_downClosure` — it vanishes off the rules
  reachable from the start.
* `Skeleton.treeLawVisitation_pos_iff_mem_downClosure` — at strictly positive proper
  subcritical rows it is positive exactly on the rules reachable from the start.
* `Skeleton.treeLawVisitation_eq_zero_of_not_mem_maskReach` — at rows that vanish off a family of
  productions on the rules the start reaches through its productions, it vanishes off those rules.
* `Skeleton.treeLawVisitation_pos_iff_of_isDrawnRows` — on a skeleton at drawn rows
  the tree-law visitation is positive exactly on the rules reachable from the start.
* `Skeleton.treeLawVisitation_eq_zero_of_not_mem_maskReach_of_maskLaw` — at proper rows that
  agree with the pricing of a mask on a kept set on the rules the start reaches through kept
  productions, the tree-law visitation vanishes off those rules.

## Modeling decisions

* **Closure along positive probability only.** A production of zero probability never occurs in a
  derivation drawn from the rows, so the closure hypothesis looks only at productions with
  `0 < Q(p|R)`; rows with zeros (the pricing of a mask) are covered by the same statement.
* **Reach through a family, not a masked grammar.** The vanishing statement off a family's reach
  reads the reach through the family's productions on the skeleton itself
  (`CountFlow.UsedReaches`), so a family that keeps nothing at a rule is covered and no masked
  grammar is formed; only the pricing of a mask asks a kept set.
* **The vanishing statements need no subcriticality.** They are read off the power series
  `Σ_k (M_Q^k)(s, R)` term by term; when that series does not converge the tree-law visitation takes
  its junk value `0`, which also vanishes.

## Scope

Support statements only. Nothing here gives the size of the tree-law visitation on the rules it
charges, and the positivity statement is made at strictly positive rows: at rows with zeros the
visited set is the closure along positive probability, which this file bounds from above but does
not characterize.

## Tags

tree-law visitation, Neumann series, support, reachability, mask
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The tree-law visitation vanishes off a closed set.** If a set of rules contains the start and
contains the references of every production of positive probability at each of its rules, the
tree-law visitation from the start vanishes at every rule outside it. Here the rows are nonnegative.
-/
theorem treeLawVisitation_eq_zero_of_closed {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R
    p)
    {s : V} {C : Set V} (hs : s ∈ C)
    (hC : ∀ T ∈ C, ∀ (q : G.Production T) (S : V), 0 < Q T q → G.mult T q S ≠ 0 → S ∈ C)
    {R : V} (hR : R ∉ C) : G.treeLawVisitation Q s R = 0 := by
  have key : ∀ k : ℕ, ∀ R ∉ C, (G.meanMatrix Q ^ k) s R = 0 := by
    intro k
    induction k with
    | zero =>
        intro R hR
        rw [pow_zero, Matrix.one_apply_ne fun h : s = R => hR (h ▸ hs)]
    | succ k ih =>
        intro R hR
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun T _ => ?_
        by_cases hT : T ∈ C
        · have hrow : G.meanMatrix Q T R = 0 := by
            rw [G.meanMatrix_apply]
            refine Finset.sum_eq_zero fun p _ => ?_
            rcases (hQ T p).lt_or_eq with h | h
            · have hm : G.mult T p R = 0 := by
                by_contra hm
                exact hR (hC T hT p R h hm)
              rw [hm, Nat.cast_zero, mul_zero]
            · rw [← h, zero_mul]
          rw [hrow, mul_zero]
        · rw [ih T hT, zero_mul]
  rw [treeLawVisitation_eq, Matrix.neumannSolve_transpose_single_apply]
  simp only [key _ R hR, tsum_zero]

/-- **The tree-law visitation vanishes off the rules reachable from the start.** Here the rows are
nonnegative. -/
theorem treeLawVisitation_eq_zero_of_not_mem_downClosure {Q : G.ProdFun}
    (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) {s R : V} (hR : R ∉ Condensation.downClosure G s) :
    G.treeLawVisitation Q s R = 0 :=
  treeLawVisitation_eq_zero_of_closed hQ (C := {T | G.Reach s T}) CountFlow.UsedReaches.refl
    (fun _ hT q _ _ hm => CountFlow.UsedReaches.step hT q trivial hm)
    fun h => hR ((Condensation.mem_downClosure G s R).2 ((G.reach_iff_eq_or_reach).1 h))

/-- **At strictly positive rows the tree-law visitation is positive exactly on the reach.** For
proper, strictly positive, subcritical rows, `Gr_Q(s, R) > 0` if and only if `R` is reachable from
`s` (the start counting). -/
theorem treeLawVisitation_pos_iff_mem_downClosure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) (s R : V) :
    0 < G.treeLawVisitation Q s R ↔ R ∈ Condensation.downClosure G s := by
  constructor
  · intro h
    by_contra hR
    rw [treeLawVisitation_eq_zero_of_not_mem_downClosure hQ.1 hR] at h
    exact lt_irrefl 0 h
  · intro h
    rw [treeLawVisitation_eq_expectedVisits G hQ hsub s R]
    exact DivergenceRigidity.expectedVisits_pos_of_reach hQ hpos hsub
      ((G.reach_iff_eq_or_reach).2 ((Condensation.mem_downClosure G s R).1 h))

/-- **The tree-law visitation of rows vanishing off a family vanishes off its reach.** If the rows
vanish off a family `A` of productions at every rule the start reaches through productions of `A`
(`CountFlow.UsedReaches`), the tree-law visitation from the start vanishes at every other rule. The
family may keep nothing at a rule: no masked grammar is formed. Here the rows are nonnegative. -/
theorem treeLawVisitation_eq_zero_of_not_mem_maskReach {P : G.ProdFun}
    (hP : ∀ R (p : G.Production R), 0 ≤ P R p) {A : ∀ R, Finset (G.Production R)} {s : V}
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ p : G.Production R, p ∉ A R → P R p = 0) {R : V}
    (hR : ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) :
    G.treeLawVisitation P s R = 0 := by
  refine treeLawVisitation_eq_zero_of_closed hP
    (C := {T | CountFlow.UsedReaches G (fun T q => q ∈ A T) s T})
    CountFlow.UsedReaches.refl (fun T hT q S hq hm => ?_) hR
  have hqA : q ∈ A T := by
    by_contra hn
    rw [hPA T hT q hn] at hq
    exact lt_irrefl 0 hq
  exact CountFlow.UsedReaches.step hT q hqA hm

open Filter Topology in
open scoped ENNReal in
/-- At drawn rows a rule is visited from the start exactly when it is reachable from it. -/
theorem treeLawVisitation_pos_iff_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {P : G.ProdFun}
    (hP : PricedGrammars.Skeleton.IsDrawnRows G P) (s R : V) : (0 : ℝ) <
    G.treeLawVisitation P s R ↔ R ∈ PricedGrammars.Condensation.downClosure G s :=
  treeLawVisitation_pos_iff_mem_downClosure (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isPositiveLaw_of_isDrawnRows hP) (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) s R

open Filter Topology in
open scoped ENNReal in
/-- At proper rows `P` equal, on the rules the start reaches through the productions of a kept
set `A` (`CountFlow.UsedReaches`), to the pricing output of the mask extended by zero, a rule the
start does not reach through those productions is not visited. -/
theorem treeLawVisitation_eq_zero_of_not_mem_maskReach_of_maskLaw {V : Type*} [Fintype V]
    [DecidableEq V] {G : PricedGrammars.Skeleton V} {s : V}
    {A : G.KeptSet} {γ : G.ProdFun}
    {m : (R : V) → (G.maskSub A).Production R → ℝ} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPA : ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ A T) s R →
      ∀ (p : G.Production R), P R p = G.maskLaw γ A m R p)
    {R : V} (hR : ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) :
    G.treeLawVisitation P s R = (0 : ℝ) :=
  treeLawVisitation_eq_zero_of_not_mem_maskReach hPp.1
    (fun T hT p hp => by rw [hPA T hT p]; exact G.maskExtend_of_notMem A _ hp) hR

end Skeleton

end PricedGrammars
