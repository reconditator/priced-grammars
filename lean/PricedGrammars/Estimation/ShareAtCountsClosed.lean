/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning

/-!
# The share map at counts is a closed share vector

The share map at counts reads a nonnegative count vector `N` into shares at a trial state `x`: at a
rule with positive mass, `n_R·N(p)·γ_x(p)/Σ_q N(q)·γ_x(q)`; elsewhere the base shares `m⁰`, here a
share vector. At a positive charge and a nonnegative state every production charge `γ_x(p)` is
positive, so this is a closed share vector: nonnegative, summing to the production count at every
rule, with support exactly the productions of positive count at a rule of positive mass and every
production elsewhere. For a corpus this covers both estimators, on either arm: the pooled estimate
and the plug-in estimate are closed share vectors whose support is the data support, and each is
strictly positive once every production of every visited rule is observed.

## Main results

* `Skeleton.shareAtCounts_isClosedShare` — at a positive charge, a nonnegative state, nonnegative
  counts and closed base shares, the share map at counts is a closed share vector.
* `Skeleton.shareAtCounts_pos_iff` — its support, under the same hypotheses with the base shares a
  share vector: positive exactly where the count is positive at a rule of positive mass, and
  everywhere at other rules.
* `Skeleton.Corpus.count_nonneg`, `Corpus.ruleCount_nonneg`, `Corpus.pooledCharge_nonneg`,
  `Corpus.piecePooledCharge_nonneg` — the corpus statistics are nonnegative.
* `Skeleton.Corpus.pooled_isClosedShare_supportMask`,
  `Skeleton.Corpus.plugIn_isClosedShare_supportMask` — on either arm, at a positive charge and base
  shares a share vector, the estimate is a closed share vector with support the data support.
* `Skeleton.Corpus.pooled_pos_of_observed`, `Skeleton.Corpus.plugIn_pos_of_observed` — under the
  same hypotheses, the estimate is interior once every production of every visited rule is observed.
* `Skeleton.countSystemShares_eq_ite_splice` — the count-system shares of a nonnegative
  count vector whose counted productions reference only rules of positive mass do not read the
  counts of the other rules (there they are the base shares).

## Modeling decisions

* **The skeleton is a parameter.** The closedness facts are proved for an arbitrary skeleton, so
  they apply verbatim to the cut skeleton, which has the productions of `G`.
* **The arm is a Boolean.** On the cut arm the estimates are read on the cut skeleton; the
  statements select the arm with `cond`, exactly as the estimates are selected elsewhere.

## Scope

* The state is only required to be nonnegative; the pooled subtree charge
  (`Skeleton.Corpus.pooledCharge_nonneg`) and, at nonnegative counts and a nonnegative charge, the
  Neumann solve of the count system (`Skeleton.countSystemSolution_nonneg`) are both nonnegative,
  their junk values included, so no convergence or anchoring hypothesis is needed.
* Nothing here concerns the pricing of the estimate; that is the count test
  (`Skeleton.Corpus.countTest`).
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- At a rule of positive mass, the counted production charge `Σ_q N(q)·γ_x(q)` is positive. Here
`γ` is a positive charge, and the counts `N` and the state `x` are nonnegative. -/
theorem sum_mul_prodChargeFun_pos (H : Skeleton V) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) {x : V → ℝ} (hx : 0 ≤ x) {N : H.ProdFun}
    (hN : ∀ R (p : H.Production R), 0 ≤ N R p) {R : V} (hR : 0 < H.ruleMass N R) :
    0 < ∑ q : H.Production R, N R q * H.prodChargeFun γ x R q := by
  rw [ruleMass_apply] at hR
  obtain ⟨q, hq⟩ : ∃ q, 0 < N R q := by
    by_contra h
    push Not at h
    exact (not_lt.mpr (Finset.sum_nonpos fun q _ => h q)) hR
  exact lt_of_lt_of_le (mul_pos hq (H.prodChargeFun_pos_of_nonneg hγ hx R q))
    (Finset.single_le_sum (f := fun q => N R q * H.prodChargeFun γ x R q)
      (fun q _ => mul_nonneg (hN R q) (H.prodChargeFun_pos_of_nonneg hγ hx R q).le)
      (Finset.mem_univ q))

/-- **The share map at counts is a closed share vector** at a positive charge, a nonnegative state,
nonnegative counts and closed base shares. -/
theorem shareAtCounts_isClosedShare (H : Skeleton V) {γ m0 : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hm0 : H.IsClosedShare m0) {x : V → ℝ} (hx : 0 ≤ x)
    {N : H.ProdFun} (hN : ∀ R (p : H.Production R), 0 ≤ N R p) :
    H.IsClosedShare (H.shareAtCounts γ m0 x N) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · by_cases hR : 0 < H.ruleMass N R
    · rw [H.shareAtCounts_of_pos γ m0 x N hR, rowShareAt_apply]
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hN R p))
        (H.prodChargeFun_pos_of_nonneg hγ hx R p).le)
        (H.sum_mul_prodChargeFun_pos hγ hx hN hR).le
    · rw [H.shareAtCounts_of_not_pos γ m0 x N hR]
      exact hm0.1 R p
  · by_cases hpos : 0 < H.ruleMass N R
    · have hS := H.sum_mul_prodChargeFun_pos hγ hx hN hpos
      simp_rw [H.shareAtCounts_of_pos γ m0 x N hpos, rowShareAt_apply]
      rw [← Finset.sum_div, div_eq_iff hS.ne', Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    · simp_rw [H.shareAtCounts_of_not_pos γ m0 x N hpos]
      exact hm0.2 R

/-- **The support of the share map at counts**: a production has a positive share exactly when, at a
rule of positive mass, its count is positive (every production has a positive share at other rules,
when the base shares are positive). Here `γ` is a positive charge, `m0` is a share vector, and the
counts `N` and the state `x` are nonnegative. -/
theorem shareAtCounts_pos_iff (H : Skeleton V) {γ m0 : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (hm0 : H.IsShareVector m0) {x : V → ℝ} (hx : 0 ≤ x)
    {N : H.ProdFun} (hN : ∀ R (p : H.Production R), 0 ≤ N R p) (R : V) (p : H.Production R) :
    0 < H.shareAtCounts γ m0 x N R p ↔ (0 < H.ruleMass N R → 0 < N R p) := by
  by_cases hR : 0 < H.ruleMass N R
  · rw [H.shareAtCounts_of_pos γ m0 x N hR, rowShareAt_apply]
    have hS := H.sum_mul_prodChargeFun_pos hγ hx hN hR
    have hw := H.prodChargeFun_pos_of_nonneg hγ hx R p
    have hn : (0 : ℝ) < H.n R := by
      have : 0 < H.n R := Fintype.card_pos_iff.mpr ⟨p⟩
      exact_mod_cast this
    simp only [hR, true_implies]
    constructor
    · intro h
      by_contra hp
      have h0 : N R p = 0 := le_antisymm (not_lt.mp hp) (hN R p)
      rw [h0, mul_zero, zero_mul, zero_div] at h
      exact lt_irrefl 0 h
    · intro hp
      exact div_pos (mul_pos (mul_pos hn hp) hw) hS
  · rw [H.shareAtCounts_of_not_pos γ m0 x N hR]
    simp only [hR, false_implies, iff_true]
    exact hm0.1 R p

/-- The Neumann solve of the count system of a nonnegative count vector is nonnegative at a
nonnegative function in place of the charge (its junk values included). -/
theorem countSystemSolution_nonneg [DecidableEq V] (H : Skeleton V)
    {N : H.ProdFun} (hN : ∀ R (p : H.Production R), 0 ≤ N R p) {γ : H.ProdFun}
    (hγ : ∀ R (p : H.Production R), 0 ≤ γ R p) : 0 ≤ H.countSystemSolution γ N := by
  intro R
  refine Matrix.neumannSolve_nonneg (fun R S => ?_) (fun R => ?_) R
  · rw [countMatrix_apply]
    exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hN R p) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun p _ => hN R p)
  · rw [countCharge_apply]
    exact div_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (hN R p) (hγ R p))
      (Finset.sum_nonneg fun p _ => hN R p)

namespace Corpus

variable [DecidableEq V] {G : Skeleton V} {s : V}

/-- The production counts of a corpus are nonnegative. -/
theorem count_nonneg (c : G.Corpus s) (R : V) (p : G.Production R) : 0 ≤ c.count R p := by
  rw [count_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg

/-- The rule counts of a corpus are nonnegative. -/
theorem ruleCount_nonneg (c : G.Corpus s) (R : V) : 0 ≤ c.ruleCount R := by
  rw [ruleCount_apply]
  exact Finset.sum_nonneg fun p _ => c.count_nonneg R p

/-- The pooled subtree charge is nonnegative (its junk value `0` included). -/
theorem pooledCharge_nonneg (c : G.Corpus s) (γ : G.ProdFun) : 0 ≤ c.pooledCharge γ := by
  intro S
  rw [pooledCharge_apply, subtreeCharge_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg) (c.ruleCount_nonneg S)

/-- The pooled piece charge is nonnegative (its junk value `0` included). -/
theorem piecePooledCharge_nonneg (c : G.Corpus s) (γ : G.ProdFun) :
    0 ≤ c.piecePooledCharge γ := by
  intro S
  rw [piecePooledCharge_apply, pieceSubtreeCharge_apply]
  exact div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg) (c.ruleCount_nonneg S)

/-- **Membership in the data support**, read through the rule counts: a production is in the data
support exactly when its count is positive whenever its rule is visited. -/
theorem mem_dataSupport_iff (c : G.Corpus s) (R : V) (p : G.Production R) :
    p ∈ c.dataSupport R ↔ (0 < c.ruleCount R → 0 < c.count R p) := by
  by_cases hv : c.IsVisited R
  · rw [c.mem_dataSupport_of_visited hv]
    exact ⟨fun h _ => h, fun h => h hv⟩
  · exact ⟨fun _ h => absurd h hv, fun _ => c.mem_dataSupport_of_not_visited hv _⟩

/-- The share map at the corpus counts, on the priced skeleton of either arm, is a closed share
vector with support the data support, at a positive charge, a nonnegative state and base shares a
share vector. -/
theorem shareAtCounts_count_isClosedShare_supportMask (c : G.Corpus s) (cut : Bool)
    {γ m0 : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm0 : G.IsShareVector m0) {x : V → ℝ}
    (hx : 0 ≤ x) :
    G.IsClosedShare ((G.cutIf cut).shareAtCounts γ m0 x c.count) ∧
      G.supportMask ((G.cutIf cut).shareAtCounts γ m0 x c.count) = c.dataSupport := by
  refine ⟨(G.cutIf cut).shareAtCounts_isClosedShare hγ hm0.isClosedShare hx
    c.count_nonneg, funext fun R => Finset.ext fun p => ?_⟩
  refine (G.mem_supportMask _ p).trans ?_
  exact ((G.cutIf cut).shareAtCounts_pos_iff hγ hm0 hx c.count_nonneg R p).trans
    (c.mem_dataSupport_iff R p).symm

/-- **The pooled estimate is a closed share vector with support the data support**, on either arm,
at a positive charge and base shares a share vector. -/
theorem pooled_isClosedShare_supportMask (c : G.Corpus s) (cut : Bool) {γ m0 : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm0 : G.IsShareVector m0) :
    G.IsClosedShare (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) ∧
      G.supportMask (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) =
        c.dataSupport := by
  cases cut
  · exact c.shareAtCounts_count_isClosedShare_supportMask false hγ hm0 (c.pooledCharge_nonneg γ)
  · exact c.shareAtCounts_count_isClosedShare_supportMask true hγ hm0
      (c.piecePooledCharge_nonneg γ)

/-- **The plug-in estimate is a closed share vector with support the data support**, on either
arm, at a positive charge and base shares a share vector. -/
theorem plugIn_isClosedShare_supportMask (c : G.Corpus s) (cut : Bool) {γ m0 : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm0 : G.IsShareVector m0) :
    G.IsClosedShare (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) ∧
      G.supportMask (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) =
        c.dataSupport := by
  have hγ0 : ∀ R (p : G.Production R), 0 ≤ γ R p := fun R p => (hγ R p).le
  cases cut
  · exact c.shareAtCounts_count_isClosedShare_supportMask false hγ hm0
      (G.countSystemSolution_nonneg c.count_nonneg hγ0)
  · exact c.shareAtCounts_count_isClosedShare_supportMask true hγ hm0
      ((Condensation.cutGraph G).countSystemSolution_nonneg c.count_nonneg hγ0)

/-- Once every production of every visited rule is observed, the data support is every
production. -/
theorem mem_dataSupport_of_observed (c : G.Corpus s)
    (hobs : ∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p) (R : V) (p : G.Production R)
        :
    p ∈ c.dataSupport R := by
  by_cases hv : c.IsVisited R
  · exact (c.mem_dataSupport_of_visited hv p).mpr (hobs R hv p)
  · exact c.mem_dataSupport_of_not_visited hv p

/-- **The pooled estimate is interior** once every production of every visited rule is observed, on
either arm. Here `γ` is a positive charge and the base shares `m0` form a share vector. -/
theorem pooled_pos_of_observed (c : G.Corpus s) (cut : Bool) {γ m0 : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm0 : G.IsShareVector m0)
    (hobs : ∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p) (R : V) (p : G.Production R)
        :
    0 < (cond cut (c.cutPooledEstimate γ m0) (c.pooledEstimate γ m0)) R p := by
  have h := (c.pooled_isClosedShare_supportMask cut hγ hm0).2
  have hp := c.mem_dataSupport_of_observed hobs R p
  rw [← h, mem_supportMask] at hp
  exact hp

/-- **The plug-in estimate is interior** once every production of every visited rule is observed, on
either arm. Here `γ` is a positive charge and the base shares `m0` form a share vector. -/
theorem plugIn_pos_of_observed (c : G.Corpus s) (cut : Bool) {γ m0 : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm0 : G.IsShareVector m0)
    (hobs : ∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p) (R : V) (p : G.Production R)
        :
    0 < (cond cut (c.cutPlugInEstimate γ m0) (c.plugInEstimate γ m0)) R p := by
  have h := (c.plugIn_isClosedShare_supportMask cut hγ hm0).2
  have hp := c.mem_dataSupport_of_observed hobs R p
  rw [← h, mem_supportMask] at hp
  exact hp

end Corpus

open MeasureTheory ProbabilityTheory Filter in
open scoped ENNReal Topology in
/-- **The count-system shares read only the counted rules.** Let `N ≥ 0` be a count vector whose
productions of positive count reference only rules of positive mass. Replacing `N` by any `N₂` on
the rules of zero mass leaves its count-system shares unchanged on the rules of positive mass; on
the others they are the base shares. -/
theorem countSystemShares_eq_ite_splice {V : Type*} [Fintype V] [DecidableEq V]
    {H : PricedGrammars.Skeleton V} (γ m0 N N₂ : H.ProdFun)
    (hN : ∀ (R : V) (p : H.Production R), (0 : ℝ) ≤ N R p)
    (hclosed : ∀ (R : V) (p : H.Production R) (S : V),
      (0 : ℝ) < N R p → H.mult R p S ≠ (0 : ℕ) → (0 : ℝ) < H.ruleMass N S) :
    H.countSystemShares γ m0 N = fun R p ↦ if (0 : ℝ) < H.ruleMass N R then H.countSystemShares γ m0
    (fun R p ↦ if (0 : ℝ) < H.ruleMass N R then N R p else N₂ R p) R p else m0 R p := by
  classical
  set Ns : H.ProdFun := fun R p => if 0 < H.ruleMass N R then N R p else N₂ R p with hNs
  have hrow : ∀ R, 0 < H.ruleMass N R → Ns R = N R := fun R hR => funext fun p => if_pos hR
  have hmassS : ∀ R, 0 < H.ruleMass N R → H.ruleMass Ns R = H.ruleMass N R := fun R hR => by
    simp only [ruleMass_apply, hrow R hR]
  set L : Finset V := Finset.univ.filter fun R => 0 < H.ruleMass N R with hL
  have hmemL : ∀ R, R ∈ L ↔ 0 < H.ruleMass N R := fun R => by
    rw [hL, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ R)
  have hx : ∀ S, 0 < H.ruleMass N S →
      H.countSystemSolution γ N S = H.countSystemSolution γ Ns S := by
    intro S hS
    refine Matrix.neumannSolve_eq_of_eqOn_of_closed (L := L) ?_ ?_ ?_ ((hmemL S).2 hS)
    · intro R hR T hT
      rw [countMatrix_apply] at hT
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 hT).1
      have hNp : 0 < N R p := lt_of_le_of_ne (hN R p) (Ne.symm (left_ne_zero_of_mul hp))
      have hm : H.mult R p T ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hp
      exact (hmemL T).2 (hclosed R p T hNp hm)
    · intro R hR T
      rw [countMatrix_apply, countMatrix_apply, hmassS R ((hmemL R).1 hR), hrow R ((hmemL R).1 hR)]
    · intro R hR
      rw [countCharge_apply, countCharge_apply, hmassS R ((hmemL R).1 hR),
        hrow R ((hmemL R).1 hR)]
  funext R p
  by_cases hR : 0 < H.ruleMass N R
  · rw [if_pos hR, countSystemShares_eq, countSystemShares_eq,
      H.shareAtCounts_of_pos γ m0 _ _ hR, H.shareAtCounts_of_pos γ m0 _ _ (by rwa [hmassS R hR]),
      hrow R hR]
    have key : ∀ q : H.Production R, N R q * H.prodChargeFun γ (H.countSystemSolution γ N) R q
        =
        N R q * H.prodChargeFun γ (H.countSystemSolution γ Ns) R q := by
      intro q
      by_cases hq : N R q = 0
      · rw [hq, zero_mul, zero_mul]
      · have hq' : 0 < N R q := lt_of_le_of_ne (hN R q) (Ne.symm hq)
        congr 1
        simp only [prodChargeFun_apply]
        congr 1
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hm : H.mult R q T = 0
        · rw [hm, Nat.cast_zero, zero_mul, zero_mul]
        · rw [hx T (hclosed R q T hq' hm)]
    simp only [rowShareAt_apply, mul_assoc, key]
  · rw [if_neg hR, countSystemShares_eq, H.shareAtCounts_of_not_pos γ m0 _ _ hR]

end Skeleton

end PricedGrammars
