/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.FiniteSkeletonDerivations
public import PricedGrammars.Estimation.ShareEstimators
import PricedGrammars.Countable.FiniteSkeletonStatistics
import PricedGrammars.Countable.PooledEqPlugIn
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.ShareAtCountsClosed

/-!
# A finite skeleton as a countable skeleton: corpora, the count system and the two estimates

For a finite skeleton, a weighted corpus of derivations is a corpus of its countable
skeleton (`Skeleton.toCountableSkeleton`): the same derivations, the same provenance weights. Its
counts, rule counts, total weight, root mass, accumulated and pooled subtree charges are the finite
ones read in `[0, ∞]`. At a count vector `N ≥ 0`, the countable count frequencies are the finite
ones, and where the finite count frequencies are subcritical the least solution of the countable
count system is the finite Neumann solve. A corpus meets that condition, so at a nonnegative
function `γ` in place of the charge the count-system solution of a corpus and the plug-in and pooled
share estimates (on the full skeleton) are the finite ones, the shares read as `m / n_R`.

## Main definitions

* `Skeleton.Corpus.toCountable` — a corpus of a finite skeleton as a corpus of its countable
  skeleton.

## Main results

All on a finite skeleton.
* `Skeleton.countFreq_toCountableSkeleton` — at counts `N ≥ 0`, the countable count frequencies
  are `CountFlow.countFreq` read in `[0, ∞]`, the junk value `0` at a rule of zero mass included.
* `Skeleton.countSystemSolution_toCountableSkeleton` — at `γ ≥ 0` and counts `N ≥ 0`
  whose count frequencies are subcritical, the least solution of the countable count system is
  the finite Neumann solve read in `[0, ∞]`.
* `Skeleton.isCountSystemSolution_toCountableSkeleton_iff` — at `γ ≥ 0`, `N ≥ 0` and a state
  `x ≥ 0`, `x` solves the finite count system exactly when `x` read in `[0, ∞]` solves the
  countable one.
* `Skeleton.shareAtCounts_toCountableSkeleton` — at `γ ≥ 0`, `x ≥ 0`, `N ≥ 0` and any base
  shares, the countable share map at counts is the finite one read as `m / n_R`.
* `Skeleton.Corpus.count_toCountable`, `Skeleton.Corpus.ruleCount_toCountable`,
  `Skeleton.Corpus.totalWeight_toCountable`, `Skeleton.Corpus.rootMass_toCountable`,
  `Skeleton.Corpus.subtreeCharge_toCountable`, `Skeleton.Corpus.pooledCharge_toCountable`,
  `Skeleton.Corpus.pooledProdCharge_toCountable` — the corpus statistics are carried (the
  pooled production charges at `γ ≥ 0`; the others at any real charge).
* `Skeleton.Corpus.countSystemSolution_toCountable`, `Skeleton.Corpus.plugInEstimate_toCountable`,
  `Skeleton.Corpus.pooledEstimate_toCountable` — at `γ ≥ 0` and any base shares, the count-system
  solution of a corpus and its plug-in and pooled estimates are carried.

## Modeling decisions

* **The corpus is carried as data.** The derivations pass by `Skeleton.Derivation.toCountable`, the
  real weights by `Real.toNNReal` (positive weights stay positive); counts and charges are
  compared in `[0, ∞]` by `ENNReal.ofReal`, shares as `m / n_R` (`Skeleton.toCountableShares`).
* **The junk value of the Neumann solve.** The finite count-system solution is a real Neumann
  series, read as `0` where it does not converge; the countable one is the least solution in
  `[0, ∞]`. The count-vector bridge therefore carries subcriticality of the count frequencies,
  which excludes the junk value; at a corpus it holds
  (`Skeleton.Corpus.isSubcriticalLaw_countFreq`).
* **Nonnegative functions `γ` in place of the charge.** The countable form of `γ` reads a negative
  value as `0`, so the count-system bridges carry `γ ≥ 0`; the charges of an admissible grammar are
  positive.

## Scope

* The count-vector bridge of the count-system solution is stated at subcritical count
  frequencies; off them nothing is stated (the finite solve reads a Neumann series that does not
  converge as `0`, the countable one is the least solution in `[0, ∞]`).
* Only the estimates on the full skeleton are bridged; the readings on the cut skeleton
  (`Skeleton.Corpus.cutPlugInEstimate`, `Skeleton.Corpus.cutPooledEstimate`) are not.
* The example after `Skeleton.isCountSystemSolution_toCountableSkeleton_iff` reads one clause of
  `Skeleton.countSystem_of_anchored` at the counts of a corpus, at `γ ≥ 0` and
  a state `x ≥ 0`; the finite theorem covers every anchored flow-conserving count vector and
  every real state, at a positive charge.
* Consistency of the estimates is not bridged here. The finite and the countable theories of
  corpora, the count system and the estimates stand on their own proofs; this module joins them
  and replaces neither.

## Tags

countable skeleton, finite skeleton, corpus, counts, count frequencies, count system, plug-in
estimate, pooled estimate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Count vectors -/

/-- **The rule mass is carried**: at counts `N ≥ 0`, the countable rule mass of the counts read
in `[0, ∞]` is the finite rule mass. -/
theorem ruleMass_toCountableSkeleton {N : G.ProdFun} (hN : ∀ R p, 0 ≤ N R p)
    (R : V) :
    (G.toCountableSkeleton).ruleMass (fun R p => ENNReal.ofReal (N R p)) R =
      ENNReal.ofReal (G.ruleMass N R) := by
  rw [CountableSkeleton.ruleMass_apply, tsum_fintype, ruleMass_apply,
    ENNReal.ofReal_sum_of_nonneg fun p _ => hN R p]

/-- **The count frequencies are carried**: at counts `N ≥ 0`, the countable count frequencies of
the counts read in `[0, ∞]` are the finite count frequencies `CountFlow.countFreq`, with the same
value `0` at a rule of zero mass. -/
theorem countFreq_toCountableSkeleton {N : G.ProdFun} (hN : ∀ R p, 0 ≤ N R p) :
    (G.toCountableSkeleton).countFreq (fun R p => ENNReal.ofReal (N R p)) =
      fun R p => ENNReal.ofReal (CountFlow.countFreq G N (G.ruleMass N) R p) := by
  funext R p
  rw [CountableSkeleton.countFreq_apply, ruleMass_toCountableSkeleton hN, CountFlow.countFreq]
  split_ifs with h
  · have hp : N R p = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN R q).mp
      ((ruleMass_apply G N R).symm.trans h) p (Finset.mem_univ p)
    rw [h, hp, ENNReal.ofReal_zero, ENNReal.zero_div]
  · exact (ENNReal.ofReal_div_of_pos (lt_of_le_of_ne
      (Finset.sum_nonneg fun q _ => hN R q) (Ne.symm h))).symm

/-- **The count-system solution is carried**: at a nonnegative function `γ` in place of the charge
and counts `N ≥ 0` whose count frequencies are subcritical, the least solution of the countable
count system of the counts read in `[0, ∞]` is the finite Neumann solve read in `[0, ∞]`. -/
theorem countSystemSolution_toCountableSkeleton [DecidableEq V]
    {γ N : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) (hN : ∀ R p, 0 ≤ N R p)
    (hsub : G.IsSubcriticalLaw (CountFlow.countFreq G N (G.ruleMass N))) :
    (G.toCountableSkeleton).countSystemSolution (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (N R p)) =
      fun R => ENNReal.ofReal (G.countSystemSolution γ N R) := by
  rw [CountableSkeleton.countSystemSolution, countFreq_toCountableSkeleton hN,
    expectedCharge_toCountableSkeleton hγ (countFreq_ruleMass_nonneg hN) hsub,
    countSystemSolution_eq_expectedCharge_countFreq]

/-- **The count system is carried**: at a nonnegative function `γ` in place of the charge, counts
`N ≥ 0` and a state `x ≥ 0`, `x` solves the finite count system of `N` exactly when `x` read in
`[0, ∞]` solves the countable count system of `N` read in `[0, ∞]`. -/
theorem isCountSystemSolution_toCountableSkeleton_iff {γ N : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (hN : ∀ R p, 0 ≤ N R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    (G.toCountableSkeleton).IsCountSystemSolution (G.toCountableCharge γ)
        (fun R p => ENNReal.ofReal (N R p)) (fun S => ENNReal.ofReal (x S)) ↔
      G.IsCountSystemSolution γ N x := by
  have hM : ∀ R, 0 ≤ G.ruleMass N R := fun R => Finset.sum_nonneg fun p _ => hN R p
  have hw : ∀ R (p : G.Production R), 0 ≤ G.prodCharge γ x p := fun R p =>
    add_nonneg (hγ R p) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
  refine forall_congr' fun R => ?_
  rw [ruleMass_toCountableSkeleton hN, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  simp only [ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true, forall_const]
  refine imp_congr_right fun _ => ?_
  rw [tsum_fintype]
  simp only [prodCharge_toCountableSkeleton hγ hx]
  rw [← ENNReal.ofReal_mul (hM R)]
  simp only [← ENNReal.ofReal_mul (hN R _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hN R p) (hw R p),
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hM R) (hx R))
      (Finset.sum_nonneg fun p _ => mul_nonneg (hN R p) (hw R p))]
  rfl

/-- **The share map at counts is carried**: at a nonnegative function `γ` in place of the charge, a
state `x ≥ 0`, counts `N ≥ 0` and any base shares `m⁰`, the countable share map at counts (read at
the shares `m⁰ / n_R`, the state and the counts in `[0, ∞]`) is the finite share map at counts read
as `m / n_R`. -/
theorem shareAtCounts_toCountableSkeleton {γ N : G.ProdFun} (m0 : G.ProdFun)
    {x : V → ℝ} (hγ : ∀ R p, 0 ≤ γ R p) (hx : ∀ S, 0 ≤ x S) (hN : ∀ R p, 0 ≤ N R p) :
    (G.toCountableSkeleton).shareAtCounts (G.toCountableCharge γ)
        (G.toCountableShares m0) (fun S => ENNReal.ofReal (x S))
        (fun R p => ENNReal.ofReal (N R p)) =
      G.toCountableShares (G.shareAtCounts γ m0 x N) := by
  funext R p
  have hw : ∀ q : G.Production R, 0 ≤ G.prodCharge γ x q := fun q =>
    add_nonneg (hγ R q) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S))
  have hA : ∀ q : G.Production R, 0 ≤ N R q * G.prodCharge γ x q := fun q =>
    mul_nonneg (hN R q) (hw q)
  have hn0 : (G.n R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  simp only [CountableSkeleton.shareAtCounts, ruleMass_toCountableSkeleton hN,
    ENNReal.ofReal_eq_zero, toCountableShares_apply, shareAtCounts]
  by_cases h : 0 < G.ruleMass N R
  · rw [if_neg (not_le.mpr h), if_pos h, rowShareAt_apply, tsum_fintype]
    simp only [prodCharge_toCountableSkeleton hγ hx]
    simp only [← ENNReal.ofReal_mul (hN R _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => hA q]
    change ENNReal.ofReal (N R p * G.prodCharge γ x p) /
        ENNReal.ofReal (∑ q, N R q * G.prodCharge γ x q) =
      ENNReal.ofReal (G.n R * N R p * G.prodCharge γ x p /
        ∑ q, N R q * G.prodCharge γ x q) / G.n R
    rcases (Finset.sum_nonneg fun q _ => hA q).lt_or_eq with hB | hB
    · rw [ENNReal.ofReal_div_of_pos hB, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, mul_div_assoc]
      exact (ENNReal.eq_div_iff hn0 (ENNReal.natCast_ne_top _)).mpr rfl
    · have hp : N R p * G.prodCharge γ x p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hA q).mp hB.symm p (Finset.mem_univ p)
      rw [← hB, mul_assoc, hp, mul_zero, zero_div, ENNReal.ofReal_zero, ENNReal.zero_div,
        ENNReal.zero_div]
  · rw [if_pos (not_lt.mp h), if_neg h]

/-- **The shares of a count vector are carried**: at a nonnegative function `γ` in place of the
charge, counts `N ≥ 0` with subcritical count frequencies and any base shares `m⁰`, the countable
shares of the counts are the finite shares read as `m / n_R`. -/
theorem countSystemShares_toCountableSkeleton [DecidableEq V]
    {γ N : G.ProdFun} (m0 : G.ProdFun) (hγ : ∀ R p, 0 ≤ γ R p) (hN : ∀ R p, 0 ≤ N R p)
    (hsub : G.IsSubcriticalLaw (CountFlow.countFreq G N (G.ruleMass N))) :
    (G.toCountableSkeleton).countSystemShares (G.toCountableCharge γ)
        (G.toCountableShares m0) (fun R p => ENNReal.ofReal (N R p)) =
      G.toCountableShares (G.countSystemShares γ m0 N) := by
  rw [CountableSkeleton.countSystemShares, countSystemSolution_toCountableSkeleton hγ hN hsub,
    countSystemShares]
  exact shareAtCounts_toCountableSkeleton m0 hγ (countSystemSolution_nonneg G hN hγ) hN

/-! ### Corpora -/

namespace Corpus

variable {s : V}

/-- **A corpus of a finite skeleton as a corpus of its countable skeleton**: the same
derivations (`Skeleton.Derivation.toCountable`), the same provenance weights read in `ℝ≥0`. -/
def toCountable (c : G.Corpus s) : (G.toCountableSkeleton).Corpus s where
  size := c.size
  tree i := (c.tree i).toCountable
  weight i := (c.weight i).toNNReal
  weight_pos i := Real.toNNReal_pos.mpr (c.weight_pos i)

variable [DecidableEq V]

/-- **The counts are carried**: the production counts of the countable corpus are the finite
counts read in `[0, ∞]`. -/
theorem count_toCountable (c : G.Corpus s) :
    (c.toCountable).count = fun R p => ENNReal.ofReal (c.count R p) := by
  funext R p
  rw [CountableSkeleton.Corpus.count_apply, count_apply, ENNReal.ofReal_sum_of_nonneg
    fun i _ => mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (c.weight_pos i).le,
    ENNReal.ofReal_toReal (CountFlow.derivProductionCount_ne_top G p _)]
  exact congrArg _ (useCount_toCountable p (c.tree i))

/-- **The rule counts are carried.** -/
theorem ruleCount_toCountable (c : G.Corpus s) (R : V) :
    (c.toCountable).ruleCount R = ENNReal.ofReal (c.ruleCount R) := by
  rw [CountableSkeleton.Corpus.ruleCount, count_toCountable,
    ruleMass_toCountableSkeleton (c.count_nonneg)]
  rfl

omit [DecidableEq V] in
/-- **The total weight is carried.** -/
theorem totalWeight_toCountable (c : G.Corpus s) :
    (c.toCountable).totalWeight = ENNReal.ofReal c.totalWeight := by
  rw [CountableSkeleton.Corpus.totalWeight, totalWeight,
    ENNReal.ofReal_sum_of_nonneg fun i _ => (c.weight_pos i).le]
  rfl

/-- **The root mass is carried.** -/
theorem rootMass_toCountable (c : G.Corpus s) :
    (c.toCountable).rootMass = fun R => ENNReal.ofReal (c.rootMass R) := by
  funext R
  rw [CountableSkeleton.Corpus.rootMass, rootMass_apply, totalWeight_toCountable]
  by_cases h : R = s
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The accumulated subtree charge is carried**: at any real charge `γ`, the accumulated
subtree charge of the countable corpus at the countable charge is the finite one read in
`[0, ∞]`. -/
theorem subtreeCharge_toCountable (c : G.Corpus s) (γ : G.ProdFun) :
    (c.toCountable).subtreeCharge (G.toCountableCharge γ) =
      fun S => ENNReal.ofReal (c.subtreeCharge γ S) := by
  funext S
  have hfin : ∀ i, DerivationLaw.derivFringeTotal (G.accumulatedCharge γ) S (c.tree i) ≠ ⊤ :=
    fun i => by
      rw [← Skeleton.subtreeCharge_toCountable γ S]
      exact CountableSkeleton.Derivation.nodeSum_ne_top (fun T σ => by
        split_ifs
        exacts [CountableSkeleton.Derivation.accumulatedCharge_ne_top _ _, ENNReal.zero_ne_top]) _
  rw [CountableSkeleton.Corpus.subtreeCharge, subtreeCharge_apply,
    ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (c.weight_pos i).le ENNReal.toReal_nonneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (c.weight_pos i).le, ENNReal.ofReal_toReal (hfin i)]
  exact congrArg _ (Skeleton.subtreeCharge_toCountable γ S (c.tree i))

/-- **The pooled subtree charge is carried**, the junk value `0` at an unvisited rule included. -/
theorem pooledCharge_toCountable (c : G.Corpus s) (γ : G.ProdFun) :
    (c.toCountable).pooledCharge (G.toCountableCharge γ) =
      fun S => ENNReal.ofReal (c.pooledCharge γ S) := by
  funext S
  rw [CountableSkeleton.Corpus.pooledCharge, pooledCharge_apply]
  rcases (c.ruleCount_nonneg S).lt_or_eq with h | h
  · rw [subtreeCharge_toCountable, ruleCount_toCountable, ENNReal.ofReal_div_of_pos h]
  · have h0 : (c.toCountable).ruleCount S = 0 := by
      rw [ruleCount_toCountable, ← h, ENNReal.ofReal_zero]
    have hsub : (c.toCountable).subtreeCharge (G.toCountableCharge γ) S = 0 :=
      CountableSkeleton.Corpus.subtreeCharge_eq_zero _ _ h0
    rw [hsub, ENNReal.zero_div, ← h, div_zero, ENNReal.ofReal_zero]

/-- **The pooled production charges are carried** at a nonnegative function `γ` in place of the
charge. -/
theorem pooledProdCharge_toCountable (c : G.Corpus s) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) (R : V) (p : G.Production R) :
    (c.toCountable).pooledProdCharge (G.toCountableCharge γ) R p =
      ENNReal.ofReal (c.pooledProdCharge γ R p) := by
  rw [CountableSkeleton.Corpus.pooledProdCharge, pooledCharge_toCountable,
    prodCharge_toCountableSkeleton hγ (c.pooledCharge_nonneg γ)]
  rfl

/-- **The count-system solution of a corpus is carried**: at a nonnegative function `γ` in place of
the charge, the least solution of the countable count system of the countable corpus counts is the
finite Neumann solve of the corpus counts read in `[0, ∞]`. -/
theorem countSystemSolution_toCountable (c : G.Corpus s) {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) :
    (G.toCountableSkeleton).countSystemSolution (G.toCountableCharge γ)
        (c.toCountable).count =
      fun R => ENNReal.ofReal (G.countSystemSolution γ c.count R) := by
  rw [count_toCountable]
  exact countSystemSolution_toCountableSkeleton hγ c.count_nonneg
    (isSubcriticalLaw_countFreq c)

/-- **The plug-in estimate is carried**: at a nonnegative function `γ` in place of the charge and
any base shares `m⁰`, the plug-in estimate of the countable corpus at the shares `m⁰ / n_R` is the
finite plug-in estimate read as `m / n_R`. -/
theorem plugInEstimate_toCountable (c : G.Corpus s) {γ : G.ProdFun}
    (m0 : G.ProdFun) (hγ : ∀ R p, 0 ≤ γ R p) :
    (c.toCountable).plugInEstimate (G.toCountableCharge γ) (G.toCountableShares m0) =
      G.toCountableShares (c.plugInEstimate γ m0) := by
  rw [CountableSkeleton.Corpus.plugInEstimate, count_toCountable, plugInEstimate]
  exact countSystemShares_toCountableSkeleton m0 hγ c.count_nonneg
    (isSubcriticalLaw_countFreq c)

/-- **The pooled estimate is carried**: at a nonnegative function `γ` in place of the charge and any
base shares `m⁰`, the pooled estimate of the countable corpus at the shares `m⁰ / n_R` is the finite
pooled estimate read as `m / n_R`. -/
theorem pooledEstimate_toCountable (c : G.Corpus s) {γ : G.ProdFun}
    (m0 : G.ProdFun) (hγ : ∀ R p, 0 ≤ γ R p) :
    (c.toCountable).pooledEstimate (G.toCountableCharge γ) (G.toCountableShares m0) =
      G.toCountableShares (c.pooledEstimate γ m0) := by
  rw [CountableSkeleton.Corpus.pooledEstimate, pooledCharge_toCountable, count_toCountable,
    pooledEstimate]
  exact shareAtCounts_toCountableSkeleton m0 hγ (c.pooledCharge_nonneg γ) c.count_nonneg

/-- The uniqueness clause of `Skeleton.countSystem_of_anchored` at the counts of a corpus, read from
the countable `CountableSkeleton.Corpus.eq_countSystemSolution`: on a finite skeleton,
at a nonnegative function `γ` in place of the charge, a state `x ≥ 0` solving the count system of
the corpus counts is the Neumann solve at every visited rule. -/
example (c : G.Corpus s) {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (hsol : G.IsCountSystemSolution γ c.count x) {R : V}
    (hR : 0 < c.ruleCount R) : x R = G.countSystemSolution γ c.count R := by
  have hsol' := (isCountSystemSolution_toCountableSkeleton_iff hγ c.count_nonneg hx).mpr hsol
  rw [← count_toCountable] at hsol'
  have h := (c.toCountable).eq_countSystemSolution hsol' (fun _ _ => ENNReal.ofReal_ne_top)
    (by rw [ruleCount_toCountable, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hR)
  rw [countSystemSolution_toCountable c hγ] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (hx R)
    (countSystemSolution_nonneg G c.count_nonneg hγ R)).mp h

end Corpus

end Skeleton

end PricedGrammars

end
