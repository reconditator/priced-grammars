/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSumBounds
import PricedGrammars.Classical.NonnegKernel.HalfLineKernelKilling
import PricedGrammars.Classical.NonnegKernel.TabooGap
import PricedGrammars.Classical.Order.LeastFixedPointIterates
import PricedGrammars.Classical.Probability.GaltonWatson.ProbGenFun

/-!
# The branching walk on `ℕ` killed below zero

A particle at position `n ∈ ℕ` picks an offspring type `p` (finitely many types) with
probability `w p` and has `c p j` children at position `n + j`; the children sent below zero are
killed. The *tree system* `KilledBranchingWalk.generatingMap` is the map
`s ↦ (n ↦ Σ_p w_p Π_j s(n + j)^{c_p(j)})` with `s` read as `1` below zero, and the *extinction
vector* `KilledBranchingWalk.extinctionVector` is its least fixed point: the probability that the
line of a particle at `n` dies out. The mean numbers of children `a_j = Σ_p w_p c_p(j)` form the
*mean step measure* `KilledBranchingWalk.meanStep`, whose half-line kernel is the mean kernel of
the walk; write `mp(z) = Σ_j a_j z^j` and `mp_min = inf_{z ≥ 1} mp(z)`, the row growth rate of the
mean kernel (`NonnegKernel.rowGrowthRate_halfLineKernel`).

The criterion: the walk survives (some, and then every, line survives with positive probability)
iff `mp_min > 1`, for a nondegenerate total offspring and a mean step measure with a step up or
no step down. Survival at `mp_min > 1` is a second-order supersolution `1 - ε` of an iterate of the
tree system (some generation has mean at least two from every position). Death at `mp(z) < 1` for
some `z ≥ 1` is the first-moment bound; death at `mp_min = 1` is the first-moment bound for the walk
tilted at a zero `z ≥ 1` of the drift (a driftless walk killed below zero is killed,
`NonnegKernel.harmonicPart_halfLineKernel_one_eq_zero`), or, when the drift zero lies below one,
the critical Galton–Watson process of the total population.

## Main definitions

* `KilledBranchingWalk.generatingMap`, `KilledBranchingWalk.extinctionVector` — the tree system and
  the extinction vector.
* `KilledBranchingWalk.meanStep` — the mean step measure.
* `KilledBranchingWalk.extendOne`, `KilledBranchingWalk.extendOneReal`,
  `KilledBranchingWalk.realGeneratingMap` — the tree system on real functions.
* `KilledBranchingWalk.countLaw` — the law of the total number of children.

## Main results

Throughout the offspring probabilities sum to one (`Σ_p w p = 1`).

* `KilledBranchingWalk.extinctionVector_lt_one` — `mp_min > 1` gives `q(i) < 1` at every `i`.
* `KilledBranchingWalk.extinctionVector_eq_one` — some `z ≥ 1` with `mp(z) ≤ 1` and a
  nondegenerate total offspring (some type of positive probability has a number of children other
  than one) give `q = 1`.
* `KilledBranchingWalk.extinctionVector_eq_one_of_stepGenFun_lt_one` — some `z ≥ 1` with
  `mp(z) < 1` gives `q = 1`, with no nondegeneracy.
* `KilledBranchingWalk.extinctionVector_eq_one_iff`,
  `KilledBranchingWalk.exists_extinctionVector_lt_one_iff` — the criterion `q = 1 ↔ mp_min ≤ 1`
  and survival `↔ mp_min > 1`, under a nondegenerate total offspring and a mean step measure with
  a step up or no step down.
* `KilledBranchingWalk.one_le_extinctionVector_add` — the first-moment bound
  `1 ≤ q(i) + (M^n 𝟙)(i)`.
* `KilledBranchingWalk.extinctionVector_eq_one_of_stepDrift_eq_zero`,
  `KilledBranchingWalk.extinctionVector_eq_one_of_stepGenFun_one_eq_one` — the two critical cases.
* `Finset.one_sub_sum_le_prod_one_sub_pow`, `Finset.prod_one_sub_pow_le` — the first- and
  second-order product bounds.

## Modeling decisions

* The process is given by its tree system, as `VaryingGaltonWatson.generatingMap` is: values in
  `[0, ∞]`, the extinction vector the least fixed point, no path space. A killed child contributes
  the factor `1` (it never prevents finishing).
* Finitely many offspring types, each with finitely many children (`c p : ℤ →₀ ℕ`): bounded
  offspring and bounded displacements.
* Nondegeneracy is a property of the total number of children, as for a single-type process.

## Scope

* One particle type per position (no further types); position-independent offspring above zero;
  killing exactly below zero.
* The hypothesis "a step up or no step down" of the criterion cannot be dropped:
  `Counterexample.KilledBranchingWalk.iInf_le_one_and_extinctionVector_eq_zero` (children at `0`
  and `-1`) has `mp_min ≤ 1` and never dies. Nondegeneracy cannot be dropped at `mp_min = 1`
  either: `Counterexample.KilledBranchingWalk.stepGenFun_one_and_extinctionVector_stepUp_eq_zero`
  (one child a step above) never dies.
* No rate of extinction or of growth, and no law of the population, is given.

## References

J. D. Biggins, B. D. Lubachevsky, A. Shwartz, A. Weiss, *A branching random walk with a barrier*,
Ann. Appl. Probab. 1 (1991); T. E. Harris, *The Theory of Branching Processes*, Springer 1963.

## Tags

branching random walk, killed, barrier, extinction, survival, Galton–Watson
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology NonnegKernel

/-! ## Two elementary product inequalities -/

/-- **Weierstrass's product inequality** with multiplicities:
`Π_j (1 - y_j)^{k_j} ≥ 1 - Σ_j k_j y_j` for `0 ≤ y_j ≤ 1`. -/
theorem Finset.one_sub_sum_le_prod_one_sub_pow {κ : Type*} (s : Finset κ) (y : κ → ℝ)
    (k : κ → ℕ) (hy : ∀ j ∈ s, 0 ≤ y j ∧ y j ≤ 1) :
    1 - ∑ j ∈ s, (k j : ℝ) * y j ≤ ∏ j ∈ s, (1 - y j) ^ k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hyx := hy x (Finset.mem_insert_self x s)
    have ih' := ih fun j hj => hy j (Finset.mem_insert_of_mem hj)
    have hP0 : 0 ≤ ∏ j ∈ s, (1 - y j) ^ k j :=
      Finset.prod_nonneg fun j hj => pow_nonneg (by linarith [(hy j
        (Finset.mem_insert_of_mem hj)).2]) _
    have hP1 : ∏ j ∈ s, (1 - y j) ^ k j ≤ 1 :=
      Finset.prod_le_one (fun j hj => pow_nonneg (by linarith [(hy j
        (Finset.mem_insert_of_mem hj)).2]) _) fun j hj => pow_le_one₀ (by linarith [(hy j
          (Finset.mem_insert_of_mem hj)).2]) (by linarith [(hy j (Finset.mem_insert_of_mem hj)).1])
    have hX0 : 0 ≤ (1 - y x) ^ k x := pow_nonneg (by linarith) _
    have hX1 : (1 - y x) ^ k x ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hbern : 1 - (k x : ℝ) * y x ≤ (1 - y x) ^ k x := by
      have := one_add_mul_le_pow (a := -y x) (by linarith) (k x)
      simpa [sub_eq_add_neg, mul_neg] using this
    nlinarith [mul_nonneg (sub_nonneg.2 hX1) (sub_nonneg.2 hP1)]

/-- **The second-order product bound**: `Π_j (1 - y_j)^{k_j} ≤ 1 - U + U²` with
`U = Σ_j k_j y_j ≤ 1`, for `0 ≤ y_j ≤ 1`. -/
theorem Finset.prod_one_sub_pow_le {κ : Type*} (s : Finset κ) (y : κ → ℝ) (k : κ → ℕ)
    (hy : ∀ j ∈ s, 0 ≤ y j ∧ y j ≤ 1) (hU : ∑ j ∈ s, (k j : ℝ) * y j ≤ 1) :
    ∏ j ∈ s, (1 - y j) ^ k j ≤
      1 - ∑ j ∈ s, (k j : ℝ) * y j + (∑ j ∈ s, (k j : ℝ) * y j) ^ 2 := by
  set U := ∑ j ∈ s, (k j : ℝ) * y j
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hy j hj).1
  have h1 : ∏ j ∈ s, (1 - y j) ^ k j ≤ Real.exp (-U) := by
    rw [show -U = ∑ j ∈ s, -((k j : ℝ) * y j) by simp [U], Real.exp_sum]
    refine Finset.prod_le_prod (fun j hj => pow_nonneg (by linarith [(hy j hj).2]) _)
      fun j hj => ?_
    rw [show -((k j : ℝ) * y j) = (k j : ℝ) * (-y j) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [(hy j hj).2]) (by
      linarith [Real.add_one_le_exp (-y j)]) _
  have h2 : Real.exp (-U) ≤ 1 - U + U ^ 2 := by
    have := Real.norm_exp_sub_one_sub_id_le (x := -U) (by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hU0]; exact hU)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hU0] at this
    have := (abs_le.1 this).2
    nlinarith
  exact h1.trans h2

namespace KilledBranchingWalk

variable {P : Type*} [Fintype P] (w : P → ℝ≥0) (c : P → ℤ →₀ ℕ)

/-! ## The objects -/

/-- A function on the positions read on `ℤ`, with value `1` below zero: a child sent below zero
is killed, and a killed child never prevents finishing. -/
def extendOne (s : ℕ → ℝ≥0∞) (l : ℤ) : ℝ≥0∞ := if 0 ≤ l then s l.toNat else 1

/-- The **tree system** of the branching walk on `ℕ` killed below zero: a particle at `n` picks
an offspring type `p` with probability `w p` and has `c p j` children at `n + j`, the children
below zero being killed. Coordinate `n` of `s ↦ (n ↦ Σ_p w_p Π_j s(n + j)^{c_p(j)})` is the
generating function of the offspring of a particle at `n`. -/
def generatingMap : (ℕ → ℝ≥0∞) →o (ℕ → ℝ≥0∞) where
  toFun s n := ∑ p, (w p : ℝ≥0∞) * (c p).prod fun j k => extendOne s (n + j) ^ k
  monotone' s t h n := Finset.sum_le_sum fun p _ => by
    refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun j _ => pow_le_pow_left' ?_ _)
    unfold extendOne; split_ifs
    · exact h _
    · exact le_rfl

/-- The **extinction vector** of the killed branching walk: the least fixed point of its tree
system, the probability that the line of a particle at `n` dies out. -/
def extinctionVector : ℕ → ℝ≥0∞ := OrderHom.lfp (generatingMap w c)

/-- The **mean step measure** `j ↦ Σ_p w_p c_p(j)`: the mean number of children at displacement
`j`; its half-line kernel is the mean kernel of the killed branching walk. -/
def meanStep : ℤ →₀ ℝ≥0 := ∑ p, w p • (c p).mapRange (fun k : ℕ => (k : ℝ≥0)) Nat.cast_zero

theorem meanStep_apply (j : ℤ) : meanStep w c j = ∑ p, w p * (c p j : ℝ≥0) := by
  simp [meanStep, Finsupp.finsetSum_apply]

theorem generatingMap_apply (s : ℕ → ℝ≥0∞) (n : ℕ) :
    generatingMap w c s n = ∑ p, (w p : ℝ≥0∞) * ∏ j ∈ (c p).support, extendOne s (n + j) ^ c p j :=
  rfl

theorem generatingMap_one (hw : ∑ p, w p = 1) : generatingMap w c 1 = 1 := by
  funext n
  simp only [generatingMap_apply, extendOne, Pi.one_apply, ite_self, one_pow,
    Finset.prod_const_one, mul_one]
  exact_mod_cast hw

theorem extinctionVector_le_one (hw : ∑ p, w p = 1) : extinctionVector w c ≤ 1 :=
  OrderHom.lfp_le _ (generatingMap_one w c hw).le

/-- The linearisation of the tree system is the mean kernel: summing the counts of children at
each displacement against the weights gives the mean step measure. -/
theorem sum_mul_sum_eq_sum_meanStep (y : ℤ → ℝ) :
    ∑ p, (w p : ℝ) * ∑ j ∈ (c p).support, (c p j : ℝ) * y j =
      ∑ j ∈ (meanStep w c).support, (meanStep w c j : ℝ) * y j := by
  classical
  set U := Finset.univ.biUnion fun p => (c p).support
  have hL : ∀ p, ∑ j ∈ (c p).support, (c p j : ℝ) * y j = ∑ j ∈ U, (c p j : ℝ) * y j :=
    fun p => Finset.sum_subset (fun j hj => Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, hj⟩)
      fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj]; simp
  have hR : ∑ j ∈ (meanStep w c).support, (meanStep w c j : ℝ) * y j =
      ∑ j ∈ U, (meanStep w c j : ℝ) * y j := by
    refine Finset.sum_subset (fun j hj => ?_) fun j _ hj => by
      rw [Finsupp.notMem_support_iff.1 hj]; simp
    rw [Finsupp.mem_support_iff, meanStep_apply] at hj
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _,
      Finsupp.mem_support_iff.2 fun h => hp (by simp [h])⟩
  simp_rw [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [meanStep_apply, NNReal.coe_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by push_cast; ring

/-! ## The tree system on real functions -/

/-- A real function on the positions read on `ℤ`, with value `1` below zero. -/
def extendOneReal (σ : ℕ → ℝ) (l : ℤ) : ℝ := if 0 ≤ l then σ l.toNat else 1

/-- The tree system acting on real functions: `σ ↦ (n ↦ Σ_p w_p Π_j σ(n + j)^{c_p(j)})`, with
`σ` read as `1` below zero. On functions with values in `[0, 1]` it is the tree system
`KilledBranchingWalk.generatingMap` (`KilledBranchingWalk.generatingMap_ofReal`). -/
def realGeneratingMap (σ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p, (w p : ℝ) * ∏ j ∈ (c p).support, extendOneReal σ (n + j) ^ c p j

variable {w c}

theorem extendOneReal_mem_Icc {σ : ℕ → ℝ} (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) (l : ℤ) :
    extendOneReal σ l ∈ Set.Icc (0 : ℝ) 1 := by
  unfold extendOneReal; split_ifs
  · exact hσ _
  · exact ⟨zero_le_one, le_rfl⟩

theorem realGeneratingMap_mem_Icc (hw : ∑ p, w p = 1) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    realGeneratingMap w c σ n ∈ Set.Icc (0 : ℝ) 1 := by
  have hprod : ∀ p, ∏ j ∈ (c p).support, extendOneReal σ (n + j) ^ c p j ∈ Set.Icc (0 : ℝ) 1 :=
    fun p => ⟨Finset.prod_nonneg fun j _ => pow_nonneg (extendOneReal_mem_Icc hσ _).1 _,
      Finset.prod_le_one (fun j _ => pow_nonneg (extendOneReal_mem_Icc hσ _).1 _)
        fun j _ => pow_le_one₀ (extendOneReal_mem_Icc hσ _).1 (extendOneReal_mem_Icc hσ _).2⟩
  have hw' : ∑ p, (w p : ℝ) = 1 := by exact_mod_cast hw
  refine ⟨Finset.sum_nonneg fun p _ => mul_nonneg (NNReal.coe_nonneg _) (hprod p).1, ?_⟩
  calc realGeneratingMap w c σ n ≤ ∑ p, (w p : ℝ) * 1 :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hprod p).2 (NNReal.coe_nonneg _)
    _ = 1 := by simp [hw']

theorem generatingMap_ofReal {σ : ℕ → ℝ} (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) :
    generatingMap w c (fun n => ENNReal.ofReal (σ n)) =
      fun n => ENNReal.ofReal (realGeneratingMap w c σ n) := by
  funext n
  rw [generatingMap_apply, realGeneratingMap, ENNReal.ofReal_sum_of_nonneg fun p _ =>
    mul_nonneg (NNReal.coe_nonneg _) (Finset.prod_nonneg fun j _ =>
      pow_nonneg (extendOneReal_mem_Icc hσ _).1 _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_prod_of_nonneg fun j _ => pow_nonneg (extendOneReal_mem_Icc hσ _).1 _]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (extendOneReal_mem_Icc hσ _).1]
  unfold extendOne extendOneReal
  split_ifs <;> simp

/-- The iterates of the real tree system from a function with values in `[0, 1]` have values in
`[0, 1]`, for offspring probabilities that sum to one. -/
theorem iterate_realGeneratingMap_mem_Icc (hw : ∑ p, w p = 1) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) (m n : ℕ) :
    (realGeneratingMap w c)^[m] σ n ∈ Set.Icc (0 : ℝ) 1 := by
  induction m generalizing n with
  | zero => exact hσ n
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact realGeneratingMap_mem_Icc hw ih n

theorem iterate_generatingMap_ofReal (hw : ∑ p, w p = 1) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    (generatingMap w c)^[m] (fun n => ENNReal.ofReal (σ n)) =
      fun n => ENNReal.ofReal ((realGeneratingMap w c)^[m] σ n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih,
      generatingMap_ofReal (iterate_realGeneratingMap_mem_Icc hw hσ m),
      Function.iterate_succ_apply']

/-- **The tree system lies above its linearisation**: `1 - Σ_j a_j (1 - σ(n + j)) ≤ (Tσ)(n)`, `a`
the mean step measure. Here the offspring probabilities sum to one and `σ` takes values in `[0, 1]`.
-/
theorem one_sub_sum_le_realGeneratingMap (hw : ∑ p, w p = 1) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    1 - ∑ j ∈ (meanStep w c).support, (meanStep w c j : ℝ) * (1 - extendOneReal σ (n + j)) ≤
      realGeneratingMap w c σ n := by
  rw [← sum_mul_sum_eq_sum_meanStep w c (fun j => 1 - extendOneReal σ (n + j))]
  have hw' : ∑ p, (w p : ℝ) = 1 := by exact_mod_cast hw
  have hp : ∀ p, 1 - ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j)) ≤
      ∏ j ∈ (c p).support, extendOneReal σ (n + j) ^ c p j := fun p => by
    have := Finset.one_sub_sum_le_prod_one_sub_pow (c p).support
      (fun j => 1 - extendOneReal σ (n + j)) (c p) fun j _ =>
        ⟨by linarith [(extendOneReal_mem_Icc hσ (n + j)).2],
          by linarith [(extendOneReal_mem_Icc hσ (n + j)).1]⟩
    simpa using this
  calc 1 - ∑ p, (w p : ℝ) * ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j))
      = ∑ p, (w p : ℝ) * (1 - ∑ j ∈ (c p).support,
          (c p j : ℝ) * (1 - extendOneReal σ (n + j))) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw']
    _ ≤ realGeneratingMap w c σ n :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (NNReal.coe_nonneg _)

/-- **The second-order bound on the tree system**: if `1 - σ ≤ X` and `B X ≤ 1`, `B` the total
number of children over the offspring types, then `(Tσ)(n) ≤ 1 - Σ_j a_j (1 - σ(n + j)) + (B X)²`.
Here the offspring probabilities sum to one and `σ` takes values in `[0, 1]`. -/
theorem realGeneratingMap_le (hw : ∑ p, w p = 1) {σ : ℕ → ℝ}
    (hσ : ∀ n, σ n ∈ Set.Icc (0 : ℝ) 1) {X : ℝ} (hX : ∀ n, 1 - σ n ≤ X)
    (hBX : (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ) * X ≤ 1) (n : ℕ) :
    realGeneratingMap w c σ n ≤
      1 - ∑ j ∈ (meanStep w c).support, (meanStep w c j : ℝ) * (1 - extendOneReal σ (n + j)) +
        ((∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ) * X) ^ 2 := by
  set B : ℝ := (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ)
  rw [← sum_mul_sum_eq_sum_meanStep w c (fun j => 1 - extendOneReal σ (n + j))]
  have hw' : ∑ p, (w p : ℝ) = 1 := by exact_mod_cast hw
  have hX0 : 0 ≤ X := le_trans (by linarith [(hσ 0).2]) (hX 0)
  have hy : ∀ j, 1 - extendOneReal σ (n + j) ∈ Set.Icc (0 : ℝ) X := fun j => by
    unfold extendOneReal; split_ifs
    · exact ⟨by linarith [(hσ ((n : ℤ) + j).toNat).2], hX _⟩
    · simp [hX0]
  have hU : ∀ p, ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j)) ∈
      Set.Icc (0 : ℝ) (B * X) := fun p => by
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hy j).1, ?_⟩
    calc ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j))
        ≤ ∑ j ∈ (c p).support, (c p j : ℝ) * X :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).2 (Nat.cast_nonneg _)
      _ = (((c p).sum fun _ k => k : ℕ) : ℝ) * X := by
          rw [← Finset.sum_mul, Finsupp.sum]; push_cast; rfl
      _ ≤ B * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          simp only [B]
          exact_mod_cast Finset.single_le_sum (f := fun p => (c p).sum fun _ k => k)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have hp : ∀ p, ∏ j ∈ (c p).support, extendOneReal σ (n + j) ^ c p j ≤
      1 - ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j)) + (B * X) ^ 2 :=
    fun p => by
      have h1 := Finset.prod_one_sub_pow_le (c p).support
        (fun j => 1 - extendOneReal σ (n + j)) (c p)
        (fun j _ => ⟨(hy j).1, by linarith [(extendOneReal_mem_Icc hσ (n + j)).1]⟩)
        ((hU p).2.trans hBX)
      simp only [sub_sub_cancel] at h1
      have h2 := hU p
      nlinarith [h2.1, h2.2]
  calc realGeneratingMap w c σ n
      ≤ ∑ p, (w p : ℝ) * (1 - ∑ j ∈ (c p).support, (c p j : ℝ) * (1 - extendOneReal σ (n + j))
          + (B * X) ^ 2) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (NNReal.coe_nonneg _)
    _ = _ := by
        simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw', one_mul]

/-! ## The first-moment bound -/

/-- **The first-moment bound**: the probability `1 - q(i)` that the line of a particle at `i`
survives is at most the expected number `(M^n 𝟙)(i)` of its descendants at generation `n`, for every
`n`, `M` the mean kernel. Here the offspring probabilities sum to one. -/
theorem one_le_extinctionVector_add (hw : ∑ p, w p = 1) (n i : ℕ) :
    1 ≤ extinctionVector w c i +
      (halfLineKernel (meanStep w c) ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i := by
  set M := halfLineKernel (meanStep w c)
  set σ : ℕ → ℕ → ℝ := fun m => (realGeneratingMap w c)^[m] fun _ => 0
  have h0 : ∀ _ : ℕ, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hmem : ∀ m n, σ m n ∈ Set.Icc (0 : ℝ) 1 := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro n
      simp only [σ, Function.iterate_succ_apply']
      exact realGeneratingMap_mem_Icc hw ih n
  have key : ∀ m k, ENNReal.ofReal (1 - σ m k) ≤ (M ^ m • fun _ : ℕ => (1 : ℝ≥0∞)) k := by
    intro m
    induction m with
    | zero => intro k; simp [σ]
    | succ m ih =>
      intro k
      rw [(pow_succ_smul M m _).2]
      set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then (M ^ m • fun _ : ℕ => (1 : ℝ≥0∞)) l.toNat else 0
      have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
      have hFn : (fun l : ℕ => F l) = M ^ m • fun _ : ℕ => (1 : ℝ≥0∞) :=
        funext fun l => by simp [F]
      rw [← hFn, smul_halfLineKernel_apply _ hF]
      have hlin := one_sub_sum_le_realGeneratingMap (c := c) hw (hmem m) k
      have hσ : σ (m + 1) k = realGeneratingMap w c (σ m) k := by
        simp only [σ, Function.iterate_succ_apply']
      rw [hσ]
      refine (ENNReal.ofReal_le_ofReal (by linarith : 1 - realGeneratingMap w c (σ m) k ≤
        ∑ j ∈ (meanStep w c).support, (meanStep w c j : ℝ) *
          (1 - extendOneReal (σ m) (k + j)))).trans
        ((ENNReal.ofReal_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      gcongr
      simp only [F, extendOneReal]
      split_ifs with hkj
      · exact ih _
      · simp
  have hq : ENNReal.ofReal (σ n i) ≤ extinctionVector w c i := by
    have := OrderHom.iterate_bot_le_lfp (generatingMap w c) n i
    have hbot : (⊥ : ℕ → ℝ≥0∞) = fun k => ENNReal.ofReal ((fun _ : ℕ => (0 : ℝ)) k) := by
      funext k; simp
    rw [hbot, iterate_generatingMap_ofReal hw h0] at this
    exact this
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (σ n i) + ENNReal.ofReal (1 - σ n i) := by
        rw [← ENNReal.ofReal_add (hmem n i).1 (by linarith [(hmem n i).2])]; simp
    _ ≤ _ := add_le_add hq (key n i)

/-! ## Extinction -/

/-- **A mean below one at some `z ≥ 1` kills every line**: if `mp(z) < 1` for some `z ≥ 1` (`mp` the
step generating function of the mean step measure), the extinction vector is `1`. Here the offspring
probabilities sum to one. -/
theorem extinctionVector_eq_one_of_stepGenFun_lt_one (hw : ∑ p, w p = 1) {z : ℝ} (hz : 1 ≤ z)
    (hlt : stepGenFun (meanStep w c) z < 1) : extinctionVector w c = 1 := by
  funext i
  refine le_antisymm (extinctionVector_le_one w c hw i) ?_
  set M := halfLineKernel (meanStep w c)
  set r := ENNReal.ofReal (stepGenFun (meanStep w c) z)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hbd : ∀ n, (M ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i ≤ r ^ n * expTest z i := fun n => by
    refine le_trans (smul_mono_right _ (fun k => ?_) i) (pow_smul_expTest_le _ hz0 n i)
    rw [expTest_natCast, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hz)
  have hr : r < 1 := ENNReal.ofReal_lt_one.2 hlt
  have hlim : Tendsto (fun n => extinctionVector w c i + r ^ n * expTest z i) atTop
      (𝓝 (extinctionVector w c i + 0 * expTest z i)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (by rw [expTest_natCast]; exact ENNReal.ofReal_ne_top)))
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim fun n =>
    (one_le_extinctionVector_add hw n i).trans (add_le_add le_rfl (hbd n))

/-- **A zero of the drift at `z ≥ 1` with `mp(z) ≤ 1` kills every line**, when the step measure has
a step down: the walk tilted by `z^j` is driftless, and a driftless walk killed below zero is killed
almost surely (`NonnegKernel.harmonicPart_halfLineKernel_one_eq_zero`). Here the offspring
probabilities sum to one and `mp` is the step generating function of the mean step measure. -/
theorem extinctionVector_eq_one_of_stepDrift_eq_zero (hw : ∑ p, w p = 1) {z : ℝ} (hz : 1 ≤ z)
    (hφ : stepGenFun (meanStep w c) z ≤ 1) (hcrit : stepDrift (meanStep w c) z = 0) {d : ℕ}
    (hd : 0 < d) (had : meanStep w c (-(d : ℤ)) ≠ 0) : extinctionVector w c = 1 := by
  funext i
  refine le_antisymm (extinctionVector_le_one w c hw i) ?_
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  set b := stepTilt (meanStep w c) z
  have hbd : b (-(d : ℤ)) ≠ 0 := by
    rw [stepTilt_apply]
    exact mul_ne_zero had (by simpa using zpow_pos hz0 (-(d : ℤ)))
  have hdead := harmonicPart_halfLineKernel_one_eq_zero
    (by rw [stepGenFun_stepTilt_one _ hz0]; exact hφ)
    (by rw [stepDrift_stepTilt_one _ hz0, hcrit]) hd hbd
  have hinf : ⨅ n, (halfLineKernel b ^ n • (1 : ℕ → ℝ≥0∞)) i = 0 := by
    have := congrFun hdead i
    rw [harmonicPart, iInf_apply] at this
    exact this
  set e := ENNReal.ofReal (z ^ i)
  have he0 : e ≠ 0 := by simpa [e] using pow_pos hz0 i
  have hle : 1 ≤ ⨅ n, (extinctionVector w c i + e * (halfLineKernel b ^ n • (1 : ℕ → ℝ≥0∞)) i) :=
    le_iInf fun n => (one_le_extinctionVector_add hw n i).trans
      (add_le_add le_rfl (pow_halfLineKernel_smul_one_le_stepTilt _ hz n i))
  rwa [← ENNReal.add_iInf, ← ENNReal.mul_iInf_of_ne he0 ENNReal.ofReal_ne_top, hinf, mul_zero,
    add_zero] at hle

variable (w c) in
/-- The offspring-count law of the walk: the probability that a particle has `k` children. -/
def countLaw (k : ℕ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => ((c p).sum fun _ m => m) = k), (w p : ℝ)

/-- **A critical walk whose total offspring is nondegenerate dies**: if the mean total number of
children is one (`mp(1) = 1`) and some offspring type of positive probability has a number of
children other than one, every line dies out, by comparison with the Galton–Watson process of the
total population. Here the offspring probabilities sum to one. -/
theorem extinctionVector_eq_one_of_stepGenFun_one_eq_one (hw : ∑ p, w p = 1)
    (hA : stepGenFun (meanStep w c) 1 = 1)
    (hnd : ∃ p, w p ≠ 0 ∧ ((c p).sum fun _ k => k) ≠ 1) : extinctionVector w c = 1 := by
  classical
  set N : P → ℕ := fun p => (c p).sum fun _ k => k
  set pk : ℕ → ℝ := countLaw w c
  set S : Finset ℕ := Finset.univ.image N
  have hpk0 : ∀ k, 0 ≤ pk k := fun k => Finset.sum_nonneg fun p _ => NNReal.coe_nonneg _
  have hpkS : ∀ k ∉ S, pk k = 0 := fun k hk => by
    refine Finset.sum_eq_zero fun p hp => ?_
    exact absurd (Finset.mem_image.2 ⟨p, Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩) hk
  have hw' : ∑ p, (w p : ℝ) = 1 := by exact_mod_cast hw
  have hfib : ∀ g : ℕ → ℝ, ∑ k ∈ S, g k * pk k = ∑ p, g (N p) * (w p : ℝ) := fun g => by
    simp only [pk, countLaw, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := N)
      (fun p _ => Finset.mem_image_of_mem N (Finset.mem_univ p))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2]
  have hp1 : HasSum pk 1 := by
    have : HasSum pk (∑ k ∈ S, pk k) := hasSum_sum_of_ne_finset_zero hpkS
    rwa [show ∑ k ∈ S, pk k = 1 by simpa [hw'] using hfib (fun _ => 1)] at this
  have hmean : HasSum (fun k : ℕ => (k : ℝ) * pk k) 1 := by
    have : HasSum (fun k : ℕ => (k : ℝ) * pk k) (∑ k ∈ S, (k : ℝ) * pk k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by simp [hpkS k hk]
    convert this using 1
    rw [hfib (fun k => (k : ℝ)), ← hA, stepGenFun_one]
    have h := sum_mul_sum_eq_sum_meanStep w c (fun _ => 1)
    simp only [mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [N, Finsupp.sum]; push_cast; ring
  have hpk1 : pk 1 ≠ 1 := by
    obtain ⟨p, hp0, hp1⟩ := hnd
    intro h
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => N p = 1)
      (fun p => (w p : ℝ))
    rw [hw'] at hsplit
    have h0 : ∑ q ∈ Finset.univ.filter (fun q => ¬ N q = 1), (w q : ℝ) = 0 := by
      have : pk 1 = ∑ q ∈ Finset.univ.filter (fun q => N q = 1), (w q : ℝ) := rfl
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => NNReal.coe_nonneg (w q)).1 h0 p
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1⟩)
    exact hp0 (by exact_mod_cast this)
  have hext := GaltonWatson.extinctionProb_eq_one hpk0 hp1 hmean le_rfl hpk1
  -- the generating function of the total offspring
  have hgen : ∀ t : ℝ, GaltonWatson.genFun pk t = ∑ p, (w p : ℝ) * t ^ N p := fun t => by
    rw [GaltonWatson.genFun, tsum_eq_sum (s := S) fun k hk => by simp [hpkS k hk]]
    rw [show ∑ k ∈ S, pk k * t ^ k = ∑ k ∈ S, t ^ k * pk k from
      Finset.sum_congr rfl fun k _ => mul_comm _ _, hfib (fun k => t ^ k)]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  -- the iterates from zero dominate those of the total population
  have hmemI := GaltonWatson.iterate_genFun_zero_mem_Icc hpk0 hp1
  have hdom : ∀ m i, ENNReal.ofReal ((GaltonWatson.genFun pk)^[m] 0) ≤
      (generatingMap w c)^[m] ⊥ i := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      set t := (GaltonWatson.genFun pk)^[m] 0
      have ht := hmemI m
      have hconst : ∀ _ : ℕ, t ∈ Set.Icc (0 : ℝ) 1 := fun _ => ht
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine le_trans ?_ ((generatingMap w c).monotone (fun k => ih k) i)
      rw [generatingMap_ofReal (σ := fun _ => t) hconst]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgen, realGeneratingMap]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
      rw [show t ^ N p = ∏ j ∈ (c p).support, t ^ c p j by
        rw [Finset.prod_pow_eq_pow_sum]; rfl]
      refine Finset.prod_le_prod (fun j _ => pow_nonneg ht.1 _) fun j _ => ?_
      refine pow_le_pow_left₀ ht.1 ?_ _
      unfold extendOneReal; split_ifs
      · exact le_rfl
      · exact ht.2
  funext i
  refine le_antisymm (extinctionVector_le_one w c hw i) ?_
  have hlim := ENNReal.tendsto_ofReal (GaltonWatson.tendsto_iterate_genFun_zero hpk0 hp1)
  rw [hext, ENNReal.ofReal_one] at hlim
  exact le_of_tendsto' hlim fun m =>
    (hdom m i).trans (OrderHom.iterate_bot_le_lfp (generatingMap w c) m i)

/-- **Every line dies when `mp(z) ≤ 1` for some `z ≥ 1`**, for a walk whose total offspring is
nondegenerate (some offspring type of positive probability has a number of children other than one).
Here the offspring probabilities sum to one and `mp` is the step generating function of the mean
step measure. -/
theorem extinctionVector_eq_one (hw : ∑ p, w p = 1)
    (hz : ∃ z : ℝ, 1 ≤ z ∧ stepGenFun (meanStep w c) z ≤ 1)
    (hnd : ∃ p, w p ≠ 0 ∧ ((c p).sum fun _ k => k) ≠ 1) : extinctionVector w c = 1 := by
  set a := meanStep w c
  by_cases hlt : ∃ z : ℝ, 1 ≤ z ∧ stepGenFun a z < 1
  · obtain ⟨z, hz1, hz⟩ := hlt
    exact extinctionVector_eq_one_of_stepGenFun_lt_one hw hz1 hz
  push Not at hlt
  obtain ⟨z, hz1, hzle⟩ := hz
  have hz0 : 0 < z := zero_lt_one.trans_le hz1
  have hφz : stepGenFun a z = 1 := le_antisymm hzle (hlt z hz1)
  have hA1 : 1 ≤ stepGenFun a 1 := hlt 1 le_rfl
  -- with no step down, the total mean is `mp(1) ≤ mp(z) = 1`
  have key : (∀ j : ℤ, j < 0 → a j = 0) → extinctionVector w c = 1 := fun hneg => by
    have : stepGenFun a 1 ≤ stepGenFun a z := by
      rw [stepGenFun_apply, stepGenFun_apply]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj0 : 0 ≤ j := by
        by_contra h
        exact Finsupp.mem_support_iff.1 hj (hneg j (not_le.1 h))
      rw [one_zpow, mul_one]
      exact le_mul_of_one_le_right (NNReal.coe_nonneg _) (one_le_zpow₀ hz1 hj0)
    exact extinctionVector_eq_one_of_stepGenFun_one_eq_one hw (le_antisymm (hφz ▸ this) hA1) hnd
  rcases steps_cases a with ⟨⟨u, hu, hau⟩, d, hd, had⟩ | hpos | hneg
  · obtain ⟨z0, hz00, hcrit⟩ := exists_stepDrift_eq_zero hu hd hau had
    have hzc := le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero hu hd hau had hz00 hcrit 0
    rcases le_or_gt 1 z0 with h1 | h1
    · have h := hzc.trans (convergenceNorm_halfLineKernel_le a hz0 0)
      rw [hφz] at h
      exact extinctionVector_eq_one_of_stepDrift_eq_zero hw h1
        ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h) hcrit hd had
    · have hφ : stepGenFun a z0 ≤ stepGenFun a 1 :=
        (ENNReal.ofReal_le_ofReal_iff (stepGenFun_nonneg a zero_le_one)).1
          (hzc.trans (convergenceNorm_halfLineKernel_le a zero_lt_one 0))
      have hrow := (ofReal_stepGenFun_one_le_rowGrowthRate hz00 h1 hφ 0).trans
        (rowGrowthRate_halfLineKernel_le a hz1 0)
      rw [hφz] at hrow
      exact extinctionVector_eq_one_of_stepGenFun_one_eq_one hw
        (le_antisymm ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hrow) hA1) hnd
  · -- no step up: then no step down either, since `mp` would decrease below one
    refine key fun j hj => ?_
    by_contra hne
    have ha0 : (1 : ℝ≥0∞) ≤ a 0 := by
      refine le_trans (le_iInf fun z' => ?_) (iInf_Ici_stepGenFun_le_of_forall_pos hpos)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hlt z' z'.2)
    have ha0r : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha0
    have h0mem : (0 : ℤ) ∈ a.support := Finsupp.mem_support_iff.2 fun h => by
      rw [h] at ha0r; norm_num at ha0r
    have hsub : ({0, j} : Finset ℤ) ⊆ a.support := by
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact h0mem
      · rw [Finset.mem_singleton.1 hl]; exact Finsupp.mem_support_iff.2 hne
    have hge : (a 0 : ℝ) + a j * z ^ j ≤ stepGenFun a z := by
      rw [stepGenFun_apply]
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun l => (a l : ℝ) * z ^ l) fun l _ _ => by positivity
      rwa [Finset.sum_pair (by omega), zpow_zero, mul_one] at this
    have hpos' : 0 < (a j : ℝ) * z ^ j :=
      mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hne)) (zpow_pos hz0 j)
    linarith
  · exact key hneg

/-- For `Λ ≥ 1`, a real `B` and a natural number `k` there is `ε ∈ (0, 1/2]` with
`B ε Λ^m ≤ 1` for every `m ≤ k` and `ε k B² Λ^(2k) ≤ 1`. -/
private theorem exists_pos_mul_pow_le_one (B : ℝ) {Λ : ℝ} (hΛ1 : 1 ≤ Λ) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ (∀ m ≤ k, B * (ε * Λ ^ m) ≤ 1) ∧
      ε * (k * B ^ 2 * Λ ^ (2 * k)) ≤ 1 := by
  set D : ℝ := 2 + |B| * Λ ^ k + k * B ^ 2 * Λ ^ (2 * k) with hDdef
  have h1 : 0 ≤ |B| * Λ ^ k := by positivity
  have h2 : 0 ≤ (k : ℝ) * B ^ 2 * Λ ^ (2 * k) := by positivity
  have hD2 : 2 ≤ D := by linarith
  have hεD : 1 / D * D = 1 := by field_simp
  refine ⟨1 / D, by positivity, by gcongr, fun m hm => ?_, ?_⟩
  · have h3 : B * Λ ^ m ≤ D := by
      have : B * Λ ^ m ≤ |B| * Λ ^ k :=
        mul_le_mul (le_abs_self B) (pow_le_pow_right₀ hΛ1 hm) (by positivity) (abs_nonneg B)
      linarith
    calc B * (1 / D * Λ ^ m) = 1 / D * (B * Λ ^ m) := by ring
      _ ≤ 1 / D * D := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := hεD
  · have h3 : (k : ℝ) * B ^ 2 * Λ ^ (2 * k) ≤ D := by linarith
    calc 1 / D * (k * B ^ 2 * Λ ^ (2 * k)) ≤ 1 / D * D :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 := hεD

/-- **The iterates of the tree system from the constant `1 - ε`**, `0 ≤ ε ≤ 1`. Let `Λ ≥ 1`
bound the total mean `mp(1)`, let `B` be the total number of children over the offspring types and
suppose `B ε Λ^i ≤ 1` for every `i < m`. Then the `m`th iterate `σ_m` satisfies
`1 - σ_m ≤ ε Λ^m` and `ε (M^m 𝟙) ≤ 1 - σ_m + ε² m B² Λ^(2m)` at every position, `M` the mean
kernel. -/
private theorem iterate_realGeneratingMap_const_bounds (hw : ∑ p, w p = 1) {ε Λ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hΛ1 : 1 ≤ Λ) (hAΛ : stepGenFun (meanStep w c) 1 ≤ Λ) (m : ℕ)
    (hεB : ∀ i < m, (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ) * (ε * Λ ^ i) ≤ 1) :
    (∀ n, 1 - (realGeneratingMap w c)^[m] (fun _ => 1 - ε) n ≤ ε * Λ ^ m) ∧
      ∀ n, ENNReal.ofReal ε * (halfLineKernel (meanStep w c) ^ m • fun _ : ℕ => (1 : ℝ≥0∞)) n ≤
        ENNReal.ofReal (1 - (realGeneratingMap w c)^[m] (fun _ => 1 - ε) n +
          ε ^ 2 * (m * (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ) ^ 2 * Λ ^ (2 * m))) := by
  set a := meanStep w c
  set M := halfLineKernel a
  set A := stepGenFun a 1
  set B : ℝ := (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ)
  have hconst : ∀ _ : ℕ, 1 - ε ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨by linarith, by linarith⟩
  set σ : ℕ → ℕ → ℝ := fun m => (realGeneratingMap w c)^[m] fun _ => 1 - ε
  have hmem : ∀ m n, σ m n ∈ Set.Icc (0 : ℝ) 1 := iterate_realGeneratingMap_mem_Icc hw hconst
  have hσs : ∀ m n, σ (m + 1) n = realGeneratingMap w c (σ m) n := fun m n => by
    simp only [σ, Function.iterate_succ_apply']
  have hsumA : ∑ j ∈ a.support, (a j : ℝ) = A := (stepGenFun_one a).symm
  change (∀ n, 1 - σ m n ≤ ε * Λ ^ m) ∧
    ∀ n, ENNReal.ofReal ε * (M ^ m • fun _ : ℕ => (1 : ℝ≥0∞)) n ≤
      ENNReal.ofReal (1 - σ m n + ε ^ 2 * (m * B ^ 2 * Λ ^ (2 * m)))
  induction m with
  | zero => exact ⟨fun n => by simp [σ], fun n => by simp [σ]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hεB i (by omega)
    set xt : ℤ → ℝ := fun l => 1 - extendOneReal (σ m) l
    have hxt : ∀ l, 0 ≤ xt l ∧ xt l ≤ ε * Λ ^ m := fun l => by
      simp only [xt, extendOneReal]
      split_ifs
      · exact ⟨by linarith [(hmem m (l.toNat)).2], h1 _⟩
      · exact ⟨by simp, by simp only [sub_self]; positivity⟩
    have hlin := fun n => one_sub_sum_le_realGeneratingMap (c := c) hw (hmem m) n
    have hup := fun n => realGeneratingMap_le (c := c) hw (hmem m) h1 (hεB m (by omega)) n
    refine ⟨fun n => ?_, fun n => ?_⟩
    · have hsum : ∑ j ∈ a.support, (a j : ℝ) * xt (n + j) ≤ A * (ε * Λ ^ m) := by
        rw [← hsumA, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hxt _).2 (NNReal.coe_nonneg _)
      have := hlin n
      rw [hσs]
      have hAΛ' : A * (ε * Λ ^ m) ≤ ε * Λ ^ (m + 1) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right hAΛ (by positivity : (0 : ℝ) ≤ ε * Λ ^ m)]
      simp only [xt] at hsum
      linarith
    · rw [(pow_succ_smul M m _).2]
      set F : ℤ → ℝ≥0∞ := fun l =>
        if 0 ≤ l then (M ^ m • fun _ : ℕ => (1 : ℝ≥0∞)) l.toNat else 0
      have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
      have hFn : (fun l : ℕ => F l) = M ^ m • fun _ : ℕ => (1 : ℝ≥0∞) :=
        funext fun l => by simp [F]
      rw [← hFn, smul_halfLineKernel_apply _ hF, Finset.mul_sum]
      set C : ℝ := ε ^ 2 * (m * B ^ 2 * Λ ^ (2 * m))
      have hC0 : 0 ≤ C := by positivity
      have hterm : ∀ j ∈ a.support, ENNReal.ofReal ε * ((a j : ℝ≥0∞) * F (n + j)) ≤
          ENNReal.ofReal ((a j : ℝ) * (xt (n + j) + C)) := fun j _ => by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          mul_left_comm]
        gcongr
        simp only [F, xt, extendOneReal]
        split_ifs
        · exact h2 _
        · simp
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (hxt _).1 hC0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Finset.sum_congr rfl fun j _ => mul_add (a j : ℝ) (xt (n + j)) C,
        Finset.sum_add_distrib, ← Finset.sum_mul, hsumA]
      have hup' := hup n
      rw [hσs]
      simp only [xt]
      have hmono : (B * (ε * Λ ^ m)) ^ 2 + A * C ≤
          ε ^ 2 * (((m + 1 : ℕ) : ℝ) * B ^ 2 * Λ ^ (2 * (m + 1))) := by
        simp only [C]
        have hΛm : Λ ^ (2 * m) ≤ Λ ^ (2 * (m + 1)) := pow_le_pow_right₀ hΛ1 (by omega)
        have hΛm' : Λ * Λ ^ (2 * m) ≤ Λ ^ (2 * (m + 1)) := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ, pow_succ]
          have hp : 0 ≤ Λ ^ (2 * m) * Λ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hΛ1 hp]
        have hAm : A * ((m : ℝ) * B ^ 2 * Λ ^ (2 * m)) ≤ (m : ℝ) * B ^ 2 * Λ ^ (2 * (m + 1)) := by
          have := mul_le_mul_of_nonneg_left hAΛ (by positivity :
            (0 : ℝ) ≤ (m : ℝ) * B ^ 2 * Λ ^ (2 * m))
          nlinarith [mul_le_mul_of_nonneg_left hΛm' (by positivity : (0 : ℝ) ≤ (m : ℝ) * B ^ 2)]
        push_cast
        have e1 : (B * (ε * Λ ^ m)) ^ 2 = ε ^ 2 * (B ^ 2 * Λ ^ (2 * m)) := by ring
        rw [e1]
        nlinarith [mul_le_mul_of_nonneg_left hΛm (by positivity : (0 : ℝ) ≤ ε ^ 2 * B ^ 2),
          mul_le_mul_of_nonneg_left hAm (sq_nonneg ε)]
      linarith

/-- **Survival when `inf_{z ≥ 1} mp(z) > 1`**: every line survives with positive probability,
`q(i) < 1` at every position `i`. Here the offspring probabilities sum to one and `mp` is the step
generating function of the mean step measure. -/
theorem extinctionVector_lt_one (hw : ∑ p, w p = 1)
    (h : 1 < ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun (meanStep w c) z)) (i : ℕ) :
    extinctionVector w c i < 1 := by
  set a := meanStep w c
  set M := halfLineKernel a
  -- some generation has mean at least two from position `0`
  obtain ⟨k, hk⟩ : ∃ k, 2 ≤ (M ^ k • fun _ : ℕ => (1 : ℝ≥0∞)) 0 := by
    by_contra hcon
    push Not at hcon
    have : rowGrowthRate M 0 ≤ 1 := by
      rw [rowGrowthRate_eq_coeffGrowthRate]
      refine PowerSeries.coeffGrowthRate_le_of_coeff_le_mul_pow (C := 2) (by simp) fun m => ?_
      rw [coeff_rowSumSeries, one_pow, mul_one]
      exact (hcon m).le
    rw [rowGrowthRate_halfLineKernel] at this
    exact absurd h (not_lt.2 this)
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hk
    · exact hk0
  have hR : ∀ n, 2 ≤ (M ^ k • fun _ : ℕ => (1 : ℝ≥0∞)) n := fun n =>
    hk.trans (by simpa using pow_halfLineKernel_smul_one_le_add a n k 0)
  -- the constants
  set Λ := max (stepGenFun a 1) 1
  have hΛ1 : 1 ≤ Λ := le_max_right _ _
  set B : ℝ := (∑ p, ((c p).sum fun _ k => k : ℕ) : ℝ)
  obtain ⟨ε, hε0, hε1, hεB, hεC⟩ := exists_pos_mul_pow_le_one B hΛ1 k
  -- the iterates of the real tree system from the constant `1 - ε`
  have hconst : ∀ _ : ℕ, 1 - ε ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨by linarith, by linarith⟩
  set σ : ℕ → ℕ → ℝ := fun m => (realGeneratingMap w c)^[m] fun _ => 1 - ε
  have hmem : ∀ m n, σ m n ∈ Set.Icc (0 : ℝ) 1 := iterate_realGeneratingMap_mem_Icc hw hconst
  -- at generation `k` the line is killed with probability at least `ε`
  obtain ⟨-, hk2⟩ := iterate_realGeneratingMap_const_bounds (c := c) hw hε0.le
    (hε1.trans (by norm_num)) hΛ1 (le_max_left _ 1) k fun i hi => hεB i hi.le
  have hσk : ∀ n, σ k n ≤ 1 - ε := fun n => by
    have h0 : ENNReal.ofReal ε * 2 ≤ ENNReal.ofReal ε * (M ^ k • fun _ : ℕ => (1 : ℝ≥0∞)) n := by
      gcongr; exact hR n
    have h1 := h0.trans (hk2 n)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul hε0.le] at h1
    have hpos : 0 ≤ 1 - σ k n + ε ^ 2 * (k * B ^ 2 * Λ ^ (2 * k)) := by
      have := (hmem k n).2; positivity
    have h2 := (ENNReal.ofReal_le_ofReal_iff hpos).1 h1
    have h3 : ε ^ 2 * (k * B ^ 2 * Λ ^ (2 * k)) ≤ ε := by
      calc ε ^ 2 * (k * B ^ 2 * Λ ^ (2 * k)) = ε * (ε * (k * B ^ 2 * Λ ^ (2 * k))) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hεC hε0.le
        _ = ε := mul_one ε
    linarith
  set s : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((fun _ : ℕ => 1 - ε) n)
  have hiter : (generatingMap w c)^[k] s ≤ s := by
    rw [iterate_generatingMap_ofReal hw hconst]
    exact fun n => ENNReal.ofReal_le_ofReal (hσk n)
  have hq := OrderHom.lfp_le_of_iterate_le (generatingMap w c) hk0 hiter i
  exact hq.trans_lt (ENNReal.ofReal_lt_one.2 (by linarith))

/-- **The extinction criterion**: for a walk whose total offspring is nondegenerate and whose mean
step measure has a step up or no step down, every line dies iff `inf_{z ≥ 1} mp(z) ≤ 1`. Here the
offspring probabilities sum to one and `mp` is the step generating function of the mean step
measure. -/
theorem extinctionVector_eq_one_iff (hw : ∑ p, w p = 1)
    (hnd : ∃ p, w p ≠ 0 ∧ ((c p).sum fun _ k => k) ≠ 1)
    (hatt : (∃ u : ℕ, 0 < u ∧ meanStep w c u ≠ 0) ∨ ∀ j : ℤ, j < 0 → meanStep w c j = 0) :
    extinctionVector w c = 1 ↔
      ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun (meanStep w c) z) ≤ 1 := by
  refine ⟨fun hq => ?_, fun h => ?_⟩
  · by_contra hlt
    have := extinctionVector_lt_one hw (not_le.1 hlt) 0
    rw [hq] at this
    exact lt_irrefl _ this
  · obtain ⟨z, hz1, hzeq⟩ := exists_ofReal_stepGenFun_eq_iInf_Ici hatt
    refine extinctionVector_eq_one hw ⟨z, hz1, ?_⟩ hnd
    rw [← hzeq, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h

/-- **The survival criterion**: for offspring probabilities summing to one, a nondegenerate total
offspring and a mean step measure with a step up or no step down, `mp` its step generating function,
some line survives with positive probability iff `inf_{z ≥ 1} mp(z) > 1`, and then every line does
(`KilledBranchingWalk.extinctionVector_lt_one`). -/
theorem exists_extinctionVector_lt_one_iff (hw : ∑ p, w p = 1)
    (hnd : ∃ p, w p ≠ 0 ∧ ((c p).sum fun _ k => k) ≠ 1)
    (hatt : (∃ u : ℕ, 0 < u ∧ meanStep w c u ≠ 0) ∨ ∀ j : ℤ, j < 0 → meanStep w c j = 0) :
    (∃ i, extinctionVector w c i < 1) ↔
      1 < ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun (meanStep w c) z) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun h => ⟨0, extinctionVector_lt_one hw h 0⟩⟩
  by_contra hle
  rw [(extinctionVector_eq_one_iff hw hnd hatt).2 (not_lt.1 hle)] at hi
  exact lt_irrefl _ hi

end KilledBranchingWalk
