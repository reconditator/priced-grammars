/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Subinvariant
public import PricedGrammars.Witness.CountableReturnClimbWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.Finishing

/-!
# Class D, whose conditioned law leaves it

`R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩ | ⟨R_0⟩` at `(pp_n/10, pp_n, 4/5 − 11pp_n/10, 1/5)`,
`s_n = (n+1)/(2(n+3))`, `pp_n = (4/5 − s_n)/(9/10)`. The mean matrix has `M(n, 0) = 1/5` and
`M(n, n+1) = m_n = 8/5 − s_n`, decreasing from `43/30` to `11/10`. The law is strictly positive
and irreducible, its productions have at most two references, `ε` has probability at least `1/30`,
and `R_0` is a hub at one step with `c′ = 1/5`. The first-return series at `R_0` stays below one at
`1/2` and exceeds one at `4/5`, so it meets one at `z* ∈ (1/2, 4/5)`: the kernel is R-positive and
the first-passage vector to `R_0` at `z*` is an eigenvector at `ρ_loc = 1/z*`, between `1/10` and
`1` (the climb from `R_n` is dominated by the climb from `R_0`). So the law is in class D, with
`ρ_pf ∈ (5/4, 2)`.

The constant `1/10` solves the tree system, and it is the least solution: `g = 1/10 − q` satisfies
`g(n) ≤ s_n g(n+1) + g(0)/5 ≤ (7/10) sup g`. The conditioned rows `Q(p|R)Π q^{c_p}/q(R)` then
have the mean matrix `M_fin(n, 0) = 1/5`, `M_fin(n, n+1) = s_n`, the return-and-climb kernel of
`PricedGrammars.CountableSkeleton.ReturnClimbWitness` at `r = 1/5`, `c = 1/2`: R-transient (its
first-return series is `4/5` at its radius `2`), with convergence norm `1/2` and no bounded Perron
vector.

## Main definitions

* `CountableSkeleton.ConditionedExitWitness.exitClimb` — the skeleton on `ℕ`.
* `CountableSkeleton.ConditionedExitWitness.finClimbMean`,
  `CountableSkeleton.ConditionedExitWitness.branchMass`,
  `CountableSkeleton.ConditionedExitWitness.climbStep` — `s_n`, `pp_n`, `m_n`.
* `CountableSkeleton.ConditionedExitWitness.exitRow`,
  `CountableSkeleton.ConditionedExitWitness.exitLaw` — the real rows and the law.
* `CountableSkeleton.ConditionedExitWitness.passMean` — the climb means `Π_{i<k} m_{n+i}`.
* `CountableSkeleton.ConditionedExitWitness.boundedPerronVector` — the bounded Perron vector.

## Main results

* `CountableSkeleton.ConditionedExitWitness.isClassD` — class D (from
  `CountableSkeleton.ConditionedExitWitness.isIrreducible_meanMatrix`,
  `CountableSkeleton.ConditionedExitWitness.refsBoundedBy_two`,
  `CountableSkeleton.ConditionedExitWitness.hasFinishingFloor`,
  `CountableSkeleton.ConditionedExitWitness.isHub`,
  `CountableSkeleton.ConditionedExitWitness.boundedPerronVector`).
* `CountableSkeleton.ConditionedExitWitness.inv_convergenceNorm_mem` — `1/ρ_loc ∈ (1/2, 4/5)`,
  the root of the first-return series, R-positive;
  `CountableSkeleton.ConditionedExitWitness.radius_mem` — `ρ_pf ∈ (5/4, 2)` for every bounded
  Perron vector.
* `CountableSkeleton.ConditionedExitWitness.extinctionVector_eq` — `q ≡ 1/10`.
* `CountableSkeleton.ConditionedExitWitness.meanMatrix_extinctionDualRows`, and
  `CountableSkeleton.ConditionedExitWitness.conditioned_isRTransient_and_noPerron`:
  the conditioned mean matrix, R-transient at every rule, first-return series `4/5` at `2`,
  no bounded Perron vector.
* `CountableSkeleton.ConditionedExitWitness.classD_not_closed_under_conditioning` — the
  conjunction.

## Modeling decisions

* The conditioned law is read through its rows `CountableSkeleton.extinctionDualRows`.
* The root of the first-return series is found by `PowerSeries.exists_evalENNReal_eq`; the
  eigenvector is `NonnegKernel.firstPassageVector` at the root
  (`NonnegKernel.IsIrreducible.smul_firstPassageVector_eq_iff`).

## Scope

`ρ_pf` and the range of `v^pf` are bracketed, not computed. The contraction of the conditioned
law in the sup norm is not stated here.

## Tags

witness, countable skeleton, class D, Perron vector, conditioned law, R-transient
-/

@[expose] public section

noncomputable section

open Filter Topology PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ConditionedExitWitness

/-- **The exit climb**: rule `n` is `R_n`, with the productions `ε`, `⟨R_{n+1}⟩⟨R_{n+1}⟩`,
`⟨R_{n+1}⟩` and `⟨R_0⟩`. -/
abbrev exitClimb : CountableSkeleton ℕ where
  Production _ := Fin 4
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n := ![0, Finsupp.single (n + 1) 2, Finsupp.single (n + 1) 1, Finsupp.single 0 1]

/-- `s_n = (n+1)/(2(n+3))`, the climb mean of the conditioned law. -/
def finClimbMean (n : ℕ) : ℝ := (n + 1) / (2 * (n + 3))

/-- `pp_n = (4/5 − s_n)/(9/10)`, the probability of the doubling production, `s_n = (n+1)/(2(n+3))`.
-/
def branchMass (n : ℕ) : ℝ := (4 / 5 - finClimbMean n) / (9 / 10)

/-- The climb mean `m_n = 8/5 − s_n` of the law `exitLaw`, `s_n = (n+1)/(2(n+3))`. -/
def climbStep (n : ℕ) : ℝ := 8 / 5 - finClimbMean n

theorem sixth_le_finClimbMean (n : ℕ) : 1 / 6 ≤ finClimbMean n := by
  unfold finClimbMean; rw [le_div_iff₀ (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem finClimbMean_lt_half (n : ℕ) : finClimbMean n < 1 / 2 := by
  unfold finClimbMean; rw [div_lt_iff₀ (by positivity)]; linarith

theorem finClimbMean_mono {n n' : ℕ} (h : n ≤ n') : finClimbMean n ≤ finClimbMean n' := by
  unfold finClimbMean
  have h' : (n : ℝ) ≤ n' := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem climbStep_le (n : ℕ) : climbStep n ≤ 43 / 30 := by
  unfold climbStep; linarith [sixth_le_finClimbMean n]

theorem climbStep_pos (n : ℕ) : 0 < climbStep n := by
  unfold climbStep; linarith [finClimbMean_lt_half n]

theorem climbStep_le_succ (n : ℕ) : climbStep n ≤ 11 / 10 * (1 + 1 / (n + 3)) := by
  unfold climbStep finClimbMean
  rw [show (8 / 5 : ℝ) - (n + 1) / (2 * (n + 3)) = 11 / 10 + 1 / (n + 3) by field_simp; ring]
  have : (0 : ℝ) ≤ 1 / (n + 3) := by positivity
  nlinarith

/-- The real row `(pp_n/10, pp_n, 4/5 − 11pp_n/10, 1/5)` of the exit climb at `R_n`, `pp_n` the
probability `branchMass n` of the doubling production. -/
def exitRow (n : ℕ) : Fin 4 → ℝ :=
  ![branchMass n / 10, branchMass n, 4 / 5 - 11 * branchMass n / 10, 1 / 5]

theorem branchMass_mem (n : ℕ) : 1 / 3 < branchMass n ∧ branchMass n ≤ 19 / 27 := by
  have h1 := sixth_le_finClimbMean n
  have h2 := finClimbMean_lt_half n
  unfold branchMass
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem exitRow_pos (n : ℕ) (p : Fin 4) : 0 < exitRow n p := by
  obtain ⟨h1, h2⟩ := branchMass_mem n
  fin_cases p
  · change (0 : ℝ) < branchMass n / 10; linarith
  · change (0 : ℝ) < branchMass n; linarith
  · change (0 : ℝ) < 4 / 5 - 11 * branchMass n / 10; linarith
  · change (0 : ℝ) < 1 / 5; norm_num

/-- **The law** of the exit climb, with the rows `exitRow`. -/
def exitLaw : exitClimb.ProperLaw where
  productionLaw n := PMF.ofFintype (fun p => ENNReal.ofReal (exitRow n p)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (exitRow_pos n p).le, Fin.sum_univ_four]
    change ENNReal.ofReal (branchMass n / 10 + branchMass n + (4 / 5 - 11 * branchMass n / 10) +
      1 / 5) = 1
    rw [← ENNReal.ofReal_one]
    congr 1
    ring)

theorem exitLaw_rows (n : ℕ) (p : Fin 4) : exitLaw.rows n p = ENNReal.ofReal (exitRow n p) := rfl

/-- **Every production has positive probability.** Here the law is `exitLaw` on the exit climb. -/
theorem isPositiveLaw_exitLaw : IsPositiveLaw exitLaw := fun n p =>
  ENNReal.ofReal_pos.2 (exitRow_pos n p)

/-- **At most two references per production.** Here the skeleton is the exit climb. -/
theorem refsBoundedBy_two : exitClimb.RefsBoundedBy 2 := by
  intro n p
  change ((![0, Finsupp.single (n + 1) 2, Finsupp.single (n + 1) 1, Finsupp.single 0 1] :
    Fin 4 → ℕ →₀ ℕ) p).degree ≤ 2
  fin_cases p <;> simp

theorem refs_zero (n : ℕ) : exitClimb.Refs n 0 := ⟨(3 : Fin 4), by simp⟩

theorem reach_zero (S : ℕ) : exitClimb.Reach 0 S := by
  induction S with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail ⟨(2 : Fin 4), by simp⟩

/-- **The mean matrix is irreducible.** Here the law is `exitLaw` on the exit climb. -/
theorem isIrreducible_meanMatrix : (exitClimb.meanMatrix exitLaw.rows).IsIrreducible :=
  (isIrreducible_meanMatrix_iff isPositiveLaw_exitLaw).2 fun R S =>
    Relation.TransGen.head' (refs_zero R) (reach_zero S)

/-- **A finishing floor**: `ε` has probability at least `1/30` at every rule. Here the law is
`exitLaw` on the exit climb. -/
theorem hasFinishingFloor : exitClimb.HasFinishingFloor exitLaw.rows := by
  refine ⟨1, ENNReal.ofReal (1 / 30), by simp, fun n => ?_⟩
  rw [heightMass_eq_iterate, Function.iterate_one, generatingMap_apply]
  refine le_trans ?_ (ENNReal.le_tsum (0 : Fin 4))
  change ENNReal.ofReal (1 / 30) ≤ ENNReal.ofReal (exitRow n 0) *
    (0 : ℕ →₀ ℕ).prod (fun S k => (0 : ℕ → ℝ≥0∞) S ^ k)
  rw [Finsupp.prod_zero_index, mul_one]
  refine ENNReal.ofReal_le_ofReal ?_
  change (1 / 30 : ℝ) ≤ branchMass n / 10
  linarith [(branchMass_mem n).1]

/-! ### The tree system and the mean matrix -/

theorem generatingMap_apply' (s : ℕ → ℝ≥0∞) (n : ℕ) :
    exitClimb.generatingMap exitLaw.rows s n =
      ENNReal.ofReal (branchMass n / 10) + ENNReal.ofReal (branchMass n) * s (n + 1) ^ 2 +
        ENNReal.ofReal (4 / 5 - 11 * branchMass n / 10) * s (n + 1) +
          ENNReal.ofReal (1 / 5) * s 0 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four]
  change ENNReal.ofReal (branchMass n / 10) * (0 : ℕ →₀ ℕ).prod (fun S k => s S ^ k) +
    ENNReal.ofReal (branchMass n) * (Finsupp.single (n + 1) 2).prod (fun S k => s S ^ k) +
    ENNReal.ofReal (4 / 5 - 11 * branchMass n / 10) *
      (Finsupp.single (n + 1) 1).prod (fun S k => s S ^ k) +
    ENNReal.ofReal (1 / 5) * (Finsupp.single 0 1).prod (fun S k => s S ^ k) = _
  rw [Finsupp.prod_zero_index, Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), mul_one, pow_one,
    pow_one]

theorem meanMatrix_smul_apply' (y : ℕ → ℝ≥0∞) (n : ℕ) :
    (exitClimb.meanMatrix exitLaw.rows • y) n =
      ENNReal.ofReal (climbStep n) * y (n + 1) + ENNReal.ofReal (1 / 5) * y 0 := by
  rw [meanMatrix_smul_apply, tsum_fintype, Fin.sum_univ_four]
  change ENNReal.ofReal (exitRow n 0) * ∑ S ∈ (0 : ℕ →₀ ℕ).support, _ +
    ENNReal.ofReal (branchMass n) * ∑ S ∈ (Finsupp.single (n + 1) 2).support,
      ((Finsupp.single (n + 1) 2 S : ℕ) : ℝ≥0∞) * y S +
    ENNReal.ofReal (4 / 5 - 11 * branchMass n / 10) * ∑ S ∈ (Finsupp.single (n + 1) 1).support,
      ((Finsupp.single (n + 1) 1 S : ℕ) : ℝ≥0∞) * y S +
    ENNReal.ofReal (1 / 5) * ∑ S ∈ (Finsupp.single 0 1).support,
      ((Finsupp.single 0 1 S : ℕ) : ℝ≥0∞) * y S = _
  simp only [Finsupp.support_zero, Finset.sum_empty, mul_zero, zero_add,
    Finsupp.support_single _ two_ne_zero, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hm : climbStep n = branchMass n * 2 + (4 / 5 - 11 * branchMass n / 10) := by
    unfold climbStep branchMass; ring
  obtain ⟨h1, h2⟩ := branchMass_mem n
  rw [hm, ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_ofNat, add_mul, mul_assoc]

theorem meanMatrix_eq_smul (i j : ℕ) :
    exitClimb.meanMatrix exitLaw.rows i j =
      (exitClimb.meanMatrix exitLaw.rows • fun x => if x = j then 1 else 0) i := by
  rw [NonnegKernel.smul_apply]
  simp

theorem meanMatrix_apply_zero (n : ℕ) :
    exitClimb.meanMatrix exitLaw.rows n 0 = ENNReal.ofReal (1 / 5) := by
  rw [meanMatrix_eq_smul, meanMatrix_smul_apply']
  simp

theorem meanMatrix_apply_succ (n j : ℕ) :
    exitClimb.meanMatrix exitLaw.rows n (j + 1) =
      if j = n then ENNReal.ofReal (climbStep n) else 0 := by
  rw [meanMatrix_eq_smul, meanMatrix_smul_apply']
  by_cases h : j = n
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **`R_0` is a hub at one step** with constant `1/5`: at every rule the mean number of references
to `R_0` is at least `1/5`. Here the law is `exitLaw` on the exit climb. -/
theorem isHub : exitClimb.IsHub exitLaw.rows 1 0 (ENNReal.ofReal (1 / 5)) := by
  rw [IsHub, NonnegKernel.isDoeblin_pure_iff]
  refine ⟨le_rfl, by simp, fun i => ?_⟩
  rw [pow_one, meanMatrix_apply_zero]

/-! ### The finishing probability is `1/10` -/

/-- **`1/10` solves the tree system** at every rule. Here the law is `exitLaw` on the exit climb. -/
theorem generatingMap_tenth :
    exitClimb.generatingMap exitLaw.rows (fun _ => ENNReal.ofReal (1 / 10)) =
      fun _ => ENNReal.ofReal (1 / 10) := by
  funext n
  obtain ⟨h1, h2⟩ := branchMass_mem n
  rw [generatingMap_apply', ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by nlinarith),
    ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
  congr 1
  ring

/-- **The finishing probability is `1/10` at every rule**: `1/10` solves the tree system, and it is
the least solution, since `g = 1/10 − q` satisfies `g(n) ≤ s_n g(n+1) + g(0)/5 ≤ (7/10) sup g`. Here
the law is `exitLaw` on the exit climb. -/
theorem extinctionVector_eq :
    exitClimb.extinctionVector exitLaw.rows = fun _ => ENNReal.ofReal (1 / 10) := by
  have hle : exitClimb.extinctionVector exitLaw.rows ≤ fun _ => ENNReal.ofReal (1 / 10) :=
    extinctionVector_le_of_generatingMap_le (le_of_eq generatingMap_tenth)
  have hfin : ∀ n, exitClimb.extinctionVector exitLaw.rows n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n)
  set q : ℕ → ℝ := fun n => (exitClimb.extinctionVector exitLaw.rows n).toReal with hq
  have hqe : ∀ n, exitClimb.extinctionVector exitLaw.rows n = ENNReal.ofReal (q n) := fun n =>
    (ENNReal.ofReal_toReal (hfin n)).symm
  have hq0 : ∀ n, 0 ≤ q n := fun n => ENNReal.toReal_nonneg
  have hq1 : ∀ n, q n ≤ 1 / 10 := fun n => by
    have := hle n
    rw [hqe] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 this
  have heq : ∀ n, q n = branchMass n / 10 + branchMass n * q (n + 1) ^ 2 +
      (4 / 5 - 11 * branchMass n / 10) * q (n + 1) + 1 / 5 * q 0 := by
    intro n
    obtain ⟨h1, h2⟩ := branchMass_mem n
    have h := congrFun (generatingMap_extinctionVector exitLaw.rows) n
    rw [generatingMap_apply', hqe, hqe, hqe, ← ENNReal.ofReal_pow (hq0 _),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by linarith) (by have := hq0 (n + 1); positivity),
      ← ENNReal.ofReal_add (by have := hq0 (n + 1); positivity)
        (mul_nonneg (by linarith) (hq0 _)),
      ← ENNReal.ofReal_add (by have := hq0 (n + 1); nlinarith) (by have := hq0 0; positivity),
      ENNReal.ofReal_eq_ofReal_iff (by have := hq0 (n + 1); have := hq0 0; nlinarith)
        (hq0 n)] at h
    exact h.symm
  set g : ℕ → ℝ := fun n => 1 / 10 - q n with hg
  have hg0 : ∀ n, 0 ≤ g n := fun n => by simp only [hg]; linarith [hq1 n]
  have hgb : BddAbove (Set.range g) := ⟨1 / 10, by
    rintro _ ⟨n, rfl⟩; simp only [hg]; linarith [hq0 n]⟩
  have hstep : ∀ n, g n ≤ finClimbMean n * g (n + 1) + g 0 / 5 := by
    intro n
    obtain ⟨h1, h2⟩ := branchMass_mem n
    have h := heq n
    have hs : finClimbMean n = 4 / 5 - 9 * branchMass n / 10 := by unfold branchMass; ring
    simp only [hg]
    rw [hs]
    nlinarith [hq0 (n + 1), hq1 (n + 1), mul_nonneg (by linarith : (0 : ℝ) ≤ branchMass n)
      (mul_nonneg (by linarith [hq1 (n + 1)] : (0 : ℝ) ≤ 1 / 10 - q (n + 1))
        (by linarith [hq1 (n + 1)] : (0 : ℝ) ≤ 1 / 10 - q (n + 1)))]
  set G := ⨆ n, g n with hG
  have hG0 : 0 ≤ G := (hg0 0).trans (le_ciSup hgb 0)
  have hGle : G ≤ 7 / 10 * G := by
    refine ciSup_le fun n => (hstep n).trans ?_
    have h1 := le_ciSup hgb (n + 1)
    have h2 := le_ciSup hgb 0
    have h3 := finClimbMean_lt_half n
    have h4 : 0 ≤ finClimbMean n := by linarith [sixth_le_finClimbMean n]
    nlinarith [hg0 (n + 1)]
  have hGz : G = 0 := by linarith
  funext n
  rw [hqe]
  congr 1
  have := le_ciSup hgb n
  rw [← hG, hGz] at this
  simp only [hg] at this
  linarith [hq1 n]

/-! ### The conditioned law -/

theorem extinctionDualRows_apply' (n : ℕ) (p : Fin 4) :
    exitClimb.extinctionDualRows exitLaw.rows n p =
      ENNReal.ofReal
        (![branchMass n, branchMass n / 10, 4 / 5 - 11 * branchMass n / 10, 1 / 5] p) := by
  obtain ⟨h1, h2⟩ := branchMass_mem n
  rw [extinctionDualRows_apply, extinctionVector_eq, exitLaw_rows]
  have hc : ENNReal.ofReal (1 / 10) ≠ 0 := by simp
  fin_cases p
  · change ENNReal.ofReal (branchMass n / 10) * (0 : ℕ →₀ ℕ).prod _ / _ = _
    rw [Finsupp.prod_zero_index, mul_one, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; simp
  · change ENNReal.ofReal (branchMass n) * (Finsupp.single (n + 1) 2).prod _ / _ = _
    rw [Finsupp.prod_single_index (by simp), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; simp; ring
  · change ENNReal.ofReal (4 / 5 - 11 * branchMass n / 10) * (Finsupp.single (n + 1) 1).prod _ /
      _ = _
    rw [Finsupp.prod_single_index (by simp), pow_one, ENNReal.mul_div_cancel_right hc
      ENNReal.ofReal_ne_top]
    rfl
  · change ENNReal.ofReal (1 / 5) * (Finsupp.single 0 1).prod _ / _ = _
    rw [Finsupp.prod_single_index (by simp), pow_one, ENNReal.mul_div_cancel_right hc
      ENNReal.ofReal_ne_top]
    rfl

/-- **The conditioned law's mean matrix** is `M_fin(n, 0) = 1/5`, `M_fin(n, n+1) = s_n`: the
return-and-climb kernel at `r = 1/5`, `c = 1/2`. Here the law is `exitLaw` on the exit climb. -/
theorem meanMatrix_extinctionDualRows :
    exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) =
      ReturnClimbWitness.returnClimbKernel (1 / 5) (1 / 2) := by
  refine NonnegKernel.ext fun n j => ?_
  obtain ⟨h1, h2⟩ := branchMass_mem n
  rw [meanMatrix_apply, tsum_fintype, Fin.sum_univ_four]
  simp only [extinctionDualRows_apply']
  change ENNReal.ofReal (branchMass n) * (((0 : ℕ →₀ ℕ) j : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (branchMass n / 10) * ((Finsupp.single (n + 1) 2 j : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (4 / 5 - 11 * branchMass n / 10) * ((Finsupp.single (n + 1) 1 j : ℕ) : ℝ≥0∞) +
    ENNReal.ofReal (1 / 5) * ((Finsupp.single 0 1 j : ℕ) : ℝ≥0∞) = _
  rcases j with _ | j
  · rw [ReturnClimbWitness.returnClimbKernel_zero]
    simp
  · rw [ReturnClimbWitness.returnClimbKernel_succ]
    by_cases h : j = n
    · subst h
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
        Finsupp.single_eq_same, Nat.cast_ofNat, Nat.cast_one, mul_one, if_true,
        Finsupp.single_apply, if_neg (show (0 : ℕ) ≠ j + 1 by omega), add_zero]
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      unfold branchMass finClimbMean
      field_simp
      ring
    · simp [h]

/-- **The conditioned law leaves class D**: its mean matrix is R-transient (the first-return series
at `R_0` is `4/5` at its radius `2`), with convergence norm `1/2`, and has no bounded Perron vector.
Here the law is `exitLaw` on the exit climb. -/
theorem conditioned_isRTransient_and_noPerron :
    (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows)).convergenceNorm 0 =
        ENNReal.ofReal (1 / 2) ∧
      (∀ R, (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows)).IsRTransient R) ∧
      evalENNReal ((exitClimb.meanMatrix
        (exitClimb.extinctionDualRows exitLaw.rows)).firstReturnSeries 0) 2 =
          ENNReal.ofReal (4 / 5) ∧
      IsEmpty (exitClimb.meanMatrix
        (exitClimb.extinctionDualRows exitLaw.rows)).BoundedPerronVector := by
  rw [meanMatrix_extinctionDualRows]
  obtain ⟨h1, h2⟩ := ReturnClimbWitness.convergenceNorm_eq_and_isRTransient (r := 1 / 5)
    (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h1, fun R => (NonnegKernel.IsIrreducible.isRTransient_iff
    (ReturnClimbWitness.isIrreducible_returnClimbKernel (by norm_num) (by norm_num)) R 0).2 h2,
    ?_, ReturnClimbWitness.isEmpty_boundedPerronVector (by norm_num) (by norm_num) (by norm_num)⟩
  have := ReturnClimbWitness.evalENNReal_firstReturnSeries_inv (r := 1 / 5) (c := 1 / 2)
    (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

/-! ### T1: the first-passage vector at the root of the first-return series -/

/-- The mean `Π_{i<k} m_{n+i}` of the climb `n → n+1 → ⋯ → n+k`, `m_n` the climb mean `climbStep n`.
-/
def passMean (n k : ℕ) : ℝ := ∏ i ∈ Finset.range k, climbStep (n + i)

theorem passMean_nonneg (n k : ℕ) : 0 ≤ passMean n k :=
  Finset.prod_nonneg fun i _ => (climbStep_pos (n + i)).le

theorem passMean_le_zero (n k : ℕ) : passMean n k ≤ passMean 0 k := by
  refine Finset.prod_le_prod (fun i _ => (climbStep_pos _).le) fun i _ => ?_
  unfold climbStep
  linarith [finClimbMean_mono (show 0 + i ≤ n + i by omega)]

theorem passMean_le_geometric (k : ℕ) : passMean 0 k ≤ (43 / 30) ^ k := by
  induction k with
  | zero => simp [passMean]
  | succ k ih =>
    unfold passMean at ih ⊢
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (climbStep_le _) (climbStep_pos _).le (by positivity)

theorem passMean_le_poly (k : ℕ) : passMean 0 k ≤ (11 / 10) ^ k * ((k + 3) / 3) := by
  induction k with
  | zero => simp [passMean]
  | succ k ih =>
    unfold passMean at ih ⊢
    rw [Finset.prod_range_succ]
    simp only [zero_add] at ih ⊢
    have h := climbStep_le_succ k
    push_cast
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    calc (∏ i ∈ Finset.range k, climbStep i) * climbStep k
        ≤ (11 / 10) ^ k * ((k + 3) / 3) * (11 / 10 * (1 + 1 / (k + 3))) :=
          mul_le_mul ih h (climbStep_pos _).le (by positivity)
      _ = (11 / 10) ^ (k + 1) * ((k + 1 + 3) / 3) := by field_simp; ring

/-- The paths of length `k` from `n` that avoid `R_0`: the climb to `n + k`. Here the law is
`exitLaw` on the exit climb. -/
theorem taboo_pow_apply (k n j : ℕ) :
    ((exitClimb.meanMatrix exitLaw.rows).taboo {0} ^ k) n j =
      if j = n + k then ENNReal.ofReal (passMean n k) else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    by_cases h : j = n
    · subst h; simp [passMean]
    · simp [NonnegKernel.one_apply, Ne.symm h, h]
  | succ k ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single (n + k) fun i hi => by
      rw [ih, if_neg hi, zero_mul], ih, if_pos rfl]
    rcases j with _ | j
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (by simp), meanMatrix_apply_succ]
    by_cases h : j = n + k
    · subst h
      rw [if_pos rfl, if_pos (by omega), ← ENNReal.ofReal_mul (passMean_nonneg _ _), passMean,
        passMean, Finset.prod_range_succ]
    · rw [if_neg h, if_neg (by omega), mul_zero]

theorem coeff_succ_firstPassageSeries (n k : ℕ) :
    coeff (k + 1) ((exitClimb.meanMatrix exitLaw.rows).firstPassageSeries 0 n) =
      ENNReal.ofReal (passMean n k / 5) := by
  rw [NonnegKernel.coeff_succ_firstPassageSeries, NonnegKernel.mul_apply,
    tsum_eq_single (n + k) fun i hi => by rw [taboo_pow_apply, if_neg hi, zero_mul],
    taboo_pow_apply, if_pos rfl, meanMatrix_apply_zero, ← ENNReal.ofReal_mul (passMean_nonneg _ _)]
  congr 1
  ring

theorem coeff_firstPassageSeries_le (n m : ℕ) :
    coeff m ((exitClimb.meanMatrix exitLaw.rows).firstPassageSeries 0 n) ≤
      coeff m ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0) := by
  rcases m with _ | k
  · rw [NonnegKernel.coeff_zero_firstPassageSeries]; exact zero_le
  · rw [NonnegKernel.firstReturnSeries, coeff_succ_firstPassageSeries,
      coeff_succ_firstPassageSeries]
    exact ENNReal.ofReal_le_ofReal (by linarith [passMean_le_zero n k])

theorem evalENNReal_firstReturnSeries_ofReal {z : ℝ} (hz : 0 ≤ z) :
    evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0) (ENNReal.ofReal z) =
      ∑' k : ℕ, ENNReal.ofReal (passMean 0 k / 5 * z ^ (k + 1)) := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable,
    show coeff 0 ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0) = 0 from
      NonnegKernel.coeff_zero_firstPassageSeries _ _ _, zero_mul, zero_add]
  refine tsum_congr fun k => ?_
  rw [NonnegKernel.firstReturnSeries, coeff_succ_firstPassageSeries, ← ENNReal.ofReal_pow hz,
    ← ENNReal.ofReal_mul (by have := passMean_nonneg 0 k; positivity)]

/-- The first-return series at `R_0` stays below one at `1/2`. Here the law is `exitLaw` on the exit
climb. -/
theorem evalENNReal_firstReturnSeries_half_lt :
    evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal (1 / 2)) < 1 := by
  rw [evalENNReal_firstReturnSeries_ofReal (by norm_num)]
  have hs : Summable fun k : ℕ => 1 / 10 * (43 / 60 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' k : ℕ, ENNReal.ofReal (passMean 0 k / 5 * (1 / 2) ^ (k + 1))
      ≤ ∑' k : ℕ, ENNReal.ofReal (1 / 10 * (43 / 60 : ℝ) ^ k) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (by
          have := passMean_le_geometric k
          rw [show (43 / 60 : ℝ) ^ k = (43 / 30) ^ k * (1 / 2) ^ k by rw [← mul_pow]; norm_num,
            pow_succ]
          have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
          nlinarith)
    _ = ENNReal.ofReal (6 / 17) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
    _ < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num

/-- The first-return series at `R_0` is finite at `4/5`. Here the law is `exitLaw` on the exit
climb. -/
theorem evalENNReal_firstReturnSeries_four_fifths_ne_top :
    evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal (4 / 5)) ≠ ⊤ := by
  rw [evalENNReal_firstReturnSeries_ofReal (by norm_num)]
  set r : ℝ := 22 / 25
  have hs : Summable fun k : ℕ => 4 / 75 * ((k : ℝ) ^ 1 * r ^ k + 3 * r ^ k) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num [r, abs_of_pos])).add
      ((summable_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])).mul_left 3)).mul_left _
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' k : ℕ, 4 / 75 *
    ((k : ℝ) ^ 1 * r ^ k + 3 * r ^ k))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  have h := passMean_le_poly k
  have hr : (22 / 25 : ℝ) ^ k = (11 / 10) ^ k * (4 / 5) ^ k := by rw [← mul_pow]; norm_num
  simp only [r, hr, pow_succ]
  have : (0 : ℝ) ≤ (4 / 5) ^ k := by positivity
  nlinarith

/-- The first-return series at `R_0` exceeds one at `4/5` (six terms suffice). Here the law is
`exitLaw` on the exit climb. -/
theorem one_lt_evalENNReal_firstReturnSeries_four_fifths :
    1 < evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0)
      (ENNReal.ofReal (4 / 5)) := by
  rw [evalENNReal_firstReturnSeries_ofReal (by norm_num)]
  refine lt_of_lt_of_le ?_ (ENNReal.sum_le_tsum (Finset.range 6))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := passMean_nonneg 0 k; positivity),
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, passMean, Finset.prod_range_succ,
    Finset.prod_range_zero, climbStep, finClimbMean]
  norm_num

/-- **The first-return series at `R_0` meets one strictly between `1/2` and `4/5`.** Here the law is
`exitLaw` on the exit climb. -/
theorem exists_evalENNReal_firstReturnSeries_eq_one :
    ∃ z : ℝ≥0∞, ENNReal.ofReal (1 / 2) < z ∧ z < ENNReal.ofReal (4 / 5) ∧
      evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0) z = 1 := by
  obtain ⟨z, hz, hz1⟩ := PowerSeries.exists_evalENNReal_eq
    (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 2 : ℝ) ≤ 4 / 5))
    evalENNReal_firstReturnSeries_half_lt.le one_lt_evalENNReal_firstReturnSeries_four_fifths.le
    evalENNReal_firstReturnSeries_four_fifths_ne_top
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, hz1⟩
  · rintro rfl; exact evalENNReal_firstReturnSeries_half_lt.ne hz1
  · rintro rfl; exact one_lt_evalENNReal_firstReturnSeries_four_fifths.ne' hz1

/-- **The convergence parameter**: `1/ρ_loc` lies in `(1/2, 4/5)`, where the first-return series is
one; R-positive. Here the law is `exitLaw` on the exit climb. -/
theorem inv_convergenceNorm_mem :
    ENNReal.ofReal (1 / 2) < ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ ∧
      ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ < ENNReal.ofReal (4 / 5) ∧
      evalENNReal ((exitClimb.meanMatrix exitLaw.rows).firstReturnSeries 0)
        ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ = 1 ∧
      (exitClimb.meanMatrix exitLaw.rows).IsRPositive 0 := by
  obtain ⟨z, h1, h2, hz⟩ := exists_evalENNReal_firstReturnSeries_eq_one
  rw [NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz, inv_inv]
  exact ⟨h1, h2, hz, NonnegKernel.isRPositive_of_evalENNReal_firstReturnSeries_eq_one hz h2
    evalENNReal_firstReturnSeries_four_fifths_ne_top⟩

theorem convergenceNorm_ne_top : (exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0 ≠ ⊤ := by
  intro h
  have := inv_convergenceNorm_mem.1
  rw [h, ENNReal.inv_top] at this
  exact not_lt_zero this

theorem tenth_le_firstPassageVector (i : ℕ) :
    ENNReal.ofReal (1 / 10) ≤ (exitClimb.meanMatrix exitLaw.rows).firstPassageVector 0
      ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ i := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [NonnegKernel.firstPassageVector_self]; exact ENNReal.ofReal_le_one.2 (by norm_num)
  rw [NonnegKernel.firstPassageVector_of_ne _ hi, evalENNReal_apply]
  refine le_trans ?_ (ENNReal.le_tsum 1)
  rw [coeff_succ_firstPassageSeries (k := 0), pow_one]
  simp only [passMean, Finset.range_zero, Finset.prod_empty]
  calc ENNReal.ofReal (1 / 10) = ENNReal.ofReal (1 / 5) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal (1 / 5) * ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ := by
        gcongr; exact inv_convergenceNorm_mem.1.le

theorem firstPassageVector_le_one (i : ℕ) :
    (exitClimb.meanMatrix exitLaw.rows).firstPassageVector 0
      ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹ i ≤ 1 := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [NonnegKernel.firstPassageVector_self]
  rw [NonnegKernel.firstPassageVector_of_ne _ hi, ← inv_convergenceNorm_mem.2.2.1]
  exact PowerSeries.evalENNReal_mono_left (coeff_firstPassageSeries_le i) _

/-- **The bounded Perron vector** of `exitLaw` on the exit climb: the first-passage vector to `R_0`
at `1/ρ_loc` is an eigenvector at `ρ_loc`, between `1/10` and `1` (it is `1` at `R_0`). -/
def boundedPerronVector : (exitClimb.meanMatrix exitLaw.rows).BoundedPerronVector where
  radius := (exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0
  vec := (exitClimb.meanMatrix exitLaw.rows).firstPassageVector 0
    ((exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0)⁻¹
  eq := (isIrreducible_meanMatrix.smul_firstPassageVector_eq_iff convergenceNorm_ne_top).2
    inv_convergenceNorm_mem.2.2.2.isRRecurrent
  lower := ⟨(10 : ℝ≥0)⁻¹, by norm_num, fun i => by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat,
      show (10 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 10) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
    exact tenth_le_firstPassageVector i⟩
  upper := ⟨1, fun i => by rw [ENNReal.coe_one]; exact firstPassageVector_le_one i⟩

/-- **`ρ_pf` lies in `(5/4, 2)`** for every bounded Perron vector. Here the law is `exitLaw` on the
exit climb. -/
theorem radius_mem (P : (exitClimb.meanMatrix exitLaw.rows).BoundedPerronVector) :
    ENNReal.ofReal (5 / 4) < P.radius ∧ P.radius < 2 := by
  rw [← P.rowGrowthRate_eq 0, boundedPerronVector.rowGrowthRate_eq 0]
  change ENNReal.ofReal (5 / 4) < (exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0 ∧
    (exitClimb.meanMatrix exitLaw.rows).convergenceNorm 0 < 2
  obtain ⟨h1, h2, -⟩ := inv_convergenceNorm_mem
  constructor
  · rw [← ENNReal.inv_lt_inv, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    convert h2 using 2; norm_num
  · rw [← ENNReal.inv_lt_inv, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    exact h1

/-- **Class D**: irreducible, with a bounded Perron vector (T1), at most two references per
production (`refsBoundedBy_two`), a finishing floor `1/30` (`hasFinishingFloor`) and the hub `R_0`
at one step with `c′ = 1/5` (`isHub`). Here the law is `exitLaw` on the exit climb. -/
theorem isClassD : exitClimb.IsClassD exitLaw.rows :=
  ⟨isIrreducible_meanMatrix, ⟨boundedPerronVector⟩, ⟨2, refsBoundedBy_two⟩, hasFinishingFloor,
    1, ENNReal.ofReal (1 / 5), PMF.pure 0, isHub⟩

/-- **Class D is not closed under conditioning**: the law `exitLaw` on the exit climb is in class D
with finishing probability `1/10` at every rule; its conditioned law has the mean matrix
`M_fin(n,0) = 1/5`, `M_fin(n,n+1) = s_n`, `s_n = (n+1)/(2(n+3))`, which is R-transient and has no
bounded Perron vector. -/
theorem classD_not_closed_under_conditioning :
    exitClimb.IsClassD exitLaw.rows ∧
      exitClimb.extinctionVector exitLaw.rows = (fun _ => ENNReal.ofReal (1 / 10)) ∧
      exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows) =
        ReturnClimbWitness.returnClimbKernel (1 / 5) (1 / 2) ∧
      (∀ R, (exitClimb.meanMatrix (exitClimb.extinctionDualRows exitLaw.rows)).IsRTransient R) ∧
      IsEmpty (exitClimb.meanMatrix
        (exitClimb.extinctionDualRows exitLaw.rows)).BoundedPerronVector :=
  ⟨isClassD, extinctionVector_eq, meanMatrix_extinctionDualRows,
    conditioned_isRTransient_and_noPerron.2.1,
    conditioned_isRTransient_and_noPerron.2.2.2⟩

end ConditionedExitWitness

end CountableSkeleton

end PricedGrammars
