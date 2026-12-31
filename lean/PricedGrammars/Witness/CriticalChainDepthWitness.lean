/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.Skeleton.ProductiveDepth
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalChainDepthMass

/-!
# A witness: the depth tail of a critical class that reaches a critical class

On the skeleton `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | c` (rule `0` is `A`), at the law
`(1/2, 1/4, 1/4)` on `A` and `(1/2, 1/2)` on `C`, the mean matrix is `[[1, 1/4], [0, 1]]`. Its two
classes `{A}` and `{C}` are critical and `{A}` reaches `{C}`. The probability that a derivation from
`A` has a node at depth `n` is of order `n ^ (-1/2)`: `√n` times it tends to `1`. So `n` times it
leaves every bound, where a proper law of spectral radius one whose critical classes do not reach
each other, each with a branching production, has a finite limit
(`Skeleton.tendsto_mul_depthMass_rowsLaw_depthTailVector`).

## Main definitions

* `CriticalChainWitness.criticalChain` — the skeleton `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | c`.
* `CriticalChainWitness.criticalChainLaw` — the law `(1/2, 1/4, 1/4)`, `(1/2, 1/2)` on it.

## Main results

* `CriticalChainWitness.productive_criticalChain`,
  `CriticalChainWitness.isProperLaw_criticalChainLaw`,
  `CriticalChainWitness.isPositiveLaw_criticalChainLaw`,
  `CriticalChainWitness.spectralRadius_criticalChainLaw` — the skeleton is productive, the law is
  proper and strictly positive, and its mean matrix has spectral radius one.
* `CriticalChainWitness.isCriticalClass_criticalChainLaw`,
  `CriticalChainWitness.reachable_criticalChainLaw` — `{A}` and `{C}` are critical classes, and
  `{A}` reaches `{C}`.
* `CriticalChainWitness.exists_two_references` — at each rule a production of positive probability
  references the rule twice.
* `CriticalChainWitness.chain_constants` — `β = 1/4` and `B_A = B_C = 1/2`.
* `CriticalChainWitness.tendsto_depthMass` — `√n` times the mass of the derivations from `A` with a
  node at depth `n` tends to `1`, and `n` times that mass tends to infinity.

## Modeling decisions

* "A node at depth `n`" is `n < DerivationLaw.height τ`, and its probability is the mass of those
  derivations under `Skeleton.rowsLaw`.
* The spectral radius is one: from below by the diagonal entry at `A`, from above by the vectors
  `(1, 4 (c − 1))` at every `c > 1`.
* The `cost` fields of the skeleton are `0` and are not read.

## Scope

A witness: one hand-built skeleton with one law read on it. It shows that the hypothesis "no
critical class reaches another critical class" of
`Skeleton.tendsto_mul_depthMass_rowsLaw_depthTailVector` cannot be dropped: the law has the other
hypotheses (spectral radius one, and at each critical class a production of positive probability
with two references into it).

## Tags

witness, critical, chain, depth tail, reducible mean matrix
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.CriticalChainWitness

open Skeleton

/-- **The skeleton** `A → ⟨A⟩⟨A⟩ | ⟨C⟩ | a`, `C → ⟨C⟩⟨C⟩ | c` on `Fin 2` (`A = 0`, `C = 1`): at `A`
production `0` is `⟨A⟩⟨A⟩`, `1` is `⟨C⟩`, `2` is `a`; at `C` production `0` is `⟨C⟩⟨C⟩`, `1` is
`c`. -/
def criticalChain : Skeleton (Fin 2) where
  Production R := Fin (if R = 0 then 3 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if p.val = 0 ∧ S = R then 2 else if R = 0 ∧ p.val = 1 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law read on `criticalChain`: `(1/2, 1/4, 1/4)` at `A` and `(1/2, 1/2)` at `C`. -/
def criticalChainLaw : criticalChain.ProdFun := fun R p =>
  if R = 0 ∧ p.val ≠ 0 then 1 / 4 else 1 / 2

/-- A sum over the productions of `A` in `criticalChain`. -/
theorem sum_production_zero {M : Type*} [AddCommMonoid M] (f : criticalChain.Production 0 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three (f := f)

/-- A sum over the productions of `C` in `criticalChain`. -/
theorem sum_production_one {M : Type*} [AddCommMonoid M] (f : criticalChain.Production 1 → M) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two (f := f)

/-- The mean matrix of the law `criticalChainLaw` on `criticalChain`: `A` and `C` each reproduce
themselves with mean one, and `A` moves to `C` with mean `1/4`. -/
theorem meanMatrix_criticalChainLaw :
    criticalChain.meanMatrix criticalChainLaw = !![1, 1 / 4; 0, 1] := by
  ext R S
  rw [meanMatrix_apply]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · rw [sum_production_zero]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> simp [criticalChain, criticalChainLaw]
  · rw [sum_production_one]
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> simp [criticalChain, criticalChainLaw]

/-- The entries of the mean matrix are nonnegative. Here the grammar is `criticalChain` and the law
`criticalChainLaw`. -/
theorem meanMatrix_criticalChainLaw_nonneg (i j : Fin 2) :
    0 ≤ criticalChain.meanMatrix criticalChainLaw i j := by
  rw [meanMatrix_criticalChainLaw]
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> norm_num

/-- Every rule of `criticalChain` is productive: each has a terminal production. -/
theorem productive_criticalChain : criticalChain.Productive := fun R => by
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · exact IsProductive.step (G := criticalChain) (R := 0) ⟨2, by decide⟩ fun S hS => by
      simp [criticalChain] at hS
  · exact IsProductive.step (G := criticalChain) (R := 1) ⟨1, by decide⟩ fun S hS => by
      simp [criticalChain] at hS

/-- The law is strictly positive. Here the grammar is `criticalChain` and the law
`criticalChainLaw`. -/
theorem isPositiveLaw_criticalChainLaw : criticalChain.IsPositiveLaw criticalChainLaw :=
  fun R p => by
    unfold criticalChainLaw
    split <;> norm_num

/-- The law is proper. Here the grammar is `criticalChain` and the law `criticalChainLaw`. -/
theorem isProperLaw_criticalChainLaw : criticalChain.IsProperLaw criticalChainLaw := by
  refine ⟨fun R p => (isPositiveLaw_criticalChainLaw R p).le, fun R => ?_⟩
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · rw [sum_production_zero]
    simp [criticalChainLaw]
    norm_num
  · rw [sum_production_one]
    simp [criticalChainLaw]
    norm_num

/-- **The mean matrix has spectral radius one.** Here the grammar is `criticalChain` and the law
`criticalChainLaw`. -/
theorem spectralRadius_criticalChainLaw :
    spectralRadius ℂ ((criticalChain.meanMatrix criticalChainLaw).map Complex.ofReal) = 1 := by
  have hnn := meanMatrix_criticalChainLaw_nonneg
  refine le_antisymm ?_ ?_
  · refine (Matrix.realRadius_le_one_iff _).1 (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    refine Matrix.realRadius_le_of_mulVec_le (v := ![1, 4 * (c - 1)]) hnn (fun i => ?_)
      (by linarith) fun i => ?_
    · rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · simp
      · simp
        linarith
    · rw [meanMatrix_criticalChainLaw]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith
  · have h := Matrix.le_spectralRadius_apply_diag hnn 0
    rw [meanMatrix_criticalChainLaw] at h ⊢
    simpa using h

/-- Every power of the mean matrix has the entry `0` from `C` to `A`. Here the grammar is
`criticalChain`, with rules `A` and `C`, and the law `criticalChainLaw`. -/
theorem pow_meanMatrix_one_zero (k : ℕ) :
    (criticalChain.meanMatrix criticalChainLaw ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, meanMatrix_criticalChainLaw]
    simp

/-- `A` reaches `C` along the positive entries of the mean matrix, and `C` does not reach `A`. Here
the grammar is `criticalChain`, with rules `A` and `C`, and the law `criticalChainLaw`. -/
theorem reachable_criticalChainLaw :
    Matrix.Reachable (criticalChain.meanMatrix criticalChainLaw) 0 1 ∧
      ¬ Matrix.Reachable (criticalChain.meanMatrix criticalChainLaw) 1 0 := by
  refine ⟨Matrix.reachable_of_apply_pos ?_, fun ⟨k, _, hk⟩ => ?_⟩
  · rw [meanMatrix_criticalChainLaw]
    norm_num
  · rw [pow_meanMatrix_one_zero k] at hk
    exact lt_irrefl 0 hk

/-- **Both rules are critical classes**: `{A}` and `{C}` are classes of the mean matrix whose blocks
have radius one. Here the grammar is `criticalChain`, with rules `A` and `C`, and the law
`criticalChainLaw`. -/
theorem isCriticalClass_criticalChainLaw (R : Fin 2) :
    DepthTail.IsCriticalClass (criticalChain.meanMatrix criticalChainLaw) {R} := by
  have hnn := meanMatrix_criticalChainLaw_nonneg
  have hd : criticalChain.meanMatrix criticalChainLaw R R = 1 := by
    rw [meanMatrix_criticalChainLaw]
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;> simp
  refine ⟨⟨Set.singleton_nonempty R, ?_, fun v h1 h2 => ?_⟩, ?_⟩
  · rintro i rfl j rfl
    exact Matrix.reachable_of_apply_pos (by rw [hd]; exact one_pos)
  · simp only [Set.mem_singleton_iff, exists_eq_left] at h1 h2 ⊢
    by_contra hv
    rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.1 ⟨v, rfl⟩ with rfl | rfl <;>
      first
        | exact hv rfl
        | exact reachable_criticalChainLaw.2 h1
        | exact reachable_criticalChainLaw.2 h2
  · rw [Matrix.spectralRadius_blockOn_singleton hnn R, hd, ENNReal.ofReal_one]

/-- At each rule a production of positive probability references the rule twice. Here the grammar is
`criticalChain` and the law `criticalChainLaw`. -/
theorem exists_two_references (R : Fin 2) :
    ∃ p : criticalChain.Production R, 0 < criticalChainLaw R p ∧ criticalChain.mult R p R = 2 := by
  refine ⟨⟨0, by split <;> norm_num⟩, isPositiveLaw_criticalChainLaw R _, ?_⟩
  simp [criticalChain]

/-- **The constants of the chain**: `β = M_Q(A, C) = 1/4`, and half the second derivative at one is
`B_A = B_C = 1/2`. Here `criticalChainLaw` is proper. -/
theorem chain_constants (hQ : criticalChain.IsProperLaw criticalChainLaw) :
    (criticalChain.offspringSystem criticalChainLaw hQ.1).meanMatrix 0 1 = 1 / 4 ∧
    (criticalChain.offspringSystem criticalChainLaw hQ.1).hessianOne (Pi.single 0 1) 0 / 2 =
      1 / 2 ∧
    (criticalChain.offspringSystem criticalChainLaw hQ.1).hessianOne (Pi.single 1 1) 1 / 2 =
      1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [meanMatrix_offspringSystem, meanMatrix_criticalChainLaw]
    simp
  · rw [MonotonePolySystem.hessianOne]
    refine (congrArg (· / 2) (Fin.sum_univ_three _)).trans ?_
    simp [offspringSystem, criticalChain, criticalChainLaw]
    norm_num
  · rw [MonotonePolySystem.hessianOne]
    refine (congrArg (· / 2) (Fin.sum_univ_two _)).trans ?_
    simp [offspringSystem, criticalChain, criticalChainLaw]
    norm_num

/-- **The depth tail from `A` is of order `n ^ (-1/2)`**: `√n` times the mass of the derivations
from `A` with a node at depth `n` tends to `1`, and `n` times that mass tends to infinity. Here
`criticalChainLaw` is proper. -/
theorem tendsto_depthMass (hQ : criticalChain.IsProperLaw criticalChainLaw) :
    Tendsto (fun n : ℕ => Real.sqrt n * (∑' τ : criticalChain.Derivation 0,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (criticalChain.rowsLaw criticalChainLaw hQ) τ else 0).toReal)
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * (∑' τ : criticalChain.Derivation 0,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (criticalChain.rowsLaw criticalChainLaw hQ) τ else 0).toReal)
      atTop atTop := by
  obtain ⟨hβ, hA, hC⟩ := chain_constants hQ
  have h := chain_two_critical_depthMass hQ (A := 0) (C := 1) (by decide)
    (fun k _ S h0 h1 => by rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> contradiction)
    (fun k _ S h1 => by
      rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
      · simp [offspringSystem, criticalChain]
      · contradiction)
    (by rw [meanMatrix_offspringSystem, meanMatrix_criticalChainLaw]; simp)
    (by rw [meanMatrix_offspringSystem, meanMatrix_criticalChainLaw]; simp)
    (by rw [hA]; norm_num) (by rw [hC]; norm_num) (by rw [hβ]; norm_num)
  rw [hβ, hA, hC] at h
  have h1 : Real.sqrt (1 / 4 / (1 / 2 * (1 / 2))) = 1 := by norm_num
  rwa [h1] at h

end PricedGrammars.CriticalChainWitness
