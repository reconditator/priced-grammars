/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase

/-!
# Newton's method on the tree system rises to the tree total

For a finite coefficient table `w` the tree total `Z_w` is the least solution of the tree system
`Y = T_w(Y)`. Start Newton's method at a point below its image and at or below `Z_w`. As long as
the radius of the tree Jacobian at the iterate is below one, a step rises, stays at or below `Z_w`
and lands on a point below its image, and it goes at least as far as one application of `T_w`. So
the iterates rise to `Z_w`. On a strongly connected system the radius is below one at every iterate
until the total is reached.

## Main results

* `TreeSystem.newton_step_le_treeTotal` — one step from `x ≤ T(x)`, `0 ≤ x ≤ Z_w`, at a radius
  below one: `x ≤ x'`, `T(x) ≤ x'`, `x' ≤ T(x')` and `x' ≤ Z_w`.
* `TreeSystem.tendsto_newton_treeTotal` — where every radius is below one the iterates are
  nondecreasing, stay at or below `Z_w` and converge to it at every rule.
* `TreeSystem.tendsto_newton_treeTotal_of_connected` — on a strongly connected system with a finite
  positive total, every radius is below one as long as no iterate is `Z_w`, and the iterates are
  nondecreasing and converge to `Z_w`.

## Modeling decisions

* The coefficient table has values in `[0, ∞]` and is assumed finite; the Jacobian and the real tree
  operator `DerivationLaw.weightedTreeOp` read it through `ENNReal.toReal`.
* A Newton step is given by the linear system it solves; no inverse matrix is formed.
* Strong connection is reachability through productions with nonzero coefficients.

## Scope

* Exact arithmetic; no rate of convergence is stated.
* The total is assumed finite at every rule, and the start point at or below it.
* The unknowns are the tree totals themselves, not a rescaling or a logarithm of them.

## References

* K. Etessami and M. Yannakakis, *Recursive Markov chains, stochastic grammars, and monotone
  systems of nonlinear equations*, J. ACM 56 (2009), article 1 (Newton's method on monotone
  polynomial systems).

## Tags

tree system, tree total, Newton's method, Jacobian, spectral radius
-/

@[expose] public section

open scoped ENNReal Matrix

namespace PricedGrammars

namespace TreeSystem

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **One Newton step from below.** Let `w` be a finite coefficient table with `Z_w` finite at every
rule and `T` its tree operator in the reals. From a point `x ≥ 0` with `x ≤ Z_w`, `x ≤ T(x)` and
`ρ(J^w_x) < 1`, let `x'` solve the linear system of Newton's method,
`x' − x = (T(x) − x) + J^w_x (x' − x)`. Then `x ≤ x'`, `T(x) ≤ x'`, `x' ≤ T(x')` and `x' ≤ Z_w`. -/
theorem newton_step_le_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    (hfin : ∀ T, treeTotal w T ≠ ⊤) {x x' : V → ℝ} (hx0 : 0 ≤ x)
    (hxZ : x ≤ fun S => (treeTotal w S).toReal)
    (hsub : x ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) x)
    (hρ : (treeJacobian w x).realRadius < 1)
    (hstep : x' - x = (DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) x - x) +
      treeJacobian w x *ᵥ (x' - x)) :
    x ≤ x' ∧ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) x ≤ x' ∧
      x' ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) x' ∧
      x' ≤ fun S => (treeTotal w S).toReal := by
  set T := DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal)
  set J := treeJacobian w x
  have hJ : ∀ i j, 0 ≤ J i j := treeJacobian_nonneg w hx0
  have hstep' : ∀ i, x' i - x i = T x i - x i + (J *ᵥ (x' - x)) i := fun i => congrFun hstep i
  have hs : 0 ≤ x' - x := nonneg_of_mulVec_le hJ hρ fun i => by
    have h1 := hstep' i
    have h2 := hsub i
    rw [Pi.sub_apply]
    linarith
  have hxx' : x ≤ x' := sub_nonneg.1 hs
  have hJs : ∀ i, 0 ≤ (J *ᵥ (x' - x)) i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hJ i j) (hs j)
  have hZfix : ∀ S, T (fun S => (treeTotal w S).toReal) S = (treeTotal w S).toReal := fun S => by
    have h := treeStep_eq_ofReal w hw hfin S
    have h2 := congrArg ENNReal.toReal h
    rw [congrFun (treeStep_treeTotal w) S, ENNReal.toReal_ofReal] at h2
    · exact h2.symm
    · exact Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ => pow_nonneg ENNReal.toReal_nonneg _)
  refine ⟨hxx', fun i => ?_, fun i => ?_, ?_⟩
  · linarith [hstep' i, hJs i]
  · have h := weightedTreeOp_add_treeJacobian_mulVec_le w hx0 hxx' i
    change T x i + (J *ᵥ (x' - x)) i ≤ T x' i at h
    linarith [hstep' i]
  · refine sub_nonneg.1 (nonneg_of_mulVec_le hJ hρ fun i => ?_)
    have h := weightedTreeOp_add_treeJacobian_mulVec_le w hx0 hxZ i
    change T x i + (J *ᵥ ((fun S => (treeTotal w S).toReal) - x)) i ≤ T _ i at h
    rw [hZfix] at h
    have he : (fun S => (treeTotal w S).toReal) - x' =
        ((fun S => (treeTotal w S).toReal) - x) - (x' - x) := by abel
    rw [he, mulVec_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
    linarith [hstep' i]

/-- **Newton's method rises to the tree total.** Let `w` be a finite coefficient table with `Z_w`
finite at every rule and `T` its tree operator in the reals. Let `x₀ ≥ 0` satisfy `x₀ ≤ Z_w` and
`x₀ ≤ T(x₀)`, and let every step solve `x_{n+1} − x_n = (T(x_n) − x_n) + J^w_{x_n} (x_{n+1} − x_n)`
at a radius `ρ(J^w_{x_n}) < 1`. Then the sequence is nondecreasing, stays at or below `Z_w`, and
converges to `Z_w` at every rule. -/
theorem tendsto_newton_treeTotal (w : ∀ T : V, G.Production T → ℝ≥0∞) (hw : ∀ T p, w T p ≠ ⊤)
    (hfin : ∀ T, treeTotal w T ≠ ⊤) {x : ℕ → V → ℝ} (hx0 : 0 ≤ x 0)
    (hxZ : x 0 ≤ fun S => (treeTotal w S).toReal)
    (hsub : x 0 ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x 0))
    (hρ : ∀ n, (treeJacobian w (x n)).realRadius < 1)
    (hstep : ∀ n, x (n + 1) - x n =
      (DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x n) - x n) +
        treeJacobian w (x n) *ᵥ (x (n + 1) - x n)) :
    Monotone x ∧ (∀ n, x n ≤ fun S => (treeTotal w S).toReal) ∧
      ∀ S, Filter.Tendsto (fun n => x n S) Filter.atTop (nhds (treeTotal w S).toReal) := by
  have hinv : ∀ n, 0 ≤ x n ∧ (x n ≤ fun S => (treeTotal w S).toReal) ∧
      x n ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x n) := fun n => by
    induction n with
    | zero => exact ⟨hx0, hxZ, hsub⟩
    | succ n ih =>
      obtain ⟨h1, -, h3, h4⟩ :=
        newton_step_le_treeTotal w hw hfin ih.1 ih.2.1 ih.2.2 (hρ n) (hstep n)
      exact ⟨ih.1.trans h1, h4, h3⟩
  have hst := fun n =>
    newton_step_le_treeTotal w hw hfin (hinv n).1 (hinv n).2.1 (hinv n).2.2 (hρ n) (hstep n)
  -- the sequence stays above the iteration of the tree operator from zero
  have hlow : ∀ n, (treeStep w)^[n] 0 ≤ fun S => ENNReal.ofReal (x n S) := fun n => by
    induction n with
    | zero => exact fun S => bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (treeStep_mono le_rfl ih).trans fun S => ?_
      rw [treeStep_eq_ofReal w hw fun _ => ENNReal.ofReal_ne_top,
        funext (g := x n) fun S => ENNReal.toReal_ofReal ((hinv n).1 S)]
      exact ENNReal.ofReal_le_ofReal ((hst n).2.1 S)
  refine ⟨monotone_nat_of_le_succ fun n => (hst n).1, fun n => (hinv n).2.1, fun S => ?_⟩
  have h1 : Filter.Tendsto (fun n => (treeStep w)^[n] 0 S) Filter.atTop (nhds (treeTotal w S)) := by
    rw [treeTotal_eq_iSup_iterate]
    exact tendsto_atTop_iSup fun m n hmn => monotone_iterate_treeStep w hmn S
  have h2 : Filter.Tendsto (fun n => ENNReal.ofReal (x n S)) Filter.atTop
      (nhds (treeTotal w S)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => hlow n S) fun n =>
      ENNReal.ofReal_le_of_le_toReal ((hinv n).2.1 S)
  refine ((ENNReal.tendsto_toReal (hfin S)).comp h2).congr fun n => ?_
  exact ENNReal.toReal_ofReal ((hinv n).1 S)

/-- **Newton's method on a strongly connected system.** Let `w` be a finite coefficient table whose
tree total `Z_w` is finite and positive at every rule, let every rule be reached from every rule
through productions with nonzero coefficients, and let `T` be the tree operator in the reals. Let
`x₀ ≥ 0` satisfy `x₀ ≤ Z_w` and `x₀ ≤ T(x₀)`, and at every `n` with `ρ(J^w_{x_n}) < 1` let
`x_{n+1} − x_n = (T(x_n) − x_n) + J^w_{x_n} (x_{n+1} − x_n)`. If no `x_n` is `Z_w`, then every
radius `ρ(J^w_{x_n})` is below one, and the sequence is nondecreasing and converges to `Z_w` at
every rule. -/
theorem tendsto_newton_treeTotal_of_connected (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) (hfin : ∀ T, treeTotal w T ≠ ⊤) (hpos : ∀ T, treeTotal w T ≠ 0)
    (hconn : ∀ R S, Relation.ReflTransGen
      (fun R S => ∃ p : G.Production R, w R p ≠ 0 ∧ G.mult R p S ≠ 0) R S)
    {x : ℕ → V → ℝ} (hx0 : 0 ≤ x 0) (hxZ : x 0 ≤ fun S => (treeTotal w S).toReal)
    (hsub : x 0 ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x 0))
    (hstep : ∀ n, (treeJacobian w (x n)).realRadius < 1 → x (n + 1) - x n =
      (DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x n) - x n) +
        treeJacobian w (x n) *ᵥ (x (n + 1) - x n))
    (hne : ∀ n, x n ≠ fun S => (treeTotal w S).toReal) :
    (∀ n, (treeJacobian w (x n)).realRadius < 1) ∧ Monotone x ∧
      ∀ S, Filter.Tendsto (fun n => x n S) Filter.atTop (nhds (treeTotal w S).toReal) := by
  have hrad : ∀ n, 0 ≤ x n → (x n ≤ fun S => (treeTotal w S).toReal) →
      x n ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x n) →
      (treeJacobian w (x n)).realRadius < 1 := fun n h0 h1 h2 => by
    refine (realRadius_treeJacobian_lt_one_of_le_treeStep w hw hfin hpos hconn h0
      (fun S => ENNReal.ofReal_le_of_le_toReal (h1 S)) (fun S => ?_) ?_).2
    · rw [treeStep_eq_ofReal w hw fun _ => ENNReal.ofReal_ne_top,
        funext (g := x n) fun S => ENNReal.toReal_ofReal (h0 S)]
      exact ENNReal.ofReal_le_ofReal (h2 S)
    · by_contra h
      push Not at h
      refine hne n (funext fun S => ?_)
      rw [← h S, ENNReal.toReal_ofReal (h0 S)]
  have hinv : ∀ n, 0 ≤ x n ∧ (x n ≤ fun S => (treeTotal w S).toReal) ∧
      x n ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) (x n) := fun n => by
    induction n with
    | zero => exact ⟨hx0, hxZ, hsub⟩
    | succ n ih =>
      have hρ := hrad n ih.1 ih.2.1 ih.2.2
      obtain ⟨h1, -, h3, h4⟩ :=
        newton_step_le_treeTotal w hw hfin ih.1 ih.2.1 ih.2.2 hρ (hstep n hρ)
      exact ⟨ih.1.trans h1, h4, h3⟩
  have hρ : ∀ n, (treeJacobian w (x n)).realRadius < 1 := fun n =>
    hrad n (hinv n).1 (hinv n).2.1 (hinv n).2.2
  have h := tendsto_newton_treeTotal w hw hfin hx0 hxZ hsub hρ fun n => hstep n (hρ n)
  exact ⟨hρ, h.1, h.2.2⟩

end TreeSystem

end PricedGrammars
