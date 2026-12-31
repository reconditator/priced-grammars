/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.Pricing.DoubleStayExitWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ProductOfSmallSteps
import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The tree Jacobian and the divergence bridge

A coefficient table `w` gives every production `p` of a rule `R` a value `w(p) ∈ [0, ∞]`; its tree
total `Z_w` (`TreeSystem.treeTotal`) is the least solution of the tree system
`Y(R) = Σ_p w(p)·Π_S Y(S)^{c_p(S)}`. For a finite table the *tree Jacobian* at a real point
`y ≥ 0` is the derivative of the tree operator there,

```text
J^w_y(R, S) = Σ_p w(p)·c_p(S)·y(S)^{c_p(S)−1}·Π_{S' ≠ S} y(S')^{c_p(S')}.
```

This module defines it and proves the *divergence bridge*: at a point below the tree total and
positive on a set `C` of rules, a radius above one of the Jacobian's block on `C` forces the tree
total to be infinite somewhere on `C`. It holds at every skeleton and every finite coefficient
table, with no hypothesis on the grammar.

Strictly below a finite total the radius is strictly below one: if `Z_w` is finite on `C`, `y ≥ 0`,
`y ≤ Z_w` at every rule and `y < Z_w` at every rule of `C`, then `ρ(J^w_y|_C) < 1`, with no
positivity asked of `y`. At `y = Z_w` the radius can be exactly one, and
`TreeSystem.treeTotal_doubleStayExitGraph_radius_one` shows it: on the branching component
`R → ⟨R⟩⟨R⟩ | ε` with both rows one half the radius is one and the tree total is finite.

## Main definitions

* `TreeSystem.treeJacobian`: the tree Jacobian `J^w_y`.

## Main results

* `TreeSystem.treeJacobian_one` — at the unit point the Jacobian is the assignment matrix of the
  coefficients, `Σ_p w(p)·c_p(S)`.
* `TreeSystem.hasFDerivAt_weightedTreeOp` — the Jacobian is the derivative of the real tree
  operator.
* `TreeSystem.treeJacobian_mono` — on `[0, ∞)^V` the Jacobian is monotone in the point.
* `TreeSystem.weightedTreeOp_add_treeJacobian_mulVec_le` — the tangent-plane inequality
  `T_w(x) ≥ T_w(y) + J^w_y·(x − y)` of the real tree operator, for `0 ≤ y ≤ x`.
* `TreeSystem.exists_treeTotal_eq_top_of_one_lt_componentRadius` — **the divergence bridge**: for a
  finite table and a point `y` with `0 ≤ y ≤ Z_w` at every rule and `y > 0` on `C`,
  `ρ(J^w_y|_C) > 1` gives a rule of `C` with `Z_w = ∞`.
* `TreeSystem.componentRadius_treeJacobian_le_one` — the same, read on a finite total: if `Z_w` is
  finite on `C`, then `ρ(J^w_y|_C) ≤ 1` at every such point.
* `TreeSystem.treeTotal_doubleStayExitGraph_radius_one` — the witness that radius one does not
  suffice: on `R → ⟨R⟩⟨R⟩ | ε` at the coefficients `(1/2, 1/2)` the total is `1` and the
  Jacobian at `y = Z_w` has radius exactly `1`.
* `TreeSystem.componentRadius_treeJacobian_lt_one` — **strictly below a finite total**: for a finite
  table and `0 ≤ y ≤ Z_w` with `y < Z_w < ∞` at every rule of `C`, `ρ(J^w_y|_C) < 1`; coefficients
  and coordinates of `y` may be zero.
* `TreeSystem.exists_treeTotal_eq_top_of_one_le_componentRadius` — read the other way:
  `0 ≤ y ≤ Z_w`, `y < Z_w` on `C` and `ρ(J^w_y|_C) ≥ 1` give a rule of `C` with `Z_w = ∞`.
* `TreeSystem.realRadius_treeJacobian_lt_one_of_le_treeStep` — on a strongly connected system with a
  finite positive total, every `y ≥ 0` with `y ≤ T_w(y)` and `y ≤ Z_w`, `y ≠ Z_w`, is strictly below
  `Z_w` at every rule and has `ρ(J^w_y) < 1`; `TreeSystem.lt_treeTotal_of_reference` — a gap below
  the total passes from a referenced rule to the referencing one.
* The product inequalities behind them: `TreeSystem.prod_pow_sub_add_le` and
  `TreeSystem.mul_prod_pow_le_ofReal_sub` (the loss of one production at a lowered point); they
  rest on `Finset.pow_add_mul_sub_le_pow` and `Finset.prod_pow_add_sum_le` (a product of powers
  lies above its tangent plane along a nonnegative direction), proved in
  `PricedGrammars/Classical/Order/MonomialBounds.lean`.
* `TreeSystem.treeJacobian_one_le` — the tree Jacobian at the all-ones vector is below the tree
  Jacobian at every vector with entries at least one.

## Modeling decisions

* The skeleton is a `Skeleton`: the productions of `R` are `G.Production R` and the reference
  multiplicities `c_p(S)` are `G.mult R p S`. The coefficient table is the `ℝ≥0∞`-valued table
  of `TreeSystem.treeTotal`; the Jacobian reads it through `ENNReal.toReal`, which is its real
  reading when the table is finite. An infinite coefficient would be read as `0`, so every theorem
  that relates the Jacobian to the tree total assumes the table finite (`w T p ≠ ⊤`), as the
  statement of the bridge does.
* The exponent `c_p(S) − 1` is natural-number subtraction; when `c_p(S) = 0` the term carries the
  factor `c_p(S) = 0`, so the formula is the derivative at every point of `[0, ∞)^V`, including
  points with zero coordinates. No division by `y(S)` occurs (the census Jacobian
  `Skeleton.censusJacobian` divides by `y(S)`; no identification with it is made here).
* "The point lies below the tree total" is `ENNReal.ofReal (y S) ≤ TreeSystem.treeTotal w S` at
  every rule, which allows the total to be infinite at rules outside `C`. The radius on `C` is
  `Matrix.componentRadius`: the real spectral radius of the principal block, rows and columns of `C`
  kept and the others set to zero.
* The bridge goes through the supersolution bound `TreeSystem.treeTotal_le_of_treeStep_le`: were
  `Z_w` finite on `C`, a nonnegative subinvariant vector `v` of the block (ratio above one),
  extended by zero, would make `Z_w − ε·v` a supersolution for small `ε > 0`. Rules outside `C` may
  have infinite totals; a finite total on `C` forces every term touching them to vanish through a
  referenced total `0`, where the point `y` vanishes too, so those terms contribute nothing to the
  Jacobian on `C` either.
* The witness is the skeleton `DiversityDivergence.doubleStayExitGraph` (one rule, the
  production `0` with two references to it, the production `1` with none) at the constant table
  `1/2`.

## Scope

* The bridge is one-directional and strict. Radius above one forces an infinite total on `C`
  but does not say at which rule. A radius at most one is necessary for finiteness on `C`, not
  sufficient: nothing here proves finiteness from a radius bound. At radius exactly one the total
  can be finite when the point is the total itself (the witness), and not when it is strictly below
  the total on `C`.
* Every statement on a total assumes the table finite. The bridge at radius above one asks the point
  positive on `C` and allows it to equal the total; at a point strictly below the total on `C`
  positivity is not needed.
* The tangent-plane inequality is proved only from the lower of two comparable points
  (`0 ≤ y ≤ x`, tangent at `y`); it is not claimed for incomparable points.
* Not proved here: any uniqueness of the solution in a bracket, and the identification of the real
  tree total with a real solve.

## Tags

witness, tree system, Jacobian, spectral radius, divergence, supersolution, least fixed point
-/

@[expose] public section

open scoped BigOperators ENNReal

open Matrix

namespace PricedGrammars

namespace TreeSystem

/-! ### The descent of a product of powers -/

/-- **The descent of a product of powers.** Lowering the factors `z_i` by `ε·v_i ≥ 0`, while they
stay at least `θ·y_i` (`0 ≤ θ ≤ 1`, `y ≥ 0`; read where the exponent is nonzero), lowers the product
by at least `ε·θ^{Σc}` times the derivative at `y` along `v`. -/
theorem prod_pow_sub_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℕ)
    {z y v : ι → ℝ} {ε θ : ℝ} (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hv : ∀ i, c i ≠ 0 → 0 ≤ v i) (hy : ∀ i, c i ≠ 0 → 0 ≤ y i)
    (hlow : ∀ i, c i ≠ 0 → θ * y i ≤ z i - ε * v i) :
    ∏ i, (z i - ε * v i) ^ c i + ε * θ ^ (∑ i, c i) * ∑ i, (c i : ℝ) *
      (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k) * v i ≤ ∏ i, z i ^ c i := by
  set a : ι → ℝ := fun i => z i - ε * v i with hadef
  have ha : ∀ i ∈ (Finset.univ : Finset ι), c i ≠ 0 → 0 ≤ a i := fun i _ hc =>
    (mul_nonneg hθ0 (hy i hc)).trans (hlow i hc)
  have hab : ∀ i ∈ (Finset.univ : Finset ι), c i ≠ 0 → a i ≤ z i := fun i _ hc => by
    have := mul_nonneg hε (hv i hc)
    simp only [hadef]; linarith
  have hconv := Finset.prod_pow_add_sum_le Finset.univ c ha hab
  refine le_trans (add_le_add_right ?_ _) hconv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hc : c i = 0
  · simp [hc]
  have hzi : z i - a i = ε * v i := by simp only [hadef]; ring
  rw [hzi]
  -- the gradient at `a` dominates `θ^{Σc}` times the gradient at `y`
  have hθy : ∀ k, c k ≠ 0 → θ * y k ≤ a k := fun k hk => hlow k hk
  have hyk : ∀ k ∈ Finset.univ.erase i, c k ≠ 0 → 0 ≤ θ * y k :=
    fun k _ hk => mul_nonneg hθ0 (hy k hk)
  have hprod := (Finset.prod_pow_le_prod_pow (Finset.univ.erase i) c hyk
    (fun k _ hk => hθy k hk)).2
  rw [Finset.prod_congr rfl (fun k _ => mul_pow θ (y k) (c k)), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum] at hprod
  have hpi : (θ * y i) ^ (c i - 1) ≤ a i ^ (c i - 1) :=
    pow_le_pow_left₀ (mul_nonneg hθ0 (hy i hc)) (hθy i hc) _
  rw [mul_pow] at hpi
  have hsum : c i - 1 + ∑ k ∈ Finset.univ.erase i, c k ≤ ∑ k, c k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; omega
  have hθle : θ ^ (∑ k, c k) ≤ θ ^ (c i - 1) * θ ^ (∑ k ∈ Finset.univ.erase i, c k) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hθ0 hθ1 hsum
  have hyi : 0 ≤ y i ^ (c i - 1) := pow_nonneg (hy i hc) _
  have hyP : 0 ≤ ∏ k ∈ Finset.univ.erase i, y k ^ c k :=
    (Finset.prod_pow_le_prod_pow _ c (fun k _ hk => hy k hk) (fun k _ _ => le_rfl)).1
  have hgrad : θ ^ (∑ k, c k) * (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k)
      ≤ a i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, a k ^ c k := by
    calc θ ^ (∑ k, c k) * (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k)
        ≤ (θ ^ (c i - 1) * θ ^ (∑ k ∈ Finset.univ.erase i, c k)) *
            (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k) :=
          mul_le_mul_of_nonneg_right hθle (mul_nonneg hyi hyP)
      _ = (θ ^ (c i - 1) * y i ^ (c i - 1)) *
            (θ ^ (∑ k ∈ Finset.univ.erase i, c k) * ∏ k ∈ Finset.univ.erase i, y k ^ c k) := by
          ring
      _ ≤ a i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, a k ^ c k :=
          mul_le_mul hpi hprod (mul_nonneg (pow_nonneg hθ0 _) hyP)
            (pow_nonneg (ha i (Finset.mem_univ i) hc) _)
  have hev : 0 ≤ (c i : ℝ) * (ε * v i) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hε (hv i hc))
  calc ε * θ ^ (∑ i, c i) * ((c i : ℝ) *
        (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k) * v i)
      = (c i : ℝ) * (ε * v i) * (θ ^ (∑ k, c k) *
          (y i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, y k ^ c k)) := by ring
    _ ≤ (c i : ℝ) * (ε * v i) * (a i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, a k ^ c k) :=
        mul_le_mul_of_nonneg_left hgrad hev
    _ = (c i : ℝ) * (a i ^ (c i - 1) * ∏ k ∈ Finset.univ.erase i, a k ^ c k) * (ε * v i) := by
        ring

/-! ### The tree Jacobian -/

section Jacobian

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The tree Jacobian** of a coefficient table `w` at a real point `y`:
`J^w_y(R, S) = Σ_p w(p)·c_p(S)·y(S)^{c_p(S)−1}·Π_{S' ≠ S} y(S')^{c_p(S')}`, the formula of the
derivative of the real tree operator at `y` (a term is `0` when `c_p(S) = 0`; a row without
productions is `0`). The coefficients are read through `ENNReal.toReal`, the real reading of a
finite table (an infinite coefficient is read as `0`). -/
noncomputable def treeJacobian (w : ∀ T : V, G.Production T → ℝ≥0∞) (y : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p : G.Production R, (w R p).toReal * (G.mult R p S : ℝ) *
    (y S ^ (G.mult R p S - 1) * ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult R p S')

theorem treeJacobian_apply (w : ∀ T : V, G.Production T → ℝ≥0∞) (y : V → ℝ) (R S : V) :
    treeJacobian w y R S = ∑ p : G.Production R, (w R p).toReal * (G.mult R p S : ℝ) *
      (y S ^ (G.mult R p S - 1) * ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult R p S') :=
  rfl

/-- At a nonnegative point the tree Jacobian is entrywise nonnegative. -/
theorem treeJacobian_nonneg (w : ∀ T : V, G.Production T → ℝ≥0∞) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (R S : V) : 0 ≤ treeJacobian w y R S :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg (hy S) _) (Finset.prod_nonneg fun S' _ => pow_nonneg (hy S') _))

/-- **At the unit point the tree Jacobian is the coefficients' assignment matrix**:
`J^w_𝟙(R, S) = Σ_p w(p)·c_p(S)`. -/
theorem treeJacobian_one (w : ∀ T : V, G.Production T → ℝ≥0∞) :
    treeJacobian w (fun _ => 1) = G.meanMatrix fun T p => (w T p).toReal := by
  ext R S
  simp [treeJacobian_apply, Skeleton.meanMatrix_apply]

/-- **The tree Jacobian is the derivative of the tree operator** in real arithmetic, at every real
point `y`: `T_w` has the derivative `x ↦ J^w_y x` at `y`. -/
theorem hasFDerivAt_weightedTreeOp (w : ∀ T : V, G.Production T → ℝ≥0∞) (y : V → ℝ) :
    HasFDerivAt (DerivationLaw.weightedTreeOp G fun T p => (w T p).toReal)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (treeJacobian w y))) y := by
  refine hasFDerivAt_pi'' fun R => ?_
  have hpow : ∀ (S : V) (c : ℕ), HasFDerivAt (fun x : V → ℝ => x S ^ c)
      (((c : ℝ) * y S ^ (c - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) S) y :=
    fun S c => (hasDerivAt_pow c (y S)).comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) S).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun (p : G.Production R) _ =>
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun S (x : V → ℝ) => x S ^ G.mult R p S)
      fun S _ => hpow S (G.mult R p S)).const_mul (w R p).toReal
  refine hsum.congr_fderiv ?_
  ext x
  simp only [_root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    treeJacobian_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun p _ => by ring

/-- **The tree Jacobian is monotone in the point** on `[0, ∞)^V`, entrywise. -/
theorem treeJacobian_mono (w : ∀ T : V, G.Production T → ℝ≥0∞) {y y' : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (hyy' : ∀ S, y S ≤ y' S) (R S : V) : treeJacobian w y R S ≤ treeJacobian w y' R S := by
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  exact mul_le_mul (pow_le_pow_left₀ (hy S) (hyy' S) _)
    (Finset.prod_le_prod (fun S' _ => pow_nonneg (hy S') _)
      fun S' _ => pow_le_pow_left₀ (hy S') (hyy' S') _)
    (Finset.prod_nonneg fun S' _ => pow_nonneg (hy S') _)
    (pow_nonneg ((hy S).trans (hyy' S)) _)

/-- **The real tree operator lies above its tangent plane along a nonnegative direction**: for
`0 ≤ y ≤ x`, `T_w(x) ≥ T_w(y) + J^w_y·(x − y)` at every rule, in real arithmetic (the operator
`DerivationLaw.weightedTreeOp` at the real reading of `w`). -/
theorem weightedTreeOp_add_treeJacobian_mulVec_le (w : ∀ T : V, G.Production T → ℝ≥0∞)
    {x y : V → ℝ} (hy : ∀ S, 0 ≤ y S) (hyx : ∀ S, y S ≤ x S) (R : V) :
    DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) y R
        + (treeJacobian w y *ᵥ (x - y)) R
      ≤ DerivationLaw.weightedTreeOp G (fun T p => (w T p).toReal) x R := by
  rw [DerivationLaw.weightedTreeOp_apply G _ _,
    DerivationLaw.weightedTreeOp_apply G _ _]
  have hJ : (treeJacobian w y *ᵥ (x - y)) R = ∑ p : G.Production R, (w R p).toReal *
      ∑ S, (G.mult R p S : ℝ) * (y S ^ (G.mult R p S - 1) *
        ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult R p S') * (x S - y S) := by
    simp only [Matrix.mulVec, dotProduct, treeJacobian_apply, Pi.sub_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  rw [hJ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Finset.prod_pow_add_sum_le Finset.univ (G.mult R p)
    (fun S _ _ => hy S) (fun S _ _ => hyx S)) ENNReal.toReal_nonneg

/-! ### The divergence bridge -/

/-- **One production at a lowered point.** Let `Y ≤ Z` agree with `Z − ε·v` (in real arithmetic)
wherever `Z` is finite, stay at least `θ·y` there, and let `y` and `v` vanish wherever `Z` vanishes.
If the term `w(p)·Π_S Z(S)^{c_p(S)}` of a production with finite coefficient is finite, the same
term at `Y` lies below it lowered by `ε·θ^N·w(p)·Σ_S c_p(S)·∂_S(Π y^{c_p})·v(S)`, a nonnegative
real, for every `N ≥ Σ_S c_p(S)`. Here `y` and `v` are nonnegative, `ε ≥ 0` and `0 ≤ θ ≤ 1`. -/
theorem mul_prod_pow_le_ofReal_sub (w : ∀ T : V, G.Production T → ℝ≥0∞) {T : V} (p : G.Production T)
    (hwp : w T p ≠ ⊤) {Z Y : V → ℝ≥0∞} {y v : V → ℝ} {ε θ : ℝ} {N : ℕ}
    (hfin : w T p * ∏ S, Z S ^ G.mult T p S ≠ ⊤) (hYZ : ∀ S, Y S ≤ Z S)
    (hY : ∀ S, Z S ≠ ⊤ → Y S = ENNReal.ofReal ((Z S).toReal - ε * v S))
    (hy : ∀ S, 0 ≤ y S) (hv : ∀ S, 0 ≤ v S) (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlow : ∀ S, Z S ≠ ⊤ → θ * y S ≤ (Z S).toReal - ε * v S)
    (hzero : ∀ S, Z S = 0 → y S = 0 ∧ v S = 0) (hN : ∑ S, G.mult T p S ≤ N) :
    0 ≤ (w T p * ∏ S, Z S ^ G.mult T p S).toReal - ε * θ ^ N * ((w T p).toReal *
        ∑ S, (G.mult T p S : ℝ) * (y S ^ (G.mult T p S - 1) *
          ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult T p S') * v S) ∧
    w T p * ∏ S, Y S ^ G.mult T p S ≤ ENNReal.ofReal ((w T p * ∏ S, Z S ^ G.mult T p S).toReal
      - ε * θ ^ N * ((w T p).toReal * ∑ S, (G.mult T p S : ℝ) * (y S ^ (G.mult T p S - 1) *
          ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult T p S') * v S)) := by
  set c := G.mult T p with hcdef
  set g := ∑ S, (c S : ℝ) * (y S ^ (c S - 1) * ∏ S' ∈ Finset.univ.erase S, y S' ^ c S') * v S
    with hgdef
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun S _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (hy S) _) (Finset.prod_nonneg fun S' _ => pow_nonneg (hy S') _)))
    (hv S)
  by_cases hz : ∃ S', c S' ≠ 0 ∧ Z S' = 0
  · obtain ⟨S', hc', hZ'⟩ := hz
    obtain ⟨hy', hv'⟩ := hzero S' hZ'
    have hgz : g = 0 := Finset.sum_eq_zero fun S _ => by
      by_cases hS : S = S'
      · rw [hS, hv', mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨fun h => hS h.symm, Finset.mem_univ S'⟩)
          (by rw [hy', zero_pow hc']), mul_zero, mul_zero, zero_mul]
    have hPZ : ∏ S, Z S ^ c S = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ S') (by rw [hZ', zero_pow hc'])
    have hPY : ∏ S, Y S ^ c S = 0 := Finset.prod_eq_zero (Finset.mem_univ S') (by
      have h0 : Y S' ≤ 0 := hZ' ▸ hYZ S'
      rw [nonpos_iff_eq_zero.1 h0, zero_pow hc'])
    simp [hgz, hPZ, hPY]
  push Not at hz
  by_cases hw0 : w T p = 0
  · simp [hw0]
  have hPfin : ∏ S, Z S ^ c S ≠ ⊤ := fun h => hfin (by rw [h, ENNReal.mul_top hw0])
  have hch : ∀ S, c S ≠ 0 → Z S ≠ ⊤ := by
    intro S hc hS
    apply hPfin
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hS, ENNReal.top_pow hc,
      ENNReal.top_mul]
    refine Finset.prod_ne_zero_iff.2 fun S' _ => ?_
    by_cases hc' : c S' = 0
    · rw [hc', pow_zero]; exact one_ne_zero
    · exact pow_ne_zero _ (hz S' hc')
  set z : V → ℝ := fun S => (Z S).toReal with hzdef
  have hdesc := prod_pow_sub_add_le c (z := z) (y := y) (v := v) hε hθ0 hθ1
    (fun i _ => hv i) (fun i _ => hy i) (fun i hc => hlow i (hch i hc))
  have ha : ∀ S, c S ≠ 0 → 0 ≤ z S - ε * v S := fun S hc =>
    (mul_nonneg hθ0 (hy S)).trans (hlow S (hch S hc))
  have hA0 : 0 ≤ ∏ S, (z S - ε * v S) ^ c S :=
    (Finset.prod_pow_le_prod_pow Finset.univ c (fun S _ hc => ha S hc) (fun S _ _ => le_rfl)).1
  have hRp : (w T p * ∏ S, Z S ^ c S).toReal = (w T p).toReal * ∏ S, z S ^ c S := by
    simp only [hzdef, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_pow]
  have hfac : ∀ S, Y S ^ c S = ENNReal.ofReal ((z S - ε * v S) ^ c S) := by
    intro S
    by_cases hc : c S = 0
    · rw [hc, pow_zero, pow_zero, ENNReal.ofReal_one]
    · rw [hY S (hch S hc), ENNReal.ofReal_pow (ha S hc)]
  have hLp : w T p * ∏ S, Y S ^ c S
      = ENNReal.ofReal ((w T p).toReal * ∏ S, (z S - ε * v S) ^ c S) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hwp,
      ENNReal.ofReal_prod_of_nonneg fun S _ => by
        by_cases hc : c S = 0
        · rw [hc, pow_zero]; exact zero_le_one
        · exact pow_nonneg (ha S hc) _,
      Finset.prod_congr rfl fun S _ => hfac S]
  have hθN : θ ^ N ≤ θ ^ (∑ S, c S) := pow_le_pow_of_le_one hθ0 hθ1 hN
  have hkey : (w T p).toReal * ∏ S, (z S - ε * v S) ^ c S
      ≤ (w T p).toReal * ∏ S, z S ^ c S - ε * θ ^ N * ((w T p).toReal * g) := by
    have h1 : ε * θ ^ N * g ≤ ε * θ ^ (∑ S, c S) * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθN hε) hg0
    have h2 := mul_le_mul_of_nonneg_left (le_trans (add_le_add_right h1 _) hdesc)
      (ENNReal.toReal_nonneg (a := w T p))
    nlinarith [h2]
  rw [hRp, hLp]
  exact ⟨le_trans (mul_nonneg ENNReal.toReal_nonneg hA0) hkey, ENNReal.ofReal_le_ofReal hkey⟩

/-- **The divergence bridge.** Let `w` be a finite coefficient table and `y ∈ [0, ∞)^V` a point
below the tree total, `y ≤ Z_w`, and positive on a set `C` of rules. If the tree Jacobian at `y`
has radius above one on `C`, `ρ(J^w_y|_C) > 1`, then the tree total is infinite at some rule
of `C`.

Were `Z_w` finite on `C`, a nonnegative subinvariant vector `v` of the block, extended by zero,
would make `Z_w − ε·v` a supersolution of the tree system for small `ε > 0`, and the least
supersolution would lie strictly below itself where `v > 0`. -/
theorem exists_treeTotal_eq_top_of_one_lt_componentRadius (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ treeTotal w S) {C : Finset V} (hyC : ∀ T ∈ C, 0 < y T)
    (hρ : 1 < componentRadius (treeJacobian w y) C) :
    ∃ T ∈ C, treeTotal w T = ⊤ := by
  by_contra hcon
  push Not at hcon
  set Z := treeTotal w with hZdef
  set J := treeJacobian w y with hJdef
  have hJnn : ∀ i j, 0 ≤ J i j := treeJacobian_nonneg w hy0
  have hρ' : 1 < spectralRadius ℂ ((J.blockOn (C : Set V)).map Complex.ofReal) := by
    rw [← Matrix.ofReal_componentRadius]
    exact ENNReal.one_lt_ofReal.2 hρ
  obtain ⟨v, r, hr1, hv0, ⟨i₀, hi₀⟩, hvoff, hJv⟩ :=
    Matrix.exists_subharmonic_of_one_lt_blockOn hJnn hρ'
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  replace hJv : ∀ i, r * v i ≤ ∑ S, J i S * v S := hJv
  have hi₀C : i₀ ∈ C := by_contra fun h => hi₀.ne' (hvoff i₀ h)
  -- the real values of the tree total
  set z : V → ℝ := fun S => (Z S).toReal with hzdef
  have hyz : ∀ S, Z S ≠ ⊤ → y S ≤ z S := fun S hS =>
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (hyle S)
  -- the constants
  set N : ℕ := ∑ T : V, ∑ p : G.Production T, ∑ S : V, G.mult T p S with hNdef
  have hNp : ∀ T (p : G.Production T), ∑ S : V, G.mult T p S ≤ N := fun T p =>
    (Finset.single_le_sum (f := fun q : G.Production T => ∑ S : V, G.mult T q S)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun U : V => ∑ q : G.Production U, ∑ S : V, G.mult U q S)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ T))
  set u : ℝ := 1 - r⁻¹ with hudef
  have hu0 : 0 < u := by have := inv_lt_one_of_one_lt₀ hr1; rw [hudef]; linarith
  have hu1 : u ≤ 1 := by have := inv_pos.2 hr0; rw [hudef]; linarith
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set θ : ℝ := 1 - u / ((N : ℝ) + 1) with hθdef
  have hδ0 : 0 < u / ((N : ℝ) + 1) := div_pos hu0 hN1
  have hδ1 : u / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one hN1).2 (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hθ0 : 0 ≤ θ := by rw [hθdef]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθdef]; linarith
  have hθN : 1 ≤ θ ^ N * r := by
    refine Real.one_le_one_sub_pow_mul hr0 ?_
    rw [mul_div_assoc', div_le_iff₀ hN1]
    linarith [hu0]
  obtain ⟨S₀, hS₀C, hS₀⟩ := Finset.exists_min_image C y ⟨i₀, hi₀C⟩
  have hyS₀ : 0 < y S₀ := hyC S₀ hS₀C
  set K : ℝ := ∑ i, v i + 1 with hKdef
  have hK0 : 0 < K := by
    have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv0 i
    rw [hKdef]; linarith
  have hvK : ∀ i, v i ≤ K := fun i => by
    have := Finset.single_le_sum (f := v) (fun j _ => hv0 j) (Finset.mem_univ i)
    rw [hKdef]; linarith
  set ε : ℝ := (u / ((N : ℝ) + 1)) * y S₀ / K with hεdef
  have hε : 0 < ε := div_pos (mul_pos hδ0 hyS₀) hK0
  have hεv : ∀ S ∈ C, ε * v S ≤ (1 - θ) * y S := by
    intro S hS
    have h1θ : 1 - θ = u / ((N : ℝ) + 1) := by rw [hθdef]; ring
    rw [h1θ, hεdef, div_mul_eq_mul_div, div_le_iff₀ hK0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hS₀ S hS) hδ0.le) (hvK S) (hv0 S)
      (mul_nonneg hδ0.le (hy0 S))
  have hlow : ∀ S, Z S ≠ ⊤ → θ * y S ≤ z S - ε * v S := by
    intro S hS
    by_cases hSC : S ∈ C
    · have := hεv S hSC; have := hyz S hS; linarith
    · rw [hvoff S hSC, mul_zero, sub_zero]
      exact le_trans (mul_le_of_le_one_left (hy0 S) hθ1) (hyz S hS)
  have hzero : ∀ S, Z S = 0 → y S = 0 ∧ v S = 0 := by
    intro S hS
    have hyS : y S = 0 := le_antisymm (by
      have := hyle S; rw [hS, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
      exact this) (hy0 S)
    exact ⟨hyS, hvoff S fun hSC => (hyC S hSC).ne' hyS⟩
  -- the lowered point
  set Y : V → ℝ≥0∞ := fun T => if T ∈ C then ENNReal.ofReal (z T - ε * v T) else Z T
    with hYdef
  have hYZ : ∀ S, Y S ≤ Z S := by
    intro S
    by_cases hSC : S ∈ C
    · simp only [hYdef, if_pos hSC]
      rw [← ENNReal.ofReal_toReal (hcon S hSC)]
      exact ENNReal.ofReal_le_ofReal (by have := mul_nonneg hε.le (hv0 S); linarith)
    · simp only [hYdef, if_neg hSC, le_refl]
  have hY : ∀ S, Z S ≠ ⊤ → Y S = ENNReal.ofReal (z S - ε * v S) := by
    intro S hS
    by_cases hSC : S ∈ C
    · simp only [hYdef, if_pos hSC]
    · simp only [hYdef, if_neg hSC, hvoff S hSC, mul_zero, sub_zero, hzdef]
      exact (ENNReal.ofReal_toReal hS).symm
  have hZfix : ∀ T, treeStep w Z T = Z T := fun T => congrFun (treeStep_treeTotal w) T
  -- the supersolution
  have hsuper : ∀ T, treeStep w Y T ≤ Y T := by
    intro T
    by_cases hTC : T ∉ C
    · calc treeStep w Y T ≤ treeStep w Z T := treeStep_mono le_rfl hYZ T
        _ = Z T := hZfix T
        _ = Y T := by simp only [hYdef, if_neg hTC]
    push Not at hTC
    have hT := hcon T hTC
    have hZT : Z T = ∑ p, w T p * ∏ S, Z S ^ G.mult T p S := by
      rw [← hZfix T, treeStep_apply w _]
    have hfin : ∀ p, w T p * ∏ S, Z S ^ G.mult T p S ≠ ⊤ := fun p =>
      ne_top_of_le_ne_top hT (hZT ▸ Finset.single_le_sum
        (f := fun q : G.Production T => w T q * ∏ S, Z S ^ G.mult T q S) (fun q _ => bot_le)
        (Finset.mem_univ p))
    have hP := fun p => mul_prod_pow_le_ofReal_sub w p (hw T p) (hfin p) hYZ hY hy0 hv0 hε.le
      hθ0 hθ1 hlow hzero (hNp T p)
    have hzT : z T = ∑ p, (w T p * ∏ S, Z S ^ G.mult T p S).toReal := by
      simp only [hzdef]
      rw [hZT, ENNReal.toReal_sum fun p _ => hfin p]
    have hJT : ∑ S, J T S * v S = ∑ p : G.Production T, (w T p).toReal * ∑ S, (G.mult T p S : ℝ) *
        (y S ^ (G.mult T p S - 1) * ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult T p S') * v S := by
      simp only [hJdef, treeJacobian_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    rw [treeStep_apply w _]
    refine (Finset.sum_le_sum fun p _ => (hP p).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hP p).1, hY T hT]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_sub_distrib, ← hzT, ← Finset.mul_sum, ← hJT]
    have h1 := mul_le_mul_of_nonneg_left (hJv T) (mul_nonneg hε.le (pow_nonneg hθ0 N))
    have h2 : ε * v T ≤ θ ^ N * r * (ε * v T) :=
      le_mul_of_one_le_left (mul_nonneg hε.le (hv0 T)) hθN
    linarith [h1, h2]
  have hle := treeTotal_le_of_treeStep_le w hsuper i₀
  have hfin₀ := hcon i₀ hi₀C
  have hz₀ : 0 < z i₀ := lt_of_lt_of_le (hyC i₀ hi₀C) (hyz i₀ hfin₀)
  rw [← hZdef, hY i₀ hfin₀, ← ENNReal.ofReal_toReal hfin₀,
    ENNReal.ofReal_le_ofReal_iff
      (by linarith [mul_nonneg hθ0 (hy0 i₀), hlow i₀ hfin₀])] at hle
  have : 0 < ε * v i₀ := mul_pos hε hi₀
  simp only [hzdef] at hle
  linarith

/-- **The divergence bridge, read on a finite total**: if the tree total is finite at every rule
of `C`, then `ρ(J^w_y|_C) ≤ 1` at every point `y ∈ [0, ∞)^V` below the tree total and positive
on `C`. -/
theorem componentRadius_treeJacobian_le_one (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ treeTotal w S) {C : Finset V} (hyC : ∀ T ∈ C, 0 < y T)
    (hfin : ∀ T ∈ C, treeTotal w T ≠ ⊤) :
    componentRadius (treeJacobian w y) C ≤ 1 :=
  not_lt.1 fun hρ =>
    let ⟨T, hT, htop⟩ := exists_treeTotal_eq_top_of_one_lt_componentRadius w hw hy0 hyle hyC hρ
    hfin T hT htop

end Jacobian

/-! ### An infinite total spreads back along references -/

/-! ### The witness: radius one with a finite total -/

open DiversityDivergence

/-- On `R → ⟨R⟩⟨R⟩ | ε` (`DiversityDivergence.doubleStayExitGraph`) at the coefficients
`(1/2, 1/2)` the tree system is `x = x²/2 + 1/2`, and its tree total is `1`. -/
theorem treeTotal_doubleStayExitGraph_half (S : Fin 1) :
    treeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) S = 1 := by
  set w : ∀ T : Fin 1, doubleStayExitGraph.Production T → ℝ≥0∞ := fun _ _ => 1 / 2 with hwdef
  have hstep : ∀ Y : Fin 1 → ℝ≥0∞, treeStep w Y 0 = 1 / 2 * Y 0 ^ 2 + 1 / 2 := by
    intro Y
    rw [treeStep_apply w Y]
    simp [hwdef, Fin.sum_univ_two]
  have hS : S = 0 := Subsingleton.elim S 0
  subst hS
  have hle : treeTotal w 0 ≤ 1 := by
    refine treeTotal_le_of_treeStep_le w (Y := fun _ => 1) (fun T => ?_) 0
    rw [Subsingleton.elim T 0, hstep]
    simp only [one_pow, mul_one]
    rw [ENNReal.add_halves]
  have hfix : treeTotal w 0 = 1 / 2 * treeTotal w 0 ^ 2 + 1 / 2 := by
    rw [← hstep, treeStep_treeTotal]
  have hne : treeTotal w 0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  set x := (treeTotal w 0).toReal with hxdef
  have hx : x = 1 / 2 * x ^ 2 + 1 / 2 := by
    have h := congrArg ENNReal.toReal hfix
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hne)) (by simp),
      ENNReal.toReal_mul, ENNReal.toReal_pow] at h
    simpa [hxdef] using h
  have hx1 : x = 1 := by nlinarith [sq_nonneg (x - 1)]
  rw [← ENNReal.ofReal_toReal hne, ← hxdef, hx1, ENNReal.ofReal_one]

/-- **Radius one with a finite total.** On `R → ⟨R⟩⟨R⟩ | ε` at the coefficients `(1/2, 1/2)` the
tree total is `1` at every rule, and at the point `y = Z_w` the tree Jacobian has radius exactly
`1` on `{R}`: the hypothesis `ρ > 1` of the divergence bridge cannot be relaxed to `ρ ≥ 1`. -/
theorem treeTotal_doubleStayExitGraph_radius_one :
    (∀ S, treeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) S = 1) ∧
    componentRadius (treeJacobian (G := doubleStayExitGraph) (fun _ _ => 1 / 2)
      fun S => (treeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) S).toReal) {0} = 1 := by
  refine ⟨treeTotal_doubleStayExitGraph_half, ?_⟩
  have hy : (fun S => (treeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) S).toReal)
      = fun _ => 1 := by
    funext S; rw [treeTotal_doubleStayExitGraph_half, ENNReal.toReal_one]
  rw [hy, treeJacobian_one]
  set M := doubleStayExitGraph.meanMatrix fun (T : Fin 1) (_ : doubleStayExitGraph.Production T) =>
    ((1 / 2 : ℝ≥0∞)).toReal with hMdef
  have hM : ∀ i j, M i j = 1 := by
    intro i j
    simp [hMdef, Skeleton.meanMatrix_apply]
  have hblock : M.blockOn ((({0} : Finset (Fin 1))) : Set (Fin 1)) = M := by
    ext i j
    rw [Matrix.blockOn_of_mem (by simp [Subsingleton.elim i 0]) (by simp [Subsingleton.elim j 0])]
  rw [componentRadius_eq, hblock, realRadius,
    Matrix.spectralRadius_fin_one fun i j => (hM i j).symm ▸ zero_le_one, hM,
    ENNReal.toReal_ofReal zero_le_one]

open Filter Topology in
/-- The tree Jacobian at the all-ones vector lies below the tree Jacobian at every vector whose
entries are at least one. -/
theorem treeJacobian_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {w : (T : V) → G.Production T → ENNReal}
    {y : V → ℝ} (hy : ∀ (S : V), (1 : ℝ) ≤ y S) (R S : V) :
    PricedGrammars.TreeSystem.treeJacobian w (fun _ ↦ (1 : ℝ)) R S ≤
    PricedGrammars.TreeSystem.treeJacobian w y R S :=
  treeJacobian_mono w (fun _ => zero_le_one) hy R S

end TreeSystem

end PricedGrammars

namespace PricedGrammars.TreeSystem

/-! ### Strictly below a finite total -/

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Strictly below a finite tree total the radius is strictly below one.** Let `w` be a finite
coefficient table, `C` a set of rules with `Z_w` finite at every rule of `C`, and `y ∈ [0, ∞)^V` a
point with `y ≤ Z_w` at every rule and `y < Z_w` at every rule of `C`. Then `ρ(J^w_y|_C) < 1`. The
coefficients may be zero, `y` may vanish, and nothing is assumed on how the rules of `C` refer to
one another.

Were the radius at least one, a nonnegative eigenvector `v` of the block at it, extended by zero,
would make `Z_w − ε·v` a supersolution of the tree system for small `ε > 0`, and the least
supersolution would lie strictly below itself where `v > 0`. -/
theorem componentRadius_treeJacobian_lt_one (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ treeTotal w S) {C : Finset V}
    (hyC : ∀ T ∈ C, ENNReal.ofReal (y T) < treeTotal w T) (hfin : ∀ T ∈ C, treeTotal w T ≠ ⊤) :
    componentRadius (treeJacobian w y) C < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  set Z := treeTotal w with hZdef
  set J := treeJacobian w y with hJdef
  have hJnn : ∀ i j, 0 ≤ J i j := treeJacobian_nonneg w hy0
  have hne : Nonempty V := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exfalso
      rw [componentRadius_eq, realRadius_eq_zero_of_isEmpty] at hcon
      linarith
    · exact hV
  obtain ⟨v, hv, hveig⟩ := exists_mem_stdSimplex_mulVec_eq_realRadius_mul
    (Matrix.blockOn_nonneg hJnn (C : Set V))
  rw [← componentRadius_eq] at hveig
  set r := componentRadius J C
  have hr0 : 0 < r := one_pos.trans_le hcon
  have hv0 : ∀ i, 0 ≤ v i := hv.1
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < v i := by
    by_contra h
    push Not at h
    have h1 := hv.2
    rw [Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hv0 i)] at h1
    exact zero_ne_one h1
  have hvoff : ∀ i, i ∉ C → v i = 0 := by
    intro i hiC
    have h := hveig i
    have hz : (J.blockOn (C : Set V) *ᵥ v) i = 0 :=
      Finset.sum_eq_zero fun j _ => by
        change J.blockOn (C : Set V) i j * v j = 0
        rw [Matrix.blockOn_of_notMem_left (by simpa using hiC), zero_mul]
    rw [hz] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hr0.ne'
  have hi₀C : i₀ ∈ C := by
    by_contra h
    exact hi₀.ne' (hvoff i₀ h)
  have hJv : ∀ i, v i ≤ ∑ S, J i S * v S := by
    intro i
    refine (le_mul_of_one_le_left (hv0 i) hcon).trans ((hveig i).symm.le.trans
      (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ?_ (hv0 S)))
    change J.blockOn (C : Set V) i S ≤ J i S
    by_cases hiS : i ∈ (C : Set V) ∧ S ∈ (C : Set V)
    · rw [Matrix.blockOn_of_mem hiS.1 hiS.2]
    · rw [not_and_or] at hiS
      rcases hiS with hi | hS
      · rw [Matrix.blockOn_of_notMem_left hi]; exact hJnn i S
      · rw [Matrix.blockOn_of_notMem_right hS]; exact hJnn i S
  set z : V → ℝ := fun S => (Z S).toReal with hzdef
  have hyz : ∀ S, Z S ≠ ⊤ → y S ≤ z S := fun S hS =>
    (ENNReal.ofReal_le_iff_le_toReal hS).1 (hyle S)
  have hyzC : ∀ S ∈ C, y S < z S := fun S hS =>
    (ENNReal.ofReal_lt_iff_lt_toReal (hy0 S) (hfin S hS)).1 (hyC S hS)
  -- the step `ε`: `ε v` stays within the gap `Z - y` on `C`
  obtain ⟨S₀, hS₀C, hS₀⟩ := Finset.exists_min_image C (fun S => z S - y S) ⟨i₀, hi₀C⟩
  set ε : ℝ := z S₀ - y S₀
  have hε : 0 < ε := sub_pos.2 (hyzC S₀ hS₀C)
  have hv1 : ∀ i, v i ≤ 1 := fun i => by
    rw [← hv.2]
    exact Finset.single_le_sum (f := v) (fun j _ => hv0 j) (Finset.mem_univ i)
  have hlow : ∀ S, Z S ≠ ⊤ → 1 * y S ≤ z S - ε * v S := by
    intro S hS
    rw [one_mul]
    by_cases hSC : S ∈ C
    · have h1 : ε ≤ z S - y S := hS₀ S hSC
      have h2 := mul_le_of_le_one_right hε.le (hv1 S)
      linarith
    · rw [hvoff S hSC, mul_zero, sub_zero]
      exact hyz S hS
  have hzero : ∀ S, Z S = 0 → y S = 0 ∧ v S = 0 := by
    intro S hS
    refine ⟨le_antisymm ?_ (hy0 S), hvoff S fun hSC => ?_⟩
    · have := hyle S
      rwa [hS, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    · have := hyC S hSC
      rw [hS] at this
      exact not_lt_bot this
  -- the lowered point
  set Y : V → ℝ≥0∞ := fun T => if T ∈ C then ENNReal.ofReal (z T - ε * v T) else Z T
    with hYdef
  have hYZ : ∀ S, Y S ≤ Z S := by
    intro S
    by_cases hSC : S ∈ C
    · simp only [hYdef, if_pos hSC]
      rw [← ENNReal.ofReal_toReal (hfin S hSC)]
      exact ENNReal.ofReal_le_ofReal (by have := mul_nonneg hε.le (hv0 S); linarith)
    · simp only [hYdef, if_neg hSC, le_refl]
  have hY : ∀ S, Z S ≠ ⊤ → Y S = ENNReal.ofReal (z S - ε * v S) := by
    intro S hS
    by_cases hSC : S ∈ C
    · simp only [hYdef, if_pos hSC]
    · simp only [hYdef, if_neg hSC, hvoff S hSC, mul_zero, sub_zero, hzdef]
      exact (ENNReal.ofReal_toReal hS).symm
  have hZfix : ∀ T, treeStep w Z T = Z T := fun T => congrFun (treeStep_treeTotal w) T
  -- the supersolution
  have hsuper : ∀ T, treeStep w Y T ≤ Y T := by
    intro T
    by_cases hTC : T ∉ C
    · calc treeStep w Y T ≤ treeStep w Z T := treeStep_mono le_rfl hYZ T
        _ = Z T := hZfix T
        _ = Y T := by simp only [hYdef, if_neg hTC]
    push Not at hTC
    have hT := hfin T hTC
    have hZT : Z T = ∑ p, w T p * ∏ S, Z S ^ G.mult T p S := by
      rw [← hZfix T, treeStep_apply w _]
    have hfinp : ∀ p, w T p * ∏ S, Z S ^ G.mult T p S ≠ ⊤ := fun p =>
      ne_top_of_le_ne_top hT (hZT ▸ Finset.single_le_sum
        (f := fun q : G.Production T => w T q * ∏ S, Z S ^ G.mult T q S) (fun q _ => bot_le)
        (Finset.mem_univ p))
    have hP := fun p => mul_prod_pow_le_ofReal_sub w p (hw T p) (hfinp p) hYZ hY hy0 hv0 hε.le
      zero_le_one le_rfl hlow hzero (le_refl (∑ S, G.mult T p S))
    simp only [one_pow, mul_one] at hP
    have hzT : z T = ∑ p, (w T p * ∏ S, Z S ^ G.mult T p S).toReal := by
      simp only [hzdef]
      rw [hZT, ENNReal.toReal_sum fun p _ => hfinp p]
    have hJT : ∑ S, J T S * v S = ∑ p : G.Production T, (w T p).toReal * ∑ S, (G.mult T p S : ℝ) *
        (y S ^ (G.mult T p S - 1) * ∏ S' ∈ Finset.univ.erase S, y S' ^ G.mult T p S') * v S := by
      simp only [hJdef, treeJacobian_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    rw [treeStep_apply w _]
    refine (Finset.sum_le_sum fun p _ => (hP p).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (hP p).1, hY T hT]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_sub_distrib, ← hzT, ← Finset.mul_sum, ← hJT]
    linarith [mul_le_mul_of_nonneg_left (hJv T) hε.le]
  have hle := treeTotal_le_of_treeStep_le w hsuper i₀
  have hfin₀ := hfin i₀ hi₀C
  have hlt : ENNReal.ofReal (z i₀ - ε * v i₀) < Z i₀ := by
    rw [← ENNReal.ofReal_toReal hfin₀]
    exact (ENNReal.ofReal_lt_ofReal_iff ((hy0 i₀).trans_lt (hyzC i₀ hi₀C))).2
      (sub_lt_self _ (mul_pos hε hi₀))
  rw [← hZdef, hY i₀ hfin₀] at hle
  exact absurd hle (not_le.2 hlt)

/-- **A radius of at least one strictly below the total makes a total infinite.** Let `w` be a
finite coefficient table and `y ∈ [0, ∞)^V` a point with `y ≤ Z_w` at every rule and `y < Z_w` at
every rule of a set `C`. If `ρ(J^w_y|_C) ≥ 1`, then `Z_w` is infinite at some rule of `C`. -/
theorem exists_treeTotal_eq_top_of_one_le_componentRadius (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S)
    (hyle : ∀ S, ENNReal.ofReal (y S) ≤ treeTotal w S) {C : Finset V}
    (hyC : ∀ T ∈ C, ENNReal.ofReal (y T) < treeTotal w T)
    (hρ : 1 ≤ componentRadius (treeJacobian w y) C) : ∃ T ∈ C, treeTotal w T = ⊤ := by
  by_contra h
  push Not at h
  exact absurd (componentRadius_treeJacobian_lt_one w hw hy0 hyle hyC h) (not_lt.2 hρ)

omit [DecidableEq V] in
/-- **A gap spreads back along the references.** Let `Z_w` be finite and positive at every rule, and
let `y ≤ Z_w` satisfy `y ≤ T_w(y)`. If `y < Z_w` at a rule `S` and a production of `R` with a
nonzero coefficient references `S`, then `y < Z_w` at `R`. -/
theorem lt_treeTotal_of_reference (w : ∀ T : V, G.Production T → ℝ≥0∞) {y : V → ℝ≥0∞}
    (hfin : ∀ T, treeTotal w T ≠ ⊤) (hpos : ∀ T, treeTotal w T ≠ 0) (hyle : y ≤ treeTotal w)
    (hsub : y ≤ treeStep w y) {R S : V} {p : G.Production R} (hp : w R p ≠ 0)
    (hS : G.mult R p S ≠ 0) (hlt : y S < treeTotal w S) : y R < treeTotal w R := by
  classical
  set Z := treeTotal w
  have hZR : treeStep w Z R = Z R := congrFun (treeStep_treeTotal w) R
  refine (hsub R).trans_lt ?_
  rw [← hZR, treeStep_apply, treeStep_apply]
  have hle : ∀ q : G.Production R, w R q * ∏ U, y U ^ G.mult R q U ≤
      w R q * ∏ U, Z U ^ G.mult R q U := fun q =>
    mul_le_mul_right (Finset.prod_le_prod' fun U _ => pow_le_pow_left' (hyle U) _) _
  have hfinq : ∀ q : G.Production R, w R q * ∏ U, Z U ^ G.mult R q U ≠ ⊤ := fun q => by
    refine ne_top_of_le_ne_top (hfin R) ?_
    change _ ≤ Z R
    rw [← hZR, treeStep_apply]
    exact Finset.single_le_sum (f := fun q : G.Production R => w R q * ∏ U, Z U ^ G.mult R q U)
      (fun q _ => bot_le) (Finset.mem_univ q)
  have hE : ∏ U ∈ Finset.univ.erase S, Z U ^ G.mult R p U ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun U _ => pow_ne_zero _ (hpos U)
  have hE' : ∏ U ∈ Finset.univ.erase S, Z U ^ G.mult R p U ≠ ⊤ :=
    ENNReal.prod_ne_top fun U _ => ENNReal.pow_ne_top (hfin U)
  have hwp : w R p ≠ ⊤ := fun h => hfinq p (by
    rw [h, ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun U _ => pow_ne_zero _ (hpos U))])
  have hstrict : w R p * ∏ U, y U ^ G.mult R p U < w R p * ∏ U, Z U ^ G.mult R p U := by
    refine (ENNReal.mul_lt_mul_iff_right hp hwp).2 ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ S)]
    refine (mul_le_mul_right (Finset.prod_le_prod' fun U _ =>
      pow_le_pow_left' (hyle U) _) _).trans_lt ?_
    exact (ENNReal.mul_lt_mul_iff_left hE hE').2 (ENNReal.pow_lt_pow_left hS hlt)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  exact ENNReal.add_lt_add_of_lt_of_le (ENNReal.sum_ne_top.2 fun q _ =>
    ne_top_of_le_ne_top (hfinq q) (hle q)) hstrict (Finset.sum_le_sum fun q _ => hle q)

/-- **Below the total of a strongly connected system the radius is below one.** Let `w` be a finite
coefficient table whose tree total `Z_w` is finite and positive at every rule, and let every rule be
reached from every rule through productions with nonzero coefficients. At every point
`y ∈ [0, ∞)^V` with `y ≤ Z_w`, `y ≤ T_w(y)` and `y ≠ Z_w`: `y < Z_w` at every rule, and
`ρ(J^w_y) < 1`. -/
theorem realRadius_treeJacobian_lt_one_of_le_treeStep (w : ∀ T : V, G.Production T → ℝ≥0∞)
    (hw : ∀ T p, w T p ≠ ⊤) (hfin : ∀ T, treeTotal w T ≠ ⊤) (hpos : ∀ T, treeTotal w T ≠ 0)
    (hconn : ∀ R S, Relation.ReflTransGen
      (fun R S => ∃ p : G.Production R, w R p ≠ 0 ∧ G.mult R p S ≠ 0) R S)
    {y : V → ℝ} (hy0 : ∀ S, 0 ≤ y S) (hyle : ∀ S, ENNReal.ofReal (y S) ≤ treeTotal w S)
    (hsub : ∀ S, ENNReal.ofReal (y S) ≤ treeStep w (fun S => ENNReal.ofReal (y S)) S)
    (hne : ∃ S, ENNReal.ofReal (y S) ≠ treeTotal w S) :
    (∀ S, ENNReal.ofReal (y S) < treeTotal w S) ∧ (treeJacobian w y).realRadius < 1 := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hlt : ∀ S, ENNReal.ofReal (y S) < treeTotal w S := fun S => by
    induction hconn S S₀ using Relation.ReflTransGen.head_induction_on with
    | refl => exact lt_of_le_of_ne (hyle S₀) hS₀
    | head h _ ih =>
      obtain ⟨p, hp, hS⟩ := h
      exact lt_treeTotal_of_reference w hfin hpos hyle hsub hp hS ih
  refine ⟨hlt, ?_⟩
  have h := componentRadius_treeJacobian_lt_one w hw hy0 hyle (C := Finset.univ)
    (fun T _ => hlt T) fun T _ => hfin T
  rwa [componentRadius_eq, Finset.coe_univ, blockOn_univ] at h

end PricedGrammars.TreeSystem
