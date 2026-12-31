/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.BoltzmannMean
public import PricedGrammars.Pricing.SizeTargetReading
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.OrderOneGap
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning

/-!
# The parameter rule of the size-tilted reading, and the recast at a size target

For a weight table `ω ≥ 0` on a grammar `G` and a start `s`, the expected size of the size-tilted
reading at a parameter `x` is `n̄_ω(x) = Σ_τ |τ|·x^{|τ|}·Π_τ ω / Z^x_s`
(`Skeleton.sizeTiltExpectedSize`). Below the radius of convergence it is the mean size of a
Boltzmann model whose objects are the derivations from `s`, weighted by the table
(`Boltzmann.meanSize`), so it is `x·∂_x Z^x_s / Z^x_s`, continuous, and strictly increasing unless
the sizes of positive weight are at most one. It tends to the least size of positive weight as
`x → 0` and to infinity at a finite radius of convergence. Hence every target between those two
values is met by exactly one parameter below the radius of convergence. This module proves that
parameter rule at a general table, then the target rule of RECAST and IMPORT: RECAST returns the
rows of the reading at the target's parameter (the recast table), and IMPORT, reading them exactly,
installs the shares the chart reads off them; the exact case `x = 1` when the radius of convergence
exceeds `1`, the default target `n̄_U` (the expected size of the equal-share pricing at the unit
charge on the live support) otherwise, and the flat base as the table `ω ≡ 1`.

## Main results

* `Skeleton.sizeTiltExpectedSize_eq_ofReal_meanSize` — below the radius of convergence `n̄_ω` is the
  Boltzmann mean size of the table's size series.
* `Skeleton.hasDerivAt_toReal_sizeTransform` — below the radius of convergence
  `∂_x Z^x_s = n̄_ω(x)·Z^x_s / x`.
* `Skeleton.sizeTiltExpectedSize_ne_top_of_mem_belowWall`,
  `Skeleton.continuousOn_sizeTiltExpectedSize`,
  `Skeleton.strictMonoOn_sizeTiltExpectedSize`,
  `Skeleton.monotoneOn_sizeTiltExpectedSize` — below the radius of convergence `n̄_ω` is finite,
  continuous and monotone, strictly increasing when two sizes carry positive weight.
* `Skeleton.sizeTiltExpectedSize_eq_sInf_of_subsingleton` — with at most one size of positive
  weight, `n̄_ω` is that size (or `0`) below the radius of convergence.
* `Skeleton.tendsto_sizeTiltExpectedSize_zero` — as `x → 0⁺`, `n̄_ω` tends to the least size
  of positive weight (`0` when there is none).
* `Skeleton.sizeTransform_ne_top_of_bdd_sizeTiltExpectedSize` — from a live start, at a finite
  radius of convergence, a bound on `n̄_ω` below the radius of convergence keeps the transform
  finite at the radius of convergence.
* `Skeleton.tendsto_sizeTiltExpectedSize_wall` — on a grammar, at a finite radius of
  convergence `n̄_ω` tends to infinity.
* `Skeleton.existsUnique_sizeTiltExpectedSize_eq` — every target strictly between the least
  size of positive weight and the supremum of `n̄_ω` below the radius of convergence is met by
  exactly one parameter below the radius of convergence.
* `Skeleton.sizeTiltRows_liveTable_install` — on a grammar, for such a target
  the shares the chart reads off the reading at its parameter (`chartInv`) form, at every positive
  charge of the live support, a share vector the chart prices to the reading.
* `Skeleton.sizeTiltRows_one_exact` — when the radius of convergence exceeds `1`, the reading at `1`
  is the named law of the table, with finite expected size, and outside the
  one-size case `1` is the only parameter below the radius of convergence meeting the target
  `n̄_ω(1)`.
* `Skeleton.sizeTilt_defaultTarget` — on a grammar, when the radius of convergence is
  at most `1` or `n̄_ω(1)` is infinite, the expected size `n̄_U` of the equal-share pricing at the
  unit charge on the live support is a target of the parameter rule, met by exactly one parameter.
* `Skeleton.flatTable_sizeTarget` — on a productive grammar preconditioned at
  `s`, at the table `ω ≡ 1`: the sizes of positive weight are the attainable sizes, the tuned
  Boltzmann parameter is the one parameter below the radius of convergence whose expected size is
  `n̄_U` (outside the one-size case), every parameter gives its rows in the one-size case, and its
  share vector is the one the chart reads off its rows at the unit charge.

## Modeling decisions

* **`n̄_ω` lives in `[0, ∞]`.** It is `sizeTiltExpectedSize`; below the radius of convergence it is
  the `ENNReal.ofReal` of the real mean size, which is how continuity and monotonicity are read.
* **The one-size case** is that the set `{n | W_n ≠ 0}` of sizes of positive weight
  (`W_n = Skeleton.strataSum ω s n 1`) is a subsingleton; the least size of positive weight is
  its `sInf`, which is `0` when the set is empty.
* **The limit at the radius of convergence is read at a finite radius of convergence** given as
  `G.sizeWall ω s = ENNReal.ofReal ρ`, and `x → x_ω` is `𝓝[<] ρ`; the supremum of `n̄_ω` is taken
  over `(0, x_ω)` in `[0, ∞]`.
* **The default target** is the from-zero solve at the start of the equal-share
  pricing at the unit charge of the live support (`chargedLfp unitCharge equalShares`),
  read in `[0, ∞]` through `ENNReal.ofReal`.
* **The live support is formed from the statement's own hypotheses.** A target strictly below the
  supremum of `n̄_ω`, and the default target's case, each give a live start
  (`Skeleton.treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize`,
  `Skeleton.treeTotal_ne_zero_of_sizeWall_le_one_or`); on a grammar the live support
  is the one `Skeleton.isMaskProductive_liveTable` forms there, so no hypothesis is added.
* **Rows name a law; the share vector is installed.** The recast table is the reading's rows on the
  live support; what IMPORT installs, reading them exactly, is the share vector the chart reads off
  them, `chartInv γ`.

## Scope

* The derivative, finiteness, continuity, monotonicity, the limit at `0` and the existence and
  uniqueness of a parameter carry only `ω ≥ 0`.
* Strict monotonicity, and the uniqueness of the parameter at the target `n̄_ω(1)`, are claimed
  only when two sizes carry positive weight; at an infinite radius of convergence no limit of `n̄_ω`
  is claimed.
* The default target is proved to be a target only in its case (radius of convergence at most `1`,
  or `n̄_ω(1)` infinite); the exact case only when the radius of convergence exceeds `1`.
* The flat clauses are stated on a productive grammar preconditioned at the start,
  and are read on the grammar itself, not on a live support.

## Tags

parameter rule, expected size, Boltzmann mean, radius of convergence, intermediate value, chart,
flat base
-/
@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The size series of a table as a Boltzmann model -/

/-- Below the radius of convergence the weighted size series of a nonnegative table is a summable
real series. Here the parameter is nonnegative. -/
theorem summable_prob_mul_pow_of_lt_sizeWall {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {y : ℝ} (hy : 0 ≤ y)
    (hyw : ENNReal.ofReal y < G.sizeWall ω s) :
    Summable fun τ : G.Derivation s => τ.prob ω * y ^ nodeCount τ := by
  have h := ENNReal.summable_toReal (show (∑' τ : G.Derivation s,
    ENNReal.ofReal y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) ≠ ⊤ from
    sizeTransform_ne_top_of_lt_sizeWall hyw)
  refine h.congr fun τ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hy,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hω τ), mul_comm]

/-- The real value of the size transform is the zeroth moment of the table's size series. Here the
table `ω` is nonnegative and the parameter is nonnegative. -/
theorem toReal_sizeTransform_eq_moment {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {y : ℝ} (hy : 0 ≤ y) :
    (sizeTransform G ω y s).toReal =
      Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 y := by
  rw [Boltzmann.moment_zero, sizeTransform, ENNReal.tsum_toReal_eq fun τ =>
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top]
  refine tsum_congr fun τ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hy,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hω τ), mul_comm]

/-- A vanishing zeroth moment at a positive point leaves every weight zero. Here the table `ω` is
nonnegative and the point is below the radius of convergence. -/
theorem prob_eq_zero_of_moment_zero_eq_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {y : ℝ} (hy : 0 < y)
    (hyw : ENNReal.ofReal y < G.sizeWall ω s)
    (h0 : Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 y = 0)
    (τ : G.Derivation s) : τ.prob ω = 0 := by
  by_contra hτ
  have hpos := Boltzmann.moment_zero_pos (a := fun τ : G.Derivation s => nodeCount τ)
    (fun σ => Derivation.prob_nonneg hω σ)
    (lt_of_le_of_ne (Derivation.prob_nonneg hω τ) (Ne.symm hτ)) hy
    (summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw)
  exact hpos.ne' h0

/-- **The expected size of the size tilt is the Boltzmann mean size** of the table's size series,
below the radius of convergence. Here the table `ω` is nonnegative and the parameters are positive.
-/
theorem sizeTiltExpectedSize_eq_ofReal_meanSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall ω s) :
    G.sizeTiltExpectedSize ω x s = ENNReal.ofReal
      (Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) x) := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  have h1 := Boltzmann.summable_moment hw
    (fun y hy hyw => summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw) hx hxw 1
  have hZ : sizeTransform G ω x s = ENNReal.ofReal
      (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 x) := by
    rw [← toReal_sizeTransform_eq_moment hω hx.le,
      ENNReal.ofReal_toReal (sizeTransform_ne_top_of_lt_sizeWall hxw)]
  have hN : (∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
      (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob ω))) = ENNReal.ofReal
      (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 1 x) := by
    rw [Boltzmann.moment, ENNReal.ofReal_tsum_of_nonneg
      (fun τ => mul_nonneg (mul_nonneg (hw τ) (by positivity)) (by positivity)) h1]
    refine tsum_congr fun τ => ?_
    rw [pow_one, ENNReal.ofReal_mul (mul_nonneg (hw τ) (by positivity)),
      ENNReal.ofReal_mul (hw τ), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx.le]
    ring
  rw [sizeTiltExpectedSize, hN, hZ, Boltzmann.meanSize]
  rcases (Boltzmann.moment_nonneg hw 0 hx.le).eq_or_lt with h0 | h0
  · have hw0 := prob_eq_zero_of_moment_zero_eq_zero hω hx hxw h0.symm
    have h10 : Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
        (fun τ => nodeCount τ) 1 x = 0 := by
      simp [Boltzmann.moment, hw0]
    rw [← h0, h10, div_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
  · exact (ENNReal.ofReal_div_of_pos h0).symm

/-! ### The parameter rule -/

/-- **The derivative of the transform is the expected size times the transform over `x`**:
`∂_x Z^x_s = n̄_ω(x)·Z^x_s / x` below the radius of convergence. Here the table `ω` is nonnegative,
the parameter `x` is positive and `Z^x_s` is the size transform from the start `s`. -/
theorem hasDerivAt_toReal_sizeTransform {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) :
    HasDerivAt (fun y : ℝ => (sizeTransform G ω y s).toReal)
      ((G.sizeTiltExpectedSize ω x s).toReal * (sizeTransform G ω x s).toReal / x) x := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall ω s →
      Summable fun τ : G.Derivation s => τ.prob ω * y ^ nodeCount τ :=
    fun y hy hyw => summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw
  have hd := Boltzmann.hasDerivAt_moment (a := fun τ : G.Derivation s => nodeCount τ) hw hsum
    hx.1 hx.2 0
  have heq : (fun y : ℝ => (sizeTransform G ω y s).toReal) =ᶠ[𝓝 x]
      Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 := by
    filter_upwards [(Boltzmann.isOpen_domain (G.sizeWall ω s)).mem_nhds hx] with y hy
    exact toReal_sizeTransform_eq_moment hω hy.1.le
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [sizeTiltExpectedSize_eq_ofReal_meanSize hω hx.1 hx.2,
    ENNReal.toReal_ofReal (Boltzmann.meanSize_nonneg hw hx.1.le),
    toReal_sizeTransform_eq_moment hω hx.1.le, Boltzmann.meanSize]
  rcases (Boltzmann.moment_nonneg hw 0 hx.1.le).eq_or_lt with h0 | h0
  · have hw0 := prob_eq_zero_of_moment_zero_eq_zero hω hx.1 hx.2 h0.symm
    simp [Boltzmann.moment, hw0]
  · field_simp

/-- **Below the radius of convergence the expected size is finite.** Here the table `ω` is
nonnegative and the parameters are positive. -/
theorem sizeTiltExpectedSize_ne_top_of_mem_belowWall {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) :
    G.sizeTiltExpectedSize ω x s ≠ ⊤ := by
  rw [sizeTiltExpectedSize_eq_ofReal_meanSize hω hx.1 hx.2]
  exact ENNReal.ofReal_ne_top

/-- The mean size of the table's size series is continuous below the radius of convergence. Here the
table `ω` is nonnegative and the parameters are positive. -/
theorem continuousOn_meanSize_prob {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) :
    ContinuousOn (Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ))
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  by_cases h : ∃ τ : G.Derivation s, 0 < τ.prob ω
  · obtain ⟨τ, hτ⟩ := h
    exact Boltzmann.continuousOn_meanSize hw hτ
      fun y hy hyw => summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw
  · push Not at h
    have hw0 : ∀ τ : G.Derivation s, τ.prob ω = 0 := fun τ => le_antisymm (h τ) (hw τ)
    have hconst : Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω)
        (fun τ => nodeCount τ) = fun _ => 0 := by
      funext y
      simp [Boltzmann.meanSize, Boltzmann.moment, hw0]
    rw [hconst]
    exact continuousOn_const

/-- **The expected size is continuous below the radius of convergence.** Here the table `ω` is
nonnegative and the parameters are positive. -/
theorem continuousOn_sizeTiltExpectedSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ContinuousOn (fun x : ℝ => G.sizeTiltExpectedSize ω x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
  (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_meanSize_prob hω s)).congr
    fun _ hx => sizeTiltExpectedSize_eq_ofReal_meanSize hω hx.1 hx.2

/-- **The expected size is strictly increasing below the radius of convergence** unless the sizes of
positive weight are at most one. Here the table `ω` is nonnegative and the parameters are positive.
-/
theorem strictMonoOn_sizeTiltExpectedSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V}
    (hL : ¬ {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton) :
    StrictMonoOn (fun x : ℝ => G.sizeTiltExpectedSize ω x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  obtain ⟨n₁, h₁, n₂, h₂, hne⟩ := Set.not_subsingleton_iff.1 hL
  obtain ⟨τ₁, hτ₁, hp₁⟩ := exists_prob_pos_of_strataSum_ne_zero hω h₁
  obtain ⟨τ₂, hτ₂, hp₂⟩ := exists_prob_pos_of_strataSum_ne_zero hω h₂
  have hmono := Boltzmann.strictMonoOn_meanSize (a := fun τ : G.Derivation s => nodeCount τ) hw
    (fun y hy hyw => summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw) hp₁ hp₂
    (by simp only [hτ₁, hτ₂]; exact hne)
  intro x hx y hy hxy
  simp only
  rw [sizeTiltExpectedSize_eq_ofReal_meanSize hω hx.1 hx.2,
    sizeTiltExpectedSize_eq_ofReal_meanSize hω hy.1 hy.2]
  have hlt := hmono hx hy hxy
  exact (ENNReal.ofReal_lt_ofReal_iff ((Boltzmann.meanSize_nonneg hw hx.1.le).trans_lt hlt)).2 hlt

/-- **In the one-size case the expected size is constant** below the radius of convergence: it is
the one size of positive weight (or `0` when no derivation has positive weight). Here the table `ω`
is nonnegative and the parameters are positive. -/
theorem sizeTiltExpectedSize_eq_sInf_of_subsingleton {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V}
    (hL : {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton) {x : ℝ}
    (hx : x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) :
    G.sizeTiltExpectedSize ω x s = ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞) := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  rw [sizeTiltExpectedSize_eq_ofReal_meanSize hω hx.1 hx.2]
  have hmem : ∀ τ : G.Derivation s, 0 < τ.prob ω →
      nodeCount τ ∈ {n : ℕ | G.strataSum ω s n 1 ≠ 0} := by
    intro τ hτ
    change G.strataSum ω s (nodeCount τ) 1 ≠ 0
    rw [strataSum_one_eq]
    intro h0
    have := ENNReal.tsum_eq_zero.1 h0 τ
    rw [if_pos rfl, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 hτ)
  by_cases h : ∃ τ : G.Derivation s, 0 < τ.prob ω
  · obtain ⟨τ, hτ⟩ := h
    have hN : sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} = nodeCount τ :=
      le_antisymm (Nat.sInf_le (hmem τ hτ)) (le_of_eq (hL (hmem τ hτ)
        (Nat.sInf_mem ⟨_, hmem τ hτ⟩)))
    rw [hN, Boltzmann.meanSize_eq_of_forall hw (n := nodeCount τ)
      (fun σ hσ => hL (hmem σ hσ) (hmem τ hτ)) hτ hx.1
      (summable_prob_mul_pow_of_lt_sizeWall hω hx.1.le hx.2), ENNReal.ofReal_natCast]
  · push Not at h
    have hw0 : ∀ τ : G.Derivation s, τ.prob ω = 0 := fun τ => le_antisymm (h τ) (hw τ)
    have hN : {n : ℕ | G.strataSum ω s n 1 ≠ 0} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      rw [strataSum_one_eq]
      exact ENNReal.tsum_eq_zero.2 fun τ => by simp [hw0]
    rw [hN, Nat.sInf_empty]
    simp [Boltzmann.meanSize, Boltzmann.moment, hw0]

/-- **The expected size is monotone below the radius of convergence.** Here the table `ω` is
nonnegative and the parameters are positive. -/
theorem monotoneOn_sizeTiltExpectedSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    MonotoneOn (fun x : ℝ => G.sizeTiltExpectedSize ω x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} := by
  by_cases hL : {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton
  · intro x hx y hy _
    simp only
    rw [sizeTiltExpectedSize_eq_sInf_of_subsingleton hω hL hx,
      sizeTiltExpectedSize_eq_sInf_of_subsingleton hω hL hy]
  · exact (strictMonoOn_sizeTiltExpectedSize hω hL).monotoneOn

/-- A derivation of positive weight has a size of positive weight. -/
theorem strataSum_nodeCount_ne_zero {ω : G.ProdFun} {s : V} {τ : G.Derivation s}
    (hτ : ENNReal.ofReal (τ.prob ω) ≠ 0) : G.strataSum ω s (nodeCount τ) 1 ≠ 0 := by
  rw [strataSum_one_eq]
  intro h0
  have := ENNReal.tsum_eq_zero.1 h0 τ
  rw [if_pos rfl] at this
  exact hτ this

/-- **As `x → 0` the expected size tends to the least size of positive weight** (to `0` when no
derivation has positive weight). Here the table `ω` is nonnegative. -/
theorem tendsto_sizeTiltExpectedSize_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize ω x s) (𝓝[>] (0 : ℝ))
      (𝓝 ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞)) := by
  obtain ⟨x₁, -, hx₁pos, hx₁w⟩ := ENNReal.lt_iff_exists_real_btwn.1 (sizeWall_pos hω s)
  have hx₁ : 0 < x₁ := ENNReal.ofReal_pos.1 hx₁pos
  rcases Set.eq_empty_or_nonempty {n : ℕ | G.strataSum ω s n 1 ≠ 0} with hN | hN
  · have hW0 : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob ω) = 0 := fun τ => by
      by_contra h
      have hmem : nodeCount τ ∈ {n : ℕ | G.strataSum ω s n 1 ≠ 0} := strataSum_nodeCount_ne_zero h
      rw [hN] at hmem
      exact hmem
    rw [hN, Nat.sInf_empty, Nat.cast_zero]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun y => ?_)
    simp [sizeTiltExpectedSize, hW0]
  set m := sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} with hmdef
  obtain ⟨τm, hτm', hpm⟩ := exists_prob_pos_of_strataSum_ne_zero hω (Nat.sInf_mem hN)
  have hτm : nodeCount τm = m := hτm'
  have hm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob ω) ≠ 0 → m ≤ nodeCount τ :=
    fun τ h => Nat.sInf_le (strataSum_nodeCount_ne_zero h)
  set X₁ := ENNReal.ofReal x₁ with hX₁
  have hWm0 : ENNReal.ofReal (τm.prob ω) ≠ 0 := (ENNReal.ofReal_pos.2 hpm).ne'
  set K : ℝ≥0∞ := ∑' τ : G.Derivation s, ((nodeCount τ - m : ℕ) : ℝ≥0∞) *
    (X₁ ^ (nodeCount τ - m) * ENNReal.ofReal (τ.prob ω)) with hKdef
  have hK : K ≠ ⊤ := by
    have hle : X₁ ^ m * K ≤ ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
        (X₁ ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) := by
      rw [hKdef, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      by_cases hτ : ENNReal.ofReal (τ.prob ω) = 0
      · simp [hτ]
      · calc X₁ ^ m * (((nodeCount τ - m : ℕ) : ℝ≥0∞) *
              (X₁ ^ (nodeCount τ - m) * ENNReal.ofReal (τ.prob ω)))
            = ((nodeCount τ - m : ℕ) : ℝ≥0∞) *
              (X₁ ^ (m + (nodeCount τ - m)) * ENNReal.ofReal (τ.prob ω)) := by ring
          _ = ((nodeCount τ - m : ℕ) : ℝ≥0∞) *
              (X₁ ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) := by
            rw [Nat.add_sub_cancel' (hm τ hτ)]
          _ ≤ (nodeCount τ : ℝ≥0∞) * (X₁ ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) := by
            gcongr
            exact_mod_cast Nat.sub_le _ _
    have hfin := tsum_nodeCount_mul_sizeTerm_ne_top hx₁.le hx₁w
    intro hKtop
    rw [hKtop, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx₁).ne')] at hle
    exact hfin (top_le_iff.1 hle)
  set K' : ℝ≥0∞ := K * (ENNReal.ofReal (τm.prob ω))⁻¹ with hK'def
  have hK' : K' ≠ ⊤ := ENNReal.mul_ne_top hK (ENNReal.inv_ne_top.2 hWm0)
  have hKK : K = ENNReal.ofReal (τm.prob ω) * K' := by
    rw [hK'def, mul_comm K, ← mul_assoc, ENNReal.mul_inv_cancel hWm0 ENNReal.ofReal_ne_top,
      one_mul]
  have hYm : ∀ y : ℝ, ENNReal.ofReal y ^ m * ENNReal.ofReal (τm.prob ω) ≤
      sizeTransform G ω y s := fun y => by
    rw [← hτm]
    exact ENNReal.le_tsum (f := fun τ : G.Derivation s =>
      ENNReal.ofReal y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) τm
  have hup : ∀ y : ℝ, 0 < y → y ≤ x₁ →
      G.sizeTiltExpectedSize ω y s ≤ m + ENNReal.ofReal (y / x₁) * K' := by
    intro y hy hyx
    set Y := ENNReal.ofReal y with hY
    have hpow : ∀ k : ℕ, (k : ℝ≥0∞) * Y ^ k ≤
        ENNReal.ofReal (y / x₁) * ((k : ℝ≥0∞) * X₁ ^ k) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hreal : y ^ k ≤ (y / x₁) * x₁ ^ k := by
          have h1 : y ^ (k - 1) ≤ x₁ ^ (k - 1) := pow_le_pow_left₀ hy.le hyx _
          calc y ^ k = y * y ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            _ ≤ y * x₁ ^ (k - 1) := mul_le_mul_of_nonneg_left h1 hy.le
            _ = (y / x₁) * x₁ ^ k := by
              rw [div_mul_eq_mul_div, eq_div_iff hx₁.ne', mul_assoc, ← pow_succ,
                Nat.sub_add_cancel hk]
        have hY' : Y ^ k ≤ ENNReal.ofReal (y / x₁) * X₁ ^ k := by
          rw [hY, hX₁, ← ENNReal.ofReal_pow hy.le, ← ENNReal.ofReal_pow hx₁.le,
            ← ENNReal.ofReal_mul (div_nonneg hy.le hx₁.le)]
          exact ENNReal.ofReal_le_ofReal hreal
        calc (k : ℝ≥0∞) * Y ^ k ≤ (k : ℝ≥0∞) * (ENNReal.ofReal (y / x₁) * X₁ ^ k) := by gcongr
          _ = ENNReal.ofReal (y / x₁) * ((k : ℝ≥0∞) * X₁ ^ k) := by ring
    have hterm : ∀ τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
        (Y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) ≤
        (m : ℝ≥0∞) * (Y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) +
          Y ^ m * (ENNReal.ofReal (y / x₁) * (((nodeCount τ - m : ℕ) : ℝ≥0∞) *
            (X₁ ^ (nodeCount τ - m) * ENNReal.ofReal (τ.prob ω)))) := by
      intro τ
      by_cases hτ : ENNReal.ofReal (τ.prob ω) = 0
      · simp [hτ]
      have hsplit : nodeCount τ = m + (nodeCount τ - m) := (Nat.add_sub_cancel' (hm τ hτ)).symm
      calc (nodeCount τ : ℝ≥0∞) * (Y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω))
          = (m : ℝ≥0∞) * (Y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) +
            Y ^ m * ((((nodeCount τ - m : ℕ) : ℝ≥0∞) * Y ^ (nodeCount τ - m)) *
              ENNReal.ofReal (τ.prob ω)) := by
            conv_lhs => rw [hsplit]
            rw [Nat.cast_add, add_mul, ← hsplit]
            congr 1
            rw [hsplit, pow_add, Nat.add_sub_cancel_left]
            ring
        _ ≤ _ := by
            refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
            calc (((nodeCount τ - m : ℕ) : ℝ≥0∞) * Y ^ (nodeCount τ - m)) *
                  ENNReal.ofReal (τ.prob ω)
                ≤ (ENNReal.ofReal (y / x₁) * (((nodeCount τ - m : ℕ) : ℝ≥0∞) *
                    X₁ ^ (nodeCount τ - m))) * ENNReal.ofReal (τ.prob ω) :=
                  mul_le_mul' (hpow _) le_rfl
              _ = _ := by ring
    rw [sizeTiltExpectedSize]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
          (ENNReal.ofReal y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω))
        ≤ ∑' τ : G.Derivation s, ((m : ℝ≥0∞) * (Y ^ nodeCount τ * ENNReal.ofReal (τ.prob ω)) +
          Y ^ m * (ENNReal.ofReal (y / x₁) * (((nodeCount τ - m : ℕ) : ℝ≥0∞) *
            (X₁ ^ (nodeCount τ - m) * ENNReal.ofReal (τ.prob ω))))) :=
          ENNReal.tsum_le_tsum hterm
      _ = (m : ℝ≥0∞) * sizeTransform G ω y s + Y ^ m * (ENNReal.ofReal (y / x₁) * K) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
          rfl
      _ = (m : ℝ≥0∞) * sizeTransform G ω y s +
          (Y ^ m * ENNReal.ofReal (τm.prob ω)) * (ENNReal.ofReal (y / x₁) * K') := by
          rw [hKK]
          ring
      _ ≤ (m : ℝ≥0∞) * sizeTransform G ω y s +
          sizeTransform G ω y s * (ENNReal.ofReal (y / x₁) * K') := by
          gcongr
          exact hYm y
      _ = (m + ENNReal.ofReal (y / x₁) * K') * sizeTransform G ω y s := by ring
  have hlow : ∀ y : ℝ, 0 < y → y ≤ x₁ → (m : ℝ≥0∞) ≤ G.sizeTiltExpectedSize ω y s := by
    intro y hy hyx
    have hyw : ENNReal.ofReal y < G.sizeWall ω s :=
      (ENNReal.ofReal_le_ofReal hyx).trans_lt hx₁w
    have hC := sizeTransform_ne_top_of_lt_sizeWall hyw
    have hZ0 : sizeTransform G ω y s ≠ 0 :=
      (lt_of_lt_of_le (ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.2 hy).ne') hWm0)
        (hYm y)).ne'
    rw [sizeTiltExpectedSize, ENNReal.le_div_iff_mul_le (Or.inl hZ0) (Or.inl hC), sizeTransform,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : ENNReal.ofReal (τ.prob ω) = 0
    · simp [hτ]
    · exact mul_le_mul_left (by exact_mod_cast hm τ hτ) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun y : ℝ => (m : ℝ≥0∞) + ENNReal.ofReal (y / x₁) * K') tendsto_const_nhds ?_ ?_ ?_
  · have hlim : Tendsto (fun y : ℝ => (m : ℝ≥0∞) + ENNReal.ofReal (y / x₁) * K') (𝓝[>] 0)
        (𝓝 ((m : ℝ≥0∞) + ENNReal.ofReal (0 / x₁) * K')) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hK'))
      exact ((ENNReal.continuous_ofReal.comp (continuous_id.div_const x₁)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa using hlim
  · filter_upwards [Ioo_mem_nhdsGT hx₁] with y hy using hlow y hy.1 hy.2.le
  · filter_upwards [Ioo_mem_nhdsGT hx₁] with y hy using hup y hy.1 hy.2.le

/-- A table with no derivation of positive weight from `s` has an infinite radius of convergence.
Here the table `ω` is nonnegative. -/
theorem sizeWall_eq_top_of_treeTotal_eq_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s = 0) :
    G.sizeWall ω s = ⊤ := by
  have hZ : ∀ y : ℝ, sizeTransform G ω y s = 0 := fun y =>
    ENNReal.tsum_eq_zero.2 fun τ => by rw [prob_eq_zero_of_treeTotal_eq_zero hω hs τ]; simp
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hpos : (0 : ℝ) < r + 1 := by positivity
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (r + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ G.sizeWall ω s := ofReal_le_sizeWall hpos (by rw [hZ]; exact ENNReal.zero_ne_top)

/-- A table with no derivation of positive weight from `s` has expected size `0`. Here the table `ω`
is nonnegative. -/
theorem sizeTiltExpectedSize_eq_zero_of_treeTotal_eq_zero {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s = 0)
    (x : ℝ) : G.sizeTiltExpectedSize ω x s = 0 := by
  rw [sizeTiltExpectedSize, ENNReal.tsum_eq_zero.2 fun τ => by
    rw [prob_eq_zero_of_treeTotal_eq_zero hω hs τ]; simp, ENNReal.zero_div]

/-- **A bounded expected size keeps the transform finite at a finite radius of convergence**: the
logarithmic derivative of the transform is the expected size over `x`, so a bound on the expected
size bounds the transform below the radius of convergence, and the transform at the radius of
convergence is its limit from the left. Here `ω` is nonnegative, the start `s` carries a derivation
of positive weight and the radius of convergence is a positive real `ρ`. -/
theorem sizeTransform_ne_top_of_bdd_sizeTiltExpectedSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} (hs : NamedLaw.treeTotal ω s ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hW : G.sizeWall ω s = ENNReal.ofReal ρ) {a : ℝ≥0∞} (ha : a ≠ ⊤)
    (hbdd : ∀ y : ℝ, 0 < y → y < ρ → G.sizeTiltExpectedSize ω y s ≤ a) :
    sizeTransform G ω ρ s ≠ ⊤ := by
  have hw : ∀ τ : G.Derivation s, 0 ≤ τ.prob ω := fun τ => Derivation.prob_nonneg hω τ
  have hdom : ∀ y : ℝ, 0 < y → y < ρ → ENNReal.ofReal y < G.sizeWall ω s := fun y _ hyρ => by
    rw [hW]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hyρ
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall ω s →
      Summable fun τ : G.Derivation s => τ.prob ω * y ^ nodeCount τ :=
    fun y hy hyw => summable_prob_mul_pow_of_lt_sizeWall hω hy.le hyw
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ : G.Derivation s, 0 < τ.prob ω := by
    rw [NamedLaw.treeTotal_eq_sizeTransform ω hω, sizeTransform_one] at hs
    obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hs (ENNReal.tsum_eq_zero.2 h)
    exact ⟨τ, lt_of_le_of_ne (hw τ) (Ne.symm fun h => hτ (by rw [h, ENNReal.ofReal_zero]))⟩
  have hb : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  have hmean : ∀ y : ℝ, 0 < y → y < ρ → Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω)
      (fun τ => nodeCount τ) y ≤ a.toReal := fun y hy hyρ => by
    have h := hbdd y hy hyρ
    rw [sizeTiltExpectedSize_eq_ofReal_meanSize hω hy (hdom y hy hyρ)] at h
    exact (ENNReal.ofReal_le_iff_le_toReal ha).1 h
  have hM0 : ∀ y : ℝ, 0 < y → y < ρ → 0 < Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
      (fun τ => nodeCount τ) 0 y := fun y hy hyρ =>
    Boltzmann.moment_zero_pos hw hτ₀ hy (hsum y hy (hdom y hy hyρ))
  have hy₀ : 0 < ρ / 2 := half_pos hρ
  have hy₀ρ : ρ / 2 < ρ := half_lt_self hρ
  have hc : 0 ≤ a.toReal / (ρ / 2) := div_nonneg hb hy₀.le
  have hg : ∀ y : ℝ, 0 < y → y < ρ → HasDerivAt (fun y => a.toReal / (ρ / 2) * y -
      Real.log (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 y))
      (a.toReal / (ρ / 2) - (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
        (fun τ => nodeCount τ) 1 y / y) / Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
          (fun τ => nodeCount τ) 0 y) y := fun y hy hyρ => by
    have h1 := (hasDerivAt_id y).const_mul (a.toReal / (ρ / 2))
    rw [mul_one] at h1
    exact h1.sub ((Boltzmann.hasDerivAt_moment hw hsum hy (hdom y hy hyρ) 0).log
      (hM0 y hy hyρ).ne')
  have hmonoG : MonotoneOn (fun y => a.toReal / (ρ / 2) * y -
      Real.log (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 y))
      (Set.Ico (ρ / 2) ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ ρ)
      (fun y hy => (hg y (hy₀.trans_le hy.1) hy.2).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ico]
      exact fun y hy => (hg y (hy₀.trans hy.1) hy.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro y hy
      have hy0 : 0 < y := hy₀.trans hy.1
      rw [(hg y hy0 hy.2).deriv, sub_nonneg]
      have heq : (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 1 y
          / y) / Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) 0 y
          = Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) y / y
          := by
        rw [Boltzmann.meanSize]
        field_simp
      rw [heq]
      calc Boltzmann.meanSize (fun τ : G.Derivation s => τ.prob ω) (fun τ => nodeCount τ) y / y
          ≤ a.toReal / y := div_le_div_of_nonneg_right (hmean y hy0 hy.2) hy0.le
        _ ≤ a.toReal / (ρ / 2) := div_le_div_of_nonneg_left hb hy₀ hy.1.le
  set C := Real.log (Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
    (fun τ => nodeCount τ) 0 (ρ / 2)) + a.toReal / (ρ / 2) * ρ with hC
  have hbound : ∀ y : ℝ, ρ / 2 ≤ y → y < ρ → Boltzmann.moment (fun τ : G.Derivation s => τ.prob ω)
      (fun τ => nodeCount τ) 0 y ≤ Real.exp C := by
    intro y h1 h2
    have hmon := hmonoG ⟨le_rfl, hy₀ρ⟩ ⟨h1, h2⟩ h1
    simp only at hmon
    rw [← Real.exp_log (hM0 y (hy₀.trans_le h1) h2)]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (show y - ρ / 2 ≤ ρ by linarith) hc]
  have hlim := tendsto_tsum_mul_ofReal_pow_nhdsLT
    (fun τ : G.Derivation s => ENNReal.ofReal (τ.prob ω)) (fun _ => ENNReal.ofReal_ne_top)
    (fun τ => nodeCount τ) ρ
  have hcomm : ∀ y : ℝ, sizeTransform G ω y s = ∑' τ : G.Derivation s,
      ENNReal.ofReal (τ.prob ω) * ENNReal.ofReal y ^ nodeCount τ := fun y =>
    tsum_congr fun τ => mul_comm _ _
  have hle : sizeTransform G ω ρ s ≤ ENNReal.ofReal (Real.exp C) := by
    rw [hcomm]
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hy₀ρ] with y hy
    have hy0 : 0 < y := hy₀.trans hy.1
    rw [← hcomm, ← ENNReal.ofReal_toReal (sizeTransform_ne_top_of_lt_sizeWall
      (hdom y hy0 hy.2)), toReal_sizeTransform_eq_moment hω hy0.le]
    exact ENNReal.ofReal_le_ofReal (hbound y hy.1.le hy.2)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- **At a finite radius of convergence the expected size tends to infinity**: either the transform
diverges at the radius of convergence, and a bounded expected size would keep it finite, or it
converges there, and the tilt at the radius of convergence has infinite expected size (it is
critical on the live support). Here the table `ω` is nonnegative. -/
theorem tendsto_sizeTiltExpectedSize_wall {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ∀ ρ : ℝ, G.sizeWall ω s = ENNReal.ofReal ρ →
      Tendsto (fun x : ℝ => G.sizeTiltExpectedSize ω x s) (𝓝[<] ρ) (𝓝 ⊤) := by
  intro ρ hW
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_pos hω s)
  by_cases hs : NamedLaw.treeTotal ω s = 0
  · have h := sizeWall_eq_top_of_treeTotal_eq_zero hω hs
    rw [hW] at h
    exact absurd h ENNReal.ofReal_ne_top
  by_cases hZ : sizeTransform G ω ρ s = ⊤
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => absurd hb not_top_lt⟩
    by_contra hev
    have hfreq : ∃ᶠ y in 𝓝[<] ρ, G.sizeTiltExpectedSize ω y s ≤ a := by
      rw [Filter.not_eventually] at hev
      exact hev.mono fun y hy => not_lt.1 hy
    have hbdd : ∀ y : ℝ, 0 < y → y < ρ → G.sizeTiltExpectedSize ω y s ≤ a := by
      intro y hy hyρ
      obtain ⟨z, hz, hyz, hzρ⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT hyρ)).exists
      have hdz : ∀ u : ℝ, 0 < u → u < ρ → ENNReal.ofReal u < G.sizeWall ω s := fun u _ huρ => by
        rw [hW]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 huρ
      exact (monotoneOn_sizeTiltExpectedSize hω s ⟨hy, hdz y hy hyρ⟩
        ⟨hy.trans hyz, hdz z (hy.trans hyz) hzρ⟩ hyz.le).trans hz
    exact sizeTransform_ne_top_of_bdd_sizeTiltExpectedSize hω hs hρ hW (ne_top_of_lt ha) hbdd hZ
  · have hk := isMaskProductive_liveTable hω hs
    obtain ⟨hpre, hP⟩ := restrictToKept_isPreconditioned_productive G _ hk
    have hWH := (sizeWall_liveTableRead hω hs).trans hW
    have hZH : sizeTransform (G.liveTableSkeleton ω s hk) (G.liveTableRead ω ω s hk) ρ
        (G.liveTableStart ω s hk) ≠ ⊤ := by
      rw [sizeTransform_liveTableRead_of_treeTotal_ne_zero hω]
      exact hZ
    have htop := sizeTiltExpectedSize_eq_top_of_sizeWall_eq hP hpre
      (liveTableRead_pos ω s hk) hρ hWH hZH
    rw [sizeTiltExpectedSize_liveTableRead hω hs] at htop
    rw [← htop]
    exact tendsto_sizeTiltExpectedSize_nhdsLT hZ
      (sizeTransform_pos_of_treeTotal_ne_zero hω hρ hs).ne'

/-- **Every target strictly between the least size of positive weight and the supremum of the
expected sizes below the radius of convergence is met by exactly one parameter below the radius of
convergence.** -/
theorem existsUnique_sizeTiltExpectedSize_eq {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ∀ L : ℝ≥0∞, ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞) < L →
      L < (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
        G.sizeTiltExpectedSize ω y s) →
      ∃! x : ℝ, x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} ∧
        G.sizeTiltExpectedSize ω x s = L := by
  intro L hL1 hL2
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 hL2
  obtain ⟨hbD, hbL⟩ := lt_iSup_iff.1 hb
  have hL : ¬ {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton := by
    intro hsub
    rw [sizeTiltExpectedSize_eq_sInf_of_subsingleton hω hsub hbD] at hbL
    exact lt_irrefl _ (hL1.trans hbL)
  have hdom0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} := by
    have h0 : ENNReal.ofReal 0 < G.sizeWall ω s := by
      rw [ENNReal.ofReal_zero]
      exact sizeWall_pos hω s
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds h0)] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  obtain ⟨a, haD, haL⟩ :=
    (hdom0.and ((tendsto_sizeTiltExpectedSize_zero hω s).eventually (gt_mem_nhds hL1))).exists
  have hmono := strictMonoOn_sizeTiltExpectedSize hω hL
  have hab : a ≤ b := by
    by_contra h
    exact absurd (haL.trans hbL) (not_lt.2 ((hmono.le_iff_le hbD haD).2 (le_of_lt (not_le.1 h))))
  have hsub : Set.Icc a b ⊆ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
    (Boltzmann.ordConnected_domain _).out haD hbD
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hab
    ((continuousOn_sizeTiltExpectedSize hω s).mono hsub) ⟨haL.le, hbL.le⟩
  exact ⟨x, ⟨hsub hx, hxt⟩, fun y hy => hmono.injOn hy.1 (hsub hx) (hy.2.trans hxt.symm)⟩

/-! ### The recast and the import: the target rule -/

/-- **A target below the supremum of the expected sizes has a live start**: if some target lies
strictly below the supremum of the expected sizes below the radius of convergence, the start carries
a derivation of positive weight. Here the table `ω` is nonnegative. -/
theorem treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {L : ℝ≥0∞}
    (hL : L < (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
        G.sizeTiltExpectedSize ω y s)) :
    NamedLaw.treeTotal ω s ≠ 0 := by
  intro h0
  have hsup : (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
      G.sizeTiltExpectedSize ω y s) = 0 := by
    simp [sizeTiltExpectedSize_eq_zero_of_treeTotal_eq_zero hω h0]
  rw [hsup] at hL
  exact absurd hL (not_lt.2 zero_le)

/-- **The default target's case has a live start**: when the radius of convergence is at most `1` or
the expected size at `1` is infinite, the start carries a derivation of positive weight. Here the
table `ω` is nonnegative. -/
theorem treeTotal_ne_zero_of_sizeWall_le_one_or {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V}
    (hcase : G.sizeWall ω s ≤ 1 ∨ G.sizeTiltExpectedSize ω 1 s = ⊤) :
    NamedLaw.treeTotal ω s ≠ 0 := by
  intro h0
  rcases hcase with h | h
  · rw [sizeWall_eq_top_of_treeTotal_eq_zero hω h0] at h
    exact absurd h (by simp)
  · rw [sizeTiltExpectedSize_eq_zero_of_treeTotal_eq_zero hω h0] at h
    exact ENNReal.zero_ne_top h

/-- **The recast table at the target's parameter, imported exactly, installs the shares the chart
reads off it**:
every target of the parameter rule is met by exactly one `x(L)` below the radius of convergence, and
at every positive charge of the live support the shares the chart reads off the reading's rows at
`x(L)` form a share vector the chart prices to the reading. -/
theorem sizeTiltRows_liveTable_install [DecidableEq V] (ω : G.ProdFun)
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V) :
    ∀ L : ℝ≥0∞, ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞) < L →
      ∀ hL2 : L < (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
        G.sizeTiltExpectedSize ω y s),
      ∃ x : ℝ, (x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} ∧
          G.sizeTiltExpectedSize ω x s = L) ∧
        (∀ y : ℝ, y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} →
          G.sizeTiltExpectedSize ω y s = L → y = x) ∧
        ∀ γ : (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).ProdFun,
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).IsPositiveCharge γ →
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).IsShareVector
            ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
              (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).chartInv γ
              (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω
                (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2)))) ∧
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).chart γ
            ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
              (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2))).chartInv γ
              (G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω
                (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2)))) =
            G.liveTableRead ω (G.sizeTiltRows ω x) s (isMaskProductive_liveTable hω
              (treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2)) := by
  intro L hL1 hL2
  obtain ⟨x, hx, huniq⟩ := existsUnique_sizeTiltExpectedSize_eq hω s L hL1 hL2
  have hs := treeTotal_ne_zero_of_lt_iSup_sizeTiltExpectedSize hω hL2
  obtain ⟨-, -, -, -, -, -, -, hchart⟩ :=
    sizeTiltRows_liveTable_door ω hω s hs x hx.1.1 hx.1.2
  exact ⟨x, hx, fun y hy hyL => huniq y ⟨hy, hyL⟩,
    fun γ hγ => ⟨(hchart γ hγ).1, (hchart γ hγ).2.1⟩⟩

/-- **The exact case**: when the radius of convergence exceeds `1`, the parameter `1` lies below it
with a finite expected size, the reading at `1` is the named law of the table,
and outside the one-size case `1` is the only parameter below the radius of convergence meeting the
target `n̄_ω(1)`. -/
theorem sizeTiltRows_one_exact {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (s : V) (hwall : 1 < G.sizeWall ω s) :
    (1 : ℝ) ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} ∧
      G.sizeTiltExpectedSize ω 1 s ≠ ⊤ ∧ G.sizeTiltRows ω 1 = G.namedRows ω ∧
      (¬ {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton →
        ∀ y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s},
          G.sizeTiltExpectedSize ω y s = G.sizeTiltExpectedSize ω 1 s → y = 1) := by
  have h1 : (1 : ℝ) ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
    ⟨one_pos, by rwa [ENNReal.ofReal_one]⟩
  exact ⟨h1, sizeTiltExpectedSize_ne_top_of_mem_belowWall hω h1, rfl,
    fun hL y hy h => (strictMonoOn_sizeTiltExpectedSize hω hL).injOn hy h1 h⟩

/-- **The default target**: when the radius of convergence is at most `1` or the expected size at
`1` is infinite, the expected size `n̄_U` of the equal-share pricing at the unit charge on the live
support lies strictly between the least size of positive weight and the supremum of the expected
sizes below the radius of convergence, and is met by exactly one parameter below the radius of
convergence. -/
theorem sizeTilt_defaultTarget (ω : G.ProdFun)
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (s : V)
    (hcase : G.sizeWall ω s ≤ 1 ∨ G.sizeTiltExpectedSize ω 1 s = ⊤) :
    ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞) <
      ENNReal.ofReal ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).chargedLfp
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).unitCharge
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).equalShares
        (G.liveTableStart ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase)))) ∧
    ENNReal.ofReal ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).chargedLfp
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).unitCharge
        (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).equalShares
        (G.liveTableStart ω s (isMaskProductive_liveTable hω
          (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase)))) <
      (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
        G.sizeTiltExpectedSize ω y s) ∧
    ∃! x : ℝ, x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} ∧
      G.sizeTiltExpectedSize ω x s =
        ENNReal.ofReal ((G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).chargedLfp
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).unitCharge
          (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase))).equalShares
          (G.liveTableStart ω s (isMaskProductive_liveTable hω
            (treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase)))) := by
  have hs := treeTotal_ne_zero_of_sizeWall_le_one_or hω hcase
  have hW1 : G.sizeWall ω s ≤ 1 := by
    rcases hcase with h | h
    · exact h
    · by_contra hlt
      exact sizeTiltExpectedSize_ne_top_of_mem_belowWall hω
        ⟨one_pos, by rw [ENNReal.ofReal_one]; exact not_le.1 hlt⟩ h
  have hWtop : G.sizeWall ω s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hW1
  have hW : G.sizeWall ω s = ENNReal.ofReal (G.sizeWall ω s).toReal :=
    (ENNReal.ofReal_toReal hWtop).symm
  have hρ : 0 < (G.sizeWall ω s).toReal := toReal_sizeWall_pos hω hWtop.lt_top
  have hsup : (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
      G.sizeTiltExpectedSize ω y s) = ⊤ := by
    refine top_unique (le_of_tendsto (tendsto_sizeTiltExpectedSize_wall hω s _ hW) ?_)
    filter_upwards [Ioo_mem_nhdsLT hρ] with y hy
    have hyD : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
      ⟨hy.1, by rw [hW]; exact (ENNReal.ofReal_lt_ofReal_iff hρ).2 hy.2⟩
    exact le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x <
      G.sizeWall ω s}) => G.sizeTiltExpectedSize ω y s) y hyD
  have hN : {n : ℕ | G.strataSum ω s n 1 ≠ 0} =
      (G.liveTableSkeleton ω s (isMaskProductive_liveTable hω hs)).attainableSizes
        (G.liveTableStart ω s (isMaskProductive_liveTable hω hs)) :=
    Set.ext fun n => strataSum_ne_zero_iff_liveTable hω hs n
  have hL : ¬ {n : ℕ | G.strataSum ω s n 1 ≠ 0}.Subsingleton := by
    intro hsub
    have hle : (⨆ (y : ℝ) (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}),
        G.sizeTiltExpectedSize ω y s) ≤
        ((sInf {n : ℕ | G.strataSum ω s n 1 ≠ 0} : ℕ) : ℝ≥0∞) :=
      iSup₂_le fun y hy => (sizeTiltExpectedSize_eq_sInf_of_subsingleton hω hsub hy).le
    rw [hsup] at hle
    exact ENNReal.natCast_ne_top _ (top_le_iff.1 hle)
  have hlt := sInf_attainableSizes_lt_chargedLfp
    (productive_liveTableSkeleton _) (hN ▸ hL)
  rw [← hN] at hlt
  have hk := isMaskProductive_liveTable hω hs
  have hlt2 := hsup ▸ (ENNReal.ofReal_lt_top (r := (G.liveTableSkeleton ω s hk).chargedLfp
    (G.liveTableSkeleton ω s hk).unitCharge (G.liveTableSkeleton ω s hk).equalShares
    (G.liveTableStart ω s hk)))
  exact ⟨hlt, hlt2, existsUnique_sizeTiltExpectedSize_eq hω s _ hlt hlt2⟩

/-- **The flat base is the reading of the table `ω ≡ 1`**: on a productive grammar preconditioned at
`s`, the sizes of positive flat weight are the attainable sizes; outside the one-size case the flat
base's parameter is the one parameter below the radius of convergence whose expected size is the
equal-share expected size `n̄_U` at the unit charge; in the one-size case every positive parameter
gives the flat base's rows; and the flat base's share vector is the one the chart reads off its rows
at the unit charge. -/
theorem flatTable_sizeTarget [DecidableEq V] (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) :
    {n : ℕ | G.strataSum G.unitCharge s n 1 ≠ 0} = G.attainableSizes s ∧
    (¬ (G.attainableSizes s).Subsingleton → ∀ x : ℝ,
      (x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} ∧
        G.sizeTiltExpectedSize G.unitCharge x s =
          ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s)) ↔
        x = G.boltzmannParameter s) ∧
    ((G.attainableSizes s).Subsingleton → ∀ x : ℝ, 0 < x →
      G.sizeTiltRows G.unitCharge x = G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) ∧
    G.boltzmannShares s =
      G.chartInv G.unitCharge (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) := by
  refine ⟨?_, fun hL x => ?_, fun h x hx => sizeTiltRows_unitCharge_eq_of_subsingleton hG hpre h hx
    (boltzmannParameter_pos s), boltzmannShares_eq s⟩
  · ext n
    constructor
    · intro hn
      obtain ⟨τ, hτ, -⟩ := exists_prob_pos_of_strataSum_ne_zero (fun _ _ => zero_le_one) hn
      exact ⟨τ, hτ⟩
    · rintro ⟨τ, rfl⟩
      exact strataSum_nodeCount_ne_zero (by simp)
  · have hbP : G.boltzmannParameter s ∈
        {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} :=
      ⟨boltzmannParameter_pos s, ofReal_boltzmannParameter_lt_sizeWall hG s⟩
    have hspec := ((eq_boltzmannParameter_iff hG hL _).2 rfl).2.2
    have hmono := strictMonoOn_sizeTiltExpectedSize_unitCharge hG hL
    rw [boltzmannTargetSize_eq hG] at hspec
    constructor
    · rintro ⟨hx, hxe⟩
      exact hmono.injOn hx hbP (hxe.trans hspec.symm)
    · rintro rfl
      exact ⟨hbP, hspec⟩

end Skeleton

end PricedGrammars
