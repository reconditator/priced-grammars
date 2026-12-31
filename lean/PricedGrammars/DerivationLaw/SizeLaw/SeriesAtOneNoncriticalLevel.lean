/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PicardGroup
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemPuiseuxCoordinates
public import PricedGrammars.DerivationLaw.SizeLaw.SeriesAtOne
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.SizeLaw.PolynomialSystemAtOne

/-!
# The form at `z = 1` at a rule of positive height in no critical class

Let `𝔉` be a polynomial system that finishes, `k ≥ 1`, and `N_k` the set of rules of height `k` in
no critical class. Suppose that every rule of height below `k` and every rule of height `k` in a
critical class has the form at one. In the variable `t = (1 − z) ^ (2^{−k})` the equations of `N_k`
are linear at `t = 0`, with the matrix `1 − M_{N_k}`, which is invertible because `N_k` meets no
critical class. So they have an analytic branch through `−c` on `N_k`, `c` the size constant, and
that branch is the tree function.

## Main definitions

* `MonotonePolySystem.noncriticalLevelRhs` — the right side of the equation of a rule of `N_k` in
  the variables `(t, ξ)`.

## Main results

Both for a system that finishes (`leastSolution = 1`) and `c` a solution of the recursion of the
size constant.

* `MonotonePolySystem.exists_noncriticalLevel_branch` — the analytic branch on `N_k`, for any
  analytic data `η` off `N_k` with `η(0) = 0` at the rules of height below `k` and `η(0) = −c` at
  the rules of height `k` in a critical class.
* `MonotonePolySystem.hasSeriesAtOne_of_mem_noncriticalLevel` — with a Perron pair at every critical
  class, the form at one on `N_k` from the form at those other rules.

## Modeling decisions

* `N_k` is `PricedGrammars.DepthTail.noncriticalLevel` at the mean matrix.
* The equations are written with an exponent `m`, for `1 − z = tᵐ`, and read at `m = 2ᵏ`. The power
  `t ^ (m − 1)` in them has a subtraction in `ℕ`; the statement that solves the
  equations asks `m ≥ 1`.
* The branch is a function `ξ` into `ℂ^V` of which only the coordinates in `N_k` are constrained.
* `η` is given at every rule. Its value at `0` is asked at the rules of height below `k` and at the
  rules of height `k` in a critical class; every rule off `N_k` referenced from `N_k` is one of
  them (`PricedGrammars.DepthTail.ruleHeight_le_of_reachable`).

## Scope

* The rules of a critical class, and the rules of height zero, are not treated here.

## Tags

implicit function theorem, tree function, height, critical class, affine recursion
-/

@[expose] public section

open Filter Matrix PricedGrammars PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex matrix `1 − A` is an invertible operator when the real one is a unit. -/
theorem isInvertible_toLin'_one_sub_map {A : Matrix V V ℝ} (hA : IsUnit (1 - A)) :
    (LinearMap.toContinuousLinearMap (Matrix.toLin' (1 - A.map Complex.ofReal))).IsInvertible := by
  have h : IsUnit (1 - A.map Complex.ofReal) := by
    have := hA.map Complex.ofRealHom.mapMatrix
    rwa [map_sub, map_one] at this
  obtain ⟨U, hU⟩ := h
  refine ⟨(Matrix.toLin'OfInv (M := (U⁻¹ : _ˣ).1) (M' := (U : Matrix V V ℂ))
    U.inv_mul U.mul_inv).toContinuousLinearEquiv, ?_⟩
  ext1 x
  exact congrArg (· *ᵥ x) hU

end Matrix

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-! ### The equations of the rules of one height in no critical class -/

open scoped Classical in
/-- The right side of the equation of a rule of `N` in the variables `(t, ξ)`: with `κ = ξ` on `N`
and `κ = η(t)` off `N`, `(M κ)_R + t T_R(t, κ) − t^(m−1) (1 + t (M κ)_R + t² T_R(t, κ))`. Here `M`
is the mean matrix, `T` the Taylor remainder at `𝟙` and `m` the exponent with `1 − z = tᵐ`. -/
def noncriticalLevelRhs (F : MonotonePolySystem V) (N : Set V) (η : V → ℂ → ℂ) (m : ℕ) (t : ℂ)
    (ξ : V → ℂ)
    (R : V) : ℂ :=
  let κ : V → ℂ := fun S => if S ∈ N then ξ S else η S t
  ∑ S, (F.meanMatrix R S : ℂ) * κ S + t * F.taylorRemainder 1 t κ R -
    t ^ (m - 1) * (1 + t * ∑ S, (F.meanMatrix R S : ℂ) * κ S + t ^ 2 * F.taylorRemainder 1 t κ R)

omit [DecidableEq V] in
/-- The right side of the equation of a rule of `N` is analytic in `(t, ξ)` at `t = 0`. -/
theorem analyticAt_noncriticalLevelRhs {N : Set V} {η : V → ℂ → ℂ} (hη : ∀ S, AnalyticAt ℂ (η S) 0)
    (m : ℕ) (R : V) (ξ₀ : V → ℂ) :
    AnalyticAt ℂ (fun p : ℂ × (V → ℂ) => noncriticalLevelRhs F N η m p.1 p.2 R) (0, ξ₀) := by
  classical
  have hκ : AnalyticAt ℂ (fun p : ℂ × (V → ℂ) => fun S => if S ∈ N then p.2 S else η S p.1)
      (0, ξ₀) := analyticAt_pi_iff.2 fun S => by
    by_cases hS : S ∈ N
    · simpa only [if_pos hS] using analyticAt_pi_iff.1 analyticAt_snd S
    · simp only [if_neg hS]
      exact (hη S).comp_of_eq analyticAt_fst rfl
  have hT : AnalyticAt ℂ (fun p : ℂ × (V → ℂ) => F.taylorRemainder 1 p.1
      (fun S => if S ∈ N then p.2 S else η S p.1) R) (0, ξ₀) :=
    (F.analyticAt_taylorRemainder 1 R _).comp (analyticAt_fst.prod hκ)
  have hM : AnalyticAt ℂ (fun p : ℂ × (V → ℂ) => ∑ S, (F.meanMatrix R S : ℂ) *
      if S ∈ N then p.2 S else η S p.1) (0, ξ₀) :=
    Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul (analyticAt_pi_iff.1 hκ S)
  have ht : AnalyticAt ℂ (fun p : ℂ × (V → ℂ) => p.1) (0, ξ₀) := analyticAt_fst
  exact (hM.add (ht.mul hT)).sub ((ht.pow (m - 1)).mul
    ((analyticAt_const.add (ht.mul hM)).add ((ht.pow 2).mul hT)))

omit [DecidableEq V] in
open scoped Classical in
/-- In a probabilistic system and for `m ≥ 1`, a solution of the equation of `R` solves
`1 + t ξ_R = (1 − t^m) 𝔉_R(𝟙 + t κ)`, `κ = ξ` on `N` and `κ = η(t)` off `N`. -/
theorem one_add_mul_eq_of_eq_noncriticalLevelRhs (hF : F.IsProbabilistic) {N : Set V}
    {η : V → ℂ → ℂ}
    {m : ℕ} (hm : 1 ≤ m) {t : ℂ} {ξ : V → ℂ} {R : V} (h : ξ R = noncriticalLevelRhs F N η m t ξ R) :
    1 + t * ξ R = (1 - t ^ m) *
      F.evalComplex (fun S => 1 + t * if S ∈ N then ξ S else η S t) R := by
  rw [evalComplex_one_add_mul hF, h, noncriticalLevelRhs]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  ring

omit [DecidableEq V] in
open scoped Classical in
/-- For `m ≥ 2`, at `t = 0`, the right side of the equation of a rule `R` of `N` is affine in `ξ`,
with the matrix the block of the mean matrix on `N`. -/
theorem noncriticalLevelRhs_zero {N : Set V} (η : V → ℂ → ℂ) {m : ℕ} (hm : 2 ≤ m) (ξ : V → ℂ)
    {R : V}
    (hR : R ∈ N) : noncriticalLevelRhs F N η m 0 ξ R =
      ((blockOn F.meanMatrix N).map Complex.ofReal *ᵥ ξ) R +
        ∑ S, if S ∈ N then 0 else (F.meanMatrix R S : ℂ) * η S 0 := by
  rw [noncriticalLevelRhs, zero_pow (by omega)]
  simp only [zero_mul, add_zero, sub_zero, mulVec, dotProduct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ N <;> simp [blockOn, hR, hS]

open scoped Classical in
/-- The vector `−c` on the rules of height `k ≥ 1` in no critical class solves their equations at
`t = 0`, when `c` is the size constant, `η_S(0) = 0` at the rules of height below `k` and
`η_S(0) = −c_S` at the rules of height `k` in a critical class. -/
theorem neg_eq_noncriticalLevelRhs_zero {u v : Set V → V → ℝ} {c : V → ℝ}
    (hc : IsSizeConstant F u v c) {k : ℕ} (hk : 1 ≤ k) {η : V → ℂ → ℂ}
    (hη0 : ∀ S, ruleHeight F.meanMatrix S < k → η S 0 = 0)
    (hηC : ∀ S, ruleHeight F.meanMatrix S = k → (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
      η S 0 = -(c S : ℂ)) {R : V} (hR : R ∈ noncriticalLevel F.meanMatrix k) :
    -(c R : ℂ) = noncriticalLevelRhs F (noncriticalLevel F.meanMatrix k) η (2 ^ k) 0
      (fun S => if S ∈ noncriticalLevel F.meanMatrix k then -(c S : ℂ) else 0) R := by
  have h2 : 2 ^ k - 1 ≠ 0 := by have := Nat.one_lt_two_pow (n := k) (by omega); omega
  rw [noncriticalLevelRhs, zero_pow h2, hc.off_class R (hR.1.symm ▸ hk) hR.2]
  simp only [zero_mul, add_zero, sub_zero]
  push_cast
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hR.1]
  by_cases hS : S ∈ noncriticalLevel F.meanMatrix k
  · simp [hS, hS.1]
  rw [if_neg hS]
  rcases lt_trichotomy (ruleHeight F.meanMatrix S) k with hlt | heq | hgt
  · simp [hη0 S hlt, hlt.ne]
  · have hcrit : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
      by_contra hcon
      exact hS ⟨heq, fun C hC hSC => hcon ⟨C, hC, hSC⟩⟩
    simp [hηC S heq hcrit, heq]
  · have h0 : F.meanMatrix R S = 0 := by
      by_contra hne
      have hle := ruleHeight_le_of_reachable F.meanMatrix_nonneg
        (reachable_of_apply_pos ((F.meanMatrix_nonneg R S).lt_of_ne' hne))
      rw [hR.1] at hle
      omega
    simp [h0, hgt.ne']

/-! ### The branch and the form at one -/

variable (hF : F.leastSolution = 1) {u v : Set V → V → ℝ} {c : V → ℝ}
include hF

open scoped Classical in
/-- **The branch off the critical classes.** In a system `𝔉` that finishes let `k ≥ 1`, let `N_k` be
the rules of height `k` in no critical class, let `c` solve the recursion of the size constant and
let `η_S` be analytic at `0`, with `η_S(0) = 0` at the rules of height below `k` and `η_S(0) = −c_S`
at the rules of height `k` in a critical class. Then there is `ξ`, analytic at `0` with `ξ(0) = −c`
on `N_k`, such that for `t` near `0` and `R` in `N_k` `1 + t ξ_R(t) = (1 − t^(2ᵏ)) 𝔉_R(𝟙 + t κ(t))`,
`κ = ξ` on `N_k` and `κ = η(t)` off `N_k`. -/
theorem exists_noncriticalLevel_branch (hc : IsSizeConstant F u v c) {k : ℕ} (hk : 1 ≤ k)
    {η : V → ℂ → ℂ} (hη : ∀ S, AnalyticAt ℂ (η S) 0)
    (hη0 : ∀ S, ruleHeight F.meanMatrix S < k → η S 0 = 0)
    (hηC : ∀ S, ruleHeight F.meanMatrix S = k → (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
      η S 0 = -(c S : ℂ)) :
    ∃ ξ : ℂ → V → ℂ, AnalyticAt ℂ ξ 0 ∧
      (∀ R ∈ noncriticalLevel F.meanMatrix k, ξ 0 R = -(c R : ℂ)) ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ R ∈ noncriticalLevel F.meanMatrix k, 1 + t * ξ t R = (1 - t ^ 2 ^ k) *
        F.evalComplex
          (fun S => 1 + t * if S ∈ noncriticalLevel F.meanMatrix k then ξ t S else η S t) R := by
  set N := noncriticalLevel F.meanMatrix k with hN
  have h2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk
  set f : ℂ × (V → ℂ) → V → ℂ := fun p R =>
    p.2 R - if R ∈ N then noncriticalLevelRhs F N η (2 ^ k) p.1 p.2 R else 0 with hfdef
  set ξ₀ : V → ℂ := fun S => if S ∈ N then -(c S : ℂ) else 0 with hξ₀
  set J := LinearMap.toContinuousLinearMap
    (Matrix.toLin' (1 - (blockOn F.meanMatrix N).map Complex.ofReal)) with hJdef
  have hf : AnalyticAt ℂ f (0, ξ₀) := analyticAt_pi_iff.2 fun R => by
    refine (analyticAt_pi_iff.1 analyticAt_snd R).sub ?_
    by_cases hR : R ∈ N
    · simpa only [if_pos hR] using analyticAt_noncriticalLevelRhs hη (2 ^ k) R ξ₀
    · simpa only [if_neg hR] using analyticAt_const
  have hf0 : f (0, ξ₀) = 0 := funext fun R => by
    by_cases hR : R ∈ N
    · simp only [hfdef, if_pos hR, Pi.zero_apply, sub_eq_zero]
      rw [← neg_eq_noncriticalLevelRhs_zero hc hk hη0 hηC hR]
      exact if_pos hR
    · simp [hfdef, hξ₀, hR]
  have hline : (fun y => f (0, y)) = fun y => J y - fun R => if R ∈ N then
      ∑ S, if S ∈ N then 0 else (F.meanMatrix R S : ℂ) * η S 0 else 0 := by
    funext y R
    have hJy : J y R = y R - ((blockOn F.meanMatrix N).map Complex.ofReal *ᵥ y) R := by
      simp [hJdef]
    rw [Pi.sub_apply, hJy]
    by_cases hR : R ∈ N
    · simp only [hfdef, if_pos hR, noncriticalLevelRhs_zero η h2 y hR]
      ring
    · have h0 : ((blockOn F.meanMatrix N).map Complex.ofReal *ᵥ y) R = 0 := by
        simp [mulVec, dotProduct, blockOn, hR]
      simp [hfdef, hR, h0]
  have hJ : HasFDerivAt (fun y => f ((0 : ℂ), y)) J ξ₀ := by
    rw [hline]
    exact J.hasFDerivAt.sub_const _
  obtain ⟨ξ, hξ, hξ0, hsol, -⟩ := hf.exists_implicitFunction hJ
    (isInvertible_toLin'_one_sub_map (isUnit_one_sub_blockOn hF fun C hC S hSC hSN =>
      hSN.2 C hC hSC))
  refine ⟨ξ, hξ, fun R hR => ?_, hsol.mono fun t ht R hR => ?_⟩
  · rw [hξ0]
    exact if_pos hR
  · refine one_add_mul_eq_of_eq_noncriticalLevelRhs (isProbabilistic_of_leastSolution_eq_one F hF)
      (by omega) ?_
    have h := congrFun (ht.trans hf0) R
    simpa only [hfdef, if_pos hR, Pi.zero_apply, sub_eq_zero] using h

/-- **The form at one off the critical classes.** In a system that finishes, with a Perron pair at
every critical class and `c` the size constant, let `k ≥ 1`. If every rule of height below `k` and
every rule of height `k` in a critical class has the form at one, so has every rule of height `k` in
no critical class. -/
theorem hasSeriesAtOne_of_mem_noncriticalLevel (huv : IsPerronFamily F.meanMatrix u v)
    (hc : IsSizeConstant F u v c) {k : ℕ} (hk : 1 ≤ k)
    (IH : ∀ S, ruleHeight F.meanMatrix S < k → F.HasSeriesAtOne c S)
    (hK : ∀ S, ruleHeight F.meanMatrix S = k → (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
      F.HasSeriesAtOne c S)
    {R : V} (hR : R ∈ noncriticalLevel F.meanMatrix k) : F.HasSeriesAtOne c R := by
  classical
  have hM := F.meanMatrix_nonneg
  have hdata : ∀ S, ∃ η : ℂ → ℂ, AnalyticAt ℂ η 0 ∧ (ruleHeight F.meanMatrix S < k → η 0 = 0) ∧
      (ruleHeight F.meanMatrix S = k → (∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
        η 0 = -(c S : ℂ)) ∧
      ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - z‖ < ε → (ruleHeight F.meanMatrix S < k ∨
          ruleHeight F.meanMatrix S = k ∧ ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C) →
        F.treeFunction z S =
          1 + Complex.dyadicRoot k (1 - z) * η (Complex.dyadicRoot k (1 - z)) := fun S => by
    by_cases hS : ruleHeight F.meanMatrix S < k
    · obtain ⟨ω, h1, -, ε, hε, h3⟩ := (IH S hS).exists_lower hS
      refine ⟨fun t => t * ω t, analyticAt_id.mul h1, fun _ => zero_mul _,
        fun h => absurd h hS.ne, ε, hε, fun z hz hz' _ => ?_⟩
      rw [h3 z hz hz']
      ring
    by_cases hS' : ruleHeight F.meanMatrix S = k ∧ ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C
    · obtain ⟨g, h1, h2, ε, hε, h3⟩ := hK S hS'.1 hS'.2
      rw [hS'.1] at h3
      exact ⟨g, h1, fun h => absurd h hS, fun _ _ => h2, ε, hε, fun z hz hz' _ => h3 z hz hz'⟩
    · exact ⟨0, analyticAt_const, fun h => absurd h hS, fun h h' => absurd ⟨h, h'⟩ hS', 1, one_pos,
        fun _ _ _ h => absurd h (not_or.2 ⟨hS, hS'⟩)⟩
  choose η hη hη0 hηC ε hε hlow using hdata
  obtain ⟨ξ, hξ, hξ0, hbr⟩ := exists_noncriticalLevel_branch hF hc hk hη hη0 hηC
  obtain ⟨S₀, -, hS₀⟩ := Finset.exists_min_image Finset.univ ε ⟨R, Finset.mem_univ R⟩
  obtain ⟨δ, hδ, h⟩ := exists_treeFunction_eq_of_branch hF
    (N := noncriticalLevel F.meanMatrix k) (Or.inr fun C hC c hcC hcN => hcN.2 C hC hcC) hk
    (κ := fun t S => if S ∈ noncriticalLevel F.meanMatrix k then ξ t S else η S t) (c := c)
    (fun T hT => by simpa only [if_pos hT] using analyticAt_pi_iff.1 hξ T)
    (fun T _ => hc.pos hF huv T) (fun T hT => by simpa only [if_pos hT] using hξ0 T hT)
    (hbr.mono fun t ht T hT => by simpa only [if_pos hT] using ht T hT)
    ⟨ε S₀, hε S₀, fun z hz hz' S hS hTS => by
      obtain ⟨T, hT, hTS⟩ := hTS
      have hle := ruleHeight_le_of_reachable hM (reachable_of_apply_pos hTS)
      rw [hT.1] at hle
      rw [hlow S z hz (hz'.trans_le (hS₀ S (Finset.mem_univ S)))]
      · simp only [if_neg hS]
      · refine hle.lt_or_eq.imp_right fun hSk => ⟨hSk, ?_⟩
        by_contra hcon
        exact hS ⟨hSk, fun C hC hSC => hcon ⟨C, hC, hSC⟩⟩⟩
  refine ⟨fun t => ξ t R, analyticAt_pi_iff.1 hξ R, hξ0 R hR, δ, hδ, fun z hz hz' => ?_⟩
  rw [hR.1]
  simpa only [if_pos hR] using h z hz hz' R hR

end MonotonePolySystem
