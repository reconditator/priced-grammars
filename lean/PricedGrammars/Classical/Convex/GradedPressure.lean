/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.ConvexPressure
public import PricedGrammars.Classical.Probability.TiltedStratumCounting
import Mathlib.Analysis.MeanInequalities

/-!
# The graded exponent: convexity, monotonicity, the root

Facts about the growth exponent of a graded family: logarithmic convexity and monotonicity
of the graded sum of one finite stratum, the root of a pressure function on `[0, 1]`, and a
lower bound on that root from the left gap at the exponent `1`. A weighted form of the
convexity, for power sums with positive coefficients, closes the file.

## Main results

### The per-stratum facts

For a finite stratum with strictly positive weights the graded sum
`gradedSum p β = Σ_τ (p τ)^β` obeys:

* `gradedSum_le_rpow_mul` / `log_gradedSum_convexOn` — the graded sum is
  logarithmically convex in the exponent. This is Hölder's inequality at the
  conjugate pair `(1/a, 1/b)`.
* `gradedSum_antitone` — with all weights at most `1`, the graded sum is
  non-increasing in the exponent, termwise.
* `gradedSum_one` — at the exponent `1` the graded sum is the total mass.

### The root

For any `ConvexPressure.IsPressure` function `P` — convex, non-increasing and
continuous on `[0, ∞)`, positive at `0` and negative at `1` — the root
`ConvexPressure.rootAt P 0` lies in `(0,1)`, is a zero of `P`, is its only zero
on `[0,1]`, and `P` is strictly negative on `[0,1]` after it (`rootAt_zero_mem_Ioo`,
`P_rootAt_zero_eq_zero`, `eq_rootAt_zero_of_apply_eq_zero`, `P_neg_of_rootAt_zero_lt`).

### The root, bounded below by the left gap

* `ConvexPressure.IsPressure.le_rootAt_zero_of_gapLeft_one_nonneg` — for an `IsPressure`
  function `P` with `0 ≤ gapLeft P 1`, the bound
  `gapLeft P 1 / (gapLeft P 1 + criticalTilt P) ≤ rootAt P 0`.

### Weighted power sums

* `Real.sum_mul_rpow_le_rpow_mul`, `Real.convexOn_log_sum_mul_rpow` — for
  positive coefficients `a` and bases `w`, Hölder's inequality for `Σ_i a_i·w_i^ξ`, and
  convexity of `ξ ↦ ln Σ_i a_i·w_i^ξ`; `Real.sum_mul_rpow_pos` — the sum is positive
  on a nonempty index type.

## Modeling decisions

* **Abstract families.** A stratum is a finite type `T` with real weights `p`; the convexity and
  monotonicity facts need the weights strictly positive, and the monotonicity fact needs them also
  at most `1`. The strata are given, not constructed.
* **The root through a bundle.** The root statements and the left-gap bound are stated over
  any `ConvexPressure.IsPressure` function, read at tilt `0` (`tilted_zero`).

## Scope

* The pressure bundle is not shown here to be inhabited by any graded object: neither the log
  graded sum of a finite family, nor the log spectral radius of a transfer matrix, nor the limit
  exponent of a growing sequence of strata is proved to be an `IsPressure` function here.
* Nothing here passes convexity, monotonicity or derivatives to a limit exponent, or compares a
  sequence with a geometric series.
* The root bound from the left gap is one-sided: it bounds the root below and says nothing
  about how close it comes; it needs `0 ≤ gapLeft P 1`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press,
  1952.

## Tags

graded sum, pressure, convexity, Hölder inequality, growth exponent
-/

@[expose] public section

open Filter Set

open scoped Topology BigOperators

open ProbabilityTheory.QuasiPower


namespace ConvexPressure

variable {T : Type*} [Fintype T]

/-! ### Logarithmic convexity of the graded sum -/

/-- **Hölder gives logarithmic convexity of the graded sum.** For a convex combination of exponents
the graded sum is at most the corresponding weighted geometric mean of the graded sums. Here the
weights are strictly positive. -/
theorem gradedSum_le_rpow_mul {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ)
    (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gradedSum p (a * x + b * y) ≤ (gradedSum p x) ^ a * (gradedSum p y) ^ b := by
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb1 : b = 1 := by linarith [ha0]
    rw [← ha0, hb1]
    simp
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have ha1 : a = 1 := by linarith [hb0]
    rw [← hb0, ha1]
    simp
  -- both weights strictly positive: Hölder at the conjugate pair `(1/a, 1/b)`
  have halt : a < 1 := by linarith
  have hconj : Real.HolderConjugate (1 / a) (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hapos, one_mul]; exact halt, ?_⟩
    rw [one_div, inv_inv, one_div, inv_inv]
    exact hab
  have hf : ∀ τ ∈ (Finset.univ : Finset T), (0 : ℝ) ≤ (p τ) ^ (a * x) :=
    fun τ _ => Real.rpow_nonneg (hp0 τ).le _
  have hg : ∀ τ ∈ (Finset.univ : Finset T), (0 : ℝ) ≤ (p τ) ^ (b * y) :=
    fun τ _ => Real.rpow_nonneg (hp0 τ).le _
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun τ => (p τ) ^ (a * x))
    (g := fun τ => (p τ) ^ (b * y)) Finset.univ hconj hf hg
  -- rewrite the three sums into graded sums
  have hprod : ∀ τ : T, (p τ) ^ (a * x) * (p τ) ^ (b * y) = (p τ) ^ (a * x + b * y) :=
    fun τ => (Real.rpow_add (hp0 τ) _ _).symm
  have hpowf : ∀ τ : T, ((p τ) ^ (a * x)) ^ (1 / a) = (p τ) ^ x := by
    intro τ
    rw [← Real.rpow_mul (hp0 τ).le]
    congr 1
    field_simp
  have hpowg : ∀ τ : T, ((p τ) ^ (b * y)) ^ (1 / b) = (p τ) ^ y := by
    intro τ
    rw [← Real.rpow_mul (hp0 τ).le]
    congr 1
    field_simp
  simp only [hprod, hpowf, hpowg] at hholder
  have hinv : (1 : ℝ) / (1 / a) = a := by field_simp
  have hinv' : (1 : ℝ) / (1 / b) = b := by field_simp
  rw [hinv, hinv'] at hholder
  exact hholder

/-- **The logarithm of the graded sum is convex in the exponent.** Here the weights are strictly
positive. -/
theorem log_gradedSum_convexOn [Nonempty T] {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) :
    ConvexOn ℝ Set.univ fun β => Real.log (gradedSum p β) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hSx : 0 < gradedSum p x := gradedSum_pos hp0 x
  have hSy : 0 < gradedSum p y := gradedSum_pos hp0 y
  have hSm : 0 < gradedSum p (a * x + b * y) := gradedSum_pos hp0 _
  have hle := gradedSum_le_rpow_mul hp0 x y a b ha hb hab
  have hrhs : (0 : ℝ) < (gradedSum p x) ^ a * (gradedSum p y) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hSx a) (Real.rpow_pos_of_pos hSy b)
  have hlog := Real.log_le_log hSm hle
  rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hSx a))
      (ne_of_gt (Real.rpow_pos_of_pos hSy b)), Real.log_rpow hSx, Real.log_rpow hSy] at hlog
  simpa only [smul_eq_mul] using hlog

/-! ### Monotonicity -/

/-- With every weight positive and at most `1`, the graded sum is non-increasing in the exponent —
termwise, with no summation argument at all. -/
theorem gradedSum_antitone {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) (hp1 : ∀ τ, p τ ≤ 1) :
    Antitone (gradedSum p) := by
  intro x y hxy
  refine Finset.sum_le_sum fun τ _ => ?_
  exact Real.rpow_le_rpow_of_exponent_ge (hp0 τ) (hp1 τ) hxy

/-! ### The root

The growth exponent is the root of the exponent function; for an `IsPressure` function
(convex, non-increasing and continuous on `[0, ∞)`, positive at `0`, negative at `1`) there
is exactly one such root in `[0,1]`, and it lies in `(0,1)`. These are `ConvexPressure`'s root
statements read at tilt `0`, where the tilt family is the exponent itself. -/

open ConvexPressure

variable {P : ℝ → ℝ}

/-- Tilting by `0` is the identity on a pressure function. -/
theorem tilted_zero (P : ℝ → ℝ) (β : ℝ) : tilted P 0 β = P β := by
  simp [tilted]

/-- **The root is interior to `(0,1)`.** Here `P` is convex, non-increasing and continuous on
`[0, ∞)`, positive at `0` and negative at `1`. -/
theorem rootAt_zero_mem_Ioo (h : IsPressure P) : rootAt P 0 ∈ Set.Ioo (0 : ℝ) 1 :=
  IsPressure.rootAt_mem_Ioo h (IsPressure.criticalTilt_pos h)

/-- **The root is a root.** Here `P` is convex, non-increasing and continuous on `[0, ∞)`, positive
at `0` and negative at `1`. -/
theorem P_rootAt_zero_eq_zero (h : IsPressure P) : P (rootAt P 0) = 0 := by
  have hval := IsPressure.tilted_rootAt h (IsPressure.criticalTilt_pos h).le
  rwa [tilted_zero] at hval

/-- **The root is the only one in `[0,1]`.** Here `P` is convex, non-increasing and continuous on
`[0, ∞)`, positive at `0` and negative at `1`. -/
theorem eq_rootAt_zero_of_apply_eq_zero (h : IsPressure P) {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hval : P β = 0) : β = rootAt P 0 :=
  IsPressure.rootAt_eq_of_tilted_eq_zero h (IsPressure.criticalTilt_pos h) hβ (by rwa [tilted_zero])

/-- **The exponent is strictly negative after the root**, on `[0,1]`. -/
theorem P_neg_of_rootAt_zero_lt {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hlt : rootAt P 0 < β) : P β < 0 := by
  have := tilted_neg_of_rootAt_lt (P := P) (θ := 0) hβ hlt
  rwa [tilted_zero] at this

/-! ### The graded sum at the exponent one -/

/-- At exponent `1` the graded sum is the family's total mass. -/
theorem gradedSum_one (p : T → ℝ) : gradedSum p 1 = ∑ τ, p τ := by
  simp [gradedSum]

end ConvexPressure


namespace ConvexPressure

variable {P : ℝ → ℝ}

/-! ### The root, bounded below by the left gap -/

/-- **The left gap bounds the root from below.** The left tangent at `1` vanishes at
`gapLeft P 1 / (gapLeft P 1 + criticalTilt P)`, which a nonnegative left gap places in `[0,1)`;
since the tangent lies below the exponent, the exponent is nonnegative there, and the root is the
greatest parameter at which it is. Here `P` is convex, non-increasing and continuous on `[0, ∞)`,
positive at `0` and negative at `1`. -/
theorem IsPressure.le_rootAt_zero_of_gapLeft_one_nonneg (h : IsPressure P)
    (hh : 0 ≤ gapLeft P 1) :
    gapLeft P 1 / (gapLeft P 1 + criticalTilt P) ≤ rootAt P 0 := by
  have hr : 0 < criticalTilt P := h.criticalTilt_pos
  have hsum : 0 < gapLeft P 1 + criticalTilt P := by linarith
  have hβ0 : 0 ≤ gapLeft P 1 / (gapLeft P 1 + criticalTilt P) := div_nonneg hh hsum.le
  have hβ1 : gapLeft P 1 / (gapLeft P 1 + criticalTilt P) < 1 := by
    rw [div_lt_one hsum]; linarith
  have htan := leftTangent_one_le_apply h.convexOn hβ0 hβ1.le
  have hL : leftDeriv P 1 = -(gapLeft P 1 + criticalTilt P) := by
    have hsplit := gapLeft_one_add_criticalTilt P
    linarith
  have hP1 : P 1 = -criticalTilt P := by simp [criticalTilt]
  have hvanish : P 1 + leftDeriv P 1 *
      (gapLeft P 1 / (gapLeft P 1 + criticalTilt P) - 1) = 0 := by
    rw [hL, hP1]
    field_simp
    ring
  have hval : (0 : ℝ) ≤ P (gapLeft P 1 / (gapLeft P 1 + criticalTilt P)) := by
    linarith [htan, hvanish]
  refine le_rootAt_of_tilted_nonneg ⟨hβ0, hβ1.le⟩ ?_
  rwa [ConvexPressure.tilted_zero]

end ConvexPressure

namespace Real

open Topology in
/-- **Hölder for weighted power sums**: for positive `a`, `w` and a convex combination
`s + t = 1` of exponents, `Σ a·w^{s x + t y} ≤ (Σ a·w^x)^s·(Σ a·w^y)^t`. -/
theorem sum_mul_rpow_le_rpow_mul.{u_1} {ι : Type u_1} [Fintype ι] {a w : ι → ℝ}
    (ha : ∀ (i : ι), (0 : ℝ) < a i) (hw : ∀ (i : ι), (0 : ℝ) < w i) (x y s t : ℝ) (hs : (0 : ℝ) ≤ s)
    (ht : (0 : ℝ) ≤ t) (hst : s + t = (1 : ℝ)) : ∑ i, a i * w i ^ (s * x + t * y) ≤ (∑ i, a i * w i
    ^ x) ^ s * (∑ i, a i * w i ^ y) ^ t := by
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · have ht1 : t = 1 := by linarith
    subst ht1; rw [← hs0]; simp
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · have hs1 : s = 1 := by linarith
    subst hs1; rw [← ht0]; simp
  have hconj : Real.HolderConjugate (1 / s) (1 / t) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ hspos, one_mul]; linarith, ?_⟩
    rw [one_div, inv_inv, one_div, inv_inv]
    exact hst
  have hX : ∀ i, 0 < a i * w i ^ x := fun i => mul_pos (ha i) (Real.rpow_pos_of_pos (hw i) _)
  have hY : ∀ i, 0 < a i * w i ^ y := fun i => mul_pos (ha i) (Real.rpow_pos_of_pos (hw i) _)
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun i => (a i * w i ^ x) ^ s)
    (g := fun i => (a i * w i ^ y) ^ t) Finset.univ hconj
    (fun i _ => Real.rpow_nonneg (hX i).le _) (fun i _ => Real.rpow_nonneg (hY i).le _)
  have hprod : ∀ i, (a i * w i ^ x) ^ s * (a i * w i ^ y) ^ t = a i * w i ^ (s * x + t * y) := by
    intro i
    rw [Real.mul_rpow (ha i).le (Real.rpow_nonneg (hw i).le _),
      Real.mul_rpow (ha i).le (Real.rpow_nonneg (hw i).le _), ← Real.rpow_mul (hw i).le,
      ← Real.rpow_mul (hw i).le, mul_mul_mul_comm, ← Real.rpow_add (ha i), hst, Real.rpow_one,
      ← Real.rpow_add (hw i), mul_comm x s, mul_comm y t]
  have hf : ∀ i, ((a i * w i ^ x) ^ s) ^ (1 / s) = a i * w i ^ x := by
    intro i
    rw [← Real.rpow_mul (hX i).le, mul_one_div_cancel hspos.ne', Real.rpow_one]
  have hg : ∀ i, ((a i * w i ^ y) ^ t) ^ (1 / t) = a i * w i ^ y := by
    intro i
    rw [← Real.rpow_mul (hY i).le, mul_one_div_cancel htpos.ne', Real.rpow_one]
  simp only [hprod, hf, hg, one_div_one_div] at hholder
  exact hholder

open Topology in
/-- A weighted power sum with positive coefficients and bases on a nonempty type is positive. -/
theorem sum_mul_rpow_pos.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι] {a w : ι → ℝ}
    (ha : ∀ (i : ι), (0 : ℝ) < a i) (hw : ∀ (i : ι), (0 : ℝ) < w i) (ξ : ℝ) : (0 : ℝ) < ∑ i, a i * w
    i ^ ξ :=
  Finset.sum_pos (fun i _ => mul_pos (ha i) (Real.rpow_pos_of_pos (hw i) _)) Finset.univ_nonempty

section

open Topology
variable {ι : Type*} [Fintype ι]

/-- **Log-convexity**: `ξ ↦ ln Σ_i a_i·w_i^ξ` is convex for positive `a` and `w`. -/
theorem convexOn_log_sum_mul_rpow [Nonempty ι] {a w : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hw : ∀ i, 0 < w i) : ConvexOn ℝ Set.univ fun ξ : ℝ => Real.log (∑ i, a i * w i ^ ξ) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
  have hSx := sum_mul_rpow_pos ha hw x
  have hSy := sum_mul_rpow_pos ha hw y
  have hlog := Real.log_le_log (sum_mul_rpow_pos ha hw _)
    (sum_mul_rpow_le_rpow_mul ha hw x y s t hs ht hst)
  rw [Real.log_mul (Real.rpow_pos_of_pos hSx s).ne' (Real.rpow_pos_of_pos hSy t).ne',
    Real.log_rpow hSx, Real.log_rpow hSy] at hlog
  simpa only [smul_eq_mul] using hlog

end

end Real
