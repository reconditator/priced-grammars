/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2

/-!
# The probability that the limit of the weighted generation size is zero

For a probabilistic polynomial system and a nonnegative right eigenvector `v` of its mean matrix at
`ρ > 0`, this module studies `P_R(W = 0)`, `W` the limit of `⟨Z_n, v⟩ / ρ ^ n` from one `R`. The
vector of these probabilities is fixed by the system. The module also records an inequality for
products of convex combinations with one, and that the mean matrix has no nonzero entry from an
index with `v = 0` to an index with `v > 0`.

## Main definitions

* `MonotonePolySystem.limitZeroProb` — the probability that the limit from one `R` is zero.
* `Function.posSupport` — the indices where `v` is positive.

## Main results

* `evalReal_limitZeroProb` — the vector of these probabilities is a fixed point of the system.
* `Multiset.prod_map_convexCombo_lt` — the product of the numbers `(1 - t) q_i + t` is at most
  `(1 - t) ∏ q_i + t` for `q_i ∈ [0, 1)` and `t ∈ (0, 1)`, strictly with two or more factors.
* `Matrix.apply_eq_zero_of_notMem_posSupport` — the entry of the mean matrix from an index with
  `v = 0` to an index with `v > 0` is zero.

## Modeling decisions

* `W` is the limit process of the filtration, which is defined on every path.

## Scope

* The eigenvector is nonnegative and the rate positive.

## Tags

multitype branching process, extinction, fixed point
-/

@[expose] public section

open MultitypeGaltonWatson MeasureTheory
open scoped Matrix

namespace Multiset

/-- For `q_i ∈ [0, 1)` and `t ∈ (0, 1)`: the product of the `q_i` lies in `[0, 1]`, is below one
for a nonempty family, and the product of the `(1 - t) q_i + t` is at most `(1 - t) ∏ q_i + t`,
strictly for two or more factors. -/
theorem prod_map_convexCombo_lt {ι : Type*} {q : ι → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i < 1)
    {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (m : Multiset ι) :
    0 ≤ (m.map q).prod ∧ (m.map q).prod ≤ 1 ∧ (m ≠ 0 → (m.map q).prod < 1) ∧
    (m.map fun i => (1 - t) * q i + t).prod ≤ (1 - t) * (m.map q).prod + t ∧
    (2 ≤ m.card → (m.map fun i => (1 - t) * q i + t).prod < (1 - t) * (m.map q).prod + t) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    obtain ⟨g0, g1, g2, g3, -⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set g := (m.map q).prod
    set f := (m.map fun i => (1 - t) * q i + t).prod
    have hc : 0 < (1 - t) * q a + t := by nlinarith [h0 a, mul_nonneg (sub_pos.2 ht1).le (h0 a)]
    have hstep : ((1 - t) * q a + t) * f ≤ ((1 - t) * q a + t) * ((1 - t) * g + t) :=
      mul_le_mul_of_nonneg_left g3 hc.le
    have hid : (1 - t) * (q a * g) + t - ((1 - t) * q a + t) * ((1 - t) * g + t) =
        t * (1 - t) * ((1 - q a) * (1 - g)) := by ring
    have ht : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.2 ht1)
    have ha : 0 < 1 - q a := sub_pos.2 (h1 a)
    refine ⟨mul_nonneg (h0 a) g0, by nlinarith [h0 a], fun _ => by nlinarith [h0 a, h1 a], ?_,
      fun hm => ?_⟩
    · nlinarith [mul_nonneg ht.le (mul_nonneg ha.le (sub_nonneg.2 g1))]
    · have : m ≠ 0 := by rintro rfl; simp at hm
      nlinarith [mul_pos ht (mul_pos ha (sub_pos.2 (g2 this)))]

end Multiset

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- `P_R(W = 0)`: the probability that the limit of `⟨Z_n, v⟩ / ρ ^ n` from one `R` is zero. JUNK
VALUE: if these ratios do not converge almost everywhere, `W` is `0` on every path. -/
noncomputable def limitZeroProb (F : MonotonePolySystem V) (v : V → ℝ) (ρ : ℝ) (R : V) : ℝ :=
  (offspringArrayLaw F.offspringMeasure).real {ω | (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw F.offspringMeasure) ω = 0}

/-- The vector `R ↦ P_R(W = 0)` is a fixed point of the system, for `v ≥ 0` with `M v = ρ v` and
`ρ > 0`, `M` the mean matrix. Here every offspring measure `F.offspringMeasure R` is a probability
measure. -/
theorem evalReal_limitZeroProb [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {v : V → ℝ}
    {ρ : ℝ}
    (hρ : 0 < ρ) (hv : 0 ≤ v) (hvm : F.meanMatrix *ᵥ v = ρ • v) :
    F.evalReal (limitZeroProb F v ρ) = limitZeroProb F v ρ := by
  rw [← F.genFun_offspringMeasure]
  exact genFun_measureReal_limitProcess_eq_zero F.hasMeanMatrix_offspringMeasure hvm hv hρ

end MonotonePolySystem

namespace Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of indices where `v` is positive. -/
def posSupport (v : V → ℝ) : Set V := {R | 0 < v R}

end Function

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- For `v ≥ 0` with `M v = ρ v`, the entry of `M` from an index with `v = 0` to an index with
`v > 0` is zero. Here `M` is the mean matrix. -/
theorem apply_eq_zero_of_notMem_posSupport {v : V → ℝ} {ρ : ℝ} (hv : 0 ≤ v)
    (hvm : F.meanMatrix *ᵥ v = ρ • v) {R S : V}
    (hR : R ∉ Function.posSupport v) (hS : S ∈ Function.posSupport v) : F.meanMatrix R S = 0 := by
  have hR0 : v R = 0 := le_antisymm (not_lt.1 hR) (hv R)
  have h := congrFun hvm R
  rw [Pi.smul_apply, hR0, smul_zero] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
    mul_nonneg (F.meanMatrix_nonneg R T) (hv T)).1 h S (Finset.mem_univ S)
  exact (mul_eq_zero.1 this).resolve_right (ne_of_gt hS)

end Matrix
