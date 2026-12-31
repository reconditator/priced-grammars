/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.HalfLineKernel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSumBounds
import PricedGrammars.Classical.NonnegKernel.FiniteApproximation
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.SubsolutionBound

/-!
# The rates of the half-line kernel

For a step measure `a : ℤ →₀ ℝ≥0` (finitely many steps, finite masses) and its half-line kernel
`K` on `ℕ` (`NonnegKernel.halfLineKernel`, the walk with step weights `a_j` killed below zero),
this module identifies the two growth rates of `K` with infima of the step generating function
`mp(z) = Σ_j a_j z^j`, at every position and with no further hypothesis:

* the convergence norm (the growth rate of the return masses) is `inf_{z > 0} mp(z)`;
* the row growth rate (the growth rate of the masses of the paths) is `inf_{z ≥ 1} mp(z)`.

The upper bounds are exponential test functions. For the lower bounds, a step up and a step down
give the drift `z ↦ Σ_j j a_j z^j` a zero `z_*` (intermediate value theorem); the walk tilted by
`z_*^j` has no drift, and a tent function on a strip `[0, L]` is an eigenfunction of the tilted
walk up to a factor `1 - 4D/L` (`D` the largest step), which gives the convergence norm at least
`mp(z_*)`. When `z_* < 1` the walk drifts upward and the exponential `s^n`, `s = z_*`, bounds the
killed mass, which gives the row growth rate at least `mp(1)`. One-sided step measures are read
directly.

## Main definitions

* `NonnegKernel.stepDrift a z` — `Σ_j j a_j z^j`, at `z = 1` the first moment `Σ_j j a_j`, the mean
  displacement of a step at total mass one.
* `NonnegKernel.tentTest L` — the tent on the strip `[0, L]`.

## Main results

* `NonnegKernel.convergenceNorm_halfLineKernel` — `convergenceNorm K i = inf_{z > 0} mp(z)` at
  every position `i`, for every finitely supported step measure.
* `NonnegKernel.rowGrowthRate_halfLineKernel` — `rowGrowthRate K i = inf_{z ≥ 1} mp(z)` at every
  position `i`, for every finitely supported step measure.
* `NonnegKernel.exists_ofReal_stepGenFun_eq_iInf_Ici` — `inf_{z ≥ 1} mp(z)` is attained when the
  step measure has a step up or no step down.
* `NonnegKernel.exists_stepDrift_eq_zero` — a step up and a step down give the drift a zero
  `z > 0`; `NonnegKernel.le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero` — there the
  convergence norm is at least `mp(z)`.
* `NonnegKernel.ofReal_le_pow_halfLineKernel_smul_one` — if `0 < s < 1` and `mp(s) ≤ mp(1)`, the
  row sums from `i` are at least `mp(1)^n (1 - s^(i+1))`.
* `NonnegKernel.sum_mul_tentTest_ge` — the tent inequality for a driftless step measure.
* `NonnegKernel.le_rowGrowthRate_of_forall_le` — an elementary bound used on the way.

## Modeling decisions

* The rates are values in `[0, ∞]`; the infima are taken over the real `z` in `(0, ∞)` and
  `[1, ∞)` of `ENNReal.ofReal (mp z)`, as subtypes `Set.Ioi 0` and `Set.Ici 1`.
* The minimiser of `mp` is never computed: the zero of the drift is found by the intermediate
  value theorem, and it is a minimiser because the convergence norm lies below every `mp(z)`.

## Scope

* The step measure is translation invariant above zero and has finitely many steps; the kernel is
  killed exactly below zero. Position-dependent steps, unbounded steps and several types per
  position are not covered.
* The attainment of `inf_{z > 0} mp(z)` is not treated; attainment of `inf_{z ≥ 1} mp(z)` is
  proved under the hypothesis of `NonnegKernel.exists_ofReal_stepGenFun_eq_iInf_Ici` only (no
  witness here shows it fails without that hypothesis).
* Neither rate is shown to be attained in the sense of the convergence of its series.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6;
D. Vere-Jones, *Ergodic properties of nonnegative matrices I*, Pacific J. Math. 22 (1967).

## Tags

nonnegative kernel, random walk, half-line, convergence norm, row growth rate, exponential tilt
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter

namespace NonnegKernel

variable {a : ℤ →₀ ℝ≥0}

/-! ## The drift and its zero -/

/-- The **step drift** `z ↦ Σ_j j a_j z^j = z · mp′(z)`: at `z = 1` the first moment `Σ_j j a_j`
(the mean displacement of one step at total mass one), at `z > 0` the mean displacement of the step
measure tilted by `z^j`, times `mp(z)`. -/
def stepDrift (a : ℤ →₀ ℝ≥0) (z : ℝ) : ℝ := a.sum fun j c => (j : ℝ) * c * z ^ j

theorem stepDrift_apply (a : ℤ →₀ ℝ≥0) (z : ℝ) :
    stepDrift a z = ∑ j ∈ a.support, (j : ℝ) * a j * z ^ j := rfl

theorem stepGenFun_one (a : ℤ →₀ ℝ≥0) : stepGenFun a 1 = ∑ j ∈ a.support, (a j : ℝ) := by
  simp [stepGenFun_apply]

theorem continuousOn_stepDrift (a : ℤ →₀ ℝ≥0) : ContinuousOn (stepDrift a) (Set.Ioi 0) := by
  unfold stepDrift Finsupp.sum
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    (continuousOn_id.zpow₀ j fun x hx => Or.inl (ne_of_gt hx))

/-- **A step up and a step down give the drift a zero**: some `z > 0` has `Σ_j j a_j z^j = 0`
(by the intermediate value theorem). -/
theorem exists_stepDrift_eq_zero {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (hau : a u ≠ 0)
    (had : a (-(d : ℤ)) ≠ 0) : ∃ z, 0 < z ∧ stepDrift a z = 0 := by
  set N : ℝ := ∑ j ∈ a.support, |(j : ℝ)| * a j with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => by positivity
  have hau' : (0 : ℝ) < a u := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hau)
  have had' : (0 : ℝ) < a (-(d : ℤ)) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 had)
  have humem : (u : ℤ) ∈ a.support := Finsupp.mem_support_iff.2 hau
  have hdmem : (-(d : ℤ)) ∈ a.support := Finsupp.mem_support_iff.2 had
  set z2 : ℝ := 1 + N / a u
  set z1 : ℝ := (1 + N / a (-(d : ℤ)))⁻¹
  have hz2 : 1 ≤ z2 := by simp only [z2]; linarith [div_nonneg hN0 hau'.le]
  have hz1d : 1 ≤ 1 + N / a (-(d : ℤ)) := by linarith [div_nonneg hN0 had'.le]
  have hz10 : 0 < z1 := inv_pos.2 (by linarith)
  have hz11 : z1 ≤ 1 := inv_le_one_of_one_le₀ hz1d
  -- the drift is nonnegative at `z2`
  have h2 : 0 ≤ stepDrift a z2 := by
    have hz20 : 0 < z2 := by linarith
    have hterm : ∀ j ∈ a.support,
        (if j = (u : ℤ) then (a u : ℝ) * z2 else 0) - |(j : ℝ)| * a j / z2 ≤
          (j : ℝ) * a j * z2 ^ j := fun j _ => by
      have haj : (0 : ℝ) ≤ a j := NNReal.coe_nonneg _
      by_cases hj : j = (u : ℤ)
      · subst hj
        rw [if_pos rfl]
        have h1 : z2 ≤ z2 ^ (u : ℤ) := by
          simpa using zpow_le_zpow_right₀ hz2 (show (1 : ℤ) ≤ u by omega)
        have h3 : (1 : ℝ) ≤ (u : ℤ) := by exact_mod_cast hu
        have h4 : 0 ≤ |((u : ℤ) : ℝ)| * a u / z2 := by positivity
        have h5 : (a u : ℝ) * z2 ≤ a u * z2 ^ (u : ℤ) := mul_le_mul_of_nonneg_left h1 hau'.le
        have h6 : (0 : ℝ) ≤ a u * z2 ^ (u : ℤ) := by positivity
        have h7 : (a u : ℝ) * z2 ^ (u : ℤ) ≤ ((u : ℤ) : ℝ) * a u * z2 ^ (u : ℤ) := by nlinarith
        linarith
      · rw [if_neg hj, zero_sub]
        rcases le_or_gt 0 j with hj0 | hj0
        · have : 0 ≤ (j : ℝ) * a j * z2 ^ j := by
            have : (0 : ℝ) ≤ j := by exact_mod_cast hj0
            positivity
          have : 0 ≤ |(j : ℝ)| * a j / z2 := by positivity
          linarith
        · have hjr : (j : ℝ) < 0 := by exact_mod_cast hj0
          have hzp : z2 ^ j ≤ z2⁻¹ := by
            simpa using zpow_le_zpow_right₀ hz2 (show j ≤ -1 by omega)
          rw [abs_of_neg hjr, div_eq_mul_inv]
          have : (j : ℝ) * a j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hjr.le haj
          nlinarith [mul_le_mul_of_nonpos_left hzp this]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos humem, ← Finset.sum_div] at hsum
    rw [stepDrift_apply]
    have hNz : N / z2 ≤ N := div_le_self hN0 hz2
    have : (a u : ℝ) * z2 = a u + N := by
      simp only [z2]; field_simp
    linarith
  -- the drift is nonpositive at `z1`
  have h1 : stepDrift a z1 ≤ 0 := by
    have hterm : ∀ j ∈ a.support, (j : ℝ) * a j * z1 ^ j ≤
        (if j = -(d : ℤ) then -((a (-(d : ℤ)) : ℝ) / z1) else 0) + |(j : ℝ)| * a j * z1 :=
      fun j _ => by
      have haj : (0 : ℝ) ≤ a j := NNReal.coe_nonneg _
      by_cases hj : j = -(d : ℤ)
      · subst hj
        rw [if_pos rfl]
        have hzp : z1⁻¹ ≤ z1 ^ (-(d : ℤ)) := by
          simpa using zpow_le_zpow_right_of_le_one₀ hz10 hz11 (show -(d : ℤ) ≤ -1 by omega)
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have h5 : 0 ≤ |((-(d : ℤ) : ℤ) : ℝ)| * a (-(d : ℤ)) * z1 := by positivity
        have h6 : 0 ≤ z1 ^ (-(d : ℤ)) := by positivity
        have h7 : (a (-(d : ℤ)) : ℝ) * z1 ^ (-(d : ℤ)) ≤
            (d : ℝ) * a (-(d : ℤ)) * z1 ^ (-(d : ℤ)) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hd1) (mul_nonneg had'.le h6)]
        have h8 : (a (-(d : ℤ)) : ℝ) * z1⁻¹ ≤ a (-(d : ℤ)) * z1 ^ (-(d : ℤ)) :=
          mul_le_mul_of_nonneg_left hzp had'.le
        push_cast at h5 ⊢
        rw [div_eq_mul_inv]
        linarith
      · rw [if_neg hj, zero_add]
        rcases le_or_gt j 0 with hj0 | hj0
        · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
          have : (j : ℝ) * a j * z1 ^ j ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hjr haj) (by positivity)
          have : 0 ≤ |(j : ℝ)| * a j * z1 := by positivity
          linarith
        · have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
          have hzp : z1 ^ j ≤ z1 := by
            simpa using zpow_le_zpow_right_of_le_one₀ hz10 hz11 (show (1 : ℤ) ≤ j by omega)
          rw [abs_of_pos hjr]
          nlinarith [mul_le_mul_of_nonneg_left hzp (mul_nonneg hjr.le haj)]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hdmem, ← Finset.sum_mul] at hsum
    rw [stepDrift_apply]
    have hinv : (a (-(d : ℤ)) : ℝ) / z1 = a (-(d : ℤ)) + N := by
      simp only [z1]; field_simp
    have : N * z1 ≤ N := mul_le_of_le_one_right hN0 hz11
    linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (hz11.trans hz2)
    ((continuousOn_stepDrift a).mono fun x hx => hz10.trans_le hx.1) ⟨h1, h2⟩
  exact ⟨z, hz10.trans_le hz.1, hz0⟩

/-! ## The tent test function on a strip -/

/-- The **tent** on the strip `[0, L]`: `k ↦ max 0 (min (k + 1) (L + 1 - k))`, positive exactly
on `0 ≤ k ≤ L` and linear away from its peak. -/
def tentTest (L : ℕ) (k : ℤ) : ℝ := max 0 (min ((k : ℝ) + 1) ((L : ℝ) + 1 - k))

theorem tentTest_nonneg (L : ℕ) (k : ℤ) : 0 ≤ tentTest L k := le_max_left _ _

theorem tentTest_of_neg (L : ℕ) {k : ℤ} (hk : k < 0) : tentTest L k = 0 := by
  have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
  have : (k : ℝ) + 1 ≤ 0 := by linarith
  exact max_eq_left ((min_le_left _ _).trans this)

theorem tentTest_of_lt (L : ℕ) {k : ℤ} (hk : (L : ℤ) < k) : tentTest L k = 0 := by
  have : (L : ℝ) + 1 - k ≤ 0 := by
    have : (L : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : (L : ℤ) + 1 ≤ k)
    linarith
  exact max_eq_left ((min_le_right _ _).trans this)

/-- **The tent is almost an eigenfunction of a driftless step measure**: if `b ≥ 0` has no drift
(`Σ_j j b_j = 0`) and steps of size at most `D`, then on `[0, L]`, `L ≥ 4D` and `L > 0`,
`Σ_j b_j T(n + j) ≥ (1 - 4D/L) (Σ_j b_j) T(n)`. -/
theorem sum_mul_tentTest_ge {s : Finset ℤ} {b : ℤ → ℝ} (hb : ∀ j ∈ s, 0 ≤ b j)
    (h0 : ∑ j ∈ s, (j : ℝ) * b j = 0) {D L : ℕ} (hD : ∀ j ∈ s, |j| ≤ D) (hL : 4 * D ≤ L)
    (hL0 : 0 < L) (n : ℤ) :
    (1 - 4 * D / L) * (∑ j ∈ s, b j) * tentTest L n ≤ ∑ j ∈ s, b j * tentTest L (n + j) := by
  set B := ∑ j ∈ s, b j
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hLD : (4 * D : ℝ) ≤ L := by exact_mod_cast hL
  have hfac : 1 - 4 * (D : ℝ) / L ≤ 1 := by
    have : 0 ≤ 4 * (D : ℝ) / L := by positivity
    linarith
  have hfac0 : 0 ≤ 1 - 4 * (D : ℝ) / L := by
    rw [sub_nonneg, div_le_one hLr]; exact hLD
  have hrhs : 0 ≤ ∑ j ∈ s, b j * tentTest L (n + j) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hb j hj) (tentTest_nonneg L _)
  rcases lt_or_ge n 0 with hn | hn
  · rw [tentTest_of_neg L hn, mul_zero]; exact hrhs
  rcases lt_or_ge (L : ℤ) n with hnL | hnL
  · rw [tentTest_of_lt L hnL, mul_zero]; exact hrhs
  have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hnLr : (n : ℝ) ≤ L := by exact_mod_cast hnL
  have hT : tentTest L n = min ((n : ℝ) + 1) ((L : ℝ) + 1 - n) :=
    max_eq_right (le_min (by linarith) (by linarith))
  have hjD : ∀ j ∈ s, |(j : ℝ)| ≤ D := fun j hj => by
    have := hD j hj; rw [← Int.cast_abs]; exact_mod_cast this
  -- a lower bound for each term
  have hlow : ∀ j ∈ s, min ((n : ℝ) + 1 + j) ((L : ℝ) + 1 - n - j) ≤ tentTest L (n + j) :=
    fun j _ => by
      unfold tentTest; push_cast
      refine le_max_of_le_right (le_of_eq ?_)
      congr 1 <;> ring
  rcases le_or_gt (2 * (n : ℝ) + 2 * D) L with h1 | h1
  · -- left of the peak: the tent is the left line along every step
    have hterm : ∀ j ∈ s, b j * ((n : ℝ) + 1 + j) ≤ b j * tentTest L (n + j) := fun j hj => by
      refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hlow j hj)) (hb j hj)
      have := (abs_le.1 (hjD j hj))
      exact (min_eq_left (by linarith)).symm
    have hsum := Finset.sum_le_sum hterm
    have heq : ∑ j ∈ s, b j * ((n : ℝ) + 1 + j) = B * ((n : ℝ) + 1) := by
      simp only [mul_add, Finset.sum_add_distrib, B, Finset.sum_mul]
      rw [show ∑ j ∈ s, b j * (j : ℝ) = 0 by
        rw [← h0]; exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    have hTn : tentTest L n = (n : ℝ) + 1 := by rw [hT]; exact min_eq_left (by linarith)
    rw [hTn]
    nlinarith
  rcases le_or_gt ((L : ℝ) + 2 * D) (2 * n) with h2 | h2
  · -- right of the peak
    have hterm : ∀ j ∈ s, b j * ((L : ℝ) + 1 - n - j) ≤ b j * tentTest L (n + j) := fun j hj => by
      refine mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (hlow j hj)) (hb j hj)
      have := (abs_le.1 (hjD j hj))
      exact (min_eq_right (by linarith)).symm
    have hsum := Finset.sum_le_sum hterm
    have heq : ∑ j ∈ s, b j * ((L : ℝ) + 1 - n - j) = B * ((L : ℝ) + 1 - n) := by
      simp only [mul_sub, Finset.sum_sub_distrib, B, Finset.sum_mul]
      rw [show ∑ j ∈ s, b j * (j : ℝ) = 0 by
        rw [← h0]; exact Finset.sum_congr rfl fun j _ => by ring]
      ring
    have hTn : tentTest L n = (L : ℝ) + 1 - n := by rw [hT]; exact min_eq_right (by linarith)
    rw [hTn]
    nlinarith
  · -- near the peak: one step loses at most `D`
    have hterm : ∀ j ∈ s, b j * (tentTest L n - D) ≤ b j * tentTest L (n + j) := fun j hj => by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (hlow j hj)) (hb j hj)
      have := (abs_le.1 (hjD j hj))
      rw [hT]
      refine le_min ?_ ?_
      · linarith [min_le_left ((n : ℝ) + 1) ((L : ℝ) + 1 - n)]
      · linarith [min_le_right ((n : ℝ) + 1) ((L : ℝ) + 1 - n)]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    have hTL : (L : ℝ) ≤ 4 * tentTest L n := by
      rw [hT]
      rcases min_cases ((n : ℝ) + 1) ((L : ℝ) + 1 - n) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
        linarith
    have key : (1 - 4 * D / L) * tentTest L n ≤ tentTest L n - D := by
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_le_sub_iff_left, le_div_iff₀ hLr]
      nlinarith
    calc (1 - 4 * D / L) * B * tentTest L n = B * ((1 - 4 * D / L) * tentTest L n) := by ring
      _ ≤ B * (tentTest L n - D) := mul_le_mul_of_nonneg_left key hB
      _ ≤ _ := hsum

/-! ## The convergence norm from below -/

/-- **At a zero `z > 0` of the drift the convergence norm is at least `mp(z)`**, for a step measure
with a step up and a step down: the tilted tent on a strip `[0, L]` is almost an eigenfunction. -/
theorem le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero {u d : ℕ} (hu : 0 < u)
    (hd : 0 < d) (hau : a u ≠ 0) (had : a (-(d : ℤ)) ≠ 0) {z : ℝ} (hz : 0 < z)
    (hcrit : stepDrift a z = 0) (i : ℕ) :
    ENNReal.ofReal (stepGenFun a z) ≤ convergenceNorm (halfLineKernel a) i := by
  set K := halfLineKernel a
  set φ := stepGenFun a z
  have hφ : 0 ≤ φ := stepGenFun_nonneg a hz.le
  set D : ℕ := a.support.sup fun j => j.natAbs
  have hD : ∀ j ∈ a.support, |j| ≤ D := fun j hj => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
  have hD1 : 1 ≤ D := by
    have := Finset.le_sup (f := fun j : ℤ => j.natAbs) (Finsupp.mem_support_iff.2 hau)
    simp only [Int.natAbs_natCast] at this
    omega
  -- the bound at each strip
  have hstrip : ∀ k : ℕ, 0 < k →
      ENNReal.ofReal ((1 - 1 / k) * φ) ≤ convergenceNorm K i := by
    intro k hk
    set L := 4 * D * k
    have hL0 : 0 < L := by positivity
    have hL : 4 * D ≤ L := Nat.le_mul_of_pos_right _ hk
    have hfrac : (4 * D : ℝ) / L = 1 / k := by
      simp only [L]; push_cast
      have : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      field_simp
    have hlam : 0 ≤ (1 - 1 / (k : ℝ)) * φ := by
      refine mul_nonneg ?_ hφ
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [sub_nonneg, div_le_one (by positivity)]; exact this
    set F : ℤ → ℝ≥0∞ := fun l => ENNReal.ofReal (z ^ l * tentTest L l)
    have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, tentTest_of_neg L hl]
    have hFL : ∀ n : ℕ, L < n → F n = 0 := fun n hn => by
      simp [F, tentTest_of_lt L (by exact_mod_cast hn : (L : ℤ) < n)]
    have hstep : ∀ n : ℕ, ENNReal.ofReal ((1 - 1 / k) * φ) * F n ≤
        (K • fun m : ℕ => F m) n := by
      intro n
      rw [smul_halfLineKernel_apply a hF]
      have hterm : ∀ j ∈ a.support, (a j : ℝ≥0∞) * F (n + j) =
          ENNReal.ofReal ((a j : ℝ) * (z ^ ((n : ℤ) + j) * tentTest L (n + j))) := fun j _ => by
        simp only [F]
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ => by
        have := tentTest_nonneg L (n + j); positivity]
      simp only [F]
      rw [← ENNReal.ofReal_mul hlam]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb : ∀ j ∈ a.support, 0 ≤ (a j : ℝ) * z ^ j := fun j _ => by positivity
      have h0 : ∑ j ∈ a.support, (j : ℝ) * ((a j : ℝ) * z ^ j) = 0 := by
        rw [← hcrit, stepDrift_apply]; exact Finset.sum_congr rfl fun j _ => by ring
      have key := sum_mul_tentTest_ge hb h0 hD hL hL0 n
      rw [hfrac] at key
      have hsum : ∑ j ∈ a.support, (a j : ℝ) * z ^ j = φ := rfl
      rw [hsum] at key
      have hzn : 0 ≤ z ^ (n : ℤ) := by positivity
      calc (1 - 1 / (k : ℝ)) * φ * (z ^ (n : ℤ) * tentTest L n)
          = z ^ (n : ℤ) * ((1 - 1 / (k : ℝ)) * φ * tentTest L n) := by ring
        _ ≤ z ^ (n : ℤ) * ∑ j ∈ a.support, (a j : ℝ) * z ^ j * tentTest L (n + j) :=
            mul_le_mul_of_nonneg_left key hzn
        _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [zpow_add₀ hz.ne']; ring
    -- restrict to the strip
    set S : Finset ℕ := Finset.range (L + 1)
    set K' : NonnegKernel S := K.restrict S
    set v : S → ℝ≥0∞ := fun x => F x
    have hv : ∀ x, v x ≠ ⊤ := fun x => ENNReal.ofReal_ne_top
    have hv0 : ∃ x, v x ≠ 0 := by
      refine ⟨⟨0, by simp [S]⟩, ?_⟩
      have : tentTest L 0 = 1 := by
        unfold tentTest; push_cast
        rw [min_eq_left (by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith)]; norm_num
      simp [v, F, this]
    have hle : ENNReal.ofReal ((1 - 1 / k) * φ) • v ≤ K' • v := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, smul_apply, K', restrict_apply]
      refine (hstep x).trans (le_of_eq ?_)
      rw [smul_apply]
      refine (tsum_subtype_eq_of_support_subset (f := fun m : ℕ => K x m * F m)
        (s := (S : Set ℕ)) fun m hm => ?_).symm
      by_contra hmS
      refine hm ?_
      simp only [Finset.mem_coe, Finset.mem_range, S, not_lt] at hmS
      simp [hFL m (by omega)]
    obtain ⟨x, hx⟩ := exists_le_convergenceNorm_of_le_smul hv hv0 hle
    have hres : convergenceNorm K' x ≤ convergenceNorm K x := by
      rw [convergenceNorm_restrict_eq_truncation]
      exact convergenceNorm_mono (truncation_le K S) x
    exact hx.trans (hres.trans (convergenceNorm_halfLineKernel_eq_of_steps a hu hd hau had x i).le)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (φ / ε)
  have hk0 : 0 < k := by
    have : 0 ≤ φ / ε := div_nonneg hφ ε.coe_nonneg
    exact_mod_cast this.trans_lt hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hsmall : φ / k ≤ ε := by
    rw [div_lt_iff₀ (by exact_mod_cast hε)] at hk
    rw [div_le_iff₀ hkr]; linarith
  calc ENNReal.ofReal φ = ENNReal.ofReal ((1 - 1 / k) * φ + φ / k) := by
        congr 1; field_simp; ring
    _ ≤ ENNReal.ofReal ((1 - 1 / k) * φ) + ENNReal.ofReal (φ / k) := ENNReal.ofReal_add_le
    _ ≤ convergenceNorm K i + ε := by
        gcongr
        · exact hstrip k hk0
        · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hsmall

/-! ## The row sums from below: escape at a positive drift -/

/-- Uniform lower bounds `c r ^ n`, `0 < c < ∞`, on the row sums bound the row growth rate from
below. -/
theorem le_rowGrowthRate_of_forall_le {ι : Type*} {K : NonnegKernel ι} {i : ι} {r c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ⊤) (h : ∀ n, c * r ^ n ≤ (K ^ n • fun _ => (1 : ℝ≥0∞)) i) :
    r ≤ rowGrowthRate K i := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hev := (ENNReal.tendsto_mul_pow_rpow_one_div hc0 hc r).eventually (lt_mem_nhds hb)
  refine le_limsup_of_frequently_le ((hev.and (eventually_ge_atTop 1)).frequently.mono
    fun n ⟨hbn, _⟩ => hbn.le.trans (ENNReal.rpow_le_rpow (h n) (by positivity)))
    (by isBoundedDefault)

/-- **The escape bound**: if `0 < s < 1` and `mp(s) ≤ mp(1)`, the row sums of the half-line kernel
are at least `mp(1)^n (1 - s^(i+1))` from `i` (an exponential supersolution for the killed
mass). -/
theorem ofReal_le_pow_halfLineKernel_smul_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hφs : stepGenFun a s ≤ stepGenFun a 1) (n i : ℕ) :
    ENNReal.ofReal (stepGenFun a 1 ^ n * (1 - s ^ ((i : ℤ) + 1))) ≤
      (halfLineKernel a ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i := by
  set A := stepGenFun a 1
  have hA : 0 ≤ A := stepGenFun_nonneg a zero_le_one
  induction n generalizing i with
  | zero =>
    simp only [pow_zero, one_mul, one_smul]
    have h0 : 0 ≤ s ^ ((i : ℤ) + 1) := by positivity
    exact ENNReal.ofReal_le_one.2 (by linarith)
  | succ n ih =>
    rw [(pow_succ_smul _ n _).2]
    set G : ℕ → ℝ≥0∞ := halfLineKernel a ^ n • fun _ : ℕ => (1 : ℝ≥0∞)
    set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then G l.toNat else 0
    have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
    have hG : (fun k : ℕ => F k) = G := funext fun k => by simp [F]
    rw [← hG, smul_halfLineKernel_apply a hF]
    have hterm : ∀ j ∈ a.support,
        ENNReal.ofReal ((a j : ℝ) * (A ^ n * (1 - s ^ ((i : ℤ) + j + 1)))) ≤
          (a j : ℝ≥0∞) * F (i + j) := fun j _ => by
      by_cases hij : 0 ≤ (i : ℤ) + j
      · simp only [F, if_pos hij]
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        gcongr
        have := ih ((i : ℤ) + j).toNat
        rwa [Int.toNat_of_nonneg hij] at this
      · rw [ENNReal.ofReal_of_nonpos]
        · exact zero_le
        · have h1 : 1 ≤ s ^ ((i : ℤ) + j + 1) :=
            one_le_zpow_of_nonpos₀ hs0 hs1.le (by omega)
          have : 0 ≤ (a j : ℝ) * A ^ n := by positivity
          nlinarith
    refine le_trans ?_ ((ENNReal.ofReal_sum_le _ _).trans (Finset.sum_le_sum hterm))
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ∑ j ∈ a.support, (a j : ℝ) * (A ^ n * (1 - s ^ ((i : ℤ) + j + 1))) =
        A ^ n * (A - s ^ ((i : ℤ) + 1) * stepGenFun a s) := by
      have h1 : ∀ j ∈ a.support, (a j : ℝ) * (A ^ n * (1 - s ^ ((i : ℤ) + j + 1))) =
          A ^ n * (a j : ℝ) - A ^ n * s ^ ((i : ℤ) + 1) * ((a j : ℝ) * s ^ j) := fun j _ => by
        rw [show (i : ℤ) + j + 1 = (i + 1) + j by ring, zpow_add₀ hs0.ne']; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ j ∈ a.support, (a j : ℝ) = A from (stepGenFun_one a).symm, ← stepGenFun_apply]
      ring
    rw [hsum, pow_succ]
    have : 0 ≤ s ^ ((i : ℤ) + 1) := by positivity
    have hAn : 0 ≤ A ^ n := pow_nonneg hA n
    nlinarith [mul_le_mul_of_nonneg_left hφs this]

/-- **At a positive escape the row growth rate is at least `mp(1)`**: a point `0 < s < 1` with
`mp(s) ≤ mp(1)` gives `mp(1) ≤` the row growth rate at every position. -/
theorem ofReal_stepGenFun_one_le_rowGrowthRate {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hφs : stepGenFun a s ≤ stepGenFun a 1) (i : ℕ) :
    ENNReal.ofReal (stepGenFun a 1) ≤ rowGrowthRate (halfLineKernel a) i := by
  have hlt : s ^ ((i : ℤ) + 1) < 1 := zpow_lt_one₀ hs0 hs1 (by omega)
  refine le_rowGrowthRate_of_forall_le (c := ENNReal.ofReal (1 - s ^ ((i : ℤ) + 1)))
    (by simpa using hlt) ENNReal.ofReal_ne_top fun n => ?_
  refine le_trans (le_of_eq ?_) (ofReal_le_pow_halfLineKernel_smul_one hs0 hs1 hφs n i)
  rw [ENNReal.ofReal_mul (pow_nonneg (stepGenFun_nonneg a zero_le_one) n),
    ENNReal.ofReal_pow (stepGenFun_nonneg a zero_le_one), mul_comm]

/-! ## One-sided step measures -/

theorem iInf_Ioi_le_iInf_Ici (f : ℝ → ℝ≥0∞) :
    ⨅ z : Set.Ioi (0 : ℝ), f z ≤ ⨅ z : Set.Ici (1 : ℝ), f z :=
  le_iInf fun z => iInf_le_of_le ⟨z, show (0 : ℝ) < z from zero_lt_one.trans_le z.2⟩
    le_rfl

/-- With no step up, `inf_{z ≥ 1} mp(z) ≤ a_0` (let `z → ∞`). -/
theorem iInf_Ici_stepGenFun_le_of_forall_pos (hpos : ∀ j : ℤ, 0 < j → a j = 0) :
    ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z) ≤ a 0 := by
  set N : ℝ := ∑ j ∈ a.support, (a j : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < ε := hε
  set z : ℝ := 1 + N / ε
  have hz : 1 ≤ z := by simp only [z]; linarith [div_nonneg hN hεr.le]
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hterm : ∀ j ∈ a.support, (a j : ℝ) * z ^ j ≤ (if j = 0 then (a j : ℝ) else 0) + a j / z :=
    fun j hj => by
      have haj : (0 : ℝ) ≤ a j := NNReal.coe_nonneg _
      by_cases h0 : j = 0
      · subst h0; rw [zpow_zero, mul_one, if_pos rfl]
        linarith [div_nonneg haj hz0.le]
      · rw [if_neg h0, zero_add, div_eq_mul_inv]
        have hj0 : j < 0 := by
          rcases lt_trichotomy j 0 with h | h | h
          · exact h
          · exact absurd h h0
          · exact absurd (hpos j h) (Finsupp.mem_support_iff.1 hj)
        refine mul_le_mul_of_nonneg_left ?_ haj
        simpa using zpow_le_zpow_right₀ hz (show j ≤ -1 by omega)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_div] at hsum
  have h1 : (if (0 : ℤ) ∈ a.support then (a 0 : ℝ) else 0) ≤ a 0 := by
    split_ifs <;> simp
  have h2 : N / z ≤ ε := by
    rw [div_le_iff₀ hz0]; simp only [z]; rw [mul_add, mul_div_cancel₀ _ hεr.ne']; linarith
  calc ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z)
      ≤ ENNReal.ofReal (stepGenFun a z) := iInf_le_of_le ⟨z, hz⟩ le_rfl
    _ ≤ ENNReal.ofReal ((a 0 : ℝ) + ε) := ENNReal.ofReal_le_ofReal (by
        rw [stepGenFun_apply]; linarith)
    _ ≤ (a 0 : ℝ≥0∞) + ε := by
        rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) hεr.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]

/-- With no step down, `inf_{z > 0} mp(z) ≤ a_0` (let `z → 0`). -/
theorem iInf_Ioi_stepGenFun_le_of_forall_neg (hneg : ∀ j : ℤ, j < 0 → a j = 0) :
    ⨅ z : Set.Ioi (0 : ℝ), ENNReal.ofReal (stepGenFun a z) ≤ a 0 := by
  set N : ℝ := ∑ j ∈ a.support, (a j : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => NNReal.coe_nonneg _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < ε := hε
  have hd : 1 ≤ 1 + N / ε := by linarith [div_nonneg hN hεr.le]
  set z : ℝ := (1 + N / ε)⁻¹
  have hz0 : 0 < z := inv_pos.2 (by linarith)
  have hz1 : z ≤ 1 := inv_le_one_of_one_le₀ hd
  have hterm : ∀ j ∈ a.support, (a j : ℝ) * z ^ j ≤ (if j = 0 then (a j : ℝ) else 0) + a j * z :=
    fun j hj => by
      have haj : (0 : ℝ) ≤ a j := NNReal.coe_nonneg _
      by_cases h0 : j = 0
      · subst h0; rw [zpow_zero, mul_one, if_pos rfl]
        linarith [mul_nonneg haj hz0.le]
      · rw [if_neg h0, zero_add]
        have hj0 : 0 < j := by
          rcases lt_trichotomy j 0 with h | h | h
          · exact absurd (hneg j h) (Finsupp.mem_support_iff.1 hj)
          · exact absurd h h0
          · exact h
        refine mul_le_mul_of_nonneg_left ?_ haj
        simpa using zpow_le_zpow_right_of_le_one₀ hz0 hz1 (show (1 : ℤ) ≤ j by omega)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul] at hsum
  have h1 : (if (0 : ℤ) ∈ a.support then (a 0 : ℝ) else 0) ≤ a 0 := by
    split_ifs <;> simp
  have h2 : N * z ≤ ε := by
    simp only [z]
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), mul_add, mul_div_cancel₀ _ hεr.ne']
    linarith
  calc ⨅ z : Set.Ioi (0 : ℝ), ENNReal.ofReal (stepGenFun a z)
      ≤ ENNReal.ofReal (stepGenFun a z) := iInf_le_of_le ⟨z, hz0⟩ le_rfl
    _ ≤ ENNReal.ofReal ((a 0 : ℝ) + ε) := ENNReal.ofReal_le_ofReal (by
        rw [stepGenFun_apply]; linarith)
    _ ≤ (a 0 : ℝ≥0∞) + ε := by
        rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) hεr.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_coe_nnreal]

/-- **The convergence norm is at least `a_0`.** -/
theorem coe_le_convergenceNorm_halfLineKernel (a : ℤ →₀ ℝ≥0) (i : ℕ) :
    (a 0 : ℝ≥0∞) ≤ convergenceNorm (halfLineKernel a) i :=
  le_convergenceNorm_of_frequently one_ne_zero ENNReal.one_ne_top
    (Eventually.of_forall fun n => by
      rw [one_mul]; exact pow_halfLineKernel_apply_self_ge a n i).frequently

/-! ## The two rates -/

/-- A step measure has a step up and a step down, or it has no step up, or no step down. -/
theorem steps_cases (a : ℤ →₀ ℝ≥0) :
    ((∃ u : ℕ, 0 < u ∧ a u ≠ 0) ∧ ∃ d : ℕ, 0 < d ∧ a (-(d : ℤ)) ≠ 0) ∨
      (∀ j : ℤ, 0 < j → a j = 0) ∨ ∀ j : ℤ, j < 0 → a j = 0 := by
  by_cases hup : ∃ u : ℕ, 0 < u ∧ a u ≠ 0
  · by_cases hdn : ∃ d : ℕ, 0 < d ∧ a (-(d : ℤ)) ≠ 0
    · exact Or.inl ⟨hup, hdn⟩
    · refine Or.inr (Or.inr fun j hj => ?_)
      by_contra h
      exact hdn ⟨(-j).toNat, by omega, by rwa [Int.toNat_of_nonneg (by omega), neg_neg]⟩
  · refine Or.inr (Or.inl fun j hj => ?_)
    by_contra h
    exact hup ⟨j.toNat, by omega, by rwa [Int.toNat_of_nonneg hj.le]⟩

/-- **The convergence norm of the half-line kernel**: at every position,
`convergenceNorm (halfLineKernel a) i = inf_{z > 0} mp(z)`, for every finitely supported step
measure. -/
theorem convergenceNorm_halfLineKernel (a : ℤ →₀ ℝ≥0) (i : ℕ) :
    convergenceNorm (halfLineKernel a) i =
      ⨅ z : Set.Ioi (0 : ℝ), ENNReal.ofReal (stepGenFun a z) := by
  refine le_antisymm (le_iInf fun z => convergenceNorm_halfLineKernel_le a z.2 i) ?_
  rcases steps_cases a with ⟨⟨u, hu, hau⟩, d, hd, had⟩ | hpos | hneg
  · obtain ⟨z, hz, hcrit⟩ := exists_stepDrift_eq_zero hu hd hau had
    exact (iInf_le_of_le ⟨z, hz⟩ le_rfl).trans
      (le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero hu hd hau had hz hcrit i)
  · exact ((iInf_Ioi_le_iInf_Ici fun z => ENNReal.ofReal (stepGenFun a z)).trans
      (iInf_Ici_stepGenFun_le_of_forall_pos hpos)).trans (coe_le_convergenceNorm_halfLineKernel a i)
  · exact (iInf_Ioi_stepGenFun_le_of_forall_neg hneg).trans
      (coe_le_convergenceNorm_halfLineKernel a i)

/-- **With no step down the row growth rate is at least `mp(1)`**: nothing is ever killed. -/
theorem ofReal_stepGenFun_one_le_rowGrowthRate_of_forall_neg (hneg : ∀ j : ℤ, j < 0 → a j = 0)
    (i : ℕ) : ENNReal.ofReal (stepGenFun a 1) ≤ rowGrowthRate (halfLineKernel a) i := by
  have hφ : stepGenFun a (1 / 2) ≤ stepGenFun a 1 := by
    rw [stepGenFun_apply, stepGenFun_apply]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj0 : 0 ≤ j := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hj (hneg j (not_le.1 h))
    have : ((1 : ℝ) / 2) ^ j ≤ 1 := zpow_le_one₀ (by norm_num) (by norm_num) hj0
    rw [one_zpow, mul_one]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) this
  exact ofReal_stepGenFun_one_le_rowGrowthRate (by norm_num) (by norm_num) hφ i

/-- **The row growth rate of the half-line kernel**: at every position,
`rowGrowthRate (halfLineKernel a) i = inf_{z ≥ 1} mp(z)`, for every finitely supported step
measure. -/
theorem rowGrowthRate_halfLineKernel (a : ℤ →₀ ℝ≥0) (i : ℕ) :
    rowGrowthRate (halfLineKernel a) i =
      ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z) := by
  refine le_antisymm (le_iInf fun z => rowGrowthRate_halfLineKernel_le a z.2 i) ?_
  have hconv := convergenceNorm_le_rowGrowthRate (halfLineKernel a) i
  have hone : ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z) ≤
      ENNReal.ofReal (stepGenFun a 1) :=
    iInf_le (fun z : Set.Ici (1 : ℝ) => ENNReal.ofReal (stepGenFun a z))
      ⟨1, Set.mem_Ici.2 le_rfl⟩
  rcases steps_cases a with ⟨⟨u, hu, hau⟩, d, hd, had⟩ | hpos | hneg
  · obtain ⟨z, hz, hcrit⟩ := exists_stepDrift_eq_zero hu hd hau had
    have hzc := le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero hu hd hau had hz hcrit i
    rcases le_or_gt 1 z with hz1 | hz1
    · exact (iInf_le (fun z : Set.Ici (1 : ℝ) => ENNReal.ofReal (stepGenFun a z))
        ⟨z, hz1⟩).trans (hzc.trans hconv)
    · have hφ : stepGenFun a z ≤ stepGenFun a 1 :=
        (ENNReal.ofReal_le_ofReal_iff (stepGenFun_nonneg a zero_le_one)).1
          (hzc.trans (convergenceNorm_halfLineKernel_le a zero_lt_one i))
      exact hone.trans (ofReal_stepGenFun_one_le_rowGrowthRate hz hz1 hφ i)
  · exact (iInf_Ici_stepGenFun_le_of_forall_pos hpos).trans
      ((coe_le_convergenceNorm_halfLineKernel a i).trans hconv)
  · exact hone.trans (ofReal_stepGenFun_one_le_rowGrowthRate_of_forall_neg hneg i)

/-- **The least mean `inf_{z ≥ 1} mp(z)` is attained** when the step measure has a step up or no
step down. -/
theorem exists_ofReal_stepGenFun_eq_iInf_Ici
    (h : (∃ u : ℕ, 0 < u ∧ a u ≠ 0) ∨ ∀ j : ℤ, j < 0 → a j = 0) :
    ∃ z : ℝ, 1 ≤ z ∧ ENNReal.ofReal (stepGenFun a z) =
      ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z) := by
  have hrow := rowGrowthRate_halfLineKernel a 0
  have hle : ∀ z : ℝ, 1 ≤ z →
      ⨅ z : Set.Ici (1 : ℝ), ENNReal.ofReal (stepGenFun a z) ≤ ENNReal.ofReal (stepGenFun a z) :=
    fun z hz => iInf_le (fun z : Set.Ici (1 : ℝ) => ENNReal.ofReal (stepGenFun a z)) ⟨z, hz⟩
  have hconv := convergenceNorm_le_rowGrowthRate (halfLineKernel a) 0
  rcases steps_cases a with ⟨⟨u, hu, hau⟩, d, hd, had⟩ | hpos | hneg
  · obtain ⟨z, hz, hcrit⟩ := exists_stepDrift_eq_zero hu hd hau had
    have hzc := le_convergenceNorm_halfLineKernel_of_stepDrift_eq_zero hu hd hau had hz hcrit 0
    rcases le_or_gt 1 z with hz1 | hz1
    · exact ⟨z, hz1, le_antisymm (hzc.trans (hconv.trans hrow.le)) (hle z hz1)⟩
    · have hφ : stepGenFun a z ≤ stepGenFun a 1 :=
        (ENNReal.ofReal_le_ofReal_iff (stepGenFun_nonneg a zero_le_one)).1
          (hzc.trans (convergenceNorm_halfLineKernel_le a zero_lt_one 0))
      exact ⟨1, le_rfl, le_antisymm
        ((ofReal_stepGenFun_one_le_rowGrowthRate hz hz1 hφ 0).trans hrow.le) (hle 1 le_rfl)⟩
  · rcases h with ⟨u, hu, hau⟩ | hneg
    · exact absurd (hpos u (by exact_mod_cast hu)) hau
    · exact ⟨1, le_rfl, le_antisymm
        ((ofReal_stepGenFun_one_le_rowGrowthRate_of_forall_neg hneg 0).trans hrow.le)
        (hle 1 le_rfl)⟩
  · exact ⟨1, le_rfl, le_antisymm
      ((ofReal_stepGenFun_one_le_rowGrowthRate_of_forall_neg hneg 0).trans hrow.le)
      (hle 1 le_rfl)⟩

end NonnegKernel
