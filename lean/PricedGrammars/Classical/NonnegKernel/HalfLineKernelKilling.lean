/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.Harmonic.Bounds
import PricedGrammars.Classical.Analysis.HarmonicNumberIncrements
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov

/-!
# A half-line walk without upward drift is killed

Let `b : ℤ →₀ ℝ≥0` be a step measure of total mass at most one, with drift `Σ_j j b_j ≤ 0` and a
step down of positive mass. The walk with step law `b` killed below zero (its half-line kernel
`K`, `NonnegKernel.halfLineKernel`) is then killed almost surely from every position: the
probability `⨅ n, (K^n 𝟙)(i)` of never being killed is `0`. The proof is the Foster–Lyapunov
criterion `NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov` with the harmonic numbers
`H_k = Σ_{m ≤ k} 1/m` as Lyapunov function: `H_{k+j} ≤ H_k + j/(k + 1)`, so the drift condition
holds away from zero, and from every position the walk is killed with positive probability by
repeated steps down.

The module also gives the exponential tilt of a step measure, `j ↦ a_j z^j`, whose half-line kernel
at `z > 0` is the half-line kernel of `a` conjugated by `n ↦ z^n`.

## Main definitions

* `NonnegKernel.stepTilt a z` — the tilt `j ↦ a_j z^j` of a step measure.

## Main results

* `NonnegKernel.harmonicPart_halfLineKernel_one_eq_zero` — total mass at most one, drift at most
  zero and a step down give `harmonicPart K 1 = 0`.
* `NonnegKernel.pow_halfLineKernel_stepTilt` — `K_a^n(m, k) z^k = z^m K_{tilt}^n(m, k)`, `z > 0`.
* `NonnegKernel.pow_halfLineKernel_smul_one_le_stepTilt` — at `z ≥ 1` the row sums of `K_a^n` from
  `i` are at most `z^i` times those of the tilted kernel.
* `NonnegKernel.stepGenFun_stepTilt_one`, `NonnegKernel.stepDrift_stepTilt_one` — at `z > 0` the
  tilted measure has total mass `mp(z)` and drift `Σ_j j a_j z^j`.

## Modeling decisions

* The probability of never being killed is `NonnegKernel.harmonicPart K 1`, the infimum of the
  row sums of the powers; it is a function of the starting position.
* The drift is `NonnegKernel.stepDrift b 1 = Σ_j j b_j`; a total mass below one is allowed (the
  missing mass is killed at every step).

## Scope

* Only death is proved here: survival with positive probability is read off the escape bound
  `NonnegKernel.ofReal_le_pow_halfLineKernel_smul_one`, at total mass one and a point `0 < s < 1`
  with `mp(s) ≤ mp(1)`.
* No rate of decay of the survival probability is given.

## References

F. G. Foster, *On the stochastic matrices associated with certain queuing processes*, Ann. Math.
Statist. 24 (1953); S. P. Meyn, R. L. Tweedie, *Markov Chains and Stochastic Stability*,
Springer 1993, ch. 8.

## Tags

random walk, half-line, killing, recurrence, Foster–Lyapunov, exponential tilt
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter

namespace NonnegKernel

variable {b : ℤ →₀ ℝ≥0}

/-- The row sum of one step of the half-line kernel is at most the total mass `mp(1)`. -/
theorem halfLineKernel_smul_one_le (b : ℤ →₀ ℝ≥0) (k : ℕ) :
    (halfLineKernel b • fun _ : ℕ => (1 : ℝ≥0∞)) k ≤ ENNReal.ofReal (stepGenFun b 1) := by
  set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then 1 else 0
  have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
  have hF1 : (fun m : ℕ => F m) = fun _ => 1 := funext fun m => by simp [F]
  rw [← hF1, smul_halfLineKernel_apply b hF, stepGenFun_one,
    ENNReal.ofReal_sum_of_nonneg fun j _ => NNReal.coe_nonneg _]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ENNReal.ofReal_coe_nnreal]
  simp only [F]
  split_ifs <;> simp

/-- **A half-line walk without upward drift is killed**: if the step measure `b` has total mass
at most one, drift `Σ_j j b_j ≤ 0` and a step down, the probability `⨅ n, K ^ n 𝟙` of never being
killed is `0` at every position (a Foster–Lyapunov argument with the harmonic numbers). -/
theorem harmonicPart_halfLineKernel_one_eq_zero (hb : stepGenFun b 1 ≤ 1)
    (hdrift : stepDrift b 1 ≤ 0) {d : ℕ} (hd : 0 < d) (hbd : b (-(d : ℤ)) ≠ 0) :
    harmonicPart (halfLineKernel b) 1 = 0 := by
  set K := halfLineKernel b
  have hK1 : K • (1 : ℕ → ℝ≥0∞) ≤ 1 := fun k =>
    (halfLineKernel_smul_one_le b k).trans (ENNReal.ofReal_le_one.2 hb)
  have hKn : ∀ n, K ^ n • (1 : ℕ → ℝ≥0∞) ≤ 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [(pow_succ_smul K n _).2]
      exact (smul_mono_right K ih).trans hK1
  set D : ℕ := b.support.sup fun j => j.natAbs
  have hD : ∀ j ∈ b.support, -(D : ℤ) ≤ j := fun j hj => by
    have : j.natAbs ≤ D := Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
    omega
  set V : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (harmonic k)
  have hVfin : ∀ k, V k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hV : ∀ c, c ≠ ⊤ → {k | V k ≤ c}.Finite := fun c hc => by
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp c.toReal)
    refine (Set.finite_Iio N).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq, V] at hk
    have h1 : (harmonic k : ℝ) ≤ c.toReal := by
      rw [← ENNReal.ofReal_toReal hc] at hk
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hk
    have h2 := (log_add_one_le_harmonic k).trans h1
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp c.toReal := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      exact Real.exp_le_exp.2 h2
    have : (k : ℝ) < N := by push_cast at h3; linarith
    exact Set.mem_Iio.2 (by exact_mod_cast this)
  have hdriftV : ∀ k ∉ {k : ℕ | k < D}, (K • V) k ≤ V k := fun k hk => by
    simp only [Set.mem_ofPred_eq, not_lt] at hk
    set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then ENNReal.ofReal (harmonic l.toNat) else 0
    have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
    have hFV : (fun m : ℕ => F m) = V := funext fun m => by simp [F, V]
    conv_lhs => rw [← hFV, smul_halfLineKernel_apply b hF]
    have hterm : ∀ j ∈ b.support, (b j : ℝ≥0∞) * F (k + j) =
        ENNReal.ofReal ((b j : ℝ) * harmonic ((k : ℤ) + j).toNat) := fun j hj => by
      have : 0 ≤ (k : ℤ) + j := by have := hD j hj; omega
      simp only [F, if_pos this]
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (NNReal.coe_nonneg _) (harmonic_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hle : ∀ j ∈ b.support, (b j : ℝ) * harmonic ((k : ℤ) + j).toNat ≤
        (b j : ℝ) * harmonic k + (j : ℝ) * b j / (k + 1) := fun j hj => by
      have hkj : 0 ≤ (k : ℤ) + j := by have := hD j hj; omega
      have h := harmonic_le_add_div ((k : ℤ) + j).toNat k
      have hcast : ((((k : ℤ) + j).toNat : ℕ) : ℝ) = k + j := by
        have := Int.toNat_of_nonneg hkj
        exact_mod_cast this
      rw [hcast, show (k : ℝ) + j - k = j by ring] at h
      have := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg (b j))
      rw [mul_add, mul_div_assoc', mul_comm (b j : ℝ) (j : ℝ)] at this
      exact this
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← stepGenFun_one]
    have hdr : ∑ j ∈ b.support, (j : ℝ) * b j ≤ 0 := by
      have := hdrift
      rw [stepDrift_apply] at this
      simpa using this
    have hH := harmonic_nonneg k
    have : stepGenFun b 1 * harmonic k ≤ harmonic k := by
      nlinarith [stepGenFun_nonneg b zero_le_one]
    have : (∑ j ∈ b.support, (j : ℝ) * b j) / (k + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdr hk1.le
    linarith
  have hkill : ∀ k, ∃ n, (K ^ n • (1 : ℕ → ℝ≥0∞)) k < 1 := by
    have hbdpos : (0 : ℝ≥0∞) < b (-(d : ℤ)) := by exact_mod_cast pos_iff_ne_zero.2 hbd
    have hmem : (-(d : ℤ)) ∈ b.support := Finsupp.mem_support_iff.2 hbd
    have htot : ∑ j ∈ b.support, (b j : ℝ≥0∞) = ENNReal.ofReal (stepGenFun b 1) := by
      rw [stepGenFun_one, ENNReal.ofReal_sum_of_nonneg fun j _ => NNReal.coe_nonneg _]
      exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_coe_nnreal]
    have hrest : ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) + b (-(d : ℤ)) ≤ 1 := by
      rw [Finset.sum_erase_add b.support (fun j => (b j : ℝ≥0∞)) hmem, htot]
      exact ENNReal.ofReal_le_one.2 hb
    have hfin : ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => ENNReal.coe_ne_top
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      -- the step down from `k`, and the mass of the other steps
      obtain ⟨n, x, hx, hstep⟩ : ∃ n, ∃ x : ℝ≥0∞, x < 1 ∧
          (K ^ (n + 1) • (1 : ℕ → ℝ≥0∞)) k ≤
            ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) + b (-(d : ℤ)) * x := by
        -- one step from `k`, every step but the step down bounded by its mass
        have hsplit : ∀ (G : ℕ → ℝ≥0∞), G ≤ 1 →
            (K • G) k ≤ ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) +
              b (-(d : ℤ)) * (if (d : ℤ) ≤ k then G (k - d) else 0) := fun G hG1 => by
          set H : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then G l.toNat else 0
          have hH : ∀ l < 0, H l = 0 := fun l hl => by simp [H, not_le.2 hl]
          have hHn : (fun m : ℕ => H m) = G := funext fun m => by simp [H]
          rw [← hHn, smul_halfLineKernel_apply b hH,
            ← Finset.sum_erase_add b.support (fun j => (b j : ℝ≥0∞) * H (k + j)) hmem]
          refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
          · simp only [H]
            split_ifs
            · exact mul_le_of_le_one_right' (hG1 _)
            · simp
          · gcongr
            simp only [H]
            by_cases hdk : (d : ℤ) ≤ k
            · rw [if_pos (by omega), if_pos hdk]
              exact le_of_eq (by congr 1; omega)
            · rw [if_neg (by omega)]
              exact zero_le
        by_cases hkd : d ≤ k
        · obtain ⟨n, hn⟩ := ih (k - d) (by omega)
          refine ⟨n, _, hn, ?_⟩
          rw [(pow_succ_smul K n _).2]
          refine (hsplit _ (hKn n)).trans ?_
          rw [if_pos (by exact_mod_cast hkd)]
        · refine ⟨0, 0, zero_lt_one, ?_⟩
          rw [zero_add, pow_one]
          have h := hsplit 1 le_rfl
          rw [if_neg (by exact_mod_cast hkd), mul_zero] at h
          rw [mul_zero]
          exact h
      refine ⟨n + 1, hstep.trans_lt ?_⟩
      calc ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) + b (-(d : ℤ)) * x
          < ∑ j ∈ b.support.erase (-(d : ℤ)), (b j : ℝ≥0∞) + b (-(d : ℤ)) * 1 := by
            refine ENNReal.add_lt_add_left hfin ?_
            rw [mul_comm _ x, mul_comm _ (1 : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_left hbdpos.ne' ENNReal.coe_ne_top hx
        _ ≤ 1 := by rw [mul_one]; exact hrest
  exact harmonicPart_one_eq_zero_of_lyapunov hK1 hVfin hV (Set.finite_Iio D) hdriftV hkill

/-! ## The exponential tilt -/

/-- The **tilt** of a step measure by `z`: the step measure `j ↦ a_j z^j`. At `z > 0` its half-line
kernel is the half-line kernel of `a` conjugated by `n ↦ z^n`. JUNK VALUES: an entry with
`z ^ j < 0` enters as `0`, and `0 ^ j = 0` for `j < 0`. -/
def stepTilt (a : ℤ →₀ ℝ≥0) (z : ℝ) : ℤ →₀ ℝ≥0 :=
  Finsupp.onFinset a.support (fun j => a j * (z ^ j).toNNReal) fun j hj => by
    rw [Finsupp.mem_support_iff]
    exact left_ne_zero_of_mul hj

theorem stepTilt_apply (a : ℤ →₀ ℝ≥0) (z : ℝ) (j : ℤ) :
    stepTilt a z j = a j * (z ^ j).toNNReal := rfl

theorem coe_stepTilt_apply (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (j : ℤ) :
    (stepTilt a z j : ℝ) = a j * z ^ j := by
  rw [stepTilt_apply, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hz.le j)]

/-- **The tilted step measure has total mass `mp(z)`**: at `z > 0` the step generating function of
`stepTilt a z` at one is that of `a` at `z`. -/
theorem stepGenFun_stepTilt_one (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) :
    stepGenFun (stepTilt a z) 1 = stepGenFun a z := by
  unfold stepGenFun stepTilt
  rw [Finsupp.onFinset_sum _ fun j => by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_zpow, mul_one, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hz.le j)]

/-- **The drift of the tilted step measure**: at `z > 0` the drift of `stepTilt a z` at one is the
drift of `a` at `z`, `Σ_j j a_j z^j`. -/
theorem stepDrift_stepTilt_one (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) :
    stepDrift (stepTilt a z) 1 = stepDrift a z := by
  unfold stepDrift stepTilt
  rw [Finsupp.onFinset_sum _ fun j => by simp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_zpow, mul_one, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg hz.le j)]; ring

/-- **Conjugation by the exponential**: `K_a^n(m, k) z^k = z^m K_{tilt}^n(m, k)` for `z > 0`. -/
theorem pow_halfLineKernel_stepTilt (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 0 < z) (n m k : ℕ) :
    (halfLineKernel a ^ n) m k * ENNReal.ofReal (z ^ k) =
      ENNReal.ofReal (z ^ m) * (halfLineKernel (stepTilt a z) ^ n) m k := by
  induction n generalizing m with
  | zero =>
    by_cases h : m = k
    · subst h; simp [mul_comm]
    · rw [pow_zero, pow_zero, one_apply_of_ne h]
      simp
  | succ n ih =>
    rw [pow_succ', mul_apply, pow_succ', mul_apply, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [mul_assoc, ih l, ← mul_assoc, ← mul_assoc]
    congr 1
    simp only [halfLineKernel_apply]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := stepTilt a z _),
      coe_stepTilt_apply a hz, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast z m, mul_comm (z ^ (m : ℤ)), mul_assoc,
      ← zpow_add₀ hz.ne']
    ring_nf

/-- **The row sums under the tilt**: at `z ≥ 1`, `(K_a^n 𝟙)(i) ≤ z^i (K_{tilt}^n 𝟙)(i)`. -/
theorem pow_halfLineKernel_smul_one_le_stepTilt (a : ℤ →₀ ℝ≥0) {z : ℝ} (hz : 1 ≤ z) (n i : ℕ) :
    (halfLineKernel a ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i ≤
      ENNReal.ofReal (z ^ i) * (halfLineKernel (stepTilt a z) ^ n • fun _ : ℕ => (1 : ℝ≥0∞)) i := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_one, mul_one, ← pow_halfLineKernel_stepTilt a hz0]
  refine le_mul_of_one_le_right zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hz)

end NonnegKernel
