/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.HalfLineKernelRates
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence
import PricedGrammars.Classical.Analysis.ENNRealSumBounds
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.HalfLineKernelKilling
import PricedGrammars.Classical.NonnegKernel.SubharmonicVanishing
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ConditionedJacobian

/-!
# Finite and infinite expected killing times of killed kernels

A nonnegative kernel `K` with row masses at most one (`K 𝟙 ≤ 𝟙`) is read as a Markov chain killed
at rate `1 − (K 𝟙)(i)` at `i`; the potential `Σ_n K^n 𝟙` of the constant one is its expected
lifetime. This module gives two criteria for the lifetime to be finite or infinite.

* On a finite state space, if every state reaches, along positive entries, a state that leaks
  (`(K 𝟙)(j) < 1`), the expected lifetime is finite everywhere.
* For the half-line kernel of a step measure `a` of total mass `mp(1) ≤ 1` (the walk with step
  weights `a_j`, killed below zero), the expected lifetime is finite everywhere when `mp(1) < 1`
  or the drift `Σ_j j a_j` is negative, and infinite everywhere when `mp(1) ≥ 1` and the drift is
  nonnegative.

## Main results

* `NonnegKernel.potential_one_ne_top_of_reach_leak` — finite state space, `K 𝟙 ≤ 𝟙`, and from every
  state some power of `K` reaches a leaking state: `Σ_n K^n 𝟙` is finite everywhere.
* `NonnegKernel.firstEntranceKernel_smul_one_le` — `K 𝟙 ≤ 𝟙` gives first-entrance row masses at
  most one; `NonnegKernel.firstEntranceKernel_smul_one_lt_one` — they are below one at a state of
  the set from which the leak `1 − K 𝟙` is reached before returning to the set.
* `NonnegKernel.potential_halfLineKernel_one_ne_top` — `mp(1) ≤ 1` and (`mp(1) < 1` or a negative
  drift): finite expected lifetime of the half-line walk from every position.
* `NonnegKernel.potential_halfLineKernel_one_eq_top` — `mp(1) ≥ 1` and a nonnegative drift:
  infinite expected lifetime from every position.

## Modeling decisions

* The expected lifetime is the potential `NonnegKernel.potential K 1`; it is a value in `[0, ∞]`.
* The step measure is finitely supported (`ℤ →₀ ℝ≥0`); the drift is
  `NonnegKernel.stepDrift a 1 = Σ_j j a_j` and the total mass `NonnegKernel.stepGenFun a 1`.
* The finite-lifetime proofs are Foster–Lyapunov bounds (`(l + D)/|drift| + 1` is a supersolution
  of `y = 1 + K y`) and a uniform leak within finitely many steps; the infinite-lifetime proof is
  Wald's identity in kernel form: `l ↦ l + 1` is subharmonic and grows at most linearly along
  the walk, so `(K^n 𝟙)(i) ≥ 1/(1 + n U)` with `U` the largest step up.

## Scope

* The leak criterion is stated on a finite state space only.
* The half-line results are about one translation-invariant step measure; no rate or value of
  the expected lifetime is given beyond finiteness (and the Lyapunov upper bound in the proof).

## References

S. P. Meyn, R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer 1993, ch. 11;
W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., ch. XIV.

## Tags

nonnegative kernel, killing, expected lifetime, potential, random walk, half-line, drift
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-! ### A leak reached from every state of a finite space -/

/-- **A leak reached from everywhere gives a finite expected lifetime**: on a finite state space,
if `K 𝟙 ≤ 𝟙` and from every state some power of `K` has a positive entry at a state `j` with
`(K 𝟙)(j) < 1`, the potential `Σ_n K^n 𝟙` is finite at every state. -/
theorem potential_one_ne_top_of_reach_leak [Finite ι] {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1)
    (hreach : ∀ i, ∃ n j, (K ^ n) i j ≠ 0 ∧ (K • (1 : ι → ℝ≥0∞)) j < 1) (i : ι) :
    K.potential 1 i ≠ ⊤ := by
  classical
  have := Fintype.ofFinite ι
  set g : ι → ℝ≥0∞ := fun j => 1 - (K • (1 : ι → ℝ≥0∞)) j with hg
  have hxg : K • (1 : ι → ℝ≥0∞) + g ≤ 1 := fun j => by
    have h1 : (K • (1 : ι → ℝ≥0∞)) j ≤ 1 := hK j
    simp only [Pi.add_apply, g, Pi.one_apply]
    rw [add_tsub_cancel_of_le h1]
  choose n j hnj hj using hreach
  set e : ι → ℝ≥0∞ := fun i => (K ^ n i) i (j i) * g (j i)
  have he : ∀ i, 0 < e i := fun i =>
    pos_iff_ne_zero.2 (mul_ne_zero (hnj i) (tsub_pos_of_lt (hj i)).ne')
  set ε := Finset.univ.inf e
  have hε : ε ≠ 0 :=
    ((Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun i _ => he i).ne'
  set N := Finset.univ.sup n + 1
  have hN : ∀ i, ε ≤ ∑ k ∈ Finset.range N, (K ^ k • g) i := fun i => by
    have h1 : e i ≤ (K ^ n i • g) i := by
      have := pow_apply_mul_le_pow_add_smul K g (n i) 0 i (j i)
      simpa using this
    calc ε ≤ e i := Finset.inf_le (Finset.mem_univ i)
      _ ≤ (K ^ n i • g) i := h1
      _ ≤ ∑ k ∈ Finset.range N, (K ^ k • g) i :=
          Finset.single_le_sum (f := fun k => (K ^ k • g) i) (fun _ _ => zero_le)
            (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))))
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    exists_pow_smul_le_mul_pow_smul_of_add_le hxg (b := 1) (fun _ => le_rfl) ENNReal.one_ne_top
      hε hN
  rw [potential_apply]
  refine ne_top_of_le_ne_top (b := ∑' m, C * r ^ m) ?_ (ENNReal.tsum_le_tsum fun m => ?_)
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne')
  · simpa using hbound m i

/-- **First-entrance row masses are at most one** for a kernel with row masses at most one. -/
theorem firstEntranceKernel_smul_one_le {K : NonnegKernel ι} (hK : K • (1 : ι → ℝ≥0∞) ≤ 1)
    (H : Set ι) : K.firstEntranceKernel H • (1 : H → ℝ≥0∞) ≤ 1 := fun i => by
  have h := potential_taboo_add_firstEntranceKernel_smul_le K H (d := 0) (y := 1)
    (by simpa using hK) i
  exact le_trans le_add_self h

/-- **A leak reached before the return lowers the first-entrance row mass**: if `K 𝟙 ≤ 𝟙` and the
leak `1 − K 𝟙` has a nonzero potential under `K` with the transitions into `H` deleted at a state
`i ∈ H`, then the first-entrance row mass at `i` is below one. -/
theorem firstEntranceKernel_smul_one_lt_one {K : NonnegKernel ι}
    (hK : K • (1 : ι → ℝ≥0∞) ≤ 1) {H : Set ι} {i : H}
    (hi : (K.taboo H).potential (fun j => 1 - (K • (1 : ι → ℝ≥0∞)) j) i ≠ 0) :
    (K.firstEntranceKernel H • (1 : H → ℝ≥0∞)) i < 1 := by
  have h := potential_taboo_add_firstEntranceKernel_smul_le K H
    (d := fun j => 1 - (K • (1 : ι → ℝ≥0∞)) j) (y := 1) (fun j => by
      have h1 : (K • (1 : ι → ℝ≥0∞)) j ≤ 1 := hK j
      simp only [Pi.add_apply, Pi.one_apply]
      rw [add_comm, add_tsub_cancel_of_le h1]) i
  simp only [Pi.one_apply] at h
  have hlt : (K.firstEntranceKernel H • fun _ : H => (1 : ℝ≥0∞)) i ≤
      1 - (K.taboo H).potential (fun j => 1 - (K • (1 : ι → ℝ≥0∞)) j) i :=
    ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_trans le_self_add h)) h
  exact hlt.trans_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hi)

/-! ### The half-line walk -/

variable {a : ℤ →₀ ℝ≥0}

/-- **Finite expected lifetime of the half-line walk**: a step measure of total mass at most one
whose total mass is below one or whose drift is negative gives a finite potential `Σ_n K^n 𝟙` of
its half-line kernel from every position. -/
theorem potential_halfLineKernel_one_ne_top (ha : stepGenFun a 1 ≤ 1)
    (h : stepGenFun a 1 < 1 ∨ stepDrift a 1 < 0) (i : ℕ) :
    (halfLineKernel a).potential 1 i ≠ ⊤ := by
  set K := halfLineKernel a
  rcases h with hs | hd
  · have hK : K • (1 : ℕ → ℝ≥0∞) ≤ ENNReal.ofReal (stepGenFun a 1) • 1 := fun k => by
      have h1 := halfLineKernel_smul_one_le a k
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact h1
    rw [potential_apply]
    refine ne_top_of_le_ne_top (b := ∑' m, ENNReal.ofReal (stepGenFun a 1) ^ m) ?_
      (ENNReal.tsum_le_tsum fun m => ?_)
    · rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hs)).ne'
    · simpa using pow_smul_le_pow_smul_of_smul_le hK m i
  · set c : ℝ := -stepDrift a 1 with hc
    have hc0 : 0 < c := by linarith
    set D : ℕ := a.support.sup fun j => j.natAbs
    have hD : ∀ j ∈ a.support, -(D : ℤ) ≤ j := fun j hj => by
      have : j.natAbs ≤ D := Finset.le_sup (f := fun j : ℤ => j.natAbs) hj
      omega
    set V : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((k + D) / c + 1)
    have hV : (1 : ℕ → ℝ≥0∞) + K • V ≤ V := fun k => by
      set F : ℤ → ℝ≥0∞ := fun l => if 0 ≤ l then ENNReal.ofReal ((l + D) / c + 1) else 0
      have hF : ∀ l < 0, F l = 0 := fun l hl => by simp [F, not_le.2 hl]
      have hFV : (fun m : ℕ => F m) = V := funext fun m => by simp [F, V]
      have hFle : ∀ j ∈ a.support, (a j : ℝ≥0∞) * F (k + j) ≤
          ENNReal.ofReal ((a j : ℝ) * (((k : ℝ) + j + D) / c + 1)) := fun j _ => by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
        gcongr
        simp only [F]
        split_ifs
        · push_cast; exact le_rfl
        · exact zero_le
      have hnn : ∀ j ∈ a.support, 0 ≤ (a j : ℝ) * (((k : ℝ) + j + D) / c + 1) := fun j hj => by
        have : (0 : ℝ) ≤ (k : ℝ) + j + D := by
          have := hD j hj
          have h' : (0 : ℤ) ≤ k + j + D := by omega
          exact_mod_cast h'
        positivity
      set X : ℝ := ((k : ℝ) + D) / c + 1
      have hX : 1 ≤ X := by
        have : 0 ≤ ((k : ℝ) + D) / c := by positivity
        linarith
      have hsum : ∑ j ∈ a.support, (a j : ℝ) * (((k : ℝ) + j + D) / c + 1) ≤ X - 1 := by
        have h1 : ∑ j ∈ a.support, (a j : ℝ) * (((k : ℝ) + j + D) / c + 1) =
            stepGenFun a 1 * X + stepDrift a 1 / c := by
          rw [stepGenFun_one, stepDrift_apply, Finset.sum_mul, Finset.sum_div,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [one_zpow, mul_one, X]
          field_simp
          ring
        rw [h1, show stepDrift a 1 / c = -1 by rw [hc, div_neg, div_self hd.ne]]
        nlinarith [stepGenFun_nonneg a zero_le_one]
      calc (1 + K • V) k = 1 + (K • fun m : ℕ => F m) k := by rw [hFV]; rfl
        _ = 1 + ∑ j ∈ a.support, (a j : ℝ≥0∞) * F (k + j) := by
            rw [smul_halfLineKernel_apply a hF]
        _ ≤ 1 + ENNReal.ofReal (∑ j ∈ a.support, (a j : ℝ) * (((k : ℝ) + j + D) / c + 1)) := by
            rw [ENNReal.ofReal_sum_of_nonneg hnn]
            gcongr with j hj
            exact hFle j hj
        _ ≤ 1 + ENNReal.ofReal (X - 1) := by gcongr
        _ = V k := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
            simp only [V, X]
            ring_nf
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (potential_le_of_le K hV i)

/-- **The walk climbs at most `U` per step**: if no step of `a` exceeds `U`, a position reached in
`n` steps from `i` is at most `i + n U`. -/
theorem le_of_pow_halfLineKernel_apply_ne_zero {U : ℕ} (hU : ∀ j ∈ a.support, j ≤ U) :
    ∀ n i l : ℕ, (halfLineKernel a ^ n) i l ≠ 0 → l ≤ i + n * U := by
  intro n
  induction n with
  | zero =>
    intro i l h
    rw [pow_zero] at h
    by_contra hne
    exact h (one_apply_of_ne (by omega))
  | succ n ih =>
    intro i l h
    rw [pow_succ', mul_apply] at h
    obtain ⟨c, hc⟩ : ∃ c, halfLineKernel a i c * (halfLineKernel a ^ n) c l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h (ENNReal.tsum_eq_zero.2 hcon)
    have hcl := ih c l (right_ne_zero_of_mul hc)
    have h1 := left_ne_zero_of_mul hc
    rw [halfLineKernel_apply] at h1
    have hci := hU _ (Finsupp.mem_support_iff.2 (ENNReal.coe_ne_zero.1 h1))
    have : c ≤ i + U := by omega
    calc l ≤ c + n * U := hcl
      _ ≤ i + U + n * U := by omega
      _ = i + (n + 1) * U := by ring

/-- **Infinite expected lifetime of the half-line walk** (Wald's identity in kernel form): a step
measure of total mass at least one and nonnegative drift gives an infinite potential `Σ_n K^n 𝟙`
of its half-line kernel from every position. -/
theorem potential_halfLineKernel_one_eq_top (h1 : 1 ≤ stepGenFun a 1)
    (h0 : 0 ≤ stepDrift a 1) (i : ℕ) : (halfLineKernel a).potential 1 i = ⊤ := by
  set K := halfLineKernel a
  set U : ℕ := (a.support.sup fun j => j.toNat) + 1
  have hU : ∀ j ∈ a.support, j ≤ U := fun j hj => by
    have : j.toNat ≤ a.support.sup fun j => j.toNat :=
      Finset.le_sup (f := fun j : ℤ => j.toNat) hj
    omega
  set f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((k : ℝ) + 1)
  have hf : f ≤ K • f := fun k => by
    set F : ℤ → ℝ≥0∞ := fun l => ENNReal.ofReal ((l : ℝ) + 1)
    have hF : ∀ l < 0, F l = 0 := fun l hl => by
      have : (l : ℝ) ≤ -1 := by exact_mod_cast (by omega : l ≤ -1)
      exact ENNReal.ofReal_eq_zero.2 (by linarith)
    have hFf : (fun m : ℕ => F m) = f := funext fun m => by simp [F, f]
    rw [← hFf, smul_halfLineKernel_apply a hF]
    have hterm : ∀ j ∈ a.support, (a j : ℝ≥0∞) * F (k + j) =
        ENNReal.ofReal ((a j : ℝ) * ((k : ℝ) + j + 1)) := fun j _ => by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      simp [F]
    rw [Finset.sum_congr rfl hterm]
    refine le_trans ?_ (ENNReal.ofReal_sum_le _ _)
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ∑ j ∈ a.support, (a j : ℝ) * ((k : ℝ) + j + 1) =
        stepGenFun a 1 * ((k : ℝ) + 1) + stepDrift a 1 := by
      rw [stepGenFun_one, stepDrift_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_zpow, mul_one]
      ring
    rw [h2]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith
  have hpow := le_pow_smul_of_le_smul hf
  have hup : ∀ n : ℕ, (K ^ n • f) i ≤
      ENNReal.ofReal ((i : ℝ) + 1 + n * U) * (K ^ n • (1 : ℕ → ℝ≥0∞)) i := fun n => by
    rw [smul_apply, smul_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    by_cases hl : (K ^ n) i l = 0
    · simp [hl]
    · have hle := le_of_pow_halfLineKernel_apply_ne_zero hU n i l hl
      rw [mul_comm]
      simp only [Pi.one_apply, mul_one]
      gcongr
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : l + 1 ≤ i + 1 + n * U))
  have hlow : ∀ n : ℕ, (ENNReal.ofReal (1 + n * U))⁻¹ ≤ (K ^ n • (1 : ℕ → ℝ≥0∞)) i :=
      fun n => by
    set x := (K ^ n • (1 : ℕ → ℝ≥0∞)) i
    have hA0 : ENNReal.ofReal ((i : ℝ) + 1) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; positivity
    have hB0 : ENNReal.ofReal (1 + n * U) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]; positivity
    have hAB : ENNReal.ofReal ((i : ℝ) + 1 + n * U) ≤
        ENNReal.ofReal ((i : ℝ) + 1) * ENNReal.ofReal (1 + n * U) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (0 : ℝ) ≤ i * (n * U) := by positivity
      nlinarith
    have h := ((hpow n i).trans (hup n)).trans (mul_le_mul_left hAB x)
    rw [mul_assoc] at h
    have h' : ENNReal.ofReal ((i : ℝ) + 1) * 1 ≤
        ENNReal.ofReal ((i : ℝ) + 1) * (ENNReal.ofReal (1 + n * U) * x) := by
      rw [mul_one]; exact h
    have h3 := (ENNReal.mul_le_mul_iff_right hA0 ENNReal.ofReal_ne_top).1 h'
    exact (ENNReal.inv_le_iff_le_mul (fun _ => hB0)
      (fun h => absurd h ENNReal.ofReal_ne_top)).2 h3
  rw [potential_apply]
  refine top_unique (le_trans ?_ (ENNReal.tsum_le_tsum hlow))
  have hU0 : (U : ℝ≥0∞) ≠ 0 := by simp [U]
  have hterm : ∀ n : ℕ, (U : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) + 1)⁻¹ ≤ (ENNReal.ofReal (1 + n * U))⁻¹ :=
      fun n => by
    rw [← ENNReal.mul_inv (Or.inl hU0) (Or.inl (by simp))]
    refine ENNReal.inv_le_inv.2 ?_
    rw [show (U : ℝ≥0∞) * ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((U : ℝ) * (n + 1)) by
      rw [show (U : ℝ) * (n + 1) = ((U * (n + 1) : ℕ) : ℝ) by push_cast; ring,
        ENNReal.ofReal_natCast]
      push_cast
      ring]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 : ℝ) ≤ U := by exact_mod_cast (by simp [U] : 1 ≤ U)
    nlinarith
  calc (⊤ : ℝ≥0∞) = (U : ℝ≥0∞)⁻¹ * ∑' n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ := by
        rw [ENNReal.tsum_inv_nat_add_one_eq_top, ENNReal.mul_top (ENNReal.inv_ne_zero.2
          (ENNReal.natCast_ne_top U))]
    _ = ∑' n : ℕ, (U : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.tsum_mul_left.symm
    _ ≤ _ := ENNReal.tsum_le_tsum hterm

end NonnegKernel
