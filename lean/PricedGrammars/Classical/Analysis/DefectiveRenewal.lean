/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A defective renewal equation with a slowly changing forcing

A real sequence `u` solving the discrete renewal equation `u_k = b_k + Σ_{j ≤ k} f_j·u_{k−j}`
with a DEFECTIVE kernel (`f_j ≥ 0`, `f_0 = 0`, `F = Σ f_j < 1`) inherits the asymptotic shape of
its forcing `b`, multiplied by the renewal factor `1/(1 − F)`, as soon as the shape `g` changes
slowly: `g_{k−j}/g_k → 1` for each fixed `j`, with a domination `g_{k−j} ≤ D_j·g_k` summable
against the kernel. So `b_k/g_k → β` gives `u_k/g_k → β/(1 − F)`. A typical shape is a regularly
varying `g` (a power `k^{−α}` times a slowly oscillating factor) against a kernel with a
geometric tail.

## Main results

* `tendsto_div_of_defectiveRenewal` — under the hypotheses above, `u_k/g_k → β/(1 − F)`.
* `tendsto_zero_of_eventually_abs_le_add_mul` — an eventually bounded sequence whose eventual
  bounds contract, up to any error, tends to zero.

## Modeling decisions

* Sequences are real and indexed by `ℕ`; the equation is written with `Finset.range (k + 1)` and
  the subtraction `k − j` of natural numbers, which is exact on that range.
* No sign is required of `u` or `b`; the kernel is nonnegative and the shape positive.

## Scope

* The kernel is defective (`F < 1`) and has no mass at zero (`f_0 = 0`); the proper case `F = 1`
  (the renewal theorem proper) is not treated.
* First-order asymptotics only; no rate.

## Tags

renewal equation, defective renewal, discrete convolution, regular variation, dominated
convergence
-/

@[expose] public section

open Filter Finset Topology

/-- For `h ≥ 0` summable, the sum of `h j` over the `j ≤ k` with `k < K + j` is at most the tail
`Σ_i h (i + (k + 1 − K))`. -/
private theorem sum_range_ite_le_tsum_nat_add {h : ℕ → ℝ} (hh : Summable h) (hh0 : ∀ j, 0 ≤ h j)
    (K k : ℕ) :
    ∑ j ∈ range (k + 1), (if K + j ≤ k then 0 else h j) ≤ ∑' i, h (i + (k + 1 - K)) := by
  have e1 : ∑ j ∈ range (k + 1), (if K + j ≤ k then 0 else h j) =
      ∑ j ∈ Ico (k + 1 - K) (k + 1), h j := by
    rw [← sum_filter_add_sum_filter_not (range (k + 1)) (fun j => K + j ≤ k)]
    rw [sum_congr rfl (fun j hj => if_pos (mem_filter.1 hj).2), sum_const_zero, zero_add]
    rw [sum_congr rfl (fun j hj => if_neg (mem_filter.1 hj).2)]
    have : (range (k + 1)).filter (fun j => ¬ K + j ≤ k) = Ico (k + 1 - K) (k + 1) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [this]
  rw [e1, sum_Ico_eq_sum_range]
  calc ∑ i ∈ range (k + 1 - (k + 1 - K)), h (k + 1 - K + i)
      = ∑ i ∈ range (k + 1 - (k + 1 - K)), h (i + (k + 1 - K)) :=
        sum_congr rfl fun i _ => by rw [add_comm]
    _ ≤ ∑' i, h (i + (k + 1 - K)) :=
        ((summable_nat_add_iff _).2 hh).sum_le_tsum _ (fun i _ => hh0 _)

/-- Let `d` be eventually bounded and `0 ≤ κ < 1`. If for all `s` and all `η > 0` an eventual bound
`|d| ≤ s` gives the eventual bound `|d| ≤ η + κ s`, then `d → 0`. -/
theorem tendsto_zero_of_eventually_abs_le_add_mul {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    {κ B : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hB : ∀ᶠ k in l, |d k| ≤ B)
    (hstep : ∀ s η : ℝ, 0 < η → (∀ᶠ k in l, |d k| ≤ s) → ∀ᶠ k in l, |d k| ≤ η + κ * s) :
    Tendsto d l (𝓝 0) := by
  -- iterating the contraction
  have hiter : ∀ η : ℝ, 0 < η → ∀ n : ℕ,
      ∀ᶠ k in l, |d k| ≤ η / (1 - κ) + κ ^ n * B := by
    intro η hη n
    induction n with
    | zero =>
      refine hB.mono fun k hk => ?_
      have : 0 ≤ η / (1 - κ) := div_nonneg hη.le (by linarith)
      rw [pow_zero, one_mul]
      linarith
    | succ n ih =>
      refine (hstep _ η hη ih).mono fun k hk => hk.trans (le_of_eq ?_)
      have : 1 - κ ≠ 0 := by linarith
      field_simp
      ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => κ ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const B
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists
  have hη : 0 < ε * (1 - κ) / 2 := by
    have : 0 < 1 - κ := by linarith
    positivity
  refine (hiter _ hη n).mono fun k hk => ?_
  rw [Real.dist_eq, sub_zero]
  have : ε * (1 - κ) / 2 / (1 - κ) = ε / 2 := by
    have : (1 - κ) ≠ 0 := by linarith
    field_simp
  rw [this] at hk
  linarith

/-- **The defective renewal equation with a slowly changing forcing.** If
`u_k = b_k + Σ_{j ≤ k} f_j·u_{k−j}` with `f ≥ 0`, `f_0 = 0`, `F = Σ f_j < 1`, a positive shape `g`
with `g_{k−j}/g_k → 1` for each `j` and `g_{k−j} ≤ D_j·g_k` (`j ≤ k`) where `Σ f_j·D_j < ∞`, and
`b_k/g_k → β`, then `u_k/g_k → β/(1 − F)`. -/
theorem tendsto_div_of_defectiveRenewal {u b g f D : ℕ → ℝ} {β : ℝ}
    (hf0 : f 0 = 0) (hf : ∀ j, 0 ≤ f j) (hF : ∑' j, f j < 1)
    (hg : ∀ k, 0 < g k) (hD : ∀ j k, j ≤ k → g (k - j) ≤ D j * g k)
    (hfD : Summable fun j => f j * D j)
    (hg1 : ∀ j, Tendsto (fun k => g (k - j) / g k) atTop (𝓝 1))
    (hb : Tendsto (fun k => b k / g k) atTop (𝓝 β))
    (hu : ∀ k, u k = b k + ∑ j ∈ range (k + 1), f j * u (k - j)) :
    Tendsto (fun k => u k / g k) atTop (𝓝 (β / (1 - ∑' j, f j))) := by
  set F := ∑' j, f j with hFdef
  have hF0 : 0 ≤ F := tsum_nonneg hf
  set a : ℕ → ℝ := fun k => u k / g k with ha_def
  set c : ℕ → ℝ := fun k => b k / g k with hc_def
  set W : ℕ → ℕ → ℝ := fun k j => if j ≤ k then f j * (g (k - j) / g k) else 0 with hW_def
  set h : ℕ → ℝ := fun j => f j * D j with hh_def
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have h1 := hD j j le_rfl
    have h2 := hg (j - j)
    have h3 := hg j
    by_contra hneg
    have : D j * g j < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) h3
    linarith
  have hh0 : ∀ j, 0 ≤ h j := fun j => mul_nonneg (hf j) (hD0 j)
  have hW0 : ∀ k j, 0 ≤ W k j := fun k j => by
    simp only [hW_def]
    split_ifs
    · exact mul_nonneg (hf j) (div_nonneg (hg _).le (hg _).le)
    · exact le_rfl
  have hWh : ∀ k j, W k j ≤ h j := fun k j => by
    simp only [hW_def, hh_def]
    split_ifs with hjk
    · exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hg k)).2 (hD j k hjk)) (hf j)
    · exact hh0 j
  have hWz : ∀ k, W k 0 = 0 := fun k => by simp [hW_def, hf0]
  -- the equation for the ratios
  have ha : ∀ k, a k = c k + ∑ j ∈ range (k + 1), W k j * a (k - j) := fun k => by
    simp only [ha_def, hc_def, hW_def]
    rw [hu k, add_div]
    congr 1
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (Nat.lt_succ_iff.1 (mem_range.1 hj))]
    have := hg (k - j)
    have := hg k
    field_simp
  set S : ℕ → ℝ := fun k => ∑ j ∈ range (k + 1), W k j with hS_def
  have hS0 : ∀ k, 0 ≤ S k := fun k => sum_nonneg fun j _ => hW0 k j
  have hS : Tendsto S atTop (𝓝 F) := by
    have e : ∀ k, S k = ∑' j, W k j := fun k =>
      (tsum_eq_sum (s := range (k + 1)) fun j hj =>
        if_neg fun hjk => hj (mem_range.2 (by omega))).symm
    rw [show S = fun k => ∑' j, W k j from funext e]
    refine tendsto_tsum_of_dominated_convergence hfD (fun j => ?_)
      (Eventually.of_forall fun k j => by
        rw [Real.norm_of_nonneg (hW0 k j)]; exact hWh k j)
    have h1 := (hg1 j).const_mul (f j)
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    simp only [hW_def, if_pos hk]
  set κ : ℝ := (1 + F) / 2 with hκ_def
  have hκF : F < κ := by rw [hκ_def]; linarith
  have hκ1 : κ < 1 := by rw [hκ_def]; linarith
  have hκ0 : 0 ≤ κ := by rw [hκ_def]; linarith
  have hSκ : ∀ᶠ k in atTop, S k ≤ κ := (hS.eventually (gt_mem_nhds hκF)).mono fun k hk => hk.le
  -- the ratios are bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, |c k| ≤ C := by
    obtain ⟨C, hC⟩ := hb.abs.bddAbove_range
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 hSκ
  set B := max (∑ i ∈ range K, |a i|) (C / (1 - κ)) with hB_def
  have hB : ∀ k, |a k| ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    by_cases hk : k < K
    · exact le_max_of_le_left (single_le_sum (fun i _ => abs_nonneg (a i)) (mem_range.2 hk))
    · have hk' : K ≤ k := not_lt.1 hk
      have hterm : ∀ j ∈ range (k + 1), |W k j * a (k - j)| ≤ W k j * B := fun j hj => by
        have hj' := mem_range.1 hj
        rw [abs_mul, abs_of_nonneg (hW0 k j)]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [hWz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hW0 k j)
      have hsum : |∑ j ∈ range (k + 1), W k j * a (k - j)| ≤ S k * B := by
        rw [hS_def, sum_mul]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      have hCB : C ≤ (1 - κ) * B := by
        have := le_max_right (∑ i ∈ range K, |a i|) (C / (1 - κ))
        rw [← hB_def, div_le_iff₀ (by linarith)] at this
        linarith
      calc |a k| = |c k + ∑ j ∈ range (k + 1), W k j * a (k - j)| := by rw [← ha k]
        _ ≤ |c k| + |∑ j ∈ range (k + 1), W k j * a (k - j)| := abs_add_le _ _
        _ ≤ C + S k * B := add_le_add (hC k) hsum
        _ ≤ C + κ * B := by
            have hB0 : 0 ≤ B := le_max_of_le_left (sum_nonneg fun i _ => abs_nonneg (a i))
            have := mul_le_mul_of_nonneg_right (hK k hk') hB0
            linarith
        _ ≤ B := by linarith
  -- the deviations from the limit
  set L := β / (1 - F) with hL_def
  have hL : L * (1 - F) = β := div_mul_cancel₀ β (by linarith)
  set d : ℕ → ℝ := fun k => a k - L with hd_def
  set e : ℕ → ℝ := fun k => (c k - β) + L * (S k - F) with he_def
  have hd : ∀ k, d k = e k + ∑ j ∈ range (k + 1), W k j * d (k - j) := fun k => by
    simp only [hd_def, he_def, mul_sub, sum_sub_distrib, ← sum_mul, hS_def]
    rw [ha k]
    linear_combination -hL
  have he : Tendsto e atTop (𝓝 0) := by
    have := (hb.sub_const β).add ((hS.sub_const F).const_mul L)
    simpa using this
  set B' := B + |L| with hB'_def
  have hdB : ∀ k, |d k| ≤ B' := fun k => (abs_sub _ _).trans (add_le_add_left (hB k) _)
  -- one step of the contraction
  have hstep : ∀ s η : ℝ, 0 < η → (∀ᶠ k in atTop, |d k| ≤ s) →
      ∀ᶠ k in atTop, |d k| ≤ η + κ * s := by
    intro s η hη hs
    obtain ⟨K1, hK1⟩ := eventually_atTop.1 hs
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hK1 K1 le_rfl)
    have htail : Tendsto (fun k => ∑' i, h (i + (k + 1 - K1))) atTop (𝓝 0) :=
      (tendsto_sum_nat_add h).comp
        ((tendsto_sub_atTop_nat K1).comp (tendsto_add_atTop_nat 1))
    have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hdB 0)
    have h0 : |(0 : ℝ)| < η / 2 := by rw [abs_zero]; exact half_pos hη
    have h0' : B' * 0 < η / 2 := by rw [mul_zero]; exact half_pos hη
    have h1 : ∀ᶠ k in atTop, |e k| ≤ η / 2 :=
      (he.abs.eventually (gt_mem_nhds h0)).mono fun k hk => hk.le
    have h2 : ∀ᶠ k in atTop, B' * ∑' i, h (i + (k + 1 - K1)) ≤ η / 2 :=
      ((htail.const_mul B').eventually (gt_mem_nhds h0')).mono fun k hk => hk.le
    filter_upwards [h1, h2, hSκ] with k hek htk hSk
    have hterm : ∀ j ∈ range (k + 1), |W k j * d (k - j)| ≤
        W k j * s + (if K1 + j ≤ k then 0 else h j * B') := fun j _ => by
      rw [abs_mul, abs_of_nonneg (hW0 k j)]
      split_ifs with hj
      · rw [add_zero]
        exact mul_le_mul_of_nonneg_left (hK1 _ (by omega)) (hW0 k j)
      · calc W k j * |d (k - j)| ≤ h j * B' :=
              mul_le_mul (hWh k j) (hdB _) (abs_nonneg _) (hh0 j)
          _ ≤ W k j * s + h j * B' := le_add_of_nonneg_left (mul_nonneg (hW0 k j) hs0)
    have hfilt : ∑ j ∈ range (k + 1), (if K1 + j ≤ k then 0 else h j * B') ≤
        B' * ∑' i, h (i + (k + 1 - K1)) := by
      have e1 : ∑ j ∈ range (k + 1), (if K1 + j ≤ k then 0 else h j * B') =
          B' * ∑ j ∈ range (k + 1), (if K1 + j ≤ k then 0 else h j) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left (sum_range_ite_le_tsum_nat_add hfD hh0 K1 k) hB'0
    calc |d k| = |e k + ∑ j ∈ range (k + 1), W k j * d (k - j)| := by rw [← hd k]
      _ ≤ |e k| + ∑ j ∈ range (k + 1), |W k j * d (k - j)| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ η / 2 + (S k * s + B' * ∑' i, h (i + (k + 1 - K1))) := by
          refine add_le_add hek ((sum_le_sum hterm).trans ?_)
          rw [sum_add_distrib, ← sum_mul]
          exact add_le_add le_rfl hfilt
      _ ≤ η / 2 + (κ * s + η / 2) := by gcongr
      _ = η + κ * s := by ring
  have hdlim : Tendsto d atTop (𝓝 0) :=
    tendsto_zero_of_eventually_abs_le_add_mul hκ0 hκ1 (Eventually.of_forall hdB) hstep
  have := hdlim.add_const L
  rw [zero_add] at this
  refine this.congr fun k => ?_
  simp only [hd_def, ha_def]
  ring
